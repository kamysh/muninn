//! One installation-wide namespace for administrative operations and MCP
//! tickets. The dedicated session owns the attempt lock. Business transactions
//! seal their own receipt, so a lost commit acknowledgement needs no guessing.
use crate::{config::DatabaseConfig, db, family_policy::PolicyError};
use serde_json::{json, Value};
use std::future::Future;
use tokio_postgres::{Client, Transaction};
use uuid::Uuid;

tokio::task_local! {
    static CURRENT: String;
}

pub struct Attempt {
    client: Client,
    id: String,
    saved: Option<Value>,
}

fn unavailable() -> PolicyError {
    PolicyError::new("database_error", "cannot open the mutation journal")
}

impl Attempt {
    pub async fn begin(
        config: &DatabaseConfig,
        id: Uuid,
        intent: Value,
    ) -> Result<Self, PolicyError> {
        let mut client = db::connect_with_app_name(config, "muninn-mutation")
            .await
            .map_err(|_| unavailable())?;
        use sha2::{Digest, Sha256};
        // Keep submitted note text and rejected arguments out of the journal.
        let intent = Sha256::digest(intent.to_string().as_bytes()).to_vec();
        let id = id.to_string();
        // The lock is released on disconnect even if the future is dropped.
        client
            .query_one(
                "SELECT pg_advisory_lock(hashtextextended($1, 771918))",
                &[&id],
            )
            .await?;
        let tx = client.transaction().await?;
        let fresh=tx.execute("INSERT INTO public.mcp_request_owners(operation_id)
            SELECT $1::text WHERE NOT EXISTS(SELECT FROM public.receipt_markers WHERE operation_id=$1)
            ON CONFLICT DO NOTHING", &[&id]).await?;
        let saved = if fresh == 1 {
            tx.execute(
                "INSERT INTO public.mutation_receipts(operation_id,intent) VALUES($1,$2)",
                &[&id, &intent],
            )
            .await?;
            None
        } else {
            let row=tx.query_opt("SELECT result FROM public.mutation_receipts WHERE operation_id=$1 AND intent=$2",&[&id,&intent]).await?
                .ok_or_else(||PolicyError::new("mutation_conflict","ID belongs to another request or its history was removed"))?;
            row.get(0)
        };
        tx.commit().await?;
        Ok(Self { client, id, saved })
    }

    pub fn completed(&self) -> bool {
        self.saved.is_some()
    }

    pub async fn run<E: From<PolicyError>>(
        self,
        action: impl Future<Output = Result<Value, E>>,
    ) -> Result<Value, E> {
        if let Some(saved) = self.saved {
            return Ok(saved);
        }
        let result = CURRENT.scope(self.id.clone(), action).await?;
        // Multi-transaction jobs can add final diagnostics after their last
        // durable checkpoint. No reply is delivered until this is committed.
        let n=self.client.execute("UPDATE public.mutation_receipts SET result=$2 WHERE operation_id=$1 AND result IS DISTINCT FROM $2",
            &[&self.id,&result]).await.map_err(PolicyError::from)?;
        if n == 0
            && lookup(&self.client, &self.id)
                .await
                .map_err(PolicyError::from)?
                .is_none()
        {
            return Err(PolicyError::new(
                "mutation_expired",
                "the family was removed during this operation",
            )
            .into());
        }
        Ok(result)
    }
}

pub async fn lookup(client: &Client, id: &str) -> Result<Option<Value>, tokio_postgres::Error> {
    Ok(client.query_opt("SELECT result FROM public.mutation_receipts WHERE operation_id=$1 AND result IS NOT NULL",&[&id]).await?.map(|r|r.get(0)))
}

/// A task-local handle never propagates to unrelated watcher tasks. The
/// guarded update also rejects a second commit after a connection loss.
pub async fn seal(
    tx: &Transaction<'_>,
    family: Option<Uuid>,
    result: &Value,
) -> Result<(), PolicyError> {
    let Ok(id) = CURRENT.try_with(Clone::clone) else {
        return Ok(());
    };
    let n = tx
        .execute(
            "UPDATE public.mutation_receipts SET family_id=$2,result=$3
        WHERE operation_id=$1 AND result IS NULL AND (family_id IS NULL OR family_id=$2)",
            &[&id, &family, result],
        )
        .await?;
    if n != 1 {
        return Err(PolicyError::new(
            "mutation_conflict",
            "operation already completed or expired",
        ));
    }
    Ok(())
}

pub fn intent(tool: &str, path: &std::path::Path, input: Value) -> Value {
    json!([tool, path.as_os_str().as_encoded_bytes(), input])
}

/// Persist the owner before a job can publish a partial result. An earlier
/// attempt on another registration must never follow a reused locator.
pub async fn pin(
    client: &impl tokio_postgres::GenericClient,
    family: Uuid,
) -> Result<(), PolicyError> {
    let Ok(id) = CURRENT.try_with(Clone::clone) else {
        return Ok(());
    };
    let changed = client
        .execute(
            "UPDATE public.mutation_receipts SET family_id=$2
        WHERE operation_id=$1 AND result IS NULL AND (family_id IS NULL OR family_id=$2)
        AND EXISTS(SELECT FROM public.repos WHERE id=$2 AND retired_at IS NULL)",
            &[&id, &family],
        )
        .await?;
    if changed != 1 {
        return Err(PolicyError::new(
            "mutation_conflict",
            "the original family was removed or replaced",
        ));
    }
    Ok(())
}
