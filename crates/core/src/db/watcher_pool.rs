//! Shared by every job in one watcher process.
use super::{make_pg_config, open_connection, DatabaseConfig, SEARCH_PATH};
use anyhow::{ensure, Result};
use deadpool::managed::{self, Metrics, Object, RecycleError, RecycleResult};
use std::sync::Arc;
use tokio::sync::{Notify, Semaphore};
use tokio_postgres::{AsyncMessage, Client};

struct Session {
    client: Client,
    driver: tokio::task::JoinHandle<()>,
}

impl Drop for Session {
    fn drop(&mut self) {
        self.driver.abort();
    }
}

struct Manager {
    config: DatabaseConfig,
    wake: Arc<Notify>,
    // Deadpool frees a discarded object immediately. Hold its physical slot
    // until the driver actually ends, even on cancellation during startup.
    transports: Arc<Semaphore>,
}

impl managed::Manager for Manager {
    type Type = Session;
    type Error = anyhow::Error;

    async fn create(&self) -> Result<Session> {
        let transport = self.transports.clone().acquire_owned().await?;
        let cfg = &self.config;
        let mut pg = make_pg_config(cfg);
        pg.application_name("muninn-index");
        pg.options(format!(
            "-c search_path={SEARCH_PATH} -c max_parallel_maintenance_workers=0"
        ));
        let (client, mut connection, _) = open_connection(
            pg,
            cfg.ssl_mode,
            cfg.ssl_root_cert.as_deref(),
            cfg.ssl_client_cert.as_deref(),
            cfg.ssl_client_key.as_deref(),
        )
        .await?;
        let wake = self.wake.clone();
        let driver = tokio::spawn(async move {
            let _transport = transport;
            while let Some(msg) = std::future::poll_fn(|cx| connection.poll_message(cx)).await {
                match msg {
                    Ok(AsyncMessage::Notification(_)) => wake.notify_one(),
                    Ok(_) => (),
                    Err(error) => {
                        tracing::warn!(%error,"watcher database connection failed");
                        break;
                    }
                }
            }
            wake.notify_one();
        });
        let session = Session { client, driver };
        session
            .client
            .batch_execute("LISTEN muninn_repos_changed; LISTEN muninn_family_policy_changed")
            .await?;
        Ok(session)
    }

    async fn recycle(&self, session: &mut Session, _: &Metrics) -> RecycleResult<Self::Error> {
        if session.client.is_closed() {
            return Err(RecycleError::message("closed watcher connection"));
        }
        Ok(())
    }
}

#[derive(Clone)]
pub struct Pool(managed::Pool<Manager>);

pub struct Lease(Option<Object<Manager>>);

impl Pool {
    pub fn limit(config: &DatabaseConfig) -> Result<usize> {
        let limit = config.max_connections.unwrap_or(10) as usize;
        ensure!(
            limit > 0 && limit <= Semaphore::MAX_PERMITS,
            "watcher needs a positive database.max_connections within the platform limit"
        );
        Ok(limit)
    }

    pub fn new(config: &DatabaseConfig) -> Result<Self> {
        let limit = Self::limit(config)?;
        let manager = Manager {
            config: config.clone(),
            wake: Default::default(),
            transports: Arc::new(Semaphore::new(limit)),
        };
        Ok(Self(
            managed::Pool::builder(manager).max_size(limit).build()?,
        ))
    }

    pub async fn acquire(&self) -> Result<Lease> {
        Ok(Lease(Some(
            self.0.get().await.map_err(|e| anyhow::anyhow!("{e}"))?,
        )))
    }

    /// Foreground priority checks must never queue behind the job they monitor.
    pub async fn spare(&self) -> Result<Option<Lease>> {
        let timeouts = managed::Timeouts {
            wait: Some(std::time::Duration::ZERO),
            ..Default::default()
        };
        match self.0.timeout_get(&timeouts).await {
            Ok(o) => Ok(Some(Lease(Some(o)))),
            Err(managed::PoolError::Timeout(_)) => Ok(None),
            Err(e) => Err(anyhow::anyhow!("{e}")),
        }
    }
    pub fn wake(&self) -> &Notify {
        &self.0.manager().wake
    }
}

impl Lease {
    pub fn client(&mut self) -> &mut Client {
        &mut self.0.as_mut().unwrap().client
    }

    /// Only after a successful operation with no outstanding locks.
    pub fn recycle(mut self) {
        drop(self.0.take());
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        if let Some(object) = self.0.take() {
            drop(Object::take(object));
        }
    }
}
