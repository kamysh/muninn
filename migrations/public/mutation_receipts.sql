-- #!migration
-- name: "mutation-receipts",
-- description: "Serialize administrative retries and retain the result across lost replies.",
-- requires: ["shared-search-slots"];
CREATE TABLE mutation_receipts (
    operation_id text PRIMARY KEY REFERENCES mcp_request_owners(operation_id),
    intent bytea NOT NULL,
    family_id uuid REFERENCES repos(id) ON DELETE CASCADE,
    result jsonb
);
CREATE INDEX mutation_receipt_family ON mutation_receipts(family_id);
-- The ownership row survives compaction, so an expired ID is never fresh.
CREATE FUNCTION expire_family_mutations() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
    DELETE FROM public.mutation_receipts WHERE family_id=NEW.id;
    RETURN NEW;
END;
$$;
CREATE TRIGGER expire_family_mutations AFTER UPDATE OF retired_at ON repos
    FOR EACH ROW WHEN (OLD.retired_at IS NULL AND NEW.retired_at IS NOT NULL)
    EXECUTE FUNCTION expire_family_mutations();
