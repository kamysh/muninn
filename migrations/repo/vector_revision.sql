-- #!migration
-- name: "repo-vector-revision",
-- description: "Invalidate cached checkout vectors on committed inventory and membership changes.",
-- requires: ["repo-checkout-file-versions"];
CREATE TABLE vector_revision (
    writer xid8 PRIMARY KEY DEFAULT pg_current_xact_id(),
    token uuid NOT NULL DEFAULT gen_random_uuid()
);
INSERT INTO vector_revision DEFAULT VALUES;

CREATE FUNCTION mark_vector_change() RETURNS trigger LANGUAGE plpgsql AS $$
DECLARE
    recorded boolean;
BEGIN
    EXECUTE format('SELECT EXISTS(SELECT FROM %I.vector_revision WHERE writer=pg_current_xact_id())', TG_TABLE_SCHEMA)
      INTO recorded;
    IF NOT recorded THEN
        EXECUTE format('DELETE FROM %1$I.vector_revision WHERE writer IN
          (SELECT writer FROM %1$I.vector_revision FOR UPDATE SKIP LOCKED)', TG_TABLE_SCHEMA);
        EXECUTE format('INSERT INTO %I.vector_revision DEFAULT VALUES', TG_TABLE_SCHEMA);
    END IF;
    RETURN NULL;
END;
$$;
CREATE TRIGGER chunks_revision AFTER INSERT OR UPDATE OR DELETE OR TRUNCATE ON chunks
    FOR EACH STATEMENT EXECUTE FUNCTION mark_vector_change();
CREATE TRIGGER membership_revision AFTER INSERT OR UPDATE OR DELETE OR TRUNCATE ON checkout_file_versions
    FOR EACH STATEMENT EXECUTE FUNCTION mark_vector_change();
