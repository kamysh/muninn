-- #!migration
-- name: "shared-search-slots",
-- description: "Reserve a bounded search position with the durable MCP request and release it on removal.",
-- requires: ["mcp-request-owners"];
ALTER TABLE mcp_request_owners
    ADD COLUMN search_slot smallint CHECK (search_slot BETWEEN 0 AND 3),
    ADD COLUMN submitted_at timestamptz;
CREATE UNIQUE INDEX mcp_active_search_slot ON mcp_request_owners(search_slot)
    WHERE search_slot IS NOT NULL AND family_id IS NOT NULL;

CREATE FUNCTION expire_family_searches() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
    UPDATE mcp_request_owners SET family_id = NULL, search_slot = NULL, submitted_at = NULL
    WHERE family_id = NEW.id AND submitted_at IS NOT NULL;
    RETURN NEW;
END;
$$;

CREATE TRIGGER expire_family_searches AFTER UPDATE OF retired_at ON repos
    FOR EACH ROW WHEN (OLD.retired_at IS NULL AND NEW.retired_at IS NOT NULL)
    EXECUTE FUNCTION expire_family_searches();
