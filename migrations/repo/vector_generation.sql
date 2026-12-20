-- #!migration
-- name: "repo-vector-generation",
-- description: "Identify unchanged coordinates across checkout publications and embedding repairs.",
-- requires: ["repo-vector-revision"];
ALTER TABLE chunks ADD COLUMN vector_generation uuid NOT NULL DEFAULT gen_random_uuid();
ALTER TABLE chunks ALTER COLUMN vector_generation DROP DEFAULT;

CREATE FUNCTION assign_vector_generation() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
    NEW.vector_generation := gen_random_uuid();
    RETURN NEW;
END;
$$;
CREATE TRIGGER vector_generation BEFORE INSERT OR UPDATE ON chunks
    FOR EACH ROW EXECUTE FUNCTION assign_vector_generation();
