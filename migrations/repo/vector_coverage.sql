-- #!migration
-- name: "repo-vector-coverage",
-- description: "Count unusable embeddings without reading every visible vector at search time.",
-- requires: ["repo-vector-generation"];
CREATE INDEX chunks_unusable_idx ON chunks (file_version)
WHERE (embedding_state = 'embedded' AND embedding IS NOT NULL
       AND public.vector_norm(embedding) > 0) IS NOT TRUE;
