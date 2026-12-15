-- #!migration
-- name: "repo-structural-analysis-revision",
-- description: "Track which parser bundle produced checkout snapshots and source chunks.",
-- requires: ["repo-worktree-structural-snapshots", "repo-file-layout"];
ALTER TABLE checkout_structural_snapshots
    ADD COLUMN analysis_revision text;
ALTER TABLE file_versions
    ADD COLUMN chunk_revision text;
