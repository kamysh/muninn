"""Reject wrong effects even when the catalog and function names still match."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import check_operation_routes as check


class RouteTests(unittest.TestCase):
    def test_reviewed_routes(self):
        check.verify()

    def test_mutations(self):
        cases = [
            ('checkoutSearch', 'core/src/worktrees/search.rs', 'bad.id IS NULL', 'bad.id IS NOT NULL'),
            ('checkoutSearch', 'core/src/worktrees/search.rs', 'c.id=bad.id', 'c.id<>bad.id'),
            ('checkoutSearch', 'core/src/worktrees/search.rs', 'ORDER BY cosine DESC,id', 'ORDER BY cosine ASC,id'),
            ('checkoutSearch', 'core/src/worktrees/search.rs', 'ORDER BY embedding <=> $2 LIMIT $5', 'ORDER BY id LIMIT $5'),
            ('checkoutSearch', 'core/src/worktrees/search.rs', 'if !exact', 'if exact'),
            ('fusion', 'core/src/worktrees/search/fusion.rs', 'vector_candidates(', 'unfiltered('),
            ('fusion', 'core/src/worktrees/search/fusion.rs', 'tier == 2', 'tier == 1'),
            ('fusion', 'core/src/worktrees/search/fusion.rs', '*count <= 3', '*count <= 4'),
            ('fusion', 'core/src/worktrees/search/fusion.rs', 'h.den + rank', '1 + rank'),
            ('checkoutSearch', 'core/src/worktrees/search.rs', 'embedding <=> $2', 'embedding <-> $2'),
            ('checkoutSearch','core/src/worktrees/search.rs','fusion::page(', 'query_snapshot('),
            ('policyStore', 'core/src/family_policy/store.rs', 'mutation::seal(', 'mutation::skip('),
            ('mutation', 'core/src/mutation.rs', 'return Ok(saved)', 'return Ok(other)'),
            ('worktrees', 'core/src/worktrees/mod.rs', 'cache.publish(', 'cache.skip('),
            ('mcpAdmin', 'mcp/src/admin.rs', 'set_paused(&tx, family_id, true)', 'set_paused(&tx, family_id, false)'),
            ('mcpRequests', 'mcp/src/requests.rs', 'release(&tx, id).await?', 'ignore(&tx, id).await?'),
            ('mcpRequests', 'mcp/src/requests.rs', 'execute_ticket(&context, family, &ticket, lease.client())', 'discard(&context, family, &ticket)'),
            ('indexerMain', 'indexer/src/main.rs', 'knowledge::retry_note(', 'knowledge::skip_note('),
            ('cliMain', 'cli/src/main.rs', 'store::mark_unindexed(', 'store::mark_indexed('),
            ('tuiBackend', 'cli/src/tui/backend.rs', 'policy::apply_path(', 'policy::check_path('),
        ]
        cases.extend([
            ('mcpTools', 'mcp/src/tools.rs', 'worktrees::hybrid_search_report(',
             'pool.acquire().await?; worktrees::hybrid_search_report('),
            ('indexerMain', 'indexer/src/main.rs', 'store::list_repos(client)',
             'db::connect(&cfg.database).await?; store::list_repos(client)'),
            ('mcpRequests', 'mcp/src/requests.rs', 'execute_locked(ctx, family, id, worker)',
             'db::connect_with_app_name(config, name).await?; execute_locked(ctx, family, id, worker)'),
        ])
        for key, file, before, after in cases:
            with self.subTest(key=key, before=before):
                source = (ROOT / 'crates' / file).read_text()
                self.assertIn(before, source)
                with self.assertRaises(ValueError):
                    check.verify({key: source.replace(before, after)})
