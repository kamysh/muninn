#!/usr/bin/env python3
"""Reviewable obligations at Rust boundaries. These are syntactic drift checks."""
from pathlib import Path
import re
from check_daemon_catalog import definition_tokens
from check_mcp_catalog import end

ROOT = Path(__file__).resolve().parents[1]
# Each formal adapter is tied to an effect inside its recorded handler.
EFFECT = {
    'initAssignments': 'persist_global(', 'globalGet': 'config::toml_get(',
    'globalSet': 'apply_assigns(', 'globalUnset': 'config::toml_unset(',
    'policyInspect': 'readonly::query_with_creation(', 'policyCheck': 'Mode::Check',
    'policyApply': 'policy::apply_path(', 'preflightJson': 'readonly::query_with_creation(',
    'addJson': 'policy::registration::add_with_creation(',
    'startHuman': 'start_configured_with_feedback(', 'startJson': 'Request::parse(',
    'reindexOne': 'store::mark_unindexed(', 'reindexAll': 'if all',
    'reindexDetached': 'if detach', 'pausePath': 'set_paused(&tx,repo.id,true)',
    'resumePath': 'set_paused(&tx,repo.id,false)', 'removeConfirmed': 'store::delete_repo(',
    'statusFleet': 'store::list_repos(', 'statusPath': 'maintenance::status(',
    'usageDays': 'days >= 0',
    'inspectDraft': 'Operation::Preflight', 'previewDraft': 'Operation::Check',
    'saveNewFamily': 'registration::add_with_creation(', 'saveExistingPolicy': 'policy::apply_path(',
    'startSavedPolicy': 'self.start_with_progress(', 'refreshCurrent': 'readonly::query_with_creation(',
    'saveGlobalSettings': 'file.persist(',
    'searchHybrid': 'worktrees::hybrid_search_report(', 'searchFulltext': 'worktrees::fulltext_search_report(',
    'searchSemantic': 'worktrees::semantic_search_report(', 'searchStructural': 'worktrees::query_definitions_report(',
    'searchKnowledge': 'knowledge::search_hybrid(', 'listKnowledge': 'knowledge::list_scoped(',
    'recordKnowledge': 'requests::start(ctx,"record_knowledge"', 'deleteKnowledge': 'requests::start(ctx,"delete_knowledge"',
    'inspect': 'Operation::Inspect', 'check': 'Operation::Check', 'apply': 'family_policy::apply_path(',
    'inventory': 'Operation::Preflight', 'registerFamily': 'registration::add_with_creation(',
    'startFamily': 'start::authorize(', 'reindexFamily': 'pipeline::index_repo(',
    'pauseFamily': 'set_paused(&tx,family_id,true)', 'resumeFamily': 'set_paused(&tx,family_id,false)',
    'cancelWork': 'cancel_accepted_work(', 'inspectStatus': 'maintenance::status(',
    'unregisterFamily': 'store::unregister_repo(', 'forgetRepository': 'store::forget_repo(',
    'recreateDerived': 'family_policy::recreate_profile(', 'convert': 'family_policy::convert_directory(',
    'conversationContinuation': 'requests::resume(',
}
# Ordered fragments cover selected transitions after dispatch.
SUPPORT = {
    'checkoutSearch': 'crates/core/src/worktrees/search.rs',
    'fusion': 'crates/core/src/worktrees/search/fusion.rs',
    'policyStore': 'crates/core/src/family_policy/store.rs',
    'registration': 'crates/core/src/family_policy/registration.rs',
    'authorization': 'crates/core/src/family_policy/start.rs',
    'mutation': 'crates/core/src/mutation.rs',
}
TRANSITIONS = {
    ('checkoutSearch', 'hybrid_search_report'): ['maintenance::read(', 'visibility_epoch(', 'hidden_paths(', 'fusion::page(', 'tx.commit()', 'visibility_epoch('],
    ('fusion', 'page'): ['vector_candidates(tx,target,q,depth,false,scope)', 'scope.inventory(', 'scope.predicate()', 'merge(vectors,words)', 'hit.discount(tier==2)', 'diverse(&known,limit)'],
    ('fusion', 'discount'): ['if vendor', 'self.num*=3', 'self.den*=10'],
    ('fusion', 'merge'): ['[vectors,words]', '60+u128::from(', 'h.num=h.den+rank', 'h.den*=rank', 'sort_unstable_by(Hit::order)'],
    ('fusion', 'diverse'): ['seen.entry(path)', '*count<=3', '.take(limit)'],
    ('checkoutSearch', 'vector_candidates'): ['scope.inventory(&s,"$4")', 'scope.predicate()', 'if !exact && scope.large_view(', 'tx.query(', 'scope.hidden()', 'Pool::read(rows,false)', 'if pool.ids.len()>=depth as usize', 'Pool::read(', 'tx.query('],
    ('checkoutSearch', 'semantic_snapshot'): ['vector_candidates(tx,target,query,limit,exact,&scope)', 'scope.predicate()', 'scope.inventory(', 'scope.hidden()', 'hydrate('],
    ('policyStore', 'apply_path'): ['client.transaction()', 'apply_locked(', 'mutation::seal(', 'tx.commit()'],
    ('policyStore', 'recreate_profile'): ['worktrees::lock(', 'mutation::seal(', 'tx.commit()'],
    ('policyStore', 'convert_directory'): ['worktrees::lock(', 'mutation::seal(', 'tx.commit()'],
    ('registration', 'reserve'): ['mutation::pin(', 'tx.commit()'],
    ('registration', 'finish'): ['mutation::seal(', 'tx.commit()'],
    ('authorization', 'authorize'): ['mutation::seal(', 'tx.commit()'],
    ('store', 'unregister_repo'): ['mutation::seal(', 'tx.commit()'],
    ('store', 'delete_family'): ['mutation::seal(', 'tx.commit()'],
    ('mcpAdmin','pause_family'): ['store::set_paused(', 'mutation::seal(', 'tx.commit()'],
    ('mcpAdmin','resume_family'): ['store::set_paused(', 'mutation::seal(', 'tx.commit()'],
    ('mcpAdmin','inspect_status'): ['RepeatableRead', 'read_only(true)', 'readonly::resolve(', 'tx.rollback()'],
    ('mcpMain', 'dispatch_tool'): ['Attempt::begin(', 'match name', 'attempt.run(action)'],
    ('mutation','run'): ['if let Some(saved)', 'return Ok(saved)', 'CURRENT.scope('],
    ('worktrees','reconcile_family_targets'): ['reconcile_checkout(', 'garbage_collect('],
    ('worktrees','reconcile_checkout_pass'): ['publish_membership(', 'maintenance::complete(', 'tx.commit()', 'cache.publish('],
    ('cliMain', 'run_foreground_index'): ['store::mark_unindexed(', 'pipeline::index_repo(', 'ctrl_c()', 'exit(130)'],
    ('cliMain', 'main'): ['Mode::Check', 'Mode::Inspect', 'Mode::Preflight', 'removal::confirm(', 'store::delete_repo('],
    ('cliWrites', 'start_configured_with_feedback'): ['start::authorize(', 'pipeline::index_repo('],
    ('tuiBackend', 'start_with_progress'): ['writes::start_configured_with_progress('],
    ('mcpRequests', 'search'): ['start(ctx,tool,'],
    ('mcpRequests', 'start'): ['admit(ctx,tool,'],
    ('mcpRequests', 'admit'): ['claim_mcp_request(', 'accept_receipt(', 'tx.commit()', 'execute_ticket('],
    ('mcpRequests', 'complete_note'): ['tools::write_note(', 'knowledge::delete_scoped(', 'finish_receipt(', 'tx.commit()'],
    ('mcpRequests', 'execute_ticket'): ['"SELECT pg_try_advisory_lock(hashtextextended($1, 3971))"', 'execute_locked(', '"SELECT pg_advisory_unlock(hashtextextended($1,3971))"'],
    ('mcpRequests', 'execute_locked'): ['execute(', 'mcp_request_owner(', 'finish_receipt(', 'release(', 'tx.commit()'],
    ('mcpRequests', 'recover'): ['recover_loop('],
    ('mcpRequests', 'recover_loop'): ['pool.acquire(', 'scan.recycle(', 'pool.acquire(', 'execute_ticket(', 'lease.recycle('],
    ('mcpRequests', 'run_search'): ['execute_ticket('],
    ('mcpAdmin', 'cancel_work'): ['finish_receipt(', 'requests::release(', 'mutation::seal(', 'tx.commit()', 'cancel_accepted_work(', 'mutation::seal(', 'tx.commit()'],
    ('mcpProtocol', 'admit'): ['"initialize"', '"tools/list"'],
    ('knowledgeStore', 'retry_note'): ['provider.embed(', 'usable_vector(', 'client.transaction()', 'tx.execute(', 'tx.commit()'],
    ('indexerMain', 'scan_and_dispatch'): ['retire_if_missing(', 'repo.paused', 'indexing_enabled', 'has_pending_embeddings(', 'knowledge::retry_note(', 'pipeline::backfill_once('],
    ('worktrees', 'garbage_collect'): ['client.transaction()', 'tx.query(', 'tx.execute(', 'tx.commit()'],
}


def body(ts, symbol):
    bodies = []
    for i in range(len(ts)-1):
        if ts[i:i+2] != ['fn', symbol]:
            continue
        for j in range(i+2, len(ts)):
            if ts[j] == ';':
                break
            if ts[j] == '{':
                bodies.append(ts[j:end(ts, j)+1])
                break
    if not bodies:
        raise ValueError('no Rust body for ' + symbol)
    return bodies


def require(bodies, fragments, label):
    for tokens in bodies:
        for fragment in fragments:
            sequence = definition_tokens(fragment)
            index = next((i for i in range(len(tokens)) if tokens[i:i+len(sequence)] == sequence), None)
            if index is None:
                break
            tokens = tokens[index + len(sequence):]
        else:
            return
    raise ValueError(f'{label} lost ordered calls {fragments}')


def check_watcher_connections(sources):
    # A direct connection in any of these jobs can exceed the daemon cap.
    # A nested checkout can deadlock when the only lease is already held.
    # Limit this check to the routes that actually run in muninn-index.
    for src, functions in {
        'indexerMain': ('main', 'scan_and_dispatch'),
        'watcher': ('watch_repo', 'watch_family'),
        'mcpRequests': ('recover', 'recover_loop', 'execute_ticket', 'execute_locked',
                        'execute', 'target', 'note_registration'),
        'mcpTools': ('resolve_worktree', 'family_embedder', 'search_hybrid_on',
                     'search_semantic_on', 'search_structural_on', 'search_fulltext_on',
                     'search_knowledge_on'),
    }.items():
        for fn in functions:
            routes = body(sources[src], fn)
            if not routes:
                raise ValueError(f'missing watcher route {src}.{fn}')
            for route in routes:
                if any(t in route for t in ('connect', 'connect_with_app_name', 'connect_listener',
                                             'connect_for_preparation', 'connect_for_lock', 'try_lock',
                                             'lock_blocking')):
                    raise ValueError(f'unpooled connection in {src}.{fn}')
                if src in ('mcpTools', 'mcpRequests') and fn != 'recover_loop' and 'acquire' in route:
                    raise ValueError(f'nested connection in {src}.{fn}')


def verify(overrides=None):
    catalog = (ROOT / 'spec/Muninn/CatalogSources.lagda.md').read_text()
    paths = dict(re.findall(r'^path (\w+) = "([^"]+)"', catalog, re.M))
    paths.update(SUPPORT)
    sources = {k: definition_tokens((overrides or {}).get(k, (ROOT/v).read_text())) for k, v in paths.items()}
    for route in body(sources['checkoutSearch'], 'vector_candidates'):
        sql = [''.join(t.split()).strip('"') for t in route if t.startswith('"')]
        if (not any('scoredASMATERIALIZED(' in q
                    and 'FROMscoredWHEREcosine>0ORDERBYcosineDESC,idLIMIT$3' in q
                    and q.count('WHERE{eligible}') == 2
                    and 'ANDpublic.vector_norm(embedding)>0)ISNOTTRUE' in q
                    and 'badONc.id=bad.id' in q
                    and 'CASEWHENbad.idISNULLTHEN1::float8-(embedding<=>$2)' in q for q in sql) or
                not any('poolASMATERIALIZED(' in q and '1::float8-(embedding<=>$2)' in q
                        and 'WHERE{eligible}' in q and 'ORDERBYembedding<=>$2LIMIT$5)' in q
                        and q.endswith('ORDERBYcosineDESC,idLIMIT$3') for q in sql)):
            raise ValueError('vector retrieval lost native distance, eligibility or deterministic pagination')
    check_watcher_connections(sources)
    entries = re.findall(r'^(?:cliSite|tuiSite|mcpSite|mcpAdminSite|mcpContinuationSite) ?(\w*) = site (\w+) "([^"]+)"', catalog, re.M)
    entries = [(k or 'conversationContinuation', src, fn) for k, src, fn in entries]
    if len(entries) != len(EFFECT) or {k for k, _, _ in entries} != set(EFFECT):
        raise ValueError('adapter effect catalog mismatch')
    for name, src, fn in entries:
        require(body(sources[src], fn), [EFFECT[name]], name)
    for (src, fn), effects in TRANSITIONS.items():
        require(body(sources[src], fn), effects, src + '.' + fn)
    for mode in ('hybrid', 'semantic', 'fulltext', 'knowledge', 'structural'):
        name = 'search_' + mode
        require(body(sources['mcpRequests'], 'execute'), [f'"{name}"', f'tools::{name}_on('], name)
    print(f'{len(entries)} adapter effects and {len(TRANSITIONS)} transition checks passed.')


if __name__ == '__main__':
    verify()
