#!/usr/bin/env python3
"""Check modeled record categories against the concrete Rust/SQL effects.

The formal side is the owned-state Body constructor list; the Rust side is the
literal write statements in the core crate. Every constructor needs an explicit
manifest entry (mapped, derived, local or system), and every physical
table the Rust writes must be accounted for. Unfamiliar source forms fail the
check instead of silently passing.
"""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / 'spec/RECORD-CORRESPONDENCE.json'

STATUSES = {'mapped', 'derived', 'local', 'system'}
STATEMENT = re.compile(
    r'\b(?:INSERT\s+INTO|DELETE\s+FROM|UPDATE(?!\s+(?:SET|DO|OF|SKIP|WHERE)\b))\s+'
    r'(?P<target>(?:[\w{}"]+\.)?[\w{}"]+)', re.I)
LITERAL = re.compile(r'//[^\n]*|/\*.*?\*/|r(?P<marks>#+)".*?"(?P=marks)|"(?:\\.|[^"\\])*"', re.S)


def formal_constructors(source):
    match = re.search(r'^data Body : Set where\s*\n(.*?)(?=\n\S)', source, re.M | re.S)
    if not match:
        raise ValueError('expected one formal Body declaration')
    result = []
    for line in match.group(1).splitlines():
        if not line.strip():
            continue
        fields = re.fullmatch(r'\s*([A-Za-z0-9_ ]+)\s*:.*', line)
        if not fields:
            raise ValueError('unsupported formal Body declaration: ' + line)
        result.extend(fields.group(1).split())
    if len(result) != len(set(result)):
        raise ValueError('duplicate formal Body constructor')
    return result


def writes(source):
    for literal in LITERAL.finditer(source):
        value = literal.group()
        if value.startswith('/'):
            continue
        value = value.replace('\\"', '"')
        for match in STATEMENT.finditer(value):
            if match[0].lower().startswith('update') and not re.match(
                    r'\s+(?:AS\s+\w+\s+)?SET\b', value[match.end():], re.I):
                continue
            # FOR UPDATE locks and conflict actions do not start statements.
            prefix = value[:match.start()].rstrip().upper()
            if re.search(r'\b(?:FOR|DO|NO KEY)$', prefix):
                continue
            line = source.count('\n', 0, literal.start()) + value.count('\n', 0, match.start()) + 1
            yield line, match['target'].strip('"').replace('"', '')


def rust_sites():
    found = {}
    for path in sorted((ROOT / 'crates').glob('*/src/**/*.rs')):
        if path.stem == 'tests' or 'tests' in path.parts or path.stem.endswith(('_tests', '_test')):
            continue
        rel = str(path.relative_to(ROOT))
        for number, target in writes(path.read_text()):
            if (rel, number) in found:
                raise ValueError(f'multiple writes on {rel}:{number}')
            found[rel, number] = target
    return found


def check_target(source, number, target, entry):
    table, template = entry['table'], entry.get('template')
    lines = source.splitlines()
    if target == '{table}' and template == 'table':
        prefix = '\n'.join(lines[:number - 1]).rsplit('fn ', 1)[-1]
        bindings = re.findall(r'let table = (\w+)\(', prefix)
        helper = {'chunks': 'chunks_ref', 'selection_maintenance': 'table',
                  'checkouts': 'checkouts_table'}.get(table)
        if helper and bindings and bindings[-1] == helper:
            body = source.split('fn ' + helper + '(', 1)[-1].split('\n}', 1)[0]
            if re.search(r'\.' + re.escape(table) + r'\b', body.replace('"', '').replace('\\', '')):
                return
    elif template:
        if target == '{' + template + '}.' + table:
            return
    elif target in ('{}', '{chunks}'):
        args = '\n'.join(lines[number:number + 6])
        first = re.search(r'qualified\(schema, "(\w+)"\)', args)
        if first and first[1] == table and (target == '{}' or table == 'chunks'):
            return
    elif target in (table, 'public.' + table):
        return
    raise ValueError(f'unexpected write target {target} for {entry}')


def _verify(constructors, manifest, found):
    if manifest.get('schema') != 1:
        raise ValueError('unsupported manifest schema')
    formal = manifest['formal']
    physical = manifest['physical']
    if set(physical.values()) - set(formal):
        raise ValueError('physical mapping names unknown formal categories')

    missing = [c for c in constructors if c not in formal]
    if set(formal) - set(constructors):
        raise ValueError("extra formal entries")
    if missing:
        raise ValueError('formal constructors without manifest entries: ' + ', '.join(missing))
    for name, entry in formal.items():
        if entry.get('status') not in STATUSES:
            raise ValueError(f'unsupported status for {name}: {entry.get("status")}')
        if entry['status'] == 'mapped' and not entry.get('realization'):
            raise ValueError(f'mapped category {name} lacks a realization')
        if entry['status'] == 'local' and entry.get('sites'):
            raise ValueError(f'{entry["status"]} category {name} lists Rust sites')

    declared = {(entry['file'], entry['line']): entry for entry in manifest.get('sites', [])}
    if len(declared) != len(manifest.get('sites', [])):
        raise ValueError('duplicate manifest site')
    missing = sorted(set(found) - set(declared))
    if missing:
        raise ValueError('undeclared persistent write statements: ' +
                         ', '.join(f'{f}:{n}' for f, n in missing))
    sources = {}
    for key, entry in declared.items():
        if key not in found:
            raise ValueError(f'manifested site {key[0]}:{key[1]} no longer has a write statement')
        if key[0] not in sources:
            sources[key[0]] = (ROOT / key[0]).read_text()
        check_target(sources[key[0]], key[1], found[key], entry)
    site_tables = {entry['table'] for entry in declared.values() if entry.get('table')}
    unmodeled = sorted(site_tables - set(physical))
    if unmodeled:
        raise ValueError('write-site tables missing from the physical map: ' + ', '.join(unmodeled))
    for name, entry in formal.items():
        expected = [f'{f}:{n}' for (f, n), site in declared.items()
                    if physical[site['table']] == name]
        if sorted(entry.get('sites', [])) != sorted(expected):
            raise ValueError('inconsistent reverse sites for ' + name)
    print(f'{len(constructors)} formal records and {len(declared)} Rust SQL targets checked.')


def migrations(overrides=None):
    # SQL triggers have no Rust statement site. Check the reviewed invariants
    # independently, including the migration from moving-base memberships.
    required = {
        'repo/checkout_file_versions.sql': [
            "where c.indexed_at is not null and c.registration_state <> 'retired' and not exists ( select from file_deltas d where d.checkout = c.id and d.path = b.path ) union",
            "where d.version is not null and (c.indexed_at is not null or c.registration_state = 'retired')",
            'drop table file_deltas;', 'drop table base_files;'],
        'public/mutation_receipts.sql': [
            'operation_id text primary key references mcp_request_owners(operation_id)',
            'family_id uuid references repos(id) on delete cascade',
            'delete from public.mutation_receipts where family_id=new.id',
            'after update of retired_at on repos', 'execute function expire_family_mutations()'],
        'public/shared_search_slots.sql': [
            'check (search_slot between 0 and 3)',
            'create unique index mcp_active_search_slot on mcp_request_owners(search_slot)',
            'set family_id = null, search_slot = null, submitted_at = null where family_id = new.id and submitted_at is not null',
            'after update of retired_at on repos', 'execute function expire_family_searches()'],
        'repo/vector_revision.sql': [
            'after insert or update or delete or truncate on ' + table +
            ' for each statement execute function mark_vector_change()'
            for table in ('chunks', 'checkout_file_versions')],
        'repo/vector_coverage.sql': [
            "create index chunks_unusable_idx on chunks (file_version) where (embedding_state = 'embedded' and embedding is not null and public.vector_norm(embedding) > 0) is not true"],
        'repo/vector_generation.sql': ['new.vector_generation := gen_random_uuid()',
            'before insert or update on chunks for each row execute function assign_vector_generation()'],
    }
    for name, guards in required.items():
        sql = (overrides or {}).get(name, (ROOT / 'migrations' / name).read_text())
        normalized = ' '.join(re.sub(r'--[^\n]*', '', sql).lower().split())
        for guard in guards:
            if guard not in normalized:
                raise ValueError(f'{name} lost predicate {guard}')


def main():
    migrations()
    manifest = json.loads(MANIFEST.read_text(), object_pairs_hook=unique_keys)
    constructors = formal_constructors((ROOT / 'spec/Muninn/OwnedState.agda').read_text())
    _verify(constructors, manifest, rust_sites())


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('duplicate manifest key ' + repr(key))
        result[key] = value
    return result


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, json.JSONDecodeError) as error:
        print(f'Record correspondence check: {error}', file=sys.stderr)
        sys.exit(1)
