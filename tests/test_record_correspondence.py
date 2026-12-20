"""Negative checks for the mechanical record-correspondence comparison."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('check_record_correspondence', ROOT / 'scripts/check_record_correspondence.py')
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)


class CorrespondenceCheck(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest_path = ROOT / 'spec/RECORD-CORRESPONDENCE.json'
        cls.agda = (ROOT / 'spec/Muninn/OwnedState.agda').read_text()
        cls.manifest = json.loads(cls.manifest_path.read_text())

    def test_current_sources(self):
        check.main()

    def test_missing_formal_entry_is_rejected(self):
        changed = copy.deepcopy(self.manifest)
        del changed['formal']['chunk']
        with self.assertRaises(ValueError):
            check.main_with(changed)

    def test_unknown_write_table_is_rejected(self):
        changed = copy.deepcopy(self.manifest)
        del changed['physical']['mcp_usage']
        with self.assertRaises(ValueError):
            check.main_with(changed)

    def test_missing_site_is_rejected(self):
        changed = copy.deepcopy(self.manifest)
        changed['sites'] = [s for s in changed['sites'] if s['file'] != 'crates/core/src/knowledge.rs']
        with self.assertRaises(ValueError):
            check.main_with(changed)

    def test_wrong_site_table_is_rejected(self):
        changed = copy.deepcopy(self.manifest)
        for site in changed['sites']:
            if site['file'] == 'crates/mcp/src/main.rs':
                site['table'] = 'repos'
        with self.assertRaises(ValueError):
            check.main_with(changed)

    def test_unknown_category_even_when_other_categories_are_absent(self):
        changed = copy.deepcopy(self.manifest)
        changed['physical']['repos'] = 'invented'
        with self.assertRaisesRegex(ValueError, 'unknown formal'):
            check.main_with(changed)

    def test_reverse_sites_cannot_drift(self):
        changed = copy.deepcopy(self.manifest)
        changed['formal']['note']['sites'].pop()
        with self.assertRaisesRegex(ValueError, 'reverse sites'):
            check.main_with(changed)

    def test_wrong_schema_target_beside_correct_name(self):
        entry = {'template': 's', 'table': 'chunks'}
        with self.assertRaisesRegex(ValueError, 'unexpected write'):
            check.check_target('DELETE FROM {s}.checkouts /* chunks */', 1, '{s}.checkouts', entry)

    def test_quoted_lowercase_and_multiline_sql(self):
        self.assertEqual(list(check.writes('r#"delete from "public"."repos""#')), [(1, 'public.repos')])
        self.assertEqual(list(check.writes('"insert into\nknowledge values (1)"')), [(1, 'knowledge')])

    def test_deleting_tombstone_filter_fails(self):
        file = 'repo/checkout_file_versions.sql'
        sql = (ROOT / 'migrations' / file).read_text()
        with self.assertRaises(ValueError):
            check.migrations({file: sql.replace('d.version IS NOT NULL', 'true')})

    def test_statuses_are_valid(self):
        for name, entry in self.manifest['formal'].items():
            self.assertIn(entry['status'], check.STATUSES, name)


def main_with(manifest):
    constructors = check.formal_constructors(
        (ROOT / 'spec/Muninn/OwnedState.agda').read_text())
    check._verify(constructors, manifest, check.rust_sites())


check.main_with = main_with

if __name__ == '__main__':
    unittest.main()
