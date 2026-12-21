import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "muninn-setup"))
from search_quality import Quality


class SearchQuality(unittest.TestCase):
    def test_macro_average_and_empty(self):
        q = Quality()
        q.semantic([], [])
        self.assertFalse(q.report()["recall_pass"])
        q.semantic(range(10), range(9))
        self.assertFalse(q.report()["recall_pass"])
        q.semantic([1], [1])
        self.assertTrue(q.report()["recall_pass"])
        q.semantic([1, 2], [1])
        self.assertFalse(q.report()["recall_pass"])

    def test_bad_pages(self):
        for actual in ([], [1, 1], [1, 2, 3]):
            with self.assertRaises(ValueError):
                Quality().semantic([1, 2], actual)

    def test_hybrid_uses_declarations(self):
        q = Quality()
        q.hybrid(0, [{"content": "pub fn orbitscopeprobe()"}], 210)
        q.hybrid(1, [{"content": "pub fn orbit101code10()"}], 210)
        q.hybrid(19, [], 210)
        self.assertEqual((q.judged, q.successes), (2, 1))
