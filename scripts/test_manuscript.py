"""Check the current manuscript bytes against README.md, without Lean."""
from hashlib import sha256
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ('paper/paper.lyx', 'paper/paper.tex')


class ManuscriptTests(unittest.TestCase):
    def test_current_source_hashes(self):
        readme = (ROOT / 'README.md').read_text(encoding='utf-8')
        for path in SOURCES:
            with self.subTest(path=path):
                rows = re.findall(
                    rf'^\|\s*{re.escape(path)}\s*\|([^|\n]*)\|\s*$',
                    readme, re.M,
                )
                self.assertEqual(len(rows), 1, f'Expected exactly one README hash for {path}')
                match = re.fullmatch(r'\s*`([0-9a-f]{64})`\s*', rows[0])
                self.assertIsNotNone(match, f'Invalid SHA-256 in README for {path}')
                actual = sha256((ROOT / path).read_bytes()).hexdigest()
                self.assertEqual(actual, match[1], f'Stale README SHA-256 for {path}')


if __name__ == '__main__':
    unittest.main(verbosity=2)
