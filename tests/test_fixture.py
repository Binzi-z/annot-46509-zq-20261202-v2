import json
from pathlib import Path
import unittest

class SyntheticFixture(unittest.TestCase):
    def test_seed_metadata(self):
        self.assertTrue(json.loads(Path("fixture.json").read_text(encoding="utf-8"))["synthetic"])
        self.assertTrue(Path("task/PROMPT.txt").read_text(encoding="utf-8").strip())
