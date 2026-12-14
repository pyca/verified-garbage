"""What `check_vectors.py` accepts of a source with a `[filter]` table; no network."""

import json
import pathlib
import tempfile
import unittest
from unittest import mock

import check_vectors

GOOD = {
    "script": "ci/filter_acvp_vectors.py",
    "parameter_sets": ["SLH-DSA-SHAKE-128s"],
    "signature_interface": "external",
    "pre_hash": "pure",
}


class Filter(unittest.TestCase):
    def errors(self, flt, groups=()):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "ci").mkdir()
            (d / "ci" / "filter_acvp_vectors.py").write_text("")
            (d / "vectors" / "acvp").mkdir(parents=True)
            (d / "vectors" / "acvp" / "f.json").write_text(json.dumps({"testGroups": list(groups)}))
            with mock.patch.object(check_vectors, "REPO", d), \
                    mock.patch.object(check_vectors, "ROOT", d / "vectors"):
                return check_vectors.check_filter("s.toml", {"directories": ["acvp"], "filter": flt})

    def test_good(self):
        groups = [{"tgId": 1, "parameterSet": "SLH-DSA-SHAKE-128s"},
                  {"tgId": 2, "parameterSet": "SLH-DSA-SHAKE-128s", "signatureInterface": "external",
                   "preHash": "pure"}]
        self.assertEqual(self.errors(GOOD, groups), [])

    def test_missing_script(self):
        self.assertEqual(len(self.errors(dict(GOOD, script="ci/nothing.py"))), 1)

    def test_parameter_sets(self):
        for bad in ([], "SLH-DSA-SHAKE-128s", [1], None):
            self.assertEqual(len(self.errors(dict(GOOD, parameter_sets=bad))), 1, bad)

    def test_groups_the_filter_drops(self):
        for g in ({"tgId": 1, "parameterSet": "SLH-DSA-SHAKE-192s"},
                  {"tgId": 1, "parameterSet": "SLH-DSA-SHAKE-128s", "signatureInterface": "internal"},
                  {"tgId": 1, "parameterSet": "SLH-DSA-SHAKE-128s", "preHash": "preHash"}):
            self.assertEqual(len(self.errors(GOOD, [g])), 1, g)

    def test_not_json(self):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "ci").mkdir()
            (d / "ci" / "filter_acvp_vectors.py").write_text("")
            (d / "vectors" / "acvp").mkdir(parents=True)
            (d / "vectors" / "acvp" / "f.json").write_text("{")
            with mock.patch.object(check_vectors, "REPO", d), \
                    mock.patch.object(check_vectors, "ROOT", d / "vectors"):
                errors = check_vectors.check_filter("s.toml", {"directories": ["acvp"], "filter": GOOD})
        self.assertEqual(len(errors), 1)


if __name__ == "__main__":
    unittest.main()
