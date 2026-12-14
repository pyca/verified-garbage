"""What `filter_acvp_vectors.py` keeps of an ACVP file; no network."""

import hashlib
import json
import pathlib
import tempfile
import unittest
from unittest import mock

import filter_acvp_vectors

FILTER = {
    "script": "ci/filter_acvp_vectors.py",
    "parameter_sets": ["SLH-DSA-SHAKE-128s", "SLH-DSA-SHA2-128s"],
    "signature_interface": "external",
    "pre_hash": "pure",
}

UPSTREAM = {
    "vsId": 53,
    "algorithm": "SLH-DSA",
    "mode": "sigGen",
    "isSample": True,
    "testGroups": [
        {"tgId": 1, "parameterSet": "SLH-DSA-SHAKE-128s", "tests": [{"tcId": 1}]},
        {"tgId": 2, "parameterSet": "SLH-DSA-SHAKE-192s", "tests": [{"tcId": 2}]},
        {"tgId": 3, "parameterSet": "SLH-DSA-SHA2-128s", "signatureInterface": "external",
         "preHash": "pure", "tests": [{"tcId": 3}]},
        {"tgId": 4, "parameterSet": "SLH-DSA-SHA2-128s", "signatureInterface": "external",
         "preHash": "preHash", "tests": [{"tcId": 4}]},
        {"tgId": 5, "parameterSet": "SLH-DSA-SHAKE-128s", "signatureInterface": "internal",
         "preHash": "none", "tests": [{"tcId": 5}]},
    ],
}


class Filter(unittest.TestCase):
    def test_keeps_whole_groups_of_the_filter(self):
        out = filter_acvp_vectors.filtered(UPSTREAM, FILTER)
        self.assertEqual([g["tgId"] for g in out["testGroups"]], [1, 3])
        self.assertEqual(out["testGroups"][1], UPSTREAM["testGroups"][2])
        # Every other top-level field, unchanged and in its order.
        self.assertEqual(list(out), list(UPSTREAM))
        self.assertEqual({k: v for k, v in out.items() if k != "testGroups"},
                         {k: v for k, v in UPSTREAM.items() if k != "testGroups"})

    def test_render_is_deterministic(self):
        out = filter_acvp_vectors.filtered(UPSTREAM, FILTER)
        text = filter_acvp_vectors.render(out)
        self.assertTrue(text.endswith("}\n"))
        self.assertEqual(text, json.dumps(out, indent=2) + "\n")
        self.assertEqual(json.loads(text), out)


class Main(unittest.TestCase):
    def run_main(self, *flags, sha=None, vendored=None):
        data = json.dumps(UPSTREAM).encode()
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "upstream.json").write_bytes(data)
            src = d / "src.toml"
            src.write_text(
                'name = "x"\ndirectories = ["acvp/X"]\n'
                'url = "https://example.invalid/X/internalProjection.json"\n'
                f'sha256 = "{sha or hashlib.sha256(data).hexdigest()}"\nretrieved = 2026-01-01\n'
                '[filter]\nscript = "ci/filter_acvp_vectors.py"\n'
                'parameter_sets = ["SLH-DSA-SHAKE-128s", "SLH-DSA-SHA2-128s"]\n'
                'signature_interface = "external"\npre_hash = "pure"\n'
            )
            dest = d / "vectors" / "acvp" / "X" / "internalProjection.json"
            if vendored is not None:
                dest.parent.mkdir(parents=True)
                dest.write_text(vendored)
            with mock.patch.object(filter_acvp_vectors, "ROOT", d), \
                    mock.patch.object(filter_acvp_vectors, "VECTORS", d / "vectors"), \
                    mock.patch.object(filter_acvp_vectors, "download", side_effect=AssertionError("network")), \
                    mock.patch("sys.stdout"), mock.patch("sys.stderr"):
                code = filter_acvp_vectors.main([*flags, "--from", str(d / "upstream.json"), str(src)])
            return code, dest.read_text() if dest.is_file() else None

    def test_writes_then_checks(self):
        code, text = self.run_main()
        self.assertEqual(code, 0)
        self.assertEqual([g["tgId"] for g in json.loads(text)["testGroups"]], [1, 3])
        self.assertEqual(self.run_main("--check", vendored=text), (0, text))

    def test_check_fails_on_a_difference(self):
        _, text = self.run_main()
        self.assertEqual(self.run_main("--check", vendored=text.replace("53", "54"))[0], 1)
        self.assertEqual(self.run_main("--check")[0], 1)

    def test_wrong_sha256_writes_nothing(self):
        self.assertEqual(self.run_main(sha="0" * 64), (1, None))


if __name__ == "__main__":
    unittest.main()
