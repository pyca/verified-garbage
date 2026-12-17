"""Tests of ci/check_lean_headers.py, and of what ci/audit_base.py takes from it."""

import json
import pathlib
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import audit_base
import check_lean_headers
from check_lean_headers import Import


def answer(*files):
    """A `subprocess.run` that answers as `lean --deps-json` does: for each
    file whether it is a module, and its imports (module, exported, meta, all)."""
    def run(args, **_):
        assert args[:2] == ["lean", "--deps-json"], args
        out = {"imports": [
            {"errors": [], "result": {"isModule": module, "imports": [
                dict(zip(("module", "isExported", "isMeta", "importAll"), i)) for i in imports]}}
            for module, imports in files]}
        return subprocess.CompletedProcess(args, 0, json.dumps(out), "")
    return patch.object(check_lean_headers.subprocess, "run", run)


class Read(unittest.TestCase):
    def test_read(self):
        a, b = pathlib.Path("A.lean"), pathlib.Path("B.lean")
        with answer((True, [("Init", True, False, False), ("M.A", True, True, False), ("M.B", False, False, True)]),
                    (False, [("Init", True, False, False), ("M.A", True, False, False)])):
            # `Init` is implicit, and a file that is not a module has no `public`.
            self.assertEqual(check_lean_headers.read([a, b]), {
                a: [Import("M.A", True, True, False), Import("M.B", False, False, True)],
                b: [Import("M.A", False, False, False)]})

    def test_files_lean_cannot_read(self):
        for out in ({"imports": []}, {"imports": [{"errors": ["unexpected token"]}]}):
            with patch.object(check_lean_headers.subprocess, "run",
                              lambda args, out=out, **_: subprocess.CompletedProcess(args, 0, json.dumps(out), "")):
                with self.assertRaises(SystemExit):
                    check_lean_headers.read([pathlib.Path("A.lean")])

    def test_project_files(self):
        with tempfile.TemporaryDirectory() as d:
            lean = pathlib.Path(d)
            for f in ("Emit.lean", "VerifiedGarbage/A.lean", "Other/B.lean", ".lake/packages/mathlib/C.lean"):
                (lean / f).parent.mkdir(parents=True, exist_ok=True)
                (lean / f).write_text("")
            self.assertEqual([p.relative_to(lean).as_posix() for p in check_lean_headers.project_files(lean)],
                             ["Emit.lean", "Other/B.lean", "VerifiedGarbage/A.lean"])


class Unwritten(unittest.TestCase):
    A, B = Import("M.A", False, False, False), Import("M.B", False, False, False)

    def test_lines(self):
        text = ("/- Copyright. -/\nmodule\n\npublic import M.A\npublic meta import M.A\n"
                "import M.B -- shake: keep\nmeta import all M.«c d»\n")
        self.assertEqual(check_lean_headers.unwritten(text, [
            Import("M.A", True, False, False), Import("M.A", True, True, False), self.B]), [])

    def test_imports_the_text_hides(self):
        for text in ("/- -/ import M.A\nimport M.B\n", "import M.B import M.A\nimport M.B\n",
                     "import\n  M.A\nimport M.B\n", "import M.B\nimport M.A/- -/\n", "module import M.A\nimport M.B\n",
                     # As other than it is.
                     "public import M.A\nimport M.B\n", "import all M.A\nimport M.B\n"):
            self.assertEqual(check_lean_headers.unwritten(text, [self.A, self.B]), [self.A], text)


@unittest.skipUnless(shutil.which("lean"), "Lean toolchain is not installed")
class Lean(unittest.TestCase):
    """What Lean itself reads of the headers the text hides."""

    def test_read(self):
        with tempfile.TemporaryDirectory() as d:
            path = pathlib.Path(d) / "A.lean"
            path.write_text("module\n/- -/ import M.A\npublic meta import M.B import all\n  M.C\n/-! import M.D -/\n")
            imports = check_lean_headers.read([path])[path]
            self.assertEqual(imports, [Import("M.A", False, False, False), Import("M.B", True, True, False),
                                       Import("M.C", False, False, True)])
            self.assertEqual(check_lean_headers.unwritten(path.read_text(), imports), sorted(imports))


class AuditBase(unittest.TestCase):
    def test_is_project(self):
        # As `isProjectModule` (TCB/AuditRecords.lean): a module it takes for
        # Lean's must be in the base, whatever its name starts with.
        for m in ("VerifiedGarbage.TCB.Rust", "VerifiedGarbageTest.Print", "VerifiedGarbage"):
            self.assertTrue(audit_base.is_project(m), m)
        for m in ("Mathlib.Data.Nat.Basic", "VerifiedGarbageAuditBase", "VerifiedGarbageOther.A"):
            self.assertFalse(audit_base.is_project(m), m)

    def test_base_imports(self):
        files = {pathlib.Path("A.lean"): [Import("MathlibTest.Util.PrintSorries", False, False, False),
                                          Import("VerifiedGarbage.B", True, False, False)],
                 pathlib.Path("B.lean"): [Import("Lean", False, True, False)]}
        with patch.object(check_lean_headers, "read", lambda paths: files):
            self.assertEqual(audit_base.base_imports(), ["Lean", "MathlibTest.Util.PrintSorries"])


if __name__ == "__main__":
    unittest.main()
