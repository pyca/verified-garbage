"""Tests `lean_unique_decls.lean` on small modules (no Lake build).

Run with the repository's Lean toolchain installed; skipped without it.
"""

import pathlib
import shutil
import subprocess
import tempfile
import unittest

HELPER = pathlib.Path(__file__).resolve().with_name("lean_unique_decls.lean")
LEAN = shutil.which("lean")
# Lean takes its toolchain from here.
PROJECT = HELPER.parent.parent / "lean"


@unittest.skipUnless(LEAN, "Lean toolchain is not installed")
class UniqueDecls(unittest.TestCase):
    def clashes(self, *texts):
        """The names the check reports of modules `A`, `B`, … with `texts`."""
        lean = subprocess.run([LEAN, "--print-prefix"], cwd=PROJECT, capture_output=True,
                              text=True, check=True).stdout.strip() + "/bin/lean"
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in zip("ABC", texts):
                pathlib.Path(tmp, name + ".lean").write_text("module\n\n@[expose] public section\n" + text)
                subprocess.run([lean, name + ".lean", "-o", name + ".olean"], cwd=tmp, check=True)
            r = subprocess.run([lean, "--run", HELPER, "."], cwd=tmp, capture_output=True, text=True)
        names = [line.split()[0] for line in r.stdout.splitlines()]
        self.assertEqual(r.returncode, 1 if names else 0, r.stderr)
        return names

    def test_definitions(self):
        self.assertEqual(self.clashes("def x := 1\n", "def x := 1\n", "def y := 1\n"), ["x"])

    def test_private_definitions(self):
        self.assertEqual(self.clashes("private def x := 1\n", "private def x := 2\n"), [])

    def test_unexposed_definitions(self):
        """Each module exports an axiom of the same type."""
        self.assertEqual(self.clashes("@[no_expose] def x : Nat := 1\n",
                                      "@[no_expose] def x : Nat := 2\n"), ["x"])

    def test_axioms(self):
        self.assertEqual(self.clashes("axiom x : Nat\n", "axiom x : Nat\n"), ["x"])

    def test_theorems(self):
        self.assertEqual(self.clashes("theorem x : True := trivial\n",
                                      "theorem x : True := id trivial\n"), [])
        self.assertEqual(self.clashes("theorem x : True := trivial\n",
                                      "theorem x : 1 = 1 := rfl\n"), ["x"])


if __name__ == "__main__":
    unittest.main()
