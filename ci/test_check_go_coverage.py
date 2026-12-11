import os
import tempfile
import unittest

from check_go_coverage import check

SOURCE = """package p

func f(ok bool) int {
	if !ok {
		// NO-COVERAGE-START
		panic("no")
		// NO-COVERAGE-END
	}
	return 1
}

func g() int {
	return 2
}
"""


class Coverage(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        d = self.dir.name
        with open(os.path.join(d, "go.mod"), "w") as f:
            f.write("module example.com/m\n\ngo 1.26\n")
        os.mkdir(os.path.join(d, "p"))
        with open(os.path.join(d, "p", "p.go"), "w") as f:
            f.write(SOURCE)

    def tearDown(self):
        self.dir.cleanup()

    def profile(self, *lines):
        path = os.path.join(self.dir.name, "cov.txt")
        with open(path, "w") as f:
            f.write("mode: set\n" + "".join(f"example.com/m/p/p.go:{l}\n" for l in lines))
        return path

    def test_complete(self):
        # The panic's block, between the markers, does not count.
        p = self.profile("3.27,4.9 1 1", "6.3,6.14 1 0", "9.2,9.10 1 1", "12.12,14.2 1 1")
        self.assertEqual(check(p, self.dir.name), (3, 3, []))

    def test_missed(self):
        p = self.profile("3.27,4.9 1 1", "6.3,6.14 1 0", "9.2,9.10 1 1", "12.12,14.2 1 0")
        total, covered, missed = check(p, self.dir.name)
        self.assertEqual((total, covered), (3, 2))
        self.assertEqual(missed, [os.path.join(self.dir.name, "p/p.go") + ":12-14"])

    def test_merged_runs(self):
        # A block that one run covers is covered.
        p = self.profile("12.12,14.2 1 0", "12.12,14.2 1 3")
        self.assertEqual(check(p, self.dir.name), (1, 1, []))

    def test_block_outside_markers(self):
        # A block reaching past the markers counts.
        p = self.profile("4.9,8.2 1 0")
        self.assertEqual(check(p, self.dir.name)[2], [os.path.join(self.dir.name, "p/p.go") + ":4-8"])


if __name__ == "__main__":
    unittest.main()
