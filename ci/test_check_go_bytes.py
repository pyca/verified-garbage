"""Tests of ci/check_go_bytes.py: reading `go tool asm -S`'s listing and the
noted copies, and comparing each noted line's bytes with Go's."""

import unittest

import check_go_bytes as g

# A listing as `go tool asm -S` prints it: two instructions of line 3, one of
# line 4 (a call, with its relocation), one of line 5, then the bytes.
LISTING = """\
f STEXT static nosplit asm size=12 align=0x40 args=0x0 locals=0x0 funcid=0x0
\t0x0000 00000 (vg_amd64.s:2)\tTEXT\tf<>(SB), NOSPLIT|NOFRAME|STATIC, $0-0
\t0x0000 00000 (vg_amd64.s:3)\tBYTE\t$72
\t0x0001 00001 (vg_amd64.s:3)\tBYTE\t$137
\t0x0002 00002 (vg_amd64.s:4)\tCALL\tg<>(SB)
\t0x0007 00007 (vg_amd64.s:5)\tCALL\tR11
\t0x000a 00010 (vg_amd64.s:6)\tRET
\t0x0000 48 89 e8 00 00 00 00 41 ff d3 c3 00              H.....A.....
\trel 3+4 t=R_CALL g+0
\trel 8+0 t=R_CALLIND +0
T SRODATA static size=8 align=0x0
\t0x0000 01 02 03 04 05 06 07 08                          ........
"""


class Listing(unittest.TestCase):
    def test_reads_functions_only(self):
        funcs, errors = g.parse_listing(LISTING, "vg_amd64.s")
        self.assertEqual(errors, [])
        self.assertEqual([f.name for f in funcs], ["f"])
        f = funcs[0]
        self.assertEqual(bytes(f.code), bytes.fromhex("4889e80000000041ffd3c300"))
        self.assertEqual(f.rels, [(3, 4), (8, 0)])

    def test_size_and_source(self):
        text = LISTING.replace("size=12", "size=13").replace("(vg_amd64.s:5)", "(other.s:5)")
        _, errors = g.parse_listing(text, "vg_amd64.s")
        self.assertEqual(len(errors), 2)

    def test_line_ranges(self):
        (f,), _ = g.parse_listing(LISTING, "vg_amd64.s")
        ranges, errors = g.line_ranges(f)
        self.assertEqual(errors, [])
        self.assertEqual(ranges, {2: (0, 0), 3: (0, 2), 4: (2, 7), 5: (7, 10), 6: (10, 12)})

    def test_lines_not_together(self):
        (f,), _ = g.parse_listing(LISTING.replace("(vg_amd64.s:6)", "(vg_amd64.s:3)"), "vg_amd64.s")
        _, errors = g.line_ranges(f)
        self.assertEqual(len(errors), 1)


class Check(unittest.TestCase):
    def funcs(self):
        return g.parse_listing(LISTING, "vg_amd64.s")[0]

    def test_match_with_padding_after_the_last(self):
        n, errors = g.check(self.funcs(), {3: bytes.fromhex("4889"), 6: b"\xc3"}, "x")
        self.assertEqual((n, errors), (2, []))

    def test_other_bytes(self):
        _, errors = g.check(self.funcs(), {3: bytes.fromhex("4989")}, "x")
        self.assertIn("Go wrote 4889", errors[0])

    def test_padding_only_zeros_and_only_at_the_end(self):
        _, errors = g.check(self.funcs(), {3: b"\x48"}, "x")
        self.assertEqual(len(errors), 1)
        text = LISTING.replace("c3 00 ", "c3 cc ")
        _, errors = g.check(g.parse_listing(text, "vg_amd64.s")[0], {6: b"\xc3"}, "x")
        self.assertEqual(len(errors), 1)

    def test_relocation_in_a_noted_line(self):
        _, errors = g.check(self.funcs(), {4: bytes.fromhex("e800000000")}, "x")
        self.assertIn("relocation", errors[0])

    def test_marker_relocation_changes_nothing(self):
        n, errors = g.check(self.funcs(), {5: bytes.fromhex("41ffd3")}, "x")
        self.assertEqual((n, errors), (1, []))

    def test_noted_line_not_in_listing(self):
        _, errors = g.check(self.funcs(), {9: b"\x90"}, "x")
        self.assertIn("no instruction", errors[0])


class Notes(unittest.TestCase):
    TEXT = "TEXT f<>(SB)\n\tBYTE $0x48\t// mov\n\tRET\n"

    def test_notes_of_the_same_file(self):
        noted = "TEXT f<>(SB)\n\tBYTE $0x48\t// mov\t// =48\n\tRET\t// =c3\n"
        out, errors = g.notes(noted, self.TEXT, "x")
        self.assertEqual(errors, [])
        self.assertEqual(out, {2: b"\x48", 3: b"\xc3"})

    def test_copy_of_another_file(self):
        noted = "TEXT f<>(SB)\n\tBYTE $0x49\t// mov\t// =48\n\tRET\t// =c3\n"
        _, errors = g.notes(noted, self.TEXT, "x")
        self.assertEqual(errors, ["x:2: not the line of its noted copy without its note"])
        _, errors = g.notes(noted + "\tRET\n", self.TEXT, "x")
        self.assertIn("lines, its noted copy", errors[0])


if __name__ == "__main__":
    unittest.main()
