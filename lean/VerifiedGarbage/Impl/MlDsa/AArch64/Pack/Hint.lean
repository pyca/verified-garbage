module

public import VerifiedGarbage.Impl.MlKem.AArch64.Basic

/-!
# ML-DSA on AArch64: `vg_mldsa_hint_bit_pack` and `vg_mldsa_hint_bit_unpack`

They compute Algorithms 20 and 21 (the spec's `hintBitPack` and
`hintBitUnpack`). They may leak the hint, and branch and index memory on it;
each first zeroes its output, whose contents are then a function of the hint
alone. Neither reads its 32-bit argument `omega`: `ω = len - k` for
`k = hlen / 256`, which the contracts require.

Comparisons of numbers less than `2⁶³` are the sign bit of their difference
(`sub`, then `lsr` by 63), and branches test it (`cbnz`).

* `hintBitPack(h = x0, hlen = x1, omega = w2, y = x3, len = x4)`: zeroes the
  `len` bytes of `y`; then, with `x5` pointing at `y[index]`, for each of the
  `k` polynomials (`x12` counting down) and 16 coefficients at a time (`x7` =
  `j`, `x0` walking the words), stores the positions of those that are not 0
  to `y[index]`, with a branch only where a group has more than one. A group
  with none also stores a byte at the index, which may be the first of the
  counts' (`y[ω]`), so the counts are kept in `x9` and written last.
* `hintBitUnpack(y = x0, len = x1, omega = w2, h = x3, hlen = x4)`: `k` into
  `x12`, `ω` into `x2`, `y` into `x9`; zeroes the `hlen` words of `h`; then,
  with the index in `x5`, for each of the `k` polynomials (`x6` pointing at
  `y[ω + i]`, and `x3` at polynomial `i` of `h`), checks the bound
  `y[ω + i]` (in `x7`) against the index and `ω`, and sets the coefficients
  `y[index]` of the polynomial up to it (in `x10`), each after checking that
  it is at least one more than the previous one (`x11`, 0 before the first);
  then checks that the bytes from the index up to `ω` are zero. A failed
  check sets the index to 256 (more than `ω`, and than any byte), which ends
  the loop it is in and fails every later check; the return value is 1 if
  the index is at most `ω`, 0 otherwise.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Pack

open VG.AArch64
open VG.Impl.MlKem.AArch64 (mov)

/-! ## `vg_mldsa_hint_bit_pack` -/

/-- Zero the `len` bytes of `y` (48 to 96): `x2` is then `y + len - 48`. -/
def hbpZero : Prog isa :=
  .block [.add .x .x2 .x3 .x4, .subImm .x .x2 .x2 48, .vop (.movi0 .v0), .stpq .v0 .v0 .x3 0, .strq .v0 .x3 32,
    .stpq .v0 .v0 .x2 0, .strq .v0 .x2 32]

/-- `k`, the index, the counts, and the constant of `hbpMask`. -/
def hbpPro : List Instr :=
  [.lsr .x .x12 .x1 8, mov .x5 .x3, .movz .x .x9 0 0, .movz .x .x6 0x1111 0, .movk .x .x6 0x1111 1,
    .movk .x .x6 0x1111 2, .movk .x .x6 0x1111 3]

/-- Which of the 16 coefficients at `x0` are not 0: bit `4 c` of `x8`, for
coefficient `c`. -/
def hbpMask : List Instr :=
  [.vop (.movi0 .v0), .ldpq .v1 .v2 .x0 0, .ldpq .v3 .v4 .x0 32, .vop (.cmp .hi .s4 .v1 .v1 .v0),
    .vop (.cmp .hi .s4 .v2 .v2 .v0), .vop (.cmp .hi .s4 .v3 .v3 .v0), .vop (.cmp .hi .s4 .v4 .v4 .v0),
    .vop (.perm .uzp1 .b16 .v1 .v1 .v2), .vop (.perm .uzp1 .b16 .v3 .v3 .v4), .vop (.perm .uzp1 .b16 .v1 .v1 .v3),
    .vop (.shift .ushr .h8 .v1 .v1 4), .vop (.perm .uzp1 .b16 .v1 .v1 .v1), .umov .x .x8 .v1 0, .logic .and .x .x8 .x8 .x6]

/-- The lowest coefficient `c` in `x8`: `y[index] ← j + c`, the index is
incremented, and `c` leaves `x8`. If there is none, it stores a byte that is
written again later. -/
def hbpPos : List Instr :=
  [.rbit .x .x10 .x8, .clz .x .x10 .x10, .lsr .x .x15 .x10 2, .add .x .x15 .x15 .x7, .strb .x15 .x5 0,
    .lsr .x .x10 .x10 6, .sub .x .x5 .x5 .x10, .addImm .x .x5 .x5 1, .subImm .x .x10 .x8 1, .logic .and .x .x8 .x10 .x8]

/-- The 16 coefficients at `x0`. -/
def hbpGroup : Prog isa :=
  .seq (.block hbpMask) (.seq (.loop (.block hbpPos) (.nonzero .x .x8))
    (.block [.addImm .x .x0 .x0 64, .addImm .x .x7 .x7 16, .subImm .x .x10 .x7 256]))

/-- Polynomial `i`: its coefficients, then the index as the next byte of the
counts `x9`. -/
def hbpPoly : Prog isa :=
  .seq (.block [.movz .x .x7 0 0]) (.seq (.loop hbpGroup (.nonzero .x .x10))
    (.block [.sub .x .x10 .x5 .x3, .extr .x .x9 .x10 .x9 8, .subImm .x .x12 .x12 1]))

/-- The byte at the index, which is past the last position, is 0 again, and
the counts are the last `k` bytes of `y`. -/
def hbpEnd : List Instr :=
  [.movz .x .x15 0 0, .strb .x15 .x5 0, .ldr .x .x10 .x2 40, .logic .orr .x .x10 .x9 .x10, .str .x .x10 .x2 40]

def hintBitPack : Prog isa :=
  .seq hbpZero (.seq (.block hbpPro) (.seq (.loop hbpPoly (.nonzero .x .x12)) (.block hbpEnd)))

/-! ## `vg_mldsa_hint_bit_unpack` -/

/-- `k`, `ω`, `y`, and the zeroing loop's pointer and count. -/
def hbuPro : List Instr :=
  [.lsr .x .x12 .x4 8, .sub .x .x2 .x1 .x12, .lsr .x .x8 .x4 4, mov .x9 .x0, mov .x10 .x3, .vop (.movi0 .v0)]

/-- Zero the `hlen` words of `h`, 16 at a time. -/
def hbuZero : Prog isa :=
  .loop (.block [.stpq .v0 .v0 .x10 0, .stpq .v0 .v0 .x10 32, .addImm .x .x10 .x10 64, .subImm .x .x8 .x8 1])
    (.nonzero .x .x8)

def hbuInit : Prog isa := .seq (.block hbuPro) hbuZero

/-- A failed check: the index becomes 256. -/
def hbuFail : Prog isa := .block [.movz .x .x5 256 0]

/-- Set coefficient `x10` of the polynomial at `x3` (`x15` is 1), increment
the index, and remember the coefficient plus one in `x11`. -/
def hbuSet : List Instr :=
  [.lsl .x .x14 .x10 2, .add .x .x14 .x3 .x14, .str .w .x15 .x14 0, .addImm .x .x5 .x5 1,
    .addImm .x .x11 .x10 1]

/-- The coefficient `y[index]` of the polynomial: at least `x11`, or fail;
then `x10` is 1 if the index is still less than the bound `x7`. -/
def hbuCoef : Prog isa :=
  .seq (.block [.add .x .x13 .x9 .x5, .ldrb .x10 .x13 0, .sub .x .x14 .x10 .x11, .lsr .x .x14 .x14 63])
    (.seq (.ite (.nonzero .x .x14) hbuFail (.block hbuSet))
      (.block [.sub .x .x10 .x5 .x7, .lsr .x .x10 .x10 63]))

/-- The coefficients of the polynomial, while the index is less than the
bound `x7`. -/
def hbuCoefs : Prog isa :=
  .seq (.block [.movz .x .x11 0 0, .sub .x .x10 .x5 .x7, .lsr .x .x10 .x10 63])
    (.ite (.nonzero .x .x10) (.loop hbuCoef (.nonzero .x .x10)) (.block []))

/-- Polynomial `i`: the bound `y[ω + i]`, which must be at least the index
and at most `ω`, and the coefficients up to it. -/
def hbuPoly : Prog isa :=
  .seq (.block [.ldrb .x7 .x6 0, .sub .x .x10 .x7 .x5, .sub .x .x11 .x2 .x7, .logic .orr .x .x10 .x10 .x11,
      .lsr .x .x10 .x10 63])
    (.ite (.nonzero .x .x10) hbuFail hbuCoefs)

/-- The `k` polynomials, from `x6 = y + ω`; `x15` is 1 from here on. -/
def hbuMain : Prog isa :=
  .seq (.block [.movz .x .x5 0 0, .movz .x .x15 1 0, .add .x .x6 .x9 .x2])
    (.loop (.seq hbuPoly (.block [.addImm .x .x6 .x6 1, .addImm .x .x3 .x3 1024, .subImm .x .x12 .x12 1]))
      (.nonzero .x .x12))

/-- A trailing byte `y[index]`: zero, or fail. -/
def hbuTrailByte : Prog isa :=
  .seq (.block [.add .x .x13 .x9 .x5, .ldrb .x10 .x13 0])
    (.seq (.ite (.nonzero .x .x10) hbuFail (.block [.addImm .x .x5 .x5 1]))
      (.block [.sub .x .x10 .x5 .x2, .lsr .x .x10 .x10 63]))

/-- The bytes from the index up to `ω` are zero, or fail. -/
def hbuTrail : Prog isa :=
  .seq (.block [.sub .x .x10 .x5 .x2, .lsr .x .x10 .x10 63])
    (.ite (.nonzero .x .x10) (.loop hbuTrailByte (.nonzero .x .x10)) (.block []))

/-- `x0 ← 1` if the index is at most `ω`, 0 otherwise. -/
def hbuRet : List Instr := [.sub .x .x10 .x2 .x5, .lsr .x .x10 .x10 63, .logic .eor .x .x0 .x10 .x15]

def hintBitUnpack : Prog isa := .seq hbuInit (.seq hbuMain (.seq hbuTrail (.block hbuRet)))

end VG.Impl.MlDsa.AArch64.Pack
