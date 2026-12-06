module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Poly

/-!
# ML-KEM on PPC64LE: `ByteEncode₁₂`, `ByteDecode₁₂`, `SamplePolyCBD₂` and the encapsulation key check

Each function is a loop with a straight-line body over its input, counted
down to zero, using only volatile registers and no stack. In the scalar
ones, as on 32-bit ARM (`Impl/MlKem/Arm/Poly.lean`), fields of bytes are
extracted with pairs of shifts, as the model has no masking instructions.

* `vg_mlkem_encode12(f = r3, out = r4)`: on vectors, thirty-two
  coefficients at a time (below, "`ByteEncode₁₂`, thirty-two coefficients at
  a time"), with constants from `VG_MLKEM_ENCODE12_PPC64LE_TABLE`; it
  restores the link register `adrSym` writes.
* `vg_mlkem_decode12(b = r3, f = r4)`: on vectors, forty-eight bytes at a
  time (below, "`ByteDecode₁₂`, forty-eight bytes at a time"), with
  constants from `VG_MLKEM_DECODE12_PPC64LE_TABLE`; it restores the link
  register `adrSym` writes.
* `vg_mlkem_cbd2(b = r3, f = r4)`: on vectors, sixteen bytes at a time
  (below, "`SamplePolyCBD₂`, sixteen bytes at a time"), with tables from
  the constants `VG_MLKEM_CBD2_PPC64LE_TABLE`; it restores the link
  register `adrSym` writes.
* `vg_mlkem768_check_ek(ek = r3)`: counts, in `r5`, the 12-bit fields of
  `ek[0 : 1152]` that are at least `q` (the sign bit of `3328 - F`), and
  returns 1 if there are none: `1 - ((0 - n) >> 63)`.

Every address is a pointer plus a constant, and every branch depends on a
counter: only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.MlKem.PPC64LE

open VG.PPC64LE

/-! ## `SamplePolyCBD₂`, sixteen bytes at a time

A coefficient depends only on its nibble `n`: it is `cbdC n`, below `q`, in
two bytes. Of sixteen bytes in `v10` (`lxvd2x`: byte `j` of the input is the
register's byte `lxPos j`), `v10` keeps the low nibbles and `v11` the high
ones (a shift of halfwords by 4, then each byte masked to its low 4 bits). For
each of four groups of eight coefficients, `vperm` gathers the nibble of
each coefficient into both bytes of a halfword (`cbdCg`), the low byte with
bit 4 set (`vor`), and a second `vperm` looks the bytes up in the tables of
`cbdC n`'s high bytes (`v0`) and low bytes (`v1`), the halfword's high and low
bytes. The products of the even and odd halfwords by 1 (`vmuleuh`,
`vmulouh`) widen them to the words of two rows of four coefficients, in the
order `stxvd2x` stores (`cbdTau`).

Every address is a pointer plus a constant and the only branch depends on
the count, so only the pointers can affect timing; `vperm` takes the same
time whatever its control. -/

/-- The coefficient of `SamplePolyCBD₂` of the nibble `n`: `x - y` modulo
`q`, with `x` and `y` the numbers of bits set in its low and high halves. -/
def cbdC (n : Nat) : Nat := (n % 2 + n / 2 % 2 + 3329 - (n / 4 % 2 + n / 8 % 2)) % 3329

/-- The byte of a vector register (from the most significant) that `lxvd2x`
loads byte `j` of memory into. -/
def lxPos (j : Nat) : Nat := if j < 8 then 7 - j else 23 - j

/-- The coefficient, of a group's eight, in halfword `t` of the vector the
group looks up: the even halfwords are the first row's words, the odd ones
the second's, each in `stxvd2x`'s order of words (1, 0, 3, 2). -/
def cbdTau (t : Nat) : Nat := [1, 5, 0, 4, 3, 7, 2, 6].getD t 0

/-- Byte `b` of group `k`'s gather: the byte of `v10` (below 16) or `v11`
holding the nibble of coefficient `8k + cbdTau (b / 2)`. -/
def cbdCg (k b : Nat) : Nat :=
  (if cbdTau (b / 2) % 2 = 0 then 0 else 16) + lxPos (4 * k + cbdTau (b / 2) / 2)

/-- Doubleword `h` (0, the high one, or 1) of the vector whose byte `b`
(from the most significant) is `f b`. -/
def vdw (f : Nat → Nat) (h : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldl (fun a b => a * 256 + f (8 * h + b) % 256) 0)

/-- The vectors of the table: `cbdC`'s high and low bytes, the mask of the
low nibbles, and the four groups' gathers. -/
def cbdVecs : List (Nat → Nat) :=
  [fun n => cbdC n / 256, fun n => cbdC n % 256, fun _ => 15, cbdCg 0, cbdCg 1, cbdCg 2, cbdCg 3]

def cbdTbl : List (BitVec 64) := cbdVecs.flatMap fun f => [vdw f 0, vdw f 1]

def cbdSym : String := "VG_MLKEM_CBD2_PPC64LE_TABLE"

/-- Vector `i` of the table into `d`, through `r` (left at `16i`). -/
def cbdLd (d : VReg) (r : Reg) (i : Nat) : List Instr := [.li r (16 * i), .lxvd2xTbl d .r12 r cbdSym cbdTbl]

/-- The tables in `v0`, `v1`, the mask in `v6`, the gathers in `v2`–`v5`, 1
and 4 in every halfword of `v7` and `v8`, `0x0010` in every halfword of
`v9`; the offsets `0`, `16`, `32` and `48` in `r5`–`r8` and the count in `r9`. -/
def cbd2Head : List Instr :=
  [.mflr .r0, .adrSym .r12 cbdSym, .mtlr .r0] ++ cbdLd .v0 .r5 0 ++ cbdLd .v1 .r6 1 ++ cbdLd .v6 .r7 2 ++
    cbdLd .v2 .r8 3 ++ cbdLd .v3 .r9 4 ++ cbdLd .v4 .r9 5 ++ cbdLd .v5 .r9 6 ++
    [.vop (.splatImm false .v7 1), .vop (.splatImm false .v8 4), .vop (.shifth false .v9 .v7 .v8), .li .r9 8]

/-- A group: the gather `c`, the lookup, and its two rows stored at
`r4 + ra` and `r4 + rb`. -/
def cbdGroup (c : VReg) (ra rb : Reg) : List Instr :=
  [.vop (.perm .v12 .v10 .v11 c), .vop (.logic .or .v12 .v12 .v9), .vop (.perm .v12 .v0 .v1 .v12),
   .vop (.mulu false false .v13 .v12 .v7), .vop (.mulu true false .v14 .v12 .v7),
   .stxvd2x .v13 .r4 ra, .stxvd2x .v14 .r4 rb]

/-- Sixteen bytes: their nibbles, then four groups of eight coefficients. -/
def cbd2Body : List Instr :=
  [.lxvd2x .v10 .r3 .r5, .vop (.shifth true .v11 .v10 .v8), .vop (.logic .and .v10 .v10 .v6),
   .vop (.logic .and .v11 .v11 .v6)] ++
  cbdGroup .v2 .r5 .r6 ++ cbdGroup .v3 .r7 .r8 ++ [.addi .r4 .r4 64] ++
  cbdGroup .v4 .r5 .r6 ++ cbdGroup .v5 .r7 .r8 ++ [.addi .r4 .r4 64, .addi .r3 .r3 16, .subi .r9 .r9 1]

def cbd2 : Prog isa := .seq (.block cbd2Head) (.loop (.block cbd2Body) (.nonzero .d .r9))

/-! ## `ByteDecode₁₂`, forty-eight bytes at a time

Thirty-two coefficients from forty-eight bytes, loaded in `v11`–`v13`
(`lxvd2x`: byte `j` of the input is the register's byte `lxPos j`). Each of
eight groups stores a row of four coefficients: `vperm` gathers, into each
word, the two bytes of its coefficient, the low one in the word's lowest
byte and the high one in the three others (`d12Ctl`); the word rotated by 0
for an even coefficient, by 28 (right by 4) for an odd one, then masked to
its low 12 bits, is the field (`d12Rot`, `d12Mask`), and `min(x, x - q)`
reduces it. The words are in the order `stxvd2x` stores (1, 0, 3, 2). The
first three groups gather from `v11` and `v12`, the others from `v12` and
`v13` (`d12Off`).

Every address is a pointer plus a constant and the only branch depends on
the count, so only the pointers can affect timing. -/

/-- The first of the two registers group `k` gathers from, as a byte offset
into the forty-eight. -/
def d12Off (k : Nat) : Nat := if k < 3 then 0 else 16

/-- The byte of the pair of registers (`vperm`'s numbering) holding byte `t`
of their thirty-two. -/
def d12Idx (t : Nat) : Nat := if t < 16 then lxPos t else 16 + lxPos (t - 16)

/-- Byte `b` of group `k`'s gather: for the coefficient `u` of word `b / 4`,
in the order `stxvd2x` stores, its low byte, `3 (u / 2) + u % 2`, in the
word's lowest byte, and the next one in the others. -/
def d12Ctl (k b : Nat) : Nat :=
  let u := 4 * k + ((b / 4) ^^^ 1)
  let lo := 3 * (u / 2) + u % 2 - d12Off k
  d12Idx (if b % 4 = 3 then lo else lo + 1)

/-- The rotation of each word: 28 for the odd coefficients, in the even
words of the register. -/
def d12Rot (b : Nat) : Nat := if b % 4 = 3 ∧ b / 4 % 2 = 0 then 28 else 0

def d12Vecs : List (Nat → Nat) :=
  [d12Ctl 0, d12Ctl 1, d12Ctl 2, d12Ctl 3, d12Ctl 4, d12Ctl 5, d12Ctl 6, d12Ctl 7, d12Rot,
   fun b => [0, 0, 0x0f, 0xff].getD (b % 4) 0, fun b => [0, 0, 0x0d, 0x01].getD (b % 4) 0]

def d12Tbl : List (BitVec 64) := d12Vecs.flatMap fun f => [vdw f 0, vdw f 1]

def d12Sym : String := "VG_MLKEM_DECODE12_PPC64LE_TABLE"

/-- Vector `i` of the table into `d`, through `r` (left at `16i`). -/
def d12Ld (d : VReg) (r : Reg) (i : Nat) : List Instr := [.li r (16 * i), .lxvd2xTbl d .r12 r d12Sym d12Tbl]

/-- The gathers in `v0`–`v7`, the rotations in `v8`, `0xfff` in each word of
`v9` and `q` in each word of `v10`; the offsets `0`, `16`, `32` and `48` in
`r5`–`r8` and the count in `r9`. -/
def decode12Head : List Instr :=
  [.mflr .r0, .adrSym .r12 d12Sym, .mtlr .r0] ++ d12Ld .v0 .r5 0 ++ d12Ld .v1 .r6 1 ++ d12Ld .v2 .r7 2 ++
    d12Ld .v3 .r8 3 ++ d12Ld .v4 .r9 4 ++ d12Ld .v5 .r9 5 ++ d12Ld .v6 .r9 6 ++ d12Ld .v7 .r9 7 ++
    d12Ld .v8 .r9 8 ++ d12Ld .v9 .r9 9 ++ d12Ld .v10 .r9 10 ++ [.li .r9 8]

/-- A group: the gather `c` of `n` and `m`, the fields, reduced, stored at
`r4 + r`. -/
def d12Group (n m c : VReg) (r : Reg) : List Instr :=
  [.vop (.perm .v14 n m c), .vop (.rlw .v14 .v14 .v8), .vop (.logic .and .v14 .v14 .v9),
   .vop (.sub true .v15 .v14 .v10), .vop (.minu true .v14 .v14 .v15), .stxvd2x .v14 .r4 r]

def decode12Body : List Instr :=
  [.lxvd2x .v11 .r3 .r5, .lxvd2x .v12 .r3 .r6, .lxvd2x .v13 .r3 .r7] ++
  d12Group .v11 .v12 .v0 .r5 ++ d12Group .v11 .v12 .v1 .r6 ++ d12Group .v11 .v12 .v2 .r7 ++
  d12Group .v12 .v13 .v3 .r8 ++ [.addi .r4 .r4 64] ++
  d12Group .v12 .v13 .v4 .r5 ++ d12Group .v12 .v13 .v5 .r6 ++ d12Group .v12 .v13 .v6 .r7 ++
  d12Group .v12 .v13 .v7 .r8 ++ [.addi .r4 .r4 64, .addi .r3 .r3 48, .subi .r9 .r9 1]

def decode12 : Prog isa := .seq (.block decode12Head) (.loop (.block decode12Body) (.nonzero .d .r9))

/-! ## `ByteEncode₁₂`, thirty-two coefficients at a time

Forty-eight bytes from thirty-two coefficients, loaded as eight rows of four
words (`lxvd2x`: the words of a row are its coefficients 1, 0, 3, 2, and each
doubleword is a pair, its even coefficient in the low word). A row plus
itself rotated left by 44 in each doubleword (`vrld`, `vaddudm`) holds, in
the low three bytes of each doubleword, the pair's three bytes of
`ByteEncode₁₂`, `a + 2¹² b`, as the odd coefficient `b`, at bit 32, moves to
bit 12 and the even one, below `2¹²`, to bit 44. A `vperm` of each two rows
gathers their four pairs' twelve bytes, in order, into the first twelve
bytes of a register (`e12CtlP`), and a `vperm` of each two of those the
sixteen bytes of each of the three outputs, in the order `stxvd2x` stores
(`e12CtlO`).

Every address is a pointer plus a constant and the only branch depends on
the count, so only the pointers can affect timing. -/

/-- Byte `b` of the gather of two rows' pairs: of the first twelve, byte
`b % 3` of pair `b / 3`, in the low three bytes of its doubleword. -/
def e12CtlP (b : Nat) : Nat :=
  let s := if b < 12 then b else 0
  16 * (s / 3 / 2) + 8 * (s / 3 % 2) + 7 - s % 3

/-- Byte `b` of output `o`: byte `g = 16 o + j` of the forty-eight, with `j`
the byte of memory `stxvd2x` stores it to, which is byte `g % 12` of the
gather of group `g / 12`, the first (`o`) or the second (`o + 1`) of the
two the `vperm` reads. -/
def e12CtlO (o b : Nat) : Nat :=
  let g := 16 * o + lxPos b
  16 * (g / 12 - o) + g % 12

/-- The rotation of each doubleword, 44. -/
def e12Rot (b : Nat) : Nat := if b % 8 = 7 then 44 else 0

def e12Vecs : List (Nat → Nat) := [e12CtlP, e12CtlO 0, e12CtlO 1, e12CtlO 2, e12Rot]

def e12Tbl : List (BitVec 64) := e12Vecs.flatMap fun f => [vdw f 0, vdw f 1]

def e12Sym : String := "VG_MLKEM_ENCODE12_PPC64LE_TABLE"

/-- Vector `i` of the table into `d`, through `r` (left at `16i`). -/
def e12Ld (d : VReg) (r : Reg) (i : Nat) : List Instr := [.li r (16 * i), .lxvd2xTbl d .r12 r e12Sym e12Tbl]

/-- The gathers in `v0`–`v3`, the rotations in `v4`; the offsets `0`, `16`,
`32` and `48` in `r5`–`r8` and the count in `r9`. -/
def encode12Head : List Instr :=
  [.mflr .r0, .adrSym .r12 e12Sym, .mtlr .r0] ++ e12Ld .v0 .r5 0 ++ e12Ld .v1 .r6 1 ++ e12Ld .v2 .r7 2 ++
    e12Ld .v3 .r8 3 ++ e12Ld .v4 .r9 4 ++ [.li .r9 8]

/-- A row's pairs, `x + rotl(x, 44)`, through `v13`. -/
def e12Pair (x : VReg) : List Instr := [.vop (.rld .v13 x .v4), .vop (.add true x x .v13)]

def encode12Body : List Instr :=
  [.lxvd2x .v5 .r3 .r5, .lxvd2x .v6 .r3 .r6, .lxvd2x .v7 .r3 .r7, .lxvd2x .v8 .r3 .r8, .addi .r3 .r3 64,
   .lxvd2x .v9 .r3 .r5, .lxvd2x .v10 .r3 .r6, .lxvd2x .v11 .r3 .r7, .lxvd2x .v12 .r3 .r8, .addi .r3 .r3 64] ++
  e12Pair .v5 ++ e12Pair .v6 ++ e12Pair .v7 ++ e12Pair .v8 ++
  e12Pair .v9 ++ e12Pair .v10 ++ e12Pair .v11 ++ e12Pair .v12 ++
  [.vop (.perm .v5 .v5 .v6 .v0), .vop (.perm .v7 .v7 .v8 .v0), .vop (.perm .v9 .v9 .v10 .v0),
   .vop (.perm .v11 .v11 .v12 .v0),
   .vop (.perm .v13 .v5 .v7 .v1), .stxvd2x .v13 .r4 .r5, .vop (.perm .v13 .v7 .v9 .v2), .stxvd2x .v13 .r4 .r6,
   .vop (.perm .v13 .v9 .v11 .v3), .stxvd2x .v13 .r4 .r7, .addi .r4 .r4 48, .subi .r9 .r9 1]

def encode12 : Prog isa := .seq (.block encode12Head) (.loop (.block encode12Body) (.nonzero .d .r9))

/-! ## The encapsulation key check -/

/-- Adds 1 to `r5` if the field in `r6` is at least `q`. -/
def countBad : List Instr := [.li .r7 3328, .sub .r7 .r7 .r6, .lsr .d .r7 .r7 63, .add .r5 .r5 .r7]

def checkEkBody : List Instr :=
  [.lbz .r6 .r3 1, .lsl .r6 .r6 60, .lsr .d .r6 .r6 52, .lbz .r7 .r3 0, .add .r6 .r6 .r7] ++ countBad ++
  [.lbz .r6 .r3 1, .lsr .d .r6 .r6 4, .lbz .r7 .r3 2, .lsl .r7 .r7 4, .add .r6 .r6 .r7] ++ countBad ++
  [.addi .r3 .r3 3, .subi .r4 .r4 1]

def checkEk : Prog isa :=
  .seq (.block [.li .r4 384, .li .r5 0])
    (.seq (.loop (.block checkEkBody) (.nonzero .d .r4))
      (.block [.li .r6 0, .sub .r6 .r6 .r5, .lsr .d .r6 .r6 63, .li .r3 1, .sub .r3 .r3 .r6]))

end VG.Impl.MlKem.PPC64LE
