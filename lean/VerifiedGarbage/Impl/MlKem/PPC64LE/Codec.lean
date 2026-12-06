module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Poly

/-!
# ML-KEM on PPC64LE: `ByteEncode₁₂`, `ByteDecode₁₂`, `SamplePolyCBD₂` and the encapsulation key check

As on 32-bit ARM (`Impl/MlKem/Arm/Poly.lean`), with 64-bit registers: each
function is a loop with a straight-line body over its input, counted down
to zero, using only volatile registers and no stack. The model has no
masking instructions: fields of bytes are extracted with pairs of shifts.
Values are reduced modulo `q` with `fixup` (`Impl/MlKem/PPC64LE/Poly.lean`),
with `q` in `r8`.

* `vg_mlkem_encode12(f = r3, out = r4)`: a loop over the 128 pairs of
  coefficients, storing three bytes each; `r5` counting.
* `vg_mlkem_decode12(b = r3, f = r4)`: a loop over the 128 groups of three
  bytes, each two 12-bit fields, each reduced with one subtraction of `q`
  and a `fixup`.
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

/-! ## `ByteEncode₁₂` and `ByteDecode₁₂` -/

def encode12Body : List Instr :=
  [.load .w .r6 .r3 0, .load .w .r7 .r3 4, .stb .r6 .r4 0, .lsr .d .r6 .r6 8, .lsl .r8 .r7 4,
   .add .r6 .r6 .r8, .stb .r6 .r4 1, .lsr .d .r7 .r7 4, .stb .r7 .r4 2, .addi .r3 .r3 8, .addi .r4 .r4 3,
   .subi .r5 .r5 1]

def encode12 : Prog isa := .seq (.block [.li .r5 128]) (.loop (.block encode12Body) (.nonzero .d .r5))

/-- The first field of a group, `b₀ + 256 (b₁ mod 16)`, reduced, stored. -/
def decode12Lo : List Instr :=
  [.lbz .r6 .r3 0, .lbz .r7 .r3 1, .lsl .r7 .r7 60, .lsr .d .r7 .r7 52, .add .r6 .r6 .r7,
   .sub .r6 .r6 .r8] ++ fixup .r6 .r7 .r8 ++ [.store .w .r6 .r4 0]

/-- The second field of a group, `⌊b₁ / 16⌋ + 16 b₂`, reduced, stored. -/
def decode12Hi : List Instr :=
  [.lbz .r6 .r3 1, .lsr .d .r6 .r6 4, .lbz .r7 .r3 2, .lsl .r7 .r7 4, .add .r6 .r6 .r7,
   .sub .r6 .r6 .r8] ++ fixup .r6 .r7 .r8 ++ [.store .w .r6 .r4 4]

def decode12Body : List Instr :=
  decode12Lo ++ decode12Hi ++ [.addi .r3 .r3 3, .addi .r4 .r4 8, .subi .r5 .r5 1]

def decode12 : Prog isa :=
  .seq (.block [.li .r5 128, .li .r8 3329]) (.loop (.block decode12Body) (.nonzero .d .r5))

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
