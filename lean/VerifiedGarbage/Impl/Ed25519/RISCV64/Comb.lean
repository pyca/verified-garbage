module

public import VerifiedGarbage.Impl.Ed25519.RISCV64.PointMul
public import VerifiedGarbage.Impl.Ed25519.Comb26Table
public import VerifiedGarbage.Impl.Weave

/-!
# Ed25519: base-point multiplication with a comb of 26 tables of 16 entries, on RISC-V

The comb of x86-64's comb26 (`Impl/Ed25519/Comb26Table.lean`) on RISC-V's field code. The
scalar's 52 chunks of 5 bits `n_i` give the digits `d_i = n_i - 16`, from `-16` to `15`.
Table `j < 26` holds `[k]([1024^j]B)` for `k = 1 … 16` (`Comb26.combCached`), affine and
cached (`[Y - X, Y + X, 2dT]`), each coordinate as the four doublewords a field slot holds,
so that a selected entry is stored straight into slots 4–6: 1536 bytes a table, and a 27th
table of zeros, 41,472 bytes in all, the static `combSym`. The accumulator, in slots 0–3, starts at `Comb26.combStart b`
for the scalar's bit 255 `b` (the top chunk's digit, chosen from two starts in constant time);
steps `k < 25` add the odd digit `d_{2k+1}`'s entry of table `k`, five doublings follow, and
steps `25 ≤ k < 51` add the even digit `d_{2(k - 25)}`'s entry of table `k - 25`.

The digits are secret: their entries are selected in constant time. The scalar is first
copied into the working space (`combCopy`), with eight zero bytes after it, so that no step
needs its address. Step `k` (in `s1`) reads the 16 bits at byte `p / 8` of the copy for the
digit's first bit `p` (`10 k + 5`, less `255` from step 25) and shifts them right by `p mod 8`,
all public. The masks of the magnitudes `1 … 3` (all ones exactly for the digit's magnitude)
are in `s0`, `s5` and `s6`, those of `4 … 16` at `MSK` of the working space, the identity's flag
(1 for the magnitude 0) at `IDF`, and the sign's mask (all ones for a negative digit) at
`SGN`. Every doubleword of every candidate of table `s2` is loaded, ANDed with its candidate's
mask and ORed into `a0`. A negative digit's entry is then negated by exchanging `Y - X` and
`Y + X`, and `2dT` with `0 - 2dT`, under the sign's mask.

The selection is pipelined. Each step negates the entry selected before it, decodes the next
step's digit, runs the first half of the addition (`addPart1`), and then the second
(`addPart2`), which reads neither the entry nor the masks, woven with the selection of the
next step's entry at the instruction level (`addSelect`, `Impl.Weave.weave`). The step after
the last selects an entry no step adds, from the table of zeros (`combTableAddr` maps step
`k` to table `k - 25 ⌊(k + 7) / 32⌋`).

`s1` and `s2` are callee-saved, which the field code never writes; so are the masks' `s0`,
`s5` and `s6`, and the doublings count in `s6`, whose mask is dead by then. The comb is one
function, `vg_ed25519_comb`, which every caller calls: it keeps its return address at `RA`.
-/

@[expose] public section

namespace VG.Impl.Ed25519.RISCV64

open VG.RISCV64 VG.Impl.Words.RISCV64
open VG.Impl.X25519.RISCV64 (cswap)
open VG.Impl.Ed25519.Comb26 (combCached combStart)

/-! ## The tables -/

/-- The static holding the comb's tables. -/
def combSym : String := "VG_ED25519_COMB"

/-- Coordinate `c` of a cached entry: `Y - X` (`c = 0`), `Y + X` (`c = 1`), `2dT` (`c = 2`). -/
def combCoord (p : Spec.Ed25519.Point) (c : Nat) : Spec.X25519.Fe :=
  if c = 0 then p.X else if c = 1 then p.Y else p.Z

/-- Doubleword `j < 4` (limbs `2 j` and `2 j + 1`) of coordinate `c` of entry `m + 1` of
table `i`. -/
def combDw (i m c j : Nat) : Nat := (combCoord (combCached i (m + 1)) c).val / 2 ^ (64 * j) % 2 ^ 64

/-- Doubleword `q` of the tables: table `i = q / 192` takes 192, entry `m + 1` of it 12
(`m = q % 192 / 12`), coordinate `c` 4 (`c = q % 12 / 4`). -/
def combWord (q : Nat) : BitVec 64 := BitVec.ofNat 64 (combDw (q / 192) (q % 192 / 12) (q % 12 / 4) (q % 4))

/-- Doubleword `q` of the static: the 26 tables', then a 27th table of zeros, which the
selection after the last step reads. -/
def tblWord (q : Nat) : BitVec 64 := if q < 26 * 192 then combWord q else 0

/-- The doublewords of the 26 tables and the table of zeros, as the static `combSym` holds them. -/
def combWords : List (BitVec 64) := (List.range (27 * 192)).map tblWord

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-! ## The digits -/

/-- Byte of the working space holding the scalar's copy (`combCopy`). -/
def SCAL : Nat := 1152

/-- Byte of the working space holding the mask of the digit's sign. -/
def SGN : Nat := 56

/-- Where the identity's flag (1 for the magnitude 0) is kept. -/
def IDF : Nat := 1200

/-- Where the masks of the magnitudes `4 … 16` are kept, a doubleword each. -/
def MSK : Nat := 1208

/-- Where the comb keeps its return address. -/
def RA : Nat := 1320

/-- The registers of the masks of the magnitudes `1 … 3` (the field code writes none of them). -/
def maskReg : Nat → Reg | 1 => .s0 | 2 => .s5 | _ => .s6

/-- The masks in registers. -/
def NR : Nat := 3

/-- The mask of magnitude `k + 1` from the magnitude in `a4` and the zero in `a0`: all ones if
`a4 = k + 1` (`a4 ⊕ (k + 1) - 1` is negative exactly then), else zero; into its register for
`k < 3`, else to its doubleword at `MSK`. -/
def combMask (k : Nat) : List Instr :=
  let r := if k < NR then maskReg (k + 1) else .t1
  [.logicImm .xor r .a4 (k + 1), .addi r r (-1), .shift .srl .d r r 63, .sub r .a0 r] ++
    (if k < NR then [] else [.store .d .t1 .a3 (MSK + 8 * (k - NR))])

/-- The scalar, at `s0`, copied to byte `SCAL` of the working space, so that the steps read
it at addresses from `a3` alone. -/
def combCopy : List Instr :=
  (List.range 32).flatMap fun k => [.load .b .a4 .s0 k, .store .b .a4 .a3 (SCAL + k)]

/-- The digit of step `s1`: the 5 bits from bit `p` of the scalar's copy, for
`p = 10 s1 + 5 - 255 ⌊(s1 + 7) / 32⌋`, from the 16 bits at byte `p / 8` shifted right by
`p mod 8`; its sign's mask to `SGN`, its magnitude into `a4`, the identity's flag to `IDF`,
and the masks of the magnitudes into `maskReg 1 … 3` and to `MSK`; zero in `a0`. -/
def combDigit : List Instr :=
  [.addi .a2 .s1 7, .shift .srl .d .a2 .a2 5, .li .a5 255, .mul .a2 .a2 .a5,
    .shift .sll .d .a1 .s1 3, .add .a1 .a1 .s1, .add .a1 .a1 .s1, .addi .a1 .a1 5, .sub .t0 .a1 .a2,
    .shift .srl .d .a1 .t0 3, .add .a1 .a3 .a1, .load .b .a2 .a1 SCAL, .load .b .a5 .a1 (SCAL + 1),
    .shift .sll .d .a5 .a5 8, .logic .or .a2 .a2 .a5, .logicImm .and .t0 .t0 7, .shiftReg .srl .d .a4 .a2 .t0,
    .logicImm .and .a4 .a4 31,
    .li .a0 0, .addi .a4 .a4 (-16), .shift .srl .d .a5 .a4 63, .sub .a5 .a0 .a5,
    .store .d .a5 .a3 SGN, .logic .xor .a4 .a4 .a5, .sub .a4 .a4 .a5,
    .sltu .t1 .a0 .a4, .logicImm .xor .t1 .t1 1, .store .d .t1 .a3 IDF] ++
  (List.range 16).flatMap combMask

/-! ## The selection -/

/-- Candidate `m + 1`'s doubleword at `s2 + d`, masked and ORed into `a0`. -/
def selectCand (d m : Nat) : List Instr :=
  [.load .d .t1 .s2 d] ++
    (if m < NR then [.logic .and .t1 .t1 (maskReg (m + 1))]
     else [.load .d .t2 .a3 (MSK + 8 * (m - NR)), .logic .and .t1 .t1 .t2]) ++
    [.logic .or .a0 .a0 .t1]

/-- Doubleword `j` of coordinate `c` of the digit's entry into slot `4 + c`: the identity's
(`1` for doubleword 0 of `Y - X` and `Y + X`) where the magnitude is 0, else the candidate's. -/
def selectDw (c j : Nat) : List Instr :=
  (if c < 2 ∧ j = 0 then [.load .d .a0 .a3 IDF] else [.li .a0 0]) ++
    (List.range 16).flatMap (fun m => selectCand (96 * m + 32 * c + 8 * j) m) ++
    [.store .d .a0 .a3 (64 + 32 * (4 + c) + 8 * j)]

/-- The digit's entry of table `s2` into slots 4–6, the identity's for the magnitude 0. -/
def combSelect : List Instr := (List.range 12).flatMap fun q => selectDw (q / 4) (q % 4)

/-- The entry in slots 4–6 negated if the digit is negative: `Y - X` and `Y + X` exchanged,
and `2dT` with `0 - 2dT` (in slot 7, from the zero in slot 21), under the sign's mask. -/
def combNeg : Prog isa :=
  .seq (fieldCode [.sub 7 21 6])
    (.block ([.load .d .t0 .a3 SGN] ++ cswap (offset 4) (offset 5) ++ cswap (offset 6) (offset 7)))

/-- The address of the table of step `s1` into `s2`: table `s1 - 25 ⌊(s1 + 7) / 32⌋`, `s1`
for `s1 < 25`, `s1 - 25` for `25 ≤ s1 < 51`, and the table of zeros for the step after the
last. -/
def combTableAddr : List Instr :=
  [.addi .a2 .s1 7, .shift .srl .d .a2 .a2 5, .li .a5 25, .mul .a2 .a2 .a5, .sub .a1 .s1 .a2,
    .li .a2 1536, .mul .a1 .a1 .a2, .lla .s2 combSym, .add .s2 .s2 .a1]

/-! ## The addition -/

/-- Add the affine cached point in slots 4–6 (`[Y - X, Y + X, 2dT]` of a point with `Z = 1`)
to the point in slots 0–3, in place: `a = (Y₁ - X₁)(Y₂ - X₂)`, `b = (Y₁ + X₁)(Y₂ + X₂)`,
`c = T₁ 2dT₂`, `dd = 2 Z₁`, and `(b - a)(dd - c)`, `(dd + c)(b + a)`, `(dd - c)(dd + c)`,
`(b - a)(b + a)`: seven products, with slots 8–15 temporary. -/
def addAffineOps : List FieldOp := [
  .sub 8 1 0, .mul 8 8 4, .add 9 1 0, .mul 9 9 5, .mul 10 3 6, .add 11 2 2,
  .sub 12 9 8, .add 13 9 8, .sub 14 11 10, .add 15 11 10,
  .mul 0 12 14, .mul 1 15 13, .mul 2 14 15, .mul 3 12 13]

/-- The addition's first half, which reads the entry. -/
def addPart1 : List FieldOp := [.sub 8 1 0, .mul 8 8 4, .add 9 1 0, .mul 9 9 5, .mul 10 3 6, .add 11 2 2]

/-- The addition's second half, which reads neither the entry nor the masks. -/
def addPart2 : List FieldOp := [.sub 12 9 8, .add 13 9 8, .sub 14 11 10, .add 15 11 10,
  .mul 0 12 14, .mul 1 15 13, .mul 2 14 15, .mul 3 12 13]

/-- The instructions of an inlined field operation (`FieldOp.code`, a block). -/
def FieldOp.instrs : FieldOp → List Instr
  | .copy o a => copyField o a
  | .const o v => constField o v
  | .mul o a b =>
    (if offset a = offset b then Impl.X25519.RISCV64.R64.square ACC (offset a)
      else Impl.X25519.RISCV64.R64.product ACC (offset a) (offset b)) ++
      Impl.X25519.RISCV64.R64.reduce ACC (offset o)
  | .mulc _ _ _ => []
  | .add o a b => Impl.X25519.RISCV64.R64.add (offset o) (offset a) (offset b)
  | .sub o a b => Impl.X25519.RISCV64.R64.sub (offset o) (offset a) (offset b)

/-- The second half of the addition, woven with the selection of the next step's entry. -/
def addSelect : List Instr := Impl.Weave.weave (addPart2.flatMap FieldOp.instrs) combSelect

/-! ## The doublings -/

/-- `n` doublings of slots 0–3, the last with its `T`: a loop of calls of
`vg_ed25519_verify_double_xyz`, counted in `s6`. -/
def combDbls (n : Int) : Prog isa :=
  .seq (.block [.li .s6 n]) <|
  .seq (.loop (.seq (.call "vg_ed25519_verify_double_xyz" doubleXYZ) (.block [.addi .s6 .s6 (-1)])) (.nonzero .s6))
    (fieldCode [.mul 3 11 14])

/-! ## The loop -/

/-- Step `s1 = k + 1`: the entry of step `k` (in slots 4–6, with its sign's mask at `SGN`)
negated for a negative digit and added to the accumulator, with the next step's digit decoded
and its entry selected from table `s2`; the five doublings after step 24; `a4` nonzero while
another step follows. -/
def combStep : Prog isa :=
  .seq combNeg <|
  .seq (.block combDigit) <|
  .seq (fieldCode addPart1) <|
  .seq (.block addSelect) <|
  .seq (.block ([.addi .s1 .s1 1] ++ combTableAddr ++ [.addi .a1 .s1 (-26)])) <|
  .seq (.ite (.zero .a1) (combDbls 5) (.block [])) (.block [.addi .a4 .s1 (-52)])

/-- The two starts in slots 0–3 and 17–20, zero in slot 21, then the eight zero bytes after
the scalar's copy, and the start for the scalar's bit 255 into slots 0–3, by a swap under its
mask. -/
def combInit : Prog isa :=
  .seq (fieldCode ([.const 21 0] ++ constPointOps (combStart false) ++
    [.const 17 (combStart true).X, .const 18 (combStart true).Y,
     .const 19 (combStart true).Z, .const 20 (combStart true).T]))
  (.block ([.li .a4 0, .store .d .a4 .a3 (SCAL + 32), .load .b .a4 .a3 (SCAL + 31), .shift .srl .d .a4 .a4 7,
      .li .t0 0, .sub .t0 .t0 .a4] ++
    ([((0 : Slot), (17 : Slot)), (1, 18), (2, 19), (3, 20)].flatMap fun (i, j) =>
      VG.Impl.X25519.RISCV64.R64.cswap (offset i) (offset j))))

/-- The counter, step 0's table, digit and entry, and step 1's table. -/
def combFirst : List Instr :=
  [.li .s1 0] ++ combTableAddr ++ combDigit ++ combSelect ++ [.li .s1 1] ++ combTableAddr

/-- The comb, for the scalar's copy at `SCAL`: `[s]B` into slots 0–3. -/
def combBody : Prog isa := .seq combInit (.seq (.block combFirst) (.loop combStep (.nonzero .a4)))

/-- `vg_ed25519_comb`: the comb, with its return address kept at `RA`. -/
def combFn : Prog isa :=
  .call "vg_ed25519_comb" (.seq (.block [.store .d .ra .a3 RA]) (.seq combBody (.block [.load .d .ra .a3 RA])))

/-- `[s]B` into slots 0–3, for the scalar at `s0`. -/
def combMultiply : Prog isa := .seq (.block combCopy) combFn

end VG.Impl.Ed25519.RISCV64
