module

public import VerifiedGarbage.Impl.Ed25519.Arm.FieldMemory
public import VerifiedGarbage.Impl.Ed25519.Arm.PointSelect
public import VerifiedGarbage.Impl.Ed25519.Arm.PointTableIO
public import VerifiedGarbage.Impl.Ed25519.Arm.Point16
public import VerifiedGarbage.Impl.Ed25519.Comb26Table

/-!
# Ed25519: base-point multiplication with x86-64's comb of 26 tables of 16, on ARMv7

The comb is x86-64's (`Impl/Ed25519/Comb26Table.lean`): the scalar's radix-32 digits `n_i`
(`i < 51`, five bits each) and its bit 255 `b` give
`[s]B = [32] ([G']B + Σ_{j < 25} d_{2j+1} [1024^j]B) + Σ_{j < 26} d_{2j} [1024^j]B` for the
digits `d_i = n_i - 16`, from `-16` to `15`, from the start `Comb26.combStart b`, which holds bit
255's chunk and the digits' offset. Table `j` of the static `combSym` holds `[k]([1024^j]B)` for
`k = 1 … 16`, affine and cached (`[Y - X, Y + X, 2dT]`), each coordinate as the sixteen 16-bit
limbs a field slot holds, two to a 32-bit word: 1536 bytes a table, 39,936 in all. The
accumulator, in slots 0–3, starts at `combStart b`, adds the odd digits' entries (25 steps from
bit 5, ten bits apart), is doubled five times (`vg_ed25519_r16_point_double`), and adds the even
digits' (26 steps from bit 0): 51 additions of affine cached points (`addAffineOps`, seven
multiplications each) and five doublings.

* The scalar is copied into the workspace (`combCopy`), and its bits spread over the 256 bytes at
  `BIT`, one a byte (`combBits`), so that a step reads its digit's five at addresses from the
  workspace's and the loop's counter `r10`, the digit's first bit, which is public.
* The digits are secret: their entries are selected in constant time. A step stores the masks of
  the sixteen magnitudes (all ones exactly for the digit's) at `MSK`, and the identity's limb (1
  for the magnitude 0) at `IDF` for `Y - X` and `Y + X`, zero for `2dT` (`combMasks`). For each
  coordinate (`selectCoord`, a loop of three), every word of every candidate of the table is
  loaded, ANDed with its candidate's mask and ORed into `r1`–`r8`, and the words are unpacked into
  the coordinate's slot; the table's address `r12` (`r10 / 10` tables in, `tblAddr`) moves on by a
  coordinate, and the coordinate is counted in the high half of `r10`. A negative digit's entry is then negated by exchanging
  `Y - X` and `Y + X`, and `2dT` with `0 - 2dT`, under the sign's mask.
* Bit 255 selects the start: both are computed, into slots 0–3 and 17–20, and exchanged under
  its mask (`pointSelect`).
-/

@[expose] public section

namespace VG.Impl.Ed25519.Arm

open VG.Arm

/-! ## The tables -/

/-- The static holding the comb's tables. -/
def combSym : String := "VG_ED25519_COMB"

/-- Coordinate `c` of a cached entry: `Y - X` (`c = 0`), `Y + X` (`c = 1`), `2dT` (`c = 2`). -/
def combCoord (p : Spec.Ed25519.Point) (c : Nat) : Spec.X25519.Fe :=
  if c = 0 then p.X else if c = 1 then p.Y else p.Z

/-- Limb `k` of coordinate `c` of entry `m + 1` of table `i`. -/
def combLimb (i m c k : Nat) : Nat :=
  (combCoord (Comb26.combCached i (m + 1)) c).val / 2 ^ (16 * k) % 2 ^ 16

/-- Word `q` (of 32 bits) of the tables: table `i = q / 384` takes 384 words, entry `m + 1`
of it 24 (`m = q % 384 / 24`), coordinate `c` 8 (`c = q % 24 / 8`), and word `w = q % 8` of
the coordinate its limbs `2 w` (low half) and `2 w + 1` (high half). -/
def combPackedAt (q : Nat) : Nat :=
  combLimb (q / 384) (q % 384 / 24) (q % 24 / 8) (2 * (q % 8)) +
    2 ^ 16 * combLimb (q / 384) (q % 384 / 24) (q % 24 / 8) (2 * (q % 8) + 1)

/-- Word `j` (of 64 bits) of the tables: words `2 j` and `2 j + 1` of 32 bits. -/
def combWord (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (combPackedAt (2 * j) + 2 ^ 32 * combPackedAt (2 * j + 1))

/-- The words of the 26 tables, as the static `combSym` holds them. -/
def combWords : List (BitVec 64) := (List.range (26 * 192)).map combWord

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-! ## The digits -/

/-- Byte of the workspace holding the scalar's copy (`combCopy`). -/
def SCAL : Nat := 2048

/-- Byte of the workspace from which on the scalar's 256 bits are, one to a byte (`combBits`). -/
def BIT : Nat := 2560

/-- Byte of the workspace holding the mask of the digit's sign. -/
def SGN : Nat := 56

/-- Byte of the workspace holding the masks of the magnitudes `1 … 16`, a word each. -/
def MSK : Nat := 2880

/-- Byte of the workspace holding the identity's limb of coordinate `c` at `IDF + 64 c`. -/
def IDF : Nat := 2944

/-- The scalar, at `r12`, copied to byte `SCAL` of the workspace, so that the steps read it
at addresses from `r0` alone. -/
def combCopy : List Instr :=
  (List.range 32).flatMap fun k => [.ldrb .r1 .r12 k, .strb .r1 .r0 (SCAL + k)]

/-- The bits of byte `r10` of the copy to bytes `BIT + 8 r10 …`; Z is clear while another byte
follows. -/
def bitsBody : List Instr :=
  [.dp .add .r12 .r0 (.reg .r10), .ldrb .r3 .r12 SCAL, .mov .r2 (.shifted .r10 .lsl 3), .dp .add .r2 .r0 (.reg .r2),
    .dp .and .r4 .r3 (.imm 1), .strb .r4 .r2 BIT] ++
  ((List.range 7).flatMap fun k =>
    [.mov .r4 (.shifted .r3 .lsr (k + 1)), .dp .and .r4 .r4 (.imm 1), .strb .r4 .r2 (BIT + k + 1)]) ++
  [.dp .add .r10 .r10 (.imm 1), .cmp .r10 (.imm 32)]

/-- The scalar's bits, from its copy. -/
def combBits : Prog isa := .seq (.block [.movw .r10 0]) (.loop (.block bitsBody) .ne)

/-- The chunk of five bits from bit `r10` (Horner's rule), as the magnitude of the digit
`n - 16` into `r8`, and its sign's mask (all ones for a negative digit) to byte `SGN`; zero in
`r9`. -/
def combDigit : List Instr :=
  [.dp .add .r12 .r0 (.reg .r10), .ldrb .r8 .r12 (BIT + 4)] ++
  ([3, 2, 1, 0].flatMap fun k =>
    [.ldrb .r2 .r12 (BIT + k), .dp .add .r8 .r8 (.reg .r8), .dp .add .r8 .r8 (.reg .r2)]) ++
  [.dp .sub .r8 .r8 (.imm 16), .mov .r5 (.shifted .r8 .lsr 31), .mov .r9 (.imm 0), .dp .sub .r5 .r9 (.reg .r5),
    .str .r5 .r0 SGN, .dp .eor .r8 .r8 (.reg .r5), .dp .sub .r8 .r8 (.reg .r5)]

/-- The identity's limbs to `IDF` (1 for `Y - X` and `Y + X` if the magnitude in `r8` is 0, and
zero for `2dT`), and the mask of each magnitude `m + 1` (all ones exactly for `r8`) to word `m` at
`MSK`. -/
def combMasks : List Instr :=
  [.dp .sub .r9 .r8 (.imm 1), .mov .r9 (.shifted .r9 .lsr 31), .str .r9 .r0 IDF, .str .r9 .r0 (IDF + 64),
    .mov .r9 (.imm 0), .str .r9 .r0 (IDF + 128)] ++
  (List.range 16).flatMap fun m =>
    [.dp .eor .r9 .r8 (.imm (BitVec.ofNat 32 (m + 1))), .dp .sub .r9 .r9 (.imm 1), .mov .r9 (.shifted .r9 .lsr 31),
      .mov .r1 (.imm 0), .dp .sub .r9 .r1 (.reg .r9), .str .r9 .r0 (MSK + 4 * m)]

/-! ## The selection -/

/-- `r12` = the address of table `r10 / 10` (`(205 r10) >> 11` for `r10 ≤ 260`): the static's,
plus 1536 bytes a table. -/
def tblAddr : List Instr :=
  [.adrSym .r12 combSym, .movw .r9 205, .mul .r9 .r9 .r10, .mov .r9 (.shifted .r9 .lsr 11),
    .movw .r1 1536, .mul .r9 .r9 .r1, .dp .add .r12 .r12 (.reg .r9)]

/-- The accumulator of word `w` of a coordinate. -/
def accR (w : Nat) : Reg := [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8].getD w .r8

/-- Candidate `m + 1`'s words of the coordinate of the table at `r12`, masked by the mask at word
`m` of `MSK` (in `lr`) and ORed into `r1`–`r8`. -/
def selectCand (m : Nat) : List Instr :=
  [.ldr .lr .r0 (MSK + 4 * m)] ++
    (List.range 8).flatMap fun w =>
      [.ldr .r9 .r12 (96 * m + 4 * w), .dp .and .r9 .r9 (.reg .lr), .dp .orr (accR w) (accR w) (.reg .r9)]

/-- The coordinate's words (limbs `2 w` and `2 w + 1` in `r1`–`r8`) stored to the slot at
`lr + 320`, a limb a word. -/
def unpackCoord : List Instr :=
  (List.range 8).flatMap fun w =>
    [.mov .r9 (.shifted (accR w) .lsl 16), .mov .r9 (.shifted .r9 .lsr 16), .str .r9 .lr (64 + 64 * 4 + 8 * w),
      .mov (accR w) (.shifted (accR w) .lsr 16), .str (accR w) .lr (64 + 64 * 4 + 8 * w + 4)]

/-- `lr` = the workspace plus 64 bytes a coordinate, for the coordinate in `r10`'s high half: the
low half is under 1024. -/
def slotAddr : Instr := .dp .add .lr .r0 (.shifted .r10 .lsr 10)

/-- Coordinate `c`, the high half of `r10`, of the digit's entry of the table at `r12` (the
identity's where the magnitude is 0) into slot `4 + c`; `r12` and `r10` moved on by a coordinate,
and Z clear while another follows. -/
def selectCoord : List Instr :=
  [slotAddr, .ldr .r1 .lr IDF] ++ ((List.range 7).map fun w => .mov (accR (w + 1)) (.imm 0)) ++
  (List.range 16).flatMap selectCand ++ [slotAddr] ++ unpackCoord ++
  [.dp .add .r12 .r12 (.imm 32), .dp .add .r10 .r10 (.imm 0x10000), .mov .r9 (.shifted .r10 .lsr 16),
    .cmp .r9 (.imm 3)]

/-- The digit's entry of table `r10 / 10` into slots 4–6, the identity's for the magnitude 0. The
coordinates are counted in the high half of `r10`, which is zero before and after. -/
def combSelect : Prog isa :=
  .seq (.block (combMasks ++ tblAddr))
    (.seq (.loop (.block selectCoord) .ne) (.block [.dp .sub .r10 .r10 (.imm 0x30000)]))

/-- The entry in slots 4–6 negated if the digit is negative: `Y - X` and `Y + X` exchanged,
and `2dT` with `0 - 2dT` (in slot 7, from the zero in slot 21), under the sign's mask. -/
def combNeg (umaal : Bool) : Prog isa :=
  .seq (fieldCode umaal [.sub 7 21 6]) (.block ([.ldr .r9 .r0 SGN] ++ swapFields [(4, 5), (6, 7)]))

/-! ## The addition -/

/-- Add the affine cached point in slots 4–6 (`[Y - X, Y + X, 2dT]` of a point with `Z = 1`)
to the point in slots 0–3, in place: `a = (Y₁ - X₁)(Y₂ - X₂)`, `b = (Y₁ + X₁)(Y₂ + X₂)`,
`c = T₁ 2dT₂`, `dd = 2 Z₁`, and `(b - a)(dd - c)`, `(dd + c)(b + a)`, `(dd - c)(dd + c)`,
`(b - a)(b + a)`: seven products, with slots 8–15 temporary. -/
def addAffineOps : List FieldOp := [
  .sub 8 1 0, .mul 8 8 4, .add 9 1 0, .mul 9 9 5, .mul 10 3 6, .add 11 2 2,
  .sub 12 9 8, .add 13 9 8, .sub 14 11 10, .add 15 11 10,
  .mul 0 12 14, .mul 1 15 13, .mul 2 14 15, .mul 3 12 13]

/-! ## The loop -/

/-- `r10` moved on by ten bits; Z set after a pass's last step: at bit 255 (25 steps from bit 5)
or 260 (26 from bit 0), where `r10 / 10 + r10 mod 2` (`(205 r10) >> 11` for the quotient) is 26. -/
def stepNext : List Instr :=
  [.dp .add .r10 .r10 (.imm 10), .movw .r8 205, .mul .r8 .r8 .r10, .mov .r8 (.shifted .r8 .lsr 11),
    .dp .and .r9 .r10 (.imm 1), .dp .add .r8 .r8 (.reg .r9), .cmp .r8 (.imm 26)]

/-- Step `r10`: the entry of the digit at bit `r10` of table `r10 / 10`, negated for a negative
digit, added to the accumulator. Z is clear while the pass has another step. -/
def combStep (umaal : Bool) : Prog isa :=
  .seq (.block combDigit) <|
  .seq combSelect <|
  .seq (combNeg umaal) <|
  .seq (fieldCode umaal addAffineOps) (.block stepNext)

/-- Five doublings, with the counter `r10`, which `passEnd` then sets, then the `T` of the last. -/
def doublings (umaal : Bool) : Prog isa :=
  .seq (.block [.movw .r10 5]) <|
  .seq (.loop (.seq (Point16.doubleCall umaal) (.block [.dp .sub .r10 .r10 (.imm 1), .cmp .r10 (.imm 0)])) .ne)
    (fieldCode umaal doubleTOps)

/-- After a pass: Z clear (and `r10 = 0`, the even digits' first bit) after the odd digits' (`r10`
odd), past the five doublings; set after the even digits'. -/
def passEnd (umaal : Bool) : Prog isa :=
  .seq (.block [.dp .and .r9 .r10 (.imm 1), .cmp .r9 (.imm 0)])
    (.ite .ne (.seq (doublings umaal) (.block [.movw .r10 0, .cmp .r10 (.imm 1)])) (.block [.cmp .r10 (.imm 260)]))

/-- Both starts, `Comb26.combStart false` in slots 0–3 and `Comb26.combStart true` in slots
17–20, and zero in slot 21. -/
def startOps : List FieldOp :=
  [.const 21 0] ++ constPointOps (Comb26.combStart false) ++
    [.const 17 (Comb26.combStart true).X, .const 18 (Comb26.combStart true).Y,
     .const 19 (Comb26.combStart true).Z, .const 20 (Comb26.combStart true).T]

/-- The start for bit 255 of the scalar (at `BIT + 255`) into slots 0–3, and the first digit's
bit, 5. -/
def startSel : List Instr :=
  [.ldrb .r9 .r0 (BIT + 255), .mov .r8 (.imm 0), .dp .sub .r9 .r8 (.reg .r9)] ++ pointSelect ++ [.movw .r10 5]

/-- The scalar's bits, the start and the first digit's bit. -/
def combInit : Prog isa := .seq combBits (.seq (fieldCode false startOps) (.block startSel))

/-- The scalar's copy, then `combInit`. -/
def combPrepare : Prog isa := .seq (.block combCopy) combInit

/-- The two passes: the odd digits', the doublings, the even digits'. -/
def combPasses (umaal : Bool) : Prog isa := .loop (.seq (.loop (combStep umaal) .ne) (passEnd umaal)) .ne

/-- `[s]B` into slots 0–3, for the scalar at `r12`. -/
def combMultiplyInline (umaal : Bool) : Prog isa := .seq combPrepare (combPasses umaal)

/-- The helper's return address, beyond verification's headers. -/
def combReturn : Nat := 8176

/-- The scalar pointer crosses the call in a temporary word: ARM veneers may clobber `r12`. -/
def combInput : Nat := 60

/-- The shared comb engine, preserving its own return address in the existing workspace. -/
def combMultiplyFn (umaal : Bool) : Prog isa :=
  .seq (.block (scratchAddr combReturn ++ [.str .lr .r12 0, .ldr .r12 .r0 combInput]))
    (.seq (combMultiplyInline umaal) (.block (scratchAddr combReturn ++ [.ldr .lr .r12 0])))

/-- `[s]B` into slots 0–3, shared by signing and verification. -/
def combMultiply (umaal : Bool) : Prog isa :=
  .seq (.block [.str .r12 .r0 combInput])
    (.call ("vg_ed25519_comb_multiply" ++ if umaal then "_umaal" else "") (combMultiplyFn umaal))

end VG.Impl.Ed25519.Arm
