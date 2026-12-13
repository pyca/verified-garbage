module

public import VerifiedGarbage.Impl.X448.Arm
public import VerifiedGarbage.Impl.Ed448.Comb
public import VerifiedGarbage.Spec.Ed448
public import VerifiedGarbage.Impl.ICall.Arm

/-!
# Ed448 base-point multiplication on ARMv7

`vg_ed448_scalar_base(out = r0, scalar = r1, scratch = r2)`: the encoding
of `[s]B` for the 456-bit little-endian scalar `s`, without pruning.

Field elements are X448's on this target (twenty-eight 16-bit limbs in the
128-byte slots of the working space, `Impl/X448/Arm.lean`), and so is the
field arithmetic: multiplications (and squarings, as multiplications of a
slot by itself), additions and subtractions (calls of the `vg_gf448_r16_*`
functions), the constant-time swap, the inversion, the full reduction of
slot 1 and its output. Points are the specification's projective
coordinates `(X : Y : Z)`. As in X448, `r0` holds the working space, `r6`
the limb mask, `r8` the output's address and `r10` the link register; the
callee-saved registers are saved in the working space's first 32 bytes.

Every slot is initialized: `R` (slots 0–2) to the neutral point
`(0 : 1 : 1)`, `Q` (slots 8–10) to the base point (of which only `Z = 1`, in
slot 10, is used here), slot 11 to `d`, and the others to zero. The scalar's
bits are expanded into bytes at `BITS` (byte `t` is bit `t`), as X448 expands
its scalar.

The multiplication is the four-column comb of `Impl/Ed448/Comb.lean`, whose
table holds the sixteen affine points `[i₀ + 2¹¹⁴ i₁ + 2²²⁸ i₂ + 2³⁴² i₃] B`:
114 rows from the top (`combLoop`), each a doubling of `R` (RFC 8032 §5.2.4's
doubling formulas), the table entry of the row's four bits of the scalar, 114
apart, selected into `Q`'s `x` and `y` (slots 8 and 9), and `T = R + Q`
(§5.2.4's addition, into slots 3–5) copied into `R`. The selection scans
every entry (`combSelect`), from the static `combSym` (the entries' limbs packed
two to a word, `combWords`): in four passes, one for each half of `x` and of
`y`, every entry's seven words of the half are ORed into the registers `r1`–`r8`
under the mask of the entry's index being the row's (`selCand`), and then
unpacked into the slot (`selUnpack`), so the same instructions run whatever the
bits.
Finally `R` is encoded (§5.2.2): `Z` inverted, `y = Y/Z` and `x = X/Z` (into
slot 1) fully reduced, the low bit of `x` kept in `r9`, and `y` written as the
output's first 56 bytes and the bit as the top bit of its 57th.

The only branches are on the loop counters, and every address is a pointer
plus a constant or a counter, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Ed448.Arm

open VG.Arm
open VG.Impl.X448.Arm (slot BITS X2 saved ld st Op ops freeze packLimb invert)

/-! ## Initial slots -/

/-- The initial value of slot `i`: `R = (0 : 1 : 1)`, `Q` the base point and
`d`, and zero elsewhere. -/
def initVal (i : Nat) : Nat :=
  if i = 0 then Spec.Ed448.identity.X.val
  else if i = 1 then Spec.Ed448.identity.Y.val
  else if i = 2 then Spec.Ed448.identity.Z.val
  else if i = 8 then Spec.Ed448.basePoint.X.val
  else if i = 9 then Spec.Ed448.basePoint.Y.val
  else if i = 10 then Spec.Ed448.basePoint.Z.val
  else if i = 11 then Spec.Ed448.d.val
  else 0

/-- Limb `k` of slot `i`'s initial value. -/
def initLimb (i k : Nat) : Nat := initVal i / 2 ^ (16 * k) % 65536

/-- Limb `k` of slot `i` (`r4` is zero). -/
def initStep (i k : Nat) : List Instr :=
  if initLimb i k = 0 then [st .r4 (slot i + 4 * k)]
  else [.movw .r3 (BitVec.ofNat 16 (initLimb i k)), st .r3 (slot i + 4 * k)]

def initSlot (i : Nat) : List Instr := (List.range 28).flatMap (initStep i)

/-- Every slot set to its initial value. -/
def initSlots : List Instr := .mov .r4 (.imm 0) :: (List.range 22).flatMap initSlot

/-- The callee-saved registers saved at the working space (`r2`), the
output's address into `r8`, the link register into `r10`, the working space
into `r0`, the limb mask into `r6`, and the slots initialized. -/
def baseEntry : List Instr :=
  .mov .r3 (.reg .r2) :: (List.range 8).map (fun i => .str (saved[i]!) .r3 (4 * i)) ++
    [.mov .r8 (.reg .r0), .mov .r10 (.reg .lr), .mov .r0 (.reg .r3), .movw .r6 65535] ++ initSlots

/-! ## The scalar's bits -/

/-- Bit `j` of the byte in `r3` to `BITS + j` from `r7`. -/
def baseBitJ (j : Nat) : List Instr :=
  [.mov .r2 (if j = 0 then .reg .r3 else .shifted .r3 .lsr j),
    .dp .and .r2 .r2 (.imm 1), .strb .r2 .r7 (BITS + j)]

/-- Byte `r11` of the scalar (at `r1`) expanded to bytes `BITS + 8 r11 + j`. -/
def baseBitsBody : List Instr :=
  [.dp .add .r7 .r1 (.reg .r11), .ldrb .r3 .r7 0, .dp .add .r7 .r0 (.shifted .r11 .lsl 3)] ++
    (List.range 8).flatMap baseBitJ ++ [.dp .add .r11 .r11 (.imm 1), .cmp .r11 (.imm 57)]

/-- All 456 bits of the scalar. -/
def baseBits : Prog isa := .seq (.block [.mov .r11 (.imm 0)]) (.loop (.block baseBitsBody) .ne)

/-! ## The point formulas -/

/-- `R = 2R` in slots 0–2 (RFC 8032 §5.2.4, doubling), with the temporaries
12–19: `B = (X + Y)²`, `C = X²`, `D = Y²`, `E = C + D`, `H = Z²`,
`J = E - 2H`, `X = (B - E) J`, `Y = E (C - D)`, `Z = E J`. -/
def doubleOps : List Op := [
  .add (slot 12) (slot 0) (slot 1), .mul (slot 12) (slot 12) (slot 12), .mul (slot 13) (slot 0) (slot 0),
  .mul (slot 14) (slot 1) (slot 1), .add (slot 15) (slot 13) (slot 14), .mul (slot 16) (slot 2) (slot 2),
  .add (slot 17) (slot 16) (slot 16), .sub (slot 17) (slot 15) (slot 17), .sub (slot 18) (slot 12) (slot 15),
  .mul (slot 0) (slot 18) (slot 17), .sub (slot 19) (slot 13) (slot 14), .mul (slot 1) (slot 15) (slot 19),
  .mul (slot 2) (slot 15) (slot 17)]

/-- `T = R + Q` into slots 3–5, for `R` in slots 0–2, `Q` in slots 8–10 and
`d` in slot 11 (RFC 8032 §5.2.4, addition), with the temporaries 12–20:
`A = Z₁Z₂`, `B = A²`, `C = X₁X₂`, `D = Y₁Y₂`, `E = dCD`, `F = B - E`,
`G = B + E`, `H = (X₁ + Y₁)(X₂ + Y₂)`, `X₃ = AF(H - C - D)`,
`Y₃ = AG(D - C)`, `Z₃ = FG`. -/
def addOps : List Op := [
  .mul (slot 12) (slot 2) (slot 10), .mul (slot 13) (slot 12) (slot 12), .mul (slot 14) (slot 0) (slot 8),
  .mul (slot 15) (slot 1) (slot 9), .mul (slot 16) (slot 11) (slot 14), .mul (slot 16) (slot 16) (slot 15),
  .sub (slot 17) (slot 13) (slot 16), .add (slot 18) (slot 13) (slot 16), .add (slot 19) (slot 0) (slot 1),
  .add (slot 20) (slot 8) (slot 9), .mul (slot 19) (slot 19) (slot 20), .mul (slot 20) (slot 12) (slot 17),
  .sub (slot 19) (slot 19) (slot 14), .sub (slot 19) (slot 19) (slot 15), .mul (slot 3) (slot 20) (slot 19),
  .mul (slot 20) (slot 12) (slot 18), .sub (slot 19) (slot 15) (slot 14), .mul (slot 4) (slot 20) (slot 19),
  .mul (slot 5) (slot 17) (slot 18)]

/-! ## The four-column comb -/

/-- Limb `j` of coordinate `c` (0 is `x`, 1 is `y`) of the table's entry `i`. -/
def combLimb (i c j : Nat) : Nat :=
  (if c = 0 then (Comb.entry i).1.val else (Comb.entry i).2.val) / 2 ^ (16 * j) % 65536

/-- The row's index into `r5`: bits `t`, `t + 114`, `t + 228` and `t + 342` of the scalar
(`t = r11`), as `b₀ + 2 b₁ + 4 b₂ + 8 b₃`. -/
def combDigit : List Instr :=
  [.dp .add .r7 .r0 (.reg .r11), .ldrb .r5 .r7 (BITS + 342),
    .ldrb .r3 .r7 (BITS + 228), .dp .add .r5 .r3 (.shifted .r5 .lsl 1),
    .ldrb .r3 .r7 (BITS + 114), .dp .add .r5 .r3 (.shifted .r5 .lsl 1),
    .ldrb .r3 .r7 BITS, .dp .add .r5 .r3 (.shifted .r5 .lsl 1)]

/-! ## The selection -/

/-- The static holding the comb's table. -/
def combSym : String := "VG_ED448_COMB"

/-- Word `n` (of 32 bits) of the table: chunk `q = n / 112` (the low and then the high fourteen limbs
of `x`, then of `y`), entry `m = n % 112 / 7` of it, and word `w = n % 7` of the chunk, its limbs
`14 (q % 2) + 2 w` (low half) and `+ 1` (high half). -/
def combPacked (n : Nat) : Nat :=
  combLimb (n % 112 / 7) (n / 112 / 2) (14 * (n / 112 % 2) + 2 * (n % 7)) +
    2 ^ 16 * combLimb (n % 112 / 7) (n / 112 / 2) (14 * (n / 112 % 2) + 2 * (n % 7) + 1)

/-- Word `j` (of 64 bits) of the table: words `2 j` and `2 j + 1` of 32 bits. -/
def combWord (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (combPacked (2 * j) + 2 ^ 32 * combPacked (2 * j + 1))

/-- The table's words, as the static `combSym` holds them: 4 chunks of 16 entries of 7 words. -/
def combWords : List (BitVec 64) := (List.range 224).map combWord

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-- Where the selection keeps `r9` and `lr`, which it uses and its callers keep: the field
functions' accumulator, which holds nothing between them. -/
def SELSAVE : Nat := Impl.X448.Arm.ACC

/-- Where the selection keeps the sixteen entries' masks, after `r9` and `lr`. -/
def SELMASK : Nat := SELSAVE + 8

/-- The accumulator of word `w` of a chunk. -/
def selAcc (w : Nat) : Reg := [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7].getD w .r7

/-- The mask of entry `m`, `-(r5 = m)` for the index `r5 < 16`, to `SELMASK + 4 m` (`r9` and
`lr` scratch). -/
def selMask (m : Nat) : List Instr :=
  [.dp .eor .r9 .r5 (.imm (BitVec.ofNat 32 m)), .dp .sub .r9 .r9 (.imm 1),
    .mov .r9 (.shifted .r9 .lsr 31), .mov .lr (.imm 0), .dp .sub .r9 .lr (.reg .r9),
    .str .r9 .r0 (SELMASK + 4 * m)]

/-- Entry `m`'s seven words of the chunk at `r12`, under its mask, ORed into the accumulators. -/
def selCand (m : Nat) : List Instr :=
  .ldr .lr .r0 (SELMASK + 4 * m) :: (List.range 7).flatMap fun w =>
    [.ldr .r9 .r12 (28 * m + 4 * w), .dp .and .r9 .r9 (.reg .lr), .dp .orr (selAcc w) (selAcc w) (.reg .r9)]

/-- After the chunk at `r12 = T + 448 q`: Z set after the fourth (`q = 3`), `lr` the half slot
of chunk `q` (`slot 8 + 56 q`, and 16 more in slot 9), and `r12` the next chunk. -/
def selNext : List Instr :=
  [.adrSym .lr combSym, .dp .sub .lr .r12 (.reg .lr), .cmp .lr (.imm 1344), .dp .add .r9 .lr (.imm 128),
    .mov .r9 (.shifted .r9 .lsr 10), .dp .add .lr .r0 (.shifted .lr .lsr 3),
    .dp .add .lr .lr (.shifted .r9 .lsl 4), .dp .add .lr .lr (.imm (BitVec.ofNat 32 (slot 8))),
    .dp .add .r12 .r12 (.imm 448)]

/-- The accumulators' fourteen limbs, a limb a word, to the half slot at `lr`. -/
def selUnpack : List Instr :=
  (List.range 7).flatMap fun w =>
    [.mov .r9 (.shifted (selAcc w) .lsl 16), .mov .r9 (.shifted .r9 .lsr 16), .str .r9 .lr (8 * w),
      .mov (selAcc w) (.shifted (selAcc w) .lsr 16), .str (selAcc w) .lr (8 * w + 4)]

/-- The chunk at `r12` of the index's entry into its half slot: every entry's words of the
chunk read, under their masks. -/
def selPass : List Instr :=
  (List.range 7).map (fun w => .mov (selAcc w) (.imm 0)) ++ (List.range 16).flatMap selCand ++ selNext ++
    selUnpack

/-- The entry of index `r5` of the table into slots 8 (`x`) and 9 (`y`), every entry read: the
sixteen masks to `SELMASK`, then four passes, one a half coordinate, each into the seven
accumulators `r1`–`r7`; `r9` and `lr` saved at `SELSAVE` and restored, `r6` set again to its
mask. -/
def combSelect : Prog isa :=
  .seq (.block ([.str .r9 .r0 SELSAVE, .str .lr .r0 (SELSAVE + 4)] ++ (List.range 16).flatMap selMask ++
    [.adrSym .r12 combSym])) <|
  .seq (.loop (.block selPass) .ne) (.block [.ldr .r9 .r0 SELSAVE, .ldr .lr .r0 (SELSAVE + 4), .movw .r6 0xFFFF])

/-- The table selector is identical for ordinary and UMAAL multiplication, and for
signing and verification. The outer functions already save their incoming link. -/
def combSelectCall : Prog isa := .call "vg_ed448_comb_select" combSelect

/-- `T` (slots 3–5) into `R` (slots 0–2). -/
def takeOps : List Op := [.copy (slot 0) (slot 3), .copy (slot 1) (slot 4), .copy (slot 2) (slot 5)]

/-- One row `t = r11 - 1`, from the top: `R = 2R`, the table entry of the row's bits selected
into `Q`, `R = R + Q`, and the counter compared with zero. -/
def combStep (u : Bool) : Prog isa :=
  .seq (.block [.dp .sub .r11 .r11 (.imm 1)]) <| .seq (ops u doubleOps) <|
  .seq (.block combDigit) <| .seq combSelectCall <| .seq (ops u (addOps ++ takeOps)) (.block [.cmp .r11 (.imm 0)])

/-- The 114 rows, from 113 down to 0. -/
def combLoop (u : Bool) : Prog isa := .seq (.block [.movw .r11 114]) (.loop (combStep u) .ne)

/-! ## The encoding -/

/-- The low bit of the fully reduced `x` (slot 1), as bit 7 of `r9`. -/
def signBit : List Instr :=
  [ld .r9 X2, .dp .and .r9 .r9 (.imm 1), .mov .r9 (.shifted .r9 .lsl 7)]

/-- `1/Z` into slot 21, `y = Y/Z` into slot 4 and `x = X/Z` into slot 1; `x`
fully reduced and its low bit kept; `y` copied into slot 1, fully reduced and
written to the output's first 56 bytes, and the bit as the top bit of its
57th; then the link register and the callee-saved registers restored. -/
def baseEncode (u : Bool) : Prog isa :=
  .seq (invert u) <| .seq (ops u [.mul (slot 4) (slot 1) (slot 21), .mul X2 (slot 0) (slot 21)]) <|
    .block (freeze ++ signBit ++ Impl.X448.Arm.copy X2 (slot 4) ++ freeze ++
      (List.range 28).flatMap packLimb ++ [.strb .r9 .r8 56, .mov .lr (.reg .r10)] ++
      (List.range 8).map fun i => ld (saved[i]!) (4 * i))

/-- `vg_ed448_scalar_base(out = r0, scalar = r1, scratch = r2)`. -/
def scalarBase (u : Bool) : Prog isa :=
  .seq (.block baseEntry) <| .seq baseBits <| .seq (combLoop u) (baseEncode u)

/-! ## The code for either multiplication -/

/-- Where in its caller's frame `vg_ed448_scalar_base` finds the field's
multiplication's address: `sp + 8`, which the callers' frames do not use
while it runs. -/
def BASESLOT : Nat := 8

/-- `vg_ed448_scalar_base`, the same code for either multiplication of the
field: it calls it by the address at `sp + BASESLOT`
(`ldr r12, [sp, #8]; blx r12`, `Code.viaSlotAt`). -/
def scalarBaseSlot (u : Bool) : Prog isa :=
  VG.Impl.Arm.Code.viaSlotAt (Impl.X448.Arm.mulName u) BASESLOT (scalarBase u)

/-- The multiplication's address stored at `sp + BASESLOT`, by its caller,
after it has set up the arguments (`r0`–`r2`): through `r3` and `r12`. -/
def baseSlot (u : Bool) : List Instr :=
  [.adrSym .r3 (Impl.X448.Arm.mulName u), .addSp .r12 BASESLOT, .str .r3 .r12 0]

end VG.Impl.Ed448.Arm
