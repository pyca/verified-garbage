module

public import VerifiedGarbage.Impl.Ed25519.PPC64LE.Point
public import VerifiedGarbage.Impl.Ed25519.CombTable
public import VerifiedGarbage.Impl.Weave

/-!
# Ed25519: base-point multiplication with a comb of two passes on PPC64LE

The scalar's 64 nibbles `n_i` give the digits `d_i = n_i - 8`, from `-8` to `7`. Table
`j < 32` holds `[k]([256^j]B)` for `k = 1 … 8` (`combCached`), affine and cached
(`[Y - X, Y + X, 2dT]`), each coordinate as the eight 32-bit limbs a field slot holds, so that
a selected entry is stored straight into slots 4–6, a doubleword at a time: 768 bytes a table,
24 KiB in all, the static `combSym`. The accumulator, in slots 0–3, starts at `combStart`,
`[a]B` for `16 a ≡ 17 G` modulo the group's order (`G = 8 Σ_{j < 32} 256^j`); steps `k < 32`
add the odd digit `d_{2k+1}`'s entry of table `k`, four doublings follow, and steps
`32 ≤ k < 64` add the even digit `d_{2(k - 32)}`'s entry of table `k - 32`: 64 additions of
affine cached points (`addAffineOps`, seven multiplications each), and four doublings, so
`[s]B = 16 ([a]B + Σ_k d_{2k+1} [256^k]B) + Σ_k d_{2k} [256^k]B`.

The digits are secret: their entries are selected in constant time. The scalar's nibbles are
first copied into the working space, one a byte (`combCopy`), so that no step needs the
scalar's address, nor a shift by a secret-free but variable amount, which PPC64LE has only
by register. Step `k` (in `r15`) reads byte `2 (k mod 32) + 1 - k / 32` of the copy, at an
address from `r6` and `r15` alone; the masks of the eight magnitudes `1 … 8` (all ones exactly
for the digit's magnitude) are in `maskReg 0 … 7`, and the sign's (all ones for a negative
digit) at byte `SGN` of the working space. Every doubleword of every candidate of table
`k mod 32` (at `r16`) is loaded into `r0`, ANDed with its candidate's mask and ORed into `r12`;
the magnitude 0 selects the identity's `[1, 1, 0]` (`r31` is 1 exactly then). A negative
digit's entry is then negated by exchanging `Y - X` and `Y + X`, and `2dT` with `0 - 2dT`,
under the sign's mask.

The selection is pipelined: each step negates the entry selected before it, decodes the next
step's digit, runs the first half of the addition (`addPart1`), and then the second
(`addPart2`), which reads neither the entry nor the masks, woven with the selection of the
next step's entry at the instruction level (`Impl.Weave.weave`): the field code works in
`r4`, `r5`, `r7`–`r11` and `CA` on slots 0–3 and 8–15 and the product's limbs, the selection
in `r0`, `r12`, `r31` and the masks on table `r16` and slots 4–6. The last step selects an
entry no step adds. The doublings call `vg_ed25519_comb_double` (`dblOpsXYZ`), and the
last's `T` is the product of the slots it leaves its `E` and `H` in.

The counter `r15`, the table's address `r16`, the identity's flag `r31` and the masks are
nonvolatile, which the field code never writes; the doublings count in `r19`, whose mask is
dead by then. The comb is one function, `vg_ed25519_comb`, which every caller calls: it saves
`lr`, which the static's `adrSym` and the doublings' call change, at `LRC`.
-/

@[expose] public section

namespace VG.Impl.Ed25519.PPC64LE

open VG.PPC64LE

/-! ## The tables -/

/-- The static holding the comb's tables. -/
def combSym : String := "VG_ED25519_COMB"

/-- Coordinate `c` of a cached entry: `Y - X` (`c = 0`), `Y + X` (`c = 1`), `2dT` (`c = 2`). -/
def combCoord (p : Spec.Ed25519.Point) (c : Nat) : Spec.X25519.Fe :=
  if c = 0 then p.X else if c = 1 then p.Y else p.Z

/-- Doubleword `j < 4` (limbs `2 j` and `2 j + 1`) of coordinate `c` of entry `m + 1` of
table `i`. -/
def combDw (i m c j : Nat) : Nat := (combCoord (combCached i (m + 1)) c).val / 2 ^ (64 * j) % 2 ^ 64

/-- Doubleword `q` of the tables: table `i = q / 96` takes 96, entry `m + 1` of it 12
(`m = q % 96 / 12`), coordinate `c` 4 (`c = q % 12 / 4`). -/
def combWord (q : Nat) : BitVec 64 := BitVec.ofNat 64 (combDw (q / 96) (q % 96 / 12) (q % 12 / 4) (q % 4))

/-- The doublewords of the 32 tables, as the static `combSym` holds them. -/
def combWords : List (BitVec 64) := (List.range (32 * 96)).map combWord

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-! ## The digits -/

/-- Byte of the working space holding the scalar's nibbles (`combCopy`). -/
def SCAL : Nat := 1152

/-- Byte of the working space holding the mask of the digit's sign. -/
def SGN : Nat := 56

/-- Where the comb saves `lr`. -/
def LRC : Nat := 1552

/-- The register of the mask of the magnitude `k + 1`. -/
def maskReg : Nat → Reg
  | 0 => .r14 | 1 => .r17 | 2 => .r18 | 3 => .r19 | 4 => .r26 | 5 => .r28 | 6 => .r29 | _ => .r30

/-- The mask of the magnitude `k + 1` into its register: all ones if `r3 = k + 1`, else zero
(`r3 ⊕ (k + 1) - 1` is negative exactly when `r3 = k + 1`), from the zero in `r0`. -/
def combMask (k : Nat) : List Instr :=
  [.xori (maskReg k) .r3 (BitVec.ofNat 16 (k + 1)), .subi (maskReg k) (maskReg k) 1,
    .lsr .d (maskReg k) (maskReg k) 63, .sub (maskReg k) .r0 (maskReg k)]

/-- Byte `k` of the scalar, at `r14`, as its two nibbles at bytes `SCAL + 2 k` (the low) and
`SCAL + 2 k + 1` (the high) of the working space; 15 in `r7`. -/
def combNibbles (k : Nat) : List Instr :=
  [.lbz .r8 .r14 k, .logic .and .r9 .r8 .r7, .stb .r9 .r6 (SCAL + 2 * k), .lsr .d .r9 .r8 4,
    .stb .r9 .r6 (SCAL + 2 * k + 1)]

/-- The scalar's 64 nibbles, a byte each, from byte `SCAL` of the working space, so that the
steps read them at addresses from `r6` alone. -/
def combCopy : List Instr := [.li .r7 15] ++ (List.range 32).flatMap combNibbles

/-- The digit of step `r15`: its nibble from the copy (byte `2 (r15 mod 32) + 1 - r15 / 32`),
then its sign's mask to byte `SGN`, its magnitude into `r3`, the masks of the magnitudes into
`maskReg 0 … 7`, and into `r31` 1 if the magnitude is 0, else 0; zero in `r0`. -/
def combDigit : List Instr :=
  [.li .r3 31, .logic .and .r3 .r15 .r3, .add .r3 .r3 .r3, .addi .r3 .r3 1, .lsr .d .r12 .r15 5,
    .sub .r3 .r3 .r12, .add .r3 .r6 .r3, .lbz .r3 .r3 SCAL,
    .li .r0 0, .subi .r3 .r3 8, .lsr .d .r12 .r3 63, .sub .r12 .r0 .r12,
    .store .d .r12 .r6 SGN, .logic .xor .r3 .r3 .r12, .sub .r3 .r3 .r12,
    .subi .r31 .r3 1, .lsr .d .r31 .r31 63] ++
  (List.range 8).flatMap combMask

/-! ## The selection -/

/-- Candidate `m + 1`'s doubleword at `r16 + d`, masked and ORed into `r12`. -/
def selectCand (d m : Nat) : List Instr :=
  [.load .d .r0 .r16 d, .logic .and .r0 .r0 (maskReg m), .logic .or .r12 .r12 .r0]

/-- Doubleword `j` of coordinate `c` of the digit's entry into slot `4 + c`: the identity's
(`1` for doubleword 0 of `Y - X` and `Y + X`) where the magnitude is 0, else the candidate's. -/
def selectDw (c j : Nat) : List Instr :=
  (if c < 2 ∧ j = 0 then [.addi .r12 .r31 0] else [.li .r12 0]) ++
    (List.range 8).flatMap (fun m => selectCand (96 * m + 32 * c + 8 * j) m) ++
    [.store .d .r12 .r6 (64 + 32 * (4 + c) + 8 * j)]

/-- The digit's entry of table `r16` into slots 4–6, the identity's for the magnitude 0. -/
def combSelect : List Instr := (List.range 12).flatMap fun q => selectDw (q / 4) (q % 4)

/-- The entry in slots 4–6 negated if the digit is negative: `Y - X` and `Y + X` exchanged,
and `2dT` with `0 - 2dT` (in slot 7, from the zero in slot 21), under the sign's mask. -/
def combNeg : Prog isa :=
  .seq (fieldCode [.sub 7 21 6])
    (.block ([.load .d .r11 .r6 SGN] ++ cswap (offset 4) (offset 5) ++ cswap (offset 6) (offset 7)))

/-- The address of table `r15 mod 32` into `r16`. -/
def combTableAddr : List Instr :=
  [.li .r3 31, .logic .and .r3 .r15 .r3, .li .r12 768, .mul .r3 .r3 .r12, .adrSym .r16 combSym,
    .add .r16 .r16 .r3]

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
  | .mul o a b => Impl.X25519.PPC64LE.product ACC (offset a) (offset b) ++
      Impl.X25519.PPC64LE.reduce38 ACC (offset o)
  | .mulc _ _ _ => []
  | .add o a b => VG.Impl.Ed25519.PPC64LE.add (offset o) (offset a) (offset b)
  | .sub o a b => VG.Impl.Ed25519.PPC64LE.sub (offset o) (offset a) (offset b)

/-- The second half of the addition, woven with the selection of the next step's entry. -/
def addSelect : List Instr := Impl.Weave.weave (addPart2.flatMap FieldOp.instrs) combSelect

/-! ## The doublings -/

/-- `n` doublings of slots 0–3, the last with its `T`: a loop of calls of
`vg_ed25519_comb_double`, counted in `r19`. -/
def combDbls (n : Nat) : Prog isa :=
  .seq (.block [.li .r19 n]) <|
  .seq (.loop (.seq (.call "vg_ed25519_comb_double" (fieldCode dblOpsXYZ)) (.block [.subi .r19 .r19 1]))
    (.nonzero .d .r19))
    (fieldCode [.mul 3 11 14])

/-! ## The loop -/

/-- Step `r15 = k + 1`: the entry of step `k` (in slots 4–6, with its sign's mask at `SGN`)
negated for a negative digit and added to the accumulator, with the next step's digit decoded
and its entry selected from table `r16`; the four doublings after step 31; `r7` nonzero while
another step follows. -/
def combStep : Prog isa :=
  .seq combNeg <|
  .seq (.block combDigit) <|
  .seq (fieldCode addPart1) <|
  .seq (.block addSelect) <|
  .seq (.block ([.addi .r15 .r15 1] ++ combTableAddr ++ [.subi .r7 .r15 33])) <|
  .seq (.ite (.zero .d .r7) (combDbls 4) (.block [])) (.block [.subi .r7 .r15 65])

/-- `(x, y)` of `[a]B` for `16 a ≡ 17 G` modulo the group's order. -/
def combStartAff : Spec.X25519.Fe × Spec.X25519.Fe :=
  (41176917087602200922503580706960208004229008980502190452852945120332811650131,
    36367703937413619385114024693876283925576475149253676909240594479190906500147)

/-- `[a]B`, with `Z = 1`: where the accumulator starts. -/
def combStart : Spec.Ed25519.Point :=
  ⟨combStartAff.1, combStartAff.2, 1, combStartAff.1 * combStartAff.2⟩

/-- The accumulator at `combStart`, and zero in slot 21. -/
def combInit : Prog isa := fieldCode ([.const 21 0] ++ constPointOps combStart)

/-- The counter, step 0's table, digit and entry, and step 1's table. -/
def combFirst : List Instr :=
  [.li .r15 0] ++ combTableAddr ++ combDigit ++ combSelect ++ [.li .r15 1] ++ combTableAddr

/-- The comb, for the scalar's nibbles at `SCAL`: `[s]B` into slots 0–3. -/
def combBody : Prog isa := .seq combInit (.seq (.block combFirst) (.loop combStep (.nonzero .d .r7)))

/-- `vg_ed25519_comb`: the comb, with `lr` saved at `LRC`. -/
def combFn : Prog isa :=
  .call "vg_ed25519_comb"
    (.seq (.block [.mflr .r3, .store .d .r3 .r6 LRC]) (.seq combBody (.block [.load .d .r3 .r6 LRC, .mtlr .r3])))

/-- `[s]B` into slots 0–3, for the scalar at `r14`. -/
def combMultiply : Prog isa := .seq (.block combCopy) combFn

end VG.Impl.Ed25519.PPC64LE
