module

public import VerifiedGarbage.Impl.AArch64Sh
public import VerifiedGarbage.Impl.Mont.AArch64
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Inv

/-!
# Short Weierstrass curves on AArch64: the NEON core of the inversion by divsteps

`vg_divide3_neon`: groups of 30 divsteps of period three
(`Proof/Divstep/PeriodThree.lean`'s `periodThree`: the sign of `f` in
`(g ± f)/2` is `-, -, +` by the step number, and every third step leaves out
the counter's increment), each beside the NEON update of `f`, `g`, `d`, `e`
by the matrix of the group before. The steps are those of crypto-notes'
note 000002 (`gen/a64invert.go`), the update that of its
`go/invert_arm64.s`, in a loop over chunks of four limbs.

* at `x0 + lo`: `L + 1` entries of 16 bytes, each XORed with `0x55…55` (the veil):
  entry 0 a header, entry `k + 1` the limbs `f_k, g_k` (words 0, 1 of its
  first 8 bytes) and `d_k, e_k` (words 0, 1 of the next 8) of 30 bits, two's
  complement in the top limb, `L = 4 (c + 1)`;
* at `x0 + mo`: the `L` limbs of 30 bits of the modulus `m` (32-bit words);
* at `x0 + md`: `-m⁻¹ mod 2^64` (the core uses its low 30 bits); the
  number of groups `count ≥ 1` and `c` (1 to 4) are constants of the code.

A group runs 30 steps on the low 62 bits of `f` and `g`, with markers that
make the group's matrix readable from the result (`x5`, `x6`), while each
limb of `f, g, d, e` is multiplied by the matrix of the group before
(`v26`, `v27`), `d, e` get the multiple of `m` that makes their low limb zero
(`v28`), and each result moves down a limb (division by `2^30`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.Neon

open VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Weierstrass.AArch64

/-- `d = x0 + off`. -/
def addr (d : Reg) (off : Nat) : List Instr := const64 d (BitVec.ofNat 64 off) ++ [.add .x d .x0 d]

/-- `x ^^^ 0x5555…55` (the veil). -/
def veilX (d n : Reg) : Instr := .eorImm d n 0 0 60

/-- The registers of entries `4 c + j` of a chunk: the products of `f, g`
and of `d, e`. -/
def pairOf (j : Nat) : VReg × VReg :=
  match j % 4 with
  | 0 => (.v2, .v3)
  | 1 => (.v4, .v5)
  | 2 => (.v6, .v7)
  | _ => (.v16, .v17)

/-- Divstep `k` of a group. The rows, `f` with its marker in `x5` and `g`
in `x6` (shifted left by one or two bits on odd and even steps), the counter
`c` in `x4` (as `-c` in phase 1 and 2, `x1`). -/
def stepCode (k : Nat) : List Instr :=
  let sub : Bool := k % 3 != 2
  let sw : CondCode := if k % 3 = 0 then .le else .ge
  let rows : List Instr :=
    if k % 2 = 0 then
      [.tstImm .x6 1 62 0] ++ (if k > 0 then [.asr .x .x8 .x6 2] else []) ++
        [if sub then .sub .x .x7 .x8 .x5 else .add .x .x7 .x8 .x5, .cselc .x .x6 .x7 .x8 .ne]
    else
      [.tstImm .x6 1 63 0,
        if sub then .subShift .lsl .x .x7 .x6 .x5 1 else .addShift .lsl .x .x7 .x6 .x5 1,
        .asr .x .x8 .x6 1, .cselc .x .x6 .x7 .x6 .ne]
  let cmp : Instr := if k % 3 = 0 then .ccmp .x .x4 0 0 .ne else .ccmp .x .x1 0 8 .ne
  let ctr : Instr :=
    match k % 3 with
    | 0 => .csneg .x .x1 .x4 .x4 .le
    | 1 => .csinc .x .x1 .x4 .x1 .ge
    | _ => .csinv .x .x4 .x1 .x1 .ge
  rows ++ [cmp, .cselc .x .x5 .x8 .x5 sw, ctr]

/-- Limb `4 c + j` of a chunk: its entry at `x16 + 16` times the matrix
(`v26`, `v27`), plus the multiple `v28` of the modulus' limb `j` (in `v1`,
loaded at `j = 0` from `x17`), plus the carries of the limb before, stored
at `x16`, which moves on. -/
def limbCode (j : Nat) : List Instr :=
  let (fg, de) := pairOf j
  let (lfg, lde) := pairOf (j + 3)
  (if j = 0 then [.ld1Post .v1 .x17] else []) ++
  [.ldrq .v0 .x16 16, .vop (.logic .eor .v0 .v0 .v25),
    .vop (.smullE fg .v26 .v0 0), .vop (.smullE de .v26 .v0 2),
    .vop (.smlalE fg .v27 .v0 1), .vop (.smlalE de .v27 .v0 3),
    .vop (.smlalE de .v28 .v1 j),
    .vop (.shift .ssra .d2 fg lfg 30), .vop (.shift .ssra .d2 de lde 30),
    .vop (.perm .uzp1 .s4 .v0 fg de), .vop (.logic .and .v0 .v0 .v31),
    .vop (.logic .eor .v0 .v0 .v25), .st1Post .v0 .x16]

/-- Steps `ks`, with limb `j` after the steps `after` maps to `j`. -/
def stepsLimbs (ks : List Nat) (after : Nat → Option Nat) : List Instr :=
  ks.flatMap fun k => stepCode k ++ match after k with | some j => limbCode j | none => []

/-- The constants: `v25` the veil, `v31` the mask `2^30 - 1` in each word,
`v30` holds `-m⁻¹ mod 2^64` (loaded from `md`), of which the core uses the low
30 bits; the number of groups in `x2`; the counter and the matrix of a group
before the first, the identity times `2^30`. -/
def setup (md count : Nat) : List Instr :=
  [ld .x7 md, .vop (.ins .d2 .v30 0 .x7)] ++
  const64 .x2 (BitVec.ofNat 64 count) ++
  [.vop (.moviB .v25 0x55),
    .movz .w .x7 0xffff 0, .movk .w .x7 0x3fff 1, .vop (.dup .s4 .v31 .x7),
    .movZr .x4, .movz .x .x12 0x4000 1, .movZr .x13, .movZr .x14, .mov .x15 .x12]

/-- A group's start: the low 62 bits of `f` and `g` (`x5`, `x6`), their low
limbs times the last matrix (`x10`, `x11`), the matrix into `v26`, `v27`,
the multiple of `m` for `d, e` into `v28`, the carries cleared, and the rows
and their markers set; `x9` becomes `1 / (3 x10 ^ 2)` modulo `2^64`. -/
def groupStart (lo mo : Nat) : List Instr :=
  [.ldr .x .x5 .x0 (lo + 16), .ldr .x .x7 .x0 (lo + 32), veilX .x5 .x5, veilX .x7 .x7,
    .lsr .x .x6 .x5 32, .lsr .x .x8 .x7 32, .mov32 .x5 .x5, .mov32 .x7 .x7,
    .logicShift .orr .lsl .x .x5 .x5 .x7 30, .logicShift .orr .lsl .x .x6 .x6 .x8 30,
    .mul .x .x10 .x12 .x5, .madd .x .x10 .x13 .x6 .x10, .ubfx .x10 .x10 30 30,
    .mul .x .x11 .x14 .x5, .madd .x .x11 .x15 .x6 .x11, .ubfx .x11 .x11 30 30,
    .ldrq .v0 .x0 (lo + 16), .vop (.logic .eor .v0 .v0 .v25),
    .vop (.dup .s4 .v26 .x12), .vop (.ins .s4 .v26 1 .x14),
    .vop (.dup .s4 .v27 .x13), .vop (.ins .s4 .v27 1 .x15),
    .vop (.dupE .s4 .v24 .v0 2), .vop (.mul .v28 .v26 .v24),
    .vop (.dupE .s4 .v24 .v0 3), .vop (.mla .v28 .v27 .v24),
    .vop (.dupE .s4 .v24 .v30 0), .vop (.mul .v28 .v28 .v24),
    .vop (.logic .and .v28 .v28 .v31),
    .vop (.movi0 .v16), .vop (.movi0 .v17),
    .mov .x5 .x10, .lsl .x .x6 .x11 2,
    .orrImm .x8 .x11 1 3 0, .addShift .lsl .x .x9 .x10 .x10 1, .eorImm .x9 .x9 1 63 0] ++
  (List.replicate 3 [.mul .x .x7 .x10 .x9, .neg .x7 .x7, .addImm .x .x7 .x7 2, .mul .x .x9 .x9 .x7]).flatten ++
  addr .x16 lo ++ addr .x17 mo

/-- A group's end: the last limbs' carries stored, and the group's matrix
read from the rows into `x12`–`x15`. -/
def groupEnd : List Instr :=
  [.vop (.shift .ushr .d2 .v16 .v16 30), .vop (.shift .ushr .d2 .v17 .v17 30),
    .vop (.perm .uzp1 .s4 .v0 .v16 .v17), .vop (.logic .eor .v0 .v0 .v25), .strq .v0 .x16 0,
    .movz .x .x7 0x4000 1, .add .x .x13 .x7 .x5, .addShift .lsl .x .x15 .x6 .x7 2,
    .lsl .x .x12 .x5 30, .lsl .x .x14 .x6 28, .asr .x .x13 .x13 31, .asr .x .x15 .x15 33,
    .mul .x .x7 .x13 .x11, .sub .x .x12 .x12 .x7, .mul .x .x7 .x15 .x11, .sub .x .x14 .x14 .x7,
    .mul .w .x12 .x12 .x9, .mul .w .x14 .x14 .x9,
    .lsl .x .x12 .x12 32, .asr .x .x12 .x12 32, .lsl .x .x14 .x14 32, .asr .x .x14 .x14 32,
    .subImm .x .x2 .x2 1]

/-- The limbs of a chunk after its steps 1, 2, 4 and 6. -/
def chunkAfter : Nat → Option Nat
  | 1 => some 0 | 2 => some 1 | 4 => some 2 | 6 => some 3 | _ => none

/-- The limbs of the last chunk after the group's steps 25, 26, 28 and 29. -/
def tailAfter : Nat → Option Nat
  | 25 => some 0 | 26 => some 1 | 28 => some 2 | 29 => some 3 | _ => none

/-- A group: step 0; `c` chunks of steps 1 to 6 with four limbs each; `4 - c`
times steps 19 to 24 alone; steps 25 to 29 with the last four limbs. Steps
1 to 24 in phase are steps `k` and `k + 6`, `k + 12`, `k + 18`: a step
depends on its number only modulo 6. -/
def group (lo mo c : Nat) : Code Instr Cond :=
  .seq (.block (groupStart lo mo ++ stepCode 0 ++ const64 .x3 (BitVec.ofNat 64 c)))
    (.seq (.loop (.block (stepsLimbs [1, 2, 3, 4, 5, 6] chunkAfter ++ [.subImm .x .x3 .x3 1]))
        (.nonzero .x .x3))
      (.seq (if c < 4 then
            .seq (.block (const64 .x3 (BitVec.ofNat 64 (4 - c))))
              (.loop (.block (stepsLimbs [19, 20, 21, 22, 23, 24] (fun _ => none) ++ [.subImm .x .x3 .x3 1]))
                (.nonzero .x .x3))
          else .block [])
        (.block (stepsLimbs [25, 26, 27, 28, 29] tailAfter ++ groupEnd))))

/-- The core: the setup, then the groups. -/
def core (lo mo md count c : Nat) : Code Instr Cond :=
  .seq (.block (setup md count)) (.loop (group lo mo c) (.nonzero .x .x2))

/-! ## The inversion

`[acc] = [base]^(m - 2)` for the modulus `m` at `mo` of a shared, seeded
`InvCfg` of up to five words (`vg_inv4`, `vg_inv5`), the inverse of `[base]`
in Montgomery form (zero for zero). Nothing of the modulus is in the code: it
reads `m` at `mo`, the seed `S = 2^(5 B) R² mod m` at `sd` and `-m⁻¹ mod 2^64`
at `md`. `f = m`, `g = base` (below `m`), `d = 0`, `e = S` in 12 limbs, then
the core's groups, which keep `d base ≡ f S` and `e base ≡ g S` modulo `m`
and end with `f = ±1`; then `d + 32 m` in words, divided by `2^(5 B)` by
Montgomery reduction (`redSteps`, at most 63 bits a step) and brought below
`m`, and negated modulo `m` if `f = -1`, as the scalar inversion's
`finishSeed`. -/

/-- The veil, `0x5555…55`. -/
def veil : Nat := 0x5555555555555555

/-- Limbs: 12, for up to 320 bits. -/
def limbsOf (_ : InvCfg) : Nat := 12

/-- Groups after the first: 23 up to 256 bits (four words), else 29 (up to
320) (`Proof/Divstep/PeriodThree.lean`'s `periodThree_zero`). -/
def groupsOf (P : InvCfg) : Nat := if P.M.n ≤ 4 then 23 else 29

/-- The entries' offset, the table's rounded up to 16, and the modulus's
limbs' after them. -/
def loOf (P : InvCfg) : Nat := (P.tbl + 15) / 16 * 16
def moOf (P : InvCfg) : Nat := loOf P + 16 * (limbsOf P + 1)

/-- The shifts of the Montgomery reduction by `2^(5 B)`, at most 63 bits each. -/
def redSteps (P : InvCfg) : List Nat := if 5 * P.B ≤ 63 then [5 * P.B] else [5 * P.B - 32, 32]

/-- Limb `k` of 30 bits (32 for the top limb `L - 1`) of the `n`-word number
at `src` into `r`, through `t`. -/
def limbAt (n L src : Nat) (r t : Reg) (k : Nat) : List Instr :=
  let b := 30 * k
  let width := if k + 1 < L then 30 else 32
  if 64 * n ≤ b then [.movZr r]
  else
    let w := b / 64
    let o := b % 64
    if o + width ≤ 64 ∨ n ≤ w + 1 then [ld r (src + 8 * w), .ubfx r r o (min width (64 - o))]
    else [ld r (src + 8 * w), ld t (src + 8 * (w + 1)), .extr .x r t r o, .ubfx r r 0 width]

/-- Entry `k + 1`: `f_k = m_k`, `g_k`, `d_k = 0`, `e_k = S_k`, veiled. -/
def entry (P : InvCfg) (sd k : Nat) : List Instr :=
  let n := P.M.n
  let L := limbsOf P
  let off := loOf P + 16 * (k + 1)
  limbAt n L P.M.mo .x3 .x4 k ++ limbAt n L P.base .x2 .x4 k ++
    [.logicShift .orr .lsl .x .x3 .x3 .x2 32, veilX .x3 .x3, st .x3 off] ++
    limbAt n L sd .x3 .x4 k ++ [.lsl .x .x3 .x3 32, veilX .x3 .x3, st .x3 (off + 8)]

/-- The entries, and the modulus's limbs in pairs. -/
def neonInit (P : InvCfg) (sd : Nat) : List Instr :=
  let n := P.M.n
  let L := limbsOf P
  (List.range L).flatMap (entry P sd) ++
  (List.range (L / 2)).flatMap fun i =>
    limbAt n L P.M.mo .x3 .x4 (2 * i) ++ limbAt n L P.M.mo .x2 .x4 (2 * i + 1) ++
      [.logicShift .orr .lsl .x .x3 .x3 .x2 32, st .x3 (moOf P + 8 * i)]

/-- Limb `k` of `d` (its word, unveiled) into `x2`. -/
def dLimb (P : InvCfg) (k : Nat) : List Instr :=
  [ld .x2 (loOf P + 16 * (k + 1) + 8), veilX .x2 .x2, .mov32 .x2 .x2]

/-- Word `i` of `d` modulo `2^(64 (n + 1))` into `r`: the limbs below the
top one that overlap it, shifted, ORed, and the top limb sign-extended. -/
def dWord (P : InvCfg) (r : Reg) (i : Nat) : List Instr :=
  let L := limbsOf P
  let low := (List.range (L - 1)).filter fun k => 30 * k < 64 * i + 64 ∧ 64 * i < 30 * k + 30
  let piece (k : Nat) : List Instr :=
    dLimb P k ++ (if 64 * i ≤ 30 * k then [.lsl .x .x2 .x2 (30 * k - 64 * i)] else [.lsr .x .x2 .x2 (64 * i - 30 * k)]) ++
      [.logic .orr .x r r .x2]
  let p := 30 * (L - 1)
  let top : List Instr :=
    if 64 * i + 64 ≤ p then []
    else dLimb P (L - 1) ++ [.lsl .x .x2 .x2 32, .asr .x .x2 .x2 32] ++
      (if 64 * i ≤ p then [.lsl .x .x2 .x2 (p - 64 * i)] else [.asr .x .x2 .x2 (min 63 (64 * i - p))]) ++
      [.logic .orr .x r r .x2]
  [.movZr r] ++ low.flatMap piece ++ top

/-- One step of Montgomery reduction by `2^k` of the `n + 1` words in
`acc n`: `j = w₀ (-m⁻¹) mod 2^k` in `x16`, `+ j m`, `>> k`. -/
def redStep (P : InvCfg) (md k : Nat) : List Instr :=
  let n := P.M.n
  let ts := (acc n).take (n + 1)
  [ld .x16 md, .mul .x .x16 .x16 (ts.getD 0 .x8), .ubfx .x16 .x16 0 k] ++
  row .x0 .x16 ts (mWords P.M.mo 0 n) ++
  (List.range n).map (fun i => .extr .x (ts.getD i .x8) (ts.getD (i + 1) .x8) (ts.getD i .x8) k) ++
  [.lsr .x (ts.getD n .x8) (ts.getD n .x8) k]

/-- The end: `d` two's complement in `n + 1` of the `n + 2` registers
`acc n`; the sign of `f` (bit 1 of its low limb) as `n + 1` words at `f`'s
slot of the scalar inversion (`sFS`, all ones for `f < 0`); then `d + 32 m`
(the last register cleared), divided by `2^(5 B)` (`redSteps`) and brought
below `m`, at `a`'s slot (`sAS`); then the scalar inversion's `finishSeed`:
`acc = -a mod m` if `f < 0`, else `a`. -/
def neonFinish (P : InvCfg) (md : Nat) : List Instr :=
  let n := P.M.n
  let ts := acc n
  (List.range (n + 1)).flatMap (fun i => dWord P (ts.getD i .x8) i) ++
  [ld .x3 (loOf P + 16), veilX .x3 .x3, .ubfx .x3 .x3 1 1, .neg .x3 .x3] ++
  (List.range (n + 1)).map (fun i => st .x3 (P.sFS + 8 * i)) ++
  [.movZr (ts.getD (n + 1) .x8), .movz .x .x7 0 0, .movz .x .x16 32 0] ++
  row .x0 .x16 ts (mWords P.M.mo 0 n) ++
  (redSteps P).flatMap (redStep P md) ++
  csubR P.M (low n) (top n) ++ stores (low n) P.sAS ++
  [.movz .x .x12 0 0] ++ P.finishSeed

/-- The inversion of a seeded `InvCfg` `P` (seed at `sd`, `-m⁻¹` at `md`) by the NEON core. -/
def invNeon (P : InvCfg) (sd md : Nat) : Prog isa :=
  .seq (.block (neonInit P sd))
    (.seq (core (loOf P) (moOf P) md (groupsOf P + 1) (limbsOf P / 4 - 1))
      (.block (neonFinish P md)))

/-- Whether a shared inversion runs the NEON core: four or five words, and at
most 95 bits for its reduction by `2^(5 B)` (`redSteps`). -/
def useNeon (P : InvCfg) : Bool := (P.M.n == 4 || P.M.n == 5) && P.B ≤ 19

end VG.Impl.Weierstrass.AArch64.Neon

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64

/-- `[acc] = [base]^(p - 2)`: by the NEON core (`Neon.invNeon`) for a shared
inversion of four or five words, else by scalar divsteps (`InvCfg.invScalar`).
At four and five words the NEON core measured faster on Neoverse N2 and V3 and
on Apple's cores; at more words it was slower on Neoverse V3. -/
def InvCfg.inv (P : InvCfg) : Prog isa :=
  match P.seed with
  | some (sd, md) => if Neon.useNeon P then Neon.invNeon P sd md else P.invScalar
  | none => P.invScalar

end VG.Impl.Weierstrass.AArch64
