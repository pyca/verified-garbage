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
* `minv = -m⁻¹ mod 2^30`, the number of groups `count ≥ 1`, and `c` (1 to 4) are
  constants of the code.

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
`v30` holds `-m⁻¹ mod 2^30`; the number of groups in `x2`;
the counter and the matrix of a group before the first, the identity times
`2^30`. -/
def setup (minv count : Nat) : List Instr :=
  const64 .x7 (BitVec.ofNat 64 minv) ++ [.vop (.ins .d2 .v30 0 .x7)] ++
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
def core (lo mo minv count c : Nat) : Code Instr Cond :=
  .seq (.block (setup minv count)) (.loop (group lo mo c) (.nonzero .x .x2))

/-! ## The inversion

`[acc] = [base]^(m - 2)` for the modulus `m = C + Cn` of an `InvCfg`, the
inverse of `[base]` in Montgomery form (zero for zero): `f = m`, `g = base`
(already below `m`), `d = 0`, `e = 128 R² mod m` in `L` limbs, then the
core's groups, which keep `d base ≡ f e₀` and `e base ≡ g e₀` modulo `m`
and end with `f = ±1`; then `(±d + 64 m) / 128` modulo `m` by one step of
Montgomery reduction by `2^7`, and a conditional subtraction. -/

/-- The veil, `0x5555…55`. -/
def veil : Nat := 0x5555555555555555

/-- The modulus `m = C + Cn`. -/
def modOf (P : InvCfg) : Nat := P.C + P.Cn

/-- The modulus's bits. -/
def bitsOf (P : InvCfg) : Nat := (modOf P).log2 + 1

/-- Limbs: 12 up to 320 bits, 16 up to 384, else 20. -/
def limbsOf (P : InvCfg) : Nat := if bitsOf P ≤ 320 then 12 else if bitsOf P ≤ 384 then 16 else 20

/-- Groups after the first: 23 up to 256 bits, 29 up to 320, 34 up to 384,
else 46 (`Proof/Divstep/PeriodThree.lean`'s `periodThree_zero`). -/
def groupsOf (P : InvCfg) : Nat :=
  if bitsOf P ≤ 256 then 23 else if bitsOf P ≤ 320 then 29 else if bitsOf P ≤ 384 then 34 else 46

/-- The entries' offset, the table's rounded up to 16, and the modulus's
limbs' after them. -/
def loOf (P : InvCfg) : Nat := (P.tbl + 15) / 16 * 16
def moOf (P : InvCfg) : Nat := loOf P + 16 * (limbsOf P + 1)

/-- Limb `k` of 30 bits of `x`, all of the rest for the top limb `L - 1`. -/
def limb (L x k : Nat) : Nat := if k + 1 < L then x / 2 ^ (30 * k) % 2 ^ 30 else x / 2 ^ (30 * k)

/-- `e₀ = 128 R² mod m`. -/
def e0Of (P : InvCfg) : Nat := 128 * (2 ^ (64 * P.M.n)) ^ 2 % modOf P

/-- Limb `k` of `[base]` into `x2`, through `x4`. -/
def gLimb (P : InvCfg) (k : Nat) : List Instr :=
  let n := P.M.n
  let b := 30 * k
  let width := if k + 1 < limbsOf P then 30 else 32
  if 64 * n ≤ b then [.movZr .x2]
  else
    let w := b / 64
    let o := b % 64
    if o + width ≤ 64 ∨ n ≤ w + 1 then [ld .x2 (P.base + 8 * w), .ubfx .x2 .x2 o (min width (64 - o))]
    else [ld .x2 (P.base + 8 * w), ld .x4 (P.base + 8 * (w + 1)), .extr .x .x2 .x4 .x2 o, .ubfx .x2 .x2 0 width]

/-- Entry `k + 1`: `f_k`, `g_k`, `d_k = 0`, `e_k`, veiled. -/
def entry (P : InvCfg) (k : Nat) : List Instr :=
  let L := limbsOf P
  let off := loOf P + 16 * (k + 1)
  gLimb P k ++ const64 .x3 (BitVec.ofNat 64 (limb L (modOf P) k ^^^ veil)) ++
    [.logicShift .eor .lsl .x .x3 .x3 .x2 32, st .x3 off] ++
    const64 .x3 (BitVec.ofNat 64 ((limb L (e0Of P) k <<< 32) ^^^ veil)) ++ [st .x3 (off + 8)]

/-- The entries, and the modulus's limbs in pairs. -/
def neonInit (P : InvCfg) : List Instr :=
  let L := limbsOf P
  (List.range L).flatMap (entry P) ++
  (List.range (L / 2)).flatMap fun i =>
    const64 .x3 (BitVec.ofNat 64 (limb L (modOf P) (2 * i) + limb L (modOf P) (2 * i + 1) * 2 ^ 32)) ++
      [st .x3 (moOf P + 8 * i)]

/-- The registers of the words of `d` (`n + 1 ≤ 10`). -/
def dReg (i : Nat) : Reg :=
  match i with
  | 0 => .x5 | 1 => .x6 | 2 => .x7 | 3 => .x8 | 4 => .x9 | 5 => .x10 | 6 => .x11 | 7 => .x12
  | 8 => .x13 | _ => .x14

/-- Limb `k` of `d` (its word, unveiled) into `x2`. -/
def dLimb (P : InvCfg) (k : Nat) : List Instr :=
  [ld .x2 (loOf P + 16 * (k + 1) + 8), veilX .x2 .x2, .mov32 .x2 .x2]

/-- Word `i` of `d`, two's complement, into its register: the limbs below
the top one that overlap it, shifted, ORed, and the top limb sign-extended. -/
def dWord (P : InvCfg) (i : Nat) : List Instr :=
  let L := limbsOf P
  let r := dReg i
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

/-- `x16 = 0`, `x1` the mask of `f < 0` (bit 1 of `f`'s low limb), `d` into
`x5`… (`n + 1` words), `d := (d ^ x1) + 64 m - x1`, `j = d₀ minv mod 2^7`
in `x17`, `d += j m`, `d >>= 7`, and `[acc] = d - m` if that does not
borrow, else `d`. -/
def neonFinish (P : InvCfg) : List Instr :=
  let n := P.M.n
  let m := modOf P
  let mw (i : Nat) : BitVec 64 := BitVec.ofNat 64 (m / 2 ^ (64 * i))
  let m64w (i : Nat) : BitVec 64 := BitVec.ofNat 64 (64 * m / 2 ^ (64 * i))
  [.movZr .x16, ld .x1 (loOf P + 16), veilX .x1 .x1, .ubfx .x1 .x1 1 1, .neg .x1 .x1] ++
  (List.range (n + 1)).flatMap (dWord P) ++
  (List.range (n + 1)).map (fun i => .logic .eor .x (dReg i) (dReg i) .x1) ++
  (List.range (n + 1)).flatMap (fun i =>
    const64 .x2 (m64w i) ++ [if i = 0 then .adds .x (dReg i) (dReg i) .x2 else .adcs .x (dReg i) (dReg i) .x2]) ++
  (List.range (n + 1)).map (fun i => if i = 0 then .subs .x (dReg i) (dReg i) .x1 else .sbcs .x (dReg i) (dReg i) .x1) ++
  const64 .x17 P.M.minv ++ [.mul .x .x17 .x17 (dReg 0), .ubfx .x17 .x17 0 7] ++
  (List.range n).flatMap (fun i =>
    const64 .x2 (mw i) ++ [.mul .x .x3 .x2 .x17, if i = 0 then .adds .x (dReg i) (dReg i) .x3 else .adcs .x (dReg i) (dReg i) .x3]) ++
  [.adcs .x (dReg n) (dReg n) .x16] ++
  (List.range n).flatMap (fun i =>
    const64 .x2 (mw i) ++ [.umulh .x3 .x2 .x17, if i = 0 then .adds .x (dReg (i + 1)) (dReg (i + 1)) .x3
      else .adcs .x (dReg (i + 1)) (dReg (i + 1)) .x3]) ++
  (List.range n).map (fun i => .extr .x (dReg i) (dReg (i + 1)) (dReg i) 7) ++ [.lsr .x (dReg n) (dReg n) 7] ++
  (List.range n).flatMap (fun i =>
    const64 .x2 (mw i) ++ [if i = 0 then .subs .x .x3 (dReg i) .x2 else .sbcs .x .x3 (dReg i) .x2, st .x3 (P.acc + 8 * i)]) ++
  [.sbcs .x .x3 (dReg n) .x16] ++
  (List.range n).flatMap (fun i => [ld .x3 (P.acc + 8 * i), .cselc .x .x3 .x3 (dReg i) .hs, st .x3 (P.acc + 8 * i)])

/-- The inversion of `InvCfg` `P` by the NEON core. -/
def invNeon (P : InvCfg) : Prog isa :=
  .seq (.block (neonInit P))
    (.seq (core (loOf P) (moOf P) (P.M.minv.toNat % 2 ^ 30) (groupsOf P + 1) (limbsOf P / 4 - 1))
      (.block (neonFinish P)))

end VG.Impl.Weierstrass.AArch64.Neon
