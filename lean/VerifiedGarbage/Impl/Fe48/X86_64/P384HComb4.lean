module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Mul8n
public import VerifiedGarbage.Impl.Fe48.X86_64.P384SelKfrt

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by the signed comb of four rounds

`[k]G` for a secret `k`, in vectors (`P384.lean`), from Hamburg's signed comb's
table (`VG_P384_HCOMB64`: 16 combs of 6 teeth 4 bits apart, 32 entries each,
plain) for `B = k + (2^384 - 1 - n) / 2`. The halves of the `zmm` registers
are two accumulators: the first adds the digits of round 2 and the second
those of round 3 (a pass), each is quadrupled, and they add those of rounds 0
and 1 (a second pass, by the same loop); the sum is the first and twice the
second.

The products are `mul8n`'s (`P384Mul8n.lean`), whose operands are not carried.
An addition is `Comb.lean`'s, but that the entry it adds is in slot `SN`,
where the next step's is written while it runs (`step`). A quadrupling is two
doublings of `a = -3`, `M = 3 (X - ZZ) (X + ZZ)`, in six levels of products
(`quad1`–`quad7`), with the products `ZZ x` and `ZZZ y` of the first addition
after it.

## The working space

The slots of the accumulators' elements are from `W4` (`SE`, `SA`, `SB`, `ST`
as in `Pts.lean`, then `SN` and the quadrupling's `TQ`); the bits of `B` at
`TB4`; the two entries selected at `EN4` and `EN24`, and their signs at `SG4`;
`K`'s rows at `r10 + KR` (`P384Mul8n.lean`); and the element one at `ONE`.
The pass is in `rbp`, which no step writes.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.HComb4

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb
open VG.Impl.Fe48.X86_64.P384 (mul8nZ)

def W4 : Nat := 4096
def SN : Nat := 4
def TQ : Nat := 5
def TB4 : Nat := 2240
def EN24 : Nat := 3008
def EN4 : Nat := 3136
def SG4 : Nat := 3696
def ONE : Nat := 8112

/-- A call of `mul8n`. -/
def mul8n : Prog isa := .call "vg_p384_mul8_ifma" (.block mul8nZ)

/-- The masks of the lanes 0, 1, 2, 3, and 2 and 3, in registers 31 down to 27. -/
def masks : List Instr := [ms true 31 1, ms true 30 2, ms true 29 4, ms true 28 8, ms true 27 12]

abbrev ldq (d f i : Nat) : Instr := ld true 8 W4 d f i
abbrev stq (f i r : Nat) : Instr := st true 8 W4 f i r
abbrev pmq (d a i0 i1 i2 i3 : Nat) : Instr := pm true d a i0 i1 i2 i3
abbrev bdq (d a m : Nat) : Instr := bd true d a m
abbrev adq (d a b : Nat) : Instr := ad true d a b
abbrev suq (d a b : Nat) : Instr := su true d a b
abbrev mvq (d a : Nat) : Instr := mv true d a

/-! ## The addition -/

/-- `Comb.madd1`, with the entry from slot `SN`. -/
def madd1N : List Instr := limbs 8 [ms true 29 12] fun i => let t := (16 + ·)
  [ldq i SA i, ldq (t 0) SB i, ldq (8 + i) SN i, bdq i (t 0) 29, bdq (8 + i) (t 0) 29]

/-- The first products into slot `SE`. -/
def stSE : List Instr := (List.range 8).map fun i => stq SE i i

/-- `Comb.madd2`, with the first products from slot `SE`. -/
def madd2L : List Instr := limbs 8 [ms true 31 1, ms true 30 8] fun i => let t := (16 + ·)
  [ldq i SE i, pmq (8 + i) i 3 3 3 3, ldq (t 0) SA i, pmq (t 0) (t 0) 0 0 3 0, ldq (t 1) SB i, bdq (t 0) (t 1) 30, bdq (t 0) i 31, mvq i (t 0)]

/-- The pair of entries selected, `(x, y)` from `EN4` and from `EN24`, as limbs into lanes 0 and 1 of the halves of the slot at `r11`
(and `x` into lanes 2 and 3), each `y` negated where its sign at `SG4` (lanes 1 and 5) is all ones. -/
def pairLimb (i : Nat) : List Instr :=
  let o := if i = 7 then 40 else 6 * i
  [.evBroadcastLoad (v i) (at_ .rdi (EN4 + o)), .evBroadcastLoad (v 16) (at_ .rdi (EN24 + o)), .e5op (.vinserti64x4 (v i) (v i) (v 16) 1),
    .evBroadcastLoad (v 17) (at_ .rdi (EN4 + 48 + o)), .evBroadcastLoad (v 18) (at_ .rdi (EN24 + 48 + o)),
    .e5op (.vinserti64x4 (v 17) (v 17) (v 18) 1), bdq i 17 29] ++
  (if i = 7 then [.e5op (.shift .vpsrlq (v 7) (v 7) 16)] else [.zbcst .vpandq (xr i) (xr i) (at_ .r10 96)]) ++
  [.e5op (.bin .vpxorq (v i) (v i) (v 30)), .e5op (.bin .vpsubq (v i) (v i) (v 30)), .e5Store (at_ .r11 (64 * i)) (v i)]

/-- The pair conversion, into the slot at `r11`. -/
def pairP : List Instr := [.e5Load (v 30) (at_ .rdi SG4), ms true 29 2] ++ (List.range 8).flatMap pairLimb

/-- A call of it. -/
def pairFn : Prog isa := .call "vg_p384_hcomb_pair_ifma" (.block pairP)

/-- `r11` at slot `f`. -/
def ptr11 (f : Nat) : List Instr := [.mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 (W4 + 512 * f)))]

/-! ## The quadrupling

Of `[ZZ, ZZZ, Y, X]` in slot `SA`, and the entry `(x, y)` in lanes 0 and 1 of slot `SE`. The first doubling's `V = 4 Y²`,
`W = 2 Y V`, `S = X V`, `M = 3 (X² - ZZ²)`: `X₁ = M² - 2 S`, `Y₁ = M (S - X₁) - W Y`, `ZZ₁ = ZZ V`, `ZZZ₁ = ZZZ W`. -/

/-- `[4 Y², X² - ZZ², ZZ x, ZZZ y]`'s factors. -/
def quad1 : List Instr := limbs 8 (masks) fun i =>
  [ldq 16 SA i, adq 17 16 16, pmq 17 17 2 2 2 2, pmq 18 16 3 3 3 3, pmq 19 16 0 0 0 0, suq 20 18 19, adq 21 18 19, pmq i 16 0 0 0 1,
    bdq i 17 31, bdq i 20 30, ldq 22 SE i, pmq (8 + i) 22 0 0 0 1, bdq (8 + i) 17 31, bdq (8 + i) 21 30]

/-- The first products into slot `ST`. -/
def stST : List Instr := (List.range 8).map fun i => stq ST i i

/-- After `[V, X² - ZZ², ZZ x, ZZZ y]` in slot `ST`: `[W, S, ZZ₁, M²]`'s factors. -/
def quad2 : List Instr := limbs 8 (masks) fun i =>
  [ldq i ST i, pmq 16 i 1 1 1 1, adq 17 16 16, adq 16 17 16, pmq (8 + i) i 0 0 0 0, ldq 18 SA i, adq 19 18 18, pmq 19 19 2 2 2 2,
    pmq i 18 3 3 0 0, bdq i 19 31, bdq i 16 28, bdq (8 + i) 16 28]

/-- After `[W, S, ZZ₁, M²]`: `[ZZZ₁, W Y, M (S - X₁), X₁² - ZZ₁²]`'s factors, with `X₁` in slot `SE`. -/
def quad3 : List Instr := limbs 8 (masks) fun i =>
  [stq SB i i, pmq 16 i 1 1 1 1, pmq 17 i 3 3 3 3, adq 18 16 16, suq 18 17 18, suq 16 16 18, pmq 19 i 2 2 2 2, suq 20 18 19, adq 19 18 19,
    stq SE i 18, pmq i i 0 0 0 0, ldq 21 ST i, pmq 21 21 1 1 1 1, adq 22 21 21, adq 21 22 21, bdq i 21 29, bdq i 20 28, ldq 22 SA i,
    pmq (8 + i) 22 1 2 2 2, bdq (8 + i) 16 29, bdq (8 + i) 19 28]

/-- After `[ZZZ₁, W Y, M (S - X₁), X₁² - ZZ₁²]`, kept in slot `TQ`: the second doubling's `[V', M'², V ZZ x, W ZZZ y]`'s factors, with
`[_, _, 2 Y₁, M']` in slot `ST`. -/
def quad4 : List Instr := limbs 8 (masks) fun i =>
  [stq TQ i i, pmq 16 i 2 2 2 2, pmq 17 i 1 1 1 1, suq 16 16 17, adq 17 16 16, pmq 18 i 3 3 3 3, adq 19 18 18, adq 18 19 18, ldq 19 ST i,
    ldq 20 SB i, mvq i 17, bdq i 18 30, pmq 21 19 0 0 0 0, bdq i 21 29, pmq 21 20 0 0 0 0, bdq i 21 28, mvq (8 + i) 17, bdq (8 + i) 18 30,
    bdq (8 + i) 19 27, mvq 21 17, bdq 21 18 30, bdq 21 16 29, stq ST i 21]

/-- After `[V', M'², V ZZ x, W ZZZ y]`, kept in slot `SA`: `[W', S', ZZ₂, ZZ₂ x]`'s factors. -/
def quad5 : List Instr := limbs 8 (masks) fun i =>
  [stq SA i i, pmq (8 + i) i 0 0 0 0, ldq 16 SE i, ldq 17 ST i, pmq 17 17 0 0 0 0, ldq 18 SB i, pmq 18 18 2 2 2 2, pmq 19 i 2 2 2 2,
    mvq i 16, bdq i 17 31, bdq i 18 29, bdq i 19 28]

/-- After `[W', S', ZZ₂, ZZ₂ x]`: `[ZZZ₂, W' Y₁, M' (S' - X₂), ZZZ₂ y]`'s factors, with `X₂` in slot `SE`. -/
def quad6 : List Instr := limbs 8 (masks) fun i =>
  [stq SB i i, pmq 16 i 0 0 0 0, pmq 17 i 1 1 1 1, ldq 18 SA i, pmq 19 18 1 1 1 1, adq 20 17 17, suq 20 19 20, suq 17 17 20,
    stq SE i 20, ldq 21 ST i, mvq i 16, pmq 22 21 1 1 1 1, bdq i 22 29, ldq 22 TQ i, pmq (8 + i) 22 0 0 0 0, pmq 22 21 2 2 2 2,
    bdq (8 + i) 22 30, bdq (8 + i) 17 29, pmq 22 18 3 3 3 3, bdq (8 + i) 22 28]

/-- After `[ZZZ₂, W' Y₁, M' (S' - X₂), ZZZ₂ y]`: the accumulator `[ZZ₂, ZZZ₂, Y₂, X₂]` in slot `SA`, and `[_, _, R, P]` for the entry
in slot `SB`. -/
def quad7 : List Instr := limbs 8 (masks) fun i =>
  [pmq 16 i 2 2 2 2, pmq 17 i 1 1 1 1, suq 16 16 17, ldq 18 SB i, ldq 19 SE i, pmq 20 18 2 2 2 2, pmq 21 i 0 0 0 0, bdq 20 21 30,
    bdq 20 16 29, bdq 20 19 28, stq SA i 20, pmq 21 i 3 3 3 3, suq 21 21 16, pmq 22 18 3 3 3 3, suq 22 22 19, bdq 21 22 28, stq SB i 21]

/-- An addition to its first products, and their copy into slot `SE`. -/
def stepA : Prog isa := .seq (.block madd1N) (.seq mul8n (.block stSE))

/-- The rest of the addition. -/
def stepB : Prog isa := .seq (.block madd2L) <| .seq mul8n <| .seq (.block (madd3 8 W4 true)) <| .seq mul8n (.block (madd4 8 W4 true))

/-- The quadrupling to its first products, and their copy. -/
def quadA : Prog isa := .seq (.block quad1) (.seq mul8n (.block stST))

/-- The rest of the quadrupling. -/
def quadB : Prog isa :=
  .seq (.block quad2) <| .seq mul8n <| .seq (.block quad3) <| .seq mul8n <| .seq (.block quad4) <| .seq mul8n <| .seq (.block quad5) <|
  .seq mul8n <| .seq (.block quad6) <| .seq mul8n (.block quad7)

/-! ## The entries

As `P384HComb.lean`'s, for the table of 16 combs and four rounds: the bits of
`B` at `TB2`, and those that a pass reads at `TB4` (`init4`). -/

def TB2 : Nat := 7168
def E2 : Nat := 3776

/-- The teeth: the signed comb's of four rounds, with the bits a pass reads at `TB4`. -/
def K4 : TCombCfg := { Ecdsa.X86_64.p384x.combCfgHJ Ecdsa.X86_64.p384h4 with bits := TB4 }

/-- `rdx` at the table of comb `rbx mod 16`. -/
def table4 : List Instr :=
  [.mov .rax (.reg .rbx), .alu .and .rax (.imm 15), .mov32 .rcx (.imm 3072), .mul .rcx, .leaSym .rdx Ecdsa.X86_64.p384h4.d.tsym, .alu .add .rdx (.reg .rax)]

/-- The entry of digit `rbx` to `en` (`x`, then `y` not negated), `r9` all ones if its top tooth is clear (it is negated). -/
def selBody (en : Nat) : Prog isa :=
  .seq (.block (K4.hsignMask 4 0 ++ ([.mov .r9 (.reg .rcx)] : List Instr) ++ K4.hdigit 4 0 ++ index ++ table4)) (.block (P384.SelKfrt.selK en))

/-- The entry of the first accumulator's digit. -/
def sel : Prog isa := .call "vg_p384_hcomb_sel_ifma" (selBody EN4)
/-- The entry of the second's. -/
def sel2 : Prog isa := .call "vg_p384_hcomb_sel2_ifma" (selBody EN24)
/-- The entries of the digits `rbx` and `rbx + 16` into slot `f` (their signs at `SG4`), then `rbx` less `c - 16`. -/
def selPair (f c : Nat) : Prog isa :=
  .seq sel <| .seq (.block [.store (at_ .rdi (SG4 + 8)) .r9, .mov .r13 (.reg .r12), .alu .add .rbx (.imm 16)]) <| .seq sel2 <|
  .seq (.block (([.store (at_ .rdi (SG4 + 40)) .r9, .alu .sub .rbx (.imm (BitVec.ofNat 32 c))] : List Instr) ++ ptr11 f)) pairFn

/-- The entries of the digits `rbx + 1` and `rbx + 17` into slot `SN`, while an addition runs. -/
def mid : Prog isa := .seq (.block [.alu .add .rbx (.imm 1)]) (selPair SN 17)

/-- The masks of the addition, from `r15` and `r14`. -/
def putKeep4 : List Instr :=
  ((List.range 4).map fun i => .store (at_ .r10 (240 + 8 * i)) .r15) ++ (List.range 4).map fun i => .store (at_ .r10 (272 + 8 * i)) .r14

/-- A step: the addition of the entry in `SN`, and while it runs, the next entry, but after the last. -/
def step4 : Prog isa :=
  .seq (.block (putKeep4 ++ [.alu .add .rbx (.imm 1)])) <| .seq stepA <|
  .seq (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12), .alu .cmp .rbx (.imm 15)]) <| .seq (.ite .ae (.block []) mid) <|
  .seq stepB (.block [.alu .cmp .rbx (.imm 16)])

/-! ## The comb -/

/-- `ρ⁻¹`'s limbs, for the sum (`hsum`). -/
def RI4 : Nat := 7680

/-- `n` blocks of 64 bytes from `a` to `o`, through `zmm0`. -/
def copyZ : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | n + 1, o, a => [.e5Load (.lo .xmm0) (at_ .rdi a), .e5Store (at_ .rdi o) (.lo .xmm0)] ++ copyZ n (o + 64) (a + 64)

/-- The bits that a pass reads, to `TB4`: those of `⌊B / 2^sh⌋`, then those of `⌊B / 2^(sh + 1)⌋`, from `TB2`. -/
def retab (sh : Nat) : List Instr := copyZ 6 TB4 (TB2 + sh) ++ copyZ 6 (TB4 + 384) (TB2 + sh + 1)

/-- The words of `K`'s rows, as one number. -/
def kRowsNum : Nat := krows.foldr (fun w a => w + 2 ^ 64 * a) 0

/-- `B`, the bits of `B` at `TB2` and those of `⌊B / 4⌋` and `⌊B / 8⌋` at
`TB4` (rounds 2 and 3, the first pass's), and the constants: `ρ⁻¹`, `K`'s
rows, the signs and the element one; the pass in `rbp`. -/
def init4 : Prog isa :=
  .seq (.block (WinCfg.addConst 6 P384.Comb.KS P384.Comb.KD P384.HComb.c0)) <| .seq (bits P384.Comb.KD TB2 56) <|
  .block (retab 2 ++ setConst 8 RI4 (limbWords P384.rInv) ++ setConst 30 P384.Comb.KC P384.knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 P384.Comb.KC))] : List Instr) ++ setConst 12 (P384.Comb.KC + KR) kRowsNum ++
    setConst 8 SG4 0 ++ setConst 8 ONE 1 ++ ([.alu32 .xor .rbx (.reg .rbx), .alu32 .xor .rbp (.reg .rbp)] : List Instr))

/-- The first points (digits 0 and 16) to slot `ST`, the next (1 and 17) to
`SE`, and the accumulators from them: `(1, 1, y, x)` of the first and `R`
and `P` of the next. -/
def set4 : Prog isa :=
  .seq (selPair ST 16) <| .seq (.block [.alu .add .rbx (.imm 1)]) <| .seq (selPair SE 16) <|
  .block (start1 8 W4 ++ rhoZ 8 ONE ++ start2 8 W4 ++ ([.mov .r15 (.reg .r13), .mov .r14 (.reg .r12)] : List Instr))

/-- Between the passes: the bits of `B` and `⌊B / 2⌋` at `TB4` (rounds 0
and 1), the first points (digits 0 and 16), and the accumulators quadrupled,
with `R` and `P` of those points. -/
def quadPhase : Prog isa :=
  .seq (.block (retab 0 ++ ([.mov32 .rbx (.imm 0)] : List Instr))) <| .seq (selPair SE 16) <|
  .seq (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12)]) <| .seq quadA <| .seq mid quadB

/-- The two passes. -/
def passes : Prog isa :=
  .loop (.seq (.loop step4 .ne) <|
    .seq (.block [.alu .add .rbp (.imm 1), .alu .cmp .rbp (.imm 1)]) <|
    .seq (.ite .ne (.block []) quadPhase) (.block [.alu .cmp .rbp (.imm 2)])) .ne

/-! ## The sum

`Comb.lean`'s `hsum` of the first accumulator and twice the second, but that
`ZZ` and `ZZZ` are plain (the doubling's `σ` is one, at `ONE`), and that `ρ`
multiplies `U₁` rather than `R²`, which the last two blocks take into account. -/

section
variable (n base : Nat)

/-- `sum2`, with `ρ U₁` in lane 1 for `ρ R²`. -/
def sum2k : List Instr := limbs n [mk 29 1, mk 30 2, mk 31 4] fun i => let t := (2 * n + ·)
  [sts n base SA i i, prm (t 0) i 0 0 0 0, bl (t 0) (n + i) 30, mov (n + i) (t 0), prm i i 2 2 2 2, lds n base (t 0) SE i, bl i (t 0) 29, lds n base (t 1) ST i,
    prm (t 1) (t 1) 0 0 0 0, bl i (t 1) 31]

/-- `sum3`, with `R` from slot `SA`, and `ρ U₁` kept in lane 3. -/
def sum3k : List Instr := limbs n [mk 29 1, mk 30 2, mk 31 4, mk 28 8] fun i => let t := (2 * n + ·)
  [lds n base (t 3) SA i, prm (t 0) (t 3) 1 1 1 1, prm (t 2) i 1 1 1 1, prm (t 1) i 2 2 2 2, prm (n + i) i 0 0 0 0, psb (t 0) (t 0) (n + i), psb (t 0) (t 0) (t 1),
    psb (t 0) (t 0) (t 1), psb (t 1) (t 1) (t 0), bl (n + i) (t 1) 29, prm (t 3) (t 3) 0 0 0 0, bl (n + i) (t 3) 28, bl i (t 0) 29, sts n base SB i i,
    lds n base i SE i, prm i i 1 1 1 1, lds n base (t 0) ST i, bl i (t 0) 30, lds n base (t 1) SA i, prm (t 1) (t 1) 3 3 3 3, bl i (t 1) 31, bl i (t 2) 28]

/-- `sum4`, with lane 3 of the products in lane 3. -/
def sum4k : List Instr := limbs n [mk 29 1, mk 30 2, mk 31 4] fun i => let t := (2 * n + ·)
  [prm (t 2) i 3 3 3 3, prm (t 0) i 0 0 0 0, psb (t 0) (t 0) i, prm (n + i) i 2 2 2 2, lds n base (t 1) SB i, prm i (t 1) 3 3 3 3, bl (n + i) i 30, bl i (t 1) 29,
    bl i (t 0) 30, bl i (t 2) 31]

/-- The sum, after the accumulators are in slots `SA` and `SB`. -/
def sumPk (mul4 : Prog isa) (d : Nat) : Prog isa :=
  .seq (.block (sum0 n base)) <| .seq mul4 <| .seq (.block (sum1 n base)) <| .seq mul4 <| .seq (.block (rhoV n d ++ sum2k n base)) <| .seq mul4 <|
  .seq (.block (sum3k n base)) <| .seq mul4 <| .seq (.block (sum4k n base)) mul4

/-- The first accumulator and twice the second, `ρ⁻¹` at `d` and one at `e`. -/
def hsum4 (mul4 : Prog isa) (w d e : Nat) : Prog isa :=
  .seq (.block (part2 n base w ++ rhoV n e)) <|
  .seq (.seq (.block (dw0 n base)) <| .seq mul4 <| .seq (.block (dw1 n base)) <| .seq mul4 <| .seq (.block (dw2 n base)) <| .seq mul4 <|
    .seq (.block (dw3 n base)) <| .seq mul4 (.block (dw4 n base))) <|
  sumPk n base mul4 d

end

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero, but `k₁` and `n - k₁`. -/
def comb4 (M : Mod) : Prog isa :=
  .seq init4 <| .seq set4 <| .seq mid <| .seq passes <| .seq (hsum4 8 P384.SLOTS P384.mul4 W4 RI4 ONE) (P384.Comb.toR M)

end VG.Impl.Fe48.X86_64.P384.HComb4
