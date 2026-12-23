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
where the next step's is written while it runs (`step`). A quadrupling is a
doubling of `a = -3`, `M = 3 (X - ZZ) (X + ZZ)`, in three levels of products,
run twice (`dblBody`), then the products `ZZ x` and `ZZZ y` of the first
addition after it (`prep`).

## The working space

The slots of the accumulators' elements are from `W4` (`SE`, `SA`, `SB`, `ST`
as in `Pts.lean`, then `SN`); the bits of `B` at
`TB4`; the two entries selected at `EN4` and `EN24`, and their signs at `SG4`;
`K`'s rows at `r10 + KR` (`P384Mul8n.lean`); and the element one at `ONE`.
The pass is in the opmask register `k7`, which nothing else writes: a
check of it moves it to `rax` (`passRd`), which every step writes anyway.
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

/-! ## The doubling, twice

The quadrupling as a doubling run twice: `[ZZ, ZZZ, Y, X]` in slot `SA` to the same for the double, with `V = 4 Y²`, `M = 3 (X² - ZZ²)`,
`W = 2 Y V`, `S = X V`: `X₁ = M² - 2 S`, `Y₁ = M (S - X₁) - W Y`, `ZZ₁ = ZZ V`, `ZZZ₁ = ZZZ W`. Then `[R, P]` for the entry in slot `SE`. -/

/-- `[4 Y², X² - ZZ²]`'s factors (and `4 Y²` twice more). -/
def dbl1 : List Instr := limbs 8 (masks) fun i =>
  [ldq 16 SA i, adq 17 16 16, pmq 17 17 2 2 2 2, pmq 18 16 3 3 3 3, pmq 19 16 0 0 0 0, suq 20 18 19, adq 21 18 19,
    mvq i 17, bdq i 20 30, mvq (8 + i) 17, bdq (8 + i) 21 30]

/-- After `[V, X² - ZZ², _, _]`: `[W, S, ZZ₁, M²]`'s factors, with `M` in slot `ST`. -/
def dbl2 : List Instr := limbs 8 (masks) fun i =>
  [pmq 16 i 0 0 0 0, pmq 17 i 1 1 1 1, adq 18 17 17, adq 17 18 17, ldq 19 SA i, adq 20 19 19, pmq 21 20 2 2 2 2,
    pmq i 19 2 3 0 0, bdq i 21 31, bdq i 17 28, mvq (8 + i) 16, bdq (8 + i) 17 28, stq ST i 17]

/-- After `[W, S, ZZ₁, M²]`: `[ZZZ₁, W Y, M (S - X₁)]`'s factors, with `ZZ₁` and `X₁` in slot `SA`. -/
def dbl3 : List Instr := limbs 8 (masks) fun i =>
  [pmq 23 i 2 2 2 2, pmq 16 i 0 0 0 0, pmq 17 i 1 1 1 1, pmq 18 i 3 3 3 3, adq 19 17 17, suq 19 18 19, suq 20 17 19, bdq 23 19 28,
    ldq 21 ST i, ldq 22 SA i, pmq i 22 1 1 1 1, bdq i 16 30, bdq i 21 27, pmq (8 + i) 22 2 2 2 2, bdq (8 + i) 16 31, bdq (8 + i) 20 27,
    stq SA i 23]

/-- After `[ZZZ₁, W Y, M (S - X₁), _]`: `[ZZ₁, ZZZ₁, Y₁, X₁]` in slot `SA`. -/
def dbl4 : List Instr := limbs 8 (masks) fun i =>
  [ldq 16 SA i, pmq 17 i 2 2 2 2, pmq 18 i 1 1 1 1, suq 17 17 18, pmq 19 i 0 0 0 0, bdq 16 19 30, bdq 16 17 29, stq SA i 16]

/-- A doubling. -/
def dblBody : Prog isa :=
  .seq (.block dbl1) <| .seq mul8n <| .seq (.block dbl2) <| .seq mul8n <| .seq (.block dbl3) <| .seq mul8n (.block dbl4)

/-- The doublings, `rcx` of them. -/
def dblLoop : Prog isa := .loop (.seq dblBody (.block [.alu .sub .rcx (.imm 1)])) .ne

/-- `[ZZ x, ZZZ y]`'s factors, for the entry `(x, y)` in slot `SE`. -/
def prep1 : List Instr := limbs 8 [] fun i => [ldq 16 SA i, ldq 17 SE i, pmq i 16 0 1 0 1, pmq (8 + i) 17 0 1 0 1]

/-- After `[ZZ x, ZZZ y, _, _]`: `[_, _, R, P]` in slot `SB`. -/
def prep2 : List Instr := limbs 8 (masks) fun i =>
  [ldq 16 SA i, pmq 17 i 1 1 1 1, pmq 18 16 2 2 2 2, suq 17 17 18, pmq 19 i 0 0 0 0, pmq 20 16 3 3 3 3, suq 19 19 20, bdq 17 19 28, stq SB i 17]

/-- The entry's `R` and `P`. -/
def prep : Prog isa := .seq (.block prep1) <| .seq mul8n (.block prep2)

/-- An addition to its first products, and their copy into slot `SE`. -/
def stepA : Prog isa := .seq (.block madd1N) (.seq mul8n (.block stSE))

/-- The rest of the addition. -/
def stepB : Prog isa := .seq (.block madd2L) <| .seq mul8n <| .seq (.block (madd3 8 W4 true)) <| .seq mul8n (.block (madd4 8 W4 true))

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

/-- The entry of digit `rbx` to `r11` (`x`, then `y` not negated), `r9` all ones if its top tooth is clear (it is negated). -/
def selBody : Prog isa :=
  .seq (.block (K4.hsignMask 4 0 ++ ([.mov .r9 (.reg .rcx)] : List Instr) ++ K4.hdigit 4 0 ++ index ++ table4)) (.block P384.SelKfrt.selK)

/-- A call of it. -/
def sel : Prog isa := .call "vg_p384_hcomb_sel_ifma" selBody

/-- `r11` at `rdi + d`. -/
def enR (d : Nat) : List Instr := [.mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 d))]

/-- The entries of the digits `rbx` and `rbx + 16` to `EN4` and `EN24`, then into slot `f` (their signs at `SG4`), then `rbx` less `c - 16`. -/
def selPair (f c : Nat) : Prog isa :=
  .seq (.block (enR EN4)) <| .seq sel <|
  .seq (.block (([.store (at_ .rdi (SG4 + 8)) .r9, .mov .r13 (.reg .r12), .alu .add .rbx (.imm 16)] : List Instr) ++ enR EN24)) <| .seq sel <|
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
rows, the signs and the element one; the pass in `k7`. -/
def init4 : Prog isa :=
  .seq (.block (WinCfg.addConst 6 P384.Comb.KS P384.Comb.KD P384.HComb.c0)) <| .seq (bits P384.Comb.KD TB2 56) <|
  .block (retab 2 ++ setConst 8 RI4 (limbWords P384.rInv) ++ setConst 30 P384.Comb.KC P384.knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 P384.Comb.KC))] : List Instr) ++ setConst 12 (P384.Comb.KC + KR) kRowsNum ++
    setConst 8 SG4 0 ++ setConst 8 ONE 1 ++ ([.alu32 .xor .rbx (.reg .rbx), .kxorw .k7 .k7 .k7] : List Instr))

/-- The first points (digits 0 and 16) to slot `ST`, the next (1 and 17) to
`SE`, and the accumulators from them: `(1, 1, y, x)` of the first and `R`
and `P` of the next. -/
def set4 : Prog isa :=
  .seq (selPair ST 16) <| .seq (.block [.alu .add .rbx (.imm 1)]) <| .seq (selPair SE 16) <|
  .block (start1 8 W4 ++ rhoZ 8 ONE ++ start2 8 W4 ++ ([.mov .r15 (.reg .r13), .mov .r14 (.reg .r12)] : List Instr))

/-- After the first pass: the bits of `B` and `⌊B / 2⌋` at `TB4` (rounds 0
and 1), the first points (digits 0 and 16), and two doublings. -/
def pre1 : Prog isa :=
  .seq (.block (retab 0 ++ ([.mov32 .rbx (.imm 0)] : List Instr))) <| .seq (selPair SE 16) <|
  .block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12), .mov32 .rcx (.imm 2)]

/-- After the second: the first accumulator into slot `SA` from `SLOTS`, for
the sum (`hsum4`), and one doubling, of which the sum takes the second's. -/
def pre2 : List Instr := part2 8 P384.SLOTS W4 ++ [.mov32 .rcx (.imm 1)]

/-- The pass, from `k7`, compared with `n`. -/
def passRd (n : Nat) : List Instr := [.kmovwR .rax .k7, .alu .cmp .rax (.imm (BitVec.ofNat 32 n))]

/-- The next pass, to `k7`, and whether it is the second. -/
def passInc : List Instr := [.kmovwR .rax .k7, .alu .add .rax (.imm 1), .kmovwK .k7 .rax, .alu .cmp .rax (.imm 1)]

/-- The doublings, and after the first pass `R` and `P` of its first points. -/
def tail : Prog isa :=
  .seq dblLoop <| .seq (.block (passRd 1)) (.ite .ne (.block []) (.seq mid prep))

/-- The two passes: the accumulators quadrupled after the first, and the
second doubled after the second. -/
def passes : Prog isa :=
  .loop (.seq (.loop step4 .ne) <|
    .seq (.block passInc) <|
    .seq (.seq (.ite .ne (.block pre2) pre1) tail) (.block (passRd 2))) .ne

/-! ## The sum

`Comb.lean`'s `hsum` of the first accumulator and twice the second, but that
the second is doubled with the first, after the first is in a slot of its own
(`pre2`), and that `ρ` multiplies `U₁` rather than `R²`, which
the last two blocks take into account. -/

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

/-- The doubled second accumulator's halves into slot `SB`. -/
def part2b (w : Nat) : List Instr :=
  ((List.range n).map fun i => ld true n w i SA i) ++ (List.range n).map fun i => .e5ExtractStore (sl n base SB i) (v i) 1

/-- The first accumulator and twice the second, after the passes, `ρ⁻¹` at `d`. -/
def hsum4 (mul4 : Prog isa) (w d : Nat) : Prog isa := .seq (.block (part2b n base w)) (sumPk n base mul4 d)

end

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero, but `k₁` and `n - k₁`. -/
def comb4 (M : Mod) : Prog isa :=
  .seq init4 <| .seq set4 <| .seq mid <| .seq passes <| .seq (hsum4 8 P384.SLOTS P384.mul4 W4 RI4) (P384.Comb.toR M)

end VG.Impl.Fe48.X86_64.P384.HComb4
