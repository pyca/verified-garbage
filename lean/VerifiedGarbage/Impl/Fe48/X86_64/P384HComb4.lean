module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb

/-!
# P-384 on x86-64 with AVX512_IFMA: multiples of the generator by a signed comb, four accumulators

`[k]G` for a secret `k`, from Hamburg's signed comb's table (`VG_P384_HCOMB6`: 32 combs of 6 teeth 2 bits apart, 32
entries each) for `B = k + (2^384 - 1 - n) / 2`, as in `P384HComb.lean`: digit `j < 32` is comb `j`'s in round 0, and
digit `32 + c` comb `c`'s in round 1.

Four accumulators (`[ZZ, ZZZ, Y, X]`, with `ZZ` and `ZZZ` times `ρ`): in the low halves of the `zmm` registers, round
0's, and in the high halves round 1's. Each half runs two chains, chain 0 of its round's combs `0` to `15` and chain 1
of its combs `16` to `31`, their additions' products interleaved four to a vector as in the AVX2 comb
(`P384HCombAvx2.lean`), in instructions on `ymm` registers that `wid` makes the same instructions on `zmm` registers,
whose halves are slots of 32 bytes of the half's own. After the loop, each half's two sums are added, both halves in one
sum, then the second round's is doubled and added to the first's (`Comb.lean`'s `hsum`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.HComb4

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb
open VG.Impl.Fe48.X86_64.P384.Comb (KC KD EN E2 KS mul8 toR)
open VG.Impl.Fe48.X86_64.P384 (SLOTS)
open VG.Impl.Fe48.X86_64.P384.HComb (c0 sgV table K6)

/-! ## The working space

Besides the Booth comb's constants and entries (`P384Comb.lean`): the eight slots of the accumulators and their
elements, of 512 bytes each, from `WZ`, which a half's code has as slots of 32 bytes from `NB`; `B` at `KD` and the
table of its bits at `TB`; `ρ` at `RI0` for the loop, and `ρ` and `σ = R mod p` at `RI` and `SG` after it. -/

def WZ : Nat := 4096
def NB : Nat := 1024
def TB : Nat := 2240
def RI0 : Nat := 3072
def RI : Nat := 6208
def SG : Nat := 6272

/-- The slots after those of `Pts.lean`. -/
def U0 : Nat := 4
def U1 : Nat := 5
def U2 : Nat := 6
def SE2 : Nat := 7

/-- The teeth, with the table of bits at `TB`. -/
def K6Z : TCombCfg := { K6 with bits := TB }

/-! ## Code on `zmm` registers from code on `ymm` registers -/

/-- The operation on `zmm` registers. -/
def widO : EOp → Option E5Op
  | .bin o d a b => some (.bin o d a b)
  | .shift o d a n => some (.shift o d a n)
  | .vpermq d a o => some (.vpermq d a o)
  | .vpmadd52 h d a b => some (.vpmadd52 h d a b)
  | .vpternlogq d a b n => some (.vpternlogq d a b n)
  | .vpsraq d a n => some (.vpsraq d a n)
  | .vmovdqa64 d a => some (.vmovdqa64 d a)
  | _ => none

/-- An instruction of a half, whose slots of 32 bytes are from `nb`, on both halves: its operation on `zmm` registers,
a load or store of a slot one of both halves' slots of 64 bytes from `WZ`, and a load of a constant one into both
halves. -/
def wid1 (nb : Nat) : Instr → Instr
  | .eop o => match widO o with | some o' => .e5op o' | none => .eop o
  | .evLoad d m => match m with
    | { base := .r10, index := none, scale := 1, disp := _ } => .e5Broadcast d m
    | { base := .rdi, index := none, scale := 1, disp := o } => .e5Load d (at_ .rdi (WZ + 64 * ((o.toNat - nb) / 32)))
    | _ => .evLoad d m
  | .evStore m r => match m with
    | { base := .rdi, index := none, scale := 1, disp := o } => .e5Store (at_ .rdi (WZ + 64 * ((o.toNat - nb) / 32))) r
    | _ => .evStore m r
  | i => i

def wid (nb : Nat) (is : List Instr) : List Instr := is.map (wid1 nb)

/-! ## A half's blocks, on `ymm` registers

Its slots from `NB`, the second factors of products in registers `8` to `15`, and others from `16` (`t`). -/

section

def t (k : Nat) : Nat := 16 + k
def y (i : Nat) : Nat := 8 + i
def L (d f i : Nat) : Instr := lds 8 NB d f i
def S (f i r : Nat) : Instr := sts 8 NB f i r

/-- After the products `[U₂', S₂', Y P³, R (X P² - X')]` of chain 0's addition and its next: that addition's `Y'` into slot `SA`, and `[_, _, P', R']` of the next to slot `ST`. -/
def l0a : List Instr := limbs 8 [mk 31 4] fun i =>
  [L (t 0) SA i, prm (t 1) i 3 3 3 3, psb (t 1) (t 1) i, bl (t 0) (t 1) 31, S SA i (t 0), prm (t 2) i 0 0 0 1, prm (t 3) (t 0) 3 3 3 2,
    psb (t 2) (t 2) (t 3), S ST i (t 2)]

/-- Chain 1's `[ZZ x, ZZZ y, P'², R'²]` by its entry `(x, y)` in slot `SE`: `[ZZ, ZZZ, P', R']` by `[x, y, P', R']`. -/
def l0b : List Instr := limbs 8 [mk 31 12] fun i =>
  [L i SB i, L (t 0) ST i, bl i (t 0) 31, L (y i) SE i, bl (y i) (t 0) 31]

/-- After `[U₂, S₂, P'², R'²]`: products to slot `U1`; `[P, R, P', X']` (to slot `U0`) by `[P, R, P'², P'²]`. -/
def l1 : List Instr := limbs 8 [mk 30 3, mk 31 8] fun i =>
  [S U1 i i, L (t 0) SB i, prm (t 1) (t 0) 3 2 3 2, psb (t 1) i (t 1), L (t 2) ST i, L (t 3) SA i, bl (t 2) (t 3) 31, bl (t 2) (t 1) 30,
    S U0 i (t 2), prm (y i) i 2 2 2 2, bl (y i) (t 1) 30, mov i (t 2)]

/-- After `[P², R², P'³, X' P'²]`: products to slot `U2`; `[ZZ, X, P, ZZ']` by `[P², P², P², P'²]`. -/
def l2 : List Instr := limbs 8 [mk 30 4, mk 31 8] fun i =>
  [S U2 i i, L (t 1) SB i, prm (t 1) (t 1) 0 3 0 0, L (t 2) U0 i, prm (t 2) (t 2) 0 0 0 0, bl (t 1) (t 2) 30, L (t 3) SA i,
    prm (t 3) (t 3) 0 0 0 0, bl (t 1) (t 3) 31, prm (y i) i 0 0 0 0, L (t 4) U1 i, prm (t 4) (t 4) 2 2 2 2, bl (y i) (t 4) 31, mov i (t 1)]

/-- After `[ZZ P², X P², P³, ZZ' P'²]`: chain 1's `ZZ` and `X` into slot `SB`, chain 0's `ZZ` into slot `SA`, and the
second factors `[X P² - X₁, P³, P³, P'³]`. -/
def l3a : List Instr := limbs 8 [mk 30 1, mk 31 8] fun i =>
  [L (t 0) U2 i, prm (t 0) (t 0) 1 1 1 1, prm (t 1) i 2 2 2 2, prm (t 2) i 1 1 1 1, psb (t 0) (t 0) (t 1), psb (t 0) (t 0) (t 2),
    psb (t 0) (t 0) (t 2), psb (t 3) (t 2) (t 0), L (t 4) SB i, bl (t 4) i 30, bl (t 4) (t 0) 31, S SB i (t 4), L (t 5) SA i,
    prm (t 2) i 3 3 3 3, bl (t 5) (t 2) 30, S SA i (t 5), prm (y i) i 2 2 2 2, bl (y i) (t 3) 30, L (t 2) U2 i, prm (t 2) (t 2) 2 2 2 2,
    bl (y i) (t 2) 31]

/-- The first factors `[R, ZZZ, Y, ZZZ']`, whose second ones are in place. -/
def l3b : List Instr := limbs 8 [mk 30 1, mk 31 8] fun i =>
  [L i SB i, L (t 0) U0 i, prm (t 0) (t 0) 1 1 1 1, bl i (t 0) 30, L (t 1) SA i, prm (t 1) (t 1) 1 1 1 1, bl i (t 1) 31]

/-- After `[R (X P² - X₁), ZZZ P³, Y P³, ZZZ' P'³]`: chain 1's `ZZZ` and `Y` into slot `SB`, chain 0's `ZZZ` and `X` into slot `SA`; `[ZZ', ZZZ', Y', R']` by `[x', y', P'³, X' P'² - X'₁]` for the next entry `(x', y')` of chain 0 in slot `SE2`. -/
def l4 : List Instr := limbs 8 [mk 29 2, mk 30 4, mk 31 8] fun i =>
  [prm (t 0) i 0 0 0 0, psb (t 0) (t 0) i, L (t 1) SB i, bl (t 1) i 29, bl (t 1) (t 0) 30, S SB i (t 1), L (t 2) U2 i, L (t 3) U1 i,
    prm (t 3) (t 3) 3 3 3 3, prm (t 4) (t 2) 2 2 2 2, psb (t 3) (t 3) (t 4), prm (t 5) (t 2) 3 3 3 3, psb (t 3) (t 3) (t 5),
    psb (t 3) (t 3) (t 5), L (t 0) SA i, prm (t 1) i 3 3 3 3, bl (t 0) (t 1) 29, bl (t 0) (t 3) 31, S SA i (t 0), L (t 1) ST i,
    bl (t 0) (t 1) 31, L (y i) SE2 i, psb (t 5) (t 5) (t 3), bl (y i) (t 2) 30, bl (y i) (t 5) 31, mov i (t 0)]

/-- Chain 1's first entry, from slot `SE` to slot `U0`. -/
def c1 : List Instr := limbs 8 [] fun i => [L (t 0) SE i, S U0 i (t 0)]

/-- Chain 0's first entry `(x₀, y₀, 0, 1)`, from slot `SE` to slot `U1`, and `[1, x₁, y₁, x₀]` for chain 1's `(x₁, y₁)` in slot `U0`. -/
def c2 : List Instr := limbs 8 [mk 31 6] fun i =>
  [L (t 0) SE i, S U1 i (t 0), prm i (t 0) 3 3 3 0, L (t 1) U0 i, prm (t 1) (t 1) 0 0 1 0, bl i (t 1) 31]

/-- After `[ρ, X₁, Y₁, X₀]`: chain 1's accumulator `[ρ, ρ, Y₁, X₁]` into slot `SB`, and chain 0's `[ρ, ρ, _, X₀]` into slot `SA`. -/
def c3 : List Instr := limbs 8 [] fun i =>
  [prm (t 0) i 0 0 2 1, S SB i (t 0), prm (t 1) i 0 0 0 3, S SA i (t 1)]

/-- `[x, y, 0, y₀]` for chain 0's next entry `(x, y)` in slot `SE2`. -/
def c4 : List Instr := limbs 8 [mk 30 3, mk 31 8] fun i =>
  [L (t 0) SE2 i, pan i (t 0) 30, L (t 1) U1 i, prm (t 1) (t 1) 1 1 1 1, bl i (t 1) 31]

/-- After the last products: chain 0's last `Y'` into slot `SA`. -/
def l0f : List Instr := limbs 8 [mk 31 4] fun i =>
  [L (t 0) SA i, prm (t 1) i 3 3 3 3, psb (t 1) (t 1) i, bl (t 0) (t 1) 31, S SA i (t 0)]

/-- After the products `[R (U₁ P² - X), S₁ P³, ZZZ, _]` of the sum (`Comb.lean`'s `sum3`, with slots from `SLOTS`),
with `X` and `ZZ` in lanes `0` and `3` of slot `SB`: `[ZZ, ZZZ, Y, X]`, which products by `σ` give with `ZZ` and `ZZZ`
times `ρ`. -/
def sumZ : List Instr := limbs 8 [mk 30 2, mk 31 4] fun i =>
  [prm (t 0) i 0 0 0 0, prm (t 1) i 1 1 1 1, psb (t 0) (t 0) (t 1), lds 8 SLOTS (t 2) SB i, prm (t 3) (t 2) 3 3 3 0, prm (t 4) i 2 2 2 2,
    bl (t 3) (t 4) 30, bl (t 3) (t 0) 31, mov i (t 3)]

/-- The products into slots `SA`, `SB` and `SE`. -/
def toA : List Instr := (List.range 8).flatMap fun i => [sts 8 SLOTS SA i i, sts 8 SLOTS SB i i, sts 8 SLOTS SE i i]

end

/-! ## The entries -/

/-- The point of digit `rbx`, as `(x, y, 0, 0)`: `r9` all ones if its top tooth is clear (it is negated). -/
def point : Prog isa := .call "vg_p384_hcomb4_point_ifma" <|
  .seq (.block (K6Z.hsignMask 2 0 ++ ([.mov .r9 (.reg .rcx)] : List Instr) ++ K6Z.hdigit 2 0 ++ index ++ table)) <|
  .seq HComb.select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ limbsV)

/-- The points of digits `rbx + a` and `rbx + a + 32`, round `0`'s and round `1`'s of comb `rbx + a`, into the halves of slot `f`. -/
def pair (a f : Nat) : Prog isa :=
  .seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 a))]) <| .seq (pairF 8 WZ 32 f point) <|
  .block [.alu .sub .rbx (.imm (BitVec.ofNat 32 a))]

/-- `1` in lane `3` of both halves of slot `SE`. -/
def one1 : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++
    ([0, 32].flatMap fun h => (List.range 7).map fun i => .store (sc (WZ + 64 * (i + 1) + h + 24)) .rax) ++
    ([.mov32 .rax (.imm 1)] : List Instr) ++ [0, 32].map fun h => .store (sc (WZ + h + 24)) .rax

/-! ## The loop

In each half, its round's two chains: chain 0 of combs `0` to `15`, and chain 1 of combs `16` to `31`. -/

/-- The first entries of the chains (combs `16` and `0`), and chain 0's seconds' `U₂` and `S₂` (comb `1`). -/
def start : Prog isa :=
  .seq (pair 16 SE) <| .seq (.block (wid NB c1)) <| .seq (pair 0 SE) <| .seq (.block (one1 ++ wid NB c2 ++ rhoZ 8 RI0)) <|
  .seq mul8 <| .seq (.block (wid NB c3)) <| .seq (pair 1 SE2) <| .seq (.block (wid NB c4 ++ rhoZ 8 RI0)) mul8

/-- Step `j`, with `rbx` at `j` from `1`: combs `j`'s and `16 + j`'s entries added, and comb `j + 1`'s of chain 0 selected if `j < 15`. -/
def step : Prog isa :=
  .seq (.block (wid NB l0a)) <| .seq (pair 16 SE) <|
  .seq (.block ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 16)] : List Instr)) <| .seq (.ite .e (.block []) (pair 0 SE2)) <|
  .seq (.block (wid NB l0b)) <| .seq mul8 <| .seq (.block (wid NB l1)) <| .seq mul8 <| .seq (.block (wid NB l2)) <| .seq mul8 <|
  .seq (.block (wid NB l3a)) <| .seq (.block (wid NB l3b)) <| .seq mul8 <| .seq (.block (wid NB l4)) <| .seq mul8 (.block [.alu .cmp .rbx (.imm 16)])

/-! ## The sums -/

/-- Each half's two sums added (`Comb.lean`'s `sum0` to `sum3`, and `sumZ`), into slot `SA`. -/
def sumH : Prog isa :=
  .seq (.block (wid SLOTS (sum0 8 SLOTS))) <| .seq mul8 <| .seq (.block (wid SLOTS (sum1 8 SLOTS))) <| .seq mul8 <|
  .seq (.block (rhoZ 8 RI ++ wid SLOTS (sum2 8 SLOTS))) <| .seq mul8 <| .seq (.block (wid SLOTS (sum3 8 SLOTS))) <| .seq mul8 <|
  .seq (.block (wid SLOTS sumZ ++ rhoZ 8 SG)) <| .seq mul8 (.block (wid SLOTS toA))

/-- `B` and the table of its bits, and the constants. -/
def init : Prog isa :=
  .seq (.block (WinCfg.addConst 6 KS KD c0)) <| .seq (bits KD TB 56) <|
  .block (copy 1 (TB + 760) (TB + 377) ++ copy 47 (TB + 384) (TB + 1) ++ setConst 8 RI0 (limbWords rInv) ++ setConst 30 KC knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr))

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero, but `k₁` and `n - k₁`
(`P384HComb.lean`). -/
def comb (M : Mod) : Prog isa :=
  .seq init <| .seq start <| .seq (.block [.alu .add .rbx (.imm 1)]) <| .seq (.loop step .ne) <|
  .seq (.block (wid NB l0f ++ setConst 8 RI (limbWords rInv) ++ setConst 8 SG (limbWords sgV))) <|
  .seq sumH <| .seq (hsum 8 SLOTS mul4 WZ RI SG) (toR M)

end VG.Impl.Fe48.X86_64.P384.HComb4
