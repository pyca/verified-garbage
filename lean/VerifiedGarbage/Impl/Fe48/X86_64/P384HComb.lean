module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64

/-!
# P-384 on x86-64 with AVX512_IFMA: multiples of the generator by a signed comb

`[k]G` for a secret `k`, in vectors (`P384.lean`), from Hamburg's signed comb's
table (`VG_P384_HCOMB6`: 32 combs of 6 teeth 2 bits apart, 32 entries each, in
Montgomery's form) for `B = k + (2^384 - 1 - n) / 2`. Digit `j < 32` is comb
`j`'s in round 0, and digit `32 + c` comb `c`'s in round 1: the table of `B`'s
bits at `TB` is followed by its bits from the second on, so that both are read
as round 0's. The first accumulator takes round 0's digits and the second
round 1's (`Comb.lean`, with `D = E = 32`), and the sum is the first and twice
the second (`hsum`). No addition of the loop is of a point to itself or its
negative; the last is for `k = k₁` and `n - k₁` only (`hfix`), which the code
that calls the comb sets.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.HComb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb
open VG.Impl.Fe48.X86_64.P384.Comb (KC KD EN E2 WIDE KS mul8 toR)

/-! ## The working space

Besides the Booth comb's (`P384Comb.lean`): `B` at `KD` (seven words), the
table of its bits at `TB` (768 bytes), and `σ = R mod p` at `SG`. -/

def TB : Nat := 6272
def SG : Nat := 7040

/-- `σ = 2^384 mod p`, at `SG`. -/
def sgV : Nat := 2 ^ 384 % Spec.P384.p

/-- `(2^384 - 1 - n) / 2`. -/
def c0 : Nat := (2 ^ 384 - 1 - Spec.P384.curve.n) / 2

/-- The teeth: the signed comb's, with the table of bits at `TB`. -/
def K6 : TCombCfg := { Ecdsa.X86_64.p384x.combCfgHJ Ecdsa.X86_64.p384h with bits := TB }

/-! ## The entries -/

/-- `rdx` at the table of comb `rbx mod 32`. -/
def table : List Instr :=
  [.mov .rax (.reg .rbx), .alu .and .rax (.imm 31), .mov32 .rcx (.imm 3072), .mul .rcx, .leaSym .rdx "VG_P384_HCOMB6", .alu .add .rdx (.reg .rax)]

/-- The two entries that the high bits choose to `E2`, then the one that the low bit does to `EN`. -/
def select : Prog isa :=
  .seq (rowsN 5 1 3 E2) <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E2))] : List Instr) ++
    ([32, 0].flatMap fun c => tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr)) ++ ([.vop .vzeroupper] : List Instr))

/-- The point of digit `rbx`, as `(x, y, 0, 0)`: `r9` all ones if its top tooth is clear (it is negated). -/
def point : Prog isa := .call "vg_p384_hcomb_point_ifma" <|
  .seq (.block (K6.hsignMask 2 0 ++ ([.mov .r9 (.reg .rcx)] : List Instr) ++ K6.hdigit 2 0 ++ index ++ table)) <| .seq select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ limbsV)

/-! ## The loop -/

/-- The first points: comb 0's in each round. -/
def first : Prog isa := .seq (pairF 8 WIDE 32 ST point) (.block [.alu .add .rbx (.imm 1)])

/-- The accumulators, and the points after the first. -/
def set : Prog isa :=
  .seq (pair 8 WIDE 32 point) <| .seq (.block (start1 8 WIDE ++ rhoZ 8 Comb.RI)) <| .seq mul8 (.block (rhoZ 8 Comb.RI ++ start2 8 WIDE))

/-- `B` and the table of its bits, and the constants. -/
def init : Prog isa :=
  .seq (.block (WinCfg.addConst 6 KS KD c0)) <| .seq (bits KD TB 56) <|
  .block (copy 1 (TB + 760) (TB + 377) ++ copy 47 (TB + 384) (TB + 1) ++ setConst 8 Comb.RI (limbWords rInv) ++
    setConst 8 SG (limbWords sgV) ++ setConst 30 KC knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr))

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero, but `k₁` and `n - k₁`. -/
def comb (M : Mod) : Prog isa :=
  .seq init <| .seq first <| .seq set <| .seq (.loop (stepE 8 WIDE 32 32 point mul8) .ne) <| .seq (hsum 8 SLOTS mul4 WIDE Comb.RI SG) (toR M)

/-! ## The scalars of the last addition -/

/-- The scalar for which the sum is of a point to itself, and its `[k₁]G`, affine. -/
def k1 : Nat := 13134002065464826404093013366714537935026579756821815555981770584050816621941230121697002437147385314856732686209741
def k1G : Nat × Nat :=
  (30098122182079788993817459045635278319050085650564668088577525458268633392544171806402278638245396358762638730444528,
    34342050938059693277009903422718727331606503729639329460961943040101027097189302000078254920596258076347498987048538)

/-- The results the comb cannot give, which `hfixOne` sets. -/
def fix : List (Nat × Nat × Nat) := [(k1, k1G.1, k1G.2), (Spec.P384.curve.n - k1, k1G.1, Spec.P384.curve.p - k1G.2)]

end VG.Impl.Fe48.X86_64.P384.HComb
