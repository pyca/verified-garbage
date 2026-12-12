module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ
public import VerifiedGarbage.Impl.Weierstrass.JacDblA

/-! # Prototype (bench only, unproven): the XYZZ signed comb for any `a`

`dblZA`: dbl-2008-s-1 with `M = 3X² + a ZZ²` (`a` in `S.a`), in place of
`dblZ`'s `M = 3 (X - ZZ)(X + ZZ)` for `a = -3`. -/

@[expose] public section

namespace VG.Impl.Weierstrass

/-- `o = 2p` in XYZZ coordinates for any `a`: `U = 2Y`, `V = U²`, `W = UV`,
`S = XV`, `M = 3X² + a ZZ²`, `X₃ = M² - 2S`, `Y₃ = M(S - X₃) - WY`,
`ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ` (in `S.t5`). -/
def dblZA (S : RcbSlots) (p q o : Pt) : List FOp :=
  [.add S.t0 p.y p.y, .mul S.t1 S.t0 S.t0, .mul S.t2 S.t0 S.t1, .mul S.t3 p.x S.t1,
    .mul S.t4 p.x p.x, .add o.x S.t4 S.t4, .add S.t4 o.x S.t4,
    .mul o.y p.z p.z, .mul o.y S.a o.y, .add S.t4 S.t4 o.y,
    .mul o.z S.t1 p.z, .mul S.t5 S.t2 q.z, .mul o.x S.t4 S.t4, .sub o.x o.x S.t3, .sub o.x o.x S.t3,
    .sub S.t3 S.t3 o.x, .mul S.t3 S.t4 S.t3, .mul S.t2 S.t2 p.y, .sub o.y S.t3 S.t2]

end VG.Impl.Weierstrass

namespace VG.Impl.Weierstrass.X86_64.TCombCfg

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

def dblHJA : Prog isa := .seq (fprogB K.M (dblZA K.SZ K.A K.AZ K.D)) (.block K.copyZ)

def roundsHJA (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHJA <| .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (K.stepHJ s i) .ne) (roundsHJA s i)

def combHJA (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s - 1)))] ++ K.hdigit s (s - 1))) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z)) <|
  .seq (.loop (K.stepHJ s (s - 1)) .ne) <|
  .seq (K.roundsHJA s (s - 1)) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)

/-- Jacobian variant: madd-2004-hmv (`maddJ`), dbl for any `a` (`dblJa`). -/
def stepJA (s i : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit s i)) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s i)) <|
  .seq (fprogB K.M (maddJ K.S K.A K.E K.D)) <|
  .block (copyPt K.M.n K.A K.D ++ [.alu .test .rbx (.reg .rbx)])

def roundsJA (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (.seq (fprogB K.M (dblJa K.S K.A K.D)) (.block (copyPt K.M.n K.A K.D))) <|
      .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (K.stepJA s i) .ne) (roundsJA s i)

def combJA (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s - 1)))] ++ K.hdigit s (s - 1))) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E)) <|
  .seq (.loop (K.stepJA s (s - 1)) .ne) <|
  .seq (K.roundsJA s (s - 1)) <|
  .seq (fprogB K.cold (fromJ K.S K.A ⟨K.zero, K.zero, K.zero⟩ K.A)) (.block K.outFix)

end VG.Impl.Weierstrass.X86_64.TCombCfg
