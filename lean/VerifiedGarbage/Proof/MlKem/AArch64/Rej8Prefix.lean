module

public import VerifiedGarbage.Proof.MlKem.AArch64.SampleLoop

/-! # The accepted coefficients a rejection segment leaves

Only the accepted prefix is represented. The sampler clears the suffix on
bounded failure, so rejection does not require redundant whole-polynomial
initialization before a successful pass.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Rej8
open VG VG.AArch64 VG.Proof.MlKem.AArch64
open VG.Spec.MlKem VG.Proof.MlKem
open VG.Proof.MlKem.AArch64.Sample (cvW)

/-- Only coefficients already accepted have prescribed contents. -/
def CoeffsW (m : Mem) (p : Addr) (L : List Zq) : Prop :=
  ∀ i < L.length, coeffAtW (cw true) m p i = cvW L i

/-- A cursor after the coefficients `L`: `x3` is where the next one goes and
`x4` how many are missing. -/
structure AccW (aP : Addr) (s₀ : State) (L : List Zq) (u : State) : Prop where
  rd : u.rd = s₀.rd
  wr : u.wr = s₀.wr
  sp : u.sp = s₀.sp
  len : L.length ≤ 256
  x3 : u.gpr .x3 = cAddr true aP L.length
  x4 : (u.gpr .x4).toNat = 256 - L.length
  coeffs : CoeffsW u.mem aP L
  frame : Frame [slotRegion aP] s₀.mem u.mem

/-- The registers the loop changes. -/
abbrev lRegs : List Reg := [.x2, .x3, .x4, .x5, .x6, .x7, .x15]

end VG.Proof.MlKem.AArch64.Rej8
