module

import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAdd
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAddTiming
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WinJStep
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacMixedAdd
import VerifiedGarbage.Proof.Weierstrass.AArch64.Blocks

/-! Public-data mixed Jacobian addition retains a common field environment. -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass
open VG.Impl.Weierstrass.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64

structure JacMixedChecks (K : WinCfg) (F : WinCfg.LinFns) (p q o : Pt) : Prop where
  zero : ∀ a∈[p.z,K.S.t3,K.S.t5], FieldCT (.block (zeroMask K.M.n a))
  copyP : FieldCT (.block (copyPt K.M.n o p))
  copyQ : FieldCT (.block (copyPt K.M.n o q))
  init : FieldCT (.block (copy K.M.n K.S.t2 p.x ++ copy K.M.n K.S.t4 p.y))
  head : FieldCT (WinCfg.linProg (some F) K.M (jacMixedHead K.S p q) .v28 0)
  tail : FieldCT (WinCfg.linProg (some F) K.M (jacMixedTail K.S p q o) .v28 0)
  lin : LinKeeps F K.M (jacMixedHead K.S p q) ∧ LinKeeps F K.M (jacMixedTail K.S p q o)
  infinity : FieldCT (.block (Jacobian.infinity K o))

end VG.Proof.Weierstrass.AArch64
