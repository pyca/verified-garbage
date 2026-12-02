module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.LadderMul
public import VerifiedGarbage.Impl.Ecdsa.P192.AArch64
import VerifiedGarbage.Proof.Weierstrass.AArch64.P192Literals
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Apart

/-! # P-192's ladder on AArch64: what the shared ladder proofs need of it

`LadderKit` (`Proof/Ecdsa/AArch64/LadderMul.lean`) for `p192`: the
registers and frames of `vg_p192_mul`'s
code, by `lit_decide`. -/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P192

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.Verify.AArch64 VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass

theorem mulFn_v : (GeneralMul.mulFn p192).allInstrs (fun i => (!vclobbers i .v29) && keepsV i) = true := by
  lit_decide

theorem mulFn_nf : (GeneralMul.mulFn p192).noFrames = true := by lit_decide

theorem kit : LadderKit p192 := ⟨rfl, by decide, mulFn_v, mulFn_nf⟩

end VG.Proof.Ecdsa.AArch64.P192
