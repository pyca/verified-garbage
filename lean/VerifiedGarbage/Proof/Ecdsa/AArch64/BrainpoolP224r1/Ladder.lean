module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.LadderMul
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.AArch64
import VerifiedGarbage.Proof.Weierstrass.AArch64.BrainpoolP224r1Literals
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Apart

/-! # brainpoolP224r1's ladder on AArch64: what the shared ladder proofs need of it

`LadderKit` (`Proof/Ecdsa/AArch64/LadderMul.lean`) for `brainpoolp224r1`: the
ladder's layout, and the registers and frames of `vg_brainpoolp224r1_mul`'s
code, by `decide` and `lit_decide`. -/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.BrainpoolP224r1

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass

theorem ladLayM : LadLay brainpoolp224r1.mulLadder size := by
  constructor
  · refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    have h : ∀ x ∈ ladSlots brainpoolp224r1.mulLadder, ∀ y ∈ ladSlots brainpoolp224r1.mulLadder,
        x ≠ y → x + 32 ≤ y ∨ y + 32 ≤ x := apart_of (by decide +kernel)
    exact fun x y hx hy => h x hx y hy
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · decide
  · decide
  · decide +kernel

theorem ladAM : LadA brainpoolp224r1.mulLadder where
  sl := by decide +kernel
  mod := ⟨sl_mod8 brainpoolp224r1 MP, by decide⟩
  bits := by decide
  call := by intro f m h; cases h

theorem mulFn_v : brainpoolp224r1.mulFn.allInstrs (fun i => (vdstOf i != some .v29) && keepsV i) = true := by
  lit_decide

theorem mulFn_nf : brainpoolp224r1.mulFn.noFrames = true := by lit_decide

theorem kit : LadderKit brainpoolp224r1 := ⟨rfl, .inl (by decide), ladLayM, ladAM, mulFn_v, mulFn_nf⟩

end VG.Proof.Ecdsa.AArch64.BrainpoolP224r1
