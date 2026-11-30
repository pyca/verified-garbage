module

public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Layout
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.PPC64LE
import VerifiedGarbage.Proof.BrainpoolP224r1.Point
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.MontModuli

/-!
# brainpoolP224r1's configuration of the ECDSA code on PPC64LE

`brainpoolp224r1_ok`: the configuration meets what the proofs of the code need
(`CfgOk`): four 64-bit words per number, and no bit of a 28-byte hash dropped.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.Impl.Ecdsa.PPC64LE

theorem brainpoolp224r1_nBits : Spec.Ecdsa.nBits brainpoolp224r1.C = 224 := by
  show Spec.BrainpoolP224r1.curve.n.log2 + 1 = 224
  have h₁ : 223 ≤ Spec.BrainpoolP224r1.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h₂ : Spec.BrainpoolP224r1.curve.n.log2 < 224 := (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h₁, h₂]

/-- No bit of a hash of `28` bytes is dropped. -/
theorem brainpoolp224r1_sh : brainpoolp224r1.sh = 0 := by
  show 8 * 28 - Spec.Ecdsa.nBits brainpoolp224r1.C = 0
  rw [brainpoolp224r1_nBits]

theorem brainpoolp224r1_ok : CfgOk brainpoolp224r1 where
  n0 := by decide
  n10 := by decide
  onG := Proof.BrainpoolP224r1.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  n_enc := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  sh := by rw [brainpoolp224r1_sh]; decide
  fp := Weierstrass.PPC64LE.Mont.brainpoolp224r1p_ok
  fpk := rfl
  fpm := rfl
  fn := Weierstrass.PPC64LE.Mont.brainpoolp224r1n_ok
  fnk := rfl
  fnm := rfl
  mulNf := fun _ h => nomatch h
  chainP := .of_check (by decide +kernel)
  chainN := .of_check (by decide +kernel)

end VG.Proof.Ecdsa.PPC64LE
