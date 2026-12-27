module

public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAdx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAdx
import VerifiedGarbage.Proof.P384.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitEraseAdx
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitEraseAdx
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA

/-!
# ECDSA over P-384 on x86-64 with BMI2 and ADX: `Verified`

`p384x` is `p384` multiplying modulo `p` and `n` with BMI2 and ADX
(`Mod.adx`) and selecting the comb's entries with AVX2, which the proof of
`sign_ok` covers as it covers any multiplication (`Proof/Mont/X86_64/Rounds.lean`)
and either selection (`selPassV_ok`): the same curve, so the same facts
(`p384x_ok`, from `p384_ok`) and the same precondition.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

/-! `p384x` is `p384` but for `adx` and `avx2`: its other fields, rewritten rather than
compared by unfolding (which would evaluate the order's bits). -/

theorem p384x_C : p384x.C = p384.C := rfl

theorem p384x_sh : p384x.sh = 0 := by
  unfold Cfg.sh
  rw [p384x_C]
  exact p384_sh

theorem p384x_ok (hI : InvSounds) : CfgOk p384x where
  n0 := by decide
  n10 := by decide
  onG := Proof.P384.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask h := absurd h (by decide)
  sh := by rw [p384x_sh]; decide
  comb d h := by cases h; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide⟩
  inv _ := ⟨by decide, @hI _ _ Proof.P384.p_prime,
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384x.C.n_ne_zero Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

end VG.Proof.Ecdsa.X86_64.P384
