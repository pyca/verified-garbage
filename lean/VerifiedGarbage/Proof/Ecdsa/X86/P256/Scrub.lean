module

import VerifiedGarbage.Proof.Ecdsa.X86.CombFacts
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Ecdsa.X86.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86.P256
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombVerified
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Impl.Ecdsa.P256.X86Fn
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Variants.Sha1.X86
public import VerifiedGarbage.Proof.Variants.Sha256.X86
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.X86.InvInterface
public import VerifiedGarbage.Spec.Ecdsa.Verify.P256
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombFunction
import VerifiedGarbage.Proof.Ecdsa.X86.CombLit
import VerifiedGarbage.Proof.Ecdsa.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# ECDSA over P-256 on x86 (32-bit), without secret residue

`vg_ecdsa_p256_verify` and `vg_ecdsa_p256_sign`, the latter with the HMAC
implementations of SHA-1's and SHA-256's variants
(`Proof/Variants/Sha1/X86.lean`, `Proof/Variants/Sha256/X86.lean`) in its
table, each followed by the zeroing of the stack its frames and calls use
and `Impl.Scrub.X86.tail`, as emitted (`X86.Scrub.verifiedScrubbedAll`), with their postconditions'
locality from `Proof/Ecdsa/X86/Scrub.lean`. The signing code's side
condition is evaluated once, of the code without the curve's proofs
(`Ecdsa.X86.Scrub.cfgOf`), with the HMAC implementations' and the curve's
literals.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.P256.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.Ecdsa.X86.Scrub
open VG.Proof.Ecdsa.Rfc6979.X86 (signCodeT OK p256 p256T_verified signCode_sp)
open VG.Proof.HmacTable.X86 (tables names vars)

/-- The HMAC implementations of the table. -/
abbrev vs : List HmacTable.X86.HVar :=
  vars VG.Proof.Variants.Sha1.X86.variants VG.Proof.Variants.Sha256.X86.variants

instance : SpSafeCode Impl.Ecdsa.X86.Fn.verifyP256 :=
  spSafe_framedWiped ⟨scrubAll_spSafe (verifyHash_all Proof.Ecdsa.Verify.X86.vComb_sp.1)⟩

instance : SpSafeCode (Impl.Ecdsa.X86.Fn.signP256 (HmacTable.X86.fnsOf vs)) :=
  spSafe_framedWiped ⟨scrubAll_spSafe (signCode_all (coreN := "vg_ecdsa_p256_sign_k") (coreC := Impl.Ecdsa.X86.signP256Comb) (tries := Spec.Ecdsa.Rfc6979.Curves.p256.tries) (vs := vs)
    Proof.Ecdsa.Rfc6979.X86.p256_blk Proof.Ecdsa.X86.signComb_sp.1)⟩

/-- `vg_ecdsa_p256_verify`. -/
theorem verify_scrubbed (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.Ecdsa.X86.Fn.verifyP256
      (Spec.Ecdsa.P256.inst.verifyHashContract (X86.abi.withConsts Impl.Ecdsa.X86.p256Comb.combConsts)
        (24 + Impl.Ecdsa.X86.VerifyHash.frameBytes + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.Ecdsa.P256.inst.verifyHashContract (X86.abi.withConsts Impl.Ecdsa.X86.p256Comb.combConsts) n)
    (Proof.EcKey.verifyHash_local _ _ _)
    (by x86_frame_sat tables (tablesOk_one Proof.Ecdsa.X86.p256W_length (by decide)))
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Ecdsa.P256.verifyHashApi)
      { code := Impl.Ecdsa.X86.VerifyHash.verifyHash Spec.Ecdsa.P256.inst.curve.len false
          Proof.Ecdsa.Verify.X86.vCombCode
        verified := Proof.Ecdsa.Verify.X86.vCombHash_verified hL hI
        spSafe := verifyHash_all Proof.Ecdsa.Verify.X86.vComb_sp.1 }
      (verifyHashOut Spec.Ecdsa.P256.inst Impl.Ecdsa.X86.p256Comb.combConsts _)

/-- What the cleanup needs of `vg_ecdsa_p256_sign`'s code, evaluated once. -/
theorem signSide :
    scrubFSide (Impl.Ecdsa.Rfc6979.X86.signCode (cfgOf Impl.Ecdsa.X86.p256Comb false 0
      "vg_ecdsa_p256_sign_k" Impl.Ecdsa.X86.signP256Comb Spec.Ecdsa.Rfc6979.Curves.p256.tries vs))
      [("hmac", tables vs)] Rfc6979.X86.stackT = true := by
  exact signSide_of_stub (by lit_decide)

/-- `vg_ecdsa_p256_sign`, with the HMAC implementations of `vs` in its table. -/
theorem sign_scrubbed (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86.Inv.InvSounds) (hv : OK vs ∧ "VG_P256_COMB" ∉ names vs) :
    VerifiedScrubbed target (Impl.Ecdsa.X86.Fn.signP256 (HmacTable.X86.fnsOf vs))
      (Rfc6979.X86.specK Spec.Ecdsa.Rfc6979.Curves.p256 Impl.Ecdsa.X86.p256Comb.combConsts vs (Rfc6979.X86.stackT + 32)) 32 :=
  framedWipedOf (Proof.EcKey.sign_local Spec.Ecdsa.Rfc6979.Curves.p256 _) (Rfc6979.X86.p256T_sat vs hv (.inr rfl))
    (hA := .tables (.consts _ _) _ (Proof.HmacTable.X86.tables_fit _ rfl))
    (hc := (Frameable.of_scrub (signSide_of (R := p256 hL hI) signSide) (signCode_sp _ _ _)).scrubAll _) <|
    verifiedScrubbedAll (api := Spec.Ecdsa.Rfc6979.Curves.p256SignApi)
      { tables := [("hmac", tables vs)]
        code := signCodeT (p256 hL hI) Spec.Ecdsa.Rfc6979.Curves.p256.tries vs
        verified := p256T_verified hL hI vs hv
        spSafe := signCode_sp _ _ _ }
      (signOut Spec.Ecdsa.Rfc6979.Curves.p256 Impl.Ecdsa.X86.p256Comb.combConsts vs)
      (hs := signSide_of (R := p256 hL hI) signSide)

end VG.Proof.Ecdsa.X86.P256.Scrub
