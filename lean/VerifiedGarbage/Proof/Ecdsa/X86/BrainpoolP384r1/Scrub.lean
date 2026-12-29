module

public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Ecdsa.X86.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86.BrainpoolP384r1
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.BrainpoolP384r1.Verified
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.X86Fn
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Variants.Sha1.X86
public import VerifiedGarbage.Proof.Variants.Sha256.X86
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Spec.Ecdsa.Verify.BrainpoolP384r1
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP384r1.CombLit
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.BrainpoolP384r1.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# ECDSA over brainpoolP384r1 on x86 (32-bit), without secret residue

`vg_ecdsa_brainpoolp384r1_verify` and `vg_ecdsa_brainpoolp384r1_sign`, the latter with the HMAC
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

namespace VG.Proof.Ecdsa.X86.BrainpoolP384r1.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.Ecdsa.X86.Scrub
open VG.Proof.Ecdsa.Rfc6979.X86 (signCodeT OK brainpoolp384r1 brainpoolp384r1T_verified signCode_sp)
open VG.Proof.HmacTable.X86 (tables names vars)

/-- The HMAC implementations of the table. -/
abbrev vs : List HmacTable.X86.HVar :=
  vars VG.Proof.Variants.Sha1.X86.variants VG.Proof.Variants.Sha256.X86.variants

instance : SpSafeCode Impl.Ecdsa.X86.Fn.verifyBrainpoolP384r1 :=
  spSafe_framedWiped ⟨scrubAll_spSafe (verifyHash_all Proof.Ecdsa.Verify.X86.BrainpoolP384r1.verify_sp.1)⟩

instance : SpSafeCode (Impl.Ecdsa.X86.Fn.signBrainpoolP384r1 (HmacTable.X86.fnsOf vs)) :=
  spSafe_framedWiped ⟨scrubAll_spSafe (signCode_all (coreN := "vg_ecdsa_brainpoolp384r1_sign_k") (coreC := Impl.Ecdsa.X86.signBrainpoolP384r1Comb) (tries := Spec.Ecdsa.Rfc6979.Curves.brainpoolp384r1.tries) (vs := vs)
    Proof.Ecdsa.Rfc6979.X86.brainpoolp384r1_blk Proof.Ecdsa.X86.BrainpoolP384r1.signComb_sp.1)⟩

/-- `vg_ecdsa_brainpoolp384r1_verify`. -/
theorem verify_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP384r1.curve) :
    VerifiedScrubbed target Impl.Ecdsa.X86.Fn.verifyBrainpoolP384r1
      (Spec.Ecdsa.BrainpoolP384r1.inst.verifyHashContract (X86.abi.withConsts Impl.Ecdsa.X86.brainpoolp384r1Comb.combConsts)
        (28 + Impl.Ecdsa.X86.VerifyHash.frameBytes + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.Ecdsa.BrainpoolP384r1.inst.verifyHashContract (X86.abi.withConsts Impl.Ecdsa.X86.brainpoolp384r1Comb.combConsts) n)
    (Proof.EcKey.verifyHash_local _ _ _)
    (by x86_frame_sat tables (tablesOk_one Proof.Ecdsa.X86.BrainpoolP384r1.brainpoolp384r1W_length (by decide)))
    (hN := rfl) <|
    verifiedScrubbedAll (api := Spec.Ecdsa.BrainpoolP384r1.verifyHashApi)
      { code := Impl.Ecdsa.X86.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP384r1.inst.curve.len false
          Impl.Ecdsa.Verify.X86.verifyBrainpoolP384r1
        verified := Proof.Ecdsa.Verify.X86.BrainpoolP384r1.verifyHash_verified hL
        spSafe := verifyHash_all Proof.Ecdsa.Verify.X86.BrainpoolP384r1.verify_sp.1 }
      (verifyHashOut Spec.Ecdsa.BrainpoolP384r1.inst Impl.Ecdsa.X86.brainpoolp384r1Comb.combConsts _)

/-- What the cleanup needs of `vg_ecdsa_brainpoolp384r1_sign`'s code, evaluated once. -/
theorem signSide :
    scrubFSide (Impl.Ecdsa.Rfc6979.X86.signCode (cfgOf Impl.Ecdsa.X86.brainpoolp384r1Comb false 0
      "vg_ecdsa_brainpoolp384r1_sign_k" Impl.Ecdsa.X86.signBrainpoolP384r1Comb Spec.Ecdsa.Rfc6979.Curves.brainpoolp384r1.tries vs))
      [("hmac", tables vs)] Rfc6979.X86.stackT = true := by
  exact signSide_of_stub (by lit_decide)

/-- `vg_ecdsa_brainpoolp384r1_sign`, with the HMAC implementations of `vs` in its table. -/
theorem sign_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP384r1.curve) (hv : OK vs ∧ "VG_BRAINPOOLP384R1_COMB" ∉ names vs) :
    VerifiedScrubbed target (Impl.Ecdsa.X86.Fn.signBrainpoolP384r1 (HmacTable.X86.fnsOf vs))
      (Rfc6979.X86.specK Spec.Ecdsa.Rfc6979.Curves.brainpoolp384r1 Impl.Ecdsa.X86.brainpoolp384r1Comb.combConsts vs (Rfc6979.X86.stackT + 32)) 32 :=
  framedWipedOf (Proof.EcKey.sign_local Spec.Ecdsa.Rfc6979.Curves.brainpoolp384r1 _) (Rfc6979.X86.brainpoolp384r1T_sat vs hv (.inr rfl))
    (hA := .tables (.consts _ _) _ (Proof.HmacTable.X86.tables_fit _ rfl))
    (hc := (Frameable.of_scrub (signSide_of (R := brainpoolp384r1 hL) signSide) (signCode_sp _ _ _)).scrubAll _) <|
    verifiedScrubbedAll (api := Spec.Ecdsa.Rfc6979.Curves.brainpoolp384r1SignApi)
      { tables := [("hmac", tables vs)]
        code := signCodeT (brainpoolp384r1 hL) Spec.Ecdsa.Rfc6979.Curves.brainpoolp384r1.tries vs
        verified := brainpoolp384r1T_verified hL vs hv
        spSafe := signCode_sp _ _ _ }
      (signOut Spec.Ecdsa.Rfc6979.Curves.brainpoolp384r1 Impl.Ecdsa.X86.brainpoolp384r1Comb.combConsts vs)
      (hs := signSide_of (R := brainpoolp384r1 hL) signSide)

end VG.Proof.Ecdsa.X86.BrainpoolP384r1.Scrub
