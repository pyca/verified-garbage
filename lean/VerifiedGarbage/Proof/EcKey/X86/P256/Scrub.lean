module

import VerifiedGarbage.Proof.Ecdsa.X86.CombFacts
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.X86.Scrub
public import VerifiedGarbage.Proof.EcKey.X86.CombVerified
public import VerifiedGarbage.Proof.EcKey.Compressed.X86.P256
public import VerifiedGarbage.Proof.EcKey.Compressed.X86.P256Decompress
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Impl.EcKey.P256.X86
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.EcKey.P256
import VerifiedGarbage.Proof.EcKey.X86.CombFunction
import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P256
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# P256 public keys on x86 (32-bit), without secret residue

`vg_ec_p256_public_key`, `_compress_public_key` and `_decompress_public_key`,
each, as emitted, followed by the zeroing of the stack its frames and calls use and
`Impl.Scrub.X86.tail` (`X86.Scrub.verifiedScrubbedAll`), with their postconditions'
locality from `Proof/EcKey/X86/Scrub.lean`.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86.P256.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.EcKey.X86.Scrub

instance : SpSafeCode Impl.EcKey.X86.Fn.publicKeyP256 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.X86.pkComb_sp.1)
instance : SpSafeCode Impl.EcKey.X86.Fn.compressP256 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.Compressed.X86.P256.sp.1)
instance : SpSafeCode Impl.EcKey.X86.Fn.decompressP256 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.Compressed.X86.P256Decompress.sp.1)

/-- `vg_ec_p256_public_key`. -/
theorem publicKey_scrubbed (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.publicKeyP256
      (Spec.EcKey.P256.inst.publicKeyContract (X86.abi.withConsts Impl.Ecdsa.X86.p256Comb.combConsts) (24 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P256.inst.publicKeyContract (X86.abi.withConsts Impl.Ecdsa.X86.p256Comb.combConsts) n)
    (Proof.EcKey.publicKey_local _ _)
    (by x86_frame_sat tables (tablesOk_one Proof.Ecdsa.X86.p256W_length (by decide))) <|
    verifiedScrubbedAll (api := Spec.EcKey.P256.publicKeyApi)
      { code := Proof.EcKey.X86.pkCombCode
        verified := Proof.EcKey.X86.pkComb_verified hL hI
        spSafe := writesSp_of_noSp Proof.EcKey.X86.pkComb_sp.1 }
      (publicKeyOut Spec.EcKey.P256.inst 24 Impl.Ecdsa.X86.p256Comb.combConsts)

/-- `vg_ec_p256_compress_public_key`. -/
theorem compress_scrubbed (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.compressP256 (Spec.EcKey.P256.inst.compressPublicKeyContract X86.abi (28 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P256.inst.compressPublicKeyContract X86.abi n)
    (Proof.EcKey.compress_local _ _) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.EcKey.P256.inst.compressPublicKeyApi)
      { code := Proof.EcKey.Compressed.X86.P256.code
        verified := Proof.EcKey.Compressed.X86.P256.verified hI
        spSafe := writesSp_of_noSp Proof.EcKey.Compressed.X86.P256.sp.1 }
      (compressOut _ _ [])

/-- `vg_ec_p256_decompress_public_key`. -/
theorem decompress_scrubbed (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.decompressP256 (Spec.EcKey.P256.inst.decompressPublicKeyContract X86.abi (28 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P256.inst.decompressPublicKeyContract X86.abi n)
    (Proof.EcKey.decompress_local _ _) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.EcKey.P256.inst.decompressPublicKeyApi)
      { code := Proof.EcKey.Compressed.X86.P256Decompress.code
        verified := Proof.EcKey.Compressed.X86.P256Decompress.verified hL hI
        spSafe := writesSp_of_noSp Proof.EcKey.Compressed.X86.P256Decompress.sp.1 }
      (decompressOut _ _ [])

end VG.Proof.EcKey.X86.P256.Scrub
