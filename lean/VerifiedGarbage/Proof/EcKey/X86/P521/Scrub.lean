module

import VerifiedGarbage.Proof.Ecdsa.X86.P521.Comb
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.X86.Scrub
public import VerifiedGarbage.Proof.EcKey.X86.P521.Verified
public import VerifiedGarbage.Proof.EcKey.Compressed.X86.P521
public import VerifiedGarbage.Proof.EcKey.Compressed.X86.P521Decompress
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Impl.EcKey.P521.X86
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.EcKey.P521
import VerifiedGarbage.Proof.EcKey.X86.P521.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P521
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# P521 public keys on x86 (32-bit), without secret residue

`vg_ec_p521_public_key`, `_compress_public_key` and `_decompress_public_key`,
each, as emitted, followed by the zeroing of the stack its frames and calls use and
`Impl.Scrub.X86.tail` (`X86.Scrub.verifiedScrubbedAll`), with their postconditions'
locality from `Proof/EcKey/X86/Scrub.lean`.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86.P521.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.EcKey.X86.Scrub

instance : SpSafeCode Impl.EcKey.X86.Fn.publicKeyP521 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.X86.P521.pk_sp.1)
instance : SpSafeCode Impl.EcKey.X86.Fn.compressP521 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.Compressed.X86.P521.sp.1)
instance : SpSafeCode Impl.EcKey.X86.Fn.decompressP521 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.Compressed.X86.P521Decompress.sp.1)

/-- `vg_ec_p521_public_key`. -/
theorem publicKey_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.publicKeyP521
      (Spec.EcKey.P521.inst.publicKeyContract (X86.abi.withConsts Impl.Ecdsa.X86.p521Comb.combConsts) (24 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P521.inst.publicKeyContract (X86.abi.withConsts Impl.Ecdsa.X86.p521Comb.combConsts) n)
    (Proof.EcKey.publicKey_local _ _)
    (by x86_frame_sat tables (tablesOk_one Proof.Ecdsa.X86.P521.p521W_length (by decide))) <|
    verifiedScrubbedAll (api := Spec.EcKey.P521.publicKeyApi)
      { code := Impl.EcKey.X86.publicKeyP521
        verified := Proof.EcKey.X86.P521.pk_verified hL hI
        spSafe := writesSp_of_noSp Proof.EcKey.X86.P521.pk_sp.1 }
      (publicKeyOut Spec.EcKey.P521.inst 24 Impl.Ecdsa.X86.p521Comb.combConsts)

/-- `vg_ec_p521_compress_public_key`. -/
theorem compress_scrubbed (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.compressP521 (Spec.EcKey.P521.inst.compressPublicKeyContract X86.abi (28 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P521.inst.compressPublicKeyContract X86.abi n)
    (Proof.EcKey.compress_local _ _) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.EcKey.P521.inst.compressPublicKeyApi)
      { code := Proof.EcKey.Compressed.X86.P521.code
        verified := Proof.EcKey.Compressed.X86.P521.verified hI
        spSafe := writesSp_of_noSp Proof.EcKey.Compressed.X86.P521.sp.1 }
      (compressOut _ _ [])

/-- `vg_ec_p521_decompress_public_key`. -/
theorem decompress_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.decompressP521 (Spec.EcKey.P521.inst.decompressPublicKeyContract X86.abi (28 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P521.inst.decompressPublicKeyContract X86.abi n)
    (Proof.EcKey.decompress_local _ _) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.EcKey.P521.inst.decompressPublicKeyApi)
      { code := Proof.EcKey.Compressed.X86.P521Decompress.code
        verified := Proof.EcKey.Compressed.X86.P521Decompress.verified hL hI
        spSafe := writesSp_of_noSp Proof.EcKey.Compressed.X86.P521Decompress.sp.1 }
      (decompressOut _ _ [])

end VG.Proof.EcKey.X86.P521.Scrub
