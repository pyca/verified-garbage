module

import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.Comb
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.X86.Scrub
public import VerifiedGarbage.Proof.EcKey.X86.BrainpoolP224r1.Verified
public import VerifiedGarbage.Proof.EcKey.Compressed.X86.BrainpoolP224r1
public import VerifiedGarbage.Proof.EcKey.Compressed.X86.BrainpoolP224r1Decompress
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Impl.EcKey.BrainpoolP224r1.X86
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.EcKey.BrainpoolP224r1
import VerifiedGarbage.Proof.EcKey.X86.BrainpoolP224r1.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.BrainpoolP224r1
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# BrainpoolP224r1 public keys on x86 (32-bit), without secret residue

`vg_ec_brainpoolp224r1_public_key`, `_compress_public_key` and `_decompress_public_key`,
each, as emitted, followed by the zeroing of the stack its frames and calls use and
`Impl.Scrub.X86.tail` (`X86.Scrub.verifiedScrubbedAll`), with their postconditions'
locality from `Proof/EcKey/X86/Scrub.lean`.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86.BrainpoolP224r1.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.EcKey.X86.Scrub

instance : SpSafeCode Impl.EcKey.X86.Fn.publicKeyBrainpoolP224r1 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.X86.BrainpoolP224r1.pk_sp.1)
instance : SpSafeCode Impl.EcKey.X86.Fn.compressBrainpoolP224r1 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.Compressed.X86.BrainpoolP224r1.sp.1)
instance : SpSafeCode Impl.EcKey.X86.Fn.decompressBrainpoolP224r1 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.Compressed.X86.BrainpoolP224r1Decompress.sp.1)

/-- `vg_ec_brainpoolp224r1_public_key`. -/
theorem publicKey_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.publicKeyBrainpoolP224r1
      (Spec.EcKey.BrainpoolP224r1.inst.publicKeyContract (X86.abi.withConsts Impl.Ecdsa.X86.brainpoolp224r1Comb.combConsts) (28 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.BrainpoolP224r1.inst.publicKeyContract (X86.abi.withConsts Impl.Ecdsa.X86.brainpoolp224r1Comb.combConsts) n)
    (Proof.EcKey.publicKey_local _ _)
    (by x86_frame_sat tables (tablesOk_one Proof.Ecdsa.X86.BrainpoolP224r1.brainpoolp224r1W_length (by decide))) <|
    verifiedScrubbedAll (api := Spec.EcKey.BrainpoolP224r1.publicKeyApi)
      { code := Impl.EcKey.X86.publicKeyBrainpoolP224r1
        verified := Proof.EcKey.X86.BrainpoolP224r1.pk_verified hL hI
        spSafe := writesSp_of_noSp Proof.EcKey.X86.BrainpoolP224r1.pk_sp.1 }
      (publicKeyOut Spec.EcKey.BrainpoolP224r1.inst 28 Impl.Ecdsa.X86.brainpoolp224r1Comb.combConsts)

/-- `vg_ec_brainpoolp224r1_compress_public_key`. -/
theorem compress_scrubbed (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.compressBrainpoolP224r1 (Spec.EcKey.BrainpoolP224r1.inst.compressPublicKeyContract X86.abi (32 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.BrainpoolP224r1.inst.compressPublicKeyContract X86.abi n)
    (Proof.EcKey.compress_local _ _) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.EcKey.BrainpoolP224r1.inst.compressPublicKeyApi)
      { code := Proof.EcKey.Compressed.X86.BrainpoolP224r1.code
        verified := Proof.EcKey.Compressed.X86.BrainpoolP224r1.verified hI
        spSafe := writesSp_of_noSp Proof.EcKey.Compressed.X86.BrainpoolP224r1.sp.1 }
      (compressOut _ _ [])

/-- `vg_ec_brainpoolp224r1_decompress_public_key`. -/
theorem decompress_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (hI : Weierstrass.X86.Inv.InvSounds) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.decompressBrainpoolP224r1 (Spec.EcKey.BrainpoolP224r1.inst.decompressPublicKeyContract X86.abi (32 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.BrainpoolP224r1.inst.decompressPublicKeyContract X86.abi n)
    (Proof.EcKey.decompress_local _ _) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.EcKey.BrainpoolP224r1.inst.decompressPublicKeyApi)
      { code := Proof.EcKey.Compressed.X86.BrainpoolP224r1Decompress.code
        verified := Proof.EcKey.Compressed.X86.BrainpoolP224r1Decompress.verified hL hI
        spSafe := writesSp_of_noSp Proof.EcKey.Compressed.X86.BrainpoolP224r1Decompress.sp.1 }
      (decompressOut _ _ [])

end VG.Proof.EcKey.X86.BrainpoolP224r1.Scrub
