module

import VerifiedGarbage.Proof.Ecdsa.X86.P224.Comb
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.EcKey.X86.Scrub
public import VerifiedGarbage.Proof.EcKey.X86.P224.Verified
public import VerifiedGarbage.Proof.EcKey.Compressed.X86.P224
public import VerifiedGarbage.Proof.EcKey.Compressed.X86.P224Decompress
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Impl.EcKey.P224.X86
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.EcKey.P224
import VerifiedGarbage.Proof.EcKey.X86.P224.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P224
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# P224 public keys on x86 (32-bit), without secret residue

`vg_ec_p224_public_key`, `_compress_public_key` and `_decompress_public_key`,
each, as emitted, followed by the zeroing of the stack its frames and calls use and
`Impl.Scrub.X86.tail` (`X86.Scrub.verifiedScrubbedAll`), with their postconditions'
locality from `Proof/EcKey/X86/Scrub.lean`.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86.P224.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.EcKey.X86.Scrub

instance : SpSafeCode Impl.EcKey.X86.Fn.publicKeyP224 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.X86.P224.pk_sp.1)
instance : SpSafeCode Impl.EcKey.X86.Fn.compressP224 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.Compressed.X86.P224.sp.1)
instance : SpSafeCode Impl.EcKey.X86.Fn.decompressP224 :=
  spSafe_framedWiped (spSafe_scrubAll Proof.EcKey.Compressed.X86.P224Decompress.sp.1)

/-- `vg_ec_p224_public_key`. -/
theorem publicKey_scrubbed (hL : Weierstrass.Law Spec.P224.curve) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.publicKeyP224
      (Spec.EcKey.P224.inst.publicKeyContract (X86.abi.withConsts Impl.Ecdsa.X86.p224Comb.combConsts) (24 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P224.inst.publicKeyContract (X86.abi.withConsts Impl.Ecdsa.X86.p224Comb.combConsts) n)
    (Proof.EcKey.publicKey_local _ _)
    (by x86_frame_sat tables (tablesOk_one Proof.Ecdsa.X86.P224.p224W_length (by decide))) <|
    verifiedScrubbedAll (api := Spec.EcKey.P224.publicKeyApi)
      { code := Impl.EcKey.X86.publicKeyP224
        verified := Proof.EcKey.X86.P224.pk_verified hL
        spSafe := writesSp_of_noSp Proof.EcKey.X86.P224.pk_sp.1 }
      (publicKeyOut Spec.EcKey.P224.inst 24 Impl.Ecdsa.X86.p224Comb.combConsts)

/-- `vg_ec_p224_compress_public_key`. -/
theorem compress_scrubbed :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.compressP224 (Spec.EcKey.P224.inst.compressPublicKeyContract X86.abi (28 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P224.inst.compressPublicKeyContract X86.abi n)
    (Proof.EcKey.compress_local _ _) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.EcKey.P224.inst.compressPublicKeyApi)
      { code := Proof.EcKey.Compressed.X86.P224.code
        verified := Proof.EcKey.Compressed.X86.P224.verified
        spSafe := writesSp_of_noSp Proof.EcKey.Compressed.X86.P224.sp.1 }
      (compressOut _ _ [])

/-- `vg_ec_p224_decompress_public_key`. -/
theorem decompress_scrubbed (hL : Weierstrass.Law Spec.P224.curve) :
    VerifiedScrubbed target Impl.EcKey.X86.Fn.decompressP224 (Spec.EcKey.P224.inst.decompressPublicKeyContract X86.abi (28 + 32)) 32 :=
  framedWipedOf (K := fun n => Spec.EcKey.P224.inst.decompressPublicKeyContract X86.abi n)
    (Proof.EcKey.decompress_local _ _) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.EcKey.P224.inst.decompressPublicKeyApi)
      { code := Proof.EcKey.Compressed.X86.P224Decompress.code
        verified := Proof.EcKey.Compressed.X86.P224Decompress.verified hL
        spSafe := writesSp_of_noSp Proof.EcKey.Compressed.X86.P224Decompress.sp.1 }
      (decompressOut _ _ [])

end VG.Proof.EcKey.X86.P224.Scrub
