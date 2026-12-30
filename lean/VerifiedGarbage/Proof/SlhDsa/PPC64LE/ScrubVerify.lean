module

-- separate module: verification's cleanup, which the registration files import

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ScrubKeyGen
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTopCTMain
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifySha2
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsV
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyXmssCT
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Lit
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubShared
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# SLH-DSA on PPC64LE: verification without secret residue

`forsPk` and `xmssPk` of each parameter set over its `thash4`
(`forsPkV`, `xmssPkV`), and verification as emitted
(`Impl.SlhDsa.PPC64LE.Fn.verify`, `Fn.verifySha2`): its code with every
volatile register cleared but the 32 bits of its result, and the 48 bytes
below its stack pointer, the frame of the hash functions it calls, zeroed.
What the cleanup needs of the code (`scrubSide`) the kernel evaluates for
each parameter set (`lit_decide`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Scrub

open VG VG.PPC64LE VG.PPC64LE.Scrub
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE
open VG.Impl.Scrub.PPC64LE (Clear)

theorem verifyPostOut (p : Params) : PostOut (verifyContract p PPC64LE.abi 48) 32 :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem sz_sha2' : Sz sha2_128s := ⟨by decide, by decide, by decide, .inr rfl⟩

theorem verify128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.verify shake_128s fns128s (Verify.VFns.ofShake shake_128s "128s"))
      (verifyShake_128sApi.contract PPC64LE.abi (112 + 56)) 32 :=
  sharedScrubbedAll (api := verifyShake_128sApi)
    { code := Verify.verify shake_128s fns128s (Verify.VFns.ofShake shake_128s "128s")
      contract := verifyContract shake_128s PPC64LE.abi 48
      verified := VerifyTop.verify_verified (.inl rfl)
        (ForsPk.forsPk_verified (KeyGen.Shake6.sz (.inl rfl)) (by unfold X86_64.ForsCT.P6; decide) T16 rfl)
        (ForsPk.forsPk_noFrames _ _ T16.noFrames)
        (XmssPk.xmssPk_verified (KeyGen.Shake6.sz (.inl rfl)) (by decide) T16 rfl rfl)
        (XmssPk.xmssPk_noFrames _ _ T16.noFrames T16.t1_noFrames) _ rfl }
    112 (verifyPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem verify128f_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.verify shake_128f fns128f (Verify.VFns.ofShake shake_128f "128f"))
      (verifyShake_128fApi.contract PPC64LE.abi (112 + 56)) 32 :=
  sharedScrubbedAll (api := verifyShake_128fApi)
    { code := Verify.verify shake_128f fns128f (Verify.VFns.ofShake shake_128f "128f")
      contract := verifyContract shake_128f PPC64LE.abi 48
      verified := VerifyTop.verify_verified (.inr (.inl rfl))
        (ForsPk.forsPk_verified (KeyGen.Shake6.sz (.inr (.inl rfl))) (by unfold X86_64.ForsCT.P6; decide) T16 rfl)
        (ForsPk.forsPk_noFrames _ _ T16.noFrames)
        (XmssPk.xmssPk_verified (KeyGen.Shake6.sz (.inr (.inl rfl))) (by decide) T16 rfl rfl)
        (XmssPk.xmssPk_noFrames _ _ T16.noFrames T16.t1_noFrames) _ rfl }
    112 (verifyPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem verify256s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.verify shake_256s fns256s (Verify.VFns.ofShake shake_256s "256s"))
      (verifyShake_256sApi.contract PPC64LE.abi (112 + 56)) 32 :=
  sharedScrubbedAll (api := verifyShake_256sApi)
    { code := Verify.verify shake_256s fns256s (Verify.VFns.ofShake shake_256s "256s")
      contract := verifyContract shake_256s PPC64LE.abi 48
      verified := VerifyTop.verify_verified (.inr (.inr (.inr (.inr (.inl rfl)))))
        (ForsPk.forsPk_verified (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl)))))) (by unfold X86_64.ForsCT.P6; decide) T32 rfl)
        (ForsPk.forsPk_noFrames _ _ T32.noFrames)
        (XmssPk.xmssPk_verified (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide) T32 rfl rfl)
        (XmssPk.xmssPk_noFrames _ _ T32.noFrames T32.t1_noFrames) _ rfl }
    112 (verifyPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem verifySha2_128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.verifySha2 sha2_128s fnsSha2 (Verify.VFns.ofSha2 sha2_128s "128s"))
      (verifySha2_128sApi.contract PPC64LE.abi (112 + 56)) 32 :=
  sharedScrubbedAll (api := verifySha2_128sApi)
    { code := Sha2.verify sha2_128s fnsSha2 (Verify.VFns.ofSha2 sha2_128s "128s")
      contract := verifyContract sha2_128s PPC64LE.abi 48
      verified := VerifyTop.verifySha2_verified _ _ rfl
        (ForsPk.forsPk_verified sz_sha2' (by unfold X86_64.ForsCT.P6; decide) Tsha2 rfl)
        (ForsPk.forsPk_noFrames _ _ Tsha2.noFrames)
        (XmssPk.xmssPk_verified sz_sha2' (by decide) Tsha2 rfl rfl)
        (XmssPk.xmssPk_noFrames _ _ Tsha2.noFrames Tsha2.t1_noFrames) }
    112 (verifyPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

end VG.Proof.SlhDsa.PPC64LE.Scrub
