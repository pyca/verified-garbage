module

public import VerifiedGarbage.Proof.SlhDsa.Arm.KeyGen
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignSha2
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifySha2
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Impls
import VerifiedGarbage.Proof.SlhDsa.Arm.XmssCT
import VerifiedGarbage.Proof.SlhDsa.Arm.ForsCT
import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsCT
import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyXmssCT

/-! # The SHA2 functions of SLH-DSA on ARMv7, as registered

Each function of SLH-DSA-SHA2-128s, over the functions it calls
(`Shake.Fns.ofSha2`, `Sha2.vfnsOf`) and the ARMv7 SHA-256 `thash4`
(`Thash4Sha2.sha2Impl`). -/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.RegSha2

open VG VG.Spec.SlhDsa

theorem xmss : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s")) (xmssContract sha2_128s) :=
  Xmss.xmss_verified (Wots4.Sz.of4 (.inr (.inr (.inr rfl)))) (.inr (.inr rfl)) Thash4Sha2.sha2Impl _ _ _

theorem xmss_noFrames : (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s")).noFrames = true :=
  Xmss.xmss_noFrames _ _ _ _ _ Thash4Sha2.sha2Impl.noFrames

theorem fors : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s")) (forsContract sha2_128s) :=
  Fors.fors_verified (.inr (.inr (.inr rfl))) Thash4Sha2.sha2Impl rfl

theorem fors_noFrames : (Impl.SlhDsa.Arm.Shake.forsCode sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s")).noFrames = true :=
  Fors.fors_noFrames _ _ Thash4Sha2.sha2Impl.noFrames

theorem vfns : VerifyTop.VFnsOk sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s") where
  fors := VerifyFors.forsPk_verified (.inr (.inr (.inr rfl))) Thash4Sha2.sha2Impl rfl
  forsN := VerifyFors.forsPk_noFrames _ _ Thash4Sha2.sha2Impl.noFrames
  xmss := VerifyXmss.xmssPk_verified (.inr (.inr (.inr rfl))) Thash4Sha2.sha2Impl rfl
  xmssN := VerifyXmss.xmssPk_noFrames _ _ Thash4Sha2.sha2Impl.noFrames
  forsF := VerifyFors.forsPk_fp _ _ Thash4Sha2.sha2Impl.fp
  xmssF := VerifyXmss.xmssPk_fp _ _ Thash4Sha2.sha2Impl.fp

theorem keyGen128s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.keyGenSha2 sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s"))
    (keyGenSha2_128sApi.contract Arm.abi (0 + 8)) 0 :=
  KeyGen.keyGenSha2_128s_scrubbed xmss xmss_noFrames
    (Xmss.xmss_codeOk _ _ _ _ _ Thash4Sha2.sha2Impl.codeOk).2
    (Xmss.xmss_fp _ _ _ _ _ Thash4Sha2.sha2Impl.fp)

theorem sign128s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signSha2 sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s"))
    (signSha2_128sApi.contract Arm.abi (16 + 24)) 32 :=
  SignSha2.signSha2_scrubbed xmss xmss_noFrames fors fors_noFrames Thash4Sha2.sha2Impl.codeOk

theorem signDet128s : VerifiedScrubbed Arm.target
    (Impl.SlhDsa.Arm.Fn.signDeterministicSha2 sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s") "128s")
    (signDeterministicSha2_128sApi.contract Arm.abi (64 + 24)) 32 :=
  SignSha2.signDetSha2_scrubbed xmss xmss_noFrames fors fors_noFrames Thash4Sha2.sha2Impl.codeOk

theorem verify128s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.verifySha2 sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s") (Impl.SlhDsa.Arm.Sha2.vfnsOf "128s"))
    (verifySha2_128sApi.contract Arm.abi (16 + 24)) 32 :=
  VerifySha2.verifySha2_scrubbed _ vfns (VerifyFors.forsPk_codeOk _ _ Thash4Sha2.sha2Impl.codeOk)
    (VerifyXmss.xmssPk_codeOk _ _ Thash4Sha2.sha2Impl.codeOk)

end VG.Proof.SlhDsa.Arm.RegSha2
