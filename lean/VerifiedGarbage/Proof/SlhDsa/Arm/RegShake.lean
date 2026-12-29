module

public import VerifiedGarbage.Proof.SlhDsa.Arm.KeyGen
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopScrub
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Impls
import VerifiedGarbage.Proof.SlhDsa.Arm.XmssCT
import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsCT
import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyXmssCT
import VerifiedGarbage.Proof.SlhDsa.Arm.ForsCT
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignShake
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignDet

/-! # The SHAKE functions of SLH-DSA on ARMv7, as registered

Each function of each SHAKE parameter set, over the functions it calls
(`Shake.Fns.ofSet`, `Verify.VFns.ofSet`) and the ARMv7 `thash4`
(`shakeImpl`). -/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.RegShake

open VG VG.Spec.SlhDsa

/-! ## shake_128s -/

theorem xmss128s : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s")) (xmssContract shake_128s) :=
  Xmss.xmss_verified (Wots4.Sz.of4 (.inl rfl)) (.inr (.inr rfl)) (shakeImpl 16 (.inl rfl)) _ _ _

theorem xmss128s_noFrames : (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s")).noFrames = true :=
  Xmss.xmss_noFrames _ _ _ _ _ (shakeImpl 16 (.inl rfl)).noFrames

theorem vfns128s : VerifyTop.VFnsOk shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s") where
  fors := VerifyFors.forsPk_verified (.inl rfl) (shakeImpl 16 (.inl rfl)) rfl
  forsN := VerifyFors.forsPk_noFrames _ _ (shakeImpl 16 (.inl rfl)).noFrames
  xmss := VerifyXmss.xmssPk_verified (.inl rfl) (shakeImpl 16 (.inl rfl)) rfl
  xmssN := VerifyXmss.xmssPk_noFrames _ _ (shakeImpl 16 (.inl rfl)).noFrames
  forsF := VerifyFors.forsPk_fp _ _ (shakeImpl 16 (.inl rfl)).fp
  xmssF := VerifyXmss.xmssPk_fp _ _ (shakeImpl 16 (.inl rfl)).fp

theorem keyGen128s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.keyGen shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s"))
    (keyGenShake_128sApi.contract Arm.abi (0 + 8)) 0 :=
  KeyGen.keyGen128s_scrubbed xmss128s xmss128s_noFrames
    (Xmss.xmss_codeOk _ _ _ _ _ (shakeImpl 16 (.inl rfl)).codeOk).2
    (Xmss.xmss_fp _ _ _ _ _ (shakeImpl 16 (.inl rfl)).fp)

theorem verify128s : VerifiedScrubbed Arm.target
    (Impl.SlhDsa.Arm.Fn.verify shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s") (Impl.SlhDsa.Arm.Verify.VFns.ofSet "128s"))
    (verifyShake_128sApi.contract Arm.abi (16 + 24)) 32 :=
  VerifyTop.verify128s_scrubbed _ vfns128s (VerifyFors.forsPk_codeOk _ _ (shakeImpl 16 (.inl rfl)).codeOk)
    (VerifyXmss.xmssPk_codeOk _ _ (shakeImpl 16 (.inl rfl)).codeOk)

/-! ## shake_128f -/

theorem xmss128f : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f")) (xmssContract shake_128f) :=
  Xmss.xmss_verified (Wots4.Sz.of4 (.inr (.inl rfl))) (.inl rfl) (shakeImpl 16 (.inl rfl)) _ _ _

theorem xmss128f_noFrames : (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f")).noFrames = true :=
  Xmss.xmss_noFrames _ _ _ _ _ (shakeImpl 16 (.inl rfl)).noFrames

theorem vfns128f : VerifyTop.VFnsOk shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f") where
  fors := VerifyFors.forsPk_verified (.inr (.inl rfl)) (shakeImpl 16 (.inl rfl)) rfl
  forsN := VerifyFors.forsPk_noFrames _ _ (shakeImpl 16 (.inl rfl)).noFrames
  xmss := VerifyXmss.xmssPk_verified (.inr (.inl rfl)) (shakeImpl 16 (.inl rfl)) rfl
  xmssN := VerifyXmss.xmssPk_noFrames _ _ (shakeImpl 16 (.inl rfl)).noFrames
  forsF := VerifyFors.forsPk_fp _ _ (shakeImpl 16 (.inl rfl)).fp
  xmssF := VerifyXmss.xmssPk_fp _ _ (shakeImpl 16 (.inl rfl)).fp

theorem keyGen128f : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.keyGen shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f"))
    (keyGenShake_128fApi.contract Arm.abi (0 + 8)) 0 :=
  KeyGen.keyGen128f_scrubbed xmss128f xmss128f_noFrames
    (Xmss.xmss_codeOk _ _ _ _ _ (shakeImpl 16 (.inl rfl)).codeOk).2
    (Xmss.xmss_fp _ _ _ _ _ (shakeImpl 16 (.inl rfl)).fp)

theorem verify128f : VerifiedScrubbed Arm.target
    (Impl.SlhDsa.Arm.Fn.verify shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f") (Impl.SlhDsa.Arm.Verify.VFns.ofSet "128f"))
    (verifyShake_128fApi.contract Arm.abi (16 + 24)) 32 :=
  VerifyTop.verify128f_scrubbed _ vfns128f (VerifyFors.forsPk_codeOk _ _ (shakeImpl 16 (.inl rfl)).codeOk)
    (VerifyXmss.xmssPk_codeOk _ _ (shakeImpl 16 (.inl rfl)).codeOk)

/-! ## shake_256s -/

theorem xmss256s : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s")) (xmssContract shake_256s) :=
  Xmss.xmss_verified (Wots4.Sz.of4 (.inr (.inr (.inl rfl)))) (.inr (.inl rfl)) (shakeImpl 32 (.inr (.inr rfl))) _ _ _

theorem xmss256s_noFrames : (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s")).noFrames = true :=
  Xmss.xmss_noFrames _ _ _ _ _ (shakeImpl 32 (.inr (.inr rfl))).noFrames

theorem vfns256s : VerifyTop.VFnsOk shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s") where
  fors := VerifyFors.forsPk_verified (.inr (.inr (.inl rfl))) (shakeImpl 32 (.inr (.inr rfl))) rfl
  forsN := VerifyFors.forsPk_noFrames _ _ (shakeImpl 32 (.inr (.inr rfl))).noFrames
  xmss := VerifyXmss.xmssPk_verified (.inr (.inr (.inl rfl))) (shakeImpl 32 (.inr (.inr rfl))) rfl
  xmssN := VerifyXmss.xmssPk_noFrames _ _ (shakeImpl 32 (.inr (.inr rfl))).noFrames
  forsF := VerifyFors.forsPk_fp _ _ (shakeImpl 32 (.inr (.inr rfl))).fp
  xmssF := VerifyXmss.xmssPk_fp _ _ (shakeImpl 32 (.inr (.inr rfl))).fp

theorem keyGen256s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.keyGen shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s"))
    (keyGenShake_256sApi.contract Arm.abi (0 + 8)) 0 :=
  KeyGen.keyGen256s_scrubbed xmss256s xmss256s_noFrames
    (Xmss.xmss_codeOk _ _ _ _ _ (shakeImpl 32 (.inr (.inr rfl))).codeOk).2
    (Xmss.xmss_fp _ _ _ _ _ (shakeImpl 32 (.inr (.inr rfl))).fp)

theorem verify256s : VerifiedScrubbed Arm.target
    (Impl.SlhDsa.Arm.Fn.verify shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s") (Impl.SlhDsa.Arm.Verify.VFns.ofSet "256s"))
    (verifyShake_256sApi.contract Arm.abi (16 + 24)) 32 :=
  VerifyTop.verify256s_scrubbed _ vfns256s (VerifyFors.forsPk_codeOk _ _ (shakeImpl 32 (.inr (.inr rfl))).codeOk)
    (VerifyXmss.xmssPk_codeOk _ _ (shakeImpl 32 (.inr (.inr rfl))).codeOk)

/-! ## Signing, shake_128s -/

theorem fors128s : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s")) (forsContract shake_128s) :=
  Fors.fors_verified (.inl rfl) (shakeImpl 16 (.inl rfl)) rfl

theorem fors128s_noFrames : (Impl.SlhDsa.Arm.Shake.forsCode shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s")).noFrames = true :=
  Fors.fors_noFrames _ _ (shakeImpl 16 (.inl rfl)).noFrames

theorem sign128s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.sign shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s"))
    (signShake_128sApi.contract Arm.abi (16 + 24)) 32 :=
  Sign.sign128s_scrubbed xmss128s xmss128s_noFrames fors128s fors128s_noFrames (shakeImpl 16 (.inl rfl)).codeOk

theorem signDet128s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signDeterministic shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128s "128s") "128s")
    (signDeterministicShake_128sApi.contract Arm.abi (64 + 24)) 32 :=
  SignDet.signDet128s_scrubbed xmss128s xmss128s_noFrames fors128s fors128s_noFrames (shakeImpl 16 (.inl rfl)).codeOk

/-! ## Signing, shake_128f -/

theorem fors128f : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f")) (forsContract shake_128f) :=
  Fors.fors_verified (.inr (.inl rfl)) (shakeImpl 16 (.inl rfl)) rfl

theorem fors128f_noFrames : (Impl.SlhDsa.Arm.Shake.forsCode shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f")).noFrames = true :=
  Fors.fors_noFrames _ _ (shakeImpl 16 (.inl rfl)).noFrames

theorem sign128f : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.sign shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f"))
    (signShake_128fApi.contract Arm.abi (16 + 24)) 32 :=
  Sign.sign128f_scrubbed xmss128f xmss128f_noFrames fors128f fors128f_noFrames (shakeImpl 16 (.inl rfl)).codeOk

theorem signDet128f : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signDeterministic shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_128f "128f") "128f")
    (signDeterministicShake_128fApi.contract Arm.abi (64 + 24)) 32 :=
  SignDet.signDet128f_scrubbed xmss128f xmss128f_noFrames fors128f fors128f_noFrames (shakeImpl 16 (.inl rfl)).codeOk

/-! ## Signing, shake_256s -/

theorem fors256s : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s")) (forsContract shake_256s) :=
  Fors.fors_verified (.inr (.inr (.inl rfl))) (shakeImpl 32 (.inr (.inr rfl))) rfl

theorem fors256s_noFrames : (Impl.SlhDsa.Arm.Shake.forsCode shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s")).noFrames = true :=
  Fors.fors_noFrames _ _ (shakeImpl 32 (.inr (.inr rfl))).noFrames

theorem sign256s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.sign shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s"))
    (signShake_256sApi.contract Arm.abi (16 + 24)) 32 :=
  Sign.sign256s_scrubbed xmss256s xmss256s_noFrames fors256s fors256s_noFrames (shakeImpl 32 (.inr (.inr rfl))).codeOk

theorem signDet256s : VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signDeterministic shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet shake_256s "256s") "256s")
    (signDeterministicShake_256sApi.contract Arm.abi (64 + 24)) 32 :=
  SignDet.signDet256s_scrubbed xmss256s xmss256s_noFrames fors256s fors256s_noFrames (shakeImpl 32 (.inr (.inr rfl))).codeOk

end VG.Proof.SlhDsa.Arm.RegShake
