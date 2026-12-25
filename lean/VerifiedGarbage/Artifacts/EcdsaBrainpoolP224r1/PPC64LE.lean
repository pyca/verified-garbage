module

public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.BrainpoolP224r1
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.PPC64LE
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Spec.Ecdsa.BrainpoolP224r1
import VerifiedGarbage.Impl.Ecdsa.Verify.BrainpoolP224r1.PPC64LE
import VerifiedGarbage.Proof.Ecdsa.Verify.PPC64LE.BrainpoolP224r1.Verified
import VerifiedGarbage.Impl.Ecdsa.PPC64LE.VerifyHash
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.PPC64LE.Scrub
import VerifiedGarbage.Impl.Ecdsa.Rfc6979.PPC64LE.Fn
import VerifiedGarbage.Proof.Ecdsa.Verify.PPC64LE.Scrub
import VerifiedGarbage.Proof.Ecdsa.Verify.PPC64LE.BrainpoolP224r1.Lit
import VerifiedGarbage.Proof.BrainpoolP224r1.PPC64LE.Law
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.PPC64LE.BrainpoolP224r1
import VerifiedGarbage.Proof.HmacTable.PPC64LE.Vars
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.BrainpoolP224r1.CombLit
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA over brainpoolP224r1 (FIPS 186-5) on PPC64LE -/

namespace VG.Artifacts.EcdsaBrainpoolP224r1.PPC64LE

open VG.Proof.Ecdsa.Rfc6979.PPC64LE (OK)
open VG.Proof.HmacTable.PPC64LE (vars names tables fnsOf)

open VG.Proof.BrainpoolP224r1.PPC64LE (hasLaw)

public def artifacts : List (Artifact PPC64LE.target) := [
  Spec.Ecdsa.BrainpoolP224r1.verifyHashApi.artifact PPC64LE.target {
    code := Impl.Ecdsa.Verify.PPC64LE.Fn.brainpoolp224r1Verify
    verified := Proof.Ecdsa.Verify.PPC64LE.Scrub.brainpoolp224r1Verify_scrubbed hasLaw.law hasLaw.inv }] ++
  (if hv : OK vars ∧ "VG_BRAINPOOLP224R1_HCOMB" ∉ names vars ∧ "VG_BRAINPOOLP224R1_FRAME_CONSTS" ∉ names vars then [
    Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1SignApi.artifact PPC64LE.target {
      tables := [("hmac", tables vars)]
      code := Impl.Ecdsa.Rfc6979.PPC64LE.Fn.brainpoolp224r1 (fnsOf vars)
      verified := Proof.Ecdsa.Rfc6979.PPC64LE.Scrub.brainpoolp224r1Sign_scrubbed hasLaw.law hasLaw.inv hv }]
  else [])

spec_apis artifacts

end VG.Artifacts.EcdsaBrainpoolP224r1.PPC64LE
