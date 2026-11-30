module

public import VerifiedGarbage.TCB.X86.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.BrainpoolP224r1
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.BrainpoolP224r1.X86.Law
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.Scrub
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86Fn
import VerifiedGarbage.Proof.Ecdsa.X86.BrainpoolP224r1.CombLit
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.BrainpoolP224r1.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA over brainpoolP224r1 (FIPS 186-5) on x86 -/

-- Deterministic ECDSA (RFC 6979) over brainpoolP224r1 on x86 (32-bit), with HMAC as a table
namespace VG.Artifacts.EcdsaBrainpoolP224r1.X86.Rfc6979

open VG.Proof.BrainpoolP224r1.X86 (hasLaw)
open VG.Proof.Ecdsa.Rfc6979.X86 (OK)
open VG.Proof.HmacTable.X86 (names tables fnsOf)
open VG.Proof.Ecdsa.X86.BrainpoolP224r1.Scrub (vs sign_scrubbed)

def artifacts : List (Artifact X86.target) :=
  if hv : OK vs ∧ "VG_BRAINPOOLP224R1_COMB" ∉ names vs then [
    Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1SignApi.artifact X86.target {
      tables := [("hmac", tables vs)]
      code := Impl.Ecdsa.X86.Fn.signBrainpoolP224r1 (fnsOf vs)
      verified := Proof.Ecdsa.X86.BrainpoolP224r1.Scrub.sign_scrubbed hasLaw.law hasLaw.inv hv }]
  else []

end VG.Artifacts.EcdsaBrainpoolP224r1.X86.Rfc6979

namespace VG.Artifacts.EcdsaBrainpoolP224r1.X86

open VG.Proof.BrainpoolP224r1.X86 (hasLaw)

public def artifacts : List (Artifact X86.target) := [
  Spec.Ecdsa.BrainpoolP224r1.verifyHashApi.artifact X86.target {
    code := Impl.Ecdsa.X86.Fn.verifyBrainpoolP224r1
    verified := Proof.Ecdsa.X86.BrainpoolP224r1.Scrub.verify_scrubbed hasLaw.law hasLaw.inv }] ++
  Rfc6979.artifacts

spec_apis artifacts

end VG.Artifacts.EcdsaBrainpoolP224r1.X86
