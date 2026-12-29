module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Impl.Ecdsa.Verify.P521.AArch64
import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.P521
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.P521.AArch64.Law
import VerifiedGarbage.Proof.P521.GTable9
import VerifiedGarbage.Proof.Variants.MdHash.AArch64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA over P-521 (FIPS 186-5) on AArch64 -/

-- Deterministic ECDSA (RFC 6979) over P-521 on AArch64, with HMAC as a table
namespace VG.Artifacts.EcdsaP521.AArch64.Rfc6979

open VG.Proof.P521.AArch64 (hasLaw)
open VG.Proof.HmacTable.AArch64 (tables)
open VG.Proof.Variants.MdHash.AArch64 (variants hashes)

def artifacts : List (Artifact AArch64.target) := [
  (Spec.Ecdsa.Rfc6979.Curves.p521SignApi Spec.EcKey.P521.compactScratchWords).artifact AArch64.target {
    tables := [("hmac", tables variants)]
    code := Impl.Ecdsa.Rfc6979.AArch64.Fn.p521 hashes
    verified := Proof.Ecdsa.Rfc6979.AArch64.p521Sign_scrubbed hasLaw.law hasLaw.prime hasLaw.inv }]

end VG.Artifacts.EcdsaP521.AArch64.Rfc6979

namespace VG.Artifacts.EcdsaP521.AArch64

open VG.Proof.P521.AArch64 (hasLaw)

public def artifacts : List (Artifact AArch64.target) := [
  (Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.compactScratchWords).artifact AArch64.target {
    code := Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP521
    verified := Proof.Ecdsa.Rfc6979.AArch64.p521Verify hasLaw.law hasLaw.prime hasLaw.inv (Proof.P521.gtabOk9 hasLaw.law) }] ++
  Rfc6979.artifacts

spec_apis artifacts

end VG.Artifacts.EcdsaP521.AArch64
