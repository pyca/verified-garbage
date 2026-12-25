module

public import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Impl.Ecdsa.RISCV64.Sign
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.SignVerified
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Spec.Ecdsa.P384
import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyComb
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.VerifyVerified
import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyHash
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.SignLit
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.VerifyLit
import VerifiedGarbage.Proof.P384.RISCV64.Law
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.RISCV64.P384
import VerifiedGarbage.Proof.Variants.MdHash.RISCV64
import VerifiedGarbage.Impl.Ecdsa.Rfc6979.RISCV64.Fn
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA over P-384 (FIPS 186-5) on RISC-V -/

-- Deterministic ECDSA (RFC 6979) over P-384 on RISC-V, with HMAC as a table
namespace VG.Artifacts.EcdsaP384.RISCV64.Rfc6979

open VG.Proof.P384.RISCV64 (hasLaw)
open VG.Proof.HmacTable.RISCV64 (tables)
open VG.Proof.Variants.MdHash.RISCV64 (variants fns)

def artifacts : List (Artifact RISCV64.target) := [
  Spec.Ecdsa.Rfc6979.Curves.p384SignApi.artifact RISCV64.target {
    tables := [("hmac", tables variants)]
    code := Impl.Ecdsa.Rfc6979.RISCV64.Fn.p384 fns
    verified := Proof.Ecdsa.Rfc6979.RISCV64.P384.sign_scrubbed hasLaw.law Proof.P384.RISCV64.divN Proof.P384.RISCV64.divP }]

end VG.Artifacts.EcdsaP384.RISCV64.Rfc6979

namespace VG.Artifacts.EcdsaP384.RISCV64

open VG.Proof.P384.RISCV64 (hasLaw)

public def artifacts : List (Artifact RISCV64.target) := [
  Spec.Ecdsa.P384.verifyHashApi.artifact RISCV64.target {
    code := Impl.Ecdsa.RISCV64.Fn.verifyP384
    verified := Proof.Ecdsa.RISCV64.P384.verifyHash_scrubbed hasLaw.law Proof.P384.RISCV64.divN Proof.P384.RISCV64.divP }] ++
  Rfc6979.artifacts

spec_apis artifacts

end VG.Artifacts.EcdsaP384.RISCV64
