module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Framework.X86_64.ScrubUp
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvInterface
import VerifiedGarbage.Proof.P521.Comb75
import VerifiedGarbage.Proof.P521.GTable9
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Lit
import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64.Ifma
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointVerified
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointIfmaVerified
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointIfmaLit
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAdx
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointChecks
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointLit
import VerifiedGarbage.Impl.Ecdsa.X86_64.VerifyHash
import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
import VerifiedGarbage.Proof.X25519.X86_64.Adx.MulProd
import VerifiedGarbage.Proof.X25519.X86_64.Adx.SqrProd
import VerifiedGarbage.Impl.Ecdh.P521.X86_64
import VerifiedGarbage.Proof.EcKey.PublicKey
import VerifiedGarbage.Proof.Ecdh.X86_64.Check
import VerifiedGarbage.Proof.Ecdh.X86_64.Peer
import VerifiedGarbage.Proof.Ecdsa.Sign
import VerifiedGarbage.Proof.Ecdsa.Verify
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Final
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointInput
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTail
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointCT
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.ProjectiveFlags
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Ecdsa.X86_64.SharedSlots
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.P521.X86_64.JointLayout
import VerifiedGarbage.Proof.Weierstrass.CombCheckFast
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bytes
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Weierstrass.X86_64.FastNafChoose
import VerifiedGarbage.Proof.Weierstrass.X86_64.FastNafOdd
import VerifiedGarbage.Proof.Weierstrass.X86_64.FastNafPrep
import VerifiedGarbage.Proof.Weierstrass.X86_64.FastNafSubtract
import VerifiedGarbage.Proof.Weierstrass.X86_64.FprogJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacMixedAdd
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedLoad
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedPoint
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointInitTiming
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointMulTiming
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointPrepTiming
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointSeed
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointTables
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTable
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableCopy
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableFields
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableInit
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableStoreTiming
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableTiming
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableTimingStep
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinLoop
import VerifiedGarbage.Proof.P521.X86_64.Law
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P521Adx
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P521Ifma
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P521Avx2
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAvx2
import VerifiedGarbage.Proof.Variants.MdHash.X86_64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA over P-521 (FIPS 186-5) on x86-64 -/

-- Deterministic ECDSA (RFC 6979) over P-521 on x86-64, with HMAC as a table
namespace VG.Artifacts.EcdsaP521.X86_64.Rfc6979

open VG.Proof.P521.X86_64 (hasLaw)
open VG.Proof.Ecdsa.Rfc6979.X86_64 (signCodeT OK p521Of p521i p521a p521aN p521T_verified signCode_sp)
open VG.Proof.HmacTable.X86_64 (tables names)
open VG.Proof.Variants.MdHash.X86_64 (variants)

def artifacts : List (Artifact X86_64.target) :=
  if hv : OK variants ∧ "VG_P521_COMB" ∉ names variants then [
    Spec.Ecdsa.Rfc6979.Curves.p521SignApi.artifact X86_64.target
      { suffix := "_ifma"
        tables := [("hmac", tables variants)]
        code := Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex (Proof.Ecdsa.Rfc6979.X86_64.cfgT (p521i hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv) Spec.Ecdsa.Rfc6979.Curves.p521.tries variants)
        verified := Proof.Ecdsa.Rfc6979.X86_64.p521Ti_scrubbed hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv variants hv Proof.HmacTable.X86_64.variants_up
        spSafe := Proof.Ecdsa.Rfc6979.X86_64.p521Ti_spSafe hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv variants },
    Spec.Ecdsa.Rfc6979.Curves.p521SignApi.artifact X86_64.target
      { suffix := "_avx2_adx"
        tables := [("hmac", tables variants)]
        code := Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx (Proof.Ecdsa.Rfc6979.X86_64.cfgT (p521a hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv) Spec.Ecdsa.Rfc6979.Curves.p521.tries variants)
        verified := Proof.Ecdsa.Rfc6979.X86_64.p521Ta_scrubbed hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv variants hv Proof.HmacTable.X86_64.variants_up
        spSafe := Proof.Ecdsa.Rfc6979.X86_64.p521Ta_spSafe hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv variants },
    Spec.Ecdsa.Rfc6979.Curves.p521SignApi.artifact X86_64.target
      { suffix := "_avx2"
        tables := [("hmac", tables variants)]
        code := Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx (Proof.Ecdsa.Rfc6979.X86_64.cfgT (p521aN hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv) Spec.Ecdsa.Rfc6979.Curves.p521.tries variants)
        verified := Proof.Ecdsa.Rfc6979.X86_64.p521TaN_scrubbed hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv variants hv Proof.HmacTable.X86_64.variants_up
        spSafe := Proof.Ecdsa.Rfc6979.X86_64.p521TaN_spSafe hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv variants },
    Spec.Ecdsa.Rfc6979.Curves.p521SignApi.artifact X86_64.target
      { tables := [("hmac", tables variants)]
        code := Impl.Ecdsa.Rfc6979.X86_64.Fn.sign (Proof.Ecdsa.Rfc6979.X86_64.cfgT (p521Of false hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv) Spec.Ecdsa.Rfc6979.Curves.p521.tries variants)
        verified := Proof.Ecdsa.Rfc6979.X86_64.p521T_scrubbed false hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv variants hv Proof.HmacTable.X86_64.variants_up
        spSafe := Proof.Ecdsa.Rfc6979.X86_64.p521T_spSafe false hasLaw.law (Proof.P521.combOk75 hasLaw.law) hasLaw.inv variants }]
  else []

end VG.Artifacts.EcdsaP521.X86_64.Rfc6979

namespace VG.Artifacts.EcdsaP521.X86_64

open VG.Proof.P521.X86_64 (hasLaw)

public def artifacts : List (Artifact X86_64.target) := [
  Spec.Ecdsa.P521.verifyHashApi.artifact X86_64.target
    { suffix := "_ifma"
      code := Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Ifma 120
      verified := Proof.Ecdsa.Verify.X86_64.P521.verifyHashIfma_scrubbed hasLaw.law (Proof.P521.gtabOk9 hasLaw.law) hasLaw.inv hasLaw.prime
      spSafe := Proof.Ecdsa.Verify.X86_64.P521.verifyHashIfma_spSafe },
  Spec.Ecdsa.P521.verifyHashApi.artifact X86_64.target
    { suffix := "_avx2_adx"
      code := Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2 120
      verified := Proof.Ecdsa.Verify.X86_64.P521.verifyHashAvx2_scrubbed hasLaw.law (Proof.P521.gtabOk9 hasLaw.law) hasLaw.inv hasLaw.prime
      spSafe := Proof.Ecdsa.Verify.X86_64.P521.verifyHashAvx2_spSafe },
  Spec.Ecdsa.P521.verifyHashApi.artifact X86_64.target
    { suffix := "_avx2"
      code := Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2NoAdx 120
      verified := Proof.Ecdsa.Verify.X86_64.P521.NoAdx.verifyHashAvx2_scrubbed hasLaw.law (Proof.P521.gtabOk9 hasLaw.law) hasLaw.inv hasLaw.prime
      spSafe := Proof.Ecdsa.Verify.X86_64.P521.NoAdx.verifyHashAvx2_spSafe },
  Spec.Ecdsa.P521.verifyHashApi.artifact X86_64.target
    { code := Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521 120
      verified := Proof.Ecdsa.Verify.X86_64.P521.verifyHash_scrubbed hasLaw.law (Proof.P521.gtabOk9 hasLaw.law) hasLaw.inv
      spSafe := Proof.Ecdsa.Verify.X86_64.P521.verifyHash_spSafe }] ++
  Rfc6979.artifacts

spec_apis artifacts

end VG.Artifacts.EcdsaP521.X86_64
