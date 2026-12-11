module

public import VerifiedGarbage.TCB.X86_64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Artifacts.EcdsaP384.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Go.OfSysV
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA verification over P-384 (FIPS 186-5) for Go on amd64 -/

namespace VG.Artifacts.EcdsaP384.X86_64Go

public def artifacts : List (Artifact X86_64Go.target) :=
  Artifact.toGoX86_64s [Spec.Ecdsa.P384.verifyHashApi] EcdsaP384.X86_64.artifacts

spec_apis artifacts

end VG.Artifacts.EcdsaP384.X86_64Go
