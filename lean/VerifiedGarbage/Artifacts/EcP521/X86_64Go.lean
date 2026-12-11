module

public import VerifiedGarbage.TCB.X86_64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Spec.EcKey.Validate
import VerifiedGarbage.Artifacts.EcP521.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Go.OfSysV
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # P-521 public keys (FIPS 186-5 §A.2) for Go on amd64 -/

namespace VG.Artifacts.EcP521.X86_64Go

public def artifacts : List (Artifact X86_64Go.target) :=
  Artifact.toGoX86_64s [Spec.EcKey.P521.publicKeyApi] EcP521.X86_64.artifacts

spec_apis artifacts

end VG.Artifacts.EcP521.X86_64Go
