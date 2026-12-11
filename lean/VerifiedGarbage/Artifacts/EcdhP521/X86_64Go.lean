module

public import VerifiedGarbage.TCB.X86_64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdh.P521
import VerifiedGarbage.Artifacts.EcdhP521.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Go.OfSysV
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDH over P-521 (SP 800-56A) for Go on amd64 -/

namespace VG.Artifacts.EcdhP521.X86_64Go

public def artifacts : List (Artifact X86_64Go.target) :=
  Artifact.toGoX86_64s [Spec.Ecdh.P521.exchangeApi] EcdhP521.X86_64.artifacts

spec_apis artifacts

end VG.Artifacts.EcdhP521.X86_64Go
