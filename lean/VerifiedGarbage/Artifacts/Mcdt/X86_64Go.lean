module

public import VerifiedGarbage.TCB.X86_64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Mcdt
import VerifiedGarbage.Artifacts.Mcdt.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Go.OfSysV
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # Intel's MXCSR mitigation of MCDT for Go on amd64 -/

namespace VG.Artifacts.Mcdt.X86_64Go

public def artifacts : List (Artifact X86_64Go.target) :=
  Artifact.toGoX86_64s [Spec.Mcdt.enterApi] Mcdt.X86_64.artifacts

spec_apis artifacts

end VG.Artifacts.Mcdt.X86_64Go
