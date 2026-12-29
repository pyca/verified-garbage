module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.WotsSha2
public import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsCT
import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsSha2Chain
public meta import VerifiedGarbage.Impl.SlhDsa.AArch64.WotsSha2
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsCT
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsSha2Chain

-- separate module: it runs the taint analysis, which needs a `meta import` of each of its imports.

/-!
# SLH-DSA (SHA2) on AArch64: `wotsLeaves4` with the chains in vector registers, verified
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.WotsSha2

open VG VG.AArch64
open VG.Proof.SlhDsa.AArch64.Wots4

/-- The steps address memory by `scratch`, `sig` and `i`, and loop a fixed number of times. -/
theorem steps_ct {p : Spec.SlhDsa.Params} : StepsCT p Impl.SlhDsa.AArch64.WotsSha2.steps := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsp _ _
  exact taintR chainR (fun _ _ ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => chain_eq hsp ha.base hb.base ha.x21 hb.x21) (by taint_decide)

/-- `wotsLeaves4` with the chains in vector registers. -/
def wotsImpl {p : Spec.SlhDsa.Params} (hz : Sz p) (hf : p.family = .sha2) (hn : p.n = 16) (T : Thash4Impl p.family p.n)
    (name : String) : WotsImpl p :=
  .of hz T name Impl.SlhDsa.AArch64.WotsSha2.steps (by exact WotsSha2.steps_ok hz hf hn) steps_ct (by decide +kernel)

end VG.Proof.SlhDsa.AArch64.WotsSha2
