module

public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.GeneratorStep
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.TapeLoop

/-! Search complete chunks of the original generator-input tape. -/
@[expose] public section
namespace VG.Impl.Dsa.AArch64.Generation
open VG VG.AArch64

/-- It reads p's width from frame word 14. -/
def generatorSearch (mul : Nat → Nat → Nat → Prog isa) : Prog isa :=
  tapeLoop generatorTape (generatorStep mul)

/-- `generatorSearch`, called: it is the same code for every size. The link
register is the caller's to keep. -/
def generatorSearchCall (mul : Nat → Nat → Nat → Prog isa) (suffix : String) : Prog isa :=
  .call ("vg_dsa_generator_search" ++ suffix) (generatorSearch mul)

end VG.Impl.Dsa.AArch64.Generation
