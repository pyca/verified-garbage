module

public import VerifiedGarbage.Impl.Outline.X86_64.Field
public import VerifiedGarbage.Impl.Ecdsa.X86_64

/-!
# The shared functions of brainpoolP512r1's repeated code, on x86-64

brainpoolP512r1's curve code calls its field products but writes out its sums,
differences, copies and masked selections where they stand. `Code.shareBrainpoolP512r1`
makes them calls of the functions here (`Code.outline`), which take the
operands' offsets in registers.
-/

@[expose] public section

namespace VG.Impl.BrainpoolP512r1.X86_64.Shared

open VG.X86_64 VG.Impl.Outline.X86_64 VG.Impl.Mont.X86_64

/-- What the functions depend on of the curve's configuration, `Impl.Ecdsa.X86_64.brainpoolp512r1`. -/
def c : Ecdsa.X86_64.Cfg := { n := 8, C := Spec.BrainpoolP512r1.curve }

/-- The sum. -/
def add : Piece := sumSwapPiece 8 (addR c.MP')

/-- The difference. -/
def sub : Piece := sumSwapPiece 8 (subR c.MP')

/-- The sum and the difference. -/
def sums : List X86_64.Shared := [indexed "vg_brainpoolp512r1_add_at" add, indexed "vg_brainpoolp512r1_sub_at" sub]

/-- The functions. -/
def fns : List X86_64.Shared :=
  sums ++ [copyShared "vg_brainpoolp512r1_copy" .rsi .rdx 8, selShared "vg_brainpoolp512r1_select" .r8 .r9 .rsi 8]

/-- Those that the function `n` calls. The window method, its additions and the fixed base comb leave their copies and
selections written out, as calls of those between the additions of a scalar's digits cost the most time. The others
have little to share. -/
def fnsOf (n : String) : List X86_64.Shared :=
  if n = "vg_brainpoolp512r1_window" ∨ n = "vg_brainpoolp512r1_add_complete" ∨ n = "vg_brainpoolp512r1_comb_g" then sums else []

end VG.Impl.BrainpoolP512r1.X86_64.Shared

/-- `c` with brainpoolP512r1's repeated code as calls of shared functions, of `fs` where `c` itself has it. -/
abbrev VG.Code.shareBrainpoolP512r1 (c : Prog VG.X86_64.isa) (fs : List VG.X86_64.Shared := []) : Prog VG.X86_64.isa :=
  c.outline VG.Impl.BrainpoolP512r1.X86_64.Shared.fnsOf (fun _ => false) fs
