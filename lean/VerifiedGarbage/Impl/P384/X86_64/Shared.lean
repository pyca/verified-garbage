module

public import VerifiedGarbage.Impl.Outline.X86_64.Words

/-!
# The shared functions of P-384's copies and selections, on x86-64

P-384's six-word copies and masked selections (`copy`, `sel`) take 80 and 180
bytes each, and the curve code has over a hundred of them. `Code.shareP384`
makes them calls of the functions here (`Code.outline`), which take the
operands' offsets in registers.
-/

@[expose] public section

namespace VG.Impl.P384.X86_64.Shared

open VG.X86_64 VG.Impl.Outline.X86_64

/-- The functions but the selection. -/
def noSel : List X86_64.Shared := [copyShared "vg_p384_copy" .r9 .r8 6]

/-- The functions. -/
def fns : List X86_64.Shared := noSel ++ [selShared "vg_p384_select" .r9 .r8 .r11 6]

/-- Those that the function `n` calls: the check of the point keeps its two selections, as the code that calls it may
return with the registers of their arguments as they are, and the inversion, which other curves call too, all of its
code. -/
def fnsOf (n : String) : List X86_64.Shared :=
  if n = "vg_inv6" ∨ n = "vg_inv6_ifma" then [] else
  if n = "vg_p384_check_point" ∨ n = "vg_p384_check_point_adx" then noSel else fns

end VG.Impl.P384.X86_64.Shared

/-- `c` with P-384's copies and selections as calls of shared functions, but in
the sequences that `hot` is true of. -/
abbrev VG.Code.shareP384 (c : Prog VG.X86_64.isa) (hot : Prog VG.X86_64.isa → Bool := fun _ => false) : Prog VG.X86_64.isa :=
  c.outline VG.Impl.P384.X86_64.Shared.fnsOf hot VG.Impl.P384.X86_64.Shared.fns
