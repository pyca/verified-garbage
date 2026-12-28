module

public import VerifiedGarbage.Impl.P384.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.Outline
import VerifiedGarbage.Proof.Framework.X86_64.OutlineWords

/-!
# The shared functions of P-384's copies and selections run as the code they replace (x86-64)

`same`: with its calls inlined, `c.shareP384` runs as `c` does, where nothing
reads what the arguments of the calls leave in their registers (`Dead`).
-/

@[expose] public section

namespace VG.Proof.P384.X86_64.Shared

open VG VG.X86_64 VG.Impl.P384.X86_64.Shared VG.Proof.Outline.X86_64

/-- Every shared function runs as the code it replaces. -/
theorem fns_ok : ∀ f ∈ fns, f.Ok := by
  intro f hf
  simp only [fns, noSel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  exacts [copy_ok rfl, sel_ok rfl]

theorem fnsOf_ok (n : String) : ∀ f ∈ fnsOf n, f.Ok := by
  unfold fnsOf; split
  · exact fun _ h => absurd h List.not_mem_nil
  split
  · exact fun f hf => fns_ok f (List.mem_append_left _ hf)
  · exact fns_ok

/-- Nothing reads what `c.shareP384 hot` leaves in the registers of the functions' arguments. -/
abbrev Dead (c : Prog isa) (hot : Prog isa → Bool := fun _ => false) : Prop := c.dead fnsOf hot fns [] = some []

/-- With its calls inlined, `c.shareP384 hot` runs as `c` does. -/
theorem same {c : Prog isa} {hot : Prog isa → Bool} (h : Dead c hot) :
    SameRuns c.inlineAll (c.shareP384 hot).inlineAll :=
  SameRuns.outline fnsOf_ok fns_ok h

end VG.Proof.P384.X86_64.Shared
