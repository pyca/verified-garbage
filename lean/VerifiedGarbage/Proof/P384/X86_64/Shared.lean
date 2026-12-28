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

theorem words_ok : ∀ f ∈ words, f.Ok := by
  intro f hf
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  exacts [copy_ok rfl, sel_ok rfl]

/-- Every shared function runs as the code it replaces. -/
theorem fnsOf_ok (n : String) : ∀ f ∈ fnsOf n, f.Ok := by
  have h : ∀ e ∈ table, ∀ f ∈ e.2, f.Ok := by
    simp only [table, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | exact fun _ h => absurd h List.not_mem_nil
      | exact words_ok
      | exact ⟨fixed_ok, words_ok⟩
      | exact ⟨fixed_ok, fixed_ok, words_ok⟩
      | exact ⟨fixed_ok, fixed_ok, fixed_ok, words_ok⟩
      | exact ⟨fixed_ok, fixed_ok, fixed_ok, fixed_ok, words_ok⟩
  unfold fnsOf; split
  · rename_i e he
    exact h e (List.mem_of_find?_eq_some he)
  · exact words_ok

/-- Nothing reads what `c.shareP384 n` leaves in the registers of the functions' arguments. -/
abbrev Dead (c : Prog isa) (n : String := "") : Prop := c.dead fnsOf (fun _ => false) (fnsOf n) [] = some []

/-- With its calls inlined, `c.shareP384 n` runs as `c` does. -/
theorem same {c : Prog isa} {n : String} (h : Dead c n) : SameRuns c.inlineAll (c.shareP384 n).inlineAll :=
  SameRuns.outline fnsOf_ok (fnsOf_ok n) h

end VG.Proof.P384.X86_64.Shared
