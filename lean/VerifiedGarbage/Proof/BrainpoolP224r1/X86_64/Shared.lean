module

public import VerifiedGarbage.Impl.BrainpoolP224r1.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.OutlineIndexed
public import VerifiedGarbage.Proof.Framework.X86_64.OutlineWords

/-!
# The shared functions of brainpoolP224r1's repeated code run as the code they replace (x86-64)

`same`: with its calls inlined, `Code.shareBrainpoolP224r1` of any code runs as that code
does, as each function does (`indexed_ok`, `copy_ok`, `sel_ok`).
-/

@[expose] public section

namespace VG.Proof.BrainpoolP224r1.X86_64.Shared

open VG VG.X86_64 VG.Impl.BrainpoolP224r1.X86_64.Shared VG.Proof.Outline.X86_64

/-- The conditions of `indexed_ok`, for both pieces. -/
theorem pieces_ok : ([add, sub].all (·.ok)) = true := by decide +kernel

theorem sums_ok : ∀ f ∈ sums, f.Ok := by
  obtain h := List.all_eq_true.mp pieces_ok
  intro f hf
  simp only [sums, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  exacts [indexed_ok (h _ (by simp)), indexed_ok (h _ (by simp))]

/-- Every shared function runs as the code it replaces. -/
theorem fns_ok : ∀ f ∈ fns, f.Ok := by
  intro f hf
  simp only [fns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | rfl | rfl
  exacts [sums_ok f hf, copy_ok rfl, sel_ok rfl]

theorem fnsOf_ok (n : String) : ∀ f ∈ fnsOf n, f.Ok := by
  unfold fnsOf
  split
  · exact sums_ok
  · exact fun _ h => absurd h List.not_mem_nil

/-- With its calls inlined, `c.shareBrainpoolP224r1 fs` runs as `c` does. -/
theorem same (c : Prog isa) {fs : List X86_64.Shared} (h : ∀ f ∈ fs, f.Ok := by exact fun _ h => absurd h List.not_mem_nil) :
    SameRuns c.inlineAll (c.shareBrainpoolP224r1 fs).inlineAll :=
  SameRuns.outline fnsOf_ok h c

end VG.Proof.BrainpoolP224r1.X86_64.Shared
