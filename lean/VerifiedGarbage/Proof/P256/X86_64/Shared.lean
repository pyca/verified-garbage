module

public import VerifiedGarbage.Impl.P256.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.OutlineIndexed
public import VerifiedGarbage.Proof.Framework.X86_64.OutlineWords

/-!
# The shared functions of P-256's repeated code run as the code they replace (x86-64)

`same`: with its calls inlined, `Code.shareP256` of any code runs as that code
does, as each function does (`indexed_ok`, `copy_ok`, `sel_ok`).
-/

@[expose] public section

namespace VG.Proof.P256.X86_64.Shared

open VG VG.X86_64 VG.Impl.P256.X86_64.Shared VG.Proof.Outline.X86_64

/-- The conditions of `indexed_ok`, for every piece. -/
theorem pieces_ok : ([mul, add, sub, subX, mulX, sqrX].all (·.ok)) = true := by decide +kernel

/-- Every shared function runs as the code it replaces. -/
theorem fns_ok : ∀ f ∈ fns, f.Ok := by
  obtain h := List.all_eq_true.mp pieces_ok
  intro f hf
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [indexed_ok (h _ (by simp)), indexed_ok (h _ (by simp)), indexed_ok (h _ (by simp)), indexed_ok (h _ (by simp)),
    indexed_ok (h _ (by simp)), indexed_ok (h _ (by simp)), copy_ok rfl, sel_ok rfl]

theorem fnsOf_ok (n : String) : ∀ f ∈ fnsOf n, f.Ok := by
  unfold fnsOf; split
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fns_ok

/-- With its calls inlined, `c.shareP256` runs as `c` does. -/
theorem same (c : Prog isa) : SameRuns c.inlineAll c.shareP256.inlineAll := SameRuns.outline fnsOf_ok fns_ok c

end VG.Proof.P256.X86_64.Shared
