module

public import VerifiedGarbage.Impl.Secp256k1.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.OutlineIndexed
public import VerifiedGarbage.Proof.Framework.X86_64.OutlineWords

/-!
# The shared functions of secp256k1's repeated code run as the code they replace (x86-64)

`same`: with its calls inlined, `Code.shareSecp256k1` of any code runs as that code
does, as each function does (`indexed_ok`, `copy_ok`, `sel_ok`).
-/

@[expose] public section

namespace VG.Proof.Secp256k1.X86_64.Shared

open VG VG.X86_64 VG.Impl.Secp256k1.X86_64.Shared VG.Proof.Outline.X86_64

/-- The conditions of `indexed_ok`, for every piece. -/
theorem pieces_ok : ([mul, add, sub].all (·.ok)) = true := by decide +kernel

/-- Every shared function runs as the code it replaces. -/
theorem fns_ok : ∀ f ∈ fns, f.Ok := by
  obtain h := List.all_eq_true.mp pieces_ok
  intro f hf
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  exacts [indexed_ok (h _ (by simp)), indexed_ok (h _ (by simp)), indexed_ok (h _ (by simp)), copy_ok rfl, sel_ok rfl]

theorem fnsOf_ok (n : String) : ∀ f ∈ fnsOf n, f.Ok := by
  unfold fnsOf; split
  · exact fun _ h => absurd h List.not_mem_nil
  · exact fns_ok

theorem keyFns_ok : ∀ f ∈ keyFns, f.Ok := fun f h => fns_ok f (List.mem_filter.mp h).1

theorem verifyFns_ok : ∀ f ∈ verifyFns, f.Ok := fun f h => fns_ok f (by
  rw [List.mem_singleton.mp h]; simp [fns])

/-- With its calls inlined, `c.shareSecp256k1 fs` runs as `c` does. -/
theorem same (c : Prog isa) {fs : List X86_64.Shared} (h : ∀ f ∈ fs, f.Ok) : SameRuns c.inlineAll (c.shareSecp256k1 fs).inlineAll :=
  SameRuns.outline fnsOf_ok h c

end VG.Proof.Secp256k1.X86_64.Shared
