module

public import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.EntryLocal

/-!
# `LocalContract` from a postcondition's locality

For the contracts whose postcondition is a definition with lemmas of its own that say where it reads
the memory, such as those of the hash functions over their streaming state.
-/

public section

namespace VG

/-- Proves `LocalContract A sig K` for contracts without a leak whose precondition reads no memory, from
the lemmas that the postcondition reads the memory on entry (the first) and on return (the second) only
within the buffers. -/
macro "post_local " h₁:term:max h₂:term:max : tactic => `(tactic| (
  refine ⟨_, _, _, none, fun _ => rfl, fun vs m m' hl _ h => ?_, fun vs m m' m₁ r hl hb _ _ h => $h₁ vs m m' m₁ r hl hb.1 h,
    fun vs m m₁ m₂ r hl hb _ h => $h₂ vs m m₁ m₂ r hl hb h, fun _ h => nomatch h⟩
  split_args vs hl
  exact h))

end VG
