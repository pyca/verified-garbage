module

public import VerifiedGarbage.Proof.Framework.EntryLocal
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The regions of tables of functions

A table parameter's words lie in a region of the contract (`Sig.lists`), so
memories that agree on the contract's regions hold the same tables
(`Abi.withTables`).
-/

@[expose] public section

namespace VG

/-- Each table of `ts` is passed in a parameter for a table that has as many
words as each of those it may be. -/
def tablesFit (ps : List (String × Param)) (ts : List (String × List FnTable)) : Bool :=
  ts.all fun t => match ps.find? (·.1 = t.1) with
    | some (_, .table I) => t.2.all fun T => T.fns.length + T.data.length ≤ I.words
    | _ => false

theorem table_mem {pb : Nat} {m : Mem} {x : String} {I : TableIface} : ∀ {ps : List (String × Param)} {k : Nat}
    {vs : List (BitVec 64)} {y : String}, vs.length = (ps.flatMap fun p => p.2.words pb).length →
      ps.find? (·.1 = x) = some (y, .table I) → Sig.wordIndex ps x = some k →
      Sig.tableRegion pb (vs.getD k 0) I.words ∈ Sig.lists pb m ps vs
  | [], _, _, _, _, h, _ => by cases h
  | (n, p) :: ps, k, vs, y, hl, h, hk => by
    rw [List.flatMap_cons, List.length_append] at hl
    simp only [List.find?_cons, Sig.wordIndex] at h hk
    by_cases hn : n = x
    · simp only [hn, decide_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h hk
      obtain ⟨-, rfl⟩ := h
      subst hk
      cases vs with
      | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
      | cons v vs => exact .head _
    · simp only [hn, decide_false, ite_false, Option.map_eq_some_iff] at h hk
      obtain ⟨k, hk, rfl⟩ := hk
      cases p with
      | int | array =>
        cases vs with
        | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        | cons v vs => exact table_mem (vs := vs) (Nat.succ.inj (hl.trans (Nat.add_comm 1 _))) h hk
      | table =>
        cases vs with
        | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        | cons v vs => exact .tail _ (table_mem (vs := vs) (Nat.succ.inj (hl.trans (Nat.add_comm 1 _))) h hk)
      | slice | slices =>
        rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        have hl : vs.length = _ := Nat.succ.inj (Nat.succ.inj (hl.trans (Nat.add_comm 2 _)))
        first
        | exact table_mem (vs := vs) hl h hk
        | exact .tail _ (List.mem_append_right _ (table_mem (vs := vs) hl h hk))
      | inOutSlice =>
        rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨z, vs⟩⟩⟩
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        exact table_mem (vs := vs) (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (hl.trans (Nat.add_comm 3 _))))) h hk

/-- Memories that agree on the function's tables hold the same tables there. -/
theorem tableHeld_congr {pb n : Nat} {m m' : Mem} {p : Addr} {ws : List (BitVec 64)} (hn : ws.length ≤ n)
    (h : ∀ a, (Sig.tableRegion pb p n).Contains a 1 → m a = m' a) : Abi.tableHeld pb m p ws ↔ Abi.tableHeld pb m' p ws := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [EntryLocal.readW_ctx (m := m) (m' := m') fun j hj => EntryLocal.byte_ctx (n := n * (pb / 8)) h
    (EntryLocal.off_ofNat rfl) ?_]
  have : (i + 1) * (pb / 8) ≤ n * (pb / 8) := Nat.mul_le_mul_right _ (Nat.le_trans hi hn)
  rw [Nat.add_mul, Nat.mul_comm i] at this
  omega_using [this, hj]

end VG
