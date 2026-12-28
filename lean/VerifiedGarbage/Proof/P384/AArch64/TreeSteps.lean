module

-- separate module: the columns' steps and the table lookups (`TreeLook`) are independent proofs that build in parallel

public import VerifiedGarbage.Impl.P384.AArch64.Tree
public import VerifiedGarbage.Proof.P384.AArch64.Steps
public import VerifiedGarbage.Proof.P384.AArch64.TreeCol
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore

/-! # The tree comb's column steps compute a column -/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64.TreeSteps

open VG VG.AArch64 VG.Impl.P384.AArch64 VG.Proof.P384.AArch64 VG.Proof.P384.AArch64.TreeCol VG.Impl.P384.AArch64.Tree
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.Fe58.AArch64 (Area T M Kv ex ins_ex M.set M.setV)

variable {q : Nat} [NeZero q]

/-! ## Steps, products by calls and additions inline -/

section
variable {b : Area}

theorem stepIn_eq (s : Step) : stepIn s = stepIC s := rfl

theorem stepM_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {E : Nat → Fin q} {V : List Nat} {m : M} (h0 : m.g .x0 = b)
    (hV : Sv E V m) {s : Step} (hs : okS s = true) (hn : 6 * s.o + 6 ≤ b.n ∧ 6 * s.a + 6 ≤ b.n ∧ 6 * s.b + 6 ≤ b.n) (hr : ∀ n ∈ rdS s, n ∈ V) :
    T b (stepM s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Kv stepR [OV] (wrS s.o) m m' ∧ (s.k = .mul ∨ s.k = .sqr → sl m' s.o < p) := by
  unfold stepM
  split
  · rw [stepIn_eq]; exact stepI_ok hq hh h0 hV hs hn hr
  · exact step_ok hq hh h0 hV hs hn hr

theorem stepsM_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) : ∀ (ss : List Step) {E : Nat → Fin q} {V L : List Nat} {m : M}, m.g .x0 = b → Sv E V m → Lt L m → okSs 48 V ss = true →
    T b (stepsM ss) m fun m' => Sv (evs h E ss) (outV V ss) m' ∧ Lt (ltV L ss) m' ∧ Kv stepR [OV] (wrSs ss) m m'
  | [], _, _, _, _, _, hV, hL, _ => T.nil ⟨hV, hL, Kv.refl _ _ _ _⟩
  | s :: ss, E, V, L, m, h0, hV, hL, hs => by
    simp only [okSs, Bool.and_eq_true] at hs
    obtain ⟨⟨h1, h3⟩, h4⟩ := hs
    refine T.seq (T.mono (stepM_ok hq hh h0 hV h1.1 (below_n h1.2 b.six48) fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m₁ ⟨q, k, l⟩ =>
      T.mono (stepsM_ok hq hh ss ((k.g _ (by decide)).trans h0) q (hL.step h1.1 k.w l) h4) fun m₂ ⟨q', l', k'⟩ =>
        ⟨q', l', (⟨k.g, k.v, fun j hj => k.w j fun c => hj ⟨s, List.mem_cons_self, c⟩⟩ : Kv stepR [OV] (wrSs (s :: ss)) m m₁).trans k'
          (fun _ h => h) (fun _ h => h) fun j ⟨x, hx, hj⟩ => ⟨x, List.mem_cons_of_mem _ hx, hj⟩⟩)

theorem sl_w {m n : M} {k : Nat} (w : n.w = m.w) : sl n k = sl m k := by unfold sl; rw [w]

theorem svW {E : Nat → Fin q} {V : List Nat} {m n : M} (h : Sv E V m) (w : n.w = m.w) : Sv E V n :=
  ⟨h.ok, fun k hk h8 => by rw [sl_w w]; exact h.le k hk h8, fun k hk => by rw [sl_w w]; exact h.el k hk⟩

theorem ltW {L : List Nat} {m n : M} (h : Lt L m) (w : n.w = m.w) : Lt L n :=
  fun k hk => by rw [sl_w w]; exact h k hk

/-- A column's function: its steps, `x30` kept in lane 0 of `v29`. -/
theorem colFn_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {name : String} {ss : List Step} {E : Nat → Fin q} {V L : List Nat}
    {m : M} (h0 : m.g .x0 = b) (hV : Sv E V m) (hL : Lt L m) (hs : okSs 48 V ss = true) :
    T b (colFn name ss) m fun m' => Sv (evs h E ss) (outV V ss) m' ∧ Lt (ltV L ss) m' ∧ Kv stepR [OV, .v29] (wrSs ss) m m' ∧
      m'.e = m.e := by
  refine T.callE fun n gn vn wn en => ?_
  obtain ⟨n1, hn1⟩ : ∃ n1, n.setV .v29 (setLane (n.v .v29) 64 0 (n.g .x30)) = n1 := ⟨_, rfl⟩
  refine T.seq (T.cons (ins_ex (by decide)) (T.nil ?_))
  rw [hn1]
  have l1 : (n1.v .v29).extractLsb' (64 * 0) 64 = n.g .x30 := by
    rw [← hn1]; exact (extract_setLane64 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)
  have g1 : n1.g = n.g := by rw [← hn1]; rfl
  have v1 : ∀ r, r ≠ .v29 → n1.v r = m.v r := fun r hr => by rw [← hn1, ← vn]; exact ite_eq_right hr
  have w1 : n1.w = m.w := by rw [← hn1, ← wn]; rfl
  have e1 : n1.e = m.e := by rw [← hn1, ← en]; rfl
  have x1 : n1.g .x0 = b := by rw [g1]; exact (gn _ (by decide) (by decide) (by decide)).trans h0
  clear hn1
  refine T.seq (T.env (T.mono (stepsM_ok hq hh ss x1 (svW hV w1) (ltW hL w1) hs) fun m2 ⟨q2, l2, k2⟩ e2 => ?_))
  refine T.cons (m' := m2.set .x30 ((m2.v .v29).extractLsb' (64 * 0) 64)) (by simp only [ex, show 0 < 2 by decide, ite_true])
    (T.nil ⟨?_, svW q2 rfl, ltW l2 rfl, ⟨fun r hr => ?_, fun r hr => ?_, fun j hj => ?_⟩, e2.trans e1⟩)
  · simp only [M.set, ite_true]
    rw [k2.v _ (by decide)]; exact l1
  · have h30 : r ≠ .x30 := fun e => hr (by rw [e]; decide)
    simp only [M.set, h30, ite_false]
    rw [k2.g r hr, g1]
    exact gn r h30 (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide))
  · show m2.v r = m.v r
    rw [k2.v r (fun h => hr (List.mem_cons.mpr (.inl (List.mem_singleton.mp h))))]
    exact v1 r (fun e => hr (by rw [e]; simp))
  · show m2.w j = m.w j
    rw [k2.w j hj, w1]

end

theorem first_ev {h : Fin q} (E : Nat → Fin q) (X Y W : Fin q) :
    let E' := evs h E firstSteps
    let R := colF true (fun i => E i) (fun i => E (4 + i)) X Y W
    E' 10 = R.1 ∧ E' 11 = R.2.1 ∧ E' 12 = R.2.2 := by
  simp only [evs, firstSteps, upd, evS, Nat.reduceEqDiff, colF, leavesF, chordF, pairF,
    Nat.reduceAdd, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

theorem col_ev {h : Fin q} (E : Nat → Fin q) :
    let E' := evs h E colSteps
    let R := colF false (fun i => E i) (fun i => E (4 + i)) (E 10) (E 11) (E 12)
    E' 10 = R.1 ∧ E' 11 = R.2.1 ∧ E' 12 = R.2.2 := by
  simp only [evs, colSteps, upd, evS, Nat.reduceEqDiff, colF, leavesF, chordF, pairF,
    Nat.reduceAdd, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

end VG.Proof.P384.AArch64.TreeSteps
