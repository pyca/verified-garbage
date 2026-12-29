module

public import VerifiedGarbage.Proof.Fe58.AArch64.P521CombSel
public import VerifiedGarbage.Proof.Fe58.AArch64.P521CombCol
public import VerifiedGarbage.Proof.P521.TreeTerms
public import VerifiedGarbage.Proof.Weierstrass.AArch64.HambDigits
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# P-521's multiples of the generator in nine limbs of 58 bits (AArch64)

`Impl/Fe58/AArch64/P521Comb.lean` computes `[k]G` (`mult_ok`). The parts of a column are run one at a time: what each
does to the elements in the slots, whose elements `chk` tracks, and to the selection of the next entry (`item_ok`).
-/

-- separate module: the comb's proofs, which a change to the function's literal or its checks does not rebuild
@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.Fe58.AArch64.Comb

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Comb
open Spec.Weierstrass VG.Proof.Weierstrass
open VG.Proof.Weierstrass.AArch64.HambDigits (dec_w hW hW_v_lt hW_v_idx hW_v_neg)
open VG.Proof.P521.TreeCol
open VG.Proof.P521.TreeTerms (uV vV s0 s1 uv_sum uv_first)
open VG.Proof.Weierstrass.Terms (Half)

variable {b : Wide} {C : Curve}

/-! ## A column's parts -/

/-- The registers and words that the comb changes, once it has its digits. -/
abbrev muV : List VReg := .v28 :: .v31 :: itV
abbrev itW : Nat → Prop := fun j => j < 117 ∨ 135 ≤ j ∧ j < 243

/-- Between a column's parts, from the state `m₀`: the elements `E` in the slots `V`, `n` selections started and `e` entries
read in the last. -/
structure St (b : Wide) (C : Curve) (m₀ : M) (E : Nat → Fe C) (V : List Nat) (n e : Nat) (m : M) : Prop where
  cx : Cx b m
  sv : Sv E V m
  sl : Sl b m₀.w n e m
  e : m.e = m₀.e
  l1 : m.ln 1 = m₀.ln 1
  fr : Kv stepR muV itW m₀ m

/-- A slot that a part writes. -/
def okO (o : Nat) : Bool := okN o && (o < 12 || 15 ≤ o && o < 27)

/-- The slots with an element, the entries stored and those read of the next one, after a part that has what it needs. -/
def stI : List Nat × Nat × Nat → Item → Option (List Nat × Nat × Nat)
  | (V, i, e), .st s => if okS s && okO s.o && (rdS s).all V.contains then some (s.o :: V, i, e) else none
  | (V, i, e), .sel s => if okS s && okO s.o && (rdS s).all V.contains && (s.f.isSome && s.ad == .no && e + 9 ≤ 64) then some (s.o :: V, i, e + 9) else none
  | (V, i, e), .scan => if e + 9 ≤ 64 then some (V, i, e + 9) else none
  | (V, i, e), .pick => if e = 64 then some ((15 + 2 * (i % 4)) :: (16 + 2 * (i % 4)) :: V, i + 1, 1) else none
  | (V, i, e), .cp n o => if V.contains n && n != 14 && okO o then some (o :: V, i, e) else none

def stIs (s : List Nat × Nat × Nat) : List Item → Option (List Nat × Nat × Nat)
  | [] => some s
  | x :: xs => (stI s x).bind (stIs · xs)

/-- The parts have what they need, and leave elements in the slots `V'`, `i'` entries stored and one read. -/
def chk (V : List Nat) (i : Nat) (is : List Item) (V' : List Nat) (i' : Nat) : Bool :=
  match stIs (V, i, 1) is with
  | some s => V'.all s.1.contains && s.2 == (i', 1)
  | none => false

kernel_fn chk

theorem okO_w {o : Nat} (h : okO o = true) : o < 36 ∧ okN o = true ∧ (o != 14) = true ∧ ∀ j, 9 * o ≤ j ∧ j < 9 * o + 9 → itW j := by
  simp only [okO, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨by omega, h.1, bne_iff_ne.mpr (by omega), fun j hj => by show j < 117 ∨ 135 ≤ j ∧ j < 243; omega⟩

theorem sv_sub {p : Nat} [NeZero p] {E : Nat → Fin p} {V V' : List Nat} {m : M} (h : Sv E V m) (hs : ∀ n ∈ V', n ∈ V) : Sv E V' m :=
  ⟨fun n hn => h.ok n (hs n hn), fun n hn => h.lt n (hs n hn), fun n hn => h.el n (hs n hn)⟩

/-- An element put in a slot. -/
theorem sv_put {p : Nat} [NeZero p] {E : Nat → Fin p} {V : List Nat} {m m' : M} (h : Sv E V m) {o : Nat} {x : Fin p} (ho : okN o = true)
    (hx : ev p m' o = x) (hl : ∀ i < 9, m'.sl o i < 2 ^ 59) (hw : ∀ j, ¬ (9 * o ≤ j ∧ j < 9 * o + 9) → m'.w j = m.w j) : Sv (upd E o x) (o :: V) m' := by
  have old (n : Nat) (hn : n ≠ o) : ∀ i < 9, m'.w (9 * n + i) = m.w (9 * n + i) := fun i hi => hw _ (by omega)
  have lo : 2 ^ 59 ≤ lm o := by unfold lm; split <;> decide
  refine ⟨fun n hn => ?_, fun n hn i hi => ?_, fun n hn => ?_⟩
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact ho
    · exact h.ok n hn
  · by_cases e : n = o
    · subst e; exact Nat.lt_of_lt_of_le (hl i hi) lo
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg BitVec.toNat (old n e i hi))) (h.lt n ((List.mem_cons.mp hn).resolve_left e) i hi)
  · unfold upd
    by_cases e : n = o
    · subst e; rw [ite_eq_left rfl]; exact hx
    · rw [ite_eq_right e, ← h.el n ((List.mem_cons.mp hn).resolve_left e)]
      exact congrArg (Fin.ofNat p) (num_congr fun i hi => congrArg BitVec.toNat (old n e i hi))

theorem Sl.kv {W : Nat → BitVec 64} {n e : Nat} {m m' : M} (h : Sl b W n e m) (hv : m'.v = m.v) (he : m'.e = m.e) (hw : ∀ j, ¬ itW j → m'.w j = m.w j) : Sl b W n e m' :=
  ⟨by unfold M.ln; rw [hv]; exact h.c, fun j h1 h2 => (hw j (by omega)).trans (h.w j h1 h2), fun h1 => by rw [he]; exact (h.s h1).kv hv he⟩

/-- What a part leaves, `V'` being its slots. -/
abbrev Aft (b : Wide) (C : Curve) (m₀ : M) (E : Nat → Fe C) (V : List Nat) (n e : Nat) (m m' : M) : Prop :=
  St b C m₀ E V n e m' ∧ ∀ r, r ∉ itV → m'.v r = m.v r

theorem St.aft {m₀ m m' : M} {E E' : Nat → Fe C} {V V' : List Nat} {n n' e e' : Nat} (S : St b C m₀ E V n e m) (hV : Sv E' V' m')
    (I : Sl b m₀.w n' e' m') (he : m'.e = m.e) (hl : m'.ln 1 = m.ln 1) (k : Kv stepR itV itW m m') : Aft b C m₀ E' V' n' e' m m' :=
  ⟨⟨S.cx.kv k (by decide), hV, I, he.trans S.e, hl.trans S.l1, S.fr.trans k (fun _ h => h) (fun _ h => .tail _ (.tail _ h)) fun _ h => h⟩, k.v⟩

theorem item_ok (H : Crv C) {m₀ : M} (t : Tg b m₀.e) {d : Nat} (hd : d % 4 = 0) {ent : Nat → Fe C × Fe C}
    (hent : ∀ i, ent i = entV C m₀.e (tau m₀.e (i % 4)) (m₀.w (243 + (d + i)))) {V V' : List Nat} {i i' e e' : Nat} {E : Nat → Fe C} {m : M}
    (S : St b C m₀ E V (d + 1 + i) e m) {x : Item} (hx : stI (V, i, e) x = some (V', i', e')) (hi : d + 1 + i' ≤ 81) :
    (evI ent E i x).2 = i' ∧ T b (item x) m (Aft b C m₀ (evI ent E i x).1 V' (d + 1 + i') e' m) := by
  match x, hx with
  | .st s, hx =>
    simp only [stI, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl, rfl, rfl⟩ := hx
    refine ⟨rfl, T.mono (T.env' (step_ok H.z rfl S.cx.x0 S.sv h1 fun n hn => by simpa using List.all_eq_true.mp h3 n hn)) fun m' ⟨⟨q, k⟩, e⟩ => ?_⟩
    have w : ∀ j, wrS s.o j → itW j := fun j hj => by
      rcases hj with h | h | h
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact (okO_w h2).2.2.2 j h
    have k' := (k.kv itV).mono' (fun _ h => h) w
    exact S.aft q (S.sl.kv k.v e k'.w) e (by unfold M.ln; rw [k.v]) k'
  | .sel s, hx =>
    simp only [stI, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq, beq_iff_eq] at hx
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩, rfl, rfl, rfl⟩ := hx
    refine ⟨rfl, ?_⟩
    have w : ∀ j, wrS s.o j → itW j := fun j hj => by
      rcases hj with h | h | h
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact (okO_w h2).2.2.2 j h
    have h28 : s.o < 28 := by
      simp only [okO, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2; omega
    obtain ⟨o, a, f, ad⟩ := s
    match f, h4 with
    | some f, _ =>
      obtain rfl : ad = .no := h5
      refine T.mono (T.env' (stepS_ok H.z rfl h6 S.cx S.sv (S.sl.s (by omega)) h1 h28 fun n hn => by simpa using List.all_eq_true.mp h3 n hn)) fun m' ⟨⟨q, J, k⟩, e⟩ => ?_
      have k' : Kv stepR itV itW m m' := (k.mono (vs' := itV) fun _ h => .tail _ (.tail _ h)).mono' (fun _ h => h) w
      have v30 : m'.v .v30 = m.v .v30 := k.v _ (by decide)
      exact S.aft q ⟨by unfold M.ln; rw [v30]; exact S.sl.c, fun j a1 a2 => (k'.w _ (by omega)).trans (S.sl.w j a1 a2), fun _ => by rw [e]; exact J⟩ e (by unfold M.ln; rw [v30]) k'
  | .scan, hx =>
    simp only [stI, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨h6, rfl, rfl, rfl⟩ := hx
    refine ⟨rfl, T.mono (T.env' (scan_ok (S.sl.s (by omega)) h6)) fun m' ⟨⟨J, hw, k⟩, e⟩ => ?_⟩
    have k' : Kv stepR itV itW m m' := (k.mono (vs' := itV) fun _ h => .tail _ (.tail _ h)).mono' (by decide) fun _ h => absurd h id
    have v30 : m'.v .v30 = m.v .v30 := k.v _ (by decide)
    exact S.aft (S.sv.congr fun _ _ _ _ => by rw [hw]) ⟨by unfold M.ln; rw [v30]; exact S.sl.c, fun j a1 a2 => (k'.w _ (by omega)).trans (S.sl.w j a1 a2), fun _ => by rw [e]; exact J⟩ e
      (by unfold M.ln; rw [v30]) k'
  | .pick, hx =>
    simp only [stI, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
    refine ⟨rfl, T.mono (T.env' (pick_ok H S.cx (by rw [S.e]; exact t) (n := d + 1 + i) (by omega) S.sl)) fun m' ⟨⟨J, q, hl, k⟩, e⟩ => ?_⟩
    have hk : (d + 1 + i + 3) % 4 = i % 4 := by omega
    have q := q (by omega) rfl
    rw [hk] at q k
    have lt : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have he := hent i
    rw [← S.e, show 243 + (d + i) = 242 + (d + 1 + i) by omega] at he
    rw [← he] at q
    have k' : Kv stepR itV itW m m' := k.mono' (fun _ h => h) fun j hj => by show j < 117 ∨ 135 ≤ j ∧ j < 243; omega
    refine S.aft (n' := d + 1 + (i + 1)) ?_ J e hl k'
    show Sv (upd (upd E (15 + 2 * (i % 4)) (ent i).1) (16 + 2 * (i % 4)) (ent i).2) _ _
    have o1 : okN (15 + 2 * (i % 4)) = true := (by decide : ∀ k < 4, okN (15 + 2 * k) = true) _ lt
    have o2 : okN (16 + 2 * (i % 4)) = true := (by decide : ∀ k < 4, okN (16 + 2 * k) = true) _ lt
    generalize i % 4 = u at *
    have old (n : Nat) (h1 : n ≠ 15 + 2 * u) (h2 : n ≠ 16 + 2 * u) : ∀ j < 9, m'.w (9 * n + j) = m.w (9 * n + j) := fun j hj => k.w _ (by omega)
    have l1 : 2 ^ 59 ≤ lm (15 + 2 * u) ∧ 2 ^ 59 ≤ lm (16 + 2 * u) := by unfold lm; constructor <;> split <;> decide
    refine ⟨fun n hn => ?_, fun n hn j hj => ?_, fun n hn => ?_⟩
    · rcases List.mem_cons.mp hn with rfl | hn
      · exact o1
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact o2
        · exact S.sv.ok n hn
    · by_cases e1 : n = 15 + 2 * u
      · subst e1; exact Nat.lt_of_lt_of_le (q.1.2 j hj) l1.1
      · by_cases e2 : n = 16 + 2 * u
        · subst e2; exact Nat.lt_of_lt_of_le (q.2.2 j hj) l1.2
        · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg BitVec.toNat (old n e1 e2 j hj))) (S.sv.lt n ((List.mem_cons.mp ((List.mem_cons.mp hn).resolve_left e1)).resolve_left e2) j hj)
    · simp only [upd]
      by_cases e2 : n = 16 + 2 * u
      · subst e2; rw [ite_eq_left rfl]; exact q.2.1
      · by_cases e1 : n = 15 + 2 * u
        · subst e1; rw [ite_eq_right e2, ite_eq_left rfl]; exact q.1.1
        · rw [ite_eq_right e2, ite_eq_right e1, ← S.sv.el n ((List.mem_cons.mp ((List.mem_cons.mp hn).resolve_left e1)).resolve_left e2)]
          exact congrArg (Fin.ofNat C.p) (num_congr fun j hj => congrArg BitVec.toNat (old n e1 e2 j hj))
  | .cp n o, hx =>
    simp only [stI, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl, rfl, rfl⟩ := hx
    have hn : n ∈ V := by simpa using h1
    have n36 : n < 36 := by
      have := S.sv.ok n hn
      simp only [okN, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    obtain ⟨o36, oN, _, ow⟩ := okO_w h3
    refine ⟨rfl, T.mono (T.env' (cp_ok S.cx.x0 n36 o36)) fun m' ⟨⟨q, k⟩, e⟩ => ?_⟩
    have k' := (k.kv itV).mono' (rs' := stepR) (by decide) ow
    exact S.aft (sv_put S.sv oN (q.ev.trans (S.sv.el n hn)) (q.lt ((lm_ne h2) ▸ S.sv.lt n hn)) fun j hj => k.w j hj) (S.sl.kv k.v e k'.w) e (by unfold M.ln; rw [k.v]) k'

theorem stI_mono {s s' : List Nat × Nat × Nat} {x : Item} (h : stI s x = some s') : s.2.1 ≤ s'.2.1 := by
  obtain ⟨V, i, e⟩ := s
  cases x <;> simp only [stI, Option.ite_none_right_eq_some, Option.some.injEq] at h <;> obtain ⟨-, rfl⟩ := h <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

theorem stIs_mono : ∀ {xs : List Item} {s s' : List Nat × Nat × Nat}, stIs s xs = some s' → s.2.1 ≤ s'.2.1
  | [], _, _, h => Nat.le_of_eq (congrArg (·.2.1) (Option.some.inj h))
  | _ :: _, _, _, h => by
    obtain ⟨_, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Nat.le_trans (stI_mono h1) (stIs_mono h2)

theorem items_st (H : Crv C) {m₀ : M} (t : Tg b m₀.e) {d : Nat} (hd : d % 4 = 0) {ent : Nat → Fe C × Fe C}
    (hent : ∀ i, ent i = entV C m₀.e (tau m₀.e (i % 4)) (m₀.w (243 + (d + i)))) : ∀ (xs : List Item) {V V' : List Nat} {i i' e e' : Nat} {E : Nat → Fe C} {m : M},
    St b C m₀ E V (d + 1 + i) e m → stIs (V, i, e) xs = some (V', i', e') → d + 1 + i' ≤ 81 →
    T b (items xs) m (Aft b C m₀ (evIs ent E i xs).1 V' (d + 1 + i') e' m)
  | [], _, _, _, _, _, _, _, _, S, h, _ => by
    simp only [stIs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact T.nil ⟨S, fun _ _ => rfl⟩
  | x :: xs, V, V', i, i', e, e', E, m, S, h, hi => by
    obtain ⟨⟨V1, i1, e1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have le := stIs_mono h2
    obtain ⟨hs, one⟩ := item_ok H t hd hent S h1 (by have : i1 ≤ i' := le; omega)
    match xs, h2 with
    | [], h2 =>
      simp only [stIs, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact one
    | y :: ys, h2 =>
      refine T.seq (T.mono one fun m1 ⟨S1, v1⟩ => T.mono (items_st H t hd hent (y :: ys) S1 h2 hi) fun m2 ⟨S2, v2⟩ => ⟨?_, fun r hr => (v2 r hr).trans (v1 r hr)⟩)
      rw [evIs, hs]
      exact S2

theorem items_ok (H : Crv C) {m₀ : M} (t : Tg b m₀.e) {d : Nat} (hd : d % 4 = 0) {ent : Nat → Fe C × Fe C}
    (hent : ∀ i, ent i = entV C m₀.e (tau m₀.e (i % 4)) (m₀.w (243 + (d + i)))) (xs : List Item) {V V' : List Nat} {i i' : Nat} {E : Nat → Fe C} {m : M}
    (S : St b C m₀ E V (d + 1 + i) 1 m) (h : chk V i xs V' i' = true) (hi : d + 1 + i' ≤ 81) :
    T b (items xs) m (Aft b C m₀ (evIs ent E i xs).1 V' (d + 1 + i') 1 m) := by
  unfold chk at h
  split at h
  · rename_i s hs
    obtain ⟨V1, i1, e1⟩ := s
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    exact T.mono (items_st H t hd hent xs S hs hi) fun m' ⟨S', v⟩ => ⟨{ S' with sv := sv_sub S'.sv fun n hn => by simpa using List.all_eq_true.mp h1 n hn }, v⟩
  · exact absurd h (by decide)

/-! ## A column's entries -/

abbrev fillI : List Item := [.scan, .scan, .scan, .scan, .scan, .scan, .scan, .pick]

/-- The slots of the entries `T₀` to `T₃`. -/
abbrev Ts : List Nat := [15, 16, 17, 18, 19, 20, 21, 22]

/-- The entries `ent k` in their slots. -/
def Es {p : Nat} (E : Nat → Fin p) (ent : Nat → Fin p × Fin p) (n : Nat) : Prop := ∀ k < n, E (15 + 2 * k) = (ent k).1 ∧ E (16 + 2 * k) = (ent k).2

theorem v28_dec : ∀ i < 4, BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i ∧ (BitVec.ofNat 64 i = 0 ↔ i = 0) := by decide

theorem fill_ok (H : Crv C) {m₀ : M} (t : Tg b m₀.e) {d : Nat} (hd : d % 4 = 0) (hd' : d ≤ 76) {ent : Nat → Fe C × Fe C}
    (hent : ∀ i, ent i = entV C m₀.e (tau m₀.e (i % 4)) (m₀.w (243 + (d + i)))) {V : List Nat} {E : Nat → Fe C} {m : M} (S : St b C m₀ E V (d + 1) 1 m)
    (hc : ∀ x < 4, chk (V ++ Ts.take (2 * x)) x fillI (V ++ Ts.take (2 * (x + 1))) (x + 1) = true) :
    T b fill m fun m' => ∃ E', St b C m₀ E' (V ++ Ts) (d + 5) 1 m' ∧ Es E' ent 4 ∧ ∀ n < 15, E' n = E n := by
  refine T.callE fun m1 g1 v1 w1 e1 => ?_
  have k1 : Kv stepR muV itW m m1 := ⟨fun r hr => g1 r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide),
    fun _ _ => by rw [v1], fun _ _ => by rw [w1]⟩
  obtain ⟨m2, h2⟩ : ∃ m2, ((m1.setV .v31 (setLane (m1.v .v31) 64 0 (m1.g .x30))).set T0 4#64).setV .v28 (setLane (m1.v .v28) 64 0 4#64) = m2 := ⟨_, rfl⟩
  refine T.seq (T.cons (ins_ex (by decide)) (T.cons (m' := (m1.setV .v31 (setLane (m1.v .v31) 64 0 (m1.g .x30))).set T0 4#64) rfl (T.cons (m' := m2) ((ins_ex (by decide)).trans (by rw [← h2]; rfl)) (T.nil ?_))))
  have k2 : Kv [T0] [.v28, .v31] nW m1 m2 := by
    rw [← h2]
    refine ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ?_, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (M.vn _ _ hr.1).trans (M.vn _ _ hr.2)
  have c2 : (m2.v .v28).extractLsb' (64 * 0) 64 = 4#64 := by rw [← h2]; exact (ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)
  have r2 : (m2.v .v31).extractLsb' (64 * 0) 64 = m1.g .x30 := by
    rw [← h2]
    exact (ln29 (m1.v .v31) (m1.g .x30) (i := 0) (j := 0) (by decide) (by decide)).trans (ite_eq_left rfl)
  have e2 : m2.e = m.e := by rw [← h2]; exact e1
  clear h2
  have v30 : m2.v .v30 = m.v .v30 := (k2.v _ (by decide)).trans (by rw [v1])
  have k12 : Kv stepR muV itW m m2 := k1.trans k2 (by decide) (by decide) fun _ h => absurd h id
  have w2 (j : Nat) : m2.w j = m.w j := (k2.w _ id).trans (by rw [w1])
  have vv (r : VReg) (h1 : r ≠ .v28) (h2 : r ≠ .v31) : m2.v r = m.v r := (k2.v _ (by simp [h1, h2])).trans (by rw [v1])
  have S2 : St b C m₀ E (V ++ Ts.take (2 * 0)) (d + 1 + 0) 1 m2 := by
    refine ⟨S.cx.kv k12 (by decide), ?_, ⟨by unfold M.ln; rw [v30]; exact S.sl.c, fun j a1 a2 => (w2 j).trans (S.sl.w j a1 a2), fun h => ?_⟩, e2.trans S.e, by unfold M.ln; rw [v30]; exact S.l1,
      S.fr.trans k12 (fun _ h => h) (fun _ h => h) fun _ h => h⟩
    · rw [show V ++ Ts.take (2 * 0) = V from List.append_nil V]
      exact S.sv.congr fun _ _ _ _ => w2 _
    · obtain ⟨⟨a, c, o, q⟩, p, H⟩ := S.sl.s h
      rw [e2]
      exact ⟨⟨(vv _ (by decide) (by decide)).trans a, (vv _ (by decide) (by decide)).trans c, (vv _ (by decide) (by decide)).trans o,
        fun i hi => by rw [vv _ ((by decide : ∀ i < 9, Q i ≠ .v28) i hi) ((by decide : ∀ i < 9, Q i ≠ .v31) i hi), e2]; exact q i hi⟩, by rw [vv _ (by decide) (by decide)]; exact p, by rw [e2]; exact H⟩
  refine T.seq (T.loop (fun i m' => i ≤ 4 ∧ (m'.v .v28).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 i ∧ (m'.v .v31).extractLsb' (64 * 0) 64 = m1.g .x30 ∧
      ∃ E', St b C m₀ E' (V ++ Ts.take (2 * (4 - i))) (d + 1 + (4 - i)) 1 m' ∧ Es E' ent (4 - i) ∧ ∀ n < 15, E' n = E n)
    (n := 3) (fun i m3 ⟨hi, c3, r3, E3, S3, F3, G3⟩ => ?_) (fun m3 ⟨_, _, r3, E3, S3, F3, G3⟩ => ?_) ⟨by decide, c2, r2, E, S2, fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => rfl⟩)
  · have hx : 4 - (i + 1) < 4 := by omega
    have hx' : 4 - i = 4 - (i + 1) + 1 := by omega
    have hc := hc _ hx
    rw [hx']
    generalize 4 - (i + 1) = x at *
    refine T.seq (T.mono (items_ok H t hd hent fillI S3 hc (by omega)) fun m4 ⟨S4, v4⟩ => ?_)
    have c4 : (m4.v .v28).extractLsb' (64 * 0) 64 - 1#64 = BitVec.ofNat 64 i := by rw [v4 _ (by decide), c3]; exact (v28_dec i (by omega)).1
    obtain ⟨m5, h5⟩ : ∃ m5, (m4.set T0 ((m4.v .v28).extractLsb' (64 * 0) 64 - 1#64)).setV .v28 (setLane (m4.v .v28) 64 0 ((m4.v .v28).extractLsb' (64 * 0) 64 - 1#64)) = m5 := ⟨_, rfl⟩
    refine T.cons (m' := m4.set T0 ((m4.v .v28).extractLsb' (64 * 0) 64)) rfl (T.cons (m' := (m4.set T0 ((m4.v .v28).extractLsb' (64 * 0) 64)).set T0 ((m4.v .v28).extractLsb' (64 * 0) 64 - 1#64)) rfl
      (T.cons (m' := m5) ?_ (T.nil ?_)))
    · rw [← h5, ins_ex (by decide)]
      refine congrArg some ?_
      unfold M.setV M.set
      refine congr (congr (congr (congr (congrArg M.mk ?_) rfl) rfl) rfl) rfl
      funext r
      by_cases h : r = T0 <;> simp only [h, ite_true, ite_false]
    have k5 : Kv [T0] [.v28] nW m4 m5 := by
      rw [← h5]
      exact ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => M.vn _ _ fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
    have c5 : (m5.v .v28).extractLsb' (64 * 0) 64 = BitVec.ofNat 64 i := by rw [← h5]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)).trans c4
    have z5 : m5.g T0 = BitVec.ofNat 64 i := by rw [← h5]; exact c4
    have e5 : m5.e = m4.e := by rw [← h5]; rfl
    clear h5
    have vv (r : VReg) (h1 : r ≠ .v28) : m5.v r = m4.v r := k5.v _ (by simp [h1])
    refine ⟨⟨by omega, c5, ((congrArg (BitVec.extractLsb' (64 * 0) 64) (vv .v31 (by decide))).trans (congrArg _ (v4 _ (by decide)))).trans r3, (evIs ent E3 x fillI).1, ?_, fun k hk => ?_, fun n hn => ?_⟩, ?_⟩
    · refine ⟨S4.cx.kv k5 (by decide), S4.sv.congr fun _ _ _ _ => k5.w _ id, ⟨by unfold M.ln; rw [vv _ (by decide)]; exact S4.sl.c, fun j a1 a2 => (k5.w _ id).trans (S4.sl.w j a1 a2), fun h => ?_⟩,
        e5.trans S4.e, by unfold M.ln; rw [vv _ (by decide)]; exact S4.l1, S4.fr.trans k5 (by decide) (by decide) fun _ h => absurd h id⟩
      obtain ⟨⟨a, c, o, q⟩, p, H⟩ := S4.sl.s h
      rw [e5]
      exact ⟨⟨(vv _ (by decide)).trans a, (vv _ (by decide)).trans c, (vv _ (by decide)).trans o,
        fun i hi => by rw [vv _ ((by decide : ∀ i < 9, Q i ≠ .v28) i hi), e5]; exact q i hi⟩, by rw [vv _ (by decide)]; exact p, by rw [e5]; exact H⟩
    · simp only [evIs, evI, upd, Nat.mod_eq_of_lt hx]
      by_cases e : k = x
      · subst e
        exact ⟨(ite_eq_right (by omega)).trans (ite_eq_left rfl), ite_eq_left rfl⟩
      · have := F3 k (by omega)
        exact ⟨((ite_eq_right (by omega)).trans (ite_eq_right (by omega))).trans this.1, ((ite_eq_right (by omega)).trans (ite_eq_right (by omega))).trans this.2⟩
    · simp only [evIs, evI, upd]
      exact ((ite_eq_right (by omega)).trans (ite_eq_right (by omega))).trans (G3 n hn)
    · rw [z5]; exact (v28_dec i (by omega)).2
  · refine T.run (m' := m3.set .x30 ((m3.v .v31).extractLsb' (64 * 0) 64)) rfl ⟨r3, E3, ?_, F3, G3⟩
    exact ⟨⟨S3.cx.x0⟩, S3.sv.congr fun _ _ _ _ => rfl, S3.sl.kv rfl rfl fun _ _ => rfl, S3.e, S3.l1,
      S3.fr.trans ((kp_set m3 .x30 _).kv []) (by decide) (by simp) fun _ h => absurd h id⟩

/-! ## The points -/

/-- The digit `d`'s entry, for the state `m₀` that has the digits' words. -/
def entD (C : Curve) (m₀ : M) (d : Nat) : Fe C × Fe C := entV C m₀.e (tau m₀.e (d % 4)) (m₀.w (243 + d))

theorem entD_at (C : Curve) (m₀ : M) {d : Nat} (hd : d % 4 = 0) (i : Nat) : entD C m₀ (d + i) = entV C m₀.e (tau m₀.e (i % 4)) (m₀.w (243 + (d + i))) := by
  unfold entD
  rw [show (d + i) % 4 = i % 4 by omega]

/-- The comb's tables: halves of the coordinates of their points, multiples of `P`. -/
structure Tbs (b : Wide) (C : Curve) (P : Point C) (E : Env) : Prop extends Tg b E where
  pt : ∀ j < 4, ∀ e < 64, zmul (hVal 7 19 j e) P = .affine (2 * tw C E (tau E j) (144 * e)) (2 * tw C E (tau E j) (144 * e + 72))

/-- What the multiplication needs of the curve and of `P`, half its generator. -/
structure Hy (C : Curve) (P : Point C) : Prop where
  half : Half C P
  ord : mul C.n P = .infinity
  two : (2 : Fe C) ≠ 0
  col : ∀ k, 1 ≤ k → k < C.n → ∀ r < 19, P521.TreeTerms.Col P (k + c0) r
  c0 : c0 = (2 ^ 532 - 1 - C.n) / 2
  n : C.n ≤ 2 ^ 532

/-- The digits' words, for `B`. -/
def Dw (B : Nat) (m : M) : Prop := ∀ d < 76, m.w (243 + d) = BitVec.ofNat 64 (hW B 7 19 4 ord d)

theorem ord_eq : ∀ c < 4, ord.getD c 0 = c := by decide

theorem w_neg : ∀ v < 256, BitVec.ofNat 64 v >>> 7 = 0 ↔ v / 128 ≠ 1 := by decide +kernel

/-- The point of a digit's entry. -/
theorem ent_pt {P : Point C} {B : Nat} {m₀ : M} (t : Tbs b C P m₀.e) (D : Dw B m₀) {c x : Nat} (hc : c < 4) (hx : x < 19) :
    zmul (hDig B 7 19 c (18 - x)) P = .affine (2 * (entD C m₀ (4 * x + c)).1) (2 * (entD C m₀ (4 * x + c)).2) := by
  have hv : hW B 7 19 4 ord (4 * x + c) = hIdx B 7 19 c (18 - x) + 128 * (if hTop B 7 19 c (18 - x) then 0 else 1) := by
    unfold hW
    rw [show (4 * x + c) % 4 = c by omega, show (4 * x + c) / 4 = x by omega, ord_eq c hc]
  have h1 := hW_v_idx B 19 c (18 - x)
  have h2 := hW_v_neg B 19 c (18 - x)
  have h3 := hW_v_lt B 19 c (18 - x)
  have hi : hIdx B 7 19 c (18 - x) < 64 := hIdx_lt B 7 19 c (18 - x)
  unfold entD entV
  rw [D _ (by omega), hv, show (4 * x + c) % 4 = c by omega, hDig_eq (by decide)]
  generalize hIdx B 7 19 c (18 - x) + 128 * (if hTop B 7 19 c (18 - x) then 0 else 1) = v at *
  rw [(dec_w h3).2, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide))]
  have e := t.pt c hc _ hi
  cases ht : hTop B 7 19 c (18 - x)
  · rw [ite_eq_right (fun h => (w_neg v h3).1 h (h2.2 ht))]
    simp only [Bool.false_eq_true, ite_false, Int.neg_one_mul]
    rw [zmul_neg, e]
    simp only [negPt, Point.affine.injEq, true_and]
    grind
  · rw [ite_eq_left ((w_neg v h3).2 fun h => by rw [h2.1 h] at ht; exact absurd ht (by decide))]
    simp only [ite_true, Int.one_mul]
    exact e

/-! ## The loop -/

/-- After `t` columns, the next one's entries stored and the selection of the one after them started. -/
def LI (b : Wide) (C : Curve) (P : Point C) (V : Prop) (B : Nat) (m₀ : M) (t : Nat) (m : M) : Prop :=
  ∃ E, St b C m₀ E ([4, 5, 6, 7, 8] ++ Ts) (4 * t + 5) 1 m ∧ Es E (fun k => entD C m₀ (4 * t + k)) 4 ∧
    (V → Two3 C (two5 E) (zmul (uV B (19 - t)) P) (zmul (vV B (19 - t)) P))

theorem cn_end : ∀ i < 19, cn (4 * (19 - i) + 5) + 4#64 = 0 ↔ i = 0 := by decide +kernel

theorem chk_col : chk ([4, 5, 6, 7, 8] ++ Ts) 0 colI ([4, 5, 6, 7, 8] ++ Ts) 4 = true := by lit_decide
theorem chk_first : chk Ts 0 firstI [4, 5, 6, 7, 8] 0 = true := by lit_decide
theorem chk_last : chk ([4, 5, 6, 7, 8] ++ Ts) 0 lastI [7, 5, 9] 0 = true := by lit_decide
theorem chk_fill0 : ∀ x < 4, chk ([] ++ Ts.take (2 * x)) x fillI ([] ++ Ts.take (2 * (x + 1))) (x + 1) = true := by lit_decide
theorem chk_fill1 : ∀ x < 4, chk ([4, 5, 6, 7, 8] ++ Ts.take (2 * x)) x fillI ([4, 5, 6, 7, 8] ++ Ts.take (2 * (x + 1))) (x + 1) = true := by lit_decide

section
variable {P : Point C} {K : Nat} {m₀ : M}

theorem col_pts (hy : Hy C P) (h1 : 1 ≤ K) (h2 : K < C.n) (t : Tbs b C P m₀.e) (D : Dw (K + c0) m₀) {x : Nat} (hx : x < 19) {E : Nat → Fe C}
    (hE : Es E (fun k => entD C m₀ (4 * x + k)) 4) {S : Fe C × Fe C × Fe C × Fe C × Fe C}
    (hS : 1 ≤ x → Two3 C S (zmul (uV (K + c0) (19 - x)) P) (zmul (vV (K + c0) (19 - x)) P)) :
    Two3 C (if x = 0 then firstF (fun i => E (15 + 2 * i)) (fun i => E (16 + 2 * i)) else colF (fun i => E (15 + 2 * i)) (fun i => E (16 + 2 * i)) S)
      (zmul (uV (K + c0) (18 - x)) P) (zmul (vV (K + c0) (18 - x)) P) := by
  have hL := hy.half.law
  have hP := hy.half.onP
  have col := hy.col K h1 h2 (18 - x) (by omega)
  have hT : ∀ i < 4, zmul (hDig (K + c0) 7 19 i (18 - x)) P = .affine (2 * E (15 + 2 * i)) (2 * E (16 + 2 * i)) := fun i hi => by
    rw [(hE i hi).1, (hE i hi).2]; exact ent_pt t D hi hx
  have a0 : Spec.Weierstrass.add (zmul (hDig (K + c0) 7 19 0 (18 - x)) P) (zmul (hDig (K + c0) 7 19 1 (18 - x)) P) = zmul (s0 (K + c0) (18 - x)) P := hL.add_zmul hP _ _
  have a1 : Spec.Weierstrass.add (zmul (hDig (K + c0) 7 19 2 (18 - x)) P) (zmul (hDig (K + c0) 7 19 3 (18 - x)) P) = zmul (s1 (K + c0) (18 - x)) P := hL.add_zmul hP _ _
  by_cases h0 : x = 0
  · subst h0
    rw [ite_eq_left rfl]
    have F := firstF_ok (T := fun i => zmul (hDig (K + c0) 7 19 i 18) P) hL hy.two hT (fun _ _ => rfl) (fun _ _ => rfl) col.l01 col.l23
    have u := uv_first (K + c0)
    rw [show 18 - 0 = 18 from rfl, u.1, u.2, ← a0, ← a1]
    exact F
  · rw [ite_eq_right h0]
    have hS := hS (by omega)
    have pc := hy.col K h1 h2 (19 - x) (by omega)
    have e : 18 - x + 1 = 19 - x := by omega
    have R : Spec.Weierstrass.add (zmul (uV (K + c0) (19 - x)) P) (zmul (vV (K + c0) (19 - x)) P) = zmul (hHi (K + c0) 7 19 4 (18 - x + 1)) P := by
      rw [hL.add_zmul hP, uv_sum _ (by omega), e]
    have F := colF_ok (T := fun i => zmul (hDig (K + c0) 7 19 i (18 - x)) P) hL hy.two hS R a0 a1 hT (fun _ _ => rfl) (fun _ _ => rfl) col.l01 col.l23 pc.uv (col.ra (by omega)) (col.rb (by omega))
    rw [hL.add_zmul hP, hL.add_zmul hP] at F
    exact F

theorem body_ok (H : Crv C) {V : Prop} (hV : V → Hy C P ∧ 1 ≤ K ∧ K < C.n) (t : Tbs b C P m₀.e) (D : Dw (K + c0) m₀) {i : Nat} {m : M}
    (I : i + 1 ≤ 18 ∧ LI b C P V (K + c0) m₀ (19 - (i + 1)) m) :
    T b (.seq (items colI) (.block [.umov .x T0 .v30 0, .addImm .x T0 T0 4])) m fun m' => (i ≤ 18 ∧ LI b C P V (K + c0) m₀ (19 - i) m') ∧ (m'.g T0 = 0 ↔ i = 0) := by
  obtain ⟨hi, E, S, F, G⟩ := I
  have hx : 19 - i = 19 - (i + 1) + 1 := by omega
  have cz := cn_end i (by omega)
  rw [hx] at cz ⊢
  have hx1 : 1 ≤ 19 - (i + 1) := by omega
  have hx2 : 19 - (i + 1) < 19 := by omega
  generalize 19 - (i + 1) = x at *
  refine T.seq (T.mono (items_ok H t.toTg (d := 4 * x + 4) (by omega) (ent := fun k => entD C m₀ (4 * x + 4 + k)) (entD_at C m₀ (by omega)) colI (i := 0) S chk_col (by omega)) fun m1 ⟨S1, _⟩ => ?_)
  refine T.run (m' := (m1.set T0 (m1.ln 0)).set T0 (m1.ln 0 + 4#64)) rfl ⟨⟨by omega, _, ⟨⟨S1.cx.x0⟩, S1.sv.congr fun _ _ _ _ => rfl, S1.sl.kv rfl rfl fun _ _ => rfl, S1.e, S1.l1,
      S1.fr.trans (((kp_set2 m1 T0 (m1.ln 0) (m1.ln 0 + 4#64))).kv []) (by decide) (by simp) fun _ h => absurd h id⟩, fun k hk => ?_, fun v => ?_⟩, ?_⟩
  · exact col_ent _ _ k hk
  · obtain ⟨hy, h1, h2⟩ := hV v
    have R := col_pts hy h1 h2 t D hx2 F fun _ => G v
    rw [ite_eq_right (by omega), ← col_ev (fun k => entD C m₀ (4 * x + 4 + k))] at R
    rw [show 19 - (x + 1) = 18 - x by omega]
    exact R
  · show m1.ln 0 + 4#64 = 0 ↔ _
    rw [S1.sl.c]
    exact cz

end

abbrev muW : Nat → Prop := fun j => j < 320

/-- What the multiplication leaves: the result's projective coordinates. -/
structure Mu (C : Curve) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  r : ∃ X Y Z, Two C m' 22 X ∧ Two C m' 24 Y ∧ Two C m' 19 Z ∧ (1 ≤ K → K < C.n → Rep C X Y Z (mul K (G C)))
  fr : Kv stepR muV muW m m'

theorem wvl_lt (w : Nat → BitVec 64) : ∀ u k, VG.Proof.Weierstrass.AArch64.HambDigits.wvl w u k < 2 ^ (64 * k)
  | _, 0 => by simp [VG.Proof.Weierstrass.AArch64.HambDigits.wvl]
  | u, k + 1 => by
    have := wvl_lt w (u + 1) k
    have := (w u).isLt
    rw [VG.Proof.Weierstrass.AArch64.HambDigits.wvl, show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
    omega

theorem wvl_wnum (m : M) : VG.Proof.Weierstrass.AArch64.HambDigits.wvl m.w 162 9 = wnum (m.sl 18) := by
  simp only [VG.Proof.Weierstrass.AArch64.HambDigits.wvl, wnum, sumN, M.sl, M.l, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
  omega

/-- What is before the loop. -/
theorem init_ok (H : Crv C) {P : Point C} {V : Prop} {K : Nat} (hV : V → Hy C P ∧ 1 ≤ K ∧ K < C.n) {m : M} (cx : Cx b m)
    (D : Dw (K + c0) m) (t : Tbs b C P m.e) (l0 : m.ln 0 = cn 0) {Q : M → Prop} {c : Prog isa} (hQ : ∀ m', LI b C P V (K + c0) m 1 m' → T b c m' Q) :
    T b (.seq Comb.pick <| .seq fill <| .seq (items firstI) <| .seq fill c) m Q := by
  refine T.seq (T.mono (T.env' (pick_ok H cx t.toTg (W := m.w) (n := 0) (e := 0) (by decide) ⟨l0, fun _ _ _ => rfl, fun h => absurd h (by decide)⟩)) fun m1 ⟨⟨S1, _, l1, k1⟩, e1⟩ => ?_)
  have k1' : Kv stepR muV itW m m1 := (k1.mono (vs' := muV) fun _ h => .tail _ (.tail _ h)).mono' (fun _ h => h) fun j hj => by
    show j < 117 ∨ 135 ≤ j ∧ j < 243
    omega
  have T1 : St b C m (fun _ => 0) [] (0 + 1) 1 m1 := ⟨cx.kv k1 (by decide), ⟨by simp, by simp, by simp⟩, S1, e1, l1, k1'⟩
  refine T.seq (T.mono (fill_ok H t.toTg (d := 0) rfl (by decide) (ent := fun k => entD C m (0 + k)) (entD_at C m rfl) T1 chk_fill0) fun m2 ⟨E2, S2, F2, _⟩ => ?_)
  refine T.seq (T.mono (items_ok H t.toTg (d := 4) rfl (ent := fun k => entD C m (4 + k)) (entD_at C m rfl) firstI (i := 0) S2 chk_first (by decide)) fun m3 ⟨S3, _⟩ => ?_)
  refine T.seq (T.mono (fill_ok H t.toTg (d := 4) rfl (by decide) (ent := fun k => entD C m (4 + k)) (entD_at C m rfl) S3 chk_fill1) fun m4 ⟨E4, S4, F4, G4⟩ => hQ m4 ⟨E4, S4, F4, fun v => ?_⟩)
  obtain ⟨hy, h1, h2⟩ := hV v
  have R := col_pts hy h1 h2 t D (x := 0) (by decide) (E := E2) F2 (S := (0, 0, 0, 0, 0)) fun h => absurd h (by decide)
  rw [ite_eq_left rfl, ← first_ev (fun k => entD C m (4 + k))] at R
  rw [show two5 E4 = two5 (evIs (fun k => entD C m (4 + k)) E2 0 firstI).1 by
    unfold two5
    rw [G4 4 (by decide), G4 5 (by decide), G4 6 (by decide), G4 7 (by decide), G4 8 (by decide)]]
  exact R

theorem mult_ok (H : Crv C) {P : Point C} (hy : Hy C P) {m : M} (h0 : m.g .x0 = b.base) (t : Tbs b C P m.e) :
    T b Comb.mult m (Mu C (wnum (m.sl 18)) m) := by
  have hk := wvl_lt m.w 162 9
  refine T.seq (T.mono (T.env' (VG.Proof.Weierstrass.AArch64.HambDigits.prog_ok (b := b) (m := m) (n := 9) (kat := 1296) (c0 := c0) (DW := DW)
    (by decide) ⟨by decide⟩ (by decide) (by unfold VG.Proof.Weierstrass.AArch64.HambDigits.Fits; decide) h0 (by decide) (by decide) (Nat.le_trans (by decide) b.wide)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add hk (show c0 < 2 ^ 531 by unfold c0 NC NT NS; simp only [Nat.reduceMul, Nat.reducePow]; omega)) (by decide))
    (by decide) (Nat.lt_of_lt_of_le (show DW / 8 + NC * NS < 328 by decide) b.wide) (by decide) (by decide) (by decide) (by decide))) fun m1 ⟨⟨d1, z1, k1⟩, e1⟩ => ?_)
  rw [show 1296 / 8 = 162 from rfl, wvl_wnum] at d1
  have v0 : m1.ln 1 = m.ln 1 := congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k1.v _)
  generalize wnum (m.sl 18) = K at *
  refine T.seq (T.mono (T.env' (cnt_ok m1 (n := 77) (by decide))) fun m3 ⟨⟨n0, n1, k3⟩, e3⟩ => ?_)
  have c3 : Cx b m3 := ⟨(k3.g _ (by decide)).trans ((k1.g _ (by decide)).trans h0)⟩
  have em : m3.e = m.e := e3.trans e1
  have t3 : Tbs b C P m3.e := by rw [em]; exact t
  have D : Dw (K + c0) m3 := fun d hd => (k3.w _ id).trans (d1 d (by show d < 4 * 19; omega))
  have hV (v : 1 ≤ K ∧ K < C.n) : Hy C P ∧ 1 ≤ K ∧ K < C.n := ⟨hy, v⟩
  refine init_ok H hV c3 D t3 n0 fun m4 I4 => ?_
  refine T.seq (T.mono (T.loop (fun i m' => i ≤ 18 ∧ LI b C P (1 ≤ K ∧ K < C.n) (K + c0) m3 (19 - i) m') (n := 17) (fun i m' I => body_ok H hV t3 D I) (fun _ h => h) ⟨by decide, I4⟩) fun m5 ⟨_, E, S5, _, R5⟩ => ?_)
  refine T.seq (T.mono (items_ok H t3.toTg (d := 80) rfl (ent := fun k => entD C m3 (80 + k)) (entD_at C m3 rfl) lastI (i := 0) S5 chk_last (by decide)) fun m9 ⟨S9, _⟩ => ?_)
  have c9 := S9.cx
  have b9 (n : Nat) (hn : n ∈ [7, 5, 9]) : ∀ i < 9, m9.sl n i < 2 ^ 59 := fun i hi =>
    (lm_ne (bne_iff_ne.mpr ((by decide : ∀ n ∈ [7, 5, 9], n ≠ 14) n hn))) ▸ S9.sv.lt n hn i hi
  have e9 := S9.sv.el
  simp only [List.append_assoc]
  refine T.app (T.mono (words_ok c9.x0 (n := 7) (o := 22) (by decide) (by decide)) fun m10 ⟨s10, k10⟩ => ?_)
  have c10 := c9.kp k10 (by decide)
  refine T.app (T.mono (words_ok c10.x0 (n := 5) (o := 24) (by decide) (by decide)) fun m11 ⟨s11, k11⟩ => ?_)
  have c11 := c10.kp k11 (by decide)
  refine T.mono (words_ok c11.x0 (n := 9) (o := 19) (by decide) (by decide)) fun m12 ⟨s12, k12⟩ => ?_
  have t10 : Sm m10 5 m9 5 := k10.sm fun i hi => by omega
  have t11 : Sm m11 9 m9 9 := (k11.sm fun i hi => by omega).trans (k10.sm fun i hi => by omega)
  have x10 := words_ev H (b9 7 (by decide)) s10
  have x11 := words_ev H (t10.lt (b9 5 (by decide))) s11
  have x12 := words_ev H (t11.lt (b9 9 (by decide))) s12
  rw [show ev C.p m9 7 = _ from e9 7 (by decide)] at x10
  rw [t10.ev, show ev C.p m9 5 = _ from e9 5 (by decide)] at x11
  rw [t11.ev, show ev C.p m9 9 = _ from e9 9 (by decide)] at x12
  refine ⟨?_, ⟨_, _, _, (x10.sm (k11.sm fun i hi => by omega) (k11.sm fun i hi => by omega)).sm (k12.sm fun i hi => by omega) (k12.sm fun i hi => by omega),
    x11.sm (k12.sm fun i hi => by omega) (k12.sm fun i hi => by omega), x12, fun h1 h2 => ?_⟩, ?_⟩
  · have v5 : m12.v = m9.v := k12.v.trans (k11.v.trans k10.v)
    exact (congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun v5 _)).trans (S9.l1.trans (n1.trans v0))
  · have L := last_ev (fun k => entD C m3 (80 + k)) E
    have R := lastF_ok hy.half.law (R5 ⟨h1, h2⟩) (hy.col K h1 h2 0 (by decide)).uv
    rw [hy.half.law.add_zmul hy.half.onP, uv_sum _ (by decide), hHi_zero, hy.c0,
      hamb_final hy.half.law hy.half.onP hy.half.dbl hy.ord h2 hy.n (by decide) hy.half.odd] at R
    rw [← L] at R
    exact R
  · have f1 := ((k1.kv muV).mono' (rs' := stepR) (W' := muW) (by decide) fun j hj => by
      have e : DW / 8 + NC * NS = 319 := rfl
      have e' : DW / 8 = 243 := rfl
      omega).trans k3 (by decide) (by decide) fun _ h => absurd h id
    have f2 := f1.trans S9.fr (fun _ h => h) (fun _ h => h) (by omega)
    exact ((f2.trans (k10.kv []) (by decide) (by simp) (by omega)).trans (k11.kv []) (by decide) (by simp) (by omega)).trans (k12.kv []) (by decide) (by simp) (by omega)

end VG.Proof.Fe58.AArch64.Comb
