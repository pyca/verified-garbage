module

public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Lanes
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The P-521 kernel's products

Untrusted: everything here is checked by Lean. A pass of `products` leaves, in lane `e` of the register of each of its
nine columns, the sum of its terms' products of operation `e + 1`, modulo `2⁶⁴`; `products` leaves the eighteen columns
in the registers `C k`.
-/
-- separate module: built in parallel with `Finish` and `Prep`, which `Rest` also imports.

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon VG.Proof.Fe58.AArch64

variable {b : Area}

/-- The words of a product's operands: `0` and `1`, or `2` and `3` for the `2` forms. -/
abbrev hp (hi : Bool) : Nat := if hi then 2 else 0

/-- Word `j` of a vector of limbs `2i` (words 0 and 1) and `2i + 1` (2 and 3) of the operands `A`. -/
def aw (A : Nat → Nat → Nat) (i j : Nat) : Nat := if j < 2 then A j (2 * i) else A (j - 2) (2 * i + 1)

/-- A term's product, of operation `e + 1`. -/
def tv (A B : Nat → Nat → Nat) (e : Nat) (t : Term) : Nat := t.c * A e t.p * B e t.q

/-- The sum of the terms of column `col`. -/
def csum (A B : Nat → Nat → Nat) (e : Nat) (ts : List Term) (col : Nat) : Nat :=
  ((ts.filter fun t => t.col == col).map (tv A B e)).sum

theorem csum_nil (A B : Nat → Nat → Nat) (e col : Nat) : csum A B e [] col = 0 := rfl

theorem csum_append (A B : Nat → Nat → Nat) (e : Nat) (ts us : List Term) (col : Nat) :
    csum A B e (ts ++ us) col = csum A B e ts col + csum A B e us col := by
  simp only [csum, List.filter_append, List.map_append, List.sum_append]

theorem csum_single (A B : Nat → Nat → Nat) (e : Nat) (t : Term) (col : Nat) :
    csum A B e [t] col = if t.col = col then tv A B e t else 0 := by
  by_cases h : t.col = col <;> simp [csum, h]

theorem csum_zero {A B : Nat → Nat → Nat} {e : Nat} {ts : List Term} {col : Nat} (h : ∀ t ∈ ts, t.col ≠ col) :
    csum A B e ts col = 0 := by
  simp only [csum]
  rw [List.filter_eq_nil_iff.mpr fun t ht => by simpa using h t ht]
  rfl

/-- The right operand `B`, in `v0`–`v17`: limb `q` in words `hp hi` and `hp hi + 1` of `rv hi q`. -/
def RightOk (B : Nat → Nat → Nat) (m : M) : Prop := ∀ q < 18, ∀ hi : Bool, ∀ e < 2, wv m (rv hi q) (hp hi + e) = B e q

theorem rv_lt : ∀ q < 18, rv true q < 18 ∧ rv false q < 18 := by decide

theorem rv_lt' {q : Nat} (hq : q < 18) (hi : Bool) : rv hi q < 18 := by
  cases hi
  · exact (rv_lt q hq).2
  · exact (rv_lt q hq).1

theorem RightOk.of {B : Nat → Nat → Nat} {m m' : M} (h : RightOk B m) (hv : ∀ r < 18, m'.v (V r) = m.v (V r)) : RightOk B m' :=
  fun q hq hi e he => by rw [wv, hv _ (rv_lt' hq hi)]; exact h q hq hi e he

/-- What a pass has done: the columns started (`seen`) hold the sums of the terms `done`. -/
structure MI (A B : Nat → Nat → Nat) (c₀ : Nat) (m₀ : M) (done : List Term) (seen : List Nat) (m : M) : Prop where
  acc : ∀ k < 9, c₀ + k ∈ seen → ∀ e < 2, lv m (18 + k) e = csum A B e done (c₀ + k) % 2 ^ 64
  seen : ∀ t ∈ done, t.col ∈ seen
  f : Fv (fun x => 18 ≤ x ∧ x ≤ 27) (fun _ => False) m₀ m

/-- A term of a group: of the left operand's vector `i`, `c` times, in the pass's columns. -/
abbrev InG (c₀ i c : Nat) (t : Term) : Prop := t.p / 2 = i ∧ t.c = c ∧ c₀ ≤ t.col ∧ t.col < c₀ + 9 ∧ t.p < 18 ∧ t.q < 18

theorem mac_eq (c₀ : Nat) (seen : List Nat) (l : Nat) (t : Term) :
    Neon.mac c₀ seen l t = vo (if decide (t.col ∈ seen) then .umlal (t.p % 2 == 1) (V (18 + (t.col - c₀))) (V l) (V (rv (t.p % 2 == 1) t.q))
      else .umull (t.p % 2 == 1) (V (18 + (t.col - c₀))) (V l) (V (rv (t.p % 2 == 1) t.q))) := by
  unfold Neon.mac
  by_cases h : t.col ∈ seen <;> simp [h]

theorem aw_hp (A : Nat → Nat → Nat) {t : Term} {i e : Nat} (hi : t.p / 2 = i) (he : e < 2) :
    aw A i (hp (t.p % 2 == 1) + e) = A e t.p := by
  unfold aw hp
  by_cases ho : t.p % 2 = 1
  · simp only [ho, beq_self_eq_true, ite_true, show ¬ 2 + e < 2 by omega, ite_false, show 2 + e - 2 = e by omega]
    congr 1; omega
  · simp only [show (t.p % 2 == 1) = false by simp [ho], Bool.false_eq_true, ite_false, Nat.zero_add, he, ite_true]
    congr 1; omega

/-- The terms of a group, the left operand's vector in `l`. -/
theorem macs_ok {A B : Nat → Nat → Nat} {c₀ i c l : Nat} {m₀ : M} (hl : l < 18 ∨ l = 27) :
    ∀ (g done : List Term) (seen : List Nat) (m : M), (∀ t ∈ g, InG c₀ i c t) →
      (∀ j < 4, wv m l j = c * aw A i j) → RightOk B m → MI A B c₀ m₀ done seen m →
      T b (.block (macs c₀ l seen g)) m fun m' =>
        MI A B c₀ m₀ (done ++ g) (cols seen g) m' ∧ (∀ r < 18, m'.v (V r) = m.v (V r)) ∧ m'.v (V 27) = m.v (V 27) := by
  intro g
  induction g with
  | nil => intro done seen m _ _ _ hi; exact T.nil ⟨by simpa [cols] using hi, fun _ _ => rfl, rfl⟩
  | cons t g ih =>
    intro done seen m hg hw hR hi
    obtain ⟨tp, tc, t0, t1, tp18, tq18⟩ := hg t List.mem_cons_self
    have hd : 18 + (t.col - c₀) < 27 := by omega
    have hl32 : l < 32 := by omega
    have hdl : l ≠ 18 + (t.col - c₀) := by omega
    have hrv := rv_lt' tq18 (t.p % 2 == 1)
    have hdr : rv (t.p % 2 == 1) t.q ≠ 18 + (t.col - c₀) := by omega
    simp only [macs]
    rw [mac_eq]
    refine T.ex (ex_umul m (decide (t.col ∈ seen)) (t.p % 2 == 1) (18 + (t.col - c₀)) l (rv (t.p % 2 == 1) t.q))
      fun z lz => ?_
    have keep : ∀ r < 32, r ≠ 18 + (t.col - c₀) → (m.setV (V (18 + (t.col - c₀))) z).v (V r) = m.v (V r) :=
      fun r hr h => v_setV_ne _ (by omega) hr h z
    have hw' : ∀ j < 4, wv (m.setV (V (18 + (t.col - c₀))) z) l j = c * aw A i j := fun j hj => by
      rw [wv, keep l hl32 hdl]; exact hw j hj
    have hR' : RightOk B (m.setV (V (18 + (t.col - c₀))) z) := hR.of fun r hr => keep r (by omega) (by omega)
    refine T.mono (ih (done ++ [t]) (t.col :: seen) _ (fun t' ht' => hg t' (List.mem_cons_of_mem _ ht')) hw' hR' ?_)
      fun m' ⟨i', v', v27⟩ => ⟨by simpa [cols] using i', fun r hr => (v' r hr).trans (keep r (by omega) (by omega)),
        v27.trans (keep 27 (by decide) (by omega))⟩
    refine ⟨fun k hk hks e he => ?_, fun t' ht' => ?_, ?_⟩
    · rw [csum_append, csum_single]
      by_cases hkk : 18 + k = 18 + (t.col - c₀)
      · have hkc : t.col = c₀ + k := by omega
        rw [show 18 + k = 18 + (t.col - c₀) from hkk, lv_self, lz e he, ite_eq_left_iff.mpr fun h => absurd hkc h]
        have prod : wv m l (hp (t.p % 2 == 1) + e) * wv m (rv (t.p % 2 == 1) t.q) (hp (t.p % 2 == 1) + e) = tv A B e t := by
          rw [hw _ (by unfold hp; split <;> omega), aw_hp A tp he, hR t.q tq18 _ e he, tv, tc]
        rw [prod]
        by_cases hs : t.col ∈ seen
        · simp only [hs, decide_true, ↓reduceIte]
          rw [show (18 + (t.col - c₀)) = 18 + k by omega, hi.acc k hk (hkc ▸ hs) e he, ← hkc,
            Nat.mod_add_mod]
        · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [csum_zero fun t' ht' e' => hs (by rw [hkc, ← e']; exact hi.seen t' ht'), Nat.zero_add]
      · rw [lv_ne _ (by omega) (by omega) hkk, ite_eq_right_iff.mpr fun h => absurd (by omega) hkk, Nat.add_zero]
        rcases List.mem_cons.mp hks with h | h
        · exact absurd (by omega) hkk
        · exact hi.acc k hk h e he
    · rcases List.mem_append.mp ht' with h | h
      · exact List.mem_cons_of_mem _ (hi.seen t' h)
      · rw [List.mem_singleton.mp h]; exact List.mem_cons_self
    · exact hi.f.trans (Fv.setV _ (by omega) (by omega) z) (fun _ h => h) fun _ h => h

/-- The left operand's vector `i`, `c` times, where `left` says: in register `i`, or at byte `off` of the area. -/
def LeftAt (b : Area) (A : Nat → Nat → Nat) (m : M) (left : Nat → Nat → Option Nat) (i c : Nat) : Prop :=
  match left i c with
  | none => i < 9 ∧ ∀ j < 4, wv m i j = c * aw A i j
  | some off => off % 16 = 0 ∧ off / 8 + 1 < b.n ∧ ∀ j < 4, (vword (vat m (off / 8)) j).toNat = c * aw A i j

/-- A group's terms. -/
abbrev grpT (ts : List Term) (i c : Nat) : List Term := ts.filter fun t => t.p / 2 == i && t.c == c

/-- What a pass needs of its terms. -/
abbrev TermOk (c₀ : Nat) (t : Term) : Prop := c₀ ≤ t.col ∧ t.col < c₀ + 9 ∧ t.p < 18 ∧ t.q < 18

theorem MI.w {A B : Nat → Nat → Nat} {c₀ : Nat} {m₀ m : M} {done : List Term} {seen : List Nat} (h : MI A B c₀ m₀ done seen m) :
    m.w = m₀.w := funext fun i => h.f.w i id

/-- A group: its left vector loaded if it is not in a register, then its terms. -/
theorem grp_ok {A B : Nat → Nat → Nat} {c₀ : Nat} {m₀ : M} (h0 : m₀.g .x0 = b.base) (hR : RightOk B m₀)
    {left : Nat → Nat → Option Nat} {ts : List Term} (hL : ∀ t ∈ ts, LeftAt b A m₀ left (t.p / 2) t.c)
    (hts : ∀ t ∈ ts, TermOk c₀ t) (i c : Nat) (done : List Term) (seen : List Nat) (m : M) (hi : MI A B c₀ m₀ done seen m) :
    T b (.block (grp left c₀ ts seen i c)) m fun m' => MI A B c₀ m₀ (done ++ grpT ts i c) (cols seen (grpT ts i c)) m' := by
  by_cases hg : grpT ts i c = []
  · have e : grp left c₀ ts seen i c = [] := by simp only [grp]; exact ite_eq_left hg
    rw [e, hg, List.append_nil]
    exact T.nil hi
  · have e : grp left c₀ ts seen i c = match left i c with
        | none => macs c₀ i seen (grpT ts i c)
        | some off => ldq 27 off :: macs c₀ 27 seen (grpT ts i c) := by simp only [grp]; exact ite_eq_right hg
    rw [e]
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hg
    have ⟨htm, htk⟩ := List.mem_filter.mp ht
    simp only [Bool.and_eq_true, beq_iff_eq] at htk
    have hLt := hL t htm
    rw [htk.1, htk.2] at hLt
    have hG : ∀ t' ∈ grpT ts i c, InG c₀ i c t' := fun t' ht' => by
      have ⟨htm', htk'⟩ := List.mem_filter.mp ht'
      simp only [Bool.and_eq_true, beq_iff_eq] at htk'
      exact ⟨htk'.1, htk'.2, hts t' htm'⟩
    have hv : ∀ r < 18, m.v (V r) = m₀.v (V r) := fun r hr => hi.f.v r (by omega) (by omega)
    have hR' : RightOk B m := hR.of hv
    unfold LeftAt at hLt
    cases hn : left i c with
    | none =>
      simp only [hn] at hLt ⊢
      exact T.mono (macs_ok (Or.inl (by omega)) _ done seen m hG (fun j hj => by rw [wv, hv i (by omega)]; exact hLt.2 j hj) hR' hi)
        fun m' h => h.1
    | some off =>
      simp only [hn] at hLt ⊢
      refine T.cons (ex_ldq (by rw [hi.f.g]; exact h0) 27 (o := off) (w := off / 8) (by omega) (by omega) hLt.2.1) ?_
      have k27 : ∀ r < 32, r ≠ 27 → (m.setV (V 27) (vat m (off / 8))).v (V r) = m.v (V r) := fun r hr h => v_setV_ne _ (by decide) hr h _
      refine T.mono (macs_ok (Or.inr rfl) _ done seen _ hG (fun j hj => ?_) (hR'.of fun r hr => k27 r (by omega) (by omega)) ?_)
        fun m' h => h.1
      · rw [wv, v_setV_self, hi.w]; exact hLt.2.2 j hj
      · exact ⟨fun k hk hks e he => by rw [lv_ne _ (by decide) (by omega) (by omega)]; exact hi.acc k hk hks e he, hi.seen,
          hi.f.trans (Fv.setV _ (by decide) (by decide) _) (fun _ h => h) fun _ h => h⟩

/-- The terms of the groups `ks`, in order. -/
abbrev flat (ts : List Term) (ks : List (Nat × Nat)) : List Term := ks.flatMap fun ic => grpT ts ic.1 ic.2

theorem grps_ok {A B : Nat → Nat → Nat} {c₀ : Nat} {m₀ : M} (h0 : m₀.g .x0 = b.base) (hR : RightOk B m₀)
    {left : Nat → Nat → Option Nat} {ts : List Term} (hL : ∀ t ∈ ts, LeftAt b A m₀ left (t.p / 2) t.c)
    (hts : ∀ t ∈ ts, TermOk c₀ t) :
    ∀ (ks : List (Nat × Nat)) (done : List Term) (seen : List Nat) (m : M), MI A B c₀ m₀ done seen m →
      T b (.block (grps left c₀ ts seen ks)) m fun m' => ∃ seen', MI A B c₀ m₀ (done ++ flat ts ks) seen' m' := by
  intro ks
  induction ks with
  | nil => intro done seen m hi; exact T.nil ⟨seen, by simpa using hi⟩
  | cons ic ks ih =>
    intro done seen m hi
    obtain ⟨i, c⟩ := ic
    simp only [grps]
    refine T.app (T.mono (grp_ok h0 hR hL hts i c done seen m hi) fun m' hi' => ?_)
    refine T.mono (ih _ _ m' hi') fun m'' ⟨seen', h⟩ => ⟨seen', ?_⟩
    simpa [List.append_assoc] using h

/-! ## The groups are the terms, in another order -/

theorem sum_map_add {α : Type} (f g : α → Nat) : ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_map_add f g l]; omega

theorem sum_one {k : Nat × Nat} {v : Nat} : ∀ {ks : List (Nat × Nat)}, ks.Nodup → k ∈ ks →
    (ks.map fun ic => if (k.1 == ic.1 && k.2 == ic.2) = true then v else 0).sum = v := by
  have zero : ∀ ks : List (Nat × Nat), k ∉ ks → (ks.map fun ic => if (k.1 == ic.1 && k.2 == ic.2) = true then v else 0).sum = 0 := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons ic ks ih =>
      intro h
      have hne : k ≠ ic := fun e => h (e ▸ List.mem_cons_self)
      have hc : (k.1 == ic.1 && k.2 == ic.2) = false := by
        cases k; cases ic; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hne ⊢
        by_contra hc; simp only [not_or, Decidable.not_not] at hc; exact hne (by rw [hc.1, hc.2])
      simp only [List.map_cons, List.sum_cons, hc, Bool.false_eq_true, ite_false, Nat.zero_add]
      exact ih fun h' => h (List.mem_cons_of_mem _ h')
  intro ks
  induction ks with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons ic ks ih =>
    intro hn h
    have ⟨hic, hnd⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.sum_cons]
    by_cases he : k = ic
    · subst he
      simp only [beq_self_eq_true, Bool.and_self, ite_true]
      rw [zero ks hic, Nat.add_zero]
    · have hc : (k.1 == ic.1 && k.2 == ic.2) = false := by
        cases k; cases ic; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        by_contra hc; simp only [not_or, Decidable.not_not] at hc; exact he (by rw [hc.1, hc.2])
      simp only [hc, Bool.false_eq_true, ite_false, Nat.zero_add]
      exact ih hnd ((List.mem_cons.mp h).resolve_left he)

theorem sum_flat (f : Term → Nat) {ks : List (Nat × Nat)} (hk : ks.Nodup) :
    ∀ ts : List Term, (∀ t ∈ ts, (t.p / 2, t.c) ∈ ks) → ((flat ts ks).map f).sum = (ts.map f).sum := by
  have split : ∀ (ts : List Term) (ks : List (Nat × Nat)),
      ((flat ts ks).map f).sum = (ks.map fun ic => ((grpT ts ic.1 ic.2).map f).sum).sum := by
    intro ts ks
    induction ks with
    | nil => rfl
    | cons ic ks ih => simp only [flat, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
  intro ts
  induction ts with
  | nil =>
    intro _; rw [split]
    clear split hk
    induction ks <;> simp_all
  | cons t ts ih =>
    intro h
    rw [split]
    have e : ∀ ic : Nat × Nat, ((grpT (t :: ts) ic.1 ic.2).map f).sum =
        (if ((t.p / 2, t.c).1 == ic.1 && (t.p / 2, t.c).2 == ic.2) = true then f t else 0) + ((grpT ts ic.1 ic.2).map f).sum := by
      intro ic
      simp only [grpT, List.filter_cons]
      split <;> simp
    simp only [e]
    rw [sum_map_add, sum_one hk (h t List.mem_cons_self), ← split, ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')]
    simp

theorem csum_eq (A B : Nat → Nat → Nat) (e : Nat) (ts : List Term) (col : Nat) :
    csum A B e ts col = (ts.map fun t => if t.col = col then tv A B e t else 0).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [show t :: ts = [t] ++ ts from rfl, csum_append, csum_single, ih]
    simp

theorem mem_flat {ts : List Term} {ks : List (Nat × Nat)} {t : Term} (ht : t ∈ ts) (hk : (t.p / 2, t.c) ∈ ks) : t ∈ flat ts ks := by
  simp only [flat, List.mem_flatMap]
  exact ⟨_, hk, List.mem_filter.mpr ⟨ht, by simp⟩⟩

theorem keys_nodup : keys.Nodup := by decide

/-- The pass's terms. -/
abbrev passT (ts : List Term) (c₀ : Nat) : List Term := ts.filter fun t => c₀ ≤ t.col && t.col < c₀ + 9

theorem csum_passT (A B : Nat → Nat → Nat) (e : Nat) (ts : List Term) {c₀ k : Nat} (hk : k < 9) :
    csum A B e (passT ts c₀) (c₀ + k) = csum A B e ts (c₀ + k) := by
  simp only [csum, passT, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro t _
  by_cases h : t.col = c₀ + k
  · simp [h]; omega
  · simp [h]

/-- A pass: columns `c₀` to `c₀ + 8` in `v18`–`v26`. -/
theorem pass_ok {A B : Nat → Nat → Nat} {c₀ : Nat} {m : M} (h0 : m.g .x0 = b.base) (hR : RightOk B m)
    {left : Nat → Nat → Option Nat} {ts : List Term}
    (hL : ∀ t ∈ ts, c₀ ≤ t.col → t.col < c₀ + 9 → LeftAt b A m left (t.p / 2) t.c)
    (hts : ∀ t ∈ ts, t.p < 18 ∧ t.q < 18 ∧ (t.p / 2, t.c) ∈ keys) (hcov : ∀ k < 9, ∃ t ∈ ts, t.col = c₀ + k) :
    T b (.block (pass left ts c₀)) m fun m' =>
      (∀ k < 9, ∀ e < 2, lv m' (18 + k) e = csum A B e ts (c₀ + k) % 2 ^ 64) ∧
        Fv (fun x => 18 ≤ x ∧ x ≤ 27) (fun _ => False) m m' := by
  have hL' : ∀ t ∈ passT ts c₀, LeftAt b A m left (t.p / 2) t.c := fun t ht => by
    have ⟨htm, hc⟩ := List.mem_filter.mp ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hL t htm hc.1 hc.2
  have hts' : ∀ t ∈ passT ts c₀, TermOk c₀ t := fun t ht => by
    have ⟨htm, hc⟩ := List.mem_filter.mp ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, hc.2, (hts t htm).1, (hts t htm).2.1⟩
  refine T.mono (grps_ok h0 hR hL' hts' keys [] [] m ⟨fun k _ h => absurd h List.not_mem_nil, fun t h => absurd h List.not_mem_nil,
    Fv.refl _ _ _⟩) fun m' ⟨seen', hi⟩ => ⟨fun k hk e he => ?_, hi.f⟩
  obtain ⟨t, ht, htc⟩ := hcov k hk
  have htp : t ∈ passT ts c₀ := List.mem_filter.mpr ⟨ht, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  have hs : c₀ + k ∈ seen' := htc ▸ hi.seen t (by rw [List.nil_append]; exact mem_flat htp (hts t ht).2.2)
  rw [hi.acc k hk hs e he, List.nil_append, csum_eq, sum_flat _ keys_nodup _ fun t ht => (hts t (List.mem_filter.mp ht).1).2.2,
    ← csum_eq, csum_passT A B e ts hk]

theorem C_lt {k : Nat} (hk : k < 18) : C k < 27 := by unfold C; split <;> omega

/-- Both passes: column `k` in register `C k`. -/
theorem products_ok {A B : Nat → Nat → Nat} {m : M} (h0 : m.g .x0 = b.base) (hn : SC / 8 + 18 ≤ b.n) (hR : RightOk B m)
    {left : Nat → Nat → Option Nat} {ts : List Term} (hL : ∀ t ∈ ts, LeftAt b A m left (t.p / 2) t.c)
    (hdis : ∀ t ∈ ts, ∀ off, left (t.p / 2) t.c = some off → off + 16 ≤ SC)
    (hts : ∀ t ∈ ts, t.p < 18 ∧ t.q < 18 ∧ (t.p / 2, t.c) ∈ keys) (hcov : ∀ k < 18, ∃ t ∈ ts, t.col = k) :
    T b (.block (products left ts)) m fun m' =>
      (∀ k < 18, ∀ e < 2, lv m' (C k) e = csum A B e ts k % 2 ^ 64) ∧
        Fv (fun x => x < 9 ∨ 18 ≤ x ∧ x ≤ 27) (fun i => SC / 8 ≤ i ∧ i < SC / 8 + 18) m m' := by
  simp only [products]
  refine T.app (T.app (T.app (T.mono (pass_ok (c₀ := 0) h0 hR (fun t ht _ _ => hL t ht) hts fun k hk => by rw [Nat.zero_add]; exact hcov k (by omega))
    fun m1 ⟨l1, f1⟩ => ?_)))
  -- the first pass's columns to `SC`
  let I (u : Nat) (m' : M) : Prop :=
    (∀ j < u, vat m' (SC / 8 + 2 * j) = m1.v (V (18 + j))) ∧ Fv (fun _ => False) (fun i => SC / 8 ≤ i ∧ i < SC / 8 + 2 * u) m1 m'
  have hst := T.rangeMap (b := b) (I := I) (m := m1) (code := fun k => stq (18 + k) (SC + 16 * k)) 9 ⟨fun _ h => absurd h (by omega),
      Fv.refl _ _ _⟩ fun u hu m2 ⟨s2, f2⟩ => by
    refine T.cons (ex_stq (by rw [f2.g, f1.g]; exact h0) (18 + u) (o := SC + 16 * u) (w := SC / 8 + 2 * u) (by unfold SC SL; omega)
      (by unfold SC SL; omega) (by omega)) (T.nil ⟨fun j hj => ?_, ?_⟩)
    · by_cases hju : j = u
      · subst hju; rw [vat_stq, f2.v _ (by omega) id]
      · simp only [vat, put_w]
        rw [ite_eq_right_iff.mpr fun h => absurd h (by omega), ite_eq_right_iff.mpr fun h => absurd h (by omega),
          ite_eq_right_iff.mpr fun h => absurd h (by omega), ite_eq_right_iff.mpr fun h => absurd h (by omega)]
        exact s2 j (by omega)
    · refine (f2.mono (fun _ h => h) fun i h => ⟨h.1, by omega⟩).trans
        (W' := fun i => i = SC / 8 + 2 * u ∨ i = SC / 8 + 2 * u + 1) ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun i hi => ?_⟩
        (fun _ h => h) fun i h => by omega
      simp only [put_w]
      rw [ite_eq_right_iff.mpr fun h => absurd (.inr h) hi, ite_eq_right_iff.mpr fun h => absurd (.inl h) hi]
  refine T.mono hst fun m2 ⟨s2, f2⟩ => ?_
  have v2 : ∀ r < 18, m2.v (V r) = m.v (V r) := fun r hr => (f2.v r (by omega) id).trans (f1.v r (by omega) (by omega))
  have w2 : ∀ i, i < SC / 8 → m2.w i = m.w i := fun i hi => (f2.w i (by omega)).trans (f1.w i id)
  have hL2 : ∀ t ∈ ts, LeftAt b A m2 left (t.p / 2) t.c := fun t ht => by
    have h := hL t ht
    have hd := hdis t ht
    unfold LeftAt at h ⊢
    cases hn : left (t.p / 2) t.c with
    | none =>
      simp only [hn] at h ⊢
      exact ⟨h.1, fun j hj => by rw [wv, v2 _ (by omega)]; exact h.2 j hj⟩
    | some off =>
      simp only [hn] at h ⊢
      have := hd off hn
      refine ⟨h.1, h.2.1, fun j hj => ?_⟩
      rw [vat, w2 _ (by omega), w2 _ (by omega)]
      exact h.2.2 j hj
  refine T.mono (pass_ok (c₀ := 9) (by rw [f2.g, f1.g]; exact h0) (hR.of v2) (fun t ht _ _ => hL2 t ht) hts
    fun k hk => hcov (9 + k) (by omega)) fun m3 ⟨l3, f3⟩ => ?_
  -- the first pass's columns back, into `v0`–`v8`
  let J (u : Nat) (m' : M) : Prop := (∀ j < u, m'.v (V j) = m1.v (V (18 + j))) ∧ Fv (fun x => x < 9) (fun _ => False) m3 m'
  refine T.mono (T.rangeMap (b := b) (I := J) (m := m3) (code := fun k => ldq k (SC + 16 * k)) 9 ⟨fun _ h => absurd h (by omega),
      Fv.refl _ _ _⟩ fun u hu m4 ⟨s4, f4⟩ => by
    refine T.cons (ex_ldq (by rw [f4.g, f3.g, f2.g, f1.g]; exact h0) u (o := SC + 16 * u) (w := SC / 8 + 2 * u)
      (by unfold SC SL; omega) (by unfold SC SL; omega) (by omega)) (T.nil ⟨fun j hj => ?_, ?_⟩)
    · by_cases hju : j = u
      · subst hju
        rw [v_setV_self, ← s2 j hu]
        simp only [vat, f4.w _ id, f3.w _ id]
      · rw [v_setV_ne _ (by omega) (by omega) hju]; exact s4 j (by omega)
    · exact f4.trans (Fv.setV (P := fun x => x < 9) _ (d := u) (by omega) hu _) (fun _ h => h) fun _ h => h) fun m4 ⟨s4, f4⟩ => ⟨fun k hk e he => ?_, ?_⟩
  · unfold C
    split
    · show (vdword (m4.v (V k)) e).toNat = _
      rw [s4 k (by omega)]
      exact (l1 k (by omega) e he).trans (by rw [Nat.zero_add])
    · rw [show 9 + k = 18 + (k - 9) by omega, lv_eq (f4.v _ (by omega) (by omega)), l3 (k - 9) (by omega) e he,
        show 9 + (k - 9) = k by omega]
  · exact (((f1.mono (P' := fun x => x < 9 ∨ 18 ≤ x ∧ x ≤ 27) (fun _ h => .inr h) fun _ h => h.elim).trans f2
      (fun _ h => h.elim) fun i h => by omega).trans f3 (fun _ h => .inr h) fun _ h => h.elim).trans f4
      (fun _ h => .inl h) fun _ h => h.elim

end VG.Proof.Fe58.AArch64.Neon
