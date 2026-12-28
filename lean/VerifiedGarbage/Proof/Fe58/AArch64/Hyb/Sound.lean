module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Step
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The checker is right

`chk_ok`: code that `chk` accepts runs, from any state in which its layouts hold, to one in which the results' layouts hold,
and changes nothing but the words that it may write.
-/

-- separate module: layouts and the checker's theorem
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Proof.Fe58.AArch64

/-- The words of a layout are those of the limbs `y`, from 1 on. -/
def Lay (σ : Nat → Nat) (m : M) (s : Sp) (y : Nat → Int) : Prop := ∀ x ∈ s.k.ws, loc σ m (s.at_ + x.1) = match x.2 with
  | .w p => wd (p.ev y)
  | .l i => wd ((s.k.s.getD i .nil).ev y)
  | .h i => wd ((s.k.s.getD i .nil).ev y / 2 ^ 64)

/-- The words of `s` are of a value that is `v` mod the prime, by limbs within the bounds. -/
def Hs (σ : Nat → Nat) (m : M) (s : Sp) (v : Int) : Prop :=
  ∃ y : Nat → Int, y 0 = 1 ∧ (∀ i x, s.bd[i]? = some x → -(x.1 : Int) ≤ y (i + 1) ∧ y (i + 1) ≤ x.2) ∧ Lay σ m s y ∧ (Pr : Int) ∣ s.k.v.ev y - v

variable {b : Area} {σ : Nat → Nat} {ρ : Nat → Int} {cf : Cf}

/-! ## The names of the first elements -/

theorem base0 (s : Sp) (l : List Sp) : base (s :: l) 0 = 0 := rfl
theorem base1 (s : Sp) (l : List Sp) (i : Nat) : base (s :: l) (i + 1) = s.k.n + base l i := rfl

theorem names (v : Nat → Int) {m : M} : ∀ (pre : List Sp) (B : Nat) (_ : ∀ i s, pre[i]? = some s → Hs σ m s (v i)),
    ∃ ρ₀ : Nat → Int, ∀ i s, pre[i]? = some s → ∃ y : Nat → Int, y 0 = 1 ∧ (∀ i x, s.bd[i]? = some x → -(x.1 : Int) ≤ y (i + 1) ∧ y (i + 1) ≤ x.2) ∧
      Lay σ m s y ∧ (Pr : Int) ∣ s.k.v.ev y - v i ∧ ∀ j, 0 < j → j ≤ s.k.n → ρ₀ (B + base pre i + j) = y j
  | [], _, _ => ⟨fun _ => 0, fun _ _ h => by cases h⟩
  | s :: l, B, H => by
    obtain ⟨y, h1, h2, h3, h4⟩ := H 0 s rfl
    obtain ⟨ρ₁, k⟩ := names (fun i => v (i + 1)) l (B + s.k.n) fun i s hs => H (i + 1) s hs
    refine ⟨fun j => if j ≤ B + s.k.n then y (j - B) else ρ₁ j, fun i s' hs => ?_⟩
    match i with
    | 0 =>
      cases hs
      refine ⟨y, h1, h2, h3, h4, fun j h0 hj => ?_⟩
      rw [base0, Nat.add_zero]
      exact (ite_eq_left (show B + j ≤ B + s.k.n by omega_using [hj])).trans (congrArg y (by omega_using []))
    | i + 1 =>
      obtain ⟨y', a1, a2, a3, a4, a5⟩ := k i s' hs
      refine ⟨y', a1, a2, a3, a4, fun j h0 hj => ?_⟩
      have := a5 j h0 hj
      rw [base1, ← this, ← Nat.add_assoc]
      exact ite_eq_right (show ¬ B + s.k.n + base l i + j ≤ B + s.k.n by omega_using [h0])

theorem bds_ix : ∀ (l : List Sp) (k : Nat) (x : Nat × Nat), (∀ s ∈ l, s.bd.length = s.k.n) → (l.flatMap fun s => s.bd)[k]? = some x →
    ∃ i s j, l[i]? = some s ∧ s.bd[j]? = some x ∧ j < s.k.n ∧ k = base l i + j
  | [], _, _, _, h => by simp at h
  | s :: l, k, x, hl, h => by
    rw [List.flatMap_cons] at h
    have e := hl s (.head _)
    by_cases c : k < s.bd.length
    · rw [List.getElem?_append_left c] at h
      exact ⟨0, s, k, rfl, h, e ▸ c, by simp [base]⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt c)] at h
      obtain ⟨i, s', j, h1, h2, h3, h4⟩ := bds_ix l _ x (fun s hs => hl s (.tail _ hs)) h
      exact ⟨i + 1, s', j, h1, h2, h3, by simp only [base]; omega_using [h4, c, e]⟩

theorem base_len : ∀ (l : List Sp) (i : Nat) (s : Sp), (∀ s ∈ l, s.bd.length = s.k.n) → l[i]? = some s → base l i + s.k.n ≤ (l.flatMap fun s => s.bd).length
  | [], _, _, _, h => by simp at h
  | s :: l, 0, _, hl, h => by cases h; rw [List.flatMap_cons, List.length_append, hl _ (.head _)]; simp only [base]; omega_using []
  | s :: l, i + 1, s', hl, h => by
    have := base_len l i s' (fun s hs => hl s (.tail _ hs)) h
    rw [List.flatMap_cons, List.length_append, hl s (.head _)]; simp only [base]; omega_using [this]

/-! ## The checker's first state -/

theorem ptr_ok {m : M} : ∀ (ptr : List (Reg × Nat × Nat)), (∀ x ∈ ptr, m.g x.1 = b.base + BitVec.ofNat 64 (8 * σ x.2.1) + BitVec.ofNat 64 x.2.2) →
    Tb b σ ρ cf (ptr.foldr (fun (r, q, o) t => t.set 14 (rk r) (.p q o)) .e) m
  | [], _ => fun _ _ => trivial
  | (r, q, o) :: l, h => fun k hk => by
    have g := rk_ge r
    rw [List.foldr_cons, get_set _ _ _ _ _ (Nat.lt_of_le_of_lt (Nat.succ_le_succ g.2) (by decide))]
    by_cases e : k = rk r
    · rw [ite_eq_left e]
      have hr : rk r ≠ 4299 := by
        cases hk with
        | w h _ => omega_using [e, g, h]
        | v r' hi => have := vk_eq r'; omega_using [e, g, hi, this]
        | g r' hr => rw [← e]; exact hr
      rw [e, loc_g _ _ _ hr]
      exact h _ (.head _)
    · rw [ite_eq_right e]; exact ptr_ok l (fun x hx => h x (.tail _ hx)) k hk

/-- What `Sp.ok` says. -/
theorem spok {s : Sp} (h : s.ok = true) : s.bd.length = s.k.n ∧ s.k.v.lt (s.k.n + 1) = true ∧ (∀ p ∈ s.k.s, p.lt (s.k.n + 1) = true) ∧
    ∀ x ∈ s.k.ws, s.at_ + x.1 < 4300 ∧ match x.2 with | .w p => p.lt (s.k.n + 1) = true | .l i | .h i => i < s.k.s.length := by
  simp only [Sp.ok, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨Nat.eq_of_beq_eq_true h.1.1.1, h.1.1.2, h.1.2, fun x hx => ?_⟩
  have := h.2 x hx
  refine ⟨Nat.le_of_ble_eq_true this.1, ?_⟩
  have := this.2
  split at this <;> simp_all only
  · exact Nat.le_of_ble_eq_true this
  · exact Nat.le_of_ble_eq_true this

theorem addSp_ok {m : M} (H0 : Nm cf ρ []) {e : En} {B : Nat} {s : Sp} (hs : s.ok = true) (hB : B + (s.k.n + 1) ≤ 1024) {y : Nat → Int} (h0 : y 0 = 1)
    (hy : ∀ j, 0 < j → j ≤ s.k.n → ρ (j + B) = y j) (L : Lay σ m s y) (T : Tb b σ ρ cf e.t m) (F : FL ρ (addSp cf e B s).d) :
    Tb b σ ρ cf (addSp cf e B s).t m := by
  obtain ⟨_, _, h3, h4⟩ := spok hs
  have eu : ∀ p : P, p.lt (s.k.n + 1) = true → (p.up B).ev ρ = p.ev y :=
    ev_up (H0.z.trans h0.symm) (fun i a c => hy i a (Nat.le_of_lt_succ c)) hB (Nat.succ_pos _)
  have es : ∀ i, i < s.k.s.length → ((s.k.s.map (P.up B)).getD i .nil).ev ρ = (s.k.s.getD i .nil).ev y ∧
      ρ (e.n + i) = ((s.k.s.map (P.up B)).getD i .nil).ev ρ / 2 ^ 64 := fun i hi => by
    have g : (s.k.s.map (P.up B)).getD i .nil = (s.k.s.getD i .nil).up B := by simp [List.getD, hi]
    have g2 : s.k.s.getD i .nil ∈ s.k.s := by simp [List.getD, hi]
    refine ⟨by rw [g]; exact eu _ (h3 _ g2), ?_⟩
    refine F ⟨e.n + i, 64, _, .no⟩ ?_
    refine List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨((s.k.s.map (P.up B)).getD i .nil, i), ?_, rfl⟩))
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getD, hi]
  show Tb b σ ρ cf (s.k.ws.foldl (fun t (x : Nat × W) => t.set 14 (s.at_ + x.1) (x.2.v cf B e.n (s.k.s.map (P.up B)))) e.t) m
  have go : ∀ (l : List (Nat × W)) (t : Tr), (∀ x ∈ l, x ∈ s.k.ws) → Tb b σ ρ cf t m →
      Tb b σ ρ cf (l.foldl (fun t (x : Nat × W) => t.set 14 (s.at_ + x.1) (x.2.v cf B e.n (s.k.s.map (P.up B)))) t) m := by
    intro l
    induction l with
    | nil => intro t _ T; exact T
    | cons x l ih =>
      intro t hl T
      refine ih _ (fun x hx => hl x (.tail _ hx)) fun k hk => ?_
      obtain ⟨g1, g2⟩ := h4 x (hl x (.head _))
      have g3 := L x (hl x (.head _))
      rw [get_set _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.succ_lt_succ g1) (by decide))]
      by_cases c : k = s.at_ + x.1
      · rw [ite_eq_left c, c, g3]
        obtain ⟨k', w⟩ := x
        cases w with
        | w p => exact ⟨by rw [eu p g2], ivl_ok H0 _⟩
        | l i => exact ⟨by rw [(es i g2).1], (es i g2).2⟩
        | h i => exact ⟨by rw [(es i g2).2, (es i g2).1], (es i g2).2⟩
      · rw [ite_eq_right c]; exact T k hk
  exact go _ _ (fun _ h => h) T

theorem addSp_d (cf : Cf) (e : En) (B : Nat) (s : Sp) : (addSp cf e B s).f = e.f ∧ (addSp cf e B s).last = e.last ∧ (∀ d ∈ e.d, d ∈ (addSp cf e B s).d) ∧
    ((∀ d ∈ e.d, d.s = 64 ∧ d.i = .no) → ∀ d ∈ (addSp cf e B s).d, d.s = 64 ∧ d.i = .no) := by
  refine ⟨rfl, rfl, fun d hd => List.mem_append_right _ hd, fun h d hd => ?_⟩
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd); exact ⟨rfl, rfl⟩
  · exact h d hd

theorem addAll_d (cf : Cf) : ∀ (l : List Sp) (B : Nat) (e : En), (addAll cf B l e).f = e.f ∧ (addAll cf B l e).last = e.last ∧ (∀ d ∈ e.d, d ∈ (addAll cf B l e).d) ∧
    ((∀ d ∈ e.d, d.s = 64 ∧ d.i = .no) → ∀ d ∈ (addAll cf B l e).d, d.s = 64 ∧ d.i = .no)
  | [], _, _ => ⟨rfl, rfl, fun _ h => h, fun h => h⟩
  | s :: l, B, e => by
    obtain ⟨a1, a2, a3, a4⟩ := addSp_d cf e B s
    obtain ⟨b1, b2, b3, b4⟩ := addAll_d cf l (B + s.k.n) (addSp cf e B s)
    exact ⟨b1.trans a1, b2.trans a2, fun d hd => b3 d (a3 d hd), fun h => b4 (a4 h)⟩

theorem addAll_ok {m : M} (H0 : Nm cf ρ []) : ∀ (l : List Sp) (B : Nat) (e : En), (∀ s ∈ l, s.ok = true) → B + (l.flatMap fun s => s.bd).length + 1 ≤ 1024 →
    (∀ i s, l[i]? = some s → ∃ y : Nat → Int, y 0 = 1 ∧ Lay σ m s y ∧ ∀ j, 0 < j → j ≤ s.k.n → ρ (B + base l i + j) = y j) →
    Tb b σ ρ cf e.t m → FL ρ (addAll cf B l e).d → Tb b σ ρ cf (addAll cf B l e).t m
  | [], _, _, _, _, _, T, _ => T
  | s :: l, B, e, hs, hB, H, T, F => by
    have h1 := hs s (.head _)
    have h2 := (spok h1).1
    rw [List.flatMap_cons, List.length_append, h2] at hB
    obtain ⟨y, a1, a2, a3⟩ := H 0 s rfl
    refine addAll_ok H0 l (B + s.k.n) _ (fun s h => hs s (.tail _ h)) (by omega_using [hB]) (fun i s' h => ?_)
      (addSp_ok H0 h1 (by omega_using [hB]) a1 (fun j g1 g2 => by rw [← a3 j g1 g2, base0, Nat.add_zero, Nat.add_comm]) a2 T
        fun d hd => F d ((addAll_d cf l _ _).2.2.1 d hd)) F
    obtain ⟨y', b1, b2, b3⟩ := H (i + 1) s' h
    exact ⟨y', b1, b2, fun j g1 g2 => by rw [← b3 j g1 g2]; simp only [base, Nat.add_assoc]⟩

/-! ## The results -/

theorem dvd_tri {q x y z : Int} (h : q ∣ x - y) (k : q ∣ y - z) : q ∣ x - z := by
  have := Int.dvd_add h k
  rwa [show x - y + (y - z) = x - z by omega_using []] at this

theorem ev_modc {ρ τ : Nat → Int} {n : Nat} {q : Int} (h : ∀ i, i < n → q ∣ ρ i - τ i) : ∀ p : P, p.lt n = true → q ∣ p.ev ρ - p.ev τ
  | .nil, _ => by simp [P.ev]
  | .c k a b t, hp => by
    simp only [P.lt, Bool.and_eq_true] at hp
    obtain ⟨x, hx⟩ := h _ (Nat.le_of_ble_eq_true hp.1.1)
    obtain ⟨y, hy⟩ := h _ (Nat.le_of_ble_eq_true hp.1.2)
    obtain ⟨z, hz⟩ := ev_modc h t hp.2
    refine ⟨((a : Int) - b) * (x * ρ (k % 1024) + τ (k / 1024) * y) + z, ?_⟩
    simp only [P.ev]
    grind

theorem val_eq : ∀ (l : List Sp) (B i : Nat) (s : Sp), l[i]? = some s → val B l i = s.k.v.up (B + base l i)
  | [], _, _, _, h => by cases h
  | _ :: _, B, 0, _, h => by cases h; rfl
  | s :: l, B, i + 1, s', h => by
    show val (B + s.k.n) l i = _
    rw [val_eq l (B + s.k.n) i s' h]; simp only [base, Nat.add_assoc]

theorem dmB_ok {k : Nat} (h : dmB cf k = true) : Dom cf k := by
  unfold dmB at h
  cases c : Nat.blt k 4096 <;> rw [c] at h
  · have c : ¬ k < 4096 := fun g => by rw [show Nat.blt k 4096 = true from Nat.ble_eq_true_of_le g] at c; cases c
    have h : k < 4160 := Nat.le_of_ble_eq_true h
    have g : ∀ a, a < 32 → vk (VReg.ofNat a) = 4096 + 2 * a := by decide
    have := Dom.v (cf := cf) (VReg.ofNat ((k - 4096) / 2)) (i := k % 2) (Nat.mod_lt _ (by decide))
    rwa [g _ (by omega_using [c, h]), show 4096 + 2 * ((k - 4096) / 2) + k % 2 = k by omega_using [c]] at this
  · exact .w (Nat.le_of_ble_eq_true c) h

theorem out_ok {pre : List Sp} {e : En} {m : M} (R : Rel b σ ρ cf e m) {V : Nat → Int} (hV : ∀ i, i < pre.length + 1 → (Pr : Int) ∣ (val0 pre i).ev ρ - V i)
    {o : Out} (h : o.ok cf pre e = true) : Hs σ m o.s (o.e.ev V) := by
  unfold Out.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hz := R.nm.z
  have es : ∀ p : P, p.sq (o.lm pre e) = true → (subst (o.lm pre e) p).ev ρ = p.ev fun i => (o.lm pre e i).ev ρ :=
    ev_subst hz (ev_k hz 1) fun _ => rfl
  refine ⟨fun i => (o.lm pre e i).ev ρ, ev_k hz 1, fun i x hx => ?_, fun x hx => ?_, ?_⟩
  · split at h1
    · rename_i c n w hh
      simp only [Bool.and_eq_true, List.all_eq_true] at h1
      have g := h1.2 (x, i) (List.mem_zipIdx_iff_getElem?.mpr hx)
      have hc : 0 < c := Nat.le_of_ble_eq_true h1.1.1.1
      obtain ⟨g1, g2⟩ := g
      have d := R.t _ (dmB_ok g1)
      have el : (o.lm pre e (i + 1)) = match e.t.get (o.s.at_ + w i) with | .w p _ => (p.sub (.k n)).div c | _ => .nil := by
        simp only [Out.lm, hh]; cases e.t.get (o.s.at_ + w i) <;> rfl
      dsimp only
      rw [el]
      split at g2
      · rename_i p j hg
        rw [hg] at d
        simp only [hg]
        obtain ⟨g2, g3⟩ := Bool.and_eq_true .. ▸ g2
        have w := ((rng_ok R.nm d.2).add (show I.has (.i 0 n 0 n) (-(n : Int)) from ⟨by omega_using [], by omega_using []⟩)).within g3
        have v := ev_div ρ c _ g2
        rw [ev_sub, ev_k hz] at v
        have hc' : (0 : Int) < c := by omega_using [hc]
        rw [Int.natCast_mul, Int.natCast_mul] at w
        dsimp only at w
        generalize ((p.sub (.k n)).div c).ev ρ = z at v ⊢
        constructor
        · exact Int.le_of_mul_le_mul_right (by rw [v, Int.neg_mul]; omega_using [w]) hc'
        · exact Int.le_of_mul_le_mul_right (by rw [v]; omega_using [w]) hc'
      · cases g2
    · rename_i a c hh
      have g := List.all_eq_true.mp h1 (x, i) (List.mem_zipIdx_iff_getElem?.mpr hx)
      have el : (o.lm pre e (i + 1)) = .x (bif Nat.blt i 9 then base pre a + (i + 1) else base pre c + (i - 8)) := by simp only [Out.lm, hh]
      dsimp only at g ⊢
      rw [el, ev_x hz]
      split at g
      · rename_i y hy
        have g := Bool.and_eq_true .. ▸ g
        have g1 := Nat.le_of_ble_eq_true g.1
        have g2 := Nat.le_of_ble_eq_true g.2
        have := R.nm.b _ _ hy
        simp only [Int.natCast_one, Int.natCast_zero, Int.sub_zero, Int.one_mul]
        omega_using [g1, g2, this]
      · cases g
    · simp only [Bool.and_eq_true] at h1
      have := Nat.eq_of_beq_eq_true h1.2
      rw [List.eq_nil_of_length_eq_zero this] at hx
      simp at hx
  · have g := List.all_eq_true.mp h2 x hx
    obtain ⟨k, w⟩ := x
    simp only [Bool.and_eq_true] at g
    obtain ⟨g1, g2⟩ := g
    have d := R.t _ (dmB_ok g1)
    dsimp only at g2 ⊢
    split at g2
    · rename_i p j q hg
      rw [hg] at d
      have g2 := Bool.and_eq_true .. ▸ g2
      have z := ev_zero ρ _ _ g2.2
      rw [ev_sub, es q g2.1] at z
      rw [d.1]; exact wd_eq z
    · rename_i k' s i hg
      rw [hg] at d
      split at g2
      · rename_i q hq
        have g2 := Bool.and_eq_true .. ▸ g2
        have z := ev_null ρ _ g2.2
        rw [ev_sub, es q g2.1] at z
        simp only [List.getD, hq, Option.getD_some]
        rw [d.1]; exact congrArg wd (by omega_using [z])
      · cases g2
    · rename_i k' s i hg
      rw [hg] at d
      split at g2
      · rename_i q hq
        have g2 := Bool.and_eq_true .. ▸ g2
        have z := ev_null ρ _ g2.2
        rw [ev_sub, es q g2.1] at z
        simp only [List.getD, hq, Option.getD_some]
        rw [d.1, d.2]; exact congrArg (fun x => wd (x / 2 ^ 64)) (by omega_using [z])
      · cases g2
    · cases g2
  · have z := ev_zero ρ _ _ h6
    rw [ev_sub, ev_exp1 hz (fun d hd => (R.nm.d d hd).1), es _ h3, ev_subst hz (ev_k hz 1) (fun _ => rfl) _ h4] at z
    exact dvd_tri z (ev_modc hV _ h5)

/-! ## The checker -/

/-- What the results' values are polynomials of. -/
def vals (v : Nat → Int) : Nat → Int
  | 0 => 1
  | i + 1 => v i

theorem chk_ok {pre : List Sp} {ptr : List (Reg × Nat × Nat)} {rd wr : List (Nat × Nat)} {c : List Instr} {post : List Out} (h : chk pre ptr rd wr c post = true)
    (K : Pk b σ ⟨bdsOf pre, rd, wr⟩) {m : M} (hp : ∀ x ∈ ptr, m.g x.1 = b.base + BitVec.ofNat 64 (8 * σ x.2.1) + BitVec.ofNat 64 x.2.2)
    {v : Nat → Int} (H : ∀ i s, pre[i]? = some s → Hs σ m s (v i)) :
    ∃ m', run b c m = some m' ∧ Kf σ ⟨bdsOf pre, rd, wr⟩ m m' ∧ ∀ o ∈ post, Hs σ m' o.s (o.e.ev (vals v)) := by
  unfold chk at h
  dsimp only at h
  split at h
  · rename_i e hr
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ := h
    have h1 : (bdsOf pre).length ≤ 1024 := Nat.le_of_ble_eq_true h1
    have hl : (bdsOf pre).length = (pre.flatMap fun s => s.bd).length + 1 := rfl
    have hn : ∀ s ∈ pre, s.bd.length = s.k.n := fun s hs => (spok (h3 s hs)).1
    obtain ⟨ρ₀, n0⟩ := names v pre 0 H
    obtain ⟨ρ, r1, r2⟩ := env_ex (bdsOf pre).length (fun j => if j = 0 then 1 else ρ₀ j) _ _ h4
    have nm : ∀ i s, pre[i]? = some s → ∃ y : Nat → Int, y 0 = 1 ∧ (∀ i x, s.bd[i]? = some x → -(x.1 : Int) ≤ y (i + 1) ∧ y (i + 1) ≤ x.2) ∧
        Lay σ m s y ∧ (Pr : Int) ∣ s.k.v.ev y - v i ∧ ∀ j, 0 < j → j ≤ s.k.n → ρ (0 + base pre i + j) = y j := fun i s hs => by
      obtain ⟨y, a1, a2, a3, a4, a5⟩ := n0 i s hs
      refine ⟨y, a1, a2, a3, a4, fun j g1 g2 => ?_⟩
      have := base_len pre i s hn hs
      rw [r1 _ (by rw [hl]; omega_using [this, g2])]
      rw [ite_eq_right (show ¬ 0 + base pre i + j = 0 by omega_using [g1])]
      exact a5 j g1 g2
    have z : ρ 0 = 1 := by rw [r1 0 (by rw [hl]; exact Nat.succ_pos _)]; rfl
    have N : Nm ⟨bdsOf pre, rd, wr⟩ ρ [] := ⟨z, fun i x hx => by
      match i with
      | 0 => cases hx; rw [z]; exact ⟨by decide, by decide⟩
      | i + 1 =>
        obtain ⟨i', s, j, a1, a2, a3, a4⟩ := bds_ix pre i x hn hx
        obtain ⟨y, _, b2, _, _, b5⟩ := nm i' s a1
        have := b5 (j + 1) (Nat.succ_pos _) a3
        rw [show 0 + base pre i' + (j + 1) = i + 1 by omega_using [a4]] at this
        rw [this]; exact b2 j x a2, fun _ h => by cases h⟩
    obtain ⟨q1, q2⟩ := runC_ok K hr
    obtain ⟨d1, d2, _, d4⟩ := addAll_d ⟨bdsOf pre, rd, wr⟩ pre 0 ⟨ptr.foldr (fun (r, q, o) t => t.set 14 (rk r) (.p q o)) .e, .no, (bdsOf pre).length, none, []⟩
    have d4 := d4 fun _ h => by cases h
    have F := fun d hd => r2 d (q1 d hd)
    have R : Rel b σ ρ ⟨bdsOf pre, rd, wr⟩ (addAll ⟨bdsOf pre, rd, wr⟩ 0 pre ⟨ptr.foldr (fun (r, q, o) t => t.set 14 (rk r) (.p q o)) .e, .no, (bdsOf pre).length, none, []⟩) m := by
      refine ⟨⟨z, N.b, fun d hd => ⟨F d hd, by rw [(d4 d hd).2]; trivial, fun _ h => absurd (d4 d hd).1 h⟩⟩, ?_, by rw [d1]; trivial, fun k s h => by rw [d2] at h; cases h⟩
      refine addAll_ok N pre 0 _ h3 (by rw [hl] at h1; omega_using [h1]) (fun i s hs => ?_) (ptr_ok ptr hp) F
      obtain ⟨y, a1, _, a3, _, a5⟩ := nm i s hs
      exact ⟨y, a1, a3, a5⟩
    obtain ⟨m', c1, c2, c3⟩ := q2 ρ m r2 R
    refine ⟨m', c1, c3, fun o ho => out_ok c2 (fun i hi => ?_) (h5 o ho)⟩
    match i with
    | 0 => rw [show val0 pre 0 = .k 1 from rfl, ev_k z]; rw [show ((1 : Nat) : Int) - vals v 0 = 0 from rfl]; exact Int.dvd_zero _
    | i + 1 =>
      have hs := List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ hi)
      obtain ⟨y, a1, _, _, a4, a5⟩ := nm i _ hs
      have sk := spok (h3 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      have := base_len pre i _ hn hs
      rw [show val0 pre (i + 1) = val 0 pre i from rfl, val_eq _ _ _ _ hs,
        ev_up (z.trans a1.symm) (fun j g1 g2 => (congrArg ρ (Nat.add_comm _ _)).trans (a5 j g1 (Nat.le_of_lt_succ g2))) (by rw [hl] at h1; omega_using [h1, this]) (Nat.succ_pos _) _ sk.2.1]
      exact a4
  · cases h

end VG.Proof.Fe58.AArch64.Hyb
