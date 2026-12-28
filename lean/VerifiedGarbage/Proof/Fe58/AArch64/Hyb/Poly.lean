module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Check
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The checker's polynomials and bounds, in the integers

`P.ev ρ p` is `p`'s value where the name `i` stands for `ρ i`.
-/

-- separate module: arithmetic only, without the machine
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

/-- A polynomial's value. -/
def P.ev (ρ : Nat → Int) : P → Int
  | .nil => 0
  | .c k a b t => ((a : Int) - b) * ρ (k / 1024) * ρ (k % 1024) + t.ev ρ

theorem ev_cons (ρ : Nat → Int) (k a b : Nat) (t : P) : (P.cons k a b t).ev ρ = ((a : Int) - b) * ρ (k / 1024) * ρ (k % 1024) + t.ev ρ := by
  unfold P.cons
  cases h : Nat.beq a b
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]; simp only [Bool.cond_true]; grind

theorem ev_addGo (ρ : Nat → Int) {f : P → P} {t : P} (hf : ∀ q, (f q).ev ρ = t.ev ρ + q.ev ρ) (k a b : Nat) :
    ∀ q, (P.addGo f k a b t q).ev ρ = ((a : Int) - b) * ρ (k / 1024) * ρ (k % 1024) + t.ev ρ + q.ev ρ
  | .nil => by simp only [P.addGo, P.ev]; grind
  | .c k' a' b' t' => by
    unfold P.addGo
    cases h : Nat.blt k k'
    · cases h' : Nat.beq k k'
      · simp only [Bool.cond_false, P.ev, ev_addGo ρ hf k a b t']; grind
      · rw [Nat.eq_of_beq_eq_true h']; simp only [Bool.cond_false, Bool.cond_true, ev_cons, hf, P.ev, Int.natCast_add]; grind
    · simp only [Bool.cond_true, P.ev, hf]; grind

@[simp] theorem ev_add (ρ : Nat → Int) : ∀ p q : P, (p.add q).ev ρ = p.ev ρ + q.ev ρ
  | .nil, q => by simp only [P.add, P.ev]; grind
  | .c k a b t, q => by simp only [P.add, P.ev]; exact ev_addGo ρ (ev_add ρ t) k a b q

@[simp] theorem ev_scl (ρ : Nat → Int) (m n : Nat) : ∀ p : P, (p.scl m n).ev ρ = ((m : Int) - n) * p.ev ρ
  | .nil => by simp only [P.scl, P.ev]; grind
  | .c k a b t => by simp only [P.scl, ev_cons, ev_scl ρ m n t, P.ev, Int.natCast_add, Int.natCast_mul]; grind

@[simp] theorem ev_sub (ρ : Nat → Int) (p q : P) : (p.sub q).ev ρ = p.ev ρ - q.ev ρ := by
  simp only [P.sub, ev_add, ev_scl]; grind

theorem mk2_ev (ρ : Nat → Int) {i j : Nat} (hi : i < 1024) (hj : j < 1024) : ρ (mk2 i j / 1024) * ρ (mk2 i j % 1024) = ρ i * ρ j := by
  unfold mk2
  cases Nat.ble i j
  · rw [Bool.cond_false, show (1024 * i + j) / 1024 = i by omega_using [hj], show (1024 * i + j) % 1024 = j by omega_using [hj]]
  · rw [Bool.cond_true, show (1024 * j + i) / 1024 = j by omega_using [hi], show (1024 * j + i) % 1024 = i by omega_using [hi]]; grind

theorem lin_c {k a b : Nat} {t : P} (h : (P.c k a b t).lin = true) : k % 1024 = 0 ∧ k / 1024 < 1024 ∧ t.lin = true := by
  simp only [P.lin, Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1.1
  have h2 : k < 1048576 := Nat.le_of_ble_eq_true h.1.2
  exact ⟨h1, by omega_using [h2], h.2⟩

theorem ev_mulT {ρ : Nat → Int} (h0 : ρ 0 = 1) {i : Nat} (hi : i < 1024) (a b : Nat) :
    ∀ q : P, q.lin = true → (q.mulT i a b).ev ρ = ((a : Int) - b) * ρ i * q.ev ρ
  | .nil, _ => by simp only [P.mulT, P.ev]; grind
  | .c k a' b' t, h => by
    obtain ⟨h1, h2, h3⟩ := lin_c h
    have e := mk2_ev ρ hi h2
    simp only [P.mulT, ev_cons, ev_mulT h0 hi a b t h3, P.ev, h1, h0, Int.natCast_add, Int.natCast_mul]
    grind

theorem ev_mul {ρ : Nat → Int} (h0 : ρ 0 = 1) (q : P) (hq : q.lin = true) : ∀ p : P, p.lin = true → (P.mul q p).ev ρ = p.ev ρ * q.ev ρ
  | .nil, _ => by simp only [P.mul, P.ev]; grind
  | .c k a b t, h => by
    obtain ⟨h1, h2, h3⟩ := lin_c h
    simp only [P.mul, ev_add, ev_mulT h0 h2 a b q hq, ev_mul h0 q hq t h3, P.ev, h1, h0]
    grind

theorem ev_beq (ρ : Nat → Int) : ∀ p q : P, p.beq q = true → p.ev ρ = q.ev ρ
  | .nil, .nil, _ => rfl
  | .nil, .c .., h => nomatch h
  | .c .., .nil, h => nomatch h
  | .c k a b t, .c k' a' b' t', h => by
    simp only [P.beq, Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1.1
    have h2 := Nat.eq_of_beq_eq_true h.1.2
    have h3 : (a : Int) - b = a' - b' := by omega_using [h2]
    simp only [P.ev, h1, h3, ev_beq ρ t t' h.2]

theorem ev_null (ρ : Nat → Int) : ∀ p : P, p.null = true → p.ev ρ = 0
  | .nil, _ => rfl
  | .c .., h => nomatch h

theorem dvd_of_mod {m a b : Nat} (h : a % m = b % m) : (m : Int) ∣ (a : Int) - b := by
  have := Int.emod_emod_of_dvd (a : Int) (Int.dvd_refl (m : Int))
  exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast h))

theorem ev_zero (ρ : Nat → Int) (m : Nat) : ∀ p : P, p.zero m = true → (m : Int) ∣ p.ev ρ
  | .nil, _ => Int.dvd_zero _
  | .c k a b t, h => by
    simp only [P.zero, Bool.and_eq_true] at h
    have h1 := dvd_of_mod (Nat.eq_of_beq_eq_true h.1)
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h1)) (ev_zero ρ m t h.2)

theorem ev_div (ρ : Nat → Int) (m : Nat) : ∀ p : P, p.dvd m = true → (p.div m).ev ρ * m = p.ev ρ
  | .nil, _ => by simp only [P.div, P.ev]; grind
  | .c k a b t, h => by
    simp only [P.dvd, Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1
    have ih := ev_div ρ m t h.2
    unfold P.div
    cases hb : Nat.ble b a
    · have hb' : a ≤ b := by
        have : ¬ b ≤ a := fun c => by rw [Nat.ble_eq_true_of_le c] at hb; cases hb
        omega_using [this]
      have e : (b - a) / m * m = b - a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1.symm))
      have e' : (((b - a) / m : Nat) : Int) * m = b - a := by rw [← Int.natCast_mul, e]; omega_using [hb']
      simp only [Bool.cond_false, ev_cons, P.ev, ← ih]; grind
    · have hb' := Nat.le_of_ble_eq_true hb
      have e : (a - b) / m * m = a - b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1))
      have e' : (((a - b) / m : Nat) : Int) * m = a - b := by rw [← Int.natCast_mul, e]; omega_using [hb']
      simp only [Bool.cond_true, ev_cons, P.ev, ← ih]; grind

theorem ev_congr {ρ σ : Nat → Int} {n : Nat} (h : ∀ i, i < n → ρ i = σ i) : ∀ p : P, p.lt n = true → p.ev ρ = p.ev σ
  | .nil, _ => rfl
  | .c k a b t, hp => by
    simp only [P.lt, Bool.and_eq_true] at hp
    simp only [P.ev, h _ (Nat.le_of_ble_eq_true hp.1.1), h _ (Nat.le_of_ble_eq_true hp.1.2), ev_congr h t hp.2]

/-- Names moved up. -/
theorem ev_up {ρ x : Nat → Int} {n B : Nat} (h0 : ρ 0 = x 0) (h : ∀ i, 0 < i → i < n → ρ (i + B) = x i) (hB : B + n ≤ 1024) (hn : 0 < n) :
    ∀ p : P, p.lt n = true → (p.up B).ev ρ = p.ev x
  | .nil, _ => rfl
  | .c k a b t, hp => by
    simp only [P.lt, Bool.and_eq_true] at hp
    have h1 : k / 1024 < n := Nat.le_of_ble_eq_true hp.1.1
    have h2 : k % 1024 < n := Nat.le_of_ble_eq_true hp.1.2
    have u : ∀ i, i < n → ρ (Hyb.up B i) = x i ∧ Hyb.up B i < 1024 := fun i hi => by
      unfold Hyb.up
      cases hz : Nat.beq i 0
      · have : i ≠ 0 := Nat.ne_of_beq_eq_false hz
        exact ⟨h i (by omega_using [this]) hi, by rw [Bool.cond_false]; omega_using [hi, hB]⟩
      · rw [Nat.eq_of_beq_eq_true hz]; exact ⟨h0, Nat.zero_lt_succ _⟩
    obtain ⟨e1, _⟩ := u _ h1
    obtain ⟨e2, l2⟩ := u _ h2
    simp only [P.up, P.ev, ev_up h0 h hB hn t hp.2]
    rw [show (1024 * Hyb.up B (k / 1024) + Hyb.up B (k % 1024)) / 1024 = Hyb.up B (k / 1024) by omega_using [l2],
      show (1024 * Hyb.up B (k / 1024) + Hyb.up B (k % 1024)) % 1024 = Hyb.up B (k % 1024) by omega_using [l2], e1, e2]

theorem ev_subst {ρ x : Nat → Int} (h0 : ρ 0 = 1) (hx : x 0 = 1) {f : Nat → P} (h : ∀ i, (f i).ev ρ = x i) :
    ∀ p : P, p.sq f = true → (subst f p).ev ρ = p.ev x
  | .nil, _ => rfl
  | .c k a b t, hp => by
    simp only [P.sq, Bool.and_eq_true] at hp
    simp only [subst, ev_add, P.ev, ev_subst h0 hx h t hp.2]
    cases hz : Nat.beq (k % 1024) 0
    · simp only [hz, Bool.false_or, Bool.and_eq_true] at hp
      simp only [Bool.cond_false, ev_scl, ev_mul h0 _ hp.1.1 _ hp.1.2, h]; grind
    · simp only [Bool.cond_true, ev_scl, h, Nat.eq_of_beq_eq_true hz, hx]; grind

/-! ## Bounds -/

/-- `x` is within bounds. -/
def I.has : I → Int → Prop
  | .no, _ => True
  | .i a b c d, x => (a : Int) - b ≤ x ∧ x ≤ (c : Int) - d

theorem I.has.add : ∀ {i j : I} {x y : Int}, i.has x → j.has y → (i.add j).has (x + y)
  | .no, _, _, _, _, _ | .i .., .no, _, _, _, _ => trivial
  | .i .., .i .., _, _, h, k => by simp only [I.has, I.add] at *; omega_using [h, k]
theorem I.has.neg : ∀ {i : I} {x : Int}, i.has x → i.neg.has (-x)
  | .no, _, _ => trivial
  | .i .., _, h => by simp only [I.has, I.neg] at *; omega_using [h]
theorem I.has.scl (n : Nat) : ∀ {i : I} {x : Int}, i.has x → (i.scl n).has ((n : Int) * x)
  | .no, _, _ => trivial
  | .i a b c d, x, h => by
    simp only [I.has, I.scl, Int.natCast_mul] at *
    have h1 := Int.mul_le_mul_of_nonneg_left h.1 (Int.natCast_nonneg n)
    have h2 := Int.mul_le_mul_of_nonneg_left h.2 (Int.natCast_nonneg n)
    constructor <;> grind
theorem I.has.word : ∀ {i : I} {x : Int}, i.has x → i.word = true → 0 ≤ x ∧ x < 2 ^ 64
  | .no, _, _, h => nomatch h
  | .i .., _, h, k => by
    simp only [I.has, I.word, Bool.and_eq_true] at *
    have k1 := Nat.le_of_ble_eq_true k.1
    have k2 := Nat.le_of_ble_eq_true k.2
    omega_using [h, k1, k2]
theorem I.has.sword : ∀ {i : I} {x : Int}, i.has x → i.sword = true → -2 ^ 63 ≤ x ∧ x < 2 ^ 63
  | .no, _, _, h => nomatch h
  | .i .., _, h, k => by
    simp only [I.has, I.sword, Bool.and_eq_true] at *
    have k1 := Nat.le_of_ble_eq_true k.1
    have k2 := Nat.le_of_ble_eq_true k.2
    omega_using [h, k1, k2]
theorem I.has.within {lo hi : Nat} : ∀ {i : I} {x : Int}, i.has x → i.within lo hi = true → -(lo : Int) ≤ x ∧ x ≤ hi
  | .no, _, _, h => nomatch h
  | .i .., _, h, k => by
    simp only [I.has, I.within, Bool.and_eq_true] at *
    have k1 := Nat.le_of_ble_eq_true k.1
    have k2 := Nat.le_of_ble_eq_true k.2
    omega_using [h, k1, k2]
theorem I.has.div {m : Nat} (hm : 0 < m) : ∀ {i : I} {x : Int}, i.has x → i.word = true → (i.div m).has (x / m)
  | .no, _, _, h => nomatch h
  | .i a b c d, x, h, k => by
    have hw := h.word k
    simp only [I.has, I.word, I.div, Bool.and_eq_true] at *
    have k1 := Nat.le_of_ble_eq_true k.1
    have hm' : (0 : Int) < m := by omega_using [hm]
    have e1 : ((a - b : Nat) : Int) = a - b := by omega_using [k1]
    have e2 : ((c - d : Nat) : Int) = c - d := by omega_using [h, hw]
    have g1 := Int.ediv_le_ediv hm' h.1
    have g2 := Int.ediv_le_ediv hm' h.2
    rw [Int.natCast_ediv, Int.natCast_ediv, e1, e2]
    omega_using [g1, g2]

/-- What `d` says. -/
def D.Ok (ρ : Nat → Int) (d : D) : Prop := ρ d.k = d.p.ev ρ / 2 ^ d.s ∧ d.i.has (ρ d.k) ∧ (d.s ≠ 0 → d.s ≠ 64 → 0 ≤ d.p.ev ρ ∧ d.p.ev ρ < 2 ^ 64)

/-- The names stand for integers within their bounds. -/
structure Nm (cf : Cf) (ρ : Nat → Int) (l : List D) : Prop where
  z : ρ 0 = 1
  b : ∀ i x, cf.bd[i]? = some x → -(x.1 : Int) ≤ ρ i ∧ ρ i ≤ x.2
  d : ∀ d ∈ l, d.Ok ρ

theorem find_some {k : Nat} : ∀ {l : List D} {d : D}, find k l = some d → d ∈ l ∧ d.k = k
  | [], _, h => nomatch h
  | d' :: l, d, h => by
    unfold find at h
    cases hb : Nat.beq d'.k k <;> rw [hb] at h
    · obtain ⟨h1, h2⟩ := find_some h; exact ⟨.tail _ h1, h2⟩
    · cases h; exact ⟨.head _, Nat.eq_of_beq_eq_true hb⟩

theorem bdOf_ok {cf : Cf} {ρ : Nat → Int} {l : List D} (H : Nm cf ρ l) {i u v : Nat} (h : bdOf cf l i = some (u, v)) : -(u : Int) ≤ ρ i ∧ ρ i ≤ v := by
  unfold bdOf at h
  cases hb : Nat.blt i cf.bd.length <;> rw [hb] at h
  · simp only [Bool.cond_false] at h
    split at h
    · rename_i k s p a b c d hf
      obtain ⟨h1, h2⟩ := find_some hf
      have h3 := (H.d _ h1).2.1
      cases hc : Nat.ble b a <;> rw [hc] at h
      · cases h
      · cases h
        have := Nat.le_of_ble_eq_true hc
        dsimp only at h2 h3
        simp only [I.has, h2] at h3
        omega_using [this, h3]
    · cases h
  · exact H.b i _ h

theorem mul_nn {x y : Int} {v w : Nat} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ v) (k : y ≤ w) : 0 ≤ x * y ∧ x * y ≤ (v * w : Nat) := by
  rw [Int.natCast_mul]
  exact ⟨Int.mul_nonneg hx hy, Int.mul_le_mul h k hy (Int.natCast_nonneg v)⟩

theorem mul_bd {x y : Int} {u v u' v' : Nat} (h : -(u : Int) ≤ x ∧ x ≤ v) (h' : -(u' : Int) ≤ y ∧ y ≤ v') :
    -((u * v' + v * u' : Nat) : Int) ≤ x * y ∧ x * y ≤ (v * v' + u * u' : Nat) := by
  rcases Int.le_total 0 x with hx | hx <;> rcases Int.le_total 0 y with hy | hy
  · have := mul_nn hx hy h.2 h'.2; omega_using [this]
  · have := mul_nn (y := -y) hx (by omega_using [hy]) h.2 (w := u') (by omega_using [h']); rw [Int.mul_neg] at this; omega_using [this]
  · have := mul_nn (x := -x) (by omega_using [hx]) hy (v := u) (by omega_using [h]) h'.2; rw [Int.neg_mul] at this; omega_using [this]
  · have := mul_nn (x := -x) (y := -y) (by omega_using [hx]) (by omega_using [hy]) (v := u) (w := u') (by omega_using [h]) (by omega_using [h'])
    rw [Int.neg_mul_neg] at this; omega_using [this]

theorem ivl_ok {cf : Cf} {ρ : Nat → Int} {l : List D} (H : Nm cf ρ l) : ∀ p : P, (p.ivl cf l).has (p.ev ρ)
  | .nil => ⟨Int.le_refl _, Int.le_refl _⟩
  | .c k a b t => by
    have ih := ivl_ok H t
    unfold P.ivl
    cases hz : Nat.beq k 0
    · simp only [Bool.cond_false]
      split
      · rename_i u v u' v' x y z w h1 h2 h3
        rw [h3] at ih
        have hm := mul_bd (bdOf_ok H h1) (bdOf_ok H h2)
        simp only [I.has] at ih
        have hn : ∀ c d : Nat, c ≤ d → ((d - c : Nat) : Int) = d - c := fun c d hc => by omega_using [hc]
        simp only [P.ev, Int.mul_assoc]
        generalize ρ (k / 1024) * ρ (k % 1024) = r at hm
        generalize u * v' + v * u' = A at hm
        generalize v * v' + u * u' = B at hm
        cases hb : Nat.ble b a
        · have hb' : a ≤ b := by
            have : ¬ b ≤ a := fun c => by rw [Nat.ble_eq_true_of_le c] at hb; cases hb
            omega_using [this]
          have m1 := Int.mul_le_mul_of_nonneg_left hm.1 (Int.natCast_nonneg (b - a))
          have m2 := Int.mul_le_mul_of_nonneg_left hm.2 (Int.natCast_nonneg (b - a))
          simp only [Bool.cond_false, I.has, Int.natCast_add, Int.natCast_mul]
          rw [hn _ _ hb'] at m1 m2 ⊢
          constructor <;> grind
        · have hb' := Nat.le_of_ble_eq_true hb
          have m1 := Int.mul_le_mul_of_nonneg_left hm.1 (Int.natCast_nonneg (a - b))
          have m2 := Int.mul_le_mul_of_nonneg_left hm.2 (Int.natCast_nonneg (a - b))
          simp only [Bool.cond_true, I.has, Int.natCast_add, Int.natCast_mul]
          rw [hn _ _ hb'] at m1 m2 ⊢
          constructor <;> grind
      · trivial
    · rw [Nat.eq_of_beq_eq_true hz]
      simp only [Bool.cond_true, P.ev, Nat.zero_div, Nat.zero_mod, H.z, Int.mul_one]
      exact I.has.add (i := .i a b a b) ⟨Int.le_refl _, Int.le_refl _⟩ ih

theorem e64 : ((M64 : Nat) : Int) = 2 ^ 64 - 1 := by unfold M64; simp
theorem b64 : ((B64 : Nat) : Int) = 2 ^ 64 := by unfold B64; simp

theorem high_other (K a b r p y : Int) (u v : Nat) (h : y - u ≤ K * p ∧ K * p ≤ y + v) :
    (a * K - b * K) * r + y - u ≤ K * ((a - b) * r + p) ∧ K * ((a - b) * r + p) ≤ (a * K - b * K) * r + y + v := by
  have e : K * ((a - b) * r + p) = (a * K - b * K) * r + K * p := by grind
  rw [e]; omega_using [h]

theorem high_ge {c s q y z M : Int} {u v : Nat} (hc : 0 ≤ c) (hq : s - M ≤ q ∧ q ≤ s) (h : y - u ≤ z ∧ z ≤ y + v) :
    c * s + y - (u + c * M) ≤ c * q + z ∧ c * q + z ≤ c * s + y + v := by
  have m1 := Int.mul_le_mul_of_nonneg_left hq.1 hc
  have m2 := Int.mul_le_mul_of_nonneg_left hq.2 hc
  rw [Int.mul_sub] at m1
  omega_using [m1, m2, h]

theorem high_lt {c d s q y z M : Int} {u v : Nat} (hd : d = -c) (hc : 0 ≤ d) (hq : s - M ≤ q ∧ q ≤ s) (h : y - u ≤ z ∧ z ≤ y + v) :
    c * s + y - u ≤ c * q + z ∧ c * q + z ≤ c * s + y + (v + d * M) := by
  subst hd
  have m1 := Int.mul_le_mul_of_nonneg_left hq.1 hc
  have m2 := Int.mul_le_mul_of_nonneg_left hq.2 hc
  rw [Int.mul_sub] at m1
  simp only [Int.neg_mul] at *
  omega_using [m1, m2, h]

theorem high_drop {c q y z M : Int} {u v : Nat} (hc : 0 ≤ c) (hq : 0 ≤ q ∧ q ≤ M) (h : y - u ≤ z ∧ z ≤ y + v) :
    y - u ≤ c * q + z ∧ c * q + z ≤ y + (v + c * M) := by
  have m1 := Int.mul_le_mul_of_nonneg_left hq.1 hc
  have m2 := Int.mul_le_mul_of_nonneg_left hq.2 hc
  rw [Int.mul_zero] at m1
  omega_using [m1, m2, h]

theorem cast_sub {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Int) = a - b := by omega_using [h]

theorem floor64 {x s : Int} (h : x = s / 2 ^ 64) : s - (2 ^ 64 - 1) ≤ 2 ^ 64 * x ∧ 2 ^ 64 * x ≤ s ∧ (0 ≤ s → 0 ≤ 2 ^ 64 * x) := by
  omega_using [h]

/-- `x` is what the first of `z` is, at most the second less and the third more. -/
structure Near (ρ : Nat → Int) (x : Int) (z : P × Nat × Nat) : Prop where
  lo : z.1.ev ρ - z.2.1 ≤ x
  hi : x ≤ z.1.ev ρ + z.2.2

theorem near_mk {ρ : Nat → Int} {x : Int} {p : P} {u v : Nat} (h : p.ev ρ - u ≤ x) (k : x ≤ p.ev ρ + v) : Near ρ x (p, u, v) := ⟨h, k⟩

theorem high_ok {cf : Cf} {ρ : Nat → Int} {l : List D} (H : Nm cf ρ l) (f : Bool) (p : P) : Near ρ (2 ^ 64 * p.ev ρ) (p.high cf f l) := by
  induction p with
  | nil => exact ⟨by simp [P.high, P.ev], by simp [P.high, P.ev]⟩
  | c k a b t ih =>
    unfold P.high
    generalize t.high cf f l = r at ih
    have other : Near ρ (2 ^ 64 * (P.c k a b t).ev ρ) (P.add (.c k (a * B64) (b * B64) .nil) r.1, r.2) := by
      have h := high_other (2 ^ 64) a b (ρ (k / 1024) * ρ (k % 1024)) _ _ _ _ ⟨ih.lo, ih.hi⟩
      constructor <;> simp only [ev_add, P.ev, Int.natCast_mul, Int.mul_assoc, Int.add_zero, b64]
      · exact h.1
      · exact h.2
    dsimp only
    cases hc : Nat.beq (k % 1024) 0 && Nat.ble cf.bd.length (k / 1024)
    · exact other
    · rw [Bool.cond_true]
      have hk := Nat.eq_of_beq_eq_true (Bool.and_eq_true .. ▸ hc : _ ∧ _).1
      split
      · rename_i k' s i hf
        obtain ⟨h1, h2⟩ := find_some hf
        have h3 := (H.d _ h1).1
        dsimp only at h2 h3
        have e : 2 ^ 64 * (P.c k a b t).ev ρ = ((a : Int) - b) * (2 ^ 64 * ρ (k / 1024)) + 2 ^ 64 * t.ev ρ := by
          simp only [P.ev, hk, H.z, Int.mul_one, Int.mul_add, Int.mul_left_comm]
        rw [h2] at h3
        obtain ⟨q1, q2, q3⟩ := floor64 h3
        rw [e] at other ⊢
        generalize 2 ^ 64 * ρ (k / 1024) = q at *
        generalize 2 ^ 64 * t.ev ρ = y at *
        cases hb : Nat.blt a b
        · have hb' : b ≤ a := by
            have : ¬ a < b := fun c => by rw [show Nat.blt a b = true from Nat.ble_eq_true_of_le c] at hb; cases hb
            omega_using [this]
          have hn : (0 : Int) ≤ (a : Int) - b := by omega_using [hb']
          rw [Bool.cond_false]
          cases f
          · have h := high_ge hn ⟨q1, q2⟩ ⟨ih.lo, ih.hi⟩
            rw [Bool.cond_false]
            refine near_mk ?_ ?_ <;> simp only [ev_add, ev_scl, Int.natCast_add, Int.natCast_mul, cast_sub hb', e64]
            · exact h.1
            · exact h.2
          rw [Bool.cond_true]
          unfold highD
          split
          · rename_i x y' z w hs
            cases hx : Nat.ble y' x
            · exact other
            · have hi := ivl_ok H s
              rw [hs] at hi
              have hx' := Nat.le_of_ble_eq_true hx
              simp only [I.has] at hi
              have s0 : 0 ≤ s.ev ρ := by omega_using [hx', hi]
              have s1 : s.ev ρ ≤ (z - w : Nat) := by omega_using [s0, hi]
              have h := high_drop hn ⟨q3 s0, Int.le_trans q2 s1⟩ ⟨ih.lo, ih.hi⟩
              rw [Bool.cond_true]
              refine near_mk h.1 ?_
              simp only [Int.natCast_add, Int.natCast_mul, cast_sub hb']
              exact h.2
          · exact other
        · have hb' : a ≤ b := Nat.le_of_lt (Nat.le_of_ble_eq_true hb)
          have h := high_lt (Int.neg_sub (a : Int) b).symm (by omega_using [hb']) ⟨q1, q2⟩ ⟨ih.lo, ih.hi⟩
          rw [Bool.cond_true]
          refine near_mk ?_ ?_ <;> simp only [ev_add, ev_scl, Int.natCast_add, Int.natCast_mul, cast_sub hb', e64]
          · exact h.1
          · exact h.2
      · exact other

theorem rngF_ok {cf : Cf} {ρ : Nat → Int} {l : List D} (H : Nm cf ρ l) (f : Bool) (p : P) : (rngF cf f l p).has (p.ev ρ) := by
  obtain ⟨h1, h1'⟩ := high_ok H f p
  have h2 := ivl_ok H (p.high cf f l).1
  unfold rngF
  dsimp only
  split
  · rename_i a b c d hi
    rw [hi] at h2
    simp only [I.has] at h2 ⊢
    omega_using [h1, h1', h2]
  · trivial

theorem rng_ok {cf : Cf} {ρ : Nat → Int} {l : List D} (H : Nm cf ρ l) {p : P} {i : I} (h : i.has (p.ev ρ)) : (rng cf l p i).has (p.ev ρ) := by
  unfold rng
  split
  · dsimp only
    cases (rngF cf false l p).word
    · cases (rngF cf true l p).word
      · exact rngF_ok H _ p
      · exact rngF_ok H _ p
    · exact rngF_ok H _ p
  · exact h

/-! ## The names' values -/

/-- There are values for the names that the code made, on any for the first ones. -/
theorem env_ex (n0 : Nat) (ρ₀ : Nat → Int) : ∀ (l : List D) (n : Nat), ltail l n n0 = true →
    ∃ ρ : Nat → Int, (∀ i, i < n0 → ρ i = ρ₀ i) ∧ ∀ d ∈ l, ρ d.k = d.p.ev ρ / 2 ^ d.s
  | [], _, _ => ⟨ρ₀, fun _ _ => rfl, fun _ h => nomatch h⟩
  | d :: l, n, h => by
    simp only [ltail, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ := h
    have h2 := Nat.le_of_ble_eq_true h2
    obtain ⟨ρ, k1, k2⟩ := env_ex n0 ρ₀ l d.k h4
    have low := ltail_lt l d.k n0 h4
    refine ⟨fun i => if i = d.k then d.p.ev ρ / 2 ^ d.s else ρ i, fun i hi => ?_, fun e he => ?_⟩
    · dsimp only
      rw [ite_eq_right (show ¬ i = d.k by omega_using [h2, hi])]; exact k1 i hi
    · have same : ∀ i, i < d.k → (if i = d.k then d.p.ev ρ / 2 ^ d.s else ρ i) = ρ i := fun i hi => ite_eq_right (by omega_using [hi])
      cases he with
      | head => dsimp only; rw [ite_eq_left rfl, ev_congr same _ h3]
      | tail _ he =>
        obtain ⟨l1, l2⟩ := low e he
        dsimp only
        rw [same _ l1, ev_congr (fun i hi => same i (Nat.lt_trans hi l1)) _ l2]
        exact k2 e he
where
  ltail_lt : ∀ (l : List D) (n n0 : Nat), ltail l n n0 = true → ∀ d ∈ l, d.k < n ∧ d.p.lt d.k = true
    | d :: l, n, n0, h, e, he => by
      simp only [ltail, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have h1 : d.k < n := Nat.le_of_ble_eq_true h1
      cases he with
      | head => exact ⟨h1, h3⟩
      | tail _ he => obtain ⟨l1, l2⟩ := ltail_lt l d.k n0 h4 e he; exact ⟨Nat.lt_trans l1 h1, l2⟩

/-- `exp1` does not change a value. -/
theorem ev_exp1 {ρ : Nat → Int} {l : List D} (h0 : ρ 0 = 1) (H : ∀ d ∈ l, ρ d.k = d.p.ev ρ / 2 ^ d.s) (nb : Nat) : ∀ p : P, (exp1 l nb p).ev ρ = p.ev ρ
  | .nil => rfl
  | .c k a b t => by
    have ih := ev_exp1 h0 H nb t
    have o : (P.add (.c k a b .nil) (exp1 l nb t)).ev ρ = (P.c k a b t).ev ρ := by simp only [ev_add, P.ev, ih]; grind
    unfold exp1
    cases hc : Nat.beq (k % 1024) 0 && Nat.ble nb (k / 1024)
    · exact o
    · simp only [Bool.cond_true]
      split
      · rename_i p i hf
        obtain ⟨h1, h2⟩ := find_some hf
        have h3 := H _ h1
        dsimp only at h2 h3
        rw [h2, Int.pow_zero, Int.ediv_one] at h3
        have hk := Nat.eq_of_beq_eq_true (Bool.and_eq_true .. ▸ hc : _ ∧ _).1
        simp only [ev_add, ev_scl, ih, P.ev, hk, h0, h3]; grind
      · exact o

end VG.Proof.Fe58.AArch64.Hyb
