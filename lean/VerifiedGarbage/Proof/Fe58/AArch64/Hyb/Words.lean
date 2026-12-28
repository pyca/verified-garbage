module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Poly
public import VerifiedGarbage.Proof.Fe58.AArch64.Model
import VerifiedGarbage.Proof.Framework.Omega

/-!
# What the checker says of a word

`Den` is what a value (`V`) says of a word, and each operation on values is shown to say what the machine's operation does.
-/

-- separate module: words alone, without the machine's state
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Proof.Fe58.AArch64

/-- The word of an integer. -/
abbrev wd (x : Int) : BitVec 64 := BitVec.ofInt 64 x

theorem wd_nat {w : BitVec 64} {x : Int} (h : w = wd x) (hx : 0 ≤ x ∧ x < 2 ^ 64) : (w.toNat : Int) = x := by
  rw [h, BitVec.toNat_ofInt]; omega_using [hx]

theorem wd_mod {w : BitVec 64} {x : Int} (h : w = wd x) : (w.toNat : Int) = x % 2 ^ 64 := by
  rw [h, BitVec.toNat_ofInt]; omega_using []

theorem wd_of {w : BitVec 64} {x : Int} (h : (w.toNat : Int) = x % 2 ^ 64) : w = wd x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]; omega_using [h]

theorem wd_int {w : BitVec 64} {x : Int} (h : w = wd x) (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) : w.toInt = x := by
  rw [h, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega_using [hx]) (by omega_using [hx])

theorem wd_eq {x y : Int} (h : ((2 ^ 64 : Nat) : Int) ∣ x - y) : wd x = wd y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  obtain ⟨c, hc⟩ := h
  omega_using [hc]

/-- What a value says of a word, with place `r` at word `σ r` of the area. -/
def Den (b : Area) (σ : Nat → Nat) (ρ : Nat → Int) : V → BitVec 64 → Prop
  | .top, _ => True
  | .p r o, w => w = b.base + BitVec.ofNat 64 (8 * σ r) + BitVec.ofNat 64 o
  | .w p i, w => w = wd (p.ev ρ) ∧ i.has (p.ev ρ)
  | .l k s, w => w = wd (s.ev ρ) ∧ ρ k = s.ev ρ / 2 ^ 64
  | .h k s, w => w = wd (ρ k) ∧ ρ k = s.ev ρ / 2 ^ 64

variable {b : Area} {σ : Nat → Nat} {ρ : Nat → Int} {cf : Cf}

theorem ev_x (h0 : ρ 0 = 1) (k a b : Nat) : (P.c (1024 * k) a b .nil).ev ρ = ((a : Int) - b) * ρ k := by
  simp only [P.ev, Nat.mul_div_cancel_left k (show 0 < 1024 by decide), Nat.mul_mod_right, h0, Int.mul_one, Int.add_zero]

theorem ev_c (h0 : ρ 0 = 1) (a b : Nat) : (P.c 0 a b .nil).ev ρ = (a : Int) - b := by
  simp only [P.ev, Nat.zero_div, Nat.zero_mod, h0, Int.mul_one, Int.add_zero]

theorem ev_k (h0 : ρ 0 = 1) (n : Nat) : (P.k n).ev ρ = n := by
  simp only [ev_cons, P.ev, Nat.zero_div, Nat.zero_mod, h0]; omega_using []

theorem Den.toW (h0 : ρ 0 = 1) : ∀ {x : V} {w : BitVec 64}, Den b σ ρ x w → Den b σ ρ x.toW w
  | .top, _, h | .p .., _, h | .w .., _, h => h
  | .l k s, w, ⟨h1, h2⟩ => by
    have e : (s.add (.c (1024 * k) 0 (2 ^ 64) .nil)).ev ρ = s.ev ρ - 2 ^ 64 * ρ k := by
      rw [ev_add, ev_x h0]; simp only [Int.natCast_pow]; grind
    refine ⟨?_, ?_⟩
    · rw [e, h1]; exact wd_eq ⟨ρ k, by omega_using []⟩
    · rw [e, h2]; simp only [I.has]; omega_using []
  | .h k s, w, ⟨h1, _⟩ => ⟨by rw [ev_x h0, h1]; simp, trivial⟩

theorem Den.add (h0 : ρ 0 = 1) {x y : V} {u w : BitVec 64} (hx : Den b σ ρ x u) (hy : Den b σ ρ y w) : Den b σ ρ (vadd x y) (u + w) := by
  have hx := hx.toW h0
  have hy := hy.toW h0
  unfold vadd
  split
  · rename_i p i q j e1 e2
    rw [e1] at hx; rw [e2] at hy
    exact ⟨by rw [hx.1, hy.1, ev_add, wd, wd, wd, BitVec.ofInt_add], by rw [ev_add]; exact hx.2.add hy.2⟩
  · trivial

theorem Den.sub (h0 : ρ 0 = 1) {x y : V} {u w : BitVec 64} (hx : Den b σ ρ x u) (hy : Den b σ ρ y w) : Den b σ ρ (vsub x y) (u - w) := by
  have hx := hx.toW h0
  have hy := hy.toW h0
  unfold vsub
  split
  · rename_i p i q j e1 e2
    rw [e1] at hx; rw [e2] at hy
    refine ⟨?_, by rw [ev_sub, Int.sub_eq_add_neg]; exact hx.2.add hy.2.neg⟩
    rw [hx.1, hy.1, ev_sub]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    omega_using []
  · trivial

theorem Den.scl (h0 : ρ 0 = 1) {x : V} {u : BitVec 64} (hx : Den b σ ρ x u) (s : Nat) : Den b σ ρ (vscl (2 ^ s) x) (u <<< s) := by
  have hx := hx.toW h0
  unfold vscl
  split
  · rename_i p i e1
    rw [e1] at hx
    have e : (p.scl (2 ^ s) 0).ev ρ = (2 ^ s : Nat) * p.ev ρ := by rw [ev_scl]; simp
    refine ⟨?_, by rw [e]; exact hx.2.scl _⟩
    rw [hx.1, e, BitVec.shiftLeft_eq_mul_twoPow, wd, wd, BitVec.ofInt_mul, BitVec.mul_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
    generalize 2 ^ s = z
    omega_using []
  · trivial

theorem cst_ok (h0 : ρ 0 = 1) {x : V} {u : BitVec 64} (hx : Den b σ ρ x u) {a c : Nat} (h : x.cst = some (a, c)) : u = wd ((a : Int) - c) := by
  unfold V.cst at h
  split at h
  · cases h; exact hx.1
  · cases h; rw [← ev_c h0]; exact hx.1
  · cases h

/-- What the code's names stand for is right. -/
def FL (ρ : Nat → Int) (l : List D) : Prop := ∀ d ∈ l, ρ d.k = d.p.ev ρ / 2 ^ d.s

/-- A function that may name something keeps the names that there are. -/
def Mono (f : Nat → List D → R) : Prop := ∀ n l, ∀ d ∈ l, d ∈ (f n l).2.2

/-- What such a function gives is right of `w`. -/
def Rok (b : Area) (σ : Nat → Nat) (ρ : Nat → Int) (cf : Cf) (f : Nat → List D → R) (w : BitVec 64) : Prop :=
  ∀ n l, Nm cf ρ l → FL ρ (f n l).2.2 → Nm cf ρ (f n l).2.2 ∧ Den b σ ρ (f n l).1 w

theorem bif_some {α : Type} {c : Bool} {a d : α} (h : (bif c then some a else none) = some d) : c = true ∧ a = d := by
  cases c
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

theorem findQ_ok {s : Nat} {p : P} : ∀ {l : List D} {d : D}, findQ s p l = some d → d ∈ l ∧ d.s = s ∧ ∀ ρ, d.p.ev ρ = p.ev ρ
  | [], _, h => nomatch h
  | d' :: l, d, h => by
    unfold findQ at h
    cases hb : Nat.beq d'.s s && d'.p.beq p <;> rw [hb] at h
    · obtain ⟨h1, h2⟩ := findQ_ok h; exact ⟨.tail _ h1, h2⟩
    · cases h
      have hb := Bool.and_eq_true .. ▸ hb
      exact ⟨.head _, Nat.eq_of_beq_eq_true hb.1, fun ρ => ev_beq ρ _ _ hb.2⟩

theorem quo_mono {cf : Cf} {s n : Nat} {p : P} {i : I} {l : List D} {d : D} {n' : Nat} {l' : List D} (h : quo cf s p i n l = some (d, n', l')) :
    d ∈ l' ∧ ∀ e ∈ l, e ∈ l' := by
  unfold quo at h
  split at h
  · rename_i hf; cases h; exact ⟨(findQ_ok hf).1, fun _ h => h⟩
  · dsimp only at h
    cases (bif_some h).2
    exact ⟨.head _, fun _ h => .tail _ h⟩

theorem quo_ok {s n : Nat} {p : P} {i : I} {l : List D} {d : D} {n' : Nat} {l' : List D} (h : quo cf s p i n l = some (d, n', l'))
    (H : Nm cf ρ l) (F : FL ρ l') (hi : i.has (p.ev ρ)) : Nm cf ρ l' ∧ ρ d.k = p.ev ρ / 2 ^ s ∧ d.i.has (ρ d.k) ∧ (s ≠ 0 → s ≠ 64 → 0 ≤ p.ev ρ ∧ p.ev ρ < 2 ^ 64) := by
  have hm := quo_mono h
  unfold quo at h
  split at h
  · rename_i hf
    cases h
    obtain ⟨h1, h2, h3⟩ := findQ_ok hf
    have := H.d _ h1
    exact ⟨H, by rw [this.1, h2, h3], this.2.1, by have := this.2.2; rwa [h2, h3] at this⟩
  · dsimp only at h
    obtain ⟨hw, h⟩ := bif_some h
    cases h
    have e := F _ hm.1
    dsimp only at e ⊢
    have hr := rng_ok H hi
    have hh : (I.div (2 ^ s) (rng cf l p i)).has (ρ n) := by
      rw [e, show ((2 : Int) ^ s) = ((2 ^ s : Nat) : Int) by rw [Int.natCast_pow]; rfl]
      exact hr.div (Nat.two_pow_pos s) hw
    have hg := hr.word hw
    exact ⟨⟨H.z, H.b, fun d' hd' => by
      cases hd' with
      | head => exact ⟨e, hh, fun _ _ => hg⟩
      | tail _ h => exact H.d _ h⟩, e, hh, fun _ _ => hg⟩

theorem shr_mono (cf : Cf) (s : Nat) (x : V) : Mono (shr cf s x) := fun n l d hd => by
  unfold shr
  split
  · split
    · exact hd
    · cases I.word _ && P.dvd _ _
      · rw [Bool.cond_false]
        split
        · rename_i h; exact (quo_mono h).2 d hd
        · exact hd
      · exact hd
  · exact hd

theorem shr_wd {u : BitVec 64} {x : Int} (h : u = wd x) (r : 0 ≤ x ∧ x < 2 ^ 64) (s : Nat) : u >>> s = wd (x / 2 ^ s) := by
  apply wd_of
  have e : ((2 : Int) ^ s) = ((2 ^ s : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Int.natCast_ediv, wd_nat h r, e]
  exact (Int.emod_eq_of_lt (Int.ediv_nonneg r.1 (Int.natCast_nonneg _)) (Int.lt_of_le_of_lt (Int.ediv_le_self _ r.1) r.2)).symm

theorem shr_ok (h0 : ρ 0 = 1) {s : Nat} (hs : 1 ≤ s ∧ s < 64) {x : V} {u : BitVec 64} (hx : Den b σ ρ x u) :
    Rok b σ ρ cf (shr cf s x) (u >>> s) := fun n l H F => by
  have hx := hx.toW h0
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  unfold shr at F ⊢
  generalize x.toW = y at hx F
  split at F
  · rename_i p i
    split at F
    · rename_i a c hc
      have e := cst_ok h0 hx hc
      refine ⟨H, ?_⟩
      have e2 : (u >>> s) = wd ((a + (2 ^ 64 - c % 2 ^ 64)) % 2 ^ 64 / 2 ^ s : Nat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
        have : u.toNat = (a + (2 ^ 64 - c % 2 ^ 64)) % 2 ^ 64 := by have := wd_mod e; omega_using [this]
        rw [this]
        have := Nat.div_le_self ((a + (2 ^ 64 - c % 2 ^ 64)) % 2 ^ 64) (2 ^ s)
        have l := Nat.mod_lt (a + (2 ^ 64 - c % 2 ^ 64)) (show 0 < 2 ^ 64 by decide)
        generalize (a + (2 ^ 64 - c % 2 ^ 64)) % 2 ^ 64 = y at *
        generalize y / 2 ^ s = z at *
        omega_using [this, l]
      exact ⟨by rw [ev_k h0]; exact e2, by rw [ev_k h0]; simp only [I.has]; omega_using []⟩
    · cases hw : i.word && p.dvd (2 ^ s) <;> simp only [hw, Bool.cond_true, Bool.cond_false] at F ⊢
      · split at F
        · rename_i d n' l' hq
          obtain ⟨g1, g2, g3, g4⟩ := quo_ok hq H F hx.2
          have r := g4 (by omega_using [hs]) (by omega_using [hs])
          refine ⟨g1, ?_, by rw [ev_x h0]; simpa using g3⟩
          rw [ev_x h0, g2]
          simp only [Int.natCast_one, Int.natCast_zero, Int.sub_zero, Int.one_mul]
          exact shr_wd hx.1 r s
        · exact ⟨H, trivial⟩
      · have hw := Bool.and_eq_true .. ▸ hw
        have r := hx.2.word hw.1
        have e := ev_div ρ _ p hw.2
        have e3 : (p.div (2 ^ s)).ev ρ = p.ev ρ / (2 ^ s : Nat) := by
          rw [← e, Int.mul_ediv_cancel _ (by omega_using [hp])]
        refine ⟨H, ?_, by rw [e3]; exact hx.2.div hp hw.1⟩
        rw [e3, Int.natCast_pow]
        exact shr_wd hx.1 r s
  · exact ⟨H, trivial⟩

theorem ush_mono (cf : Cf) (x y : V) : Mono (ush cf x y) := fun n l d hd => by
  unfold ush
  split
  · rename_i a c _
    cases Nat.beq a c
    · cases Nat.blt c a
      · cases Nat.blt (c - a) 64
        · exact hd
        · exact shr_mono cf _ x n l d hd
      · cases Nat.blt (a - c) 64 <;> exact hd
    · exact hd
  · exact hd

theorem ushl_wd {w : BitVec 64} {z : Int} (h : w = wd z) (hz : -64 < z ∧ z < 64) : (w.setWidth 8).toInt = z := by
  subst h
  have : (BitVec.ofInt 64 z).setWidth 8 = BitVec.ofInt 8 z := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]; omega_using []
  rw [this, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega_using [hz]) (by omega_using [hz])

theorem ush_ok (h0 : ρ 0 = 1) {x y : V} {u w : BitVec 64} (hx : Den b σ ρ x u) (hy : Den b σ ρ y w) :
    Rok b σ ρ cf (ush cf x y) (ushlLane u w) := fun n l H F => by
  unfold ush at F ⊢
  split at F
  · rename_i a c hc
    have e := cst_ok h0 hy hc
    cases h1 : Nat.beq a c <;> simp only [h1, Bool.cond_true, Bool.cond_false] at F ⊢
    · cases h2 : Nat.blt c a <;> simp only [h2, Bool.cond_true, Bool.cond_false] at F ⊢
      · cases h3 : Nat.blt (c - a) 64 <;> simp only [h3, Bool.cond_true, Bool.cond_false] at F ⊢
        · exact ⟨H, trivial⟩
        · have g1 : a ≠ c := Nat.ne_of_beq_eq_false h1
          have g2 : ¬ c < a := fun h => by rw [show Nat.blt c a = true from Nat.ble_eq_true_of_le h] at h2; cases h2
          have g3 : c - a < 64 := Nat.le_of_ble_eq_true h3
          have s := ushl_wd e (by omega_using [g1, g2, g3])
          have : ushlLane u w = u >>> (c - a) := by
            unfold ushlLane
            dsimp only
            rw [s, ite_eq_right (show ¬ (0 : Int) ≤ (a : Int) - c by omega_using [g1, g2])]
            exact congrArg (u >>> ·) (by omega_using [])
          rw [this]
          exact shr_ok h0 (by omega_using [g1, g2, g3]) hx n l H F
      · cases h3 : Nat.blt (a - c) 64 <;> simp only [Bool.cond_true, Bool.cond_false] at F ⊢
        · exact ⟨H, trivial⟩
        · have g2 : c < a := Nat.le_of_ble_eq_true h2
          have g3 : a - c < 64 := Nat.le_of_ble_eq_true h3
          have s := ushl_wd e (by omega_using [g2, g3])
          have : ushlLane u w = u <<< (a - c) := by
            unfold ushlLane
            dsimp only
            rw [s, ite_eq_left (show (0 : Int) ≤ (a : Int) - c by omega_using [g2])]
            exact congrArg (u <<< ·) (by omega_using [])
          rw [this]
          exact ⟨H, hx.scl h0 _⟩
    · have g1 := Nat.eq_of_beq_eq_true h1
      have s := ushl_wd e (by omega_using [g1])
      have : ushlLane u w = u := by
        unfold ushlLane
        dsimp only
        rw [s, ite_eq_left (show (0 : Int) ≤ (a : Int) - c by omega_using [g1]), show ((a : Int) - c).toNat = 0 by omega_using [g1]]
        exact BitVec.shiftLeft_zero _
      rw [this]
      exact ⟨H, hx⟩
  · exact ⟨H, trivial⟩

theorem msk_go_mono (cf : Cf) (s : Nat) (x : V) : Mono (mskG cf s x) := fun n l d hd => by
  unfold mskG
  cases Nat.beq s 0
  · simp only [Bool.cond_false]
    split
    · split
      · rename_i h; exact (quo_mono h).2 d hd
      · exact hd
    · exact hd
  · exact hd

theorem msk_ok (h0 : ρ 0 = 1) {x y : V} {u w : BitVec 64} (hx : Den b σ ρ x u) (hy : Den b σ ρ y w) :
    Rok b σ ρ cf (msk cf x y) (u &&& w) := fun n l H F => by
  have hx := hx.toW h0
  unfold msk at F ⊢
  have hw : (bif y.cst == some (2 ^ 58 - 1, 0) then 58 else bif y.cst == some (2 ^ 57 - 1, 0) then 57 else 0) ≠ 0 →
      w = BitVec.ofNat 64 (2 ^ (bif y.cst == some (2 ^ 58 - 1, 0) then 58 else bif y.cst == some (2 ^ 57 - 1, 0) then 57 else 0) - 1) ∧
      (bif y.cst == some (2 ^ 58 - 1, 0) then 58 else bif y.cst == some (2 ^ 57 - 1, 0) then 57 else 0) < 64 := fun hz => by
    cases h1 : y.cst == some (2 ^ 58 - 1, 0) <;> simp only [h1, Bool.cond_true, Bool.cond_false] at hz ⊢
    · cases h2 : y.cst == some (2 ^ 57 - 1, 0) <;> simp only [h2, Bool.cond_true, Bool.cond_false] at hz ⊢
      · exact absurd rfl hz
      · exact ⟨by rw [cst_ok h0 hy (eq_of_beq h2)]; decide, by decide⟩
    · exact ⟨by rw [cst_ok h0 hy (eq_of_beq h1)]; decide, by decide⟩
  generalize (bif y.cst == some (2 ^ 58 - 1, 0) then 58 else bif y.cst == some (2 ^ 57 - 1, 0) then 57 else 0) = s at *
  unfold mskG at F ⊢
  cases hz : Nat.beq s 0 <;> simp only [hz, Bool.cond_true, Bool.cond_false] at F ⊢
  · have hz := Nat.ne_of_beq_eq_false hz
    obtain ⟨hw, hs⟩ := hw hz
    generalize x.toW = v at hx F
    split at F
    · rename_i p i
      split at F
      · rename_i d n' l' hq
        obtain ⟨g1, g2, g3, g4⟩ := quo_ok hq H F hx.2
        have r := g4 hz (by omega_using [hs])
        have e : (p.add (.c (1024 * d.k) 0 (2 ^ s) .nil)).ev ρ = p.ev ρ % (2 ^ s : Nat) := by
          rw [ev_add, ev_x h0, g2, Int.emod_def, Int.natCast_pow]
          simp only [Int.natCast_zero, Int.zero_sub, Int.neg_mul]; rfl
        have hp : 0 < 2 ^ s := Nat.two_pow_pos s
        have b1 := Int.emod_nonneg (p.ev ρ) (show ((2 ^ s : Nat) : Int) ≠ 0 by omega_using [hp])
        have b2 := Int.emod_lt_of_pos (p.ev ρ) (show (0 : Int) < (2 ^ s : Nat) by omega_using [hp])
        have b3 : p.ev ρ % (2 ^ s : Nat) ≤ p.ev ρ := by
          obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le r.1
          rw [hz]; exact Int.ofNat_le.mpr (Nat.mod_le _ _)
        refine ⟨g1, ?_, ?_⟩
        · rw [e]
          apply wd_of
          rw [hw, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hs)),
            Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod, wd_nat hx.1 r]
          exact (Int.emod_eq_of_lt b1 (Int.lt_of_le_of_lt b3 r.2)).symm
        · rw [e]
          simp only [I.has]
          omega_using [b1, b2, hp]
      · exact ⟨H, trivial⟩
    · exact ⟨H, trivial⟩
  · exact ⟨H, trivial⟩

theorem ren_mono (x : V) : Mono (ren x) := fun n l d hd => by
  unfold ren
  split
  · split
    · exact hd
    · exact .tail _ hd
  · exact hd

theorem ren_ok (h0 : ρ 0 = 1) {x : V} {u : BitVec 64} (hx : Den b σ ρ x u) : Rok b σ ρ cf (ren x) (u <<< 3) := fun n l H F => by
  unfold ren at F ⊢
  split at F
  · rename_i p i
    split at F
    · exact ⟨H, trivial⟩
    · rename_i i hi
      have e := F _ (.head _)
      dsimp only at e
      rw [Int.pow_zero, Int.ediv_one] at e
      have hv : (P.c (1024 * n) 8 0 .nil).ev ρ = (8 : Nat) * p.ev ρ := by rw [ev_x h0, e]; simp
      refine ⟨⟨H.z, H.b, fun d hd => ?_⟩, ?_, by rw [hv]; exact hx.2.scl 8⟩
      · cases hd with
        | head => exact ⟨F _ (.head _), by dsimp only; rw [e]; exact hx.2, fun h => absurd rfl h⟩
        | tail _ h => exact H.d _ h
      · rw [hv, hx.1]
        apply wd_of
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
        omega_using []
  · exact ⟨H, trivial⟩

end VG.Proof.Fe58.AArch64.Hyb
