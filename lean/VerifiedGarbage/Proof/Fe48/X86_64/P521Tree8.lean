module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Tree8
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Tree

-- separate module: it builds alongside `P521Digits`, which `P521Comb8Res` also imports

/-!
# What the P-521 comb of eight lanes' statements compute

The statements of `Impl/Fe48/X86_64/P521Tree8.lean`, run (`P384Tree.run`), as values: a level of one round
(`levelH_wp`), a half's tree (`half_wp`), and the tail (`tail_wp`), whose values after the scale merge are
`P521Tree`'s from its `U` on, over other inputs (`Tl`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tree8

open VG.Impl.Fe48.X86_64.P521Tree8
open VG.Impl.Fe48.X86_64.P521Tree (leaf carryOf levelR lift gather joinAll joinPair dbl pairOne)
open VG.Impl.Fe48.X86_64.P384Tree (BS CSt V sc levelF xApart chord others lin mul sqr lanes Sc B newSt)
open VG.Proof.Fe48.X86_64.P384Tree
open VG.Proof.Fe48.X86_64.P521Tree
open VG.Impl.Fe48.X86_64.Lanes (VE)

section
variable {m : Nat} [NeZero m]

theorem ptsV_nil (E₀ : Nat → Nat → Fin m) (s : BS) (o : Nat → Nat → Fin m × Fin m) : PtsV E₀ s [] o :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

/-- A level of one round: its pairs' chords at one scale, its point without a pair carried. -/
theorem levelH_wp {E₀ : Nat → Nat → Fin m} {s : BS} (r : List Pt) (leaves : Bool) (o : Nat → Nat → Fin m × Fin m)
    (n : Nat) (hl : r.length = n) (hn : 2 ≤ n) (hp : PtsV E₀ s r o) :
    Wp E₀ (levelH r leaves) s (fun r' s' => r'.1.length = n / 2 + n % 2 ∧
      PtsV E₀ s' r'.1 (lvR o o (n / 2) (n / 2) leaves 0 (n / 2) (o (n - 1))) ∧
      Val E₀ s' r'.2 (lvQ o o (n / 2) (n / 2))) := by
  unfold levelH
  by_cases h4 : 4 ≤ r.length
  · rw [ite_eq_left h4]
    have hw := levelR_wp' r [] leaves o o n 0 hl rfl (by omega) hp (ptsV_nil E₀ s o)
    simp only [Nat.zero_div, Nat.add_zero] at hw
    refine Wp.bind hw fun ⟨a, b, c⟩ s₁ _ ⟨la, _, pa, _, hq⟩ => Wp.pure ⟨la, pa, hq⟩
  · rw [ite_eq_right h4]
    have hn2 : n / 2 = 1 := by omega
    rw [hn2]
    obtain ⟨hx0, hn0⟩ := hp 0 (by omega)
    obtain ⟨hx1, hn1⟩ := hp 1 (by omega)
    refine Wp.bind (lin_wp (xApart_val hx0 hx1)) fun q s₁ e₁ hq => ?_
    let cq : Nat → Fin m := fun k => if leaves then (o 1 k).1 - (o 0 k).1 else (o 1 k).1 - (o 0 k).1 + ((o 1 k).1 - (o 0 k).1)
    have hcq : LinVal E₀ s₁ (if leaves then V q else sc 2 (V q)) cq := by
      cases leaves
      · exact hq.lin2x
      · exact hq.lin
    refine Wp.bind (sqr_wp hcq) fun q2 s₂ e₂ hq2 => ?_
    refine Wp.bind (mul_wp hq2.lin (hq.mono e₂).lin) fun q3 s₃ e₃ hq3 => ?_
    have e13 := e₁.trans (e₂.trans e₃)
    refine Wp.bind (chord_wp (l := none) (L := fun _ => 1) (hx0.mono e13) (hn0.mono e13) (hx1.mono e13) (hn1.mono e13)
      (fun _ => rfl) (hq2.mono e₃) hq3) fun c s₄ e₄ hc => ?_
    refine Wp.bind (carryOf_wp (hp.mono (e13.trans e₄)) ((hq2.mono e₃).mono e₄) (hq3.mono e₄)) fun cs s₅ e₅ hcs => ?_
    have hrl : r.length % 2 = n % 2 := by rw [hl]
    refine Wp.pure ⟨by rw [List.length_cons, hcs.1, hrl]; omega, fun j hj => ?_, ?_⟩
    · have hval : ∀ k, cq k * cq k = lvC o o 1 1 leaves k * lvC o o 1 1 leaves k ∧
          lvQ o o 1 1 k = (o 1 k).1 - (o 0 k).1 := by
        intro k
        simp only [cq, lvC, lvQ, levelQ, lvP, rp, Nat.zero_lt_one, ↓reduceIte]
        constructor
        · cases leaves <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
        · grind
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain ⟨hx, hn'⟩ := hc
        refine ⟨(hx.mono e₅).congr fun k _ => ?_, (hn'.mono e₅).congr fun k _ => ?_⟩
        all_goals
          simp only [lvR, Nat.zero_lt_one, ↓reduceIte, lvOut, levelOut, lvP, rp, Nat.add_zero, Nat.zero_add,
            Nat.mul_zero, Nat.sub_self, cq]
          cases leaves <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
      · rw [List.length_cons] at hj
        have hj' : j - 1 < cs.length := by omega
        obtain ⟨hx, hn'⟩ := hcs.2 (j - 1) hj'
        rw [show j = (j - 1) + 1 by omega, List.getD_cons_succ]
        refine ⟨hx.congr fun k _ => ?_, hn'.congr fun k _ => ?_⟩
        all_goals
          simp only [lvR, show ¬ (j - 1 + 1 < 1) by omega, ↓reduceIte, hl, (hval k).2]
          rw [(hval k).1]
    · refine (hq.mono (e₂.trans (e₃.trans (e₄.trans e₅)))).congr fun k _ => ?_
      simp only [lvQ, levelQ, lvP, rp, Nat.zero_lt_one, ↓reduceIte]; grind

/-! ## A half's tree -/

namespace HV
variable (E₀ : Nat → Nat → Fin m)

/-- The leaves: leaf `j` is `(E₀ (2 j), E₀ (2 j + 1))`. -/
def o (j k : Nat) : Fin m × Fin m := (E₀ (2 * j) k, E₀ (2 * j + 1) k)

def A := lvR (o E₀) (o E₀) 5 5 true 0 5 (o E₀ 10)
def F1 := lvQ (o E₀) (o E₀) 5 5
def Bp := lvR (A E₀) (A E₀) 3 3 false 0 3 (A E₀ 5)
def F2 := lvQ (A E₀) (A E₀) 3 3
def C := lvR (Bp E₀) (Bp E₀) 1 1 false 0 1 (Bp E₀ 2)
def F3 := lvQ (Bp E₀) (Bp E₀) 1 1
def D := lvR (C E₀) (C E₀) 1 1 false 0 1 (C E₀ 1)
def F4 := lvQ (C E₀) (C E₀) 1 1
def G2 (k : Nat) : Fin m := F1 E₀ k * icf 2 (F2 E₀ k)
def G3 (k : Nat) : Fin m := G2 E₀ k * icf 2 (F3 E₀ k)
def G4 (k : Nat) : Fin m := G3 E₀ k * icf 2 (F4 E₀ k)

end HV

/-! ## The first level in two parts -/

theorem chordF_lift (xa ma xb mb l q2 q3 h : Fin m) :
    VG.Proof.Weierstrass.chordF xa ma xb mb (l * h) (q2 * (h * h)) (q3 * (h * h * h)) =
      liftV (VG.Proof.Weierstrass.chordF xa ma xb mb l q2 q3) h := by
  simp only [VG.Proof.Weierstrass.chordF, liftV, Prod.mk.injEq]; constructor <;> grind

theorem map_getD {α : Type} (f : Nat → α) {n i : Nat} (d : α) (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

section Alg
variable (o : Nat → Nat → Fin m × Fin m) (k : Nat)

/-- The differences of `x` of the first level's pairs. -/
def dA (j k : Nat) : Fin m := (o (2 * j + 1) k).1 - (o (2 * j) k).1

theorem rp_congr (D D' : Nat → Nat → Fin m) : ∀ (a c : Nat), (∀ i, a ≤ i → i < a + c → D i k = D' i k) →
    rp D a c k = rp D' a c k
  | _, 0, _ => rfl
  | a, c + 1, h => by
    rw [rp, rp, h a (Nat.le_refl a) (by omega), rp_congr D D' (a + 1) c fun i h1 h2 => h i (by omega) (by omega)]

/-- The level's differences of `x` are the pairs'. -/
theorem rp_lv (a c : Nat) (hc : a + c ≤ 5) :
    rp (fun j k => (lvP o o 5 1 j k).1 - (lvP o o 5 0 j k).1) a c k = rp (dA o) a c k :=
  rp_congr k _ _ a c fun i _ hi => by simp only [lvP, show i < 5 by omega, ↓reduceIte, dA, Nat.add_zero]

/-- The first part's pairs: chords at the first part's scale, brought to the level's by the second's differences. -/
theorem lv1_a (j : Nat) (hj : j < 3) : lvR o o 5 5 true 0 5 (o 10) j k =
    liftV (VG.Proof.Weierstrass.chordF (o (2 * j) k).1 (o (2 * j) k).2 (o (2 * j + 1) k).1 (o (2 * j + 1) k).2
      (1 * rp (dA o) 0 j k * rp (dA o) (j + 1) (3 - 1 - j) k)
      (1 * rp (dA o) 0 3 k * (1 * rp (dA o) 0 3 k)) (1 * rp (dA o) 0 3 k * (1 * rp (dA o) 0 3 k) * (1 * rp (dA o) 0 3 k)))
      (dA o 3 k * dA o 4 k) := by
  rw [← chordF_lift]
  simp only [lvR, show j < 5 by omega, ↓reduceIte, lvOut, levelOut, Nat.zero_add]
  rw [rp_lv o k 0 5 (by omega), rp_lv o k 0 j (by omega), rp_lv o k (j + 1) (5 - 1 - j) (by omega)]
  simp only [lvP, show j < 5 by omega, ↓reduceIte, Nat.add_zero]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp only [rp, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] <;>
    generalize dA o 0 k = d0 <;> generalize dA o 1 k = d1 <;> generalize dA o 2 k = d2 <;>
    generalize dA o 3 k = d3 <;> generalize dA o 4 k = d4 <;> congr 1 <;> grind

/-- The second part's differences of `x`. -/
def dB (j k : Nat) : Fin m := (o (6 + (2 * j + 1)) k).1 - (o (6 + 2 * j) k).1

theorem rp_shift (D : Nat → Nat → Fin m) (t : Nat) : ∀ (a c : Nat), rp (fun i => D (i + t)) a c k = rp D (t + a) c k
  | _, 0 => rfl
  | a, c + 1 => by rw [rp, rp, rp_shift D t (a + 1) c, show a + t = t + a by omega, show t + (a + 1) = t + a + 1 by omega]

theorem rp_dB (a c : Nat) : rp (dB o) a c k = rp (dA o) (3 + a) c k := by
  rw [rp_congr k (dB o) (fun i => dA o (i + 3)) a c fun i _ _ => by
    simp only [dB, dA]; rw [show 2 * (i + 3) + 1 = 6 + (2 * i + 1) by omega, show 2 * (i + 3) = 6 + 2 * i by omega],
    rp_shift]

/-- The level's factor: the first part's times the second's differences. -/
theorem lv1_q : lvQ o o 5 5 k = 1 * rp (dA o) 0 3 k * rp (dB o) 0 2 k := by
  simp only [lvQ, levelQ]
  rw [rp_lv o k 0 5 (by omega), rp_dB]
  simp only [rp, Nat.reduceAdd]; grind

/-- The second part's pairs: chords over the first part's factor times the second's. -/
theorem lv1_b (j : Nat) (hj : j < 2) : lvR o o 5 5 true 0 5 (o 10) (3 + j) k =
    VG.Proof.Weierstrass.chordF (o (6 + 2 * j) k).1 (o (6 + 2 * j) k).2 (o (6 + (2 * j + 1)) k).1
      (o (6 + (2 * j + 1)) k).2
      (1 * rp (dA o) 0 3 k * rp (dB o) 0 j k * rp (dB o) (j + 1) (2 - 1 - j) k)
      (1 * rp (dA o) 0 3 k * rp (dB o) 0 2 k * (1 * rp (dA o) 0 3 k * rp (dB o) 0 2 k))
      (1 * rp (dA o) 0 3 k * rp (dB o) 0 2 k * (1 * rp (dA o) 0 3 k * rp (dB o) 0 2 k) *
        (1 * rp (dA o) 0 3 k * rp (dB o) 0 2 k)) := by
  simp only [lvR, show 3 + j < 5 by omega, ↓reduceIte, lvOut, levelOut, Nat.zero_add]
  rw [rp_lv o k 0 5 (by omega), rp_lv o k 0 (3 + j) (by omega), rp_lv o k (3 + j + 1) (5 - 1 - (3 + j)) (by omega),
    rp_dB, rp_dB, rp_dB]
  simp only [lvP, show 3 + j < 5 by omega, ↓reduceIte, Nat.add_zero]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp only [rp, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] <;>
    generalize dA o 0 k = d0 <;> generalize dA o 1 k = d1 <;> generalize dA o 2 k = d2 <;>
    generalize dA o 3 k = d3 <;> generalize dA o 4 k = d4 <;> congr 1 <;> grind

end Alg

/-- The first level of a half, in two parts, gives what one level of all eleven leaves gives. -/
theorem level1_wp {E₀ : Nat → Nat → Fin m} {s : BS} (h : ∀ v < 22, Val E₀ s v (E₀ v)) :
    Wp E₀ level1 s (fun r s' => r.1.length = 6 ∧ PtsV E₀ s' r.1 (HV.A E₀) ∧ Val E₀ s' r.2 (HV.F1 E₀)) := by
  unfold level1
  have pA : PairsV E₀ s ((List.range 6).map leaf) (fun j k => (HV.o E₀ (2 * j) k).1) (fun j k => (HV.o E₀ (2 * j) k).2)
      (fun j k => (HV.o E₀ (2 * j + 1) k).1) (fun j k => (HV.o E₀ (2 * j + 1) k).2) := by
    intro j hj
    simp only [List.length_map, List.length_range] at hj
    rw [map_getD _ _ (by omega), map_getD _ _ (by omega)]
    simp only [leaf]
    exact ⟨h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)⟩
  refine Wp.bind (levelF_wp _ true none _ _ _ _ (fun _ => 1) (by simp) pA (fun _ => rfl))
    fun ⟨sa, qa, qa2, qa3⟩ s₁ e₁ ⟨la, hqa, _, _, hca⟩ => ?_
  have pB : PairsV E₀ s₁ ((List.range 4).map fun t => leaf (6 + t)) (fun j k => (HV.o E₀ (6 + 2 * j) k).1)
      (fun j k => (HV.o E₀ (6 + 2 * j) k).2) (fun j k => (HV.o E₀ (6 + (2 * j + 1)) k).1)
      (fun j k => (HV.o E₀ (6 + (2 * j + 1)) k).2) := by
    intro j hj
    simp only [List.length_map, List.length_range] at hj
    rw [map_getD _ _ (by omega), map_getD _ _ (by omega)]
    simp only [leaf]
    exact ⟨(h _ (by omega)).mono e₁, (h _ (by omega)).mono e₁, (h _ (by omega)).mono e₁, (h _ (by omega)).mono e₁⟩
  refine Wp.bind (levelF_wp _ true (some qa) _ _ _ _ _ (by simp) pB hqa)
    fun ⟨sb, qb, q2, q3⟩ s₂ e₂ ⟨lb, hqb, hq2, hq3, hcb⟩ => ?_
  have e12 := e₁.trans e₂
  refine Wp.bind (carry_wp ((h 20 (by omega)).mono e12) ((h 21 (by omega)).mono e12) hq2 hq3) fun c s₃ e₃ hc => ?_
  have e13 := e12.trans e₃
  refine Wp.bind (lin_wp (xApart_val (a := leaf 6) (b := leaf 7) ((h 12 (by omega)).mono e13) ((h 14 (by omega)).mono e13)))
    fun h0 s₄ e₄ hh0 => ?_
  refine Wp.bind (mul_wp hh0.lin (xApart_val (a := leaf 8) (b := leaf 9) ((h 16 (by omega)).mono (e13.trans e₄))
    ((h 18 (by omega)).mono (e13.trans e₄)))) fun hb s₅ e₅ hhb => ?_
  have e25 := e₃.trans (e₄.trans e₅)
  have ha (j : Nat) (hj : j < 3) := hca j (by simp only [List.length_map, List.length_range]; omega)
  refine Wp.bind (lift_wp ((ha 0 (by omega)).1.mono (e₂.trans e25)) ((ha 0 (by omega)).2.mono (e₂.trans e25)) hhb)
    fun a0 s₆ e₆ h0' => ?_
  refine Wp.bind (lift_wp ((ha 1 (by omega)).1.mono (e₂.trans (e25.trans e₆)))
    ((ha 1 (by omega)).2.mono (e₂.trans (e25.trans e₆))) (hhb.mono e₆)) fun a1 s₇ e₇ h1' => ?_
  refine Wp.bind (lift_wp ((ha 2 (by omega)).1.mono (e₂.trans (e25.trans (e₆.trans e₇))))
    ((ha 2 (by omega)).2.mono (e₂.trans (e25.trans (e₆.trans e₇)))) ((hhb.mono e₆).mono e₇)) fun a2 s₈ e₈ h2' => ?_
  have e58 := e₆.trans (e₇.trans e₈)
  simp only [List.length_map, List.length_range] at lb
  match sb, lb, hcb with
  | [b0, b1], _, hcb =>
  refine Wp.pure ⟨rfl, fun j hj => ?_, ?_⟩
  · have hb (j : Nat) (hj : j < 2) := hcb j (by simp only [List.length_map, List.length_range]; omega)
    rcases (by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(h0'.1.mono (e₇.trans e₈)).congr fun k _ => by rw [HV.A, lv1_a _ _ 0 (by omega)]; rfl,
        (h0'.2.mono (e₇.trans e₈)).congr fun k _ => by rw [HV.A, lv1_a _ _ 0 (by omega)]; rfl⟩
    · exact ⟨(h1'.1.mono e₈).congr fun k _ => by rw [HV.A, lv1_a _ _ 1 (by omega)]; rfl,
        (h1'.2.mono e₈).congr fun k _ => by rw [HV.A, lv1_a _ _ 1 (by omega)]; rfl⟩
    · exact ⟨h2'.1.congr fun k _ => by rw [HV.A, lv1_a _ _ 2 (by omega)]; rfl,
        h2'.2.congr fun k _ => by rw [HV.A, lv1_a _ _ 2 (by omega)]; rfl⟩
    · exact ⟨((hb 0 (by omega)).1.mono (e25.trans e58)).congr fun k _ => by rw [HV.A, lv1_b _ _ 0 (by omega)]; rfl,
        ((hb 0 (by omega)).2.mono (e25.trans e58)).congr fun k _ => by rw [HV.A, lv1_b _ _ 0 (by omega)]; rfl⟩
    · exact ⟨((hb 1 (by omega)).1.mono (e25.trans e58)).congr fun k _ => by rw [HV.A, lv1_b _ _ 1 (by omega)]; rfl,
        ((hb 1 (by omega)).2.mono (e25.trans e58)).congr fun k _ => by rw [HV.A, lv1_b _ _ 1 (by omega)]; rfl⟩
    · exact ⟨(hc.1.mono ((e₄.trans e₅).trans e58)).congr fun k _ => by
          simp only [HV.A, lvR, Nat.lt_irrefl, ↓reduceIte, lvC, lv1_q]; rfl,
        (hc.2.mono ((e₄.trans e₅).trans e58)).congr fun k _ => by
          simp only [HV.A, lvR, Nat.lt_irrefl, ↓reduceIte, lvC, lv1_q]; rfl⟩
  · exact (hqb.mono (e25.trans e58)).congr fun k _ => by rw [HV.F1, lv1_q]; rfl

/-- A half's tree: the sum of a lane's eleven leaves, at the scale `G4`. -/
theorem half_wp {E₀ : Nat → Nat → Fin m} {s : BS} (h : ∀ v < 22, Val E₀ s v (E₀ v)) :
    Wp E₀ half s (fun r s' =>
      Val E₀ s' r.1.x (fun k => (HV.D E₀ 0 k).1) ∧ Val E₀ s' r.1.n (fun k => (HV.D E₀ 0 k).2) ∧
      Val E₀ s' r.2 (HV.G4 E₀)) := by
  unfold half
  refine Wp.bind (level1_wp h) fun ⟨a, f1⟩ s₁ e₁ ⟨la, pa, hf1⟩ => ?_
  refine Wp.bind (levelH_wp a false _ 6 la (by decide) pa) fun ⟨b, f2⟩ s₂ e₂ ⟨lb, pb, hf2⟩ => ?_
  refine Wp.bind (levelH_wp b false _ 3 lb (by decide) pb) fun ⟨c, f3⟩ s₃ e₃ ⟨lc, pc, hf3⟩ => ?_
  refine Wp.bind (levelH_wp c false _ 2 lc (by decide) pc) fun ⟨d, f4⟩ s₄ e₄ ⟨ld, pd, hf4⟩ => ?_
  refine Wp.bind (mul_wp (hf1.mono (e₂.trans (e₃.trans e₄))).lin (Val.linC (hf2.mono (e₃.trans e₄)) 2))
    fun g2 s₅ e₅ hg2 => ?_
  refine Wp.bind (mul_wp hg2.lin (Val.linC (hf3.mono (e₄.trans e₅)) 2)) fun g3 s₆ e₆ hg3 => ?_
  refine Wp.bind (mul_wp hg3.lin (Val.linC (hf4.mono (e₅.trans e₆)) 2)) fun g4 s₇ e₇ hg4 => ?_
  have e57 := e₅.trans (e₆.trans e₇)
  obtain ⟨hx, hn⟩ := pd 0 (by rw [ld]; decide)
  exact Wp.pure ⟨hx.mono e57, hn.mono e57, hg4⟩

/-! ## The tail -/

/-- Four times a point, whose scale is `z`, and its scale, as `quad` computes them. -/
def quadV (a : Fin m × Fin m) (z : Fin m) : (Fin m × Fin m) × Fin m :=
  (dblV (dblV a.1 a.2 (z * z)).1 (dblV a.1 a.2 (z * z)).2 (z * a.2 * (z * a.2)), z * a.2 * (dblV a.1 a.2 (z * z)).2)

theorem quad_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a : Pt} {z : Nat} {o : Nat → Fin m × Fin m} {Z : Nat → Fin m}
    (hx : Val E₀ s a.x fun k => (o k).1) (hn : Val E₀ s a.n fun k => (o k).2) (hz : Val E₀ s z Z) :
    Wp E₀ (quad a z) s (fun r s' => Val E₀ s' r.1.x (fun k => (quadV (o k) (Z k)).1.1) ∧
      Val E₀ s' r.1.n (fun k => (quadV (o k) (Z k)).1.2) ∧ Val E₀ s' r.2 (fun k => (quadV (o k) (Z k)).2)) := by
  unfold quad
  refine Wp.bind (sqr_wp hz.lin) fun c s₁ e₁ hc => ?_
  refine Wp.bind (dbl_wp (hx.mono e₁) (hn.mono e₁) hc) fun d s₂ e₂ ⟨hdx, hdn⟩ => ?_
  refine Wp.bind (mul_wp (hz.mono (e₁.trans e₂)).lin (hn.mono (e₁.trans e₂)).lin) fun z1 s₃ e₃ hz1 => ?_
  refine Wp.bind (sqr_wp hz1.lin) fun c1 s₄ e₄ hc1 => ?_
  refine Wp.bind (dbl_wp (hdx.mono (e₃.trans e₄)) (hdn.mono (e₃.trans e₄)) hc1) fun e s₅ e₅ ⟨hex, hen⟩ => ?_
  refine Wp.bind (mul_wp (hz1.mono (e₄.trans e₅)).lin (hdn.mono (e₃.trans (e₄.trans e₅))).lin) fun z2 s₆ e₆ hz2 => ?_
  exact Wp.pure ⟨hex.mono e₆, hen.mono e₆, hz2⟩

namespace Tl
variable (E₀ : Nat → Nat → Fin m)

/-- The halves' sums of lanes 0 and 2, of lanes 1 and 3, and their scales. -/
def Up := gat (fun k => (E₀ 0 k, E₀ 1 k)) (fun k => (E₀ 3 k, E₀ 4 k)) [0, 2]
def Vp := gat (fun k => (E₀ 0 k, E₀ 1 k)) (fun k => (E₀ 3 k, E₀ 4 k)) [1, 3]
def Zu (k : Nat) : Fin m := (gat (fun k => (E₀ 2 k, E₀ 2 k)) (fun k => (E₀ 5 k, E₀ 5 k)) [0, 2] k).1
def Zv (k : Nat) : Fin m := (gat (fun k => (E₀ 2 k, E₀ 2 k)) (fun k => (E₀ 5 k, E₀ 5 k)) [1, 3] k).1
/-- The second four times. -/
def Qv (k : Nat) := quadV (Vp E₀ k) (Zv E₀ k)

/-- The product of both scales, the product of the other lanes', and all of them. -/
def Pp (k : Nat) : Fin m := Zu E₀ k * (Qv E₀ k).2
def Lo := othL (Pp E₀)
def All (k : Nat) : Fin m := Pp E₀ k * Lo E₀ k
/-- Each sum at the scale `All`. -/
def U (k : Nat) : Fin m × Fin m := liftV (Up E₀ k) (Lo E₀ k * (Qv E₀ k).2)
def Vv (k : Nat) : Fin m × Fin m := liftV (Qv E₀ k).1 (Lo E₀ k * Zu E₀ k)
def d1 (k : Nat) : Fin m := (Vv E₀ k).1 - (U E₀ k).1
def H1 (k : Nat) : Fin m := d1 E₀ k * othL (d1 E₀) k
def S (k : Nat) : Fin m × Fin m := chV (U E₀ k) (Vv E₀ k) (othL (d1 E₀) k) (H1 E₀ k)
def U2 := gat (S E₀) (S E₀) [0, 2]
def V2 := gat (S E₀) (S E₀) [1, 3]
def d2 (k : Nat) : Fin m := (V2 E₀ k).1 - (U2 E₀ k).1
def H2 (k : Nat) : Fin m := d2 E₀ k * d2 E₀ (pk k)
def W (k : Nat) : Fin m × Fin m := chV (U2 E₀ k) (V2 E₀ k) (d2 E₀ (pk k)) (H2 E₀ k)
def Gg2 (k : Nat) : Fin m := All E₀ k * (H1 E₀ k + H1 E₀ k) * (H2 E₀ k + H2 E₀ k)
def Wx (k : Nat) : Fin m := (W E₀ (pk k)).1
def Wn (k : Nat) : Fin m := (W E₀ (pk k)).2
def Dd (k : Nat) : Fin m × Fin m := dblV (Wx E₀ k) (Wn E₀ k) (Gg2 E₀ k * Gg2 E₀ k)
def Tt (k : Nat) : Fin m × Fin m := liftV (W E₀ k) (Wn E₀ k)
def d3 (k : Nat) : Fin m := (Tt E₀ k).1 - (Dd E₀ k).1
def Rr (k : Nat) : Fin m × Fin m := chV (Dd E₀ k) (Tt E₀ k) 1 (d3 E₀ k)
def Zg (k : Nat) : Fin m := Gg2 E₀ k * Wn E₀ k * (d3 E₀ k + d3 E₀ k)
/-- The result, lanes 0 to 2: `(2 X Z, −N, 2 Z³)` of `r = Rr`, at the scale `Z = Zg`. -/
def fin (k : Nat) : Fin m :=
  [icf 2 ((Rr E₀ 0).1 * Zg E₀ 0), icf (-1) (Rr E₀ 0).2, icf 2 (Zg E₀ 0 * Zg E₀ 0 * Zg E₀ 0), 0].getD k 0

end Tl

/-- What the tail computes, from the rounds' sums and scales in the variables 0 to 5. -/
theorem tail_wp {E₀ : Nat → Nat → Fin m} {s : BS} (h : ∀ v < 6, Val E₀ s v (E₀ v)) :
    Wp E₀ tail s (fun r s' => Val E₀ s' r (Tl.fin E₀)) := by
  unfold tail
  refine Wp.bind (gather_wp (a := ⟨0, 1⟩) (b := ⟨3, 4⟩) (o0 := fun k => (E₀ 0 k, E₀ 1 k)) (o1 := fun k => (E₀ 3 k, E₀ 4 k))
    (h 0 (by decide)) (h 1 (by decide)) (h 3 (by decide)) (h 4 (by decide)) [0, 2] [1, 3]
    (fun i hi => (pk_lt i hi).1) (fun i hi => (pk_lt i hi).2)) fun ⟨u₀, v₀⟩ s₀ e₀ ⟨hu₀x, hu₀n, hv₀x, hv₀n⟩ => ?_
  dsimp only at hu₀x hu₀n hv₀x hv₀n ⊢
  refine Wp.bind (gather_wp (a := ⟨2, 2⟩) (b := ⟨5, 5⟩) (o0 := fun k => (E₀ 2 k, E₀ 2 k)) (o1 := fun k => (E₀ 5 k, E₀ 5 k))
    ((h 2 (by decide)).mono e₀) ((h 2 (by decide)).mono e₀) ((h 5 (by decide)).mono e₀) ((h 5 (by decide)).mono e₀) [0, 2] [1, 3]
    (fun i hi => (pk_lt i hi).1) (fun i hi => (pk_lt i hi).2)) fun ⟨zu, zv⟩ s₁ e₁ ⟨hzu, _, hzv, _⟩ => ?_
  dsimp only at hzu hzv ⊢
  replace hzu : Val E₀ s₁ zu.x (Tl.Zu E₀) := hzu
  refine Wp.bind (quad_wp (o := Tl.Vp E₀) (Z := Tl.Zv E₀) (hv₀x.mono e₁) (hv₀n.mono e₁) hzv)
    fun ⟨v₁, zv₁⟩ s₂ e₂ ⟨hv₁x, hv₁n, hzv₁⟩ => ?_
  dsimp only at hv₁x hv₁n hzv₁ ⊢
  refine Wp.bind (mul_wp (hzu.mono e₂).lin hzv₁.lin) fun p s₃ e₃ hp => ?_
  refine Wp.bind (others_wp hp) fun ⟨l, all⟩ s₄ e₄ ⟨hl, hall⟩ => ?_
  dsimp only at hl hall ⊢
  replace hl : Val E₀ s₄ l (Tl.Lo E₀) := hl
  replace hall : Val E₀ s₄ all (Tl.All E₀) := hall
  refine Wp.bind (mul_wp hl.lin (hzv₁.mono (e₃.trans e₄)).lin) fun l0 s₁' e₁' hl0 => ?_
  refine Wp.bind (mul_wp (hl.mono e₁').lin (hzu.mono (e₂.trans (e₃.trans (e₄.trans e₁')))).lin) fun l1 s₁'' e₁'' hl1 => ?_
  have eA := e₃.trans (e₄.trans (e₁'.trans e₁''))
  refine Wp.bind (lift_wp (hu₀x.mono (e₁.trans (e₂.trans eA))) (hu₀n.mono (e₁.trans (e₂.trans eA))) (hl0.mono e₁''))
    fun u s₃' e₃' ⟨hux, hun⟩ => ?_
  refine Wp.bind (lift_wp (hv₁x.mono (eA.trans e₃')) (hv₁n.mono (eA.trans e₃')) (hl1.mono e₃')) fun v s₅ e₅ ⟨hvx, hvn⟩ => ?_
  replace hux := hux.mono e₅
  replace hun := hun.mono e₅
  refine Wp.bind (joinAll_wp (oa := Tl.U E₀) (ob := Tl.Vv E₀) hux hun hvx hvn) fun ⟨sv, h1⟩ s₆ e₆ ⟨hsx, hsn, hh1⟩ => ?_
  dsimp only at hsx hsn hh1 ⊢
  refine Wp.bind (gather_wp (o0 := Tl.S E₀) (o1 := Tl.S E₀) hsx hsn hsx hsn [0, 2] [1, 3]
    (fun i hi => (pk_lt i hi).1) (fun i hi => (pk_lt i hi).2)) fun ⟨u2, v2⟩ s₇ e₇ ⟨hux2, hun2, hvx2, hvn2⟩ => ?_
  dsimp only at hux2 hun2 hvx2 hvn2 ⊢
  refine Wp.bind (joinPair_wp (oa := Tl.U2 E₀) (ob := Tl.V2 E₀) hux2 hun2 hvx2 hvn2)
    fun ⟨w, h2⟩ s₈ e₈ ⟨hwx, hwn, hh2⟩ => ?_
  dsimp only at hwx hwn hh2 ⊢
  replace hwx : Val E₀ s₈ w.x (fun k => (Tl.W E₀ k).1) := hwx
  replace hwn : Val E₀ s₈ w.n (fun k => (Tl.W E₀ k).2) := hwn
  have e38 := e₁'.trans (e₁''.trans (e₃'.trans (e₅.trans (e₆.trans (e₇.trans e₈)))))
  refine Wp.bind (mul_wp (hall.mono e38).lin (hh1.mono (e₇.trans e₈)).lin2x) fun g1 s₉ e₉ hg1 => ?_
  refine Wp.bind (mul_wp hg1.lin (hh2.mono e₉).lin2x) fun g2 s₁₀ e₁₀ hg2 => ?_
  replace hg2 : Val E₀ s₁₀ g2 (Tl.Gg2 E₀) := hg2
  refine Wp.bind (sqr_wp hg2.lin) fun c s₁₁ e₁₁ hc => ?_
  have e8_11 := e₉.trans (e₁₀.trans e₁₁)
  refine Wp.bind (lin_wp ((hwx.mono e8_11).perm 1 0 3 2 (by decide))) fun wx s₁₂ e₁₂ hwx' => ?_
  replace hwx' : Val E₀ s₁₂ wx (Tl.Wx E₀) := hwx'
  refine Wp.bind (lin_wp ((hwn.mono (e8_11.trans e₁₂)).perm 1 0 3 2 (by decide))) fun wn s₁₃ e₁₃ hwn' => ?_
  replace hwn' : Val E₀ s₁₃ wn (Tl.Wn E₀) := hwn'
  refine Wp.bind (dbl_wp (a := ⟨wx, wn⟩) (hwx'.mono e₁₃) hwn' (hc.mono (e₁₂.trans e₁₃))) fun d s₁₄ e₁₄ ⟨hdx, hdn⟩ => ?_
  replace hdx : Val E₀ s₁₄ d.x (fun k => (Tl.Dd E₀ k).1) := hdx
  replace hdn : Val E₀ s₁₄ d.n (fun k => (Tl.Dd E₀ k).2) := hdn
  refine Wp.bind (mul_wp (hg2.mono (e₁₁.trans (e₁₂.trans (e₁₃.trans e₁₄)))).lin (hwn'.mono e₁₄).lin)
    fun gn s₁₅ e₁₅ hgn => ?_
  have e8_15 := e8_11.trans (e₁₂.trans (e₁₃.trans (e₁₄.trans e₁₅)))
  refine Wp.bind (lift_wp (hwx.mono e8_15) (hwn.mono e8_15) (hwn'.mono (e₁₄.trans e₁₅))) fun t s₁₆ e₁₆ ⟨htx, htn⟩ => ?_
  replace htx : Val E₀ s₁₆ t.x (fun k => (Tl.Tt E₀ k).1) := htx
  replace htn : Val E₀ s₁₆ t.n (fun k => (Tl.Tt E₀ k).2) := htn
  have e14_16 := e₁₅.trans e₁₆
  refine Wp.bind (pairOne_wp (oa := Tl.Dd E₀) (ob := Tl.Tt E₀) (hdx.mono e14_16) (hdn.mono e14_16) htx htn)
    fun ⟨r, h3⟩ s₁₇ e₁₇ ⟨hrx, hrn, hh3⟩ => ?_
  dsimp only at hrx hrn hh3 ⊢
  replace hrx : Val E₀ s₁₇ r.x (fun k => (Tl.Rr E₀ k).1) := hrx
  replace hrn : Val E₀ s₁₇ r.n (fun k => (Tl.Rr E₀ k).2) := hrn
  refine Wp.bind (mul_wp (hgn.mono (e₁₆.trans e₁₇)).lin hh3.lin2x) fun g3 s₁₈ e₁₈ hg3 => ?_
  replace hg3 : Val E₀ s₁₈ g3 (Tl.Zg E₀) := hg3
  refine Wp.bind (sqr_wp hg3.lin) fun g3b s₁₉ e₁₉ hg3b => ?_
  refine Wp.bind (mul_wp hg3b.lin (hg3.mono e₁₉).lin) fun g3c s₂₀ e₂₀ hg3c => ?_
  have e17_20 := e₁₈.trans (e₁₉.trans e₂₀)
  refine Wp.bind (mul_wp (hrx.mono e17_20).lin (hg3.mono (e₁₉.trans e₂₀)).lin) fun xz s₂₁ e₂₁ hxz => ?_
  refine (lanes_wp _ (Tl.fin E₀) ?_).mono fun r' s' hr => hr.congr fun k hk => ?_
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    match k, hk with
    | 0, _ => exact Val.scc hxz 2 (by decide)
    | 1, _ => exact Val.scc (hrn.mono (e17_20.trans e₂₁)) (-1) (by decide)
    | 2, _ => exact Val.scc (hg3c.mono e₂₁) 2 (by decide)
    | 3, _ => exact ScVal.nil _ _
  · simp only [List.length_cons, List.length_nil, show k < 4 from hk, ↓reduceIte]

end

/-! ## As sums of points -/

section Points
open Spec.Weierstrass VG.Proof.Weierstrass
variable {C : Curve}

/-- A half's tree in lane `k`: the sum of the leaves, as `nxt` makes it, at the scale `G4`. -/
theorem half_pts (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (E₀ : Nat → Nat → Fe C) (k : Nat) (h : RoundOk (HV.o E₀) k) :
    HV.G4 E₀ k ≠ 0 ∧ Scl C (HV.D E₀ 0 k).1 (HV.D E₀ 0 k).2 (HV.G4 E₀ k) (RP (HV.o E₀) k) := by
  obtain ⟨_, hA, _⟩ := lvR_leaves hC h2 (HV.o E₀) (HV.o E₀) 11 0 k (by decide) h.c1 (fun _ hj => absurd hj (by simp))
  obtain ⟨_, hB, _⟩ := lvR_pts hC h2 (HV.A E₀) (HV.A E₀) 6 0 k (HV.F1 E₀ k) (L1 (HV.o E₀) k)
    (L1 (HV.o E₀) k) (by decide) hA (fun _ hj => absurd hj (by simp)) h.c2 (fun _ hj => absurd hj (by simp))
  obtain ⟨_, hC', _⟩ := lvR_pts hC h2 (HV.Bp E₀) (HV.Bp E₀) 3 0 k ((HV.F2 E₀ k + HV.F2 E₀ k) * HV.F1 E₀ k)
    (L2 (HV.o E₀) k) (L2 (HV.o E₀) k) (by decide) hB (fun _ hj => absurd hj (by simp)) h.c3
    (fun _ hj => absurd hj (by simp))
  obtain ⟨_, hD, _⟩ := lvR_pts hC h2 (HV.C E₀) (HV.C E₀) 2 0 k
    ((HV.F3 E₀ k + HV.F3 E₀ k) * ((HV.F2 E₀ k + HV.F2 E₀ k) * HV.F1 E₀ k))
    (L3 (HV.o E₀) k) (L3 (HV.o E₀) k) (by decide) hC' (fun _ hj => absurd hj (by simp)) h.c4
    (fun _ hj => absurd hj (by simp))
  have e : (HV.F4 E₀ k + HV.F4 E₀ k) * ((HV.F3 E₀ k + HV.F3 E₀ k) * ((HV.F2 E₀ k + HV.F2 E₀ k) * HV.F1 E₀ k)) =
      HV.G4 E₀ k := by
    simp only [HV.G4, HV.G3, HV.G2, icf_2]; grind
  have hd : Scl C (HV.D E₀ 0 k).1 (HV.D E₀ 0 k).2
      ((HV.F4 E₀ k + HV.F4 E₀ k) * ((HV.F3 E₀ k + HV.F3 E₀ k) * ((HV.F2 E₀ k + HV.F2 E₀ k) * HV.F1 E₀ k)))
      (RP (HV.o E₀) k) := hD 0 (by decide)
  rw [e] at hd
  exact ⟨hd.1, hd⟩

/-- Four times a point. -/
def quadPt (P : Point C) : Point C :=
  Spec.Weierstrass.add (Spec.Weierstrass.add P P) (Spec.Weierstrass.add P P)

/-- A doubling at its scale. -/
theorem dblV_scl (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) {x n z : Fe C} {P : Point C}
    (h : Scl C x n z P) (hy : afy P ≠ 0) :
    Scl C (dblV x n (z * z)).1 (dblV x n (z * z)).2 (z * n) (Spec.Weierstrass.add P P) := by
  obtain ⟨eP, hX, hN⟩ := scl_affine h
  have hd := dbl_scl hC ha h2 (Z := 1) (C' := z * z) (X := x) (N := n) h.1 hC.one_ne_zero hy
    (by rw [Fin.mul_one, Fin.mul_one]; exact hX) (by simp only [Fin.mul_one]; exact hN) (by simp only [Fin.mul_one])
  rw [← eP, Fin.mul_one] at hd
  rw [dblV_eq]; exact hd

theorem quadV_scl (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) {a : Fe C × Fe C} {z : Fe C}
    {P : Point C} (h : Scl C a.1 a.2 z P) (hy : afy P ≠ 0) (hy2 : afy (Spec.Weierstrass.add P P) ≠ 0) :
    Scl C (quadV a z).1.1 (quadV a z).1.2 (quadV a z).2 (quadPt P) :=
  dblV_scl hC ha h2 (dblV_scl hC ha h2 h hy) hy2

namespace TlP
variable (T0 T1 : Nat → Point C)
def PU (k : Nat) : Point C := if k < 2 then T0 ([0, 2].getD (k % 2) 0) else T1 ([0, 2].getD (k % 2) 0)
def PO (k : Nat) : Point C := if k < 2 then T0 ([1, 3].getD (k % 2) 0) else T1 ([1, 3].getD (k % 2) 0)
def PV (k : Nat) : Point C := quadPt (PO T0 T1 k)
def PS (k : Nat) : Point C := negPt (Spec.Weierstrass.add (PU T0 T1 k) (PV T0 T1 k))
def PU2 (k : Nat) : Point C := if k < 2 then PS T0 T1 ([0, 2].getD (k % 2) 0) else PS T0 T1 ([0, 2].getD (k % 2) 0)
def PV2 (k : Nat) : Point C := if k < 2 then PS T0 T1 ([1, 3].getD (k % 2) 0) else PS T0 T1 ([1, 3].getD (k % 2) 0)
/-- Lane 0: half 0's sum over all lanes; lane 1: half 1's. -/
def PW (k : Nat) : Point C := negPt (Spec.Weierstrass.add (PU2 T0 T1 k) (PV2 T0 T1 k))
/-- The comb's point, `2 A₁ + A₀`. -/
def JP : Point C := Spec.Weierstrass.add (Spec.Weierstrass.add (PW T0 T1 1) (PW T0 T1 1)) (PW T0 T1 0)
end TlP

/-- The tail's result: the point `JP` in projective coordinates, from the rounds' sums `T0`, `T1` at the scales
`E₀ 2`, `E₀ 5`, unless a chord or the doubling meets an exceptional case. -/
theorem tail_pts (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0)
    (E₀ : Nat → Nat → Fe C) (T0 T1 : Nat → Point C)
    (h0 : ∀ k < 4, Scl C (E₀ 0 k) (E₀ 1 k) (E₀ 2 k) (T0 k)) (h1 : ∀ k < 4, Scl C (E₀ 3 k) (E₀ 4 k) (E₀ 5 k) (T1 k))
    (ho1 : ∀ k < 4, afy (TlP.PO T0 T1 k) ≠ 0)
    (ho2 : ∀ k < 4, afy (Spec.Weierstrass.add (TlP.PO T0 T1 k) (TlP.PO T0 T1 k)) ≠ 0)
    (hj1 : ∀ k < 4, afx (TlP.PU T0 T1 k) ≠ afx (TlP.PV T0 T1 k))
    (hj2 : ∀ k < 2, afx (TlP.PU2 T0 T1 k) ≠ afx (TlP.PV2 T0 T1 k))
    (hy : afy (TlP.PW T0 T1 1) ≠ 0)
    (hx : afx (Spec.Weierstrass.add (TlP.PW T0 T1 1) (TlP.PW T0 T1 1)) ≠ afx (TlP.PW T0 T1 0)) :
    ∃ W : Fe C, W ≠ 0 ∧ (∀ k < 3, Tl.fin E₀ k = [afx (TlP.JP T0 T1) * W, afy (TlP.JP T0 T1) * W, W].getD k 0) ∧
      TlP.JP T0 T1 = .affine (afx (TlP.JP T0 T1)) (afy (TlP.JP T0 T1)) := by
  have gs (ks : List Nat) (hks : ∀ x ∈ ks, x < 4) (k : Nat) :
      Scl C (gat (fun k => (E₀ 0 k, E₀ 1 k)) (fun k => (E₀ 3 k, E₀ 4 k)) ks k).1
        (gat (fun k => (E₀ 0 k, E₀ 1 k)) (fun k => (E₀ 3 k, E₀ 4 k)) ks k).2
        (gat (fun k => (E₀ 2 k, E₀ 2 k)) (fun k => (E₀ 5 k, E₀ 5 k)) ks k).1
        (if k < 2 then T0 (ks.getD (k % 2) 0) else T1 (ks.getD (k % 2) 0)) := by
    unfold gat
    split
    · exact h0 _ (getD4_lt _ hks _)
    · exact h1 _ (getD4_lt _ hks _)
  have hUp : ∀ k, Scl C (Tl.Up E₀ k).1 (Tl.Up E₀ k).2 (Tl.Zu E₀ k) (TlP.PU T0 T1 k) := gs [0, 2] (by decide)
  have hVp : ∀ k, Scl C (Tl.Vp E₀ k).1 (Tl.Vp E₀ k).2 (Tl.Zv E₀ k) (TlP.PO T0 T1 k) := gs [1, 3] (by decide)
  have hQv : ∀ k < 4, Scl C (Tl.Qv E₀ k).1.1 (Tl.Qv E₀ k).1.2 (Tl.Qv E₀ k).2 (TlP.PV T0 T1 k) := fun k hk =>
    quadV_scl hC ha h2 (hVp k) (ho1 k hk) (ho2 k hk)
  have hPp : ∀ l < 4, Tl.Pp E₀ l ≠ 0 := fun l hl => hC.mul_ne_zero (hUp l).1 (hQv l hl).1
  have hLo : ∀ k, Tl.Lo E₀ k ≠ 0 := othL_ne hC hPp
  generalize hF : Tl.Pp E₀ 0 * Tl.Pp E₀ 1 * Tl.Pp E₀ 2 * Tl.Pp E₀ 3 = F
  have hAll : ∀ k < 4, Tl.All E₀ k = F := fun k hk => (othL_mul _ k hk).trans hF
  have hU : ∀ l < 4, Scl C (Tl.U E₀ l).1 (Tl.U E₀ l).2 F (TlP.PU T0 T1 l) := fun l hl => by
    have h := (hUp l).lift hC (hC.mul_ne_zero (hLo l) (hQv l hl).1)
    rwa [show Tl.Zu E₀ l * (Tl.Lo E₀ l * (Tl.Qv E₀ l).2) = F by rw [← hAll l hl]; simp only [Tl.All, Tl.Pp]; grind] at h
  have hV : ∀ l < 4, Scl C (Tl.Vv E₀ l).1 (Tl.Vv E₀ l).2 F (TlP.PV T0 T1 l) := fun l hl => by
    have h := (hQv l hl).lift hC (hC.mul_ne_zero (hLo l) (hUp l).1)
    rwa [show (Tl.Qv E₀ l).2 * (Tl.Lo E₀ l * Tl.Zu E₀ l) = F by rw [← hAll l hl]; simp only [Tl.All, Tl.Pp]; grind] at h
  -- the first join
  have hd1 : ∀ l < 4, Tl.d1 E₀ l ≠ 0 := fun l hl => scl_sub_ne hC (hU l hl) (hV l hl) (hj1 l hl)
  have hS' := fun k (hk : k < 4) => alone_pts hC h2 (othL_ne hC hd1 k) (hU k hk) (hV k hk) (hj1 k hk)
  generalize hH : Tl.d1 E₀ 0 * Tl.d1 E₀ 1 * Tl.d1 E₀ 2 * Tl.d1 E₀ 3 = H at *
  have hH1 : ∀ k < 4, Tl.H1 E₀ k = H := fun k hk => (othL_mul _ k hk).trans hH
  have hS : ∀ k < 4, Scl C (Tl.S E₀ k).1 (Tl.S E₀ k).2 ((H + H) * F) (TlP.PS T0 T1 k) := fun k hk => by
    have h := (hS' k hk).2
    have e : (Tl.Vv E₀ k).1 - (Tl.U E₀ k).1 = Tl.d1 E₀ k := rfl
    rw [e, show Tl.d1 E₀ k * othL (Tl.d1 E₀) k = H from hH1 k hk] at h
    have e2 : Tl.S E₀ k = chV (Tl.U E₀ k) (Tl.Vv E₀ k) (othL (Tl.d1 E₀) k) H := by rw [Tl.S, hH1 k hk]
    rw [e2]; exact h
  have hH0 : H ≠ 0 := by rw [← hH1 0 (by decide)]; exact (hS' 0 (by decide)).1
  generalize hF1 : (H + H) * F = F1 at hS
  have hU2 : ∀ k, Scl C (Tl.U2 E₀ k).1 (Tl.U2 E₀ k).2 F1 (TlP.PU2 T0 T1 k) := gat_scl hS hS [0, 2] (by decide)
  have hV2 : ∀ k, Scl C (Tl.V2 E₀ k).1 (Tl.V2 E₀ k).2 F1 (TlP.PV2 T0 T1 k) := gat_scl hS hS [1, 3] (by decide)
  -- the second join, lanes 0 and 1
  have hd2 : ∀ l < 2, Tl.d2 E₀ l ≠ 0 := fun l hl => scl_sub_ne hC (hU2 l) (hV2 l) (hj2 l hl)
  have hW' := fun k (hk : k < 2) => alone_pts hC h2 (L := Tl.d2 E₀ (pk k))
    (hd2 _ (by match k, hk with | 0, _ => decide | 1, _ => decide)) (hU2 k) (hV2 k) (hj2 k hk)
  generalize hH2v : Tl.d2 E₀ 0 * Tl.d2 E₀ 1 = H2 at *
  have hH2 : ∀ k < 2, Tl.H2 E₀ k = H2 := fun k hk => by
    match k, hk with
    | 0, _ => exact hH2v
    | 1, _ => rw [← hH2v]; show Tl.d2 E₀ 1 * Tl.d2 E₀ 0 = _; grind
  have hW : ∀ k < 2, Scl C (Tl.W E₀ k).1 (Tl.W E₀ k).2 ((H2 + H2) * F1) (TlP.PW T0 T1 k) := fun k hk => by
    have h := (hW' k hk).2
    have e : (Tl.V2 E₀ k).1 - (Tl.U2 E₀ k).1 = Tl.d2 E₀ k := rfl
    rw [e, show Tl.d2 E₀ k * Tl.d2 E₀ (pk k) = H2 from hH2 k hk] at h
    have e2 : Tl.W E₀ k = chV (Tl.U2 E₀ k) (Tl.V2 E₀ k) (Tl.d2 E₀ (pk k)) H2 := by rw [Tl.W, hH2 k hk]
    rw [e2]; exact h
  have hH20 : H2 ≠ 0 := by rw [← hH2 0 (by decide)]; exact (hW' 0 (by decide)).1
  generalize hF2 : (H2 + H2) * F1 = F2 at hW
  have hF2e : Tl.Gg2 E₀ 0 = F2 := by
    rw [← hF2, ← hF1, Tl.Gg2, hAll 0 (by decide), hH1 0 (by decide), hH2 0 (by decide)]; grind
  have hF20 : F2 ≠ 0 := (hW 0 (by decide)).1
  -- the doubling of lane 1's point, in lane 0
  obtain ⟨eW1, hX1, hN1⟩ := scl_affine (hW 1 (by decide))
  have hdd := dbl_scl hC ha h2 (Z := 1) (C' := Tl.Gg2 E₀ 0 * Tl.Gg2 E₀ 0) (X := Tl.Wx E₀ 0) (N := Tl.Wn E₀ 0)
    (rx := afx (TlP.PW T0 T1 1)) (ry := afy (TlP.PW T0 T1 1)) hF20 hC.one_ne_zero hy
    (by show (Tl.W E₀ 1).1 = _; rw [hX1]; grind) (by show (Tl.W E₀ 1).2 = _; rw [hN1]; grind) (by rw [hF2e]; grind)
  rw [← eW1, Fin.mul_one] at hdd
  have hDd : Scl C (Tl.Dd E₀ 0).1 (Tl.Dd E₀ 0).2 (F2 * Tl.Wn E₀ 0)
      (Spec.Weierstrass.add (TlP.PW T0 T1 1) (TlP.PW T0 T1 1)) := by
    simp only [Tl.Dd, dblV_eq]; exact hdd
  have hN0 : Tl.Wn E₀ 0 ≠ 0 := by
    intro e0
    have := hDd.1
    rw [e0] at this
    exact this (by grind)
  have hTt : Scl C (Tl.Tt E₀ 0).1 (Tl.Tt E₀ 0).2 (F2 * Tl.Wn E₀ 0) (TlP.PW T0 T1 0) :=
    (hW 0 (by decide)).lift hC hN0
  -- the last chord
  obtain ⟨hq3, hR⟩ := alone_pts hC h2 hC.one_ne_zero hDd hTt hx
  simp only [Fin.mul_one] at hq3 hR
  have hRr : Scl C (Tl.Rr E₀ 0).1 (Tl.Rr E₀ 0).2 ((Tl.d3 E₀ 0 + Tl.d3 E₀ 0) * (F2 * Tl.Wn E₀ 0))
      (negPt (TlP.JP T0 T1)) := hR
  have hZ : Tl.Zg E₀ 0 = (Tl.d3 E₀ 0 + Tl.d3 E₀ 0) * (F2 * Tl.Wn E₀ 0) := by
    rw [Tl.Zg, hF2e]; grind
  rw [← hZ] at hRr
  obtain ⟨eJ, hxJ, hnJ⟩ := scl_affine hRr
  have hZ0 : Tl.Zg E₀ 0 ≠ 0 := hRr.1
  have hJ : TlP.JP T0 T1 = .affine (afx (TlP.JP T0 T1)) (afy (TlP.JP T0 T1)) := by
    revert eJ; cases TlP.JP T0 T1 with
    | infinity => intro e; cases e
    | affine a b => intro _; rfl
  have hnx : afx (negPt (TlP.JP T0 T1)) = afx (TlP.JP T0 T1) := by rw [hJ]; rfl
  have hny : afy (negPt (TlP.JP T0 T1)) = -afy (TlP.JP T0 T1) := by rw [hJ]; rfl
  refine ⟨Tl.Zg E₀ 0 * Tl.Zg E₀ 0 * Tl.Zg E₀ 0 + Tl.Zg E₀ 0 * Tl.Zg E₀ 0 * Tl.Zg E₀ 0, ?_, fun k hk => ?_, hJ⟩
  · exact two_ne hC h2 (hC.mul_ne_zero (hC.mul_ne_zero hZ0 hZ0) hZ0)
  · match k, hk with
    | 0, _ => simp only [Tl.fin, List.getD_cons_zero, icf_2, hxJ, hnx]; grind
    | 1, _ => simp only [Tl.fin, List.getD_cons_succ, List.getD_cons_zero, icf_m1, hnJ, hny]; grind
    | 2, _ => simp only [Tl.fin, List.getD_cons_succ, List.getD_cons_zero, icf_2]

end Points

end VG.Proof.Fe48.X86_64.P521Tree8
