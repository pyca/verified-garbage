module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree

/-!
# What the P-521 comb's statements compute

The statements of `Impl/Fe48/X86_64/P521Tree.lean`, run (`P384Tree.run`), as values: a level of both rounds
(`levelR_wp`), each round's points as a function of their index and lane, then the comb's last steps.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tree

open VG.Impl.Fe48.X86_64.P521Tree
open VG.Impl.Fe48.X86_64.P384Tree (BS CSt V sc levelF level xApart chord others lin mul sqr lanes Sc B newSt)
open VG.Proof.Fe48.X86_64.P384Tree
open VG.Impl.Fe48.X86_64.Lanes (VE)

section
variable {m : Nat} [NeZero m]

/-- `c` times a variable. -/
theorem Val.linC {E₀ : Nat → Nat → Fin m} {s : BS} {v : Nat} {f : Nat → Fin m} (h : Val E₀ s v f) (c : Int) :
    LinVal E₀ s (sc c (V v)) (fun k => icf c (f k)) :=
  ⟨tsLt_vars (by simp only [sc, V, List.map, List.mem_cons, List.not_mem_nil, or_false]; rintro t rfl; exact ⟨v, rfl, h.lt⟩),
    fun k hk => by
      show 0 + icf (c * 1) (run E₀ s.body v k) = _
      rw [Int.mul_one, h.val k hk]; grind⟩

/-- Points of a list, as values: `x` and `n` of point `j`, lane `k`. -/
def PtsV (E₀ : Nat → Nat → Fin m) (s : BS) (r : List Pt) (o : Nat → Nat → Fin m × Fin m) : Prop :=
  ∀ j < r.length, Val E₀ s (r.getD j ⟨0, 0⟩).x (fun k => (o j k).1) ∧ Val E₀ s (r.getD j ⟨0, 0⟩).n (fun k => (o j k).2)

theorem PtsV.mono {E₀ : Nat → Nat → Fin m} {s s' : BS} {r : List Pt} {o : Nat → Nat → Fin m × Fin m}
    (h : PtsV E₀ s r o) (e : Ext E₀ s s') : PtsV E₀ s' r o :=
  fun j hj => ⟨(h j hj).1.mono e, (h j hj).2.mono e⟩

/-- A point carried past a level: at the new scale, and negated. -/
def carryV (q2 q3 : Fin m) (a : Fin m × Fin m) : Fin m × Fin m := (a.1 * q2, icf (-2) a.2 * q3)

theorem carry_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a : Pt} {q2 q3 : Nat} {xa na Q2 Q3 : Nat → Fin m}
    (hx : Val E₀ s a.x xa) (hn : Val E₀ s a.n na) (h2 : Val E₀ s q2 Q2) (h3 : Val E₀ s q3 Q3) :
    Wp E₀ (carry a q2 q3) s (fun r s' => Val E₀ s' r.x (fun k => (carryV (Q2 k) (Q3 k) (xa k, na k)).1) ∧
      Val E₀ s' r.n (fun k => (carryV (Q2 k) (Q3 k) (xa k, na k)).2)) := by
  unfold carry
  refine Wp.bind (mul_wp hx.lin h2.lin) fun x s₁ e₁ hx' => ?_
  refine Wp.bind (mul_wp (Val.linC (hn.mono e₁) (-2)) (h3.mono e₁).lin) fun n s₂ e₂ hn' => ?_
  exact Wp.pure ⟨hx'.mono e₂, hn'⟩

/-! ## A level of both rounds -/

/-- Point `a` of pair `j` of a level of both rounds: round 0's pairs first (`h0` of them), then round 1's. -/
def lvP (o0 o1 : Nat → Nat → Fin m × Fin m) (h0 a j k : Nat) : Fin m × Fin m :=
  if j < h0 then o0 (2 * j + a) k else o1 (2 * (j - h0) + a) k

/-- The level's chords. -/
def lvOut (o0 o1 : Nat → Nat → Fin m × Fin m) (h0 N : Nat) (leaves : Bool) : Nat → Nat → Fin m × Fin m :=
  levelOut (fun j k => (lvP o0 o1 h0 0 j k).1) (fun j k => (lvP o0 o1 h0 0 j k).2) (fun j k => (lvP o0 o1 h0 1 j k).1)
    (fun j k => (lvP o0 o1 h0 1 j k).2) (fun _ => 1) N leaves

/-- The level's factor. -/
def lvQ (o0 o1 : Nat → Nat → Fin m × Fin m) (h0 N : Nat) : Nat → Fin m :=
  levelQ (fun j k => (lvP o0 o1 h0 0 j k).1) (fun j k => (lvP o0 o1 h0 1 j k).1) (fun _ => 1) N

/-- Its squares and cubes of the new scale over the old. -/
def lvC (o0 o1 : Nat → Nat → Fin m × Fin m) (h0 N : Nat) (leaves : Bool) (k : Nat) : Fin m :=
  if leaves then lvQ o0 o1 h0 N k else lvQ o0 o1 h0 N k + lvQ o0 o1 h0 N k

/-- A round's points after the level: its pairs' chords, from pair `base` on, then its carried point. -/
def lvR (o0 o1 : Nat → Nat → Fin m × Fin m) (h0 N : Nat) (leaves : Bool) (base h : Nat) (last : Nat → Fin m × Fin m)
    (j k : Nat) : Fin m × Fin m :=
  if j < h then lvOut o0 o1 h0 N leaves (base + j) k
  else carryV (lvC o0 o1 h0 N leaves k * lvC o0 o1 h0 N leaves k)
    (lvC o0 o1 h0 N leaves k * lvC o0 o1 h0 N leaves k * lvQ o0 o1 h0 N k) (last k)

theorem paired_length (r : List Pt) : (paired r).length = 2 * (r.length / 2) := by
  unfold paired; rw [List.length_take]; omega

theorem paired_getD (r : List Pt) {i : Nat} (hi : i < 2 * (r.length / 2)) :
    (paired r).getD i ⟨0, 0⟩ = r.getD i ⟨0, 0⟩ := by
  unfold paired
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi]

theorem getD_append_lt {α : Type} (a b : List α) (d : α) {i : Nat} (hi : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_ge {α : Type} (a b : List α) (d : α) {i : Nat} (hi : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem carryOf_wp {E₀ : Nat → Nat → Fin m} {s : BS} {r : List Pt} {q2 q3 : Nat} {o : Nat → Nat → Fin m × Fin m}
    {Q2 Q3 : Nat → Fin m} (hr : PtsV E₀ s r o) (h2 : Val E₀ s q2 Q2) (h3 : Val E₀ s q3 Q3) :
    Wp E₀ (carryOf r q2 q3) s (fun c s' => c.length = r.length % 2 ∧ ∀ j < c.length,
      Val E₀ s' (c.getD j ⟨0, 0⟩).x (fun k => (carryV (Q2 k) (Q3 k) (o (r.length - 1) k)).1) ∧
      Val E₀ s' (c.getD j ⟨0, 0⟩).n (fun k => (carryV (Q2 k) (Q3 k) (o (r.length - 1) k)).2)) := by
  unfold carryOf
  by_cases hodd : r.length % 2 = 1
  · rw [ite_eq_left hodd]
    have hl := hr (r.length - 1) (by omega)
    refine Wp.bind (carry_wp hl.1 hl.2 h2 h3) fun c s₁ _ hc => Wp.pure ⟨by rw [hodd]; rfl, fun j hj => ?_⟩
    have : j = 0 := by simp only [List.length_cons, List.length_nil] at hj; omega
    subst this
    exact hc
  · rw [ite_eq_right hodd]
    exact Wp.pure ⟨by simp only [List.length_nil]; omega, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- A level of both rounds: each round's pairs' chords at one scale, and its point without a pair carried. -/
theorem levelR_wp {E₀ : Nat → Nat → Fin m} {s : BS} (r0 r1 : List Pt) (leaves : Bool) (o0 o1 : Nat → Nat → Fin m × Fin m)
    (hN : 2 ≤ r0.length / 2 + r1.length / 2) (hp0 : PtsV E₀ s r0 o0) (hp1 : PtsV E₀ s r1 o1) :
    let h0 := r0.length / 2
    let N := h0 + r1.length / 2
    Wp E₀ (levelR r0 r1 leaves) s (fun r s' =>
      r.1.length = h0 + r0.length % 2 ∧ r.2.1.length = r1.length / 2 + r1.length % 2 ∧
      PtsV E₀ s' r.1 (lvR o0 o1 h0 N leaves 0 h0 (o0 (r0.length - 1))) ∧
      PtsV E₀ s' r.2.1 (lvR o0 o1 h0 N leaves h0 (r1.length / 2) (o1 (r1.length - 1))) ∧
      Val E₀ s' r.2.2 (lvQ o0 o1 h0 N)) := by
  intro h0 N
  have hh0 : h0 = r0.length / 2 := rfl
  have hNN : N = h0 + r1.length / 2 := rfl
  have hpl : (paired r0 ++ paired r1).length / 2 = N := by
    rw [List.length_append, paired_length, paired_length]; omega
  have hpairs : PairsV E₀ s (paired r0 ++ paired r1) (fun j k => (lvP o0 o1 h0 0 j k).1)
      (fun j k => (lvP o0 o1 h0 0 j k).2) (fun j k => (lvP o0 o1 h0 1 j k).1) (fun j k => (lvP o0 o1 h0 1 j k).2) := by
    intro j hj
    rw [hpl] at hj
    have e : ∀ a < 2, (paired r0 ++ paired r1).getD (2 * j + a) ⟨0, 0⟩ =
        if j < h0 then r0.getD (2 * j + a) ⟨0, 0⟩ else r1.getD (2 * (j - h0) + a) ⟨0, 0⟩ := by
      intro a ha
      by_cases hj0 : j < h0
      · rw [ite_eq_left hj0, getD_append_lt _ _ _ (by rw [paired_length]; omega), paired_getD _ (by omega)]
      · rw [ite_eq_right hj0, getD_append_ge _ _ _ (by rw [paired_length]; omega), paired_length,
          paired_getD _ (by omega), show 2 * j + a - 2 * (r0.length / 2) = 2 * (j - h0) + a by omega]
    have hv : ∀ a < 2, Val E₀ s ((paired r0 ++ paired r1).getD (2 * j + a) ⟨0, 0⟩).x
          (fun k => (lvP o0 o1 h0 a j k).1) ∧
        Val E₀ s ((paired r0 ++ paired r1).getD (2 * j + a) ⟨0, 0⟩).n (fun k => (lvP o0 o1 h0 a j k).2) := by
      intro a ha
      rw [e a ha]
      unfold lvP
      by_cases hj0 : j < h0
      · simp only [hj0, ↓reduceIte]; exact hp0 _ (by omega)
      · simp only [hj0, ↓reduceIte]; exact hp1 _ (by omega)
    have h0' := hv 0 (by omega); have h1' := hv 1 (by omega)
    rw [Nat.add_zero] at h0'
    exact ⟨h0'.1, h0'.2, h1'.1, h1'.2⟩
  unfold levelR
  simp only [← hh0]
  refine Wp.bind (levelF_wp _ leaves none _ _ _ _ (fun _ => 1) (by omega) hpairs (fun _ => rfl))
    fun ⟨sl, q, q2, q3⟩ s₁ e₁ hl => ?_
  obtain ⟨hlen, hq, hq2, hq3, hch⟩ := hl
  rw [hpl] at hlen hch
  simp only [hpl] at hq hq2 hq3
  refine Wp.bind (carryOf_wp (hp0.mono e₁) hq2 hq3) fun c0 s₂ e₂ hc0 => ?_
  refine Wp.bind (carryOf_wp (hp1.mono (e₁.trans e₂)) (hq2.mono e₂) (hq3.mono e₂)) fun c1 s₃ e₃ hc1 => ?_
  have e23 := e₂.trans e₃
  have hout : ∀ j < N, Val E₀ s₃ (sl.getD j ⟨0, 0⟩).x (fun k => (lvOut o0 o1 h0 N leaves j k).1) ∧
      Val E₀ s₃ (sl.getD j ⟨0, 0⟩).n (fun k => (lvOut o0 o1 h0 N leaves j k).2) := by
    intro j hj
    obtain ⟨hx, hn⟩ := hch j hj
    exact ⟨hx.mono e23, hn.mono e23⟩
  refine Wp.pure ?_
  dsimp only
  refine ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_, (hq.mono e23).congr fun k _ => rfl⟩
  · rw [List.length_append, List.length_take, hlen, hc0.1]; omega
  · rw [List.length_append, List.length_drop, hlen, hc1.1]; omega
  · have hlt : (sl.take h0).length = h0 := by rw [List.length_take, hlen]; omega
    by_cases hj0 : j < h0
    · rw [getD_append_lt _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj0,
        ← List.getD_eq_getElem?_getD]
      obtain ⟨hx, hn⟩ := hout j (by omega)
      refine ⟨hx.congr fun k _ => ?_, hn.congr fun k _ => ?_⟩ <;> simp only [lvR, hj0, ↓reduceIte, Nat.zero_add]
    · rw [getD_append_ge _ _ _ (by omega), hlt]
      rw [List.length_append, hlt] at hj
      obtain ⟨hx, hn⟩ := hc0.2 (j - h0) (by omega)
      refine ⟨(hx.mono e₃).congr fun k _ => ?_, (hn.mono e₃).congr fun k _ => ?_⟩ <;>
        simp only [lvR, hj0, ↓reduceIte, lvC, lvQ] <;> rfl
  · have hlt : (sl.drop h0).length = r1.length / 2 := by rw [List.length_drop, hlen]; omega
    by_cases hj0 : j < r1.length / 2
    · rw [getD_append_lt _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD]
      obtain ⟨hx, hn⟩ := hout (h0 + j) (by omega)
      refine ⟨hx.congr fun k _ => ?_, hn.congr fun k _ => ?_⟩ <;> simp only [lvR, hj0, ↓reduceIte]
    · rw [getD_append_ge _ _ _ (by omega), hlt]
      rw [List.length_append, hlt] at hj
      obtain ⟨hx, hn⟩ := hc1.2 (j - r1.length / 2) (by omega)
      refine ⟨hx.congr fun k _ => ?_, hn.congr fun k _ => ?_⟩ <;>
        simp only [lvR, hj0, ↓reduceIte, lvC, lvQ] <;> rfl

theorem levelR_wp' {E₀ : Nat → Nat → Fin m} {s : BS} (r0 r1 : List Pt) (leaves : Bool) (o0 o1 : Nat → Nat → Fin m × Fin m)
    (n0 n1 : Nat) (hl0 : r0.length = n0) (hl1 : r1.length = n1) (hN : 2 ≤ n0 / 2 + n1 / 2)
    (hp0 : PtsV E₀ s r0 o0) (hp1 : PtsV E₀ s r1 o1) :
    Wp E₀ (levelR r0 r1 leaves) s (fun r s' =>
      r.1.length = n0 / 2 + n0 % 2 ∧ r.2.1.length = n1 / 2 + n1 % 2 ∧
      PtsV E₀ s' r.1 (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) leaves 0 (n0 / 2) (o0 (n0 - 1))) ∧
      PtsV E₀ s' r.2.1 (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) leaves (n0 / 2) (n1 / 2) (o1 (n1 - 1))) ∧
      Val E₀ s' r.2.2 (lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2))) := by
  subst hl0 hl1
  exact levelR_wp r0 r1 leaves o0 o1 hN hp0 hp1

/-! ## The trees -/

namespace TV
variable (E₀ : Nat → Nat → Fin m)

/-- The leaves of round 0 and of round 1: leaf `i` is `(E₀ (2 i), E₀ (2 i + 1))`, round 1's from leaf 11. -/
def o0 (j k : Nat) : Fin m × Fin m := (E₀ (2 * j) k, E₀ (2 * j + 1) k)
def o1 (j k : Nat) : Fin m × Fin m := (E₀ (2 * (11 + j)) k, E₀ (2 * (11 + j) + 1) k)

def A0 := lvR (o0 E₀) (o1 E₀) 5 10 true 0 5 (o0 E₀ 10)
def A1 := lvR (o0 E₀) (o1 E₀) 5 10 true 5 5 (o1 E₀ 10)
def F1 := lvQ (o0 E₀) (o1 E₀) 5 10
def B0 := lvR (A0 E₀) (A1 E₀) 3 6 false 0 3 (A0 E₀ 5)
def B1 := lvR (A0 E₀) (A1 E₀) 3 6 false 3 3 (A1 E₀ 5)
def F2 := lvQ (A0 E₀) (A1 E₀) 3 6
def C0 := lvR (B0 E₀) (B1 E₀) 1 2 false 0 1 (B0 E₀ 2)
def C1 := lvR (B0 E₀) (B1 E₀) 1 2 false 1 1 (B1 E₀ 2)
def F3 := lvQ (B0 E₀) (B1 E₀) 1 2
def D0 := lvR (C0 E₀) (C1 E₀) 1 2 false 0 1 (C0 E₀ 1)
def D1 := lvR (C0 E₀) (C1 E₀) 1 2 false 1 1 (C1 E₀ 1)
def F4 := lvQ (C0 E₀) (C1 E₀) 1 2
def G2 (k : Nat) : Fin m := F1 E₀ k * icf 2 (F2 E₀ k)
def G3 (k : Nat) : Fin m := G2 E₀ k * icf 2 (F3 E₀ k)
def G4 (k : Nat) : Fin m := G3 E₀ k * icf 2 (F4 E₀ k)

end TV

theorem leaves_ptsV {E₀ : Nat → Nat → Fin m} {s : BS} (h : ∀ v < 44, Val E₀ s v (E₀ v)) (base : Nat) (hb : base ≤ 11)
    (o : Nat → Nat → Fin m × Fin m) (ho : ∀ j k, o j k = (E₀ (2 * (base + j)) k, E₀ (2 * (base + j) + 1) k)) :
    PtsV E₀ s ((List.range 11).map fun t => leaf (base + t)) o := by
  intro j hj
  simp only [List.length_map, List.length_range] at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some, leaf, ho]
  exact ⟨h _ (by omega), h _ (by omega)⟩

/-- The trees: each round's sum of a lane's combs, at the scale `G4`. -/
theorem trees_wp {E₀ : Nat → Nat → Fin m} {s : BS} (h : ∀ v < 44, Val E₀ s v (E₀ v)) :
    Wp E₀ trees s (fun r s' =>
      Val E₀ s' r.1.x (fun k => (TV.D0 E₀ 0 k).1) ∧ Val E₀ s' r.1.n (fun k => (TV.D0 E₀ 0 k).2) ∧
      Val E₀ s' r.2.1.x (fun k => (TV.D1 E₀ 0 k).1) ∧ Val E₀ s' r.2.1.n (fun k => (TV.D1 E₀ 0 k).2) ∧
      Val E₀ s' r.2.2 (TV.G4 E₀)) := by
  unfold trees
  have hp0 := leaves_ptsV h 0 (by decide) (TV.o0 E₀) fun j k => by simp only [TV.o0, Nat.zero_add]
  have hp1 := leaves_ptsV h 11 (by decide) (TV.o1 E₀) fun j k => rfl
  simp only [Nat.zero_add] at hp0
  refine Wp.bind (levelR_wp' _ _ true _ _ 11 11 (by simp) (by simp) (by decide) hp0 hp1)
    fun ⟨a0, a1, f1⟩ s₁ e₁ ⟨la0, la1, pa0, pa1, hf1⟩ => ?_
  refine Wp.bind (levelR_wp' a0 a1 false _ _ 6 6 la0 la1 (by decide) pa0 pa1)
    fun ⟨b0, b1, f2⟩ s₂ e₂ ⟨lb0, lb1, pb0, pb1, hf2⟩ => ?_
  refine Wp.bind (levelR_wp' b0 b1 false _ _ 3 3 lb0 lb1 (by decide) pb0 pb1)
    fun ⟨c0, c1, f3⟩ s₃ e₃ ⟨lc0, lc1, pc0, pc1, hf3⟩ => ?_
  refine Wp.bind (levelR_wp' c0 c1 false _ _ 2 2 lc0 lc1 (by decide) pc0 pc1)
    fun ⟨d0, d1, f4⟩ s₄ e₄ ⟨ld0, ld1, pd0, pd1, hf4⟩ => ?_
  refine Wp.bind (mul_wp (hf1.mono (e₂.trans (e₃.trans e₄))).lin (Val.linC (hf2.mono (e₃.trans e₄)) 2))
    fun g2 s₅ e₅ hg2 => ?_
  refine Wp.bind (mul_wp hg2.lin (Val.linC (hf3.mono (e₄.trans e₅)) 2)) fun g3 s₆ e₆ hg3 => ?_
  refine Wp.bind (mul_wp hg3.lin (Val.linC (hf4.mono (e₅.trans e₆)) 2)) fun g4 s₇ e₇ hg4 => ?_
  have e57 := e₅.trans (e₆.trans e₇)
  obtain ⟨hx0, hn0⟩ := pd0 0 (by rw [ld0]; decide)
  obtain ⟨hx1, hn1⟩ := pd1 0 (by rw [ld1]; decide)
  exact Wp.pure ⟨hx0.mono e57, hn0.mono e57, hx1.mono e57, hn1.mono e57, hg4⟩

/-! ## The comb's last steps -/

/-- `a` at the scale `l` times its own. -/
def liftV (a : Fin m × Fin m) (l : Fin m) : Fin m × Fin m := (a.1 * (l * l), a.2 * (l * l * l))

theorem lift_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a : Pt} {l : Nat} {xa na L : Nat → Fin m}
    (hx : Val E₀ s a.x xa) (hn : Val E₀ s a.n na) (hl : Val E₀ s l L) :
    Wp E₀ (lift a l) s (fun r s' => Val E₀ s' r.x (fun k => (liftV (xa k, na k) (L k)).1) ∧
      Val E₀ s' r.n (fun k => (liftV (xa k, na k) (L k)).2)) := by
  unfold lift
  refine Wp.bind (sqr_wp hl.lin) fun l2 s₁ e₁ h2 => ?_
  refine Wp.bind (mul_wp h2.lin (hl.mono e₁).lin) fun l3 s₂ e₂ h3 => ?_
  refine Wp.bind (mul_wp (hx.mono (e₁.trans e₂)).lin (h2.mono e₂).lin) fun x s₃ e₃ hx' => ?_
  refine Wp.bind (mul_wp (hn.mono (e₁.trans (e₂.trans e₃))).lin (h3.mono e₃).lin) fun n s₄ e₄ hn' => ?_
  exact Wp.pure ⟨hx'.mono e₄, hn'⟩

/-- Lanes `ks` of `a` (lanes 0 and 1) and of `b` (lanes 2 and 3). -/
def gat (a b : Nat → Fin m × Fin m) (ks : List Nat) (k : Nat) : Fin m × Fin m :=
  if k < 2 then a (ks.getD (k % 2) 0) else b (ks.getD (k % 2) 0)

theorem gather_sel_wp {E₀ : Nat → Nat → Fin m} {s : BS} {v w : Nat} {fv fw : Nat → Fin m} (hv : Val E₀ s v fv)
    (hw : Val E₀ s w fw) (ks : List Nat) (hks : ∀ i < 2, ks.getD i 0 < 4) :
    Wp E₀ (lanes ((List.range 4).map fun k => [(if k < 2 then v else w, ks.getD (k % 2) 0, 1)])) s
      (fun r s' => Val E₀ s' r (fun k => if k < 2 then fv (ks.getD (k % 2) 0) else fw (ks.getD (k % 2) 0))) := by
  refine (lanes_wp _ (fun k => if k < 2 then fv (ks.getD (k % 2) 0) else fw (ks.getD (k % 2) 0)) ?_).mono
    fun r s' h => h.congr fun k hk => ?_
  · intro k hk
    simp only [List.length_map, List.length_range] at hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    by_cases h2 : k < 2
    · simp only [h2, ↓reduceIte]; exact hv.sc (hks _ (by omega))
    · simp only [h2, ↓reduceIte]; exact hw.sc (hks _ (by omega))
  · simp only [List.length_map, List.length_range, hk, ↓reduceIte]

theorem gather_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a b : Pt} {o0 o1 : Nat → Fin m × Fin m}
    (hax : Val E₀ s a.x fun k => (o0 k).1) (han : Val E₀ s a.n fun k => (o0 k).2)
    (hbx : Val E₀ s b.x fun k => (o1 k).1) (hbn : Val E₀ s b.n fun k => (o1 k).2) (ka kb : List Nat)
    (hka : ∀ i < 2, ka.getD i 0 < 4) (hkb : ∀ i < 2, kb.getD i 0 < 4) :
    Wp E₀ (gather a b ka kb) s (fun r s' =>
      Val E₀ s' r.1.x (fun k => (gat o0 o1 ka k).1) ∧ Val E₀ s' r.1.n (fun k => (gat o0 o1 ka k).2) ∧
      Val E₀ s' r.2.x (fun k => (gat o0 o1 kb k).1) ∧ Val E₀ s' r.2.n (fun k => (gat o0 o1 kb k).2)) := by
  unfold gather
  dsimp only
  refine Wp.bind (gather_sel_wp hax hbx ka hka) fun ax s₁ e₁ h1 => ?_
  refine Wp.bind (gather_sel_wp (han.mono e₁) (hbn.mono e₁) ka hka) fun an s₂ e₂ h2 => ?_
  refine Wp.bind (gather_sel_wp (hax.mono (e₁.trans e₂)) (hbx.mono (e₁.trans e₂)) kb hkb) fun bx s₃ e₃ h3 => ?_
  have e13 := e₁.trans (e₂.trans e₃)
  refine Wp.bind (gather_sel_wp (han.mono e13) (hbn.mono e13) kb hkb) fun bn s₄ e₄ h4 => ?_
  refine Wp.pure ⟨(h1.mono (e₂.trans (e₃.trans e₄))).congr fun k _ => ?_, (h2.mono (e₃.trans e₄)).congr fun k _ => ?_,
    (h3.mono e₄).congr fun k _ => ?_, h4.congr fun k _ => ?_⟩ <;>
    simp only [gat] <;> split <;> rfl

/-- Lanes of `others`: the product of the other lanes' values. -/
def othL (f : Nat → Fin m) (k : Nat) : Fin m :=
  f ([1, 0, 3, 2].getD k 0) * (f ([2, 3, 0, 1].getD k 0) * f ([1, 0, 3, 2].getD ([2, 3, 0, 1].getD k 0) 0))

/-- The chord of lanes `a` and `b` with the factor `l`, and the new scale's factor `q`. -/
def chV (a b : Fin m × Fin m) (l q : Fin m) : Fin m × Fin m :=
  VG.Proof.Weierstrass.chordF a.1 a.2 b.1 b.2 l ((q + q) * (q + q)) ((q + q) * (q + q) * q)

theorem joinAll_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a b : Pt} {oa ob : Nat → Fin m × Fin m}
    (hax : Val E₀ s a.x fun k => (oa k).1) (han : Val E₀ s a.n fun k => (oa k).2)
    (hbx : Val E₀ s b.x fun k => (ob k).1) (hbn : Val E₀ s b.n fun k => (ob k).2) :
    let d := fun k => (ob k).1 - (oa k).1
    Wp E₀ (joinAll a b) s (fun r s' =>
      Val E₀ s' r.1.x (fun k => (chV (oa k) (ob k) (othL d k) (d k * othL d k)).1) ∧
      Val E₀ s' r.1.n (fun k => (chV (oa k) (ob k) (othL d k) (d k * othL d k)).2) ∧
      Val E₀ s' r.2 (fun k => d k * othL d k)) := by
  intro d
  unfold joinAll
  refine Wp.bind (lin_wp (xApart_val hax hbx)) fun dv s₁ e₁ hd => ?_
  refine Wp.bind (others_wp hd) fun ⟨l, q⟩ s₂ e₂ ⟨hl, hq⟩ => ?_
  dsimp only at hl hq ⊢
  refine Wp.bind (sqr_wp hq.lin2x) fun q2 s₃ e₃ hq2 => ?_
  refine Wp.bind (mul_wp hq2.lin (hq.mono e₃).lin) fun q3 s₄ e₄ hq3 => ?_
  have e14 := e₁.trans (e₂.trans (e₃.trans e₄))
  refine Wp.bind (chord_wp (l := some l) (hax.mono e14) (han.mono e14) (hbx.mono e14) (hbn.mono e14)
    (hl.mono (e₃.trans e₄)) (hq2.mono e₄) hq3) fun r s₅ e₅ hr => ?_
  exact Wp.pure ⟨hr.1, hr.2, hq.mono (e₃.trans (e₄.trans e₅))⟩

/-- Lane `k`'s partner, `k` with its low bit flipped. -/
def pk (k : Nat) : Nat := [1, 0, 3, 2].getD k 0

theorem joinPair_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a b : Pt} {oa ob : Nat → Fin m × Fin m}
    (hax : Val E₀ s a.x fun k => (oa k).1) (han : Val E₀ s a.n fun k => (oa k).2)
    (hbx : Val E₀ s b.x fun k => (ob k).1) (hbn : Val E₀ s b.n fun k => (ob k).2) :
    let d := fun k => (ob k).1 - (oa k).1
    Wp E₀ (joinPair a b) s (fun r s' =>
      Val E₀ s' r.1.x (fun k => (chV (oa k) (ob k) (d (pk k)) (d k * d (pk k))).1) ∧
      Val E₀ s' r.1.n (fun k => (chV (oa k) (ob k) (d (pk k)) (d k * d (pk k))).2) ∧
      Val E₀ s' r.2 (fun k => d k * d (pk k))) := by
  intro d
  unfold joinPair
  refine Wp.bind (lin_wp (xApart_val hax hbx)) fun dv s₁ e₁ hd => ?_
  refine Wp.bind (lin_wp (hd.perm 1 0 3 2 (by decide))) fun l s₂ e₂ hl => ?_
  refine Wp.bind (mul_wp (hd.mono e₂).lin hl.lin) fun q s₃ e₃ hq => ?_
  refine Wp.bind (sqr_wp hq.lin2x) fun q2 s₄ e₄ hq2 => ?_
  refine Wp.bind (mul_wp hq2.lin (hq.mono e₄).lin) fun q3 s₅ e₅ hq3 => ?_
  have e15 := e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))
  refine Wp.bind (chord_wp (l := some l) (hax.mono e15) (han.mono e15) (hbx.mono e15) (hbn.mono e15)
    (hl.mono (e₃.trans (e₄.trans e₅))) (hq2.mono e₅) hq3) fun r s₆ e₆ hr => ?_
  exact Wp.pure ⟨hr.1, hr.2, hq.mono (e₄.trans (e₅.trans e₆))⟩

/-- The double of `(x, n)` whose scale's square is `c` (curve coefficient `-3`), as `dbl` computes it. -/
def dblV (x n c : Fin m) : Fin m × Fin m :=
  let t := (icf 1 x + icf (-1) c) * (icf 1 x + icf 1 c)
  let mm := icf 3 t * icf 3 t
  let n2 := n * n
  let nx := n2 * x
  (icf 1 mm + icf (-2) nx, icf (-1) (n2 * n2) + icf (-2) (icf 3 t * (icf 1 mm + icf (-3) nx)))

theorem dbl_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a : Pt} {c : Nat} {xa na C : Nat → Fin m}
    (hx : Val E₀ s a.x xa) (hn : Val E₀ s a.n na) (hc : Val E₀ s c C) :
    Wp E₀ (dbl a c) s (fun r s' => Val E₀ s' r.x (fun k => (dblV (xa k) (na k) (C k)).1) ∧
      Val E₀ s' r.n (fun k => (dblV (xa k) (na k) (C k)).2)) := by
  unfold dbl
  refine Wp.bind (mul_wp (hx.lin2 hc 1 (-1)) (hx.lin2 hc 1 1)) fun t s₁ e₁ ht => ?_
  refine Wp.bind (sqr_wp (Val.linC ht 3)) fun mm s₂ e₂ hmm => ?_
  refine Wp.bind (sqr_wp (hn.mono (e₁.trans e₂)).lin) fun n2 s₃ e₃ hn2 => ?_
  refine Wp.bind (mul_wp hn2.lin (hx.mono (e₁.trans (e₂.trans e₃))).lin) fun nx s₄ e₄ hnx => ?_
  refine Wp.bind (lin_wp ((hmm.mono (e₃.trans e₄)).lin2 hnx 1 (-2))) fun X s₅ e₅ hX => ?_
  refine Wp.bind (sqr_wp (hn2.mono (e₄.trans e₅)).lin) fun n4 s₆ e₆ hn4 => ?_
  refine Wp.bind (lin_wp ((hmm.mono (e₃.trans (e₄.trans (e₅.trans e₆)))).lin2 (hnx.mono (e₅.trans e₆)) 1 (-3)))
    fun u s₇ e₇ hu => ?_
  refine Wp.bind (mul_wp (Val.linC (ht.mono (e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans e₇)))))) 3) hu.lin)
    fun mu s₈ e₈ hmu => ?_
  refine Wp.bind (lin_wp ((hn4.mono (e₇.trans e₈)).lin2 hmu (-1) (-2))) fun N s₉ e₉ hN => ?_
  exact Wp.pure ⟨hX.mono (e₆.trans (e₇.trans (e₈.trans e₉))), hN⟩

/-- Minus `a + b` at one scale: `chordF` with no factor, and the new scale's factor. -/
theorem pairOne_wp {E₀ : Nat → Nat → Fin m} {s : BS} {a b : Pt} {oa ob : Nat → Fin m × Fin m}
    (hax : Val E₀ s a.x fun k => (oa k).1) (han : Val E₀ s a.n fun k => (oa k).2)
    (hbx : Val E₀ s b.x fun k => (ob k).1) (hbn : Val E₀ s b.n fun k => (ob k).2) :
    let d := fun k => (ob k).1 - (oa k).1
    Wp E₀ (pairOne a b) s (fun r s' =>
      Val E₀ s' r.1.x (fun k => (chV (oa k) (ob k) 1 (d k)).1) ∧
      Val E₀ s' r.1.n (fun k => (chV (oa k) (ob k) 1 (d k)).2) ∧ Val E₀ s' r.2 d) := by
  intro d
  unfold pairOne
  refine Wp.bind (lin_wp (xApart_val hax hbx)) fun q s₁ e₁ hq => ?_
  refine Wp.bind (sqr_wp hq.lin2x) fun q2 s₂ e₂ hq2 => ?_
  refine Wp.bind (mul_wp hq2.lin (hq.mono e₂).lin) fun q3 s₃ e₃ hq3 => ?_
  have e13 := e₁.trans (e₂.trans e₃)
  refine Wp.bind (chord_wp (l := none) (L := fun _ => 1) (hax.mono e13) (han.mono e13) (hbx.mono e13) (hbn.mono e13)
    (fun _ => rfl) (hq2.mono e₃) hq3) fun r s₄ e₄ hr => ?_
  exact Wp.pure ⟨hr.1, hr.2, hq.mono (e₂.trans (e₃.trans e₄))⟩

theorem Val.scc {E₀ : Nat → Nat → Fin m} {s : BS} {v : Nat} {f : Nat → Fin m} (h : Val E₀ s v f) (c : Int) {j : Nat}
    (hj : j < 4) : ScVal E₀ s [(v, j, c)] (icf c (f j)) :=
  ⟨fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; exact h.lt,
    by show 0 + icf c _ = _; rw [h.val j hj]; grind⟩

namespace TV
variable (E₀ : Nat → Nat → Fin m)

def Lo := othL (G4 E₀)
def All (k : Nat) : Fin m := G4 E₀ k * Lo E₀ k
def P0 (k : Nat) : Fin m × Fin m := liftV (D0 E₀ 0 k) (Lo E₀ k)
def P1 (k : Nat) : Fin m × Fin m := liftV (D1 E₀ 0 k) (Lo E₀ k)
def U := gat (P0 E₀) (P1 E₀) [0, 2]
def Vv := gat (P0 E₀) (P1 E₀) [1, 3]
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
/-- The comb's result, lanes 0 to 2: `(2 X Z, −N, 2 Z³)` of `r = Rr`, at the scale `Z = Zg`. -/
def fin (k : Nat) : Fin m :=
  [icf 2 ((Rr E₀ 0).1 * Zg E₀ 0), icf (-1) (Rr E₀ 0).2, icf 2 (Zg E₀ 0 * Zg E₀ 0 * Zg E₀ 0), 0].getD k 0

end TV

theorem pk_lt : ∀ i < 2, [0, 2].getD i 0 < 4 ∧ [1, 3].getD i 0 < 4 := by decide

/-- What the comb computes, from the leaves in the variables 0 to 43. -/
theorem comb_wp {E₀ : Nat → Nat → Fin m} {s : BS} (h : ∀ v < 44, Val E₀ s v (E₀ v)) :
    Wp E₀ comb s (fun r s' => Val E₀ s' r (TV.fin E₀)) := by
  unfold comb
  refine Wp.bind (trees_wp h) fun ⟨a0, a1, f⟩ s₁ e₁ ⟨hx0, hn0, hx1, hn1, hf⟩ => ?_
  dsimp only at hx0 hn0 hx1 hn1 hf ⊢
  refine Wp.bind (others_wp hf) fun ⟨l, all⟩ s₂ e₂ ⟨hl, hall⟩ => ?_
  dsimp only at hl hall ⊢
  replace hl : Val E₀ s₂ l (TV.Lo E₀) := hl
  replace hall : Val E₀ s₂ all (TV.All E₀) := hall
  refine Wp.bind (lift_wp (hx0.mono e₂) (hn0.mono e₂) hl) fun p0 s₃ e₃ ⟨hp0x, hp0n⟩ => ?_
  refine Wp.bind (lift_wp (hx1.mono (e₂.trans e₃)) (hn1.mono (e₂.trans e₃)) (hl.mono e₃))
    fun p1 s₄ e₄ ⟨hp1x, hp1n⟩ => ?_
  refine Wp.bind (gather_wp (o0 := TV.P0 E₀) (o1 := TV.P1 E₀) (hp0x.mono e₄) (hp0n.mono e₄) hp1x hp1n [0, 2] [1, 3]
    (fun i hi => (pk_lt i hi).1) (fun i hi => (pk_lt i hi).2)) fun ⟨u, v⟩ s₅ e₅ ⟨hux, hun, hvx, hvn⟩ => ?_
  dsimp only at hux hun hvx hvn ⊢
  refine Wp.bind (joinAll_wp (oa := TV.U E₀) (ob := TV.Vv E₀) hux hun hvx hvn) fun ⟨sv, h1⟩ s₆ e₆ ⟨hsx, hsn, hh1⟩ => ?_
  dsimp only at hsx hsn hh1 ⊢
  refine Wp.bind (gather_wp (o0 := TV.S E₀) (o1 := TV.S E₀) hsx hsn hsx hsn [0, 2] [1, 3]
    (fun i hi => (pk_lt i hi).1) (fun i hi => (pk_lt i hi).2)) fun ⟨u2, v2⟩ s₇ e₇ ⟨hux2, hun2, hvx2, hvn2⟩ => ?_
  dsimp only at hux2 hun2 hvx2 hvn2 ⊢
  refine Wp.bind (joinPair_wp (oa := TV.U2 E₀) (ob := TV.V2 E₀) hux2 hun2 hvx2 hvn2)
    fun ⟨w, h2⟩ s₈ e₈ ⟨hwx, hwn, hh2⟩ => ?_
  dsimp only at hwx hwn hh2 ⊢
  replace hwx : Val E₀ s₈ w.x (fun k => (TV.W E₀ k).1) := hwx
  replace hwn : Val E₀ s₈ w.n (fun k => (TV.W E₀ k).2) := hwn
  have e38 := e₃.trans (e₄.trans (e₅.trans (e₆.trans (e₇.trans e₈))))
  refine Wp.bind (mul_wp (hall.mono e38).lin (hh1.mono (e₇.trans e₈)).lin2x) fun g1 s₉ e₉ hg1 => ?_
  refine Wp.bind (mul_wp hg1.lin (hh2.mono e₉).lin2x) fun g2 s₁₀ e₁₀ hg2 => ?_
  replace hg2 : Val E₀ s₁₀ g2 (TV.Gg2 E₀) := hg2
  refine Wp.bind (sqr_wp hg2.lin) fun c s₁₁ e₁₁ hc => ?_
  have e8_11 := e₉.trans (e₁₀.trans e₁₁)
  refine Wp.bind (lin_wp ((hwx.mono e8_11).perm 1 0 3 2 (by decide))) fun wx s₁₂ e₁₂ hwx' => ?_
  replace hwx' : Val E₀ s₁₂ wx (TV.Wx E₀) := hwx'
  refine Wp.bind (lin_wp ((hwn.mono (e8_11.trans e₁₂)).perm 1 0 3 2 (by decide))) fun wn s₁₃ e₁₃ hwn' => ?_
  replace hwn' : Val E₀ s₁₃ wn (TV.Wn E₀) := hwn'
  refine Wp.bind (dbl_wp (a := ⟨wx, wn⟩) (hwx'.mono e₁₃) hwn' (hc.mono (e₁₂.trans e₁₃))) fun d s₁₄ e₁₄ ⟨hdx, hdn⟩ => ?_
  replace hdx : Val E₀ s₁₄ d.x (fun k => (TV.Dd E₀ k).1) := hdx
  replace hdn : Val E₀ s₁₄ d.n (fun k => (TV.Dd E₀ k).2) := hdn
  refine Wp.bind (mul_wp (hg2.mono (e₁₁.trans (e₁₂.trans (e₁₃.trans e₁₄)))).lin (hwn'.mono e₁₄).lin)
    fun gn s₁₅ e₁₅ hgn => ?_
  have e8_15 := e8_11.trans (e₁₂.trans (e₁₃.trans (e₁₄.trans e₁₅)))
  refine Wp.bind (lift_wp (hwx.mono e8_15) (hwn.mono e8_15) (hwn'.mono (e₁₄.trans e₁₅))) fun t s₁₆ e₁₆ ⟨htx, htn⟩ => ?_
  replace htx : Val E₀ s₁₆ t.x (fun k => (TV.Tt E₀ k).1) := htx
  replace htn : Val E₀ s₁₆ t.n (fun k => (TV.Tt E₀ k).2) := htn
  have e14_16 := e₁₅.trans e₁₆
  refine Wp.bind (pairOne_wp (oa := TV.Dd E₀) (ob := TV.Tt E₀) (hdx.mono e14_16) (hdn.mono e14_16) htx htn)
    fun ⟨r, h3⟩ s₁₇ e₁₇ ⟨hrx, hrn, hh3⟩ => ?_
  dsimp only at hrx hrn hh3 ⊢
  replace hrx : Val E₀ s₁₇ r.x (fun k => (TV.Rr E₀ k).1) := hrx
  replace hrn : Val E₀ s₁₇ r.n (fun k => (TV.Rr E₀ k).2) := hrn
  refine Wp.bind (mul_wp (hgn.mono (e₁₆.trans e₁₇)).lin hh3.lin2x) fun g3 s₁₈ e₁₈ hg3 => ?_
  replace hg3 : Val E₀ s₁₈ g3 (TV.Zg E₀) := hg3
  refine Wp.bind (sqr_wp hg3.lin) fun g3b s₁₉ e₁₉ hg3b => ?_
  refine Wp.bind (mul_wp hg3b.lin (hg3.mono e₁₉).lin) fun g3c s₂₀ e₂₀ hg3c => ?_
  have e17_20 := e₁₈.trans (e₁₉.trans e₂₀)
  refine Wp.bind (mul_wp (hrx.mono e17_20).lin (hg3.mono (e₁₉.trans e₂₀)).lin) fun xz s₂₁ e₂₁ hxz => ?_
  refine (lanes_wp _ (TV.fin E₀) ?_).mono fun r' s' hr => hr.congr fun k hk => ?_
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    match k, hk with
    | 0, _ => exact Val.scc hxz 2 (by decide)
    | 1, _ => exact Val.scc (hrn.mono (e17_20.trans e₂₁)) (-1) (by decide)
    | 2, _ => exact Val.scc (hg3c.mono e₂₁) 2 (by decide)
    | 3, _ => exact ScVal.nil _ _
  · simp only [List.length_cons, List.length_nil, show k < 4 from hk, ↓reduceIte]

end

end VG.Proof.Fe48.X86_64.P521Tree
