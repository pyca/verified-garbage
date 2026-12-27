module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree

-- separate module: the statements' values, by algebra over a field, which build in parallel with the digits' checks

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

theorem icf_m2 (x : Fin m) : icf (-2) x = -(x + x) := by
  rw [show (-2 : Int) = -1 + -1 by decide, icf_add, icf_m1]; grind

end

/-! ## The trees as sums of points -/

section Points
open Spec.Weierstrass VG.Proof.Weierstrass
variable {C : Curve}

/-- A level's points from the points `P` of a round's `n`: minus each pair's sum, then minus the point without a
pair. -/
def nxt (P : Nat → Point C) (n j : Nat) : Point C :=
  if j < n / 2 then negPt (Spec.Weierstrass.add (P (2 * j)) (P (2 * j + 1))) else negPt (P (n - 1))

theorem carry_scl_leaf {a : Fe C × Fe C} {Q : Fe C} (hQ : Q ≠ 0) :
    Scl C (carryV (Q * Q) (Q * Q * Q) a).1 (carryV (Q * Q) (Q * Q * Q) a).2 Q (negPt (.affine a.1 a.2)) :=
  ⟨hQ, a.1, -a.2, rfl, rfl, by simp only [carryV, icf_m2]; grind⟩

theorem carry_scl (hC : Law C) {a : Fe C × Fe C} {F Q : Fe C} {P : Point C} (hQ : Q + Q ≠ 0) (h : Scl C a.1 a.2 F P) :
    Scl C (carryV ((Q + Q) * (Q + Q)) ((Q + Q) * (Q + Q) * Q) a).1
      (carryV ((Q + Q) * (Q + Q)) ((Q + Q) * (Q + Q) * Q) a).2 ((Q + Q) * F) (negPt P) := by
  obtain ⟨hF, a, b, rfl, hx, hn⟩ := h
  exact ⟨hC.mul_ne_zero hQ hF, a, -b, rfl, by simp only [carryV, hx]; grind, by simp only [carryV, icf_m2, hn]; grind⟩

/-- A level of both rounds above the leaves, as points: each round's points at the scale `2 Q F`. -/
theorem lvR_pts (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (o0 o1 : Nat → Nat → Fe C × Fe C) (n0 n1 k : Nat) (F : Fe C)
    (P0 P1 : Nat → Point C) (hn : 0 < n0 / 2 + n1 / 2)
    (hp0 : ∀ j < n0, Scl C (o0 j k).1 (o0 j k).2 F (P0 j)) (hp1 : ∀ j < n1, Scl C (o1 j k).1 (o1 j k).2 F (P1 j))
    (d0 : ∀ j < n0 / 2, afx (P0 (2 * j)) ≠ afx (P0 (2 * j + 1)))
    (d1 : ∀ j < n1 / 2, afx (P1 (2 * j)) ≠ afx (P1 (2 * j + 1))) :
    lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) k ≠ 0 ∧
    (∀ j < n0 / 2 + n0 % 2,
      Scl C (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) false 0 (n0 / 2) (o0 (n0 - 1)) j k).1
        (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) false 0 (n0 / 2) (o0 (n0 - 1)) j k).2
        ((lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) k + lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) k) * F) (nxt P0 n0 j)) ∧
    (∀ j < n1 / 2 + n1 % 2,
      Scl C (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) false (n0 / 2) (n1 / 2) (o1 (n1 - 1)) j k).1
        (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) false (n0 / 2) (n1 / 2) (o1 (n1 - 1)) j k).2
        ((lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) k + lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) k) * F) (nxt P1 n1 j)) := by
  generalize hh0 : n0 / 2 = h0 at *
  generalize hN : h0 + n1 / 2 = N at *
  let Pa := fun j => if j < h0 then P0 (2 * j) else P1 (2 * (j - h0))
  let Pb := fun j => if j < h0 then P0 (2 * j + 1) else P1 (2 * (j - h0) + 1)
  obtain ⟨hQ, hL⟩ := level_pts hC h2 (fun j k => (lvP o0 o1 h0 0 j k).1) (fun j k => (lvP o0 o1 h0 0 j k).2)
    (fun j k => (lvP o0 o1 h0 1 j k).1) (fun j k => (lvP o0 o1 h0 1 j k).2) (fun _ => 1) N k F Pa Pb (by omega)
    hC.one_ne_zero
    (fun j hj => by
      simp only [lvP, Pa]
      by_cases hj0 : j < h0
      · simp only [hj0, ↓reduceIte]; exact hp0 _ (by omega)
      · simp only [hj0, ↓reduceIte]; exact hp1 _ (by omega))
    (fun j hj => by
      simp only [lvP, Pb]
      by_cases hj0 : j < h0
      · simp only [hj0, ↓reduceIte]; exact hp0 _ (by omega)
      · simp only [hj0, ↓reduceIte]; exact hp1 _ (by omega))
    (fun j hj => by
      simp only [Pa, Pb]
      by_cases hj0 : j < h0
      · simp only [hj0, ↓reduceIte]; exact d0 _ (by omega)
      · simp only [hj0, ↓reduceIte]; exact d1 _ (by omega))
  have hQ2 := two_ne hC h2 hQ
  refine ⟨hQ, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hj0 : j < h0
    · have h := hL j (by omega)
      simp only [Pa, Pb, hj0, ↓reduceIte] at h
      simp only [lvR, hj0, ↓reduceIte, Nat.zero_add, nxt, hh0]
      exact h
    · simp only [lvR, hj0, ↓reduceIte, nxt, lvC, Bool.false_eq_true, hh0]
      exact carry_scl hC hQ2 (hp0 _ (by omega))
  · by_cases hj0 : j < n1 / 2
    · have h := hL (h0 + j) (by omega)
      simp only [Pa, Pb, show ¬ h0 + j < h0 by omega, ↓reduceIte, Nat.add_sub_cancel_left] at h
      simp only [lvR, hj0, ↓reduceIte, nxt]
      exact h
    · simp only [lvR, hj0, ↓reduceIte, nxt, lvC, Bool.false_eq_true]
      exact carry_scl hC hQ2 (hp1 _ (by omega))

/-- The level of the leaves, as points: each round's points at the scale `Q`. -/
theorem lvR_leaves (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (o0 o1 : Nat → Nat → Fe C × Fe C) (n0 n1 k : Nat)
    (hn : 0 < n0 / 2 + n1 / 2)
    (d0 : ∀ j < n0 / 2, (o0 (2 * j) k).1 ≠ (o0 (2 * j + 1) k).1)
    (d1 : ∀ j < n1 / 2, (o1 (2 * j) k).1 ≠ (o1 (2 * j + 1) k).1) :
    lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) k ≠ 0 ∧
    (∀ j < n0 / 2 + n0 % 2,
      Scl C (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) true 0 (n0 / 2) (o0 (n0 - 1)) j k).1
        (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) true 0 (n0 / 2) (o0 (n0 - 1)) j k).2
        (lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) k) (nxt (fun j => .affine (o0 j k).1 (o0 j k).2) n0 j)) ∧
    (∀ j < n1 / 2 + n1 % 2,
      Scl C (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) true (n0 / 2) (n1 / 2) (o1 (n1 - 1)) j k).1
        (lvR o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) true (n0 / 2) (n1 / 2) (o1 (n1 - 1)) j k).2
        (lvQ o0 o1 (n0 / 2) (n0 / 2 + n1 / 2) k) (nxt (fun j => .affine (o1 j k).1 (o1 j k).2) n1 j)) := by
  generalize hh0 : n0 / 2 = h0 at *
  generalize hN : h0 + n1 / 2 = N at *
  obtain ⟨hQ, hL⟩ := level_leaves hC h2 (fun j k => (lvP o0 o1 h0 0 j k).1) (fun j k => (lvP o0 o1 h0 0 j k).2)
    (fun j k => (lvP o0 o1 h0 1 j k).1) (fun j k => (lvP o0 o1 h0 1 j k).2) (fun _ => 1) N k
    (fun j => .affine (lvP o0 o1 h0 0 j k).1 (lvP o0 o1 h0 0 j k).2)
    (fun j => .affine (lvP o0 o1 h0 1 j k).1 (lvP o0 o1 h0 1 j k).2) hC.one_ne_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun j hj => by
      simp only [lvP]
      by_cases hj0 : j < h0
      · simp only [hj0, ↓reduceIte, Nat.add_zero]; exact d0 _ (by omega)
      · simp only [hj0, ↓reduceIte, Nat.add_zero]; exact d1 _ (by omega))
  refine ⟨hQ, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hj0 : j < h0
    · have h := hL j (by omega)
      simp only [lvP, hj0, ↓reduceIte, Nat.add_zero] at h
      simp only [lvR, hj0, ↓reduceIte, Nat.zero_add, nxt, hh0]
      exact h
    · simp only [lvR, hj0, ↓reduceIte, nxt, lvC, hh0]
      exact carry_scl_leaf hQ
  · by_cases hj0 : j < n1 / 2
    · have h := hL (h0 + j) (by omega)
      simp only [lvP, show ¬ h0 + j < h0 by omega, ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_zero] at h
      simp only [lvR, hj0, ↓reduceIte, nxt]
      exact h
    · simp only [lvR, hj0, ↓reduceIte, nxt, lvC]
      exact carry_scl_leaf hQ

/-- A round's leaves in lane `k`, as points. -/
def LP (o : Nat → Nat → Fe C × Fe C) (k j : Nat) : Point C := .affine (o j k).1 (o j k).2
def L1 (o : Nat → Nat → Fe C × Fe C) (k : Nat) : Nat → Point C := nxt (LP o k) 11
def L2 (o : Nat → Nat → Fe C × Fe C) (k : Nat) : Nat → Point C := nxt (L1 o k) 6
def L3 (o : Nat → Nat → Fe C × Fe C) (k : Nat) : Nat → Point C := nxt (L2 o k) 3
/-- A round's tree in lane `k`: its sum of the leaves, as `nxt` makes it. -/
def RP (o : Nat → Nat → Fe C × Fe C) (k : Nat) : Point C := nxt (L3 o k) 2 0

/-- What a round's tree needs in a lane: the two points of every chord have distinct abscissas. -/
structure RoundOk (o : Nat → Nat → Fe C × Fe C) (k : Nat) : Prop where
  c1 : ∀ j < 5, (o (2 * j) k).1 ≠ (o (2 * j + 1) k).1
  c2 : ∀ j < 3, afx (L1 o k (2 * j)) ≠ afx (L1 o k (2 * j + 1))
  c3 : ∀ j < 1, afx (L2 o k (2 * j)) ≠ afx (L2 o k (2 * j + 1))
  c4 : ∀ j < 1, afx (L3 o k (2 * j)) ≠ afx (L3 o k (2 * j + 1))

/-- A lane's trees: both rounds' sums at the scale `G4`. -/
theorem tree_pts (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (E₀ : Nat → Nat → Fe C) (k : Nat)
    (h0 : RoundOk (TV.o0 E₀) k) (h1 : RoundOk (TV.o1 E₀) k) :
    TV.G4 E₀ k ≠ 0 ∧ Scl C (TV.D0 E₀ 0 k).1 (TV.D0 E₀ 0 k).2 (TV.G4 E₀ k) (RP (TV.o0 E₀) k) ∧
      Scl C (TV.D1 E₀ 0 k).1 (TV.D1 E₀ 0 k).2 (TV.G4 E₀ k) (RP (TV.o1 E₀) k) := by
  obtain ⟨hq1, hA0, hA1⟩ := lvR_leaves hC h2 (TV.o0 E₀) (TV.o1 E₀) 11 11 k (by decide) h0.c1 h1.c1
  obtain ⟨hq2, hB0, hB1⟩ := lvR_pts hC h2 (TV.A0 E₀) (TV.A1 E₀) 6 6 k (TV.F1 E₀ k) (L1 (TV.o0 E₀) k)
    (L1 (TV.o1 E₀) k) (by decide) hA0 hA1 h0.c2 h1.c2
  obtain ⟨hq3, hC0, hC1⟩ := lvR_pts hC h2 (TV.B0 E₀) (TV.B1 E₀) 3 3 k ((TV.F2 E₀ k + TV.F2 E₀ k) * TV.F1 E₀ k)
    (L2 (TV.o0 E₀) k) (L2 (TV.o1 E₀) k) (by decide) hB0 hB1 h0.c3 h1.c3
  obtain ⟨hq4, hD0, hD1⟩ := lvR_pts hC h2 (TV.C0 E₀) (TV.C1 E₀) 2 2 k
    ((TV.F3 E₀ k + TV.F3 E₀ k) * ((TV.F2 E₀ k + TV.F2 E₀ k) * TV.F1 E₀ k))
    (L3 (TV.o0 E₀) k) (L3 (TV.o1 E₀) k) (by decide) hC0 hC1 h0.c4 h1.c4
  have e : (TV.F4 E₀ k + TV.F4 E₀ k) * ((TV.F3 E₀ k + TV.F3 E₀ k) * ((TV.F2 E₀ k + TV.F2 E₀ k) * TV.F1 E₀ k)) =
      TV.G4 E₀ k := by
    simp only [TV.G4, TV.G3, TV.G2, icf_2]; grind
  have hd0 : Scl C (TV.D0 E₀ 0 k).1 (TV.D0 E₀ 0 k).2
      ((TV.F4 E₀ k + TV.F4 E₀ k) * ((TV.F3 E₀ k + TV.F3 E₀ k) * ((TV.F2 E₀ k + TV.F2 E₀ k) * TV.F1 E₀ k)))
      (RP (TV.o0 E₀) k) := hD0 0 (by decide)
  have hd1 : Scl C (TV.D1 E₀ 0 k).1 (TV.D1 E₀ 0 k).2
      ((TV.F4 E₀ k + TV.F4 E₀ k) * ((TV.F3 E₀ k + TV.F3 E₀ k) * ((TV.F2 E₀ k + TV.F2 E₀ k) * TV.F1 E₀ k)))
      (RP (TV.o1 E₀) k) := hD1 0 (by decide)
  rw [e] at hd0 hd1
  exact ⟨hd0.1, hd0, hd1⟩

theorem getD4_lt (l : List Nat) (hl : ∀ x ∈ l, x < 4) (k : Nat) : l.getD k 0 < 4 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => decide
  | some x => exact hl x (List.mem_of_getElem? h)

theorem othL_ne (hC : Law C) {f : Nat → Fe C} (h : ∀ l < 4, f l ≠ 0) (k : Nat) : othL f k ≠ 0 :=
  hC.mul_ne_zero (h _ (getD4_lt _ (by decide) _)) (hC.mul_ne_zero (h _ (getD4_lt _ (by decide) _))
    (h _ (getD4_lt _ (by decide) _)))

theorem othL_mul (f : Nat → Fe C) : ∀ k < 4, f k * othL f k = f 0 * f 1 * f 2 * f 3
  | 0, _ => by simp only [othL]; simp; grind
  | 1, _ => by simp only [othL]; simp; grind
  | 2, _ => by simp only [othL]; simp; grind
  | 3, _ => by simp only [othL]; simp; grind

theorem gat_scl {a b : Nat → Fe C × Fe C} {A B : Nat → Point C} {F : Fe C} (ha : ∀ l < 4, Scl C (a l).1 (a l).2 F (A l))
    (hb : ∀ l < 4, Scl C (b l).1 (b l).2 F (B l)) (ks : List Nat) (hks : ∀ x ∈ ks, x < 4) (k : Nat) :
    Scl C (gat a b ks k).1 (gat a b ks k).2 F
      (if k < 2 then A (ks.getD (k % 2) 0) else B (ks.getD (k % 2) 0)) := by
  unfold gat
  split
  · exact ha _ (getD4_lt _ hks _)
  · exact hb _ (getD4_lt _ hks _)

theorem icf_m3 (x : Fe C) : icf (-3) x = -(x + x + x) := by
  rw [show (-3 : Int) = -1 + -2 by decide, icf_add, icf_m1, icf_m2]; grind

theorem dblV_eq (x n c : Fe C) : dblV x n c =
    ((3 * ((x - c) * (x + c))) * (3 * ((x - c) * (x + c))) - 2 * (n * n * x),
      -((n * n) * (n * n) + 2 * ((3 * ((x - c) * (x + c))) *
        ((3 * ((x - c) * (x + c))) * (3 * ((x - c) * (x + c))) - 3 * (n * n * x))))) := by
  simp only [dblV, icf_one, icf_m1, icf_3, icf_m2, icf_m3]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> grind

namespace TVP
variable (E₀ : Nat → Nat → Fe C)
/-- Lane `l`'s sums of round 0 and round 1. -/
def T0 (l : Nat) : Point C := RP (TV.o0 E₀) l
def T1 (l : Nat) : Point C := RP (TV.o1 E₀) l
def PU (k : Nat) : Point C := if k < 2 then T0 E₀ ([0, 2].getD (k % 2) 0) else T1 E₀ ([0, 2].getD (k % 2) 0)
def PV (k : Nat) : Point C := if k < 2 then T0 E₀ ([1, 3].getD (k % 2) 0) else T1 E₀ ([1, 3].getD (k % 2) 0)
def PS (k : Nat) : Point C := negPt (Spec.Weierstrass.add (PU E₀ k) (PV E₀ k))
def PU2 (k : Nat) : Point C := if k < 2 then PS E₀ ([0, 2].getD (k % 2) 0) else PS E₀ ([0, 2].getD (k % 2) 0)
def PV2 (k : Nat) : Point C := if k < 2 then PS E₀ ([1, 3].getD (k % 2) 0) else PS E₀ ([1, 3].getD (k % 2) 0)
/-- Lane 0: round 0's sum over all lanes; lane 1: round 1's. -/
def PW (k : Nat) : Point C := negPt (Spec.Weierstrass.add (PU2 E₀ k) (PV2 E₀ k))
/-- The comb's point, `2 A₁ + A₀`. -/
def JP : Point C := Spec.Weierstrass.add (Spec.Weierstrass.add (PW E₀ 1) (PW E₀ 1)) (PW E₀ 0)
end TVP

/-- The comb's result: the point `JP` in projective coordinates, unless a chord or the doubling meets an exceptional
case. -/
theorem comb_pts (hC : Law C) (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0)
    (E₀ : Nat → Nat → Fe C) (hT : ∀ k < 4, RoundOk (TV.o0 E₀) k ∧ RoundOk (TV.o1 E₀) k)
    (hj1 : ∀ k < 4, afx (TVP.PU E₀ k) ≠ afx (TVP.PV E₀ k)) (hj2 : ∀ k < 2, afx (TVP.PU2 E₀ k) ≠ afx (TVP.PV2 E₀ k))
    (hy : afy (TVP.PW E₀ 1) ≠ 0)
    (hx : afx (Spec.Weierstrass.add (TVP.PW E₀ 1) (TVP.PW E₀ 1)) ≠ afx (TVP.PW E₀ 0)) :
    ∃ W : Fe C, W ≠ 0 ∧ (∀ k < 3, TV.fin E₀ k = [afx (TVP.JP E₀) * W, afy (TVP.JP E₀) * W, W].getD k 0) ∧
      TVP.JP E₀ = .affine (afx (TVP.JP E₀)) (afy (TVP.JP E₀)) := by
  have ht := fun k hk => tree_pts hC h2 E₀ k (hT k hk).1 (hT k hk).2
  have hG : ∀ l < 4, TV.G4 E₀ l ≠ 0 := fun l hl => (ht l hl).1
  have hLo : ∀ k, TV.Lo E₀ k ≠ 0 := othL_ne hC hG
  generalize hF : TV.G4 E₀ 0 * TV.G4 E₀ 1 * TV.G4 E₀ 2 * TV.G4 E₀ 3 = F
  have hAll : ∀ k < 4, TV.All E₀ k = F := fun k hk => (othL_mul _ k hk).trans hF
  have hP0 : ∀ l < 4, Scl C (TV.P0 E₀ l).1 (TV.P0 E₀ l).2 F (TVP.T0 E₀ l) := fun l hl => by
    have h := ((ht l hl).2.1).lift hC (hLo l)
    rwa [show TV.G4 E₀ l * TV.Lo E₀ l = F from hAll l hl] at h
  have hP1 : ∀ l < 4, Scl C (TV.P1 E₀ l).1 (TV.P1 E₀ l).2 F (TVP.T1 E₀ l) := fun l hl => by
    have h := ((ht l hl).2.2).lift hC (hLo l)
    rwa [show TV.G4 E₀ l * TV.Lo E₀ l = F from hAll l hl] at h
  have hU : ∀ k, Scl C (TV.U E₀ k).1 (TV.U E₀ k).2 F (TVP.PU E₀ k) := gat_scl hP0 hP1 [0, 2] (by decide)
  have hV : ∀ k, Scl C (TV.Vv E₀ k).1 (TV.Vv E₀ k).2 F (TVP.PV E₀ k) := gat_scl hP0 hP1 [1, 3] (by decide)
  -- the first join
  have hd1 : ∀ l < 4, TV.d1 E₀ l ≠ 0 := fun l hl => scl_sub_ne hC (hU l) (hV l) (hj1 l hl)
  have hS' := fun k (hk : k < 4) => alone_pts hC h2 (othL_ne hC hd1 k) (hU k) (hV k) (hj1 k hk)
  generalize hH : TV.d1 E₀ 0 * TV.d1 E₀ 1 * TV.d1 E₀ 2 * TV.d1 E₀ 3 = H at *
  have hH1 : ∀ k < 4, TV.H1 E₀ k = H := fun k hk => (othL_mul _ k hk).trans hH
  have hS : ∀ k < 4, Scl C (TV.S E₀ k).1 (TV.S E₀ k).2 ((H + H) * F) (TVP.PS E₀ k) := fun k hk => by
    have h := (hS' k hk).2
    have e : (TV.Vv E₀ k).1 - (TV.U E₀ k).1 = TV.d1 E₀ k := rfl
    rw [e, show TV.d1 E₀ k * othL (TV.d1 E₀) k = H from hH1 k hk] at h
    have e2 : TV.S E₀ k = chV (TV.U E₀ k) (TV.Vv E₀ k) (othL (TV.d1 E₀) k) H := by rw [TV.S, hH1 k hk]
    rw [e2]; exact h
  have hH0 : H ≠ 0 := by rw [← hH1 0 (by decide)]; exact (hS' 0 (by decide)).1
  generalize hF1 : (H + H) * F = F1 at hS
  have hU2 : ∀ k, Scl C (TV.U2 E₀ k).1 (TV.U2 E₀ k).2 F1 (TVP.PU2 E₀ k) := gat_scl hS hS [0, 2] (by decide)
  have hV2 : ∀ k, Scl C (TV.V2 E₀ k).1 (TV.V2 E₀ k).2 F1 (TVP.PV2 E₀ k) := gat_scl hS hS [1, 3] (by decide)
  -- the second join, lanes 0 and 1
  have hd2 : ∀ l < 2, TV.d2 E₀ l ≠ 0 := fun l hl => scl_sub_ne hC (hU2 l) (hV2 l) (hj2 l hl)
  have hW' := fun k (hk : k < 2) => alone_pts hC h2 (L := TV.d2 E₀ (pk k))
    (hd2 _ (by match k, hk with | 0, _ => decide | 1, _ => decide)) (hU2 k) (hV2 k) (hj2 k hk)
  generalize hH2v : TV.d2 E₀ 0 * TV.d2 E₀ 1 = H2 at *
  have hH2 : ∀ k < 2, TV.H2 E₀ k = H2 := fun k hk => by
    match k, hk with
    | 0, _ => exact hH2v
    | 1, _ => rw [← hH2v]; show TV.d2 E₀ 1 * TV.d2 E₀ 0 = _; grind
  have hW : ∀ k < 2, Scl C (TV.W E₀ k).1 (TV.W E₀ k).2 ((H2 + H2) * F1) (TVP.PW E₀ k) := fun k hk => by
    have h := (hW' k hk).2
    have e : (TV.V2 E₀ k).1 - (TV.U2 E₀ k).1 = TV.d2 E₀ k := rfl
    rw [e, show TV.d2 E₀ k * TV.d2 E₀ (pk k) = H2 from hH2 k hk] at h
    have e2 : TV.W E₀ k = chV (TV.U2 E₀ k) (TV.V2 E₀ k) (TV.d2 E₀ (pk k)) H2 := by rw [TV.W, hH2 k hk]
    rw [e2]; exact h
  have hH20 : H2 ≠ 0 := by rw [← hH2 0 (by decide)]; exact (hW' 0 (by decide)).1
  generalize hF2 : (H2 + H2) * F1 = F2 at hW
  have hF2e : TV.Gg2 E₀ 0 = F2 := by
    rw [← hF2, ← hF1, TV.Gg2, hAll 0 (by decide), hH1 0 (by decide), hH2 0 (by decide)]; grind
  have hF20 : F2 ≠ 0 := (hW 0 (by decide)).1
  -- the doubling of lane 1's point, in lane 0
  obtain ⟨eW1, hX1, hN1⟩ := scl_affine (hW 1 (by decide))
  have hdd := dbl_scl hC ha h2 (Z := 1) (C' := TV.Gg2 E₀ 0 * TV.Gg2 E₀ 0) (X := TV.Wx E₀ 0) (N := TV.Wn E₀ 0)
    (rx := afx (TVP.PW E₀ 1)) (ry := afy (TVP.PW E₀ 1)) hF20 hC.one_ne_zero hy
    (by show (TV.W E₀ 1).1 = _; rw [hX1]; grind) (by show (TV.W E₀ 1).2 = _; rw [hN1]; grind) (by rw [hF2e]; grind)
  rw [← eW1, Fin.mul_one] at hdd
  have hDd : Scl C (TV.Dd E₀ 0).1 (TV.Dd E₀ 0).2 (F2 * TV.Wn E₀ 0)
      (Spec.Weierstrass.add (TVP.PW E₀ 1) (TVP.PW E₀ 1)) := by
    simp only [TV.Dd, dblV_eq]; exact hdd
  have hN0 : TV.Wn E₀ 0 ≠ 0 := by
    intro e0
    have := hDd.1
    rw [e0] at this
    exact this (by grind)
  have hTt : Scl C (TV.Tt E₀ 0).1 (TV.Tt E₀ 0).2 (F2 * TV.Wn E₀ 0) (TVP.PW E₀ 0) :=
    (hW 0 (by decide)).lift hC hN0
  -- the last chord
  obtain ⟨hq3, hR⟩ := alone_pts hC h2 hC.one_ne_zero hDd hTt hx
  simp only [Fin.mul_one] at hq3 hR
  have hRr : Scl C (TV.Rr E₀ 0).1 (TV.Rr E₀ 0).2 ((TV.d3 E₀ 0 + TV.d3 E₀ 0) * (F2 * TV.Wn E₀ 0))
      (negPt (TVP.JP E₀)) := hR
  have hZ : TV.Zg E₀ 0 = (TV.d3 E₀ 0 + TV.d3 E₀ 0) * (F2 * TV.Wn E₀ 0) := by
    rw [TV.Zg, hF2e]; grind
  rw [← hZ] at hRr
  obtain ⟨eJ, hxJ, hnJ⟩ := scl_affine hRr
  have hZ0 : TV.Zg E₀ 0 ≠ 0 := hRr.1
  have hJ : TVP.JP E₀ = .affine (afx (TVP.JP E₀)) (afy (TVP.JP E₀)) := by
    revert eJ; cases TVP.JP E₀ with
    | infinity => intro e; cases e
    | affine a b => intro _; rfl
  have hnx : afx (negPt (TVP.JP E₀)) = afx (TVP.JP E₀) := by rw [hJ]; rfl
  have hny : afy (negPt (TVP.JP E₀)) = -afy (TVP.JP E₀) := by rw [hJ]; rfl
  refine ⟨TV.Zg E₀ 0 * TV.Zg E₀ 0 * TV.Zg E₀ 0 + TV.Zg E₀ 0 * TV.Zg E₀ 0 * TV.Zg E₀ 0, ?_, fun k hk => ?_, hJ⟩
  · exact two_ne hC h2 (hC.mul_ne_zero (hC.mul_ne_zero hZ0 hZ0) hZ0)
  · match k, hk with
    | 0, _ => simp only [TV.fin, List.getD_cons_zero, icf_2, hxJ, hnx]; grind
    | 1, _ => simp only [TV.fin, List.getD_cons_succ, List.getD_cons_zero, icf_m1, hnJ, hny]; grind
    | 2, _ => simp only [TV.fin, List.getD_cons_succ, List.getD_cons_zero, icf_2]

end Points

end VG.Proof.Fe48.X86_64.P521Tree
