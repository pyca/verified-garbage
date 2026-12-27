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

end

end VG.Proof.Fe48.X86_64.P521Tree
