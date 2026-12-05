module

public import VerifiedGarbage.Proof.MlDsa.Pack.Hint2
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-DSA: `HintBitPack`, 16 coefficients at a time, for every target

What an implementation needs that finds the 1s of a hint with a mask of 16
coefficients, one bit in 4 (`Rem`), and stores their positions one by one,
always at least one for a mask. The byte at the index may then hold anything
(`YMem`), so the counts are kept in a register (`CN`), and written last, with
that byte zeroed (`end_mem`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Pack

open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem (bytesAt_eq)

private theorem ifp {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := ite_eq_left h
private theorem ifn {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := ite_eq_right h

/-! ## Bytes -/

/-- Byte `u` of an array of bytes. -/
abbrev bat (a : Array Byte) (u : Nat) : Byte := a[u]?.getD 0

theorem bat_set (a : Array Byte) (v : Byte) {t : Nat} (ht : t < a.size) (u : Nat) :
    bat (a.set! t v) u = if u = t then v else bat a u := by
  simp only [bat, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ht, ↓reduceIte]
  by_cases h : t = u
  · rw [ifp h, ifp h.symm, Option.getD_some]
  · rw [ifn h, ifn (Ne.symm h)]

/-- A byte stored at `y + t`. -/
theorem mem_idx {m : Mem} {y : Addr} {t u N : Nat} (v : Byte) (ht : t < N) (hu : u < N) (hN : N < 2 ^ 64) :
    (m.writeW (y + BitVec.ofNat 64 t) v) (y + BitVec.ofNat 64 u) = if u = t then v else m (y + BitVec.ofNat 64 u) := by
  rw [VG.WriteBytes.writeW8_apply]
  by_cases h : u = t
  · rw [ifp (by rw [h]), ifp h]
  · rw [ifn (Offset.add_ofNat_ne _ (by omega_using [hu, hN]) (by omega_using [ht, hN]) h), ifn h]

/-- `w` bytes stored at `y + d`. -/
theorem mem_word {m : Mem} {y : Addr} {w d u N : Nat} (v : BitVec (8 * w)) (hd : d + w ≤ N) (hu : u < N) (hN : N < 2 ^ 64) :
    (m.write (y + BitVec.ofNat 64 d) w v) (y + BitVec.ofNat 64 u) =
      if d ≤ u ∧ u < d + w then v.extractLsb' (8 * (u - d)) 8 else m (y + BitVec.ofNat 64 u) := by
  have e : (y + BitVec.ofNat 64 u - (y + BitVec.ofNat 64 d)).toNat = (2 ^ 64 - d + u) % 2 ^ 64 := by
    rw [show y + BitVec.ofNat 64 u - (y + BitVec.ofNat 64 d) = BitVec.ofNat 64 u - BitVec.ofNat 64 d by bv_omega]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_using [hd, hu, hN]
  simp only [Mem.write, e]
  by_cases h : d ≤ u ∧ u < d + w
  · have e' : (2 ^ 64 - d + u) % 2 ^ 64 = u - d := by omega_using [h, hu, hN]
    rw [ifp (by rw [e']; omega_using [h]), ifp h, e']
  · rw [ifn (by omega_using [h, hd, hu, hN]), ifn h]

/-- 16 bytes of zeros stored at `y + d`. -/
theorem zero16 {m : Mem} {y : Addr} {N d : Nat} {p : Nat → Prop} (hN : N < 2 ^ 64) (hd : d + 16 ≤ N)
    (h : ∀ u < N, p u → m (y + BitVec.ofNat 64 u) = 0) :
    ∀ u < N, (p u ∨ d ≤ u ∧ u < d + 16) →
      (m.writeW (y + BitVec.ofNat 64 d) (0 : BitVec 128)) (y + BitVec.ofNat 64 u) = 0 := fun u hu hp => by
  refine (mem_word (w := 16) _ hd hu hN).trans ?_
  by_cases hr : d ≤ u ∧ u < d + 16
  · rw [ifp hr]; exact BitVec.extractLsb'_zero ..
  · rw [ifn hr]; exact h u hu (hp.resolve_right hr)

/-- The lowest bit of `x`, and the others. -/
theorem lowBit {x : BitVec 64} {l : Nat} (hl : l < 64) (h1 : x.getLsbD l = true) (h0 : ∀ i < l, x.getLsbD i = false) :
    (∀ i < 64, (x - 1 &&& x).getLsbD i = (x.getLsbD i && decide (i ≠ l))) ∧ x ^^^ (x - 1 &&& x) = BitVec.twoPow 64 l := by
  have hx0 : 2 ^ l ∣ x.toNat := by
    refine Nat.dvd_of_mod_eq_zero (Nat.eq_of_testBit_eq fun i => ?_)
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases h : i < l
    · rw [← BitVec.getLsbD, h0 i h, Bool.and_false]
    · rw [decide_eq_false h, Bool.false_and]
  obtain ⟨u, hu⟩ := hx0
  have hodd : u % 2 = 1 := by
    have : x.toNat.testBit l = true := h1
    rw [hu, Nat.testBit_two_pow_mul, decide_eq_true (Nat.le_refl l), Bool.true_and, Nat.sub_self, Nat.testBit_zero] at this
    simpa using this
  have hp := Nat.two_pow_pos l
  have hm : (x - 1).toNat = 2 ^ l * (u - 1) + (2 ^ l - 1) := by
    have : 2 ^ l * u = 2 ^ l * (u - 1) + 2 ^ l := by
      rw [← Nat.mul_succ]; congr 1; omega_arith
    rw [BitVec.toNat_sub]
    have := x.isLt
    rw [show (1 : BitVec 64).toNat = 1 from rfl]
    omega_arith
  have hb : ∀ i, (x - 1 &&& x).getLsbD i = (x.getLsbD i && decide (i ≠ l)) := fun i => by
    rw [BitVec.getLsbD_and, BitVec.getLsbD, hm, Nat.testBit_two_pow_mul_add _ (Nat.sub_lt hp Nat.one_pos)]
    by_cases h : i < l
    · rw [h0 i h, Bool.and_false, Bool.false_and]
    · rw [ite_eq_right h, Bool.and_comm]
      by_cases e : i = l
      · subst e; rw [Nat.sub_self, Nat.testBit_zero]; simp; omega_arith
      · rw [decide_eq_true e, Bool.and_true, BitVec.getLsbD, hu, Nat.testBit_two_pow_mul, decide_eq_true (by omega_arith), Bool.true_and]
        have e1 : i - l = (i - l - 1) + 1 := by omega_arith
        rw [e1, Nat.testBit_succ, Nat.testBit_succ, show (u - 1) / 2 = u / 2 by omega_arith, Bool.and_self]
  refine ⟨fun i _ => hb i, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  rw [BitVec.getLsbD_xor, hb, BitVec.getLsbD_twoPow, decide_eq_true hl, Bool.true_and]
  by_cases e : i = l
  · subst e; rw [h1]; simp
  · simp [e, Ne.symm e]

/-- The first number from `m` with a property. -/
theorem first_of (p : Nat → Bool) (m : Nat) : ∀ d, (∀ c, m ≤ c → c < m + d → p c = false) ∨
    ∃ c, m ≤ c ∧ c < m + d ∧ p c = true ∧ ∀ c', m ≤ c' → c' < c → p c' = false
  | 0 => .inl fun c h h' => absurd h' (Nat.not_lt.mpr h)
  | d + 1 => by
    rcases first_of p m d with h | ⟨c, h1, h2, h3, h4⟩
    · cases hp : p (m + d)
      · refine .inl fun c h1 h2 => ?_
        by_cases e : c = m + d
        · rw [e, hp]
        · exact h c h1 (by omega_using [h2, e])
      · exact .inr ⟨m + d, by omega_using [], by omega_using [], hp, h⟩
    · exact .inr ⟨c, h1, by omega_using [h2], h3, h4⟩

/-! ## What the spec's state holds -/

/-- A hint of one of the parameter sets. -/
structure HOk (ω k : Nat) (H : List (Vector Bool n)) : Prop where
  len : H.length = k
  ones : hintOnes H ≤ ω
  k4 : 4 ≤ k
  k8 : k ≤ 8
  lo : 48 ≤ ω + k
  hi : ω ≤ 80

/-- Coefficient `j` of polynomial `i`. -/
abbrev hbit (H : List (Vector Bool n)) (i j : Nat) : Bool := (H.getD i noHint)[j]!

section
variable {ω k : Nat} {H : List (Vector Bool n)}

/-- What the spec's array holds after `i` polynomials and some coefficients: zeros from the index up to `ω`, and the
counts of the `i` polynomials. -/
structure Arr (ω k : Nat) (H : List (Vector Bool n)) (i : Nat) (a : Array Byte × Nat) : Prop where
  size : a.1.size = ω + k
  zero : ∀ u, a.2 ≤ u → u < ω → bat a.1 u = 0
  cnt : ∀ t < i, bat a.1 (ω + t) = BitVec.ofNat 8 (hpS ω k H (t + 1)).2

theorem hpT_step (i j : Nat) :
    hpT ω k H i (j + 1) = if hbit H i j then ((hpT ω k H i j).1.set! (hpT ω k H i j).2 (BitVec.ofNat 8 j), (hpT ω k H i j).2 + 1)
      else hpT ω k H i j := by
  rw [hpT_succ, hpStep]

/-- Coefficients that are 0 change nothing. -/
theorem hpT_skip {i a : Nat} : ∀ b, a ≤ b → (∀ j, a ≤ j → j < b → hbit H i j = false) → hpT ω k H i b = hpT ω k H i a
  | 0, h, _ => by rw [Nat.le_zero.mp h]
  | b + 1, hd, h => by
    by_cases e : a = b + 1
    · rw [e]
    · rw [hpT_step, ifn (by rw [h _ (by omega_using [hd, e]) (Nat.lt_succ_self _)]; decide)]
      exact hpT_skip b (by omega_using [hd, e]) fun j h1 h2 => h j h1 (Nat.lt_succ_of_lt h2)

variable (ho : HOk ω k H)
include ho

theorem HOk.idx_lt {i j : Nat} (hi : i < k) (hj : j < 256) (h1 : hbit H i j = true) : (hpT ω k H i j).2 < ω :=
  hpT_idx_lt ho.len ho.ones hi hj h1

theorem HOk.idx_le {i j : Nat} (hi : i < k) (hj : j ≤ 256) : (hpT ω k H i j).2 ≤ ω := by
  have h : onesBefore H i n ≤ hintOnes H := onesBefore_n_le ho.len hi
  have h' : onesBefore H i j ≤ onesBefore H i n := Nat.add_le_add_left (count_mono _ hj) _
  have := ho.ones
  rw [hpT_idx]; omega_using [h, h', this]

theorem HOk.idxS_le : ∀ {i : Nat}, i ≤ k → (hpS ω k H i).2 ≤ ω
  | 0, _ => Nat.zero_le _
  | i + 1, h => by rw [hpS_succ]; exact ho.idx_le h (Nat.le_refl _)

theorem HOk.arrT {i : Nat} (hi : i < k) (h0 : Arr ω k H i (hpS ω k H i)) : ∀ j ≤ 256, Arr ω k H i (hpT ω k H i j)
  | 0, _ => by rw [hpT_zero]; exact h0
  | j + 1, hj => by
    have ih := HOk.arrT hi h0 j (by omega_using [hj])
    rw [hpT_step]
    by_cases h1 : hbit H i j = true
    · have hlt := ho.idx_lt hi hj h1
      have hs : (hpT ω k H i j).2 < (hpT ω k H i j).1.size := by rw [ih.size]; omega_using [hlt]
      rw [ifp h1]
      refine ⟨by simpa using ih.size, fun u h h' => ?_, fun t ht => ?_⟩
      · dsimp only at h ⊢
        rw [bat_set _ _ hs, ifn (by omega_using [h])]; exact ih.zero u (by omega_using [h]) h'
      · dsimp only
        rw [bat_set _ _ hs, ifn (by omega_using [hlt])]; exact ih.cnt t ht
    · rw [ifn h1]; exact ih

theorem HOk.arrS : ∀ i ≤ k, Arr ω k H i (hpS ω k H i)
  | 0, _ => by
    refine ⟨?_, fun u _ h => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · show (Array.replicate _ _).size = _; rw [Array.size_replicate]
    · show ((Array.replicate (ω + k) (0 : Byte))[u]?).getD 0 = 0
      rw [Array.getElem?_replicate]; split <;> rfl
  | i + 1, hi => by
    have ih := ho.arrT hi (HOk.arrS i (by omega_using [hi])) 256 (Nat.le_refl _)
    have hle := ho.idx_le hi (Nat.le_refl 256)
    have hs : ω + i < (hpT ω k H i n).1.size := by
      have : (hpT ω k H i n).1.size = _ := ih.size
      rw [this]; omega_using [hi]
    have e := hpS_succ ω k H i
    refine ⟨by rw [e]; simpa using ih.size, fun u h h' => ?_, fun t ht => ?_⟩
    · rw [e] at h ⊢; dsimp only at h ⊢
      rw [bat_set _ _ hs, ifn (by omega_using [h'])]; exact ih.zero u h h'
    · by_cases ht' : t = i
      · subst ht'; rw [e]; dsimp only; rw [bat_set _ _ hs, ifp rfl]
      · conv => lhs; rw [e]
        dsimp only
        rw [bat_set _ _ hs, ifn (by omega_using [ht'])]; exact ih.cnt t (by omega_using [ht, ht'])

omit ho

/-! ## The positions of a group -/

/-- The `ω + k` bytes at `y`, at coefficient `j` of polynomial `i`: the byte at the index may hold anything, and the
counts are not written yet. -/
structure YMem (ω k : Nat) (H : List (Vector Bool n)) (y : Addr) (i j : Nat) (m : Mem) : Prop where
  lo : ∀ u < (hpT ω k H i j).2, m (y + BitVec.ofNat 64 u) = bat (hpT ω k H i j).1 u
  hi : ∀ u, (hpT ω k H i j).2 < u → u < ω + k → m (y + BitVec.ofNat 64 u) = 0

/-- `x` has bit `4 c` for each coefficient `c` from `m` of the 16 from `j₀` that is 1. -/
def Rem (H : List (Vector Bool n)) (i j₀ m : Nat) (x : BitVec 64) : Prop :=
  ∀ r < 64, x.getLsbD r = (decide (r % 4 = 0) && (decide (m ≤ r / 4) && hbit H i (j₀ + r / 4)))

/-- A hint's 16 coefficients from `j₀` have no 1 from `m` if `x` is 0. -/
theorem Rem.zero {i j₀ m : Nat} {x : BitVec 64} (hR : Rem H i j₀ m x) (hx : x = 0#64) {j : Nat} (h : j₀ + m ≤ j) (h' : j < j₀ + 16) :
    hbit H i j = false := by
  have := hR (4 * (j - j₀)) (by omega_using [h, h'])
  rw [hx, BitVec.getLsbD_zero, decide_eq_true (show 4 * (j - j₀) % 4 = 0 by omega_using []),
    show 4 * (j - j₀) / 4 = j - j₀ by omega_using [], decide_eq_true (show m ≤ j - j₀ by omega_using [h]),
    Bool.true_and, Bool.true_and, show j₀ + (j - j₀) = j by omega_using [h]] at this
  exact this.symm

include ho in
/-- The position of the lowest bit of a mask `x`, stored at the index: `m'` is the coefficient after it, or 16 if it was the
last bit. A mask without any bits stores a byte that does not count. -/
theorem HOk.pos {y : Addr} {i j₀ m : Nat} (hi : i < k) (hj : j₀ + 16 ≤ 256) (hm : m < 16) {M M' : Mem} {x : BitVec 64}
    {v : Byte} (hY : YMem ω k H y i (j₀ + m) M) (hR : Rem H i j₀ m x)
    (hM : M' = M.writeW (y + BitVec.ofNat 64 (hpT ω k H i (j₀ + m)).2) v)
    (hv : ∀ c < 16, x.getLsbD (4 * c) = true → (∀ r < 4 * c, x.getLsbD r = false) → v = BitVec.ofNat 8 (j₀ + c)) :
    ∃ m', m < m' ∧ m' ≤ 16 ∧ (x - 1 &&& x = 0#64 ↔ m' = 16) ∧ YMem ω k H y i (j₀ + m') M' ∧ Rem H i j₀ m' (x - 1 &&& x) ∧
      (hpT ω k H i (j₀ + m')).2 = (hpT ω k H i (j₀ + m)).2 + if x = 0#64 then 0 else 1 := by
  have hk4 := ho.k4; have hk8 := ho.k8; have hω := ho.hi
  have hle : (hpT ω k H i (j₀ + m)).2 < ω + k := by
    have := ho.idx_le hi (show j₀ + m ≤ 256 by omega_using [hj, hm]); omega_using [this, hk4]
  have hmem : ∀ u < ω + k, M' (y + BitVec.ofNat 64 u) = if u = (hpT ω k H i (j₀ + m)).2 then v
      else M (y + BitVec.ofNat 64 u) := fun u hu => by
    rw [hM]; exact mem_idx _ hle hu (by omega_using [hk8, hω])
  by_cases hx : x = 0#64
  · -- Nothing is left.
    have e : x - 1 &&& x = 0#64 := by rw [hx, BitVec.and_zero]
    have eT : hpT ω k H i (j₀ + 16) = hpT ω k H i (j₀ + m) :=
      hpT_skip _ (by omega_using [hm]) fun j h h' => hR.zero hx h h'
    refine ⟨16, hm, Nat.le_refl _, ⟨fun _ => rfl, fun _ => e⟩, ⟨?_, ?_⟩, fun r hr => ?_, by rw [eT, ifp hx]; rfl⟩
    · rw [eT]; intro u hu
      rw [hmem u (by omega_using [hu, hle]), ifn (by omega_using [hu])]; exact hY.lo u hu
    · rw [eT]; intro u hu hu'
      rw [hmem u hu', ifn (by omega_using [hu])]; exact hY.hi u hu hu'
    · rw [e, BitVec.getLsbD_zero, decide_eq_false (show ¬ 16 ≤ r / 4 by omega_using [hr]), Bool.false_and, Bool.and_false]
  · rcases first_of (fun c => hbit H i (j₀ + c)) m (16 - m) with h0 | ⟨c, h1, h2, h3, h4⟩
    · refine absurd (BitVec.eq_of_getLsbD_eq fun r hr => ?_) hx
      rw [hR r hr, BitVec.getLsbD_zero]
      by_cases h : m ≤ r / 4
      · rw [h0 (r / 4) h (by omega_using [hr, hm]), Bool.and_false, Bool.and_false]
      · rw [decide_eq_false h, Bool.false_and, Bool.and_false]
    -- Coefficient `c` is the lowest.
    have hc : c < 16 := by omega_using [h2, hm]
    have b1 : x.getLsbD (4 * c) = true := by
      rw [hR _ (by omega_using [hc]), show 4 * c / 4 = c by omega_using [], h3, decide_eq_true h1,
        decide_eq_true (show 4 * c % 4 = 0 by omega_using [])]; rfl
    have b0 : ∀ r < 4 * c, x.getLsbD r = false := fun r hr => by
      rw [hR r (by omega_using [hr, hc])]
      by_cases h : m ≤ r / 4
      · rw [h4 (r / 4) h (by omega_using [hr]), Bool.and_false, Bool.and_false]
      · rw [decide_eq_false h, Bool.false_and, Bool.and_false]
    have ha := (lowBit (show 4 * c < 64 by omega_using [hc]) b1 b0).1
    have eT : hpT ω k H i (j₀ + c) = hpT ω k H i (j₀ + m) := hpT_skip _ (by omega_using [h1]) fun j h h' => by
      have := h4 (j - j₀) (by omega_using [h]) (by omega_using [h, h'])
      rwa [show j₀ + (j - j₀) = j by omega_using [h]] at this
    have eS := hpT_step (ω := ω) (k := k) (H := H) i (j₀ + c)
    rw [ifp h3, eT] at eS
    have hsz : (hpT ω k H i (j₀ + m)).2 < (hpT ω k H i (j₀ + m)).1.size := by
      rw [(ho.arrT hi (ho.arrS i (by omega_using [hi])) (j₀ + m) (by omega_using [hj, hm])).size]; exact hle
    have hY' : YMem ω k H y i (j₀ + (c + 1)) M' := by
      refine ⟨?_, ?_⟩
      · rw [← Nat.add_assoc, eS]; intro u hu
        dsimp only at hu ⊢
        rw [hmem u (by omega_using [hu, hle]), bat_set _ _ hsz]
        by_cases e : u = (hpT ω k H i (j₀ + m)).2
        · rw [ifp e, ifp e]; exact hv c hc b1 b0
        · rw [ifn e, ifn e]; exact hY.lo u (by omega_using [hu, e])
      · rw [← Nat.add_assoc, eS]; intro u hu hu'
        dsimp only at hu
        rw [hmem u hu', ifn (by omega_using [hu])]; exact hY.hi u (by omega_using [hu]) hu'
    have hR' : Rem H i j₀ (c + 1) (x - 1 &&& x) := fun r hr => by
      rw [ha r hr, hR r hr]
      by_cases h : r % 4 = 0
      · rw [decide_eq_true h, Bool.true_and, Bool.true_and]
        by_cases h' : r / 4 < c
        · rw [decide_eq_false (show ¬ c + 1 ≤ r / 4 by omega_using [h']), Bool.false_and]
          by_cases h'' : m ≤ r / 4
          · rw [h4 _ h'' h', Bool.and_false, Bool.false_and]
          · rw [decide_eq_false h'', Bool.false_and, Bool.false_and]
        · rw [decide_eq_true (show m ≤ r / 4 by omega_using [h', h1]), Bool.true_and, Bool.and_comm]
          congr 1
          rw [decide_eq_decide]; omega_using [h, h']
      · rw [decide_eq_false h, Bool.false_and, Bool.false_and, Bool.false_and]
    have hi' : (hpT ω k H i (j₀ + (c + 1))).2 = (hpT ω k H i (j₀ + m)).2 + if x = 0#64 then 0 else 1 := by
      rw [← Nat.add_assoc, eS, ifn hx]
    by_cases hz : x - 1 &&& x = 0#64
    · have eT' : hpT ω k H i (j₀ + 16) = hpT ω k H i (j₀ + (c + 1)) :=
        hpT_skip _ (by omega_using [hc]) fun j h h' => hR'.zero hz h h'
      refine ⟨16, hm, Nat.le_refl _, ⟨fun _ => rfl, fun _ => hz⟩, ⟨by rw [eT']; exact hY'.lo, by rw [eT']; exact hY'.hi⟩, fun r hr => ?_,
        by rw [eT']; exact hi'⟩
      rw [hz, BitVec.getLsbD_zero, decide_eq_false (show ¬ 16 ≤ r / 4 by omega_using [hr]), Bool.false_and, Bool.and_false]
    · refine ⟨c + 1, by omega_using [h1], hc, ⟨fun h => absurd h hz, fun h16 => ?_⟩, hY', hR', hi'⟩
      refine absurd (BitVec.eq_of_getLsbD_eq fun r hr => ?_) hz
      rw [hR' r hr, decide_eq_false (show ¬ c + 1 ≤ r / 4 by omega_using [h16, hr]), Bool.false_and, Bool.and_false,
        BitVec.getLsbD_zero]

include ho in
/-- After a polynomial. -/
theorem HOk.next {y : Addr} {i : Nat} (hi : i < k) {M : Mem} (hY : YMem ω k H y i 256 M) : YMem ω k H y (i + 1) 0 M := by
  have hle := ho.idx_le hi (Nat.le_refl 256)
  have hsz : ω + i < (hpT ω k H i 256).1.size := by
    rw [(ho.arrT hi (ho.arrS i (by omega_using [hi])) 256 (Nat.le_refl _)).size]; omega_using [hi]
  have eS : (hpS ω k H (i + 1)).2 = (hpT ω k H i 256).2 := by rw [hpS_succ]
  refine ⟨?_, ?_⟩
  · rw [hpT_zero, eS]; intro u hu
    rw [hpS_succ]
    have hb := bat_set (hpT ω k H i 256).1 (BitVec.ofNat 8 (hpT ω k H i 256).2) hsz u
    rw [ifn (by omega_using [hu, hle])] at hb
    exact (hY.lo u hu).trans hb.symm
  · rw [hpT_zero, eS]; exact hY.hi

/-! ## The counts -/

/-- The counts of the first `i` polynomials are the last `i` bytes of `v`, and its others are 0. -/
def CN (ω k : Nat) (H : List (Vector Bool n)) (i : Nat) (v : BitVec 64) : Prop :=
  ∀ b < 8, v.extractLsb' (8 * b) 8 = if b + i < 8 then 0#8 else BitVec.ofNat 8 (hpS ω k H (b + i - 8 + 1)).2

theorem cn_zero : CN ω k H 0 0 := fun b hb => by rw [ifp (by omega_using [hb])]; exact BitVec.extractLsb'_zero ..

/-- The next count becomes the last byte, and the others move down by one. -/
theorem cn_step {i : Nat} (hi : i < 8) {v v' : BitVec 64} (h : CN ω k H i v)
    (hv : v.extractLsb' 0 8 = 0#8 → ∀ b < 8, v'.extractLsb' (8 * b) 8 =
      if b < 7 then v.extractLsb' (8 * (b + 1)) 8 else BitVec.ofNat 8 (hpS ω k H (i + 1)).2) : CN ω k H (i + 1) v' := fun b hb => by
  have h0 := h 0 (by decide)
  rw [ifp (by omega_using [hi]), Nat.mul_zero] at h0
  rw [hv h0 b hb]
  by_cases h7 : b < 7
  · rw [ifp h7, h (b + 1) (by omega_using [h7]), show b + 1 + i = b + (i + 1) by omega_using []]
  · have hb7 : b = 7 := by omega_using [hb, h7]
    subst hb7
    rw [ifn h7, ifn (by omega_using []), show 7 + (i + 1) - 8 + 1 = i + 1 by omega_using []]

include ho in
/-- The end: the byte at the index, which is past the last position, is 0 again, and the counts are the last `k` bytes. -/
theorem HOk.fin {y : Addr} {M : Mem} (hY : YMem ω k H y k 0 M) {v : BitVec 64} (hC : CN ω k H k v) :
    bytesAt (((M.writeW (y + BitVec.ofNat 64 (hpS ω k H k).2) (0 : Byte))).writeW (y + BitVec.ofNat 64 (ω + k - 8))
      (v ||| (M.writeW (y + BitVec.ofNat 64 (hpS ω k H k).2) (0 : Byte)).readW (y + BitVec.ofNat 64 (ω + k - 8)) 64)) y (ω + k) =
      hintBitPack ω k H := by
  have hk4 := ho.k4; have hk8 := ho.k8; have hω := ho.hi; have hL := ho.lo
  have hA := ho.arrS k (Nat.le_refl _)
  have hle := ho.idxS_le (Nat.le_refl k)
  have eT := hpT_zero ω k H k
  have hlt : (hpS ω k H k).2 < ω + k := by omega_using [hle, hk4]
  have hN : ω + k < 2 ^ 64 := by omega_using [hk8, hω]
  refine (bytesAt_eq (L := (hpS ω k H k).1.toList) (by rw [Array.length_toList, hA.size]) fun u hu => ?_).trans
    (hintBitPack_hpS _ _ _).symm
  have eb : (hpS ω k H k).1.toList[u]'(by rw [Array.length_toList, hA.size]; exact hu) = bat (hpS ω k H k).1 u := by
    rw [bat, Array.getElem?_eq_getElem (by rw [hA.size]; exact hu), Option.getD_some, Array.getElem_toList]
  rw [eb]
  -- The positions, with the byte at the index cleared.
  have h1 : ∀ u < ω + k, (M.writeW (y + BitVec.ofNat 64 (hpS ω k H k).2) (0 : Byte)) (y + BitVec.ofNat 64 u) =
      if u < (hpS ω k H k).2 then bat (hpS ω k H k).1 u else 0#8 := fun u hu => by
    rw [mem_idx _ hlt hu hN]
    rcases Nat.lt_trichotomy u (hpS ω k H k).2 with h | h | h
    · rw [ifn (by omega_using [h]), ifp h]; have := hY.lo u (by rw [eT]; exact h); rwa [eT] at this
    · rw [ifp h, ifn (by omega_using [h])]; rfl
    · rw [ifn (by omega_using [h]), ifn (by omega_using [h])]; exact hY.hi u (by rw [eT]; exact h) hu
  refine (mem_word (w := 8) _ (by omega_using [hL]) hu hN).trans ?_
  by_cases h8 : u < ω + k - 8
  · rw [ifn (by omega_using [h8]), h1 u hu]
    split
    · rfl
    · rename_i h; exact (hA.zero u (by omega_using [h]) (by omega_using [h8, hk8])).symm
  · have hb : u - (ω + k - 8) < 8 := by omega_using [hu, h8, hL]
    have ea : y + BitVec.ofNat 64 (ω + k - 8) + BitVec.ofNat 64 (u - (ω + k - 8)) = y + BitVec.ofNat 64 u := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show ω + k - 8 + (u - (ω + k - 8)) = u by omega_using [h8]]
    rw [ifp (by omega_using [hu, h8, hL])]
    show BitVec.extractLsb' (8 * (u - (ω + k - 8))) 8 (v ||| _) = _
    rw [BitVec.extractLsb'_or, hC _ hb,
      show ∀ m : Mem, (m.readW (y + BitVec.ofNat 64 (ω + k - 8)) 64).extractLsb' (8 * (u - (ω + k - 8))) 8 =
        m (y + BitVec.ofNat 64 (ω + k - 8) + BitVec.ofNat 64 (u - (ω + k - 8))) from
        fun m => Mem.extractLsb'_read m _ (n := 8) hb, ea, h1 u hu]
    by_cases h : u < ω
    · rw [ifp (by omega_using [h, h8, hL]), BitVec.zero_or]
      split
      · rfl
      · rename_i h'; exact (hA.zero u (by omega_using [h']) h).symm
    · rw [ifn (by omega_using [h, h8, hL]), ifn (by omega_using [h, hle]), BitVec.or_zero]
      have := hA.cnt (u - ω) (by omega_using [hu, h])
      rw [show ω + (u - ω) = u by omega_using [h]] at this
      rw [this, show u - (ω + k - 8) + k - 8 + 1 = u - ω + 1 by omega_using [h, h8, hL]]

end

end VG.Proof.MlDsa.Pack
