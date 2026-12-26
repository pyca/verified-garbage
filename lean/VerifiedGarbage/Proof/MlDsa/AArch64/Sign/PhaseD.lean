module

public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Windows
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Hash
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Base
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA
public import VerifiedGarbage.Proof.MlDsa.RawInverseContract
public import VerifiedGarbage.Proof.MlDsa.Sparse
public import VerifiedGarbage.Proof.MlDsa.ResponseZContract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.MlDsa.Pack.Coeffs
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.Mem


/-!
# ML-DSA signing on AArch64: calls of the products by a challenge

`sumWindowsAt` writes `c · s` from the windows of the challenge `c`
(`windowsAt`) and the table of `s` (`smallTableAt`).
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG VG.Spec VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith
open VG.Spec.Sha3 (bytesAt)

/-- A natural number, as an integer and as itself. -/
theorem ofInt_natCast' (v : Nat) : ofInt (v : Int) = ofNat v := by
  apply Fin.ext
  change ((v : Int) % (q : Int)).toNat % q = v % q
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_mod]

/-! ## Sums of windows of two polynomials -/

/-- Half a byte of the table, in `R_q`. -/
theorem pair_byte {m : Mem} {e : Addr} {η : Nat} {v : Nat → IPoly} (hη : η ≤ pairMax η - η)
    (h : PairTab η m e fun i j => (v i)[j]!) {i : Nat} (hi : i < 2) {j : Nat} (hj : j < 768) :
    ofNat (nib i (m (e + BitVec.ofNat 64 j)).toNat) = ofNat η +
      if j / 256 % 2 = 0 then -(toRq (v i))[j % 256]! else ofNat (pairMax η - 2 * η) + (toRq (v i))[j % 256]! := by
  have h := h.val j hj i hi
  rw [pairVal] at h
  rw [toRq_get _ (Nat.mod_lt j (by decide : 256 > 0))]
  have hn (v : Nat) : ofInt (v : Int) = ofNat v := ofInt_natCast' v
  rw [← hn, h]
  split
  · rw [AArch64.Optimized.ofInt_sub, hn]; grind
  · rw [show (pairMax η : Int) - η + (v i)[j % 256]! = ((η + (pairMax η - 2 * η) : Nat) : Int) - -(v i)[j % 256]! by omega_using [hη],
      AArch64.Optimized.ofInt_sub, hn, ofNat_add, show -(v i)[j % 256]! = 0 - (v i)[j % 256]! by omega_using [], AArch64.Optimized.ofInt_sub]
    have : ofInt 0 = 0 := rfl
    grind

/-- The windows of `±Xⁱ` in the table, which holds `s` instead of `-s` where `flips` counts it. -/
theorem pair_rot {m : Mem} {e : Addr} {η : Nat} {v : Nat → IPoly} (hη : η ≤ pairMax η - η)
    (h : PairTab η m e fun i j => (v i)[j]!) {a : Nat} (ha : a < 2) {i j : Nat} (hi : i < 256) (hj : j < 256) :
    ofNat (nib a (winByte m e (256 - i) j)) = ofNat η + (ofNat ((pairMax η - 2 * η) * if i ≤ j then 1 else 0) + rot ((toRq (v a))[·]!) i j) ∧
      ofNat (nib a (winByte m e (512 - i) j)) = ofNat η + (ofNat ((pairMax η - 2 * η) * if i ≤ j then 0 else 1) - rot ((toRq (v a))[·]!) i j) := by
  unfold winByte rot
  have h0 : ofNat 0 = 0 := rfl
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte, Nat.mul_one, Nat.mul_zero, h0]
    constructor
    · rw [pair_byte hη h ha (by omega_using [hi, hj]), ite_eq_right (by omega_using [hi, hj, hij]),
        show (256 - i + j) % 256 = j - i by omega_using [hi, hj, hij]]
    · rw [pair_byte hη h ha (by omega_using [hi, hj]), ite_eq_left (by omega_using [hi, hj, hij]),
        show (512 - i + j) % 256 = j - i by omega_using [hi, hj, hij]]
      grind
  · simp only [hij, ↓reduceIte, Nat.mul_one, Nat.mul_zero, h0]
    constructor
    · rw [pair_byte hη h ha (by omega_using [hi, hj]), ite_eq_left (by omega_using [hi, hj, hij]),
        show (256 - i + j) % 256 = 256 + j - i by omega_using [hi, hj, hij]]
      grind
    · rw [pair_byte hη h ha (by omega_using [hi, hj]), ite_eq_right (by omega_using [hi, hj, hij]),
        show (512 - i + j) % 256 = 256 + j - i by omega_using [hi, hj, hij]]
      grind

/-- The windows of the first `n` coefficients. -/
theorem pair_sum {m : Mem} {e : Addr} {η : Nat} {v : Nat → IPoly} (hη : η ≤ pairMax η - η)
    (h : PairTab η m e fun i j => (v i)[j]!) {a : Nat} (ha : a < 2) (C : Nat → Zq)
    (hC : ∀ i < 256, C i = 0 ∨ C i = 1 ∨ C i = -1) {j : Nat} (hj : j < 256) : ∀ n ≤ 256,
    ofNat (sumNat (fun k => nib a (winByte m e ((winOffs (fun i => (C i).val) n).getD k 0) j)) (winOffs (fun i => (C i).val) n).length) =
      ofNat (η * (winOffs (fun i => (C i).val) n).length + (pairMax η - 2 * η) * flips (fun i => (C i).val) j n) +
        sumN (fun i => C i * rot ((toRq (v a))[·]!) i j) n
  | 0, _ => by
    rw [winOffs, List.length_nil, sumNat, sumN, flips, Nat.mul_zero, Nat.mul_zero]
    have h0 : ofNat (0 + 0) = 0 := rfl
    rw [h0]; grind
  | n + 1, hn => by
    have ih := pair_sum hη h ha C hC hj n (Nat.le_of_succ_le hn)
    obtain ⟨hp, hm⟩ := pair_rot hη h ha (i := n) hn hj
    rw [winOffs, sumN, flips]
    generalize winOffs (fun i => (C i).val) n = l at ih ⊢
    generalize flips (fun i => (C i).val) j n = F at ih ⊢
    generalize pairMax η - 2 * η = d at *
    have key : ∀ x, ofNat (sumNat (fun k => nib a (winByte m e ((l ++ [x]).getD k 0) j)) (l ++ [x]).length) =
        ofNat (η * l.length + d * F) + sumN (fun i => C i * rot ((toRq (v a))[·]!) i j) n + ofNat (nib a (winByte m e x j)) := fun x => by
      rw [List.length_append, List.length_singleton, sumNat, ofNat_add, ← ih,
        sumNat_congr (h := fun k => nib a (winByte m e (l.getD k 0) j)) fun k hk => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have len : ∀ x b, ofNat (η * (l ++ [x]).length + d * (F + b)) = ofNat (η * l.length + d * F) + (ofNat η + ofNat (d * b)) := fun x b => by
      rw [List.length_append, List.length_singleton, Nat.mul_succ, Nat.mul_add, ← ofNat_add, ← ofNat_add]
      exact congrArg ofNat (by omega_using [])
    have e1 : ((1 : Zq).val = 0) = False := by decide
    have e2 : ((1 : Zq).val = 1) = True := by decide
    have e3 : ((-1 : Zq).val = 0) = False := by decide
    have e4 : ((-1 : Zq).val = 1) = False := by decide
    have t1 : (True = (n ≤ j)) = (n ≤ j) := propext ⟨fun h => h ▸ trivial, fun h => (eq_true h).symm⟩
    have f1 : (False = (n ≤ j)) = ¬n ≤ j := propext ⟨fun h g => by rw [← h] at g; exact g, fun h => (eq_false h).symm⟩
    rcases hC n hn with h0 | h0 | h0
    · simp only [h0]
      rw [ite_eq_left (by rfl), List.append_nil, ite_eq_left (by rfl), Nat.add_zero, ih]
      grind
    · simp only [h0, e1, e2, ↓reduceIte, Nat.add_zero, t1]
      rw [key, len, hp]
      grind
    · simp only [h0, e3, e4, ↓reduceIte, f1]
      rw [show 256 - n + 256 = 512 - n by omega_using [hn], key, len, hm]
      simp only [ite_not]
      grind

/-- The windows of the challenge `c` at `w`, that of zeros after them, and what the sums start from at `b`. -/
structure PairWin (η τ : Nat) (m : Mem) (w b : Addr) (c : IPoly) : Prop where
  win : WinAt m w c
  last : (coeffAt m w τ).toNat = 768
  base : ∀ j < 256, (halfAt m b j).toNat = 4096 - η * τ - (pairMax η - 2 * η) * flips (chal c) j 256

/-- The parameters of the products by the challenge. -/
def pairParams (η τ : Nat) : Bool :=
  decide (η = 2 ∨ η = 4) && decide (0 < τ ∧ τ ≤ 60 ∧ 60 * (pairMax η - 2 * η) + η * τ ≤ 4096)

/-- The number of steps that add the `τ` windows. -/
def pairSteps (η τ : Nat) : Nat := if η = 2 then (τ + 1) / 2 else τ

theorem pairSteps_eq {η τ : Nat} (hη : η = 2 ∨ η = 4) :
    stepWins η * pairSteps η τ = τ ∨ (η = 2 ∧ stepWins η * pairSteps η τ = τ + 1) := by
  rcases hη with rfl | rfl <;> simp only [stepWins, pairSteps, Nat.reduceEqDiff, ↓reduceIte] <;> omega_using []

theorem flips_le (c : Nat → Nat) (j : Nat) : ∀ n, flips c j n ≤ (winOffs c n).length
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := flips_le c j n
    rw [flips, winOffs, List.length_append]
    by_cases h : c n = 0
    · simp only [h, ↓reduceIte, List.length_nil, Nat.add_zero]; exact this
    · simp only [h, ↓reduceIte, List.length_singleton]
      split <;> omega_using [this]

theorem PairWin.off {η τ : Nat} {m : Mem} {w b : Addr} {c : IPoly} (hc : Chal τ c) (hw : PairWin η τ m w b c) :
    ∀ k ≤ τ, (coeffAt m w k).toNat ≤ 768 := fun k hk => by
  rcases (by omega_using [hk] : k < τ ∨ k = τ) with hk | rfl
  · rw [← hc.len] at hk
    rw [hw.win k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact Nat.le_trans (winOffs_le _ 256 (Nat.le_refl _) _ (List.getElem_mem hk)) (by decide)
  · exact Nat.le_of_eq hw.last

theorem nib_le (i : Nat) (b : BitVec 8) : nib i b.toNat ≤ 15 := by
  have := b.isLt
  unfold nib
  split <;> omega_using [this]

/-- What `vg_mldsa_sum_windows{η}` needs. -/
theorem pairPre {η τ : Nat} {m : Mem} {w e b : Addr} {c : IPoly} {l : Nat → List Byte} (hp : pairParams η τ = true) (hc : Chal τ c)
    (hw : PairWin η τ m w b c) (ht : PairTab η m e fun i j => (bitUnpack (l i) η η)[j]!) : PairPre η m w e b (pairSteps η τ) 17 := by
  simp only [pairParams, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hη, h0, h60, _⟩ := hp
  have hs := pairSteps_eq (τ := τ) hη
  refine ⟨?_, by omega_using [hs, h60], by decide, by decide, fun k hk => hw.off hc k (by omega_using [hk, hs]), fun i hi h hh => ?_, fun j hj => ?_⟩
  · unfold pairSteps; split <;> omega_using [h0]
  · rcases hη with rfl | rfl
    · show 2 * nib h _ ≤ 15
      by_cases h7 : i < 768
      · have hv := ht.val i h7 h hh
        have hb := Verify.bitUnpack_bounds (l h) 2 2 (Nat.mod_lt i (by decide : n > 0))
        rw [← getElem!_pos] at hb
        change _ < (bitUnpack (l h) 2 2)[i % 256]! ∧ (bitUnpack (l h) 2 2)[i % 256]! ≤ _ at hb
        rw [show ((2 : Nat) : Int) - 2 ^ bitlen (2 + 2) = -6 by decide] at hb
        rw [pairVal, show ((pairMax 2 : Nat) : Int) = 7 from rfl] at hv
        split at hv <;> omega_using [hv, hb]
      · have := ht.zero rfl (i - 768) (by omega_using [hi, h7])
        rw [show 768 + (i - 768) = i by omega_using [h7]] at this
        rw [this]
        unfold nib; split <;> decide
    · show 1 * nib h _ ≤ 15
      rw [Nat.one_mul]; exact nib_le _ _
  · rw [hw.base j hj]; omega_using []

/-- The halfword at `b` and the sum of the windows, less 4096, are `c · s`. -/
theorem pair_val {η τ : Nat} {m : Mem} {w e b : Addr} {c : IPoly} {l : Nat → List Byte} (hp : pairParams η τ = true) (hc : Chal τ c)
    (hw : PairWin η τ m w b c) (ht : PairTab η m e fun i j => (bitUnpack (l i) η η)[j]!) {i : Nat} (hi : i < 2) {j : Nat} (hj : j < 256) :
    ofInt (((halfAt m b j).toNat + nibSum i m w e (stepWins η * pairSteps η τ) j : Nat) - (4096 : Int)) =
      mulR ((toRq c)[·]!) ((toRq (bitUnpack (l i) η η))[·]!) j := by
  simp only [pairParams, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hη, h0, h60, hd⟩ := hp
  have hm : η ≤ pairMax η - η := by rcases hη with rfl | rfl <;> decide
  have h := pair_sum hm ht hi (fun i => (toRq c)[i]!) (fun i hi => by
    rw [toRq_get c hi]
    rcases hc.co i hi with e | e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)) hj 256 (Nat.le_refl _)
  have hτ : nibSum i m w e (stepWins η * pairSteps η τ) j = nibSum i m w e τ j := by
    rcases pairSteps_eq (τ := τ) hη with e | ⟨rfl, e⟩ <;> rw [e]
    rw [nibSum, sumNat, hw.last, winByte, ht.zero rfl j hj]
    have : nib i (0 : Byte).toNat = 0 := by unfold nib; split <;> rfl
    rw [this, Nat.add_zero, nibSum]
  have hN : nibSum i m w e τ j = sumNat (fun k => nib i (winByte m e ((winOffs (chal c) 256).getD k 0) j)) (winOffs (chal c) 256).length := by
    unfold nibSum
    rw [hc.len]
    exact sumNat_congr fun k hk => by rw [hw.win k (by rw [hc.len]; exact hk)]
  rw [show winOffs (fun i => ((toRq c)[i]!).val) 256 = winOffs (chal c) 256 from rfl, ← hN, hc.len,
    show flips (fun i => ((toRq c)[i]!).val) j 256 = flips (chal c) j 256 from rfl] at h
  have hf := flips_le (chal c) j 256
  rw [hc.len] at hf
  have hdF := Nat.mul_le_mul_left (pairMax η - 2 * η) (Nat.le_trans hf h60)
  rw [hτ, hw.base j hj]
  generalize nibSum i m w e τ j = N at h ⊢
  generalize flips (chal c) j 256 = F at h hdF ⊢
  generalize pairMax η - 2 * η = d at h hd hdF ⊢
  have hb : 4096 - η * τ - d * F + (η * τ + d * F) = 4096 := by
    rw [Nat.mul_comm d 60] at hdF
    generalize d * F = x at hdF ⊢
    generalize η * τ = y at hd ⊢
    omega_using [hd, hdF]
  have hn (v : Nat) : ofInt (v : Int) = ofNat v := ofInt_natCast' v
  rw [AArch64.Optimized.ofInt_sub, hn, show (4096 : Int) = ((4096 : Nat) : Int) from rfl, hn, ofNat_add]
  have hb' := congrArg ofNat hb
  rw [ofNat_add] at hb'
  unfold mulR
  grind

/-- What `vg_mldsa_sum_windows{η}` writes is `c · s`. -/
theorem pair_product {η τ : Nat} {m m' : Mem} {f w e b : Addr} {c : IPoly} {l : Nat → List Byte} (hp : pairParams η τ = true)
    (hc : Chal τ c) (hw : PairWin η τ m w b c) (ht : PairTab η m e fun i j => (bitUnpack (l i) η η)[j]!) {i : Nat} (hi : i < 2)
    (h : ∀ j < 256, (coeffAt m' f j).toInt =
      ((halfAt m b j).toNat + nibSum i m w e (stepWins η * pairSteps η τ) j : Nat) - (4096 : Int)) :
    RawPolyIs m' f (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq (bitUnpack (l i) η η))))) ∧ ChallengeProduct m' f := by
  have hP := pairPre hp hc hw ht
  have bd : ∀ j < 256, -4096 ≤ (coeffAt m' f j).toInt ∧ (coeffAt m' f j).toInt ≤ 4096 := fun j hj => by
    have h1 := hP.base j hj
    have h2 : nibSum i m w e (stepWins η * pairSteps η τ) j ≤ stepWins η * pairSteps η τ * 15 := sumNat_le fun k _ => nib_le _ _
    have h3 := hP.steps61
    rw [h j hj]
    omega_using [h1, h2, h3]
  refine ⟨⟨fun j hj => ?_, ext_getElem! fun j hj => ?_⟩, bd⟩
  · have := bd j hj
    rw [q_eq]
    omega_using [this]
  · rw [inv_mul _ _ hj, getElem!_pos _ j hj]
    simp only [signedPolyAt, Vector.getElem_ofFn]
    rw [h j hj]
    exact pair_val hp hc hw ht hi hj

theorem pairWin_of {η τ : Nat} {m m' : Mem} {p w b : Addr} {c : IPoly} (hc : Chal τ c) (h : PolyIs m p (toRq c))
    (h1 : ∀ k < (winOffs (fun i => (coeffAt m p i).toNat) 256).length,
      (coeffAt m' w k).toNat = (winOffs (fun i => (coeffAt m p i).toNat) 256).getD k 0)
    (h2 : (coeffAt m' w (winOffs (fun i => (coeffAt m p i).toNat) 256).length).toNat = 768)
    (h3 : ∀ j < 256, (halfAt m' b j).toNat = 4096 - η * τ - (pairMax η - 2 * η) * flips (fun i => (coeffAt m p i).toNat) j 256) :
    PairWin η τ m' w b c := by
  refine ⟨winAt_of h h1, ?_, fun j hj => ?_⟩
  · rw [winOffs_congr fun i hi => polyIs_toNat h hi] at h2
    rwa [show winOffs (fun i => ((toRq c)[i]!).val) 256 = winOffs (chal c) 256 from rfl, hc.len] at h2
  · rw [h3 j hj]
    refine congrArg (fun x => 4096 - η * τ - (pairMax η - 2 * η) * x) ?_
    have : ∀ n ≤ 256, flips (fun i => (coeffAt m p i).toNat) j n = flips (chal c) j n := fun n => by
      induction n with
      | zero => intro; rfl
      | succ n ih =>
        intro hn
        rw [flips, flips, ih (Nat.le_of_succ_le hn), polyIs_toNat h hn]
    exact this 256 (Nat.le_refl _)

theorem PairWin.congr {η τ : Nat} {m m' : Mem} {w b : Addr} {c : IPoly} (hc : Chal τ c) (hτ : τ ≤ 60)
    (h : ∀ i < 244, m' (w + BitVec.ofNat 64 i) = m (w + BitVec.ofNat 64 i))
    (hb : ∀ i < 512, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (hw : PairWin η τ m w b c) : PairWin η τ m' w b c := by
  refine ⟨hw.win.congr hc (Nat.le_trans hτ (by decide)) h, ?_, fun j hj => ?_⟩
  · have e : coeffAt m' w τ = coeffAt m w τ := Mem.readW_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (by omega_using [hi, hτ])
    rw [e]; exact hw.last
  · have e : halfAt m' b j = halfAt m b j := Mem.readW_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hb _ (by omega_using [hi, hj])
    rw [e]; exact hw.base j hj

/-- The offsets are the same bytes in every memory. -/
theorem PairWin.bytes {η τ : Nat} {m m' : Mem} {w b : Addr} {c : IPoly} (hη : η = 2 ∨ η = 4) (hc : Chal τ c) (hτ : τ ≤ 60)
    (h : PairWin η τ m w b c) (h' : PairWin η τ m' w b c) :
    bytesAt m w (4 * (stepWins η * pairSteps η τ)) = bytesAt m' w (4 * (stepWins η * pairSteps η τ)) := by
  have hs := pairSteps_eq (τ := τ) hη
  generalize stepWins η * pairSteps η τ = N at hs ⊢
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  refine Pack.bytes_of_words (N := N) (List.map_congr_left fun k hk => ?_)
    (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, hτ, hs]))
  rw [List.mem_range] at hk
  rcases (by omega_using [hk, hs] : k < τ ∨ k = τ) with hk | rfl
  · rw [← hc.len] at hk
    rw [h.win k hk, h'.win k hk]
  · rw [h.last, h'.last]

theorem PairTab.congr {η : Nat} {m m' : Mem} {e : Addr} {s : Nat → Nat → Int}
    (h : ∀ i < 1024, m' (e + BitVec.ofNat 64 i) = m (e + BitVec.ofNat 64 i)) (hs : PairTab η m e s) : PairTab η m' e s :=
  ⟨fun i hi => by rw [h i (Nat.lt_trans hi (by decide))]; exact hs.val i hi,
    fun e0 i hi => by rw [h _ (by omega_using [hi])]; exact hs.zero e0 i hi⟩

theorem PairTab.ext {η : Nat} {m : Mem} {e : Addr} {s s' : Nat → Nat → Int} (h : ∀ i < 2, s i = s' i) (hs : PairTab η m e s) :
    PairTab η m e s' :=
  ⟨fun i hi k hk => by rw [← h k hk]; exact hs.val i hi k hk, hs.zero⟩

end VG.Proof.MlDsa

namespace VG.Proof.MlDsa.AArch64.Sign

open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt sc)
open VG.Proof.MlDsa.AArch64.Optimized.Small
open VG.Spec.Sha3 (bytesAt)

section
variable {S : Nat} {rbs wbs : List (Reg × Nat)}

/-! ## The sums of windows -/

theorem pa_add (s : State) (r : Reg) (a b : Nat) : pa s (r, a) + BitVec.ofNat 64 b = pa s (r, a + b) := by
  rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sumPair_callee (S : Nat) {η : Nat} (hη : η = 2 ∨ η = 4) :
    CalleeOk S (Impl.MlDsa.AArch64.Optimized.Small.sumWindows η) (sumPairContract η abi) :=
  CalleeOk.of_ct (sumWindows_verified hη).1 (sumWindows_verified hη).2.1
    (by rcases hη with rfl | rfl <;> lit_decide) (fun _ _ h => h) (by rcases hη with rfl | rfl <;> exact Nat.zero_le _)

private theorem toNat64 {v : Nat} (h : v < 2 ^ 32) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h])]

theorem pairParams_eta {η τ : Nat} (h : pairParams η τ = true) : (η = 2 ∨ η = 4) ∧ τ ≤ 60 := by
  simp only [pairParams, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.2.1⟩

/-- What the products of table `j` need of the layout. -/
def csChk (p : Params) (rbs wbs : List (Reg × Nat)) (j : Nat) : Bool :=
  inB wbs t1P 2048 && inB (rbs ++ wbs) t1P 2048 && inB (rbs ++ wbs) (sc oPS) 244 && inB (rbs ++ wbs) (tabP p j) 1024 &&
    inB (rbs ++ wbs) (sc oWB) 512 && sepB rbs wbs t1P 2048 (sc oPS) 244 && sepB rbs wbs t1P 2048 (tabP p j) 1024 &&
    sepB rbs wbs t1P 2048 (sc oWB) 512 && pairParams p.η p.τ

/-- What the products need of the state: the windows of the challenge `c`, and table `j`, of the encodings `l`. -/
structure CsIn (p : Params) (c : IPoly) (j : Nat) (l : Nat → List Byte) (s : State) : Prop where
  win : PairWin p.η p.τ s.mem (pa s (sc oPS)) (pa s (sc oWB)) c
  tab : PairTab p.η s.mem (pa s (tabP p j)) fun h i => (bitUnpack (l h) p.η p.η)[i]!

/-- The arguments of `vg_mldsa_sum_windows{η}`. -/
abbrev sumPairArgs (p : Params) (j : Nat) : List (Reg × Arg) :=
  [(.x0, .ptr t1P), (.x1, .ptr (sc oPS)), (.x2, .ptr (tabP p j)), (.x3, .imm (pairSteps p.η p.τ)), (.x4, .imm 17), (.x5, .ptr (sc oWB))]

theorem csPre {p : Params} {s s1 : State} (L : Lay S rbs wbs s) {j : Nat} {c : IPoly} {l : Nat → List Byte}
    (hc : csChk p rbs wbs j = true) (hC : Chal p.τ c) (h : CsIn p c j l s) (h1 : Args (sumPairArgs p j) s s1) :
    (sumPairContract p.η abi).pre (s1.callEntry.withRegions [⟨pa s (sc oPS), 244⟩, ⟨pa s (tabP p j), 1024⟩, ⟨pa s (sc oWB), 512⟩] [⟨pa s t1P, 2048⟩]) := by
  simp only [csChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, i1⟩, i2⟩, i3⟩, i4⟩, d12⟩, d13⟩, d14⟩, hp⟩ := hc
  have hP := pairPre hp hC h.win h.tab
  have h61 := hP.steps61
  have hw : 0 < stepWins p.η := by unfold stepWins; split <;> decide
  have hs := Nat.le_mul_of_pos_left (pairSteps p.η p.τ) hw
  sig_pre [sumPairContract, sumPairSig, abi, argRegs]
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, h1.ptr (r := .x5) (p := sc oWB), Args.mem h1]
  simp only [Arg.val]
  rw [toNat64 (by omega_using [h61, hs])]
  sig_and_intros
  exacts [trivial, trivial, L.disj d12, L.disj d13, L.disj d14, L.nwp i1, L.nwp i2, L.nwp i3, L.nwp i4, hP]

theorem sumPairArgs_ok (p : Params) (j : Nat) : ∀ a ∈ sumPairArgs p j, a.2.Ok ∧ a.1 ∈ argRegs := by
  simp only [sumPairArgs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨ptr_ok (by simp), by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ⟨trivial, by decide⟩,
    ⟨trivial, by decide⟩, ptr_ok (by simp), by decide⟩

/-- `sumWindowsAt` writes `c · s` for both polynomials of the table. -/
theorem sumWindowsAt_ok {p : Params} {s : State} (L : Lay S rbs wbs s) {j : Nat} {c : IPoly} {l : Nat → List Byte}
    (hc : csChk p rbs wbs j = true) (hC : Chal p.τ c) (h : CsIn p c j l s) :
    WP isa (sumWindowsAt p j) s fun u => PPostB S s u [(t1P, 2048)] ∧ u.gpr .x24 = s.gpr .x24 ∧
      ∀ i < 2, RawPolyIs u.mem (pa s (pS (1 + i))) (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq (bitUnpack (l i) p.η p.η))))) ∧
        ChallengeProduct u.mem (pa s (pS (1 + i))) := by
  have hc' := hc
  simp only [csChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨w1, i1⟩, i2⟩, i3⟩, i4⟩, _⟩, _⟩, _⟩, hp⟩ := hc'
  refine WP.mono (callAt_ok L.s64 (sumPair_callee S (pairParams_eta hp).1) (sumPairArgs_ok p j) (by simp)
    (fun s1 h1 => csPre L hc hC h h1) (Covers.cons (L.cR i2) (Covers.cons (L.cR i3) (Covers.cons (L.cR i4) (L.cR i1)))) (L.cW w1))
    fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, hP.cs .x24 (by decide) (by decide), fun i hi => ?_⟩
  have h61 := (pairPre hp hC h.win h.tab).steps61
  have hw : 0 < stepWins p.η := by unfold stepWins; split <;> decide
  have hs := Nat.le_mul_of_pos_left (pairSteps p.η p.τ) hw
  sig_post [sumPairContract, sumPairSig, abi, argRegs] at hq
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, h1.ptr (r := .x5) (p := sc oWB), Args.mem h1] at hq
  simp only [Arg.val] at hq
  rw [toNat64 (by omega_using [h61, hs])] at hq
  have e : pa s (pS (1 + i)) = pa s t1P + BitVec.ofNat 64 (1024 * i) := by
    rw [pa_add]
    exact congrArg (fun o => pa s (.x26, o)) (by unfold oP; omega_using [])
  rw [e]
  exact pair_product hp hC h.win h.tab hi (hq i hi)

/-- It leaks the offsets of the windows, which the challenge gives. -/
theorem sumWindowsAt_tr {p : Params} {j : Nat} (hc : csChk p rbs wbs j = true) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → LRel S rbs wbs x y ∧ ∃ c, Chal p.τ c ∧ (∃ l, CsIn p c j l x) ∧ ∃ l, CsIn p c j l y) :
    RelCT isa Q (sumWindowsAt p j) fun _ _ => True := by
  have hc' := hc
  simp only [csChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨w1, i1⟩, i2⟩, i3⟩, i4⟩, _⟩, _⟩, _⟩, hp⟩ := hc'
  obtain ⟨hη, hτ⟩ := pairParams_eta hp
  refine callAt_tr (sumPair_callee S hη) (sumPairArgs_ok p j) (by simp) fun x y x1 y1 h h1 h2 => ?_
  obtain ⟨R, c, hC, ⟨_, hx⟩, ⟨_, hy⟩⟩ := hQ x y h
  have e1 : pa x t1P = pa y t1P := R.pa (by decide)
  have e2 : pa x (tabP p j) = pa y (tabP p j) := R.pa (by show Reg.x26 ∈ bases; decide)
  have e3 : pa x (sc oPS) = pa y (sc oPS) := R.pa (by decide)
  have e4 : pa x (sc oWB) = pa y (sc oWB) := R.pa (by decide)
  refine ⟨_, _, csPre R.lx hc hC hx h1, ?_, ?_,
    Covers.cons (R.lx.cR i2) (Covers.cons (R.lx.cR i3) (Covers.cons (R.lx.cR i4) (R.lx.cR i1))), R.lx.cW w1, ?_, ?_⟩
  · rw [e1, e2, e3, e4]; exact csPre R.ly hc hC hy h2
  · have h61 := (pairPre hp hC hx.win hx.tab).steps61
    have hw : 0 < stepWins p.η := by unfold stepWins; split <;> decide
    have hs := Nat.le_mul_of_pos_left (pairSteps p.η p.τ) hw
    sig_pub [sumPairContract, sumPairSig, abi, argRegs]
    rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, h1.ptr (r := .x5) (p := sc oWB), Args.mem h1, Args.sp h1,
      Args.r0 h2, Args.r1 h2, Args.r2 h2, Args.r3 h2, Args.r4 h2, h2.ptr (r := .x5) (p := sc oWB), Args.mem h2, Args.sp h2]
    simp only [Arg.val, e1, e2, e3, e4, R.sp, toNat64 (show pairSteps p.η p.τ < 2 ^ 32 by omega_using [h61, hs])]
    have hw := hx.win
    rw [e3, e4] at hw
    rw [hw.bytes hη hC hτ hy.win]
    simp only [and_self]
  · rw [e1, e2, e3, e4]
    exact Covers.cons (R.ly.cR i2) (Covers.cons (R.ly.cR i3) (Covers.cons (R.ly.cR i4) (R.ly.cR i1)))
  · rw [e1]; exact R.ly.cW w1

/-! ## The challenge's windows -/

theorem windows_callee (S : Nat) : CalleeOk S Impl.MlDsa.AArch64.Optimized.Small.windows (pairWindowsContract abi) :=
  CalleeOk.of_ct windows_verified.1 windows_verified.2.1 (by lit_decide) (fun _ _ h => h) (Nat.zero_le _)

/-- What `windowsAt` of the challenge at `c` needs of the layout. -/
def winChk (p : Params) (rbs wbs : List (Reg × Nat)) (c : Ptr) : Bool :=
  inB wbs (sc oPS) 244 && inB wbs (sc oWB) 512 && inB (rbs ++ wbs) (sc oPS) 244 && inB (rbs ++ wbs) (sc oWB) 512 &&
    inB (rbs ++ wbs) c 1024 && sepB rbs wbs c 1024 (sc oPS) 244 && sepB rbs wbs c 1024 (sc oWB) 512 &&
    sepB rbs wbs (sc oPS) 244 (sc oWB) 512 && pairParams p.η p.τ

/-- The arguments of `vg_mldsa_windows`. -/
abbrev winArgs (p : Params) (a : Ptr) : List (Reg × Arg) :=
  [(.x0, .ptr a), (.x1, .ptr (sc oPS)), (.x2, .ptr (sc oWB)), (.x3, .imm (4096 - p.η * p.τ)), (.x4, .imm (pairMax p.η - 2 * p.η))]

theorem winArgs_ok (p : Params) {a : Ptr} (ha : a.1 ∈ keptRegs) : ∀ r ∈ winArgs p a, r.2.Ok ∧ r.1 ∈ argRegs := by
  simp only [winArgs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨ptr_ok ha, by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ⟨trivial, by decide⟩, trivial, by decide⟩

private theorem maxLe (η : Nat) : pairMax η - 2 * η ≤ 15 := by unfold pairMax; split <;> omega_using []

theorem winPre {p : Params} {s s1 : State} (L : Lay S rbs wbs s) {a : Ptr} {c : IPoly} (hc : winChk p rbs wbs a = true)
    (h1 : Args (winArgs p a) s s1) (hC : Chal p.τ c) (h : PolyIs s.mem (pa s a) (toRq c)) :
    (pairWindowsContract abi).pre (s1.callEntry.withRegions [⟨pa s a, 1024⟩] [⟨pa s (sc oPS), 244⟩, ⟨pa s (sc oWB), 512⟩]) := by
  simp only [winChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, i1⟩, i3⟩, i2⟩, d12⟩, d13⟩, d23⟩, hp⟩ := hc
  have hm := maxLe p.η
  sig_pre [pairWindowsContract, pairWindowsSig, abi, argRegs]
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, Args.mem h1]
  simp only [Arg.val]
  rw [toNat64 (by omega_using []), toNat64 (by omega_using [hm])]
  have hp' := hp
  simp only [pairParams, Bool.and_eq_true, decide_eq_true_eq] at hp'
  have h4 := hp'.2.2.2
  sig_and_intros
  exacts [trivial, trivial, L.disj d12, L.disj d13, L.disj d23, L.nwp i2, L.nwp i1, L.nwp i3, hC.at (pairParams_eta hp).2 h,
    Nat.sub_le _ _, Nat.le_sub_of_add_le h4]

theorem windowsAt_ok {p : Params} {s : State} (L : Lay S rbs wbs s) {a : Ptr} {c : IPoly} (hc : winChk p rbs wbs a = true)
    (hC : Chal p.τ c) (h : PolyIs s.mem (pa s a) (toRq c)) :
    WP isa (windowsAt p a) s fun u => PPostB S s u [(sc oPS, 244), (sc oWB, 512)] ∧ u.gpr .x24 = s.gpr .x24 ∧
      PairWin p.η p.τ u.mem (pa s (sc oPS)) (pa s (sc oWB)) c := by
  have hc' := hc
  simp only [winChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, i1⟩, i3⟩, i2⟩, _⟩, _⟩, _⟩, hp⟩ := hc'
  refine WP.mono (callAt_ok L.s64 (windows_callee S) (winArgs_ok p (L.ptrBs i2)) (by simp)
    (fun s1 h1 => winPre L hc h1 hC h) (Covers.cons (L.cR i2) (Covers.cons (L.cR i1) (L.cR i3))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, hP.cs .x24 (by decide) (by decide), ?_⟩
  have hm := maxLe p.η
  sig_post [pairWindowsContract, pairWindowsSig, abi, argRegs] at hq
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, Args.mem h1] at hq
  simp only [Arg.val] at hq
  rw [toNat64 (by omega_using []), toNat64 (by omega_using [hm])] at hq
  exact pairWin_of hC h hq.1 hq.2.1 hq.2.2

theorem windowsAt_tr {p : Params} {a : Ptr} (hc : winChk p rbs wbs a = true) (hb : a.1 ∈ bases)
    {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → LRel S rbs wbs x y ∧ ∃ c, Chal p.τ c ∧ PolyIs x.mem (pa x a) (toRq c) ∧ PolyIs y.mem (pa y a) (toRq c)) :
    RelCT isa Q (windowsAt p a) fun _ _ => True := by
  have hc' := hc
  simp only [winChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, i1⟩, i3⟩, i2⟩, _⟩, _⟩, _⟩, _⟩ := hc'
  refine callAt_tr (windows_callee S) (winArgs_ok p (bases_kept _ hb)) (by simp) fun x y x1 y1 h h1 h2 => ?_
  obtain ⟨R, c, hC, hx, hy⟩ := hQ x y h
  have e1 := R.pa hb
  have e2 : pa x (sc oPS) = pa y (sc oPS) := R.pa (by decide)
  have e3 : pa x (sc oWB) = pa y (sc oWB) := R.pa (by decide)
  refine ⟨_, _, winPre R.lx hc h1 hC hx, ?_, ?_, Covers.cons (R.lx.cR i2) (Covers.cons (R.lx.cR i1) (R.lx.cR i3)),
    Covers.cons (R.lx.cW w1) (R.lx.cW w2), ?_, ?_⟩
  · rw [e1, e2, e3]; exact winPre R.ly hc h2 hC hy
  · sig_pub [pairWindowsContract, pairWindowsSig, abi, argRegs]
    rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, Args.mem h1, Args.sp h1,
      Args.r0 h2, Args.r1 h2, Args.r2 h2, Args.r3 h2, Args.r4 h2, Args.mem h2, Args.sp h2]
    simp only [Arg.val, e1, e2, e3, R.sp]
    rw [e1] at hx
    rw [polyIs_bytes hx hy]
    simp only [and_self]
  · rw [e1, e2, e3]; exact Covers.cons (R.ly.cR i2) (Covers.cons (R.ly.cR i1) (R.ly.cR i3))
  · rw [e2, e3]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2)

/-! ## The tables of the secrets -/

theorem smallTable_callee (S : Nat) {η : Nat} (hη : η = 2 ∨ η = 4) :
    CalleeOk S (Impl.MlDsa.AArch64.Optimized.Small.smallTable η) (pairTableContract η abi) :=
  CalleeOk.of_ct (smallTable_verified hη).1 (smallTable_verified hη).2.1
    (by rcases hη with rfl | rfl <;> lit_decide) (fun _ _ h => h) (by rcases hη with rfl | rfl <;> exact Nat.zero_le _)

/-- The polynomial of `s₁ ‖ s₂` that is polynomial `h` of table `j`. -/
abbrev tabIx (p : Params) (j h : Nat) : Nat := if 2 * j + h < p.ℓ + p.k then 2 * j + h else 2 * j

/-- Its encoding in the private key. -/
abbrev skP (p : Params) (g : Nat) : Ptr := (.x25, skS p g)

/-- What table `j` needs of the layout. -/
def tabChk (p : Params) (rbs wbs : List (Reg × Nat)) (j : Nat) : Bool :=
  inB wbs (tabP p j) 1024 && inB (rbs ++ wbs) (tabP p j) 1024 &&
    inB (rbs ++ wbs) (skP p (2 * j)) (32 * bitlen (p.η + p.η)) && inB (rbs ++ wbs) (skP p (tabIx p j 1)) (32 * bitlen (p.η + p.η)) &&
    sepB rbs wbs (skP p (2 * j)) (32 * bitlen (p.η + p.η)) (tabP p j) 1024 &&
    sepB rbs wbs (skP p (tabIx p j 1)) (32 * bitlen (p.η + p.η)) (tabP p j) 1024 &&
    decide (p.η = 2 ∨ p.η = 4)

/-- The arguments of `vg_mldsa_small_table{η}`. -/
abbrev tabArgs (p : Params) (j : Nat) : List (Reg × Arg) :=
  [(.x0, .ptr (skP p (2 * j))), (.x1, .ptr (skP p (tabIx p j 1))), (.x2, .ptr (tabP p j))]

theorem tabArgs_ok (p : Params) (j : Nat) : ∀ r ∈ tabArgs p j, r.2.Ok ∧ r.1 ∈ argRegs := by
  simp only [tabArgs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨ptr_ok (by simp), by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ptr_ok (by simp), by decide⟩

theorem tabPre {p : Params} {s s1 : State} (L : Lay S rbs wbs s) {j : Nat} (hc : tabChk p rbs wbs j = true)
    (h1 : Args (tabArgs p j) s s1) :
    (pairTableContract p.η abi).pre (s1.callEntry.withRegions
      [⟨pa s (skP p (2 * j)), 32 * bitlen (p.η + p.η)⟩, ⟨pa s (skP p (tabIx p j 1)), 32 * bitlen (p.η + p.η)⟩] [⟨pa s (tabP p j), 1024⟩]) := by
  simp only [tabChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨_, i3⟩, i1⟩, i2⟩, d13⟩, d23⟩, _⟩ := hc
  sig_pre [pairTableContract, pairTableSig, abi, argRegs]
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1]
  simp only [Arg.val]
  sig_and_intros
  exacts [trivial, trivial, L.disj d13, L.disj d23, L.nwp i1, L.nwp i2, L.nwp i3]

theorem smallTableAt_ok {p : Params} {s : State} (L : Lay S rbs wbs s) {j : Nat} (hc : tabChk p rbs wbs j = true) :
    WP isa (smallTableAt p j) s fun u => PPostB S s u [(tabP p j, 1024)] ∧
      PairTab p.η u.mem (pa s (tabP p j))
        fun h i => (bitUnpack (bytesAt s.mem (pa s (skP p (tabIx p j h))) (32 * bitlen (p.η + p.η))) p.η p.η)[i]! := by
  have hc' := hc
  simp only [tabChk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨w1, i3⟩, i1⟩, i2⟩, _⟩, _⟩, hη⟩ := hc'
  refine WP.mono (callAt_ok L.s64 (smallTable_callee S hη) (tabArgs_ok p j) (by simp)
    (fun s1 h1 => tabPre L hc h1) (Covers.cons (L.cR i1) (Covers.cons (L.cR i2) (L.cR i3))) (L.cW w1))
    fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, ?_⟩
  sig_post [pairTableContract, pairTableSig, abi, argRegs] at hq
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.mem h1] at hq
  simp only [Arg.val] at hq
  refine hq.ext fun h hh => ?_
  rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl
  · rw [ite_eq_left rfl, tabIx, Nat.add_zero, ite_self]
  · rw [ite_eq_right (by decide)]

theorem smallTableAt_tr {p : Params} {j : Nat} (hc : tabChk p rbs wbs j = true) :
    RelCT isa (LRel S rbs wbs) (smallTableAt p j) fun _ _ => True := by
  have hc' := hc
  simp only [tabChk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨w1, i3⟩, i1⟩, i2⟩, _⟩, _⟩, hη⟩ := hc'
  refine callAt_tr (smallTable_callee S hη) (tabArgs_ok p j) (by simp) fun x y x1 y1 R h1 h2 => ?_
  have e (g : Nat) : pa x (skP p g) = pa y (skP p g) := R.pa (by show Reg.x25 ∈ bases; decide)
  have e3 : pa x (tabP p j) = pa y (tabP p j) := R.pa (by show Reg.x26 ∈ bases; decide)
  refine ⟨_, _, tabPre R.lx hc h1, ?_, ?_, Covers.cons (R.lx.cR i1) (Covers.cons (R.lx.cR i2) (R.lx.cR i3)), R.lx.cW w1, ?_, ?_⟩
  · rw [e, e, e3]; exact tabPre R.ly hc h2
  · sig_pub [pairTableContract, pairTableSig, abi, argRegs]
    rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.sp h1, Args.r0 h2, Args.r1 h2, Args.r2 h2, Args.sp h2]
    simp only [Arg.val, e, e3, R.sp, and_self]
  · rw [e, e, e3]; exact Covers.cons (R.ly.cR i1) (Covers.cons (R.ly.cR i2) (R.ly.cR i3))
  · rw [e3]; exact R.ly.cW w1

end

end VG.Proof.MlDsa.AArch64.Sign

end

/-!
# ML-DSA signing on AArch64: the private key and `ρ″`

Once `Â` is sampled (`IM`): the tables of `s₁ ‖ s₂` (`TFam`), two
polynomials each, the `BitUnpack` of their pieces of `sk` (`skB`), and
`ρ″ = H(K ‖ rnd ‖ μ, 64)` (`rppOf`); `ŝ₁`, `ŝ₂` and `t̂₀`, which only the
specification has (`S1v`, `S2v`, `T0v`); and the layout checks (`idChk`, `dChk`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params)

/-- The number of the tables of `s₁ ‖ s₂`, and their slots. -/
abbrev nTab : Nat := (p.ℓ + p.k + 1) / 2
abbrev tabBase : Nat := 5 + 2 * p.k + 2 * p.ℓ

/-- `ŝ₁[r]`, `ŝ₂[i]` and `t̂₀[i]`, and the encodings of the polynomials of `s₁ ‖ s₂`, of the function
entered in `σ`. -/
abbrev S1v (σ : State) (r : Nat) : Poly := s1F p (skOf p σ) r
abbrev S2v (σ : State) (i : Nat) : Poly := s2F p (skOf p σ) i
abbrev skB (σ : State) (g : Nat) : List Byte := ((skOf p σ).drop (128 + lenS p * g)).take (lenS p)
abbrev T0v (σ : State) (i : Nat) : Poly := t0F p (skOf p σ) i

/-- `ρ″ = H(K ‖ rnd ‖ μ, 64)`. -/
abbrev rppOf (σ : State) : List Byte := H (((skOf p σ).drop 32).take 32 ++ rndOf σ ++ muOf σ) 64

end

/-! ## `Â` -/

/-- The `ℓ` polynomials `f 0`, …, `f (ℓ - 1)` at `a`, apart from what signing writes. -/
structure RowA (p : Params) (D : Nat) (a : Ptr) (f : Nat → Poly) (s : State) : Prop where
  kept : a.1 ∈ keptRegs
  read : InRegions (s.rd ++ s.wr) (pa s a) (1024 * p.ℓ)
  fit : (pa s a).toNat + 1024 * p.ℓ ≤ 2 ^ 64
  apart : ∀ b ∈ sgW p, (⟨pa s a, 1024 * p.ℓ⟩ : Region).Disjoint ⟨s.gpr b.1, b.2⟩
  stk : (⟨pa s a, 1024 * p.ℓ⟩ : Region).Disjoint (below s.sp D)
  val : ∀ j < p.ℓ, PolyIs s.mem (pa s a + BitVec.ofNat 64 (1024 * j)) (f j)

theorem RowA.apart_in {p : Params} {D : Nat} {a : Ptr} {f : Nat → Poly} {s : State} (h : RowA p D a f s)
    {w : Ptr} {n : Nat} (hw : inB (sgW p) w n = true) :
    (⟨pa s a, 1024 * p.ℓ⟩ : Region).Disjoint ⟨pa s w, n⟩ := by
  obtain ⟨m, hm, hl⟩ := inB_spec hw
  exact (h.apart _ hm).sub_right (Offset.sub_base _ hl)

theorem RowA.step {p : Params} {D : Nat} {a : Ptr} {f : Nat → Poly} {s s' : State} (h : RowA p D a f s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hw : ∀ w ∈ ws, inB (sgW p) w.1 w.2 = true) :
    RowA p D a f s' := by
  have e := hP.pa h.kept
  refine ⟨h.kept, by rw [e, hP.rd, hP.wr]; exact h.read, by rw [e]; exact h.fit, fun b hb => ?_,
    by rw [e, hP.sp]; exact h.stk, fun j hj => ?_⟩
  · rw [e, hP.bs _ (bases_kept _ (sgB_bases p b (List.mem_append_right _ hb)))]
    exact h.apart b hb
  · rw [e]
    refine VG.Proof.MlDsa.Verify.polyIs_frame hP.frame (fun R hR => ?_) (h.val j hj)
    refine Region.Disjoint.sub_left ?_ (Offset.sub_base _ (show 1024 * j + 1024 ≤ 1024 * p.ℓ by omega_using [hj]))
    rcases List.mem_append.mp hR with hR | hR
    · obtain ⟨w, hm, rfl⟩ := List.mem_map.mp hR
      exact h.apart_in (hw w hm)
    · obtain rfl := List.mem_singleton.mp hR
      exact h.stk

/-- Where row `i` of `Â` is: in `scratch`, or in the matrix key. -/
def rowPtr (p : Params) (σ : State) (i : Nat) : Ptr :=
  if σ.gpr .x6 = 0 then aP p i 0 else Impl.MlDsa.AArch64.PreparedKey.rowP p i 1

/-- `Â` sampled within `maxBounds`, in its slots or in the matrix key. -/
structure IM (p : Params) (D : Nat) (σ s : State) : Prop where
  st : St p D σ s
  ok : ∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome
  x21 : s.gpr .x21 = σ.gpr .x5
  x22 : s.gpr .x22 = σ.gpr .x6
  A : ∀ i < p.k, RowA p D (rowPtr p σ i) (fun j => aVal p σ (p.ℓ * i + j)) s

def imChk (p : Params) (ws : List (Ptr × Nat)) : Bool := stChk p ws && ws.all fun w => inB (sgW p) w.1 w.2

theorem IM.step {p : Params} {D : Nat} {σ s s' : State} (h : IM p D σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : imChk p ws = true) : IM p D σ s' := by
  simp only [imChk, Bool.and_eq_true, List.all_eq_true] at hc
  exact ⟨h.st.step hP hc.1, h.ok, (hP.bs .x21 (by decide)).trans h.x21, (hP.bs .x22 (by decide)).trans h.x22,
    fun i hi => (h.A i hi).step hP hc.2⟩

/-! ## The private key -/

/-- The transform of polynomial `g` of `s₁ ‖ s₂`. -/
abbrev SKv (p : Params) (σ : State) (g : Nat) : Poly := ntt (toRq (bitUnpack (skB p σ g) p.η p.η))

theorem SKv_s2 (p : Params) (σ : State) (i : Nat) : SKv p σ (p.ℓ + i) = S2v p σ i := by
  unfold SKv skB S2v s2F
  rw [Nat.mul_add, ← Nat.add_assoc]

/-- Table `j`, where polynomial `i` of `s₁ ‖ s₂` has the encoding `g i`. -/
abbrev TabAt (p : Params) (s : State) (j : Nat) (g : Nat → List Byte) : Prop :=
  PairTab p.η s.mem (pa s (tabP p j)) fun h i => (bitUnpack (g (tabIx p j h)) p.η p.η)[i]!

/-- The first `m` tables. -/
def TFam (p : Params) (s : State) (m : Nat) (g : Nat → List Byte) : Prop := ∀ j < m, TabAt p s j g

theorem TFam.keep {D : Nat} {p : Params} {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay D rbs wbs s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) {m : Nat} {g : Nat → List Byte}
    (hc : famChk rbs wbs ws (tabBase p) m = true) (h : TFam p s m g) : TFam p s' m g := fun j hj => by
  have hk := famChk_one hc hj
  have hb := L.keepBytes hP hk
  show PairTab p.η s'.mem (pa s' (pS (tabBase p + j))) _
  rw [hP.pa (L.keepBs hk)] at hb ⊢
  exact (h j hj).congr (bytes_of_bytesAt hb)

theorem TFam.snoc {p : Params} {s : State} {m : Nat} {g : Nat → List Byte} (h : TFam p s m g) (h' : TabAt p s m g) :
    TFam p s (m + 1) g := fun j hj => by
  rcases (by omega_using [hj] : j < m ∨ j = m) with hj | rfl
  exacts [h j hj, h']

def idChk (p : Params) (ws : List (Ptr × Nat)) (a : Nat) : Bool :=
  imChk p ws && famChk (sgR p) (sgW p) ws (tabBase p) a

theorem pS_bases (j : Nat) : (pS j).1 ∈ keptRegs := by simp

theorem sc_bases (o : Nat) : (sc o).1 ∈ keptRegs := by simp

theorem sk_slice {p : Params} {D : Nat} {σ s : State} (h : St p D σ s) {o len : Nat} (hk : o + len ≤ p.skLen) :
    bytesAt s.mem (pa s (.x25, o)) len = ((skOf p σ).drop o).take len := by
  rw [← h.sk, VG.Proof.MlKem.bytesAt_slice _ _ hk, pa_add, Nat.zero_add]

/-- What writing table `j`, after those before it, needs of the layout. -/
def tbChk (p : Params) (j : Nat) : Bool :=
  tabChk p (sgR p) (sgW p) j && idChk p [(tabP p j, 1024)] j

/-- What decoding the private key needs of the layout. -/
def dChk (p : Params) : Bool :=
  (List.range (nTab p)).all (fun j => tbChk p j &&
      (List.range 2).all fun h => decide (skS p (tabIx p j h) + sLen p ≤ p.skLen)) &&
    hashChk (sgR p) (sgW p) [⟨.x25, 32, 32⟩, ⟨.x26, oRND, 32⟩, ⟨.x27, 0, 64⟩] ⟨.x26, oMS, 64⟩ &&
    idChk p [(sc 0, 200), (sc 200, 640), (sc oMS, 64)] (nTab p) && inB (sgB p) (sc oMS) 64 &&
    decide (64 ≤ p.skLen)

theorem dChk_ok {p : Params} (h : Ok3 p) : dChk p = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem dChk_spec {p : Params} (hc : dChk p = true) :
    (∀ j < nTab p, tbChk p j = true ∧ ∀ h < 2, skS p (tabIx p j h) + sLen p ≤ p.skLen) ∧
    hashChk (sgR p) (sgW p) [⟨.x25, 32, 32⟩, ⟨.x26, oRND, 32⟩, ⟨.x27, 0, 64⟩] ⟨.x26, oMS, 64⟩ = true ∧
    idChk p [(sc 0, 200), (sc 200, 640), (sc oMS, 64)] (nTab p) = true ∧ inB (sgB p) (sc oMS) 64 = true ∧
    64 ≤ p.skLen := by
  simp only [dChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h1, h4⟩, h5⟩, h6⟩, hsk⟩ := hc
  exact ⟨h1, h4, h5, h6, hsk⟩

theorem sLen_eq (p : Params) : sLen p = 32 * bitlen (p.η + p.η) := by rw [← Nat.two_mul]

end VG.Proof.MlDsa.AArch64.Sign
