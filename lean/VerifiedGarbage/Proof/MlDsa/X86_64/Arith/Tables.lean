module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Half
public import VerifiedGarbage.Proof.MlDsa.Sparse
import VerifiedGarbage.Proof.MlDsa.SmallBits
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on x86-64: products by a challenge, for either form of table

`vg_mldsa_small_table2` and `4`, `vg_mldsa_windows` and `vg_mldsa_add_windows`
have one contract for each form of the tables (`TableForm`). With either, the
last one adds the product by the challenge, or subtracts it (`add_half`, for
the tables of two coefficients in a byte).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Half

open VG VG.Spec VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa
open VG.Proof.MlDsa.Arith
open VG.Impl.MlDsa.X86_64.Arith.Small (TableForm)

/-! ## The contracts -/

/-- That of `vg_mldsa_add_windows`. -/
def addContract (T : TableForm) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  match T with
  | .byte => addWindowsContract A stack
  | .half => addHalfContract A stack

/-- That of `vg_mldsa_windows`. -/
def winContract (T : TableForm) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  match T with
  | .byte => windowsContract A stack
  | .half => windowsHalfContract A stack

/-- That of `vg_mldsa_small_table{η}`. -/
def tabContract (T : TableForm) (η : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  match T with
  | .byte => smallTableContract η A stack
  | .half => smallTableHalfContract η A stack

/-! ## What they write -/

/-- The table at `e` of the polynomial with the encoding `l`. -/
def TabOf (T : TableForm) (m : Mem) (e : Addr) (η : Nat) (l : List Byte) : Prop :=
  match T with
  | .byte => TableOf 1024 m e (tabB η) fun i => (bitUnpack l η η)[i]!
  | .half => HalfOf m e η fun i => (bitUnpack l η η)[i]!

/-- What `vg_mldsa_windows` writes at `b` for tables of two coefficients in a byte. -/
def ExtAt (m : Mem) (b : Addr) (η τ : Nat) (c : IPoly) : Prop := ∀ j < 256,
  (coeffAt m b j).toInt = (halfK η * (τ - flips (chal c) j 256) : Nat) - (tabB η * τ : Nat) ∧
    (coeffAt m b (256 + j)).toInt = (halfK η * flips (chal c) j 256 : Nat) - (tabB η * τ : Nat)

theorem TabOf.congr {T : TableForm} {m m' : Mem} {e : Addr} {η : Nat} {l : List Byte}
    (h : ∀ i < 1024, m' (e + BitVec.ofNat 64 i) = m (e + BitVec.ofNat 64 i)) (hs : TabOf T m e η l) : TabOf T m' e η l := by
  cases T with
  | byte => exact TableOf.congr h hs
  | half =>
    exact fun p hp => by
      rw [h p (Nat.lt_trans hp (by decide))]
      exact hs p hp

theorem coeff_congr {m m' : Mem} {a : Addr} {n : Nat} (h : ∀ i < 4 * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    {k : Nat} (hk : k < n) : coeffAt m' a k = coeffAt m a k := Mem.readW_congr fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega_using [hi, hk])

theorem ExtAt.congr {m m' : Mem} {b : Addr} {η τ : Nat} {c : IPoly}
    (h : ∀ i < 2048, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (hs : ExtAt m b η τ c) : ExtAt m' b η τ c :=
  fun j hj => by
    rw [coeff_congr (n := 512) h (by omega_using [hj]), coeff_congr (n := 512) h (by omega_using [hj])]
    exact hs j hj

/-! ## The sum -/

/-- The windows that have `s` at coefficient `j`. -/
theorem odd_sum (c : Nat → Nat) {j : Nat} (hj : j < 256) : ∀ n ≤ 256,
    sumNat (fun k => ((winOffs c n).getD k 0 + j) / 256 % 2) (winOffs c n).length = flips c j n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := odd_sum c hj n (Nat.le_of_succ_le hn)
    rw [winOffs, flips]
    by_cases h0 : c n = 0
    · rw [ite_eq_left h0, ite_eq_left h0, List.append_nil, ih, Nat.add_zero]
    · rw [ite_eq_right h0, ite_eq_right h0, List.length_append, List.length_singleton, sumNat, ← ih,
        sumNat_congr (h := fun (k : Nat) => ((winOffs c n).getD k 0 + j) / 256 % 2) fun k hk => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]]
      refine Nat.add_left_cancel_iff.mpr ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      by_cases h1 : c n = 1
      · rw [ite_eq_left h1]
        by_cases h2 : n ≤ j
        · rw [ite_eq_left (by simp only [h1, h2])]; omega_using [h2, hn, hj]
        · rw [ite_eq_right (by simp only [h1, h2]; decide)]; omega_using [h2, hn, hj]
      · rw [ite_eq_right h1]
        by_cases h2 : n ≤ j
        · rw [ite_eq_right (by simp only [h1, h2]; decide)]; omega_using [h2, hn, hj]
        · rw [ite_eq_left (by simp only [h1, h2])]; omega_using [h2, hn, hj]

/-- Coefficient `p` of the table of `s` with nothing lacking. -/
def fullV (η : Nat) (s : Nat → Int) (p : Nat) : Nat := (halfV η s p + (halfK η * (1 - p / 256 % 2) : Nat)).toNat

section
variable {m : Mem} {t : Addr} {η : Nat} {s : Nat → Int}

theorem HalfOf.nonneg (h : HalfOf m t η s) {p : Nat} (hp : p < 1024) : 0 ≤ halfV η s p := by
  by_cases h8 : p < 896
  · rw [← (h p h8).1]; exact Int.natCast_nonneg _
  · have := (h (p - 128) (by omega_using [hp])).2.1
    rw [Nat.sub_add_cancel (by omega_using [h8])] at this
    rw [← this]; exact Int.natCast_nonneg _

theorem HalfOf.full (h : HalfOf m t η s) {p : Nat} (hp : p < 1024) :
    (fullV η s p : Int) = halfV η s p + (halfK η * (1 - p / 256 % 2) : Nat) := by
  have := h.nonneg hp
  exact Int.toNat_of_nonneg (by omega_using [this])

/-- What a window reads. -/
theorem HalfOf.byte (h : HalfOf m t η s) {a o j : Nat} (ha : a ≤ 256) (ho : o ≤ 512) (hj : j < 256) :
    (halfByte m (t + BitVec.ofNat 64 a) o j : Int) = halfV η s (a + (o + j)) := by
  have e : ∀ x, t + BitVec.ofNat 64 a + BitVec.ofNat 64 x = t + BitVec.ofNat 64 (a + x) := fun x => by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  unfold halfByte winByte
  split
  · rename_i h1
    rw [e]
    exact (h _ (by omega_using [ha, ho, h1])).1
  · rename_i h1
    rw [e]
    have := (h (a + (o + (j - 128))) (by omega_using [ha, ho, hj])).2.1
    rwa [show a + (o + (j - 128)) + 128 = a + (o + j) by omega_using [h1]] at this

/-- The sum of windows, with what the table lacks. -/
theorem HalfOf.sum (h : HalfOf m t η s) {w : Addr} {a j : Nat} (ha : a = 0 ∨ a = 256) (hj : j < 256) : ∀ n,
    (∀ i < n, (coeffAt m w i).toNat ≤ 512) →
    sumNat (fun k => fullV η s (a + ((coeffAt m w k).toNat + j))) n = halfSum m w (t + BitVec.ofNat 64 a) n j +
      halfK η * (if a = 0 then n - sumNat (fun k => ((coeffAt m w k).toNat + j) / 256 % 2) n
        else sumNat (fun k => ((coeffAt m w k).toNat + j) / 256 % 2) n) ∧
      sumNat (fun k => ((coeffAt m w k).toNat + j) / 256 % 2) n ≤ n
  | 0, _ => by
    refine ⟨?_, Nat.le_refl _⟩
    simp only [sumNat, halfSum, Nat.sub_self, ite_self, Nat.mul_zero, Nat.add_zero]
  | n + 1, ho => by
    obtain ⟨ih, il⟩ := HalfOf.sum h ha hj n fun i hi => ho i (Nat.lt_succ_of_lt hi)
    have ho := ho n (Nat.lt_succ_self n)
    have hb := h.byte (a := a) (by omega_using [ha]) ho hj
    have hf := h.full (p := a + ((coeffAt m w n).toNat + j)) (by omega_using [ha, ho, hj])
    rw [← hb] at hf
    unfold halfSum at ih ⊢
    simp only [sumNat]
    rw [ih]
    generalize sumNat (fun k => ((coeffAt m w k).toNat + j) / 256 % 2) n = N at il ⊢
    generalize (coeffAt m w n).toNat + j = p at hf ⊢
    generalize sumNat _ n = H
    have hf' : fullV η s (a + p) = halfByte m (t + BitVec.ofNat 64 a) (coeffAt m w n).toNat j + halfK η * (1 - (a + p) / 256 % 2) := by
      exact Int.ofNat.inj (hf.trans (Int.natCast_add _ _).symm)
    rw [hf']
    generalize halfByte _ _ _ j = B
    have hp2 := Nat.mod_lt (p / 256) (by decide : 2 > 0)
    refine ⟨?_, by omega_using [il, hp2]⟩
    rcases ha with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, Nat.zero_add, show n + 1 - (N + p / 256 % 2) = (n - N) + (1 - p / 256 % 2) by omega_using [il, hp2],
        Nat.mul_add]
      omega_using []
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), show 1 - (256 + p) / 256 % 2 = p / 256 % 2 by omega_using [], Nat.mul_add]
      omega_using []

end

theorem halfK_add {η : Nat} (hη : η = 2 ∨ η = 4) : halfK η + η = tabB η := by rcases hη with rfl | rfl <;> rfl

theorem HalfOf.win {m : Mem} {t : Addr} {η : Nat} {v : IPoly} (hη : η = 2 ∨ η = 4) (h : HalfOf m t η fun i => v[i]!) :
    WinFn (fun p => fullV η (fun i => v[i]!) (0 + p)) (tabB η) ((toRq v)[·]!) ∧
      WinFn (fun p => fullV η (fun i => v[i]!) (256 + p)) (tabB η) fun i => -(toRq v)[i]! := by
  have hk := halfK_add hη
  have key : ∀ p < 1024, ofNat (fullV η (fun i => v[i]!) p) = ofNat (tabB η) +
      if p / 256 % 2 = 0 then -(toRq v)[p % 256]! else (toRq v)[p % 256]! := fun p hp => by
    have hf := h.full hp
    simp only [toRq_get v (Nat.mod_lt p (by decide : 256 > 0))]
    unfold halfV at hf
    dsimp only at hf
    split
    · rename_i h2
      rw [ite_eq_left h2, h2, Nat.sub_zero, Nat.mul_one] at hf
      rw [← ofInt_neg]
      exact ofNat_int (by omega_using [hf, hk])
    · rename_i h2
      rw [ite_eq_right h2, show p / 256 % 2 = 1 by omega_using [h2], Nat.sub_self, Nat.mul_zero] at hf
      exact ofNat_int (by omega_using [hf])
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only
    rw [Nat.zero_add]
    exact key i (Nat.lt_trans hi (by decide))
  · dsimp only
    rw [key (256 + i) (by omega_using [hi]), Nat.add_mod_left]
    by_cases h2 : i / 256 % 2 = 0
    · rw [ite_eq_left h2, ite_eq_right (by omega_using [h2])]
      grind
    · rw [ite_eq_right h2, ite_eq_left (by omega_using [h2])]

/-- The offsets are of windows. -/
theorem win_off {m : Mem} {w : Addr} {τ : Nat} {c : IPoly} (hc : Chal τ c) (hw : WinAt m w c) : ∀ i < τ, (coeffAt m w i).toNat ≤ 512 := fun i hi => by
  rw [← hc.len] at hi
  rw [hw i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact winOffs_le _ 256 (Nat.le_refl _) _ (List.getElem_mem hi)

/-- `flips`, from the offsets in memory. -/
theorem odd_mem {m : Mem} {w : Addr} {τ : Nat} {c : IPoly} (hc : Chal τ c) (hw : WinAt m w c) {j : Nat} (hj : j < 256) :
    sumNat (fun k => ((coeffAt m w k).toNat + j) / 256 % 2) τ = flips (chal c) j 256 := by
  rw [← odd_sum (chal c) hj 256 (Nat.le_refl _), hc.len]
  exact sumNat_congr fun k hk => by rw [hw k (by rw [hc.len]; exact hk)]

/-- The start of the windows of `-cs` (if `neg`) or `cs`. -/
abbrev negA (neg : Bool) : Nat := bif neg then 256 else 0

theorem coeff_add (m : Mem) (b : Addr) (j : Nat) : coeffAt m (b + BitVec.ofNat 64 1024) j = coeffAt m b (256 + j) := by
  unfold coeffAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 + 4 * j = 4 * (256 + j) by omega_using []]

/-- What `vg_mldsa_add_windows` adds beside the windows. -/
theorem ExtAt.at {m : Mem} {w : Addr} {η τ group : Nat} {c : IPoly} {neg : Bool} (h : ExtAt m (w + BitVec.ofNat 64 1376) η τ c)
    (hg : group % 2 = bif neg then 0 else 1) {j : Nat} (hj : j < 256) :
    (coeffAt m (extA w group) j).toInt = (halfK η * (if negA neg = 0 then τ - flips (chal c) j 256 else flips (chal c) j 256) : Nat) -
      (tabB η * τ : Nat) := by
  unfold extA
  cases neg with
  | false =>
    rw [ite_eq_left (show group % 2 = 1 from hg)]
    exact (h j hj).1
  | true =>
    rw [ite_eq_right (by rw [show group % 2 = 0 from hg]; decide), show w + BitVec.ofNat 64 2400 = w + BitVec.ofNat 64 1376 + BitVec.ofNat 64 1024 by
      rw [BitVec.add_assoc]; rfl, coeff_add]
    exact (h j hj).2

/-- What the sizes of the parameter sets satisfy. -/
def halfOk (η τ : Nat) : Bool :=
  decide ((η = 2 ∧ 4 ≤ τ ∧ τ ≤ 60 ∧ (τ % 4 = 0 ∨ τ % 4 = 3)) ∨ (η = 4 ∧ 3 ≤ τ ∧ τ ≤ 49 ∧ τ % 3 ≤ 1))

theorem halfOk_le {η τ : Nat} (h : halfOk η τ = true) : (η = 2 ∨ η = 4) ∧ halfK η * τ ≤ 4096 ∧ tabB η * τ ≤ 4096 := by
  simp only [halfOk, decide_eq_true_eq] at h
  rcases h with ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩
  · exact ⟨.inl rfl, by rw [show halfK 2 = 3 from rfl]; omega_using [h], by rw [show tabB 2 = 5 from rfl]; omega_using [h]⟩
  · exact ⟨.inr rfl, by rw [show halfK 4 = 7 from rfl]; omega_using [h], by rw [show tabB 4 = 11 from rfl]; omega_using [h]⟩

theorem halfPre {m : Mem} {f w t : Addr} {η τ : Nat} {c : IPoly} {v : IPoly} {neg : Bool} (ho : halfOk η τ = true)
    (hf : Reduced m f) (hc : Chal τ c) (hw : WinAt m w c) (hx : ExtAt m (w + BitVec.ofNat 64 1376) η τ c)
    (ht : HalfOf m t η fun i => v[i]!) :
    HalfPre m f w (t + BitVec.ofNat 64 (negA neg)) τ (255 / (2 * tabB η) - bif neg then 1 else 0) := by
  obtain ⟨hη, hk, hb⟩ := halfOk_le ho
  have hg : (255 / (2 * tabB η) - bif neg then 1 else 0) % 2 = bif neg then 0 else 1 := by
    rcases hη with rfl | rfl <;> cases neg <;> rfl
  refine ⟨hf, win_off hc hw, fun j hj => ?_, ?_⟩
  · have hx := hx.at hg hj
    have hl := SmallBits.flips_le (chal c) j 256
    rw [hc.len] at hl
    have : halfK η * (if negA neg = 0 then τ - flips (chal c) j 256 else flips (chal c) j 256) ≤ halfK η * τ :=
      Nat.mul_le_mul_left _ (by split <;> omega_using [hl])
    rw [hx]
    generalize halfK η * (if negA neg = 0 then _ else _) = A at this ⊢
    exact ⟨by omega_using [hb], by omega_using [this, hk]⟩
  · simp only [halfOk, decide_eq_true_eq] at ho
    rcases ho with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
    · refine .inl ⟨by cases neg <;> decide, h1, h2, h3, fun i hi => ?_⟩
      have := ht (negA neg + i) (by cases neg <;> simp only [negA, Bool.cond_true, Bool.cond_false] <;> omega_using [hi])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this.2.2
    · exact .inr ⟨by cases neg <;> decide, h1, h2, h3⟩

/-- Adding the windows of the table of `v`, and what makes up for it, adds `c · v`, or subtracts it. -/
theorem add_half {m m' : Mem} {f w t : Addr} {η τ : Nat} {c v : IPoly} {F : Poly} {neg : Bool} (ho : halfOk η τ = true)
    (hc : Chal τ c) (hw : WinAt m w c) (hx : ExtAt m (w + BitVec.ofNat 64 1376) η τ c) (ht : HalfOf m t η fun i => v[i]!)
    (hF : PolyIs m f F)
    (hp : ∀ j < 256, ((coeffAt m' f j).toNat : Int) = ((coeffAt m f j).toNat + halfSum m w (t + BitVec.ofNat 64 (negA neg)) τ j +
      (coeffAt m (extA w (255 / (2 * tabB η) - bif neg then 1 else 0)) j).toInt) % (q : Int)) :
    PolyIs m' f ((bif neg then sub else add) F (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq v))))) := by
  obtain ⟨hη, hk, hb⟩ := halfOk_le ho
  have hbq : tabB η * τ ≤ q := Nat.le_trans hb (by decide)
  have hg : (255 / (2 * tabB η) - bif neg then 1 else 0) % 2 = bif neg then 0 else 1 := by
    rcases hη with rfl | rfl <;> cases neg <;> rfl
  have hp' : ∀ j < 256, (coeffAt m' f j).toNat = ((coeffAt m f j).toNat +
      sumNat (fun k => fullV η (fun i => v[i]!) (negA neg + ((coeffAt m w k).toNat + j))) τ + q - tabB η * τ) % q := fun j hj => by
    have h1 := hp j hj
    have h2 := (ht.sum (w := w) (a := negA neg) (by cases neg <;> decide) hj τ (win_off hc hw)).1
    rw [odd_mem hc hw hj] at h2
    rw [hx.at hg hj] at h1
    rw [h2]
    generalize halfK η * (if negA neg = 0 then _ else _) = A at h1 ⊢
    generalize halfSum m w _ τ j = B at h1 ⊢
    generalize tabB η * τ = C at h1 hbq ⊢
    generalize (coeffAt m f j).toNat = X at h1 ⊢
    generalize (coeffAt m' f j).toNat = Y at h1 ⊢
    rw [q_eq] at h1 hbq ⊢
    omega_using [h1, hbq]
  cases neg with
  | false =>
    obtain ⟨r, h⟩ := winFn_add hc hw (ht.win hη).1 hbq hp'
    refine ⟨r, ext_getElem! fun j hj => ?_⟩
    rw [h j hj, hF.2, Bool.cond_false, add_get _ _ hj, inv_mul _ _ hj]
  | true =>
    obtain ⟨r, h⟩ := winFn_add hc hw (ht.win hη).2 hbq hp'
    refine ⟨r, ext_getElem! fun j hj => ?_⟩
    rw [h j hj, hF.2, Bool.cond_true, sub_get _ _ hj, inv_mul _ _ hj, mulR_neg]
    grind

/-- What `vg_mldsa_windows` needs of the challenge, and writes. -/
theorem cntPre_of {m : Mem} {p : Addr} {τ k bias : Nat} {c : IPoly} (hc : Chal τ c) (hτ : τ ≤ 60) (h : PolyIs m p (toRq c)) (hk : k ≤ 7)
    (hb : bias ≤ 1000) : CntPre m p τ k bias :=
  ⟨hc.at hτ h, by rw [show winOffs (chalOf m p) 256 = _ from winOffs_congr fun i hi => polyIs_toNat h hi]; exact hc.len.symm, hk, hb⟩

theorem flips_congr {c c' : Nat → Nat} (j : Nat) : ∀ {n}, (∀ i < n, c i = c' i) → flips c j n = flips c' j n
  | 0, _ => rfl
  | n + 1, h => by rw [flips, flips, flips_congr j fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem extAt_of {m m' : Mem} {p b : Addr} {η τ : Nat} {c : IPoly} (hc : Chal τ c) (h : PolyIs m p (toRq c))
    (hp : ∀ j < 256, (coeffAt m' b j).toInt =
        (halfK η * ((winOffs (chalOf m p) 256).length - flips (chalOf m p) j 256) : Nat) - ((tabB η * τ : Nat) : Int) ∧
      (coeffAt m' b (256 + j)).toInt = (halfK η * flips (chalOf m p) j 256 : Nat) - ((tabB η * τ : Nat) : Int)) :
    ExtAt m' b η τ c := fun j hj => by
  have e : ∀ i < 256, chalOf m p i = chal c i := fun i hi => polyIs_toNat h hi
  have := hp j hj
  rwa [winOffs_congr e, hc.len, flips_congr j e] at this

end VG.Proof.MlDsa.X86_64.Half
