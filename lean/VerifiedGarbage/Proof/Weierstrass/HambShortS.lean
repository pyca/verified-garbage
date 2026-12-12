module

-- separate module: the math of the signed comb of one accumulator and a narrower top comb that every target's comb
-- shares (one target's module never imports another's).

public import VerifiedGarbage.Proof.Weierstrass.HambShort
public import VerifiedGarbage.Proof.Weierstrass.HambDec
public import VerifiedGarbage.Proof.Weierstrass.XyzzAny
public import VerifiedGarbage.Proof.Framework.IsPrime
import VerifiedGarbage.Proof.Weierstrass.JacIP
import VerifiedGarbage.Proof.Weierstrass.HambSafe
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The signed comb of one accumulator and a narrower top comb, on any target

Two rounds of `J` combs of `w` teeth and a top comb of `w'`
(`Proof/Weierstrass/HambShort.lean`): the rounds' widths (`sTs`) and rows'
starts (`sSpec`), the full combs' digits as steps of `gPart` and the top
comb's alone (`gPart_stepS`, `gPart_topS`), the full combs' rows as
`HambOk`'s table and the top comb's entry (`hambOk_of_gRowsS`, `top_entryD`),
what the curve's group needs (`SSafe`), every scalar below `n` safe at the
last addition by the kernel's check (`lastSafe_of_evCheck`), and an XYZZ
accumulator in homogeneous coordinates (`invZ_toh`).

Moved out of `Proof/Weierstrass/PPC64LE/TCombS.lean` for the other targets'
combs.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

/-! ## The widths -/

/-- The rows' starts (in teeth) and widths: `J` combs of `w`, then one of `w'`. -/
def sSpec (w J w' : Nat) : List (Nat × Nat) := (List.range J).map (fun c => (c * w, w)) ++ [(J * w, w')]

/-- A round's widths. -/
def sTs (w J w' : Nat) : List Nat := List.replicate J w ++ [w']

theorem sSpec_length (w J w' : Nat) : (sSpec w J w').length = J + 1 := by simp [sSpec]

theorem sSpec_lo {w J w' c : Nat} (hc : c < J) : (sSpec w J w').getD c (0, 0) = (c * w, w) := by
  simp only [sSpec, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hc)]
  simp [hc]

theorem sSpec_top (w J w' : Nat) : (sSpec w J w').getD J (0, 0) = (J * w, w') := by
  simp only [sSpec, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem sTs_length (w J w' : Nat) : (sTs w J w').length = J + 1 := by simp [sTs]

theorem sTs_lo {w J w' c : Nat} (hc : c < J) : (sTs w J w').getD c 0 = w := by
  simp only [sTs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hc)]
  simp [hc]

theorem sTs_top (w J w' : Nat) : (sTs w J w').getD J 0 = w' := by
  simp only [sTs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem sTs_sum (w J w' : Nat) : (sTs w J w').sum = w * J + w' := by
  simp [sTs, List.sum_replicate_nat, Nat.mul_comm]

theorem sTs_start {w J w' : Nat} : ∀ {c : Nat}, c ≤ J → gStart (sTs w J w') c = c * w
  | 0, _ => by rw [gStart_zero, Nat.zero_mul]
  | c + 1, hc => by
    rw [gStart_succ (by rw [sTs_length]; omega_using [hc]), sTs_start (by omega_using [hc]),
      sTs_lo (by omega_using [hc]), Nat.succ_mul]

theorem sTs_teeth {w J w' : Nat} (hw : 1 ≤ w) (hw' : 1 ≤ w') : TeethOk (sTs w J w') := by
  intro c hc
  rw [sTs_length] at hc
  by_cases h : c < J
  · rw [sTs_lo h]; exact hw
  · obtain rfl : c = J := by omega_using [h, hc]
    rw [sTs_top]; exact hw'

/-- A full comb's digit, in either form. -/
theorem hDig_g (B w c i : Nat) : hDig B w 2 c i = gDig B (c * w) w i := rfl

/-- The full combs' digits: steps of `gPart`. -/
theorem gPart_stepS {B w J w' i j : Nat} (h1 : 1 ≤ j) (hj : j ≤ J) :
    gPart B (sTs w J w') i (j - 1) = gPart B (sTs w J w') i j + hDig B w 2 (j - 1) i := by
  rw [gPart_step h1 (by rw [sTs_length]; omega_using [hj]), sTs_start (by omega_using [hj]),
    sTs_lo (by omega_using [h1, hj]), hDig_g, Int.add_comm]

/-- The top comb alone. -/
theorem gPart_topS (B w J w' i : Nat) : gPart B (sTs w J w') i J = gDig B (J * w) w' i := by
  have e := gPart_step (B := B) (ts := sTs w J w') (i := i) (j := J + 1) (by omega_using [])
    (Nat.le_of_eq (sTs_length w J w').symm)
  rw [Nat.add_sub_cancel] at e
  rw [e, sTs_start (Nat.le_refl _), sTs_top, show J + 1 = (sTs w J w').length by rw [sTs_length], gPart_top,
    Int.add_zero]

/-! ## The rows -/

/-- The full combs' rows are the table `HambOk` wants. -/
theorem hambOk_of_gRowsS {C : Curve} {P : Point C} {w J w' : Nat} {tbl : List (List (Nat × Nat))}
    (hR : GRows C P (sSpec w J w') tbl) : HambOk C P J w 2 (tbl.take J) := by
  have hl : tbl.length = J + 1 := by rw [hR.len, sSpec_length]
  have tk : ∀ c < J, (tbl.take J).getD c [] = tbl.getD c [] := fun c hc => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hc, ↓reduceIte]
  refine ⟨by simp only [List.length_take, hl]; omega_using [], fun c hc => ?_, fun c hc m hm => ?_,
    fun c hc m hm => ?_, hR.onP, hR.dbl, hR.ord⟩
  · rw [tk c hc]
    have := hR.lenR c (by rw [sSpec_length]; omega_using [hc])
    rwa [sSpec_lo hc] at this
  · simp only [combAt]; rw [tk c hc]
    have := hR.lt c (by rw [sSpec_length]; omega_using [hc]) m (by rw [sSpec_lo hc]; exact hm)
    exact this
  · simp only [combAt]; rw [tk c hc]
    have := hR.entry c (by rw [sSpec_length]; omega_using [hc]) m (by rw [sSpec_lo hc]; exact hm)
    rw [sSpec_lo hc] at this
    simp only [combAt] at this
    rw [← this, hVal, hValQ, Nat.mul_assoc]

theorem hTop_shift (B a w' i : Nat) : hTop (B >>> (2 * a)) w' 2 0 i = gTop B a w' i := by
  simp only [hTop, gTop, Nat.testBit_shiftRight]
  congr 1; omega_using []

theorem hIdx_shift (B a w' i : Nat) : hIdx (B >>> (2 * a)) w' 2 0 i = gEnt B a w' i := by
  have e : hLow (B >>> (2 * a)) w' 2 0 i = gLow B a w' i := hornerS_congr fun j _ => by
    simp only [hBitN, Nat.testBit_shiftRight]
    congr 2; omega_using []
  simp only [hIdx, gEnt, e, hTop_shift]

/-- The top comb's entry, from row `J` of the table. -/
theorem top_entryD {C : Curve} {P : Point C} {w J w' : Nat} {tbl : List (List (Nat × Nat))}
    (hR : GRows C P (sSpec w J w') tbl) (B i : Nat) :
    zmul (gDig B (J * w) w' i) P =
      if hTop (B >>> (2 * (J * w))) w' 2 0 i then
        ptN C (combAt tbl J (hIdx (B >>> (2 * (J * w))) w' 2 0 i))
      else negPt (ptN C (combAt tbl J (hIdx (B >>> (2 * (J * w))) w' 2 0 i))) := by
  have := gDig_pt hR (r := J) (by rw [sSpec_length]; omega_using []) B i
  rw [sSpec_top] at this
  rw [this, hTop_shift, hIdx_shift]

/-- What the comb needs of the curve: the group's order `n`, odd, prime to
every smaller number, with `2^N < 2 n`. -/
structure SSafe (C : Curve) (N : Nat) : Prop where
  nG : mul C.n (G C) = .infinity
  n0 : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1
  bound : 2 ^ N < 2 * C.n

theorem SSafe.of_prime {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) (hp : IsPrime C.n)
    (hodd : C.n % 2 = 1) {N : Nat} (hb : 2 ^ N < 2 * C.n) : SSafe C N :=
  ⟨nG_of hC hP h2 hn, Nat.lt_of_lt_of_le (by decide) hp.1, fun m h0 h1 => by
    rcases hp.2 _ (Nat.gcd_dvd_right m C.n) with h | h
    · exact h
    · have : C.n ∣ m := h ▸ Nat.gcd_dvd_left m C.n
      exact absurd (Nat.le_of_dvd h0 this) (Nat.not_le.mpr h1), hodd, hb⟩

variable {C : Curve} in
theorem zmul_ne_of_ndvd (hC : Law C) {P : Point C} (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    {N : Nat} (hS : SSafe C N) {a b : Int} (h : ¬ (C.n : Int) ∣ a - b) : zmul a P ≠ zmul b P :=
  fun e => h (hC.zmul_dvd_half hP h2 hS.nG hS.n0 hS.cop e)

variable {C : Curve} in
theorem zmul_ne_inf_of_ndvd (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) {N : Nat} (hS : SSafe C N) {a : Int} (h : ¬ (C.n : Int) ∣ a) :
    zmul a P ≠ .infinity := by
  have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  rw [← h0]
  exact zmul_ne_of_ndvd hC hP h2 hS (by rwa [Int.sub_zero])

/-! ## The last addition, for every scalar below `n` -/

/-- The comb's last addition is exact for every `k < n` when no pattern of the
bottom comb's round-0 bits is that of the one `k` it could fail for
(`evCheck`, which the kernel evaluates per curve; `gamb_last`, `gTotal`). -/
theorem lastSafe_of_evCheck {n w J w' : Nat} (hw : 1 ≤ w) (hJ : 1 ≤ J) (hodd : n % 2 = 1)
    (hnN : n ≤ 2 ^ (2 * (w * J + w')))
    (hchk : evCheck n ((2 ^ (2 * (w * J + w')) - 1 - n) / 2) w (fun e => 2 * evDig w 0 e) ((n + 1) / 2 : Nat) = true)
    {k : Nat} (hk : k < n) :
    ¬ (n : Int) ∣ (2 * gPart (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) (sTs w J w') 1 0 +
      gPart (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) (sTs w J w') 0 1 -
      gDig (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) 0 w 0) := by
  intro hd
  generalize hX : 2 ^ (2 * (w * J + w')) = X at hnN hchk hd
  generalize hB : k + (X - 1 - n) / 2 = B at hd
  have hBX : B < X := by omega_using [hB, hk, hnN]
  have el := gamb_last (B := B) (ts0 := sTs w J w') (ts1 := sTs w J w') (by rw [sTs_length]; omega_using [])
  rw [sTs_lo (by omega_using [hJ])] at el
  have hXi : (2 : Int) ^ (2 * (w * J + w')) = (X : Int) := by rw [← hX]; push_cast; rfl
  rw [el, gTotal B (.inl rfl), sTs_sum,
    show w * J + w' + (w * J + w') = 2 * (w * J + w') by omega_using [], hX, Nat.mod_eq_of_lt hBX, hXi] at hd
  have hwJ : 1 * 1 ≤ w * J := Nat.mul_le_mul hw hJ
  have hX2 : X % 2 = 0 := by
    rw [← hX, show 2 * (w * J + w') = (2 * (w * J + w') - 1) + 1 by omega_using [hwJ], Nat.pow_succ,
      Nat.mul_mod_left]
  have e0 : 2 * B + 1 + n = 2 * k + X := by omega_using [hB, hk, hnN, hodd, hX2]
  have e1 := congrArg (fun x : Nat => (x : Int)) e0
  push_cast at e1
  have hinv : (n : Int) ∣ 2 * (((n + 1) / 2 : Nat) : Int) - 1 :=
    ⟨1, by have : 2 * ((n + 1) / 2) = n + 1 := by omega_using [hodd]
           have e2 := congrArg (fun x : Nat => (x : Int)) this
           push_cast at e2; omega_using [e2]⟩
  refine of_evCheck (a := 2) hchk hinv hk ?_
  rw [hB, ← hDig_evBits (c := 0) (L := w) B (by omega_using []), hDig_g, Nat.zero_mul]
  have e3 : (2 : Int) * k - 2 * gDig B 0 w 0 =
      (2 * (B : Int) + 1 - X - 2 * gDig B 0 w 0) + n := by omega_using [e1]
  rw [e3]
  exact Int.dvd_add hd (Int.dvd_refl _)

/-- XYZZ coordinates in homogeneous ones: a triple of the point, or, for `O`,
a zero `Z`. -/
theorem invZ_toh {C : Curve} (hC : Law C) {X Y ZZ ZZZ : Fe C} {A : Point C} (h : InvZ C X Y ZZ ZZZ A) :
    Rep C (X * ZZZ) (Y * ZZ) (ZZ * ZZZ) A ∨ (A = .infinity ∧ ZZ * ZZZ = 0) := by
  obtain o := InvZ.out hC h
  by_cases h0 : ZZ * ZZZ = 0
  · refine .inr ⟨?_, h0⟩
    simp only [h0, ↓reduceIte] at o
    cases A with
    | infinity => rfl
    | affine x y => exact absurd rfl o.1
  · simp only [h0, ↓reduceIte] at o
    exact .inl o

end VG.Proof.Weierstrass
