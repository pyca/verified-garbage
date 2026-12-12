module

public import VerifiedGarbage.Proof.Weierstrass.HambTop

/-!
# A signed comb of groups of full combs of different widths and a top comb

#7307's two-round comb of per-comb teeth (`HambShort`), for the teeth `tsG gs t`: groups
`gs` of `(count, width)` full combs, from the lowest bits, then a top comb of `t` teeth.
Comb `c` of group `g` is comb `gIdxG gs g + c` of the whole, from tooth
`gBitG gs g + c w` (`gStart_tsG`), and its digit is `2^(2 gBitG gs g)` times the uniform
comb's digit `c` of the bits from `2 gBitG gs g` on (`gDig_groupG`), whose rows are a
uniform comb's rows over `[2^(2 gBitG gs g)]P` (`hRows_groupG`). A round's additions,
from the top comb down to comb `0`, are those of `HambShort`'s `gPart`; `HSafeTG` says
none meets a multiple of `n`, which holds but perhaps for the last (`hsafeTG`), as
`HambTop`'s `HSafeT` for one group.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-! ## The groups -/

/-- The groups' combs, `count` of `width` teeth each, from the lowest bits, then a top comb
of `t` teeth. -/
def tsG (gs : List (Nat × Nat)) (t : Nat) : List Nat := gs.flatMap (fun g => List.replicate g.1 g.2) ++ [t]

/-- The index of group `g`'s first comb. -/
def gIdxG (gs : List (Nat × Nat)) (g : Nat) : Nat := ((gs.take g).map (·.1)).sum

/-- The first tooth of group `g`. -/
def gBitG (gs : List (Nat × Nat)) (g : Nat) : Nat := ((gs.take g).map (fun x => x.1 * x.2)).sum

theorem flatMap_replicate_lengthG (gs : List (Nat × Nat)) :
    (gs.flatMap (fun g => List.replicate g.1 g.2)).length = (gs.map (·.1)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [List.flatMap_cons, ih]

theorem flatMap_replicate_sumG (gs : List (Nat × Nat)) :
    (gs.flatMap (fun g => List.replicate g.1 g.2)).sum = (gs.map (fun x => x.1 * x.2)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [List.flatMap_cons, ih]

theorem tsG_length (gs : List (Nat × Nat)) (t : Nat) : (tsG gs t).length = gIdxG gs gs.length + 1 := by
  simp [tsG, gIdxG]

theorem tsG_sum (gs : List (Nat × Nat)) (t : Nat) : (tsG gs t).sum = gBitG gs gs.length + t := by
  simp [tsG, gBitG, flatMap_replicate_sumG]

theorem gIdxG_succ {gs : List (Nat × Nat)} {g : Nat} (hg : g < gs.length) :
    gIdxG gs (g + 1) = gIdxG gs g + (gs.getD g (0, 0)).1 := by
  unfold gIdxG
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hg,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
  simp

theorem gBitG_succ {gs : List (Nat × Nat)} {g : Nat} (hg : g < gs.length) :
    gBitG gs (g + 1) = gBitG gs g + (gs.getD g (0, 0)).1 * (gs.getD g (0, 0)).2 := by
  unfold gBitG
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hg,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
  simp

/-- The groups' combs as a list: group `g`'s, after those before it. -/
theorem flatMap_take_dropG (gs : List (Nat × Nat)) (g : Nat) :
    gs.flatMap (fun g => List.replicate g.1 g.2) =
      (gs.take g).flatMap (fun g => List.replicate g.1 g.2) ++
        (gs.drop g).flatMap (fun g => List.replicate g.1 g.2) := by
  rw [← List.flatMap_append, List.take_append_drop]

/-- Comb `c` of group `g` has the group's width. -/
theorem tsG_getD {gs : List (Nat × Nat)} {g c : Nat} (t : Nat) (hg : g < gs.length)
    (hc : c < (gs.getD g (0, 0)).1) :
    (tsG gs t).getD (gIdxG gs g + c) 0 = (gs.getD g (0, 0)).2 := by
  have hd : gs.drop g = gs.getD g (0, 0) :: gs.drop (g + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
    exact List.drop_eq_getElem_cons hg
  have hl : ((gs.take g).flatMap (fun g => List.replicate g.1 g.2)).length = gIdxG gs g := by
    rw [flatMap_replicate_lengthG]; rfl
  unfold tsG
  rw [flatMap_take_dropG gs g, hd, List.flatMap_cons, List.append_assoc, List.append_assoc,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hc)]
  simp only [List.getD_eq_getElem?_getD] at hc
  simp [hc]

/-- The top comb is the last, of `t` teeth. -/
theorem tsG_getD_top (gs : List (Nat × Nat)) (t : Nat) : (tsG gs t).getD (gIdxG gs gs.length) 0 = t := by
  have hl : (gs.flatMap (fun g => List.replicate g.1 g.2)).length = gIdxG gs gs.length := by
    rw [flatMap_replicate_lengthG, gIdxG, List.take_length]
  unfold tsG
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

/-- The first tooth of comb `c ≤ count` of group `g`. -/
theorem gStart_tsG {gs : List (Nat × Nat)} {g c : Nat} (t : Nat) (hg : g < gs.length)
    (hc : c ≤ (gs.getD g (0, 0)).1) :
    gStart (tsG gs t) (gIdxG gs g + c) = gBitG gs g + c * (gs.getD g (0, 0)).2 := by
  have hd : gs.drop g = gs.getD g (0, 0) :: gs.drop (g + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
    exact List.drop_eq_getElem_cons hg
  have hl : ((gs.take g).flatMap (fun g => List.replicate g.1 g.2)).length = gIdxG gs g := by
    rw [flatMap_replicate_lengthG]; rfl
  have hs : ((gs.take g).flatMap (fun g => List.replicate g.1 g.2)).sum = gBitG gs g := by
    rw [flatMap_replicate_sumG]; rfl
  unfold gStart tsG
  rw [flatMap_take_dropG gs g, hd, List.flatMap_cons, List.append_assoc, List.append_assoc,
    List.take_append, hl, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.sum_append, hs,
    List.take_append_of_le_length (by simpa using hc), List.take_replicate, Nat.min_eq_left hc,
    sum_replicate_nat]

/-- The top comb's first tooth: every group's teeth below it. -/
theorem gStart_tsG_top (gs : List (Nat × Nat)) (t : Nat) :
    gStart (tsG gs t) (gIdxG gs gs.length) = gBitG gs gs.length := by
  have hl : (gs.flatMap (fun g => List.replicate g.1 g.2)).length = gIdxG gs gs.length := by
    rw [flatMap_replicate_lengthG, gIdxG, List.take_length]
  unfold gStart tsG
  rw [List.take_append, hl, List.take_of_length_le (by omega), Nat.sub_self, List.take_zero, List.append_nil,
    flatMap_replicate_sumG, gBitG, List.take_length]

/-- The digit of comb `c` of `w` teeth from tooth `b + c w`: `2^(2b)` times the uniform comb's
digit `c` of the bits from `2b` on. -/
theorem gDig_groupG (B b w c i : Nat) :
    gDig B (b + c * w) w i = 2 ^ (2 * b) * hDig (B / 2 ^ (2 * b)) w 2 c i := by
  unfold gDig hDig
  rw [← isum_mul_left]
  refine isum_congr fun j _ => ?_
  simp only [hEps, Nat.testBit_div_two_pow]
  rw [show (c * w + j) * 2 + i + 2 * b = (b + c * w + j) * 2 + i by omega,
    show (b + c * w + j) * 2 = 2 * b + (c * w + j) * 2 by omega, Int.pow_add]
  split <;> grind

/-- The groups' rows of `GRows` (`spec` row `gIdxG g + c` at `(gBitG g + c w, w)`): rows of a uniform
comb over `[2^(2 gBitG g)]P` (`HRows`). -/
theorem hRows_groupG (hC : Law C) {P : Point C} {spec : List (Nat × Nat)} {rows : List (List (Nat × Nat))}
    (hR : GRows C P spec rows) {r nc b w : Nat} (hr : r + nc ≤ spec.length)
    (hspec : ∀ c < nc, spec.getD (r + c) (0, 0) = (b + c * w, w)) :
    HRows C (zmul (2 ^ (2 * b)) P) nc w 2 ((rows.drop r).take nc) := by
  have hcomb : ∀ c < nc, ∀ m, combAt ((rows.drop r).take nc) c m = combAt rows (r + c) m := fun c hc m => by
    simp only [combAt, List.getD_eq_getElem?_getD, List.getElem?_take, hc, ↓reduceIte, List.getElem?_drop]
  refine ⟨?_, fun c hc => ?_, fun c hc m hm => ?_⟩
  · rw [List.length_take, List.length_drop, hR.len]; omega
  · have := hR.lenR (r + c) (by omega)
    rw [hspec c hc] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hc, List.getElem?_drop] using this
  · have := hR.entry (r + c) (by omega)
    rw [hspec c hc] at this
    rw [hcomb c hc, ← this m hm, hC.zmul_mul hR.onP]
    congr 1
    unfold hVal hValQ
    rw [show (b + c * w) * 2 = 2 * b + c * w * 2 by omega, Int.pow_add]
    grind

/-! ## The additions' safety -/

/-- The rounds from `r` on, by Horner's rule: `Σ_{r≤i<st} 2^(i-r) gPart B ts i 0`. -/
def hHiTG (B : Nat) (ts : List Nat) (st r : Nat) : Int :=
  isum (fun x => 2 ^ x * gPart B ts (r + x) 0) (st - r)

theorem hHiTG_top (B : Nat) (ts : List Nat) (st : Nat) : hHiTG B ts st st = 0 := by simp [hHiTG, isum]

theorem hHiTG_step {B : Nat} {ts : List Nat} {st r : Nat} (hr : r < st) :
    hHiTG B ts st r = gPart B ts r 0 + 2 * hHiTG B ts st (r + 1) := by
  unfold hHiTG
  rw [show st - r = (st - (r + 1)) + 1 by omega, isum_succ', ← isum_mul_left]
  simp only [Nat.add_zero, Int.pow_zero, Int.one_mul]
  congr 1
  refine isum_congr fun x _ => ?_
  rw [show r + (x + 1) = r + 1 + x by omega, Int.pow_succ]
  grind

/-- The comb's sums never meet a multiple of `n` where `g` holds: before the top comb's
addition of each round but the first (after the doubling), and before the addition of comb
`j - 1` (`1 ≤ j < ts.length`, after those of combs `j` on) of each round. -/
def HSafeTG (C : Curve) (B : Nat) (ts : List Nat) (st : Nat) (g : Prop) : Prop :=
  g → (∀ i, i + 1 < st → ¬ (C.n : Int) ∣ 2 * hHiTG B ts st (i + 1) ∧
      ¬ (C.n : Int) ∣ (2 * hHiTG B ts st (i + 1) -
        gDig B (gStart ts (ts.length - 1)) (ts.getD (ts.length - 1) 0) i)) ∧
    (∀ i < st, ∀ j, 1 ≤ j → j < ts.length →
      ¬ (C.n : Int) ∣ (2 * hHiTG B ts st (i + 1) + gPart B ts i j) ∧
      ¬ (C.n : Int) ∣ (2 * hHiTG B ts st (i + 1) + gPart B ts i j -
        gDig B (gStart ts (j - 1)) (ts.getD (j - 1) 0) i))

/-- Both rounds: `2 (B mod 2^N) + 1 - 2^N` for `N = 2 Σ ts`, the bits the comb reads. -/
theorem hHiTG_zero (B : Nat) (ts : List Nat) :
    hHiTG B ts 2 0 = 2 * ((B % 2 ^ (2 * ts.sum) : Nat) : Int) + 1 - 2 ^ (2 * ts.sum) := by
  have h := gTotal (B := B) (ts0 := ts) (ts1 := ts) (Or.inl rfl)
  rw [show ts.sum + ts.sum = 2 * ts.sum by omega] at h
  rw [← h]
  simp only [hHiTG, Nat.sub_zero, isum, Int.pow_zero, Int.one_mul, Int.zero_add, Nat.zero_add, Int.pow_one]
  omega

/-- The additions of the comb of `ts` never meet a multiple of `n` but perhaps the last, comb
`0`'s of round `0` (`HambShort`'s `gamb_r1` and `gamb_r0`, for `2^N < 2 n`): `HSafeTG` where `g`
also says the last does not. -/
theorem hsafeTG {ts : List Nat} (hT : TeethOk ts) (hlen : 2 ≤ ts.length)
    (hn : 2 ^ (2 * ts.sum) < 2 * C.n) (hodd : C.n % 2 = 1) (B : Nat) {g : Prop}
    (hlast : g → ¬ (C.n : Int) ∣ (2 * gPart B ts 1 0 + gPart B ts 0 1 - gDig B 0 (ts.getD 0 0) 0)) :
    HSafeTG C B ts 2 g := by
  have hN : 2 ^ (ts.sum + ts.sum) < 2 * C.n := by rw [show ts.sum + ts.sum = 2 * ts.sum by omega]; exact hn
  have h1 : hHiTG B ts 2 1 = gPart B ts 1 0 := by
    simp only [hHiTG, Nat.reduceSub, isum, Int.pow_zero, Int.one_mul, Int.zero_add, Nat.add_zero]
  intro hg
  refine ⟨fun i hi => ?_, fun i hi j hj1 hjn => ?_⟩
  · obtain rfl : i = 0 := by omega
    obtain ⟨e1, e2⟩ := gamb_r0 (B := B) hT hT (by omega) (Or.inl rfl) hN hodd
      (j := ts.length) (by omega) (Nat.le_refl _)
    have e0 : gPart B ts 0 ts.length = 0 := by simp [gPart, isum]
    rw [e0, Int.add_zero] at e1 e2
    rw [h1]
    exact ⟨e1, e2 hlen⟩
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [h1]
      obtain ⟨e1, e2⟩ := gamb_r0 (B := B) hT hT (by omega) (Or.inl rfl) hN hodd
        (j := j) hj1 (by omega)
      refine ⟨e1, ?_⟩
      rcases Nat.lt_or_ge 1 j with hj2 | hj2
      · exact e2 hj2
      · obtain rfl : j = 1 := by omega
        rw [Nat.sub_self, gStart_zero]
        exact hlast hg
    · rw [show (1 + 1 : Nat) = 2 from rfl, hHiTG_top, Int.mul_zero, Int.zero_add]
      exact gamb_r1 (B := B) hT (Nat.le_refl _) hN hj1 hjn

/-- `n ∣ x` from `n ∣ 2 x`, for odd `n`. -/
private theorem dvd_of_dvd_two_oddG {n : Nat} (hodd : n % 2 = 1) {x : Int} (h : (n : Int) ∣ 2 * x) :
    (n : Int) ∣ x := by
  have e : x = ((n + 1) / 2 : Nat) * (2 * x) - (n : Int) * x := by
    have : (((n + 1) / 2 : Nat) : Int) * 2 = (n : Int) + 1 := by omega
    rw [← Int.mul_assoc, this, Int.add_mul, Int.one_mul]; omega
  rw [e]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h) (Int.dvd_mul_right _ _)

/-- The comb of `ts` over the bits of `B = k + c₀` (`N = 2 Σ ts`, `k < n ≤ 2^N < 2 n`): safe
(`HSafeTG`) where `n ∤ k - d` for its last digit `d` (comb `0`'s of round `0`), and both rounds give
`2 k - n`. -/
theorem hsafeTG_k {ts : List Nat} {k : Nat} (hT : TeethOk ts) (hlen : 2 ≤ ts.length)
    (hn : 2 ^ (2 * ts.sum) < 2 * C.n) (hN : C.n ≤ 2 ^ (2 * ts.sum)) (hodd : C.n % 2 = 1)
    (hk : k < C.n) :
    HSafeTG C (k + (2 ^ (2 * ts.sum) - 1 - C.n) / 2) ts 2
        (¬ (C.n : Int) ∣ ((k : Int) - gDig (k + (2 ^ (2 * ts.sum) - 1 - C.n) / 2) 0 (ts.getD 0 0) 0)) ∧
      hHiTG (k + (2 ^ (2 * ts.sum) - 1 - C.n) / 2) ts 2 0 = 2 * (k : Int) - C.n := by
  have hs1 : 1 ≤ ts.sum := by
    have := gStart_lt hT (show 0 < ts.length by omega)
    rw [gStart_zero] at this
    have hle := gStart_mono (ts := ts) (show 1 ≤ ts.length by omega) (Nat.le_refl _)
    rw [gStart_len] at hle
    have := gStart_succ (ts := ts) (c := 0) (by omega)
    rw [gStart_zero, Nat.zero_add] at this
    omega
  generalize hB : k + (2 ^ (2 * ts.sum) - 1 - C.n) / 2 = B
  have hTot : 2 * ((B % 2 ^ (2 * ts.sum) : Nat) : Int) + 1 - 2 ^ (2 * ts.sum) = 2 * (k : Int) - C.n := by
    rw [← hB]; exact total_k hk hN hodd (by omega)
  refine ⟨hsafeTG hT hlen hn hodd B fun hg hd => hg ?_, by rw [hHiTG_zero, hTot]⟩
  have h := gTotal (B := B) (ts0 := ts) (ts1 := ts) (Or.inl rfl)
  rw [show ts.sum + ts.sum = 2 * ts.sum by omega, hTot] at h
  have hs := gPart_step (B := B) (ts := ts) (i := 0) (j := 1) (Nat.le_refl _) (by omega)
  rw [Nat.sub_self, gStart_zero] at hs
  obtain ⟨m, hm⟩ := hd
  refine dvd_of_dvd_two_oddG hodd ⟨m + 1, ?_⟩
  rw [Int.mul_add, Int.mul_one]
  omega

end VG.Proof.Weierstrass
