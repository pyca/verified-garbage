module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Odd
public import VerifiedGarbage.Proof.Weierstrass.PlaneOdd
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Plane

/-!
# P-384 on x86-64 with AVX512_IFMA: the odd tables' values are the odd multiples

The atoms of the odd tables' code (`oVal`, `Proof/Fe48/X86_64/P384Odd.lean`) in lane `k` are the values that
`oddPre` and `OddPre.table` (`Proof/Weierstrass/PlaneOdd.lean`) give from part `k`'s inputs, with `O` the product of
the other lanes' `D K₄` (`oP_O`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Odd

open VG VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64
open VG.X86_64 VG.Proof.Fe48.X86_64.P384Plane VG.Proof.Fe48.X86_64.P384N

variable {C : Curve}

theorem thirds_lk {s t H b WW TT SS BB CC LL : Fe C} (hW : WW = (H - s) * b) (hT : TT = t * b) (hS : SS = s * b)
    (hB : BB = 4 * TT * (WW + SS)) (hC : CC = 4 * TT * WW) (hL : LL = (WW + SS + TT) * (WW + SS + TT)) :
    (thirdsF s t H b).1 = LL + BB - CC ∧ (thirdsF s t H b).2.1 = 3 * BB * SS ∧
      (thirdsF s t H b).2.2.1 = LL - 2 * BB - CC ∧ (thirdsF s t H b).2.2.2 = 3 * BB * (WW - TT) ∧
      thirdsL s t H b = WW + SS + TT := by
  subst hW hT hS hB hC hL
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [thirdsF]
  grind

/-- Part `k`'s values before the lanes are joined. -/
abbrev oPre (I : Nat → OddIn C.p) (k : Nat) : OddPre C :=
  oddPre (I k).s0 (I k).t0 (I k).H0 (I k).eta0 (I k).e1 (I k).s2 (I k).eta2 (I k).t2 (I k).H2

theorem lane_pre (I : Nat → OddIn C.p) (k : Nat) :
    (oPre I k).X1 = oL_X1 I k ∧ (oPre I k).Y1 = oP_Y1 I k ∧ (oPre I k).X3 = oL_X3 I k ∧
    (oPre I k).Y3 = oP_Y3 I k ∧ (oPre I k).X4 = oL_X4 I k ∧ (oPre I k).Y4 = oP_Y4 I k ∧
    (oPre I k).X12 = oL_X12 I k ∧ (oPre I k).Y12 = oP_Y12 I k ∧ (oPre I k).vv = oP_vv I k ∧
    (oPre I k).K4 = oL_K4 I k := by
  obtain ⟨a1, a2, a3, a4, -⟩ := thirds_lk (WW := oP_wwA I k) (TT := oP_ttA I k) (SS := oP_ssA I k) (BB := oP_BA I k)
    (CC := oP_CA I k) (LL := oP_LLA I k) rfl rfl rfl rfl rfl rfl
  obtain ⟨b1, b2, b3, b4, b5⟩ := thirds_lk (s := (I k).s2) (t := (I k).t2) (H := (I k).H2) (b := (I k).eta0) (WW := oP_wwB I k) (TT := oP_ttB I k) (SS := oP_ssB I k) (BB := oP_BB I k)
    (CC := oP_CB I k) (LL := oP_LLB I k) rfl rfl rfl rfl rfl rfl
  refine ⟨a1, a2, a3, a4, b1, b2, b3, b4, rfl, ?_⟩
  show (thirdsF _ _ _ _).1 * (thirdsF _ _ _ _).1 - 2 * (thirdsL _ _ _ _ * (thirdsF _ _ _ _).2.1) = _
  rw [b1, b2, b5]; rfl

theorem ofn1 {m : Nat} [NeZero m] : Fin.ofNat m 1 = 1 := rfl
theorem ofn2 {m : Nat} [NeZero m] : Fin.ofNat m 2 = 2 := rfl
theorem ofn3 {m : Nat} [NeZero m] : Fin.ofNat m 3 = 3 := rfl

/-- The code's entries are the lane's table at `O = oP_O`. -/
theorem lane_table (I : Nat → OddIn C.p) (k : Nat) :
    (oPre I k).table (oP_O I k) =
      [(oP_x0 I k, oP_y0 I k), (oP_x1 I k, oP_y1 I k), (oL_x2 I k, oL_y2 I k), (oL_x3 I k, oL_y3 I k),
       (oL_x4 I k, oL_y4 I k), (oL_x5 I k, oL_y5 I k), (oL_x6 I k, oL_y6 I k), (oL_x7 I k, oL_y7 I k)] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := lane_pre I k
  simp only [OddPre.table, chordS, OddPre.D, OddPre.p0, OddPre.p1, OddPre.d0, OddPre.d1, OddPre.d2, OddPre.d3,
    h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [oP_x0, oP_y0, oP_x1, oP_y1, oL_x2, oL_y2, oL_x3, oL_y3, oL_x4, oL_y4, oL_x5, oL_y5, oL_x6, oL_y6,
    oL_x7, oL_y7, oP_Yp2, oP_Yp3, oP_Yp4, oP_Yp5, oP_Yp6, oP_Yp7, oP_sq2, oP_sq3, oP_sq4, oP_sq5, oP_sq6, oP_sq7,
    oP_sl2, oP_sl3, oP_sl4, oP_sl5, oP_sl6, oP_sl7, oP_eA, oP_eB, oP_eC, oP_eD, oP_q0, oP_q1, oP_xf4, oP_xf12,
    oP_f3, oP_FF, oP_F, oP_vo, oP_D, oP_p0, oP_p1, ofn2, ofn3]
  generalize oL_X1 I k = X1, oP_Y1 I k = Y1, oL_X3 I k = X3, oP_Y3 I k = Y3, oL_X4 I k = X4, oP_Y4 I k = Y4,
    oL_X12 I k = X12, oP_Y12 I k = Y12, oP_vv I k = vv, oP_O I k = O
  generalize (X1 - X4) * (X4 - X3) * ((X1 - X12) * (X3 - X12)) = D
  generalize vv * O = vo
  generalize vo * D = F
  generalize 3 * vo * ((X1 - X12) * (X3 - X12)) = q0
  generalize 3 * vo * ((X1 - X4) * (X4 - X3)) = q1
  generalize (Y4 - Y1) * (q0 * (X4 - X3)) = s2
  generalize (Y3 - Y4) * (q0 * (X1 - X4)) = s3
  generalize (Y12 + Y3) * (q1 * (X1 - X12)) = s4
  generalize (Y12 + Y1) * (q1 * (X3 - X12)) = s5
  generalize (Y12 - Y1) * (q1 * (X3 - X12)) = s6
  generalize (Y12 - Y3) * (q1 * (X1 - X12)) = s7
  simp only [List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem lt8 {i : Nat} (h : i < 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
theorem lt4 {i : Nat} (h : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

/-- The odd tables' code leaves part `p`'s `(2i + 1)Q` at `4 + 4i + p` (x) and `36 + 4i + p` (y), at the scale of
`oPre`'s table with `O = oP_O`. -/
theorem odd_vals (I : Nat → OddIn C.p) {i p : Nat} (hi : i < 8) (hp : p < 4) :
    evF (oEnv I) (oS10.getD (4 + 4 * i + p) []) = (((oPre I p).table (oP_O I p)).getD i (0, 0)).1 ∧
    evF (oEnv I) (oS10.getD (36 + 4 * i + p) []) = (((oPre I p).table (oP_O I p)).getD i (0, 0)).2 := by
  rw [lane_table]
  rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases lt4 hp with rfl | rfl | rfl | rfl <;>
  simp only [oS10, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, Nat.reduceMul, evF, oEnv, Nat.reduceDiv,
    Nat.reduceMod, oVal, Bool.cond_false, oL_x2, oL_y2, oL_x3, oL_y3, oL_x4, oL_y4, oL_x5, oL_y5,
    oL_x6, oL_y6, oL_x7, oL_y7, oP_nx2, oP_ny2, oP_nx3, oP_ny3, oP_nx4, oP_ny4, oP_nx5, oP_ny5, oP_nx6, oP_ny6, oP_nx7,
    oP_ny7, ofn1] <;> constructor <;> grind

/-- A plane state as the tuple `(s, η, t, H)` of `Proof/Weierstrass/PlaneOdd.lean`. -/
def psT (S : PS C.p) : Fe C × Fe C × Fe C × Fe C := (S.s, S.eta, S.t, S.H)

theorem psT_dbls (S : PS C.p) : ∀ n, psT (S.dbls n) = planeIter n (psT S)
  | 0 => rfl
  | n + 1 => by rw [PS.dbls, planeIter, ← psT_dbls S n]; rfl

/-- The odd tables' inputs of a part from its plane state `S` (its next two doublings give `e₁` and the state of `4Q`),
and `z`, the value in place 0's lane of the part. -/
def oddIn {m : Nat} [NeZero m] (S : PS m) (z : Fin m) : OddIn m :=
  ⟨S.s, S.eta, S.t, S.H, eOf S.dbl, S.dbl.dbl.s, S.dbl.dbl.eta, S.dbl.dbl.t, S.dbl.dbl.H, z⟩

theorem oPre_of {I : Nat → OddIn C.p} {S : PS C.p} {z : Fe C} {k : Nat} (h : I k = oddIn S z) :
    oPre I k = oddPre (psT S).1 (psT S).2.2.1 (psT S).2.2.2 (psT S).2.1
      ((planeIter 1 (psT S)).2.2.2 - (planeIter 1 (psT S)).1 - (planeIter 1 (psT S)).2.2.1)
      (planeIter 2 (psT S)).1 (planeIter 2 (psT S)).2.1 (planeIter 2 (psT S)).2.2.1 (planeIter 2 (psT S)).2.2.2 := by
  rw [← psT_dbls, ← psT_dbls]
  simp only [oPre, h, oddIn, psT, eOf, PS.dbls]

theorem oPre_DK (I : Nat → OddIn C.p) (k : Nat) : (oPre I k).DK = oP_DK I k := by
  obtain ⟨h1, -, h3, -, h5, -, h7, -, -, h10⟩ := lane_pre I k
  simp only [OddPre.DK, OddPre.D, OddPre.p0, OddPre.p1, OddPre.d0, OddPre.d1, OddPre.d2, OddPre.d3, h1, h3, h5, h7,
    h10, oP_DK, oP_D, oP_p0, oP_p1]

/-- The common scale: the product of the four parts' `D K₄`. -/
def oZ {m : Nat} [NeZero m] (I : Nat → OddIn m) : Fin m := oP_DK I 0 * oP_DK I 1 * oP_DK I 2 * oP_DK I 3

theorem dk_O {m : Nat} [NeZero m] (I : Nat → OddIn m) {k : Nat} (hk : k < 4) : oP_DK I k * oP_O I k = oZ I := by
  rcases lt4 hk with rfl | rfl | rfl | rfl <;> simp only [oP_O, oP_h, oZ] <;>
    simp only [Nat.reduceXor] <;> grind

/-- The odd tables' code leaves the common scale `oZ` in every lane of place 60. -/
theorem odd_u (I : Nat → OddIn C.p) {p : Nat} (hp : p < 4) : evF (oEnv I) (oS10.getD (68 + p) []) = oZ I := by
  rw [← dk_O I hp]
  rcases lt4 hp with rfl | rfl | rfl | rfl <;>
  simp only [oS10, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, evF, oEnv, Nat.reduceDiv, Nat.reduceMod,
    oVal, Bool.cond_false, oP_U, ofn1] <;> grind

/-- Each part's odd multiples `(2i + 1) 2^a R`, at the common scale `oZ`, from the odd tables' code. -/
theorem odd_tables (hC : Law C) (ha : AM3 C) (h12 : (12 : Fe C) ≠ 0) {I : Nat → OddIn C.p}
    {R : Nat → Point C} {a : Nat → Nat} {S : Nat → PS C.p} {z kk : Nat → Fe C}
    (hR : ∀ p < 4, Gen (R p))
    (hS : ∀ p < 4, PlaneSt (chainAt (R p) (a p)) (S p).s (S p).eta (S p).t (S p).H (kk p))
    (hI : ∀ p < 4, I p = oddIn (S p) (z p)) {i p : Nat} (hi : i < 8) (hp : p < 4) :
    Sc (oZ I) (evF (oEnv I) (oS10.getD (4 + 4 * i + p) [])) (evF (oEnv I) (oS10.getD (36 + 4 * i + p) []))
      (mul (2 ^ a p * (2 * i + 1)) (R p)) := by
  have h1 : (1 : Fe C) ≠ 0 := fun h => h12 (by rw [show (12 : Fe C) = 12 * 1 by grind, h]; grind)
  have dk : ∀ q < 4, oP_DK I q ≠ 0 := fun q hq => by
    have := ((hR q hq).odd hC ha (a q) (S := psT (S q)) (hS q hq) h12 (O := 1) h1 0 (by decide)).1
    rw [← oPre_of (hI q hq), oPre_DK] at this
    exact fun h => this (by rw [h]; grind)
  have hO : oP_O I p ≠ 0 := by
    have hz : oZ I ≠ 0 := by
      simp only [oZ]
      exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (dk 0 (by decide)) (dk 1 (by decide)))
        (dk 2 (by decide))) (dk 3 (by decide))
    intro h0
    rw [← dk_O I hp, h0] at hz
    exact hz (by grind)
  have := (hR p hp).odd hC ha (a p) (S := psT (S p)) (hS p hp) h12 hO i hi
  rw [← oPre_of (hI p hp), oPre_DK, dk_O I hp] at this
  obtain ⟨e1, e2⟩ := odd_vals I hi hp
  rw [e1, e2]
  exact this

theorem preK_length : ∀ j, (preK j).length = 9 * j
  | 0 => rfl
  | j + 1 => by rw [preK, List.length_append, preK_length j]; simp [svK, P384Plane.stK]; omega

theorem zo {R : Type _} [Lean.Grind.CommRing R] (x : R) : 0 + 1 * x = x := by grind

/-- The odd tables' constants: 1 (place 150) and the second bias (place 142), in every lane. -/
def cK : List EntS := [⟨150, 0, 1, 0⟩, ⟨150, 1, 1, 0⟩, ⟨150, 2, 1, 0⟩, ⟨150, 3, 1, 0⟩,
  ⟨142, 0, 2, -1⟩, ⟨142, 1, 2, -1⟩, ⟨142, 2, 2, -1⟩, ⟨142, 3, 2, -1⟩]

/-- `cK`'s values. -/
def cV (i : Nat) : Fin Spec.P384.p := if i < 4 then 1 else 0

theorem oK0_eq : oK0 = ptK ++ preK 4 ++ cK := rfl

/-- The odd tables' inputs from what the plane's phase leaves: the last state `Sf` in place 0 and, for part `j`,
the states of the entry's `96 j`-fold double `S.dbls (96 j)` and its next two doublings. -/
theorem odd_in {S Sf : PS Spec.P384.p} {s : State} (hf : HoldsS U 0 8 s ptK (psV Sf))
    (hp : HoldsS U 0 8 s (preK 4) (preV S 4)) (hc : HoldsS U 0 8 s cK cV) :
    HoldsS U 0 8 s oK0 fun i => evF (oEnv fun j => oddIn (S.dbls (96 * j)) (psV Sf j)) (oS0.getD i []) := by
  rw [oK0_eq]
  refine (holdsS_cat (holdsS_cat hf hp) hc).congr fun i hi => ?_
  rw [List.length_append, List.length_append, ptK_length, preK_length, show cK.length = 8 from rfl] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [cat, List.length_append, ptK_length, preK_length, preV, svV, psV, cV, oS0, List.getD_cons_succ, List.getD_cons_zero, evF, oEnv,
    oVal, oddIn, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte,
    Bool.cond_false, ofn1, Nat.reduceEqDiff, zo]

end VG.Proof.Fe48.X86_64.P384Odd
