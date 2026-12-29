module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Tbl
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Math
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6TMath
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
import Mathlib.Tactic.Ring

-- separate module: the table's values, built in parallel with the table's runs

/-!
# P-521's six-base comb: the table's values are the points `P_5 ± … ± P_0`

The table phase's atoms (`envO I tO`, `tO` the parts' products) follow the steps of `P384C6TMath` lane by lane, as
P-384's do (`P384C6TVal`), up to constant factors: some products of P-521's code leave out a factor 3, 6 or 18 that
P-384's take, so P-384's equations (`TPr`) hold of the atoms rescaled (`rsc`). The products' equations (`tP0`, …), the
plane exits and their common scale (`tC`), and three levels of chords (`t1`, `t2`, `t3*`), each with its cofactors'
identities. Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384Chain
open Fin.CommRing
open VG.Proof.Fe48.X86_64.P384C6 (TPr FarV)

variable {C : Curve}

private theorem ofNat_litC (c : Nat) : Fin.ofNat C.p c = (c : Fe C) := Fin.ofNat_eq_cast C.p c

/-- A nonzero multiple below `BB` in size is no multiple of `n`. -/
theorem nd (hn : BB < C.n) {x : Int} (hx : x ≠ 0 ∧ -BB ≤ x ∧ x ≤ BB) : ¬ (C.n : Int) ∣ x := by
  rintro ⟨q, rfl⟩
  obtain ⟨h0, hl, hu⟩ := hx
  have hq : q ≠ 0 := by rintro rfl; simp at h0
  rcases Int.lt_or_gt_of_ne hq with h | h
  · have : (C.n : Int) * q ≤ -(C.n : Int) := by
      have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (Int.natCast_nonneg C.n); simpa using this
    omega
  · have : (C.n : Int) ≤ (C.n : Int) * q := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (Int.natCast_nonneg C.n); simpa using this
    omega

/-- The atoms P-521's products take a factor 3, 6 or 18 off. -/
def rsc3 : List Nat := [32, 33, 34, 35, 56, 57, 58, 59, 76, 77, 78, 79, 100, 101, 102, 103]
def rsc6 : List Nat := [64, 65, 66, 67, 108, 109, 110, 111, 148, 149, 150, 151, 160, 161, 162, 163, 172, 173, 174, 175, 184, 185, 186, 187]
def rsc18 : List Nat := [164, 165, 166, 167, 188, 189, 190, 191]

/-- The atoms as P-384's table computes them. -/
def rsc (E : Nat → Fe C) (k : Nat) : Fe C :=
  if k ∈ rsc3 then 3 * E k else if k ∈ rsc6 then 6 * E k else if k ∈ rsc18 then 18 * E k else E k

/-- `F` is `E` rescaled. -/
structure RscOk (E F : Nat → Fe C) : Prop where
  f1 : ∀ k, k ∉ rsc3 → k ∉ rsc6 → k ∉ rsc18 → F k = E k
  f3 : ∀ k, k ∈ rsc3 → F k = 3 * E k
  f6 : ∀ k, k ∉ rsc3 → k ∈ rsc6 → F k = 6 * E k
  f18 : ∀ k, k ∉ rsc3 → k ∉ rsc6 → k ∈ rsc18 → F k = 18 * E k

theorem rscOk (E : Nat → Fe C) : RscOk E (rsc E) where
  f1 k a b c := by simp only [rsc, a, b, c, ↓reduceIte]
  f3 k a := by simp only [rsc, a, ↓reduceIte]
  f6 k a b := by simp only [rsc, a, b, ↓reduceIte]
  f18 k a b c := by simp only [rsc, a, b, c, ↓reduceIte]

/-- The chords' ends are far apart. -/
theorem farV (hn : BB < C.n) : FarV C V1 V2 V3 V4 V5 := by
  constructor <;> exact ⟨nd hn (by decide), nd hn (by decide), nd hn (by decide), nd hn (by decide)⟩

theorem tP0 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO0, E q.1 = evF E q.2.1 * evF E q.2.2) :
    F 32 = (3 * F 2) * (F 3) ∧
    F 33 = (3 * F 10) * (F 11) ∧
    F 34 = (3 * F 14) * (F 15) ∧
    F 35 = (3 * F 18) * (F 19) ∧
    F 36 = (F 3 + F 2) * (F 3 + F 2) ∧
    F 37 = (F 11 + F 10) * (F 11 + F 10) ∧
    F 38 = (F 15 + F 14) * (F 15 + F 14) ∧
    F 39 = (F 19 + F 18) * (F 19 + F 18) ∧
    F 40 = (F 0) * (F 2) ∧
    F 41 = (F 8) * (F 10) ∧
    F 42 = (F 12) * (F 14) ∧
    F 43 = (F 16) * (F 18) ∧
    F 44 = (F 1) * (F 1) ∧
    F 45 = (F 9) * (F 9) ∧
    F 46 = (F 13) * (F 13) ∧
    F 47 = (F 17) * (F 17) ∧
    F 48 = (F 44) * (F 1) ∧
    F 49 = (F 45) * (F 9) ∧
    F 50 = (F 46) * (F 13) ∧
    F 51 = (F 47) * (F 17) ∧
    F 52 = (F 48) * (F 0) ∧
    F 53 = (F 49) * (F 8) ∧
    F 54 = (F 50) * (F 12) ∧
    F 55 = (F 51) * (F 16) ∧
    F 56 = (F 32) * (F 0) ∧
    F 57 = (F 33) * (F 8) ∧
    F 58 = (F 34) * (F 12) ∧
    F 59 = (F 35) * (F 16) ∧
    F 60 = (F 36 + 4 * F 40) * (F 36 + 4 * F 40) ∧
    F 61 = (F 37 + 4 * F 41) * (F 37 + 4 * F 41) ∧
    F 62 = (F 38 + 4 * F 42) * (F 38 + 4 * F 42) ∧
    F 63 = (F 39 + 4 * F 43) * (F 39 + 4 * F 43) := by
  simp only [tO0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1, hF.f3]; rw [o0]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o1]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o2]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o24]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o25]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o26]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP1 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO1, E q.1 = evF E q.2.1 * evF E q.2.2) :
    F 64 = (2 * F 3 + 2 * F 2) * (F 56) ∧
    F 65 = (2 * F 11 + 2 * F 10) * (F 57) ∧
    F 66 = (2 * F 15 + 2 * F 14) * (F 58) ∧
    F 67 = (2 * F 19 + 2 * F 18) * (F 59) ∧
    F 68 = (F 52) * (F 52) ∧
    F 69 = (F 53) * (F 53) ∧
    F 70 = (F 54) * (F 54) ∧
    F 71 = (F 55) * (F 55) ∧
    F 72 = (F 68) * (F 52) ∧
    F 73 = (F 69) * (F 53) ∧
    F 74 = (F 70) * (F 54) ∧
    F 75 = (F 71) * (F 55) ∧
    F 76 = (3 * F 22) * (F 23) ∧
    F 77 = (3 * F 26) * (F 27) ∧
    F 78 = (3 * F 6) * (F 7) ∧
    F 79 = (3 * F 6) * (F 7) ∧
    F 80 = (F 23 + F 22) * (F 23 + F 22) ∧
    F 81 = (F 27 + F 26) * (F 27 + F 26) ∧
    F 82 = (F 7 + F 6) * (F 7 + F 6) ∧
    F 83 = (F 7 + F 6) * (F 7 + F 6) ∧
    F 84 = (F 20) * (F 22) ∧
    F 85 = (F 24) * (F 26) ∧
    F 86 = (F 4) * (F 6) ∧
    F 87 = (F 4) * (F 6) ∧
    F 88 = (F 21) * (F 21) ∧
    F 89 = (F 25) * (F 25) ∧
    F 90 = (F 5) * (F 5) ∧
    F 91 = (F 5) * (F 5) ∧
    F 92 = (F 88) * (F 21) ∧
    F 93 = (F 89) * (F 25) ∧
    F 94 = (F 90) * (F 5) ∧
    F 95 = (F 91) * (F 5) := by
  simp only [tO1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o0]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o1]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o2]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP2 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO2, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    F 96 = (F 92) * (F 20) ∧
    F 97 = (F 93) * (F 24) ∧
    F 98 = (F 94) * (F 4) ∧
    F 99 = (F 95) * (F 4) ∧
    F 100 = (F 76) * (F 20) ∧
    F 101 = (F 77) * (F 24) ∧
    F 102 = (F 78) * (F 4) ∧
    F 103 = (F 79) * (F 4) ∧
    F 104 = (F 80 + 4 * F 84) * (F 80 + 4 * F 84) ∧
    F 105 = (F 81 + 4 * F 85) * (F 81 + 4 * F 85) ∧
    F 106 = (F 82 + 4 * F 86) * (F 82 + 4 * F 86) ∧
    F 107 = (F 83 + 4 * F 87) * (F 83 + 4 * F 87) ∧
    F 108 = (2 * F 23 + 2 * F 22) * (F 100) ∧
    F 109 = (2 * F 27 + 2 * F 26) * (F 101) ∧
    F 110 = (2 * F 7 + 2 * F 6) * (F 102) ∧
    F 111 = (2 * F 7 + 2 * F 6) * (F 103) ∧
    F 112 = (F 96) * (F 96) ∧
    F 113 = (F 97) * (F 97) ∧
    F 114 = (F 98) * (F 98) ∧
    F 115 = (F 99) * (F 99) ∧
    F 116 = (F 112) * (F 96) ∧
    F 117 = (F 113) * (F 97) ∧
    F 118 = (F 114) * (F 98) ∧
    F 119 = (F 115) * (F 99) ∧
    F 120 = (F 60 - 4 * F 64) * (F 104 - 4 * F 108) ∧
    F 121 = (F 61 - 4 * F 65) * (F 105 - 4 * F 109) ∧
    F 122 = (F 62 - 4 * F 66) * (F 106 - 4 * F 110) ∧
    F 123 = (F 63 - 4 * F 67) * (F 107 - 4 * F 111) ∧
    F 124 = (F 120) * (F 121) ∧
    F 125 = (F 121) * (F 120) ∧
    F 126 = (F 122) * (F 123) ∧
    F 127 = (F 123) * (F 122) := by
  simp only [tO2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o4]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o5]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o6]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o24]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o25]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o26]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP3 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO3, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    F 128 = (F 121) * (F 126) ∧
    F 129 = (F 120) * (F 127) ∧
    F 130 = (F 123) * (F 124) ∧
    F 131 = (F 122) * (F 125) ∧
    F 132 = (F 120) * (F 128) ∧
    F 133 = (F 121) * (F 129) ∧
    F 134 = (F 122) * (F 130) ∧
    F 135 = (F 123) * (F 131) ∧
    F 136 = (F 104 - 4 * F 108) * (F 128) ∧
    F 137 = (F 105 - 4 * F 109) * (F 129) ∧
    F 138 = (F 106 - 4 * F 110) * (F 130) ∧
    F 139 = (F 107 - 4 * F 111) * (F 131) ∧
    F 140 = (F 60 - 4 * F 64) * (F 128) ∧
    F 141 = (F 61 - 4 * F 65) * (F 129) ∧
    F 142 = (F 62 - 4 * F 66) * (F 130) ∧
    F 143 = (F 63 - 4 * F 67) * (F 131) ∧
    F 144 = (F 136) * (F 136) ∧
    F 145 = (F 137) * (F 137) ∧
    F 146 = (F 138) * (F 138) ∧
    F 147 = (F 139) * (F 139) ∧
    F 148 = (F 144) * (6 * F 136) ∧
    F 149 = (F 145) * (6 * F 137) ∧
    F 150 = (F 146) * (6 * F 138) ∧
    F 151 = (F 147) * (6 * F 139) ∧
    F 152 = (F 68) * (F 144) ∧
    F 153 = (F 69) * (F 145) ∧
    F 154 = (F 70) * (F 146) ∧
    F 155 = (F 71) * (F 147) ∧
    F 156 = (F 36 + 4 * F 40) * (F 152) ∧
    F 157 = (F 37 + 4 * F 41) * (F 153) ∧
    F 158 = (F 38 + 4 * F 42) * (F 154) ∧
    F 159 = (F 39 + 4 * F 43) * (F 155) := by
  simp only [tO3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o8]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o9]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o10]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o20]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o21]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o22]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP4 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO4, E q.1 = evF E q.2.1 * evF E q.2.2) :
    F 160 = (F 72) * (F 148) ∧
    F 161 = (F 73) * (F 149) ∧
    F 162 = (F 74) * (F 150) ∧
    F 163 = (F 75) * (F 151) ∧
    F 164 = (F 56) * (F 160) ∧
    F 165 = (F 57) * (F 161) ∧
    F 166 = (F 58) * (F 162) ∧
    F 167 = (F 59) * (F 163) ∧
    F 168 = (F 140) * (F 140) ∧
    F 169 = (F 141) * (F 141) ∧
    F 170 = (F 142) * (F 142) ∧
    F 171 = (F 143) * (F 143) ∧
    F 172 = (F 168) * (6 * F 140) ∧
    F 173 = (F 169) * (6 * F 141) ∧
    F 174 = (F 170) * (6 * F 142) ∧
    F 175 = (F 171) * (6 * F 143) ∧
    F 176 = (F 112) * (F 168) ∧
    F 177 = (F 113) * (F 169) ∧
    F 178 = (F 114) * (F 170) ∧
    F 179 = (F 115) * (F 171) ∧
    F 180 = (F 80 + 4 * F 84) * (F 176) ∧
    F 181 = (F 81 + 4 * F 85) * (F 177) ∧
    F 182 = (F 82 + 4 * F 86) * (F 178) ∧
    F 183 = (F 83 + 4 * F 87) * (F 179) ∧
    F 184 = (F 116) * (F 172) ∧
    F 185 = (F 117) * (F 173) ∧
    F 186 = (F 118) * (F 174) ∧
    F 187 = (F 119) * (F 175) ∧
    F 188 = (F 100) * (F 184) ∧
    F 189 = (F 101) * (F 185) ∧
    F 190 = (F 102) * (F 186) ∧
    F 191 = (F 103) * (F 187) := by
  simp only [tO4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1, hF.f6]; rw [o0]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o1]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o2]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o3]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o4]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o5]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o6]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o24]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o25]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o26]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o27]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o28]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o29]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o30]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o31]; ring⟩
theorem tP5 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO5, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 192 = (3 * F 180 - 3 * F 181) * (3 * F 157 - 3 * F 158) ∧
    F 193 = (3 * F 157 - 3 * F 158) * (3 * F 180 - 3 * F 181) ∧
    F 194 = (3 * F 180 - 3 * F 181) * (3 * F 157 - 3 * F 158) ∧
    F 195 = (3 * F 157 - 3 * F 158) * (3 * F 180 - 3 * F 181) ∧
    F 196 = (3 * F 157 - 3 * F 158) * (F 194) ∧
    F 197 = (3 * F 180 - 3 * F 181) * (F 195) ∧
    F 198 = (3 * F 157 - 3 * F 158) * (F 192) ∧
    F 199 = (3 * F 180 - 3 * F 181) * (F 193) ∧
    F 200 = (3 * F 180 - 3 * F 181) * (F 196) ∧
    F 201 = (3 * F 157 - 3 * F 158) * (F 197) ∧
    F 202 = (3 * F 180 - 3 * F 181) * (F 198) ∧
    F 203 = (3 * F 157 - 3 * F 158) * (F 199) ∧
    F 204 = (F 200) * (F 200) ∧
    F 205 = (F 201) * (F 201) ∧
    F 206 = (F 202) * (F 202) ∧
    F 207 = (F 203) * (F 203) ∧
    F 208 = (F 204) * (F 200) ∧
    F 209 = (F 205) * (F 201) ∧
    F 210 = (F 206) * (F 202) ∧
    F 211 = (F 207) * (F 203) ∧
    F 212 = (F 204) * (3 * F 181) ∧
    F 213 = (F 205) * (3 * F 158) ∧
    F 214 = (F 206) * (3 * F 181) ∧
    F 215 = (F 207) * (3 * F 158) ∧
    F 216 = (F 204) * (3 * F 180) ∧
    F 217 = (F 205) * (3 * F 157) ∧
    F 218 = (F 206) * (3 * F 180) ∧
    F 219 = (F 207) * (3 * F 157) ∧
    F 220 = (F 208) * (6 * F 189) ∧
    F 221 = (F 209) * (6 * F 166) ∧
    F 222 = (F 210) * (6 * F 189) ∧
    F 223 = (F 211) * (6 * F 166) := by
  simp only [tO5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o28]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o29]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o30]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o31]; ring⟩
theorem tP6 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO6, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) (h30 : E 30 = 0) :
    F 224 = (6 * F 188 - 6 * F 189) * (F 196) ∧
    F 225 = (6 * F 165 - 6 * F 166) * (F 197) ∧
    F 226 = (6 * F 188 - 6 * F 189) * (F 198) ∧
    F 227 = (6 * F 165 - 6 * F 166) * (F 199) ∧
    F 228 = (F 224) * (F 224) ∧
    F 229 = (F 225) * (F 225) ∧
    F 230 = (F 226) * (F 226) ∧
    F 231 = (F 227) * (F 227) ∧
    F 232 = (F 224) * (2 * F 212 + F 216 - F 228) ∧
    F 233 = (F 225) * (2 * F 213 + F 217 - F 229) ∧
    F 234 = (F 226) * (2 * F 214 + F 218 - F 230) ∧
    F 235 = (F 227) * (2 * F 215 + F 219 - F 231) ∧
    F 236 = (-(6 * F 188) - 6 * F 189) * (F 196) ∧
    F 237 = (-(6 * F 165) - 6 * F 166) * (F 197) ∧
    F 238 = (-(6 * F 188) - 6 * F 189) * (F 198) ∧
    F 239 = (-(6 * F 165) - 6 * F 166) * (F 199) ∧
    F 240 = (F 236) * (F 236) ∧
    F 241 = (F 237) * (F 237) ∧
    F 242 = (F 238) * (F 238) ∧
    F 243 = (F 239) * (F 239) ∧
    F 244 = (F 236) * (2 * F 212 + F 216 - F 240) ∧
    F 245 = (F 237) * (2 * F 213 + F 217 - F 241) ∧
    F 246 = (F 238) * (2 * F 214 + F 218 - F 242) ∧
    F 247 = (F 239) * (2 * F 215 + F 219 - F 243) ∧
    F 248 = (3 * F 159) * (F 204) ∧
    F 249 = (3 * F 156) * (F 205) ∧
    F 250 = (3 * F 182) * (F 206) ∧
    F 251 = (3 * F 182) * (F 207) ∧
    F 252 = (6 * F 167) * (F 208) ∧
    F 253 = (6 * F 164) * (F 209) ∧
    F 254 = (6 * F 190) * (F 210) ∧
    F 255 = (6 * F 190) * (F 211) := by
  simp only [tO6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29, h30] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1, hF.f18]; rw [o0]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o1]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o2]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o28]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o29]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o30]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o31]; ring⟩
theorem tP7 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO7, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 256 = (F 132) * (F 200) ∧
    F 257 = (F 133) * (F 201) ∧
    F 258 = (F 134) * (F 202) ∧
    F 259 = (F 135) * (F 203) ∧
    F 260 = (F 248 - F 228 + F 212 + F 216) * (F 248 - F 240 + F 212 + F 216) ∧
    F 261 = (F 248 - F 240 + F 212 + F 216) * (F 248 - F 228 + F 212 + F 216) ∧
    F 262 = (F 249 - F 229 + F 213 + F 217) * (F 249 - F 241 + F 213 + F 217) ∧
    F 263 = (F 249 - F 241 + F 213 + F 217) * (F 249 - F 229 + F 213 + F 217) ∧
    F 264 = (F 248 - F 240 + F 212 + F 216) * (F 262) ∧
    F 265 = (F 248 - F 228 + F 212 + F 216) * (F 263) ∧
    F 266 = (F 249 - F 241 + F 213 + F 217) * (F 260) ∧
    F 267 = (F 249 - F 229 + F 213 + F 217) * (F 261) ∧
    F 268 = (F 248 - F 228 + F 212 + F 216) * (F 264) ∧
    F 269 = (F 248 - F 240 + F 212 + F 216) * (F 265) ∧
    F 270 = (F 249 - F 229 + F 213 + F 217) * (F 266) ∧
    F 271 = (F 249 - F 241 + F 213 + F 217) * (F 267) ∧
    F 272 = (F 268) * (F 268) ∧
    F 273 = (F 269) * (F 269) ∧
    F 274 = (F 270) * (F 270) ∧
    F 275 = (F 271) * (F 271) ∧
    F 276 = (F 272) * (F 268) ∧
    F 277 = (F 273) * (F 269) ∧
    F 278 = (F 274) * (F 270) ∧
    F 279 = (F 275) * (F 271) ∧
    F 280 = (F 272) * (F 228 - F 212 - F 216) ∧
    F 281 = (F 273) * (F 240 - F 212 - F 216) ∧
    F 282 = (F 274) * (F 229 - F 213 - F 217) ∧
    F 283 = (F 275) * (F 241 - F 213 - F 217) ∧
    F 284 = (F 272) * (F 248) ∧
    F 285 = (F 273) * (F 248) ∧
    F 286 = (F 274) * (F 249) ∧
    F 287 = (F 275) * (F 249) := by
  simp only [tO7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP8 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO8, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 288 = (F 276) * (F 232 - F 220) ∧
    F 289 = (F 277) * (F 244 - F 220) ∧
    F 290 = (F 278) * (F 233 - F 221) ∧
    F 291 = (F 279) * (F 245 - F 221) ∧
    F 292 = (F 252 - F 232 + F 220) * (F 264) ∧
    F 293 = (F 252 - F 244 + F 220) * (F 265) ∧
    F 294 = (F 253 - F 233 + F 221) * (F 266) ∧
    F 295 = (F 253 - F 245 + F 221) * (F 267) ∧
    F 296 = (F 292) * (F 292) ∧
    F 297 = (F 293) * (F 293) ∧
    F 298 = (F 294) * (F 294) ∧
    F 299 = (F 295) * (F 295) ∧
    F 300 = (F 292) * (2 * F 280 + F 284 - F 296) ∧
    F 301 = (F 293) * (2 * F 281 + F 285 - F 297) ∧
    F 302 = (F 294) * (2 * F 282 + F 286 - F 298) ∧
    F 303 = (F 295) * (2 * F 283 + F 287 - F 299) ∧
    F 304 = (-(F 252) - F 232 + F 220) * (F 264) ∧
    F 305 = (-(F 252) - F 244 + F 220) * (F 265) ∧
    F 306 = (-(F 253) - F 233 + F 221) * (F 266) ∧
    F 307 = (-(F 253) - F 245 + F 221) * (F 267) ∧
    F 308 = (F 304) * (F 304) ∧
    F 309 = (F 305) * (F 305) ∧
    F 310 = (F 306) * (F 306) ∧
    F 311 = (F 307) * (F 307) ∧
    F 312 = (F 304) * (2 * F 280 + F 284 - F 308) ∧
    F 313 = (F 305) * (2 * F 281 + F 285 - F 309) ∧
    F 314 = (F 306) * (2 * F 282 + F 286 - F 310) ∧
    F 315 = (F 307) * (2 * F 283 + F 287 - F 311) ∧
    F 316 = (F 250) * (F 272) ∧
    F 317 = (F 250) * (F 273) ∧
    F 318 = (F 250) * (F 274) ∧
    F 319 = (F 250) * (F 275) := by
  simp only [tO8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP9 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO9, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 320 = (F 254) * (F 276) ∧
    F 321 = (F 254) * (F 277) ∧
    F 322 = (F 254) * (F 278) ∧
    F 323 = (F 254) * (F 279) ∧
    F 324 = (F 256) * (F 268) ∧
    F 325 = (F 257) * (F 269) ∧
    F 326 = (F 258) * (F 270) ∧
    F 327 = (F 259) * (F 271) ∧
    F 328 = (F 298 - F 282 - F 286 - F 296 + F 280 + F 284) * (F 298 - F 282 - F 286 - F 308 + F 280 + F 284) ∧
    F 329 = (F 310 - F 282 - F 286 - F 296 + F 280 + F 284) * (F 310 - F 282 - F 286 - F 308 + F 280 + F 284) ∧
    F 330 = (F 299 - F 283 - F 287 - F 296 + F 280 + F 284) * (F 299 - F 283 - F 287 - F 308 + F 280 + F 284) ∧
    F 331 = (F 311 - F 283 - F 287 - F 296 + F 280 + F 284) * (F 311 - F 283 - F 287 - F 308 + F 280 + F 284) ∧
    F 332 = (F 298 - F 282 - F 286 - F 297 + F 281 + F 285) * (F 298 - F 282 - F 286 - F 309 + F 281 + F 285) ∧
    F 333 = (F 310 - F 282 - F 286 - F 297 + F 281 + F 285) * (F 310 - F 282 - F 286 - F 309 + F 281 + F 285) ∧
    F 334 = (F 299 - F 283 - F 287 - F 297 + F 281 + F 285) * (F 299 - F 283 - F 287 - F 309 + F 281 + F 285) ∧
    F 335 = (F 311 - F 283 - F 287 - F 297 + F 281 + F 285) * (F 311 - F 283 - F 287 - F 309 + F 281 + F 285) ∧
    F 336 = (F 328) * (F 332) ∧
    F 337 = (F 329) * (F 333) ∧
    F 338 = (F 330) * (F 334) ∧
    F 339 = (F 331) * (F 335) ∧
    F 340 = (F 336) * (F 337) ∧
    F 341 = (F 337) * (F 336) ∧
    F 342 = (F 338) * (F 339) ∧
    F 343 = (F 339) * (F 338) ∧
    F 344 = (F 337) * (F 342) ∧
    F 345 = (F 336) * (F 343) ∧
    F 346 = (F 339) * (F 340) ∧
    F 347 = (F 338) * (F 341) ∧
    F 348 = (F 336) * (F 344) ∧
    F 349 = (F 337) * (F 345) ∧
    F 350 = (F 338) * (F 346) ∧
    F 351 = (F 339) * (F 347) := by
  simp only [tO9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP10 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO10, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 352 = (F 332) * (F 344) ∧
    F 353 = (F 333) * (F 345) ∧
    F 354 = (F 334) * (F 346) ∧
    F 355 = (F 335) * (F 347) ∧
    F 356 = (F 328) * (F 344) ∧
    F 357 = (F 329) * (F 345) ∧
    F 358 = (F 330) * (F 346) ∧
    F 359 = (F 331) * (F 347) ∧
    F 360 = (F 298 - F 282 - F 286 - F 308 + F 280 + F 284) * (F 352) ∧
    F 361 = (F 310 - F 282 - F 286 - F 308 + F 280 + F 284) * (F 353) ∧
    F 362 = (F 299 - F 283 - F 287 - F 308 + F 280 + F 284) * (F 354) ∧
    F 363 = (F 311 - F 283 - F 287 - F 308 + F 280 + F 284) * (F 355) ∧
    F 364 = (F 298 - F 282 - F 286 - F 296 + F 280 + F 284) * (F 352) ∧
    F 365 = (F 310 - F 282 - F 286 - F 296 + F 280 + F 284) * (F 353) ∧
    F 366 = (F 299 - F 283 - F 287 - F 296 + F 280 + F 284) * (F 354) ∧
    F 367 = (F 311 - F 283 - F 287 - F 296 + F 280 + F 284) * (F 355) ∧
    F 368 = (F 298 - F 282 - F 286 - F 309 + F 281 + F 285) * (F 356) ∧
    F 369 = (F 310 - F 282 - F 286 - F 309 + F 281 + F 285) * (F 357) ∧
    F 370 = (F 299 - F 283 - F 287 - F 309 + F 281 + F 285) * (F 358) ∧
    F 371 = (F 311 - F 283 - F 287 - F 309 + F 281 + F 285) * (F 359) ∧
    F 372 = (F 298 - F 282 - F 286 - F 297 + F 281 + F 285) * (F 356) ∧
    F 373 = (F 310 - F 282 - F 286 - F 297 + F 281 + F 285) * (F 357) ∧
    F 374 = (F 299 - F 283 - F 287 - F 297 + F 281 + F 285) * (F 358) ∧
    F 375 = (F 311 - F 283 - F 287 - F 297 + F 281 + F 285) * (F 359) ∧
    F 376 = (F 348) * (F 348) ∧
    F 377 = (F 349) * (F 349) ∧
    F 378 = (F 350) * (F 350) ∧
    F 379 = (F 351) * (F 351) ∧
    F 380 = (F 376) * (F 348) ∧
    F 381 = (F 377) * (F 349) ∧
    F 382 = (F 378) * (F 350) ∧
    F 383 = (F 379) * (F 351) := by
  simp only [tO10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP11 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO11, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 384 = (F 324) * (F 348) ∧
    F 385 = (F 325) * (F 349) ∧
    F 386 = (F 326) * (F 350) ∧
    F 387 = (F 327) * (F 351) ∧
    F 388 = (F 376) * (F 298 - F 282 - F 286) ∧
    F 389 = (F 377) * (F 310 - F 282 - F 286) ∧
    F 390 = (F 378) * (F 299 - F 283 - F 287) ∧
    F 391 = (F 379) * (F 311 - F 283 - F 287) ∧
    F 392 = (F 376) * (F 296 - F 280 - F 284) ∧
    F 393 = (F 377) * (F 308 - F 280 - F 284) ∧
    F 394 = (F 378) * (F 297 - F 281 - F 285) ∧
    F 395 = (F 379) * (F 309 - F 281 - F 285) ∧
    F 396 = (F 316) * (F 376) ∧
    F 397 = (F 317) * (F 377) ∧
    F 398 = (F 318) * (F 378) ∧
    F 399 = (F 319) * (F 379) ∧
    F 400 = (F 320) * (F 380) ∧
    F 401 = (F 321) * (F 381) ∧
    F 402 = (F 322) * (F 382) ∧
    F 403 = (F 323) * (F 383) ∧
    F 404 = (F 380) * (F 300 - F 288) ∧
    F 405 = (F 381) * (F 312 - F 288) ∧
    F 406 = (F 382) * (F 301 - F 289) ∧
    F 407 = (F 383) * (F 313 - F 289) ∧
    F 408 = (F 384) * (F 31) ∧
    F 409 = (F 385) * (F 31) ∧
    F 410 = (F 386) * (F 31) ∧
    F 411 = (F 387) * (F 31) ∧
    F 412 = (F 408) * (F 408) ∧
    F 413 = (F 409) * (F 409) ∧
    F 414 = (F 410) * (F 410) ∧
    F 415 = (F 411) * (F 411) := by
  simp only [tO11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP12 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO12, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 416 = (F 412) * (F 408) ∧
    F 417 = (F 413) * (F 409) ∧
    F 418 = (F 414) * (F 410) ∧
    F 419 = (F 415) * (F 411) ∧
    F 420 = (F 302 - F 290 - F 300 + F 288) * (F 360) ∧
    F 421 = (F 314 - F 290 - F 300 + F 288) * (F 361) ∧
    F 422 = (F 303 - F 291 - F 300 + F 288) * (F 362) ∧
    F 423 = (F 315 - F 291 - F 300 + F 288) * (F 363) ∧
    F 424 = (F 420) * (F 420) ∧
    F 425 = (F 421) * (F 421) ∧
    F 426 = (F 422) * (F 422) ∧
    F 427 = (F 423) * (F 423) ∧
    F 428 = (F 420) * (2 * F 392 + F 388 - F 424) ∧
    F 429 = (F 421) * (2 * F 392 + F 389 - F 425) ∧
    F 430 = (F 422) * (2 * F 392 + F 390 - F 426) ∧
    F 431 = (F 423) * (2 * F 392 + F 391 - F 427) ∧
    F 432 = (-(F 302) + F 290 - F 300 + F 288) * (F 360) ∧
    F 433 = (-(F 314) + F 290 - F 300 + F 288) * (F 361) ∧
    F 434 = (-(F 303) + F 291 - F 300 + F 288) * (F 362) ∧
    F 435 = (-(F 315) + F 291 - F 300 + F 288) * (F 363) ∧
    F 436 = (F 432) * (F 432) ∧
    F 437 = (F 433) * (F 433) ∧
    F 438 = (F 434) * (F 434) ∧
    F 439 = (F 435) * (F 435) ∧
    F 440 = (F 432) * (2 * F 392 + F 388 - F 436) ∧
    F 441 = (F 433) * (2 * F 392 + F 389 - F 437) ∧
    F 442 = (F 434) * (2 * F 392 + F 390 - F 438) ∧
    F 443 = (F 435) * (2 * F 392 + F 391 - F 439) ∧
    F 444 = (F 302 - F 290 - F 312 + F 288) * (F 364) ∧
    F 445 = (F 314 - F 290 - F 312 + F 288) * (F 365) ∧
    F 446 = (F 303 - F 291 - F 312 + F 288) * (F 366) ∧
    F 447 = (F 315 - F 291 - F 312 + F 288) * (F 367) := by
  simp only [tO12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP13 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO13, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 448 = (F 444) * (F 444) ∧
    F 449 = (F 445) * (F 445) ∧
    F 450 = (F 446) * (F 446) ∧
    F 451 = (F 447) * (F 447) ∧
    F 452 = (F 444) * (2 * F 393 + F 388 - F 448) ∧
    F 453 = (F 445) * (2 * F 393 + F 389 - F 449) ∧
    F 454 = (F 446) * (2 * F 393 + F 390 - F 450) ∧
    F 455 = (F 447) * (2 * F 393 + F 391 - F 451) ∧
    F 456 = (-(F 302) + F 290 - F 312 + F 288) * (F 364) ∧
    F 457 = (-(F 314) + F 290 - F 312 + F 288) * (F 365) ∧
    F 458 = (-(F 303) + F 291 - F 312 + F 288) * (F 366) ∧
    F 459 = (-(F 315) + F 291 - F 312 + F 288) * (F 367) ∧
    F 460 = (F 456) * (F 456) ∧
    F 461 = (F 457) * (F 457) ∧
    F 462 = (F 458) * (F 458) ∧
    F 463 = (F 459) * (F 459) ∧
    F 464 = (F 456) * (2 * F 393 + F 388 - F 460) ∧
    F 465 = (F 457) * (2 * F 393 + F 389 - F 461) ∧
    F 466 = (F 458) * (2 * F 393 + F 390 - F 462) ∧
    F 467 = (F 459) * (2 * F 393 + F 391 - F 463) ∧
    F 468 = (F 302 - F 290 - F 301 + F 289) * (F 368) ∧
    F 469 = (F 314 - F 290 - F 301 + F 289) * (F 369) ∧
    F 470 = (F 303 - F 291 - F 301 + F 289) * (F 370) ∧
    F 471 = (F 315 - F 291 - F 301 + F 289) * (F 371) ∧
    F 472 = (F 468) * (F 468) ∧
    F 473 = (F 469) * (F 469) ∧
    F 474 = (F 470) * (F 470) ∧
    F 475 = (F 471) * (F 471) ∧
    F 476 = (F 468) * (2 * F 394 + F 388 - F 472) ∧
    F 477 = (F 469) * (2 * F 394 + F 389 - F 473) ∧
    F 478 = (F 470) * (2 * F 394 + F 390 - F 474) ∧
    F 479 = (F 471) * (2 * F 394 + F 391 - F 475) := by
  simp only [tO13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP14 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO14, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 480 = (-(F 302) + F 290 - F 301 + F 289) * (F 368) ∧
    F 481 = (-(F 314) + F 290 - F 301 + F 289) * (F 369) ∧
    F 482 = (-(F 303) + F 291 - F 301 + F 289) * (F 370) ∧
    F 483 = (-(F 315) + F 291 - F 301 + F 289) * (F 371) ∧
    F 484 = (F 480) * (F 480) ∧
    F 485 = (F 481) * (F 481) ∧
    F 486 = (F 482) * (F 482) ∧
    F 487 = (F 483) * (F 483) ∧
    F 488 = (F 480) * (2 * F 394 + F 388 - F 484) ∧
    F 489 = (F 481) * (2 * F 394 + F 389 - F 485) ∧
    F 490 = (F 482) * (2 * F 394 + F 390 - F 486) ∧
    F 491 = (F 483) * (2 * F 394 + F 391 - F 487) ∧
    F 492 = (F 302 - F 290 - F 313 + F 289) * (F 372) ∧
    F 493 = (F 314 - F 290 - F 313 + F 289) * (F 373) ∧
    F 494 = (F 303 - F 291 - F 313 + F 289) * (F 374) ∧
    F 495 = (F 315 - F 291 - F 313 + F 289) * (F 375) ∧
    F 496 = (F 492) * (F 492) ∧
    F 497 = (F 493) * (F 493) ∧
    F 498 = (F 494) * (F 494) ∧
    F 499 = (F 495) * (F 495) ∧
    F 500 = (F 492) * (2 * F 395 + F 388 - F 496) ∧
    F 501 = (F 493) * (2 * F 395 + F 389 - F 497) ∧
    F 502 = (F 494) * (2 * F 395 + F 390 - F 498) ∧
    F 503 = (F 495) * (2 * F 395 + F 391 - F 499) ∧
    F 504 = (-(F 302) + F 290 - F 313 + F 289) * (F 372) ∧
    F 505 = (-(F 314) + F 290 - F 313 + F 289) * (F 373) ∧
    F 506 = (-(F 303) + F 291 - F 313 + F 289) * (F 374) ∧
    F 507 = (-(F 315) + F 291 - F 313 + F 289) * (F 375) ∧
    F 508 = (F 504) * (F 504) ∧
    F 509 = (F 505) * (F 505) ∧
    F 510 = (F 506) * (F 506) ∧
    F 511 = (F 507) * (F 507) := by
  simp only [tO14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP15 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO15, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 512 = (F 504) * (2 * F 395 + F 388 - F 508) ∧
    F 513 = (F 505) * (2 * F 395 + F 389 - F 509) ∧
    F 514 = (F 506) * (2 * F 395 + F 390 - F 510) ∧
    F 515 = (F 507) * (2 * F 395 + F 391 - F 511) := by
  simp only [tO15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring⟩
end VG.Proof.Fe48.X86_64.P521C6
