module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainExit
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainRun
public import VerifiedGarbage.Proof.Weierstrass.Tangent
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainMath
import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# P-384 on x86-64 with AVX512_IFMA: the chain's end, run

`exitCode` runs its three checked parts (`Proof/Fe48/X86_64/P384ChainExit.lean`) from the elements `xK0` to the sum's
coordinates (`exit_wp`). Its values (`exit_math`): after the window's four doublings, the chain's point and the column
in projective coordinates, `(2 X Z, N, 2 Z³)` and `(2 x z, n, 2 z³)`, and Renes, Costello and Batina's complete
addition for `a = -3` (`rcb_m3`), so that `(Xr, Yr, Zr)` represents `16 R + B` in every case; what the code leaves is
each of them times the constant `KR`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384ChainExit

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Proof.Fe48.X86_64.P384Chain (parW chunk_okW)
open VG.Impl.Fe48.X86_64.P384ChainExit VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

local notation "pp" => Spec.P384.p

theorem xC0_eq : xC0.inlineAll = seqCL sqrNI mulNI xL0 := by kernel_rfl

theorem xC1_eq : xC1.inlineAll = seqCL sqrNI mulNI xL1 := by kernel_rfl

theorem xC2_eq : xC2.inlineAll = seqCL sqrNI mulNI xL2 := by kernel_rfl

/-- The chain's end, run: from the elements `xK0` with the atoms' values to the sum's coordinates. -/
theorem exit_wp (I : ExitIn pp) {s₀ : State} (hc : Ctx parW s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ xK0 fun i => evF (xEnv I) (xS0.getD i [])) :
    WP isa exitCode.inlineAll s₀ fun s => VsL parW s₀ s ∧ Ctx parW s ∧ KOk kFix s ∧
      HoldsS U 0 8 s xKE fun i => evF (xEnv I) (xS3.getD i []) := by
  show WP isa (.seq xC0.inlineAll (.seq xC1.inlineAll xC2.inlineAll)) s₀ _
  rw [xC0_eq, xC1_eq, xC2_eq]
  refine WP.seq (WP.mono (chunk_okW (xEnv I) exit_run0 exit_num0 exit_sym0 exit_obl0 (exit_ok0 I) (VsL.refl _ s₀) hc hk hH)
    fun s ⟨g, c, k, H⟩ => ?_)
  refine WP.seq (WP.mono (chunk_okW (xEnv I) exit_run1 exit_num1 exit_sym1 exit_obl1 (exit_ok1 I) g c k H)
    fun s ⟨g, c, k, H⟩ => ?_)
  exact chunk_okW (xEnv I) exit_run2 exit_num2 exit_sym2 exit_obl2 (exit_ok2 I) g c k H

section
variable {m : Nat} [NeZero m]

/-- The elements the chain's end leaves: the sum's coordinates times `KR`. -/
theorem exit_out (I : ExitIn m) : (∀ i < xKE.length, evF (xEnv I) (xS3.getD i []) = [xP_Xf I, xP_Yf I, xP_Zf I].getD i 0) := by
  intro i hi
  have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp only [xKE, List.length_cons, List.length_nil] at hi; omega
  rcases h3 with rfl | rfl | rfl <;>
    simp only [xS3, List.getD_cons_succ, List.getD_cons_zero, evF, xEnv, xVal, Bool.cond_false, fin1] <;> grind

end

/-! ## The values: four doublings and a complete addition -/

section
open VG.Proof.Weierstrass Spec.Weierstrass

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- The complete addition for `a = -3`, as the code computes it. -/
def rcbM3 (b3 X1 Y1 Z1 X2 Y2 Z2 : F) : F × F × F :=
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - t0 - t1
  let t4 := (X1 + Z1) * (X2 + Z2) - t0 - t2
  let t5 := (Y1 + Z1) * (Y2 + Z2) - t1 - t2
  let X3b := t1 - b3 * t2 + 3 * t4
  let Z3c := t1 + b3 * t2 - 3 * t4
  let t1d := 3 * t0 - 3 * t2
  let t4b := t4 * b3 - 3 * (t0 + 3 * t2)
  (X3b * t3 - t5 * t4b, X3b * Z3c + t1d * t4b, t5 * Z3c + t3 * t1d)

theorem rcb_m3 (b3 X1 Y1 Z1 X2 Y2 Z2 : F) : rcbAdd (-3) b3 X1 Y1 Z1 X2 Y2 Z2 = rcbM3 b3 X1 Y1 Z1 X2 Y2 Z2 := by
  simp only [rcbAdd, rcbM3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end

variable {C : Curve}

theorem exit_e1 (I : ExitIn C.p) : tanDblA I.X I.N I.L = (xL_X1 I, xL_N1 I, xL_L1 I) := by
  simp only [tanDblA, xL_X1, xL_N1, xL_L1, xL_D0, xP_g0, xP_A0, xP_q0, xP_b0, xP_LA0, xP_h0, xP_DD0, xP_LN0, fin2, fin3, fin6]

theorem exit_e2 (I : ExitIn C.p) : tanDblB (xL_X1 I) (xL_N1 I) (xL_L1 I) = (xL_X2 I, xL_N2 I, xL_L2 I) := by
  simp only [tanDblB, xL_X2, xL_N2, xL_L2, xL_D1, xP_g1, xP_A1, xP_b1, xP_G1, xP_M1, xP_Q1, xP_u1, fin2, fin3]

theorem exit_e3 (I : ExitIn C.p) : tanDblA (xL_X2 I) (xL_N2 I) (xL_L2 I) = (xL_X3 I, xL_N3 I, xL_L3 I) := by
  simp only [tanDblA, xL_X3, xL_N3, xL_L3, xL_D2, xP_g2, xP_A2, xP_q2, xP_b2, xP_LA2, xP_h2, xP_DD2, xP_LN2, fin2, fin3, fin6]

theorem exit_e4 (I : ExitIn C.p) : (tanDblB (xL_X3 I) (xL_N3 I) (xL_L3 I)).1 = xL_X4 I ∧
    (tanDblB (xL_X3 I) (xL_N3 I) (xL_L3 I)).2.1 = xL_N4 I := by
  refine ⟨?_, ?_⟩ <;> simp only [tanDblB, xL_X4, xL_N4, xL_D3, xP_g3, xP_A3, xP_b3, xP_G3, xP_M3, fin2, fin3]

theorem exit_eZ (I : ExitIn C.p) : I.H * I.C * I.N * xL_N1 I * xL_N2 I * xL_N3 I = xP_Z4 I := by
  simp only [xP_Z4, xP_Z3, xP_Z2, xP_Z1, xP_Z0]

/-- The addition's values are `rcbM3`'s, with the constants `3 b` and `3`. -/
theorem exit_rcb (I : ExitIn C.p) (h3 : I.K3 = 3) :
    rcbM3 I.Kb (xL_P1x I) (xL_P1y I) (xL_P1z I) (xL_P2x I) (xL_P2y I) (xL_P2z I) = (xL_Xr I, xL_Yr I, xL_Zr I) := by
  simp only [rcbM3, xL_Xr, xL_Yr, xL_Zr, xP_X3a, xP_s2, xP_Y3a, xP_s1, xP_Z3a, xP_s3, xL_X3b, xL_Z3c, xL_t3, xL_t4,
    xL_t5, xL_t1d, xL_t4b, xP_bt4, xP_bt2, xP_r3, xP_t0, xP_t1, xP_t2, xP_t3p, xP_t4p, xP_t5p, h3, fin3]

/-- The chain's end's math: `(Xr, Yr, Zr)` represents `16 R + B`, from the chain's point `R` in tangent coordinates and
the column `B` at the scale `z` (`x = a z²`, `n = 2 b z³`), where `16 R` is not `O`. -/
theorem exit_math (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) (I : ExitIn C.p) {R B : Point C}
    (hR : onCurve C R = true) (hB : onCurve C B = true) (h : TInv C I.X I.N (I.H * I.C) I.L R)
    (hS : Scl C I.xc I.nc I.zc B) (hP : dneg (dneg (dneg (dneg R))) ≠ .infinity)
    (hb : I.Kb = Fin.ofNat C.p (3 * C.b)) (h3 : I.K3 = 3) :
    Rep C (xL_Xr I) (xL_Yr I) (xL_Zr I) (Spec.Weierstrass.add (dneg (dneg (dneg (dneg R)))) B) := by
  have r1 := onCurve_dneg hC hR
  have r2 := onCurve_dneg hC r1
  have r3 := onCurve_dneg hC r2
  have r4 := onCurve_dneg hC r3
  have t1 := tdbl_okA hC ha hR h
  have t2 := tdbl_okB hC ha r1 t1
  have t3 := tdbl_okA hC ha r2 t2
  have t4 := tdbl_tjB hC ha r3 t3
  rw [exit_e1, exit_e2, exit_e3, (exit_e4 I).1, (exit_e4 I).2, exit_eZ] at t4
  obtain ⟨Y, hN, hJ⟩ := t4
  rcases hJ with ⟨h0, -⟩ | hJ
  · exact absurd h0 hP
  have h1 : Rep C (xL_P1x I) (xL_P1y I) (xL_P1z I) (dneg (dneg (dneg (dneg R)))) := by
    generalize dneg (dneg (dneg (dneg R))) = Q at hJ hP
    cases Q with
    | infinity => exact absurd rfl hP
    | affine x y =>
      obtain ⟨hz, hx, hy⟩ := hJ
      refine ⟨?_, ?_, ?_⟩
      · simp only [xL_P1z, xP_ZZZ, xP_ZZ, fin2]; exact hC.mul_ne_zero h2 hz
      · simp only [xL_P1x, xL_P1z, xP_XZ, xP_ZZZ, xP_ZZ, fin2]; rw [hx]; grind
      · simp only [xL_P1y, xL_P1z, xP_ZZZ, xP_ZZ, fin2]; rw [hN, hy]; grind
  obtain ⟨hz, a, b, rfl, hxa, hnb⟩ := hS
  have h2' : Rep C (xL_P2x I) (xL_P2y I) (xL_P2z I) (.affine a b) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [xL_P2z, xP_ddd, xP_dd, fin2]; exact hC.mul_ne_zero h2 (hC.mul_ne_zero hz (hC.mul_ne_zero hz hz))
    · simp only [xL_P2x, xL_P2z, xP_xz, xP_ddd, xP_dd, fin2]; rw [hxa]; grind
    · simp only [xL_P2y, xL_P2z, xP_ddd, xP_dd, fin2]; rw [hnb]; grind
  refine Rep.add hC r4 hB h1 h2' ?_
  rw [ha, ← hb, rcb_m3, exit_rcb I h3]

open VG.Proof.Fe48.X86_64.P384Chain in
/-- The chain's end after the chain: from `acc 23` times `P` and the last column, the sum represents `acc 24` times
`P`. -/
theorem end_math (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {P : Point C}
    (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int}
    (hd : DigOk d) (I : ExitIn C.p) (hI : TInv C I.X I.N (I.H * I.C) I.L (zmul (acc d 23) P))
    (hS : Scl C I.xc I.nc I.zc (zmul (colv d 0) P)) (hb : I.Kb = Fin.ofNat C.p (3 * C.b)) (h3 : I.K3 = 3) :
    Rep C (xL_Xr I) (xL_Yr I) (xL_Zr I) (zmul (acc d 24) P) := by
  have ho := acc_odd hd 23 (by decide) (by decide)
  obtain ⟨al, au⟩ := acc_bound hd 23 (by decide)
  have hN : (N381 : Int) ≤ C.n := by exact_mod_cast hn
  have hbd : GG * (16 ^ 23 - 1) < N381 := by decide
  have h16 : ¬ (C.n : Int) ∣ 16 * acc d 23 := not_dvd_16odd hno ho (by omega) (by omega)
  have e := exit_math hC ha h2 I (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) hI hS
    (by rw [dneg4_zmul hC hP]; exact zmul_ne_inf hC hO hP hP0 h16) hb h3
  rw [dneg4_zmul hC hP, hC.add_zmul hP] at e
  simpa only [acc] using e

end

end VG.Proof.Fe48.X86_64.P384ChainExit
