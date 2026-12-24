module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Chain
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainInit
public import VerifiedGarbage.Proof.Weierstrass.Tangent
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# P-384 on x86-64 with AVX512_IFMA: a window of the chain, run

`winCode` runs its two checked parts (`Proof/Fe48/X86_64/P384Chain.lean`) from the elements `wK0` back to them
(`win_wp`), with the values `winNext I` (`win_next`): the window's four doublings and addition (`Tangent.lean`'s `tanWin`,
`win_vals`), so that the point it leaves is `16 R + B` in tangent coordinates (`win_math`). The chain's start
(`iniCode`) leaves a window's elements too (`ini_wp`), with the first column in tangent coordinates (`ini_math`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Chain

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384Chain VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

local notation "pp" => Spec.P384.p

theorem prodsW : ProdsS parW pp 8 8 U 7 14 0 zN sqrNI mulNI := prodsC (by decide)

theorem parL_W : ParL parW := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

theorem wC0_eq : wC0.inlineAll = seqCL sqrNI mulNI wL0 := by kernel_rfl

theorem wC1_eq : wC1.inlineAll = seqCL sqrNI mulNI wL1 := by kernel_rfl

/-- One part of a window, from its checks. -/
theorem chunk_okW (env : Nat → Fin pp) {Kc Kn : List EntS} {Sc Sn : List (List Tm)} {l : List BlkL}
    {ids : List Nat} {Oc : List (Nat × List Tm × List Tm)} (r : RunL parW 8 7 14 0 16 zN Kc l Kn)
    (hn : numbered (l.map BlkL.blk) ids = true) (hs : symRun Sc (l.map BlkL.blk) ids = Sn)
    (ho : oblig Sc (l.map BlkL.blk) ids = Oc)
    (hok : ∀ q ∈ Oc, env q.1 = evF env q.2.1 * evF env q.2.2) {s₀ s : State} (g : VsL parW s₀ s) (hc : Ctx parW s)
    (hk : KOk kFix s) (hH : HoldsS U 0 8 s Kc fun i => evF env (Sc.getD i [])) :
    WP isa (seqCL sqrNI mulNI l) s fun t => VsL parW s₀ t ∧ Ctx parW t ∧ KOk kFix t ∧
      HoldsS U 0 8 t Kn fun i => evF env (Sn.getD i []) :=
  WP.mono (run_okL parL_W (by decide) (by decide) prodsW r hc hk hH fun i _ => by
    rw [seqX_sym env (l.map BlkL.blk) Sc ids hn (by rw [ho]; exact hok), hs])
    fun _ ⟨v, c, k, H⟩ => ⟨g.trans v, c, k, H⟩

/-- A window, run: from the elements `wK0` with the atoms' values back to them. -/
theorem win_wp (I : WinIn pp) {s₀ : State} (hc : Ctx parW s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ wK0 fun i => evF (wEnv I) (wS0.getD i [])) :
    WP isa winCode.inlineAll s₀ fun s => VsL parW s₀ s ∧ Ctx parW s ∧ KOk kFix s ∧
      HoldsS U 0 8 s wK0 fun i => evF (wEnv I) (wS2.getD i []) := by
  show WP isa (.seq wC0.inlineAll wC1.inlineAll) s₀ _
  rw [wC0_eq, wC1_eq]
  refine WP.seq (WP.mono (chunk_okW (wEnv I) win_run0 win_num0 win_sym0 win_obl0 (win_ok0 I) (VsL.refl _ s₀) hc hk hH)
    fun s ⟨g, c, k, H⟩ => ?_)
  exact chunk_okW (wEnv I) win_run1 win_num1 win_sym1 win_obl1 (win_ok1 I) g c k H

section
variable {m : Nat} [NeZero m]

/-- The inputs of the next window: the point the window leaves, the same column. -/
def winNext (I : WinIn m) : WinIn m :=
  { I with X := wL_Xo I, N := wL_No I, H := wL_Hd I, L := wL_Lo I, C := wL_Co I }

theorem lt15W {i : Nat} (h : i < 15) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
    i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega

/-- What a window leaves is the next window's start. -/
theorem win_next (I : WinIn m) : ∀ i < wK0.length,
    evF (wEnv I) (wS2.getD i []) = evF (wEnv (winNext I)) (wS0.getD i []) := by
  intro i hi
  rcases lt15W hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [wS0, wS2, List.getD_cons_succ, List.getD_cons_zero, evF, wEnv, wVal, winNext, Bool.cond_true,
      Bool.cond_false, fin1, wL_Xo, wL_No, wL_Hd, wL_Lo, wL_Co] <;> grind

end

/-! ## The window's values: four doublings and an addition -/

section
open VG.Proof.Weierstrass Spec.Weierstrass
variable {C : Curve}

theorem win_e1 (I : WinIn C.p) : tanDblA I.X I.N I.L = (wL_X1 I, wL_N1 I, wL_L1 I) := by
  simp only [tanDblA, wL_X1, wL_N1, wL_L1, wL_D0, wP_g0, wP_A0, wP_q0, wP_b0, wP_LA0, wP_h0, wP_DD0, wP_LN0, fin2, fin3, fin6]

theorem win_e2 (I : WinIn C.p) : tanDblB (wL_X1 I) (wL_N1 I) (wL_L1 I) = (wL_X2 I, wL_N2 I, wL_L2 I) := by
  simp only [tanDblB, wL_X2, wL_N2, wL_L2, wL_D1, wP_g1, wP_A1, wP_b1, wP_G1, wP_M1, wP_Q1, wP_u1, fin2, fin3]

theorem win_e3 (I : WinIn C.p) : tanDblA (wL_X2 I) (wL_N2 I) (wL_L2 I) = (wL_X3 I, wL_N3 I, wL_L3 I) := by
  simp only [tanDblA, wL_X3, wL_N3, wL_L3, wL_D2, wP_g2, wP_A2, wP_q2, wP_b2, wP_LA2, wP_h2, wP_DD2, wP_LN2, fin2, fin3, fin6]

theorem win_e4 (I : WinIn C.p) : (tanDblB (wL_X3 I) (wL_N3 I) (wL_L3 I)).1 = wL_X4 I ∧
    (tanDblB (wL_X3 I) (wL_N3 I) (wL_L3 I)).2.1 = wL_N4 I := by
  refine ⟨?_, ?_⟩ <;> simp only [tanDblB, wL_X4, wL_N4, wL_D3, wP_g3, wP_A3, wP_b3, wP_G3, wP_M3, fin2, fin3]

theorem win_eZ (I : WinIn C.p) : I.H * I.C * I.N * wL_N1 I * wL_N2 I * wL_N3 I = wP_Z4 I := by
  simp only [wP_Z4, wP_Z3, wP_Z2, wP_Z1, wP_Z0]

theorem win_eA (I : WinIn C.p) {y : Fe C} (hy : I.nc = 2 * y) :
    tanAdd (wL_X4 I) (wL_N4 I) (wP_Z4 I) I.xc y I.zc =
      (wL_Xo I, wL_No I, wL_Hd I, 2 * I.zc * wP_Z4 I, wL_Lo I) := by
  have hU : wP_U I = I.xc * (wP_Z4 I * wP_Z4 I) := rfl
  have hU1 : wP_U1 I = wL_X4 I * (I.zc * I.zc) := rfl
  have hS2 : wP_S2 I = 2 * (y * wP_Z4 I * (wP_Z4 I * wP_Z4 I)) := by
    simp only [wP_S2, wP_yz, wP_ZZ, hy]; grind
  have hS1 : wP_S1 I = wL_N4 I * (I.zc * (I.zc * I.zc)) := rfl
  have hr : wL_r I = 2 * (y * wP_Z4 I * (wP_Z4 I * wP_Z4 I)) - wL_N4 I * (I.zc * (I.zc * I.zc)) := by
    rw [wL_r, hS2, hS1]
  have hH : wL_Hd I = I.xc * (wP_Z4 I * wP_Z4 I) - wL_X4 I * (I.zc * I.zc) := by rw [wL_Hd, hU, hU1]
  have hI : wP_I I = wL_Hd I * wL_Hd I := rfl
  have hJ : wP_J I = wL_Hd I * (4 * wP_I I) := rfl
  have hV : wP_V4 I = 4 * (wP_U1 I * wP_I I) := by simp only [wP_V4, fin4]; grind
  have hX : wL_Xo I = wL_r I * wL_r I - wP_J I - 8 * (wP_U1 I * wP_I I) := by
    simp only [wL_Xo, wP_RR, hV, fin2]; grind
  have hN : wL_No I = -2 * (wL_r I * (wL_r I * wL_r I - wP_J I - 12 * (wP_U1 I * wP_I I))) - 2 * (wP_S1 I * wP_J I) := by
    simp only [wL_No, wP_rE, wL_E, wP_SJ, wP_RR, hV, fin2, fin3]; grind
  have hZq : wP_Zq4 I = wL_Hd I * (2 * I.zc * wP_Z4 I) * (wL_Hd I * (2 * I.zc * wP_Z4 I)) := by
    simp only [wP_Zq4, wP_ddZZ, wP_dd, wP_ZZ, hI, fin4]; grind
  have hL : wL_Lo I = 3 * ((wL_Xo I - wL_Hd I * (2 * I.zc * wP_Z4 I) * (wL_Hd I * (2 * I.zc * wP_Z4 I))) *
      (wL_Xo I + wL_Hd I * (2 * I.zc * wP_Z4 I) * (wL_Hd I * (2 * I.zc * wP_Z4 I)))) := by
    simp only [wL_Lo, wP_Lf, ← hZq, fin3]
  simp only [tanAdd, Prod.mk.injEq]
  rw [← hr, ← hH, ← hS1, ← hU1, ← hI, show wL_Hd I * (4 * wP_I I) = wP_J I from rfl, ← hX, ← hN, hL]
  simp only [and_self]

/-- The window's values are `tanWin`'s. -/
theorem win_vals (I : WinIn C.p) {y : Fe C} (hy : I.nc = 2 * y) :
    tanWin I.X I.N (I.H * I.C) I.L I.xc y I.zc = (wL_Xo I, wL_No I, wL_Hd I, 2 * I.zc * wP_Z4 I, wL_Lo I) := by
  simp only [tanWin]
  rw [win_e1, win_e2, win_e3, (win_e4 I).1, (win_e4 I).2, win_eZ, win_eA I hy]

/-- The window's math: the point it leaves is `16 R + B` in tangent coordinates, with the column `B` at the scale
`z` (`x = a z²`, `n = 2 b z³`), where `16 R` is not `O` and its abscissa is not `B`'s. -/
theorem win_math (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) (I : WinIn C.p) {R B : Point C}
    (hR : onCurve C R = true) (hB : onCurve C B = true) (h : TInv C I.X I.N (I.H * I.C) I.L R)
    (hS : Scl C I.xc I.nc I.zc B) (hP : dneg (dneg (dneg (dneg R))) ≠ .infinity)
    (hx : afx (dneg (dneg (dneg (dneg R)))) ≠ afx B) :
    TInv C (winNext I).X (winNext I).N ((winNext I).H * (winNext I).C) (winNext I).L
      (Spec.Weierstrass.add (dneg (dneg (dneg (dneg R)))) B) := by
  obtain ⟨hz, a, b, rfl, hxa, hnb⟩ := hS
  have hy : I.nc = 2 * (b * (I.zc * I.zc * I.zc)) := by rw [hnb]; grind
  have hb : InvJ C I.xc (b * (I.zc * I.zc * I.zc)) I.zc (.affine a b) := Or.inr ⟨cube_ne_zero hC hz, by rw [hxa]; grind, rfl⟩
  have w := win_ok hC ha h2 hR hB h hb hz hP hx
  rw [win_vals I hy] at w
  have hc : wL_Hd I * (2 * I.zc * wP_Z4 I) = wL_Hd I * wL_Co I := by
    simp only [wL_Co, wP_Cp, fin2]; grind
  simp only [winNext]
  rw [← hc]; exact w

end

/-! ## The chain's start -/

open VG.Proof.Fe48.X86_64.P384ChainInit VG.Impl.Fe48.X86_64.P384ChainInit

theorem iC0_eq : iC0.inlineAll = seqCL sqrNI mulNI iL0 := by kernel_rfl

/-- The chain's start, run: from the column to a window's elements. -/
theorem ini_wp (I : IniIn pp) {s₀ : State} (hc : Ctx parW s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ iK0 fun i => evF (iEnv I) (iS0.getD i [])) :
    WP isa iniCode.inlineAll s₀ fun s => VsL parW s₀ s ∧ Ctx parW s ∧ KOk kFix s ∧
      HoldsS U 0 8 s wK0 fun i => evF (iEnv I) (iS1.getD i []) := by
  show WP isa iC0.inlineAll s₀ _
  rw [iC0_eq]
  exact chunk_okW (iEnv I) ini_run0 ini_num0 ini_sym0 ini_obl0 (ini_ok0 I) (VsL.refl _ s₀) hc hk hH

section
variable {m : Nat} [NeZero m]

/-- The first window's inputs: the first column at the scale `z`. -/
def iniWin (I : IniIn m) : WinIn m :=
  ⟨iL_Xo I, iL_No I, iL_Ho I, iL_Lo I, I.xc, I.nc, I.zc, I.U0, iL_Co I, I.U2, I.U3⟩

/-- What the chain's start leaves is the first window's start. -/
theorem ini_next (I : IniIn m) : ∀ i < wK0.length,
    evF (iEnv I) (iS1.getD i []) = evF (wEnv (iniWin I)) (wS0.getD i []) := by
  intro i hi
  rcases lt15W hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [iS1, wS0, List.getD_cons_succ, List.getD_cons_zero, evF, iEnv, iVal, wEnv, wVal, iniWin, Bool.cond_false,
      fin1, iL_Xo, iL_No, iL_Ho, iL_Lo, iL_Co] <;> grind

end

section
open VG.Proof.Weierstrass Spec.Weierstrass
variable {C : Curve}

/-- The chain's start's math: the column `B` at the scale `z` (`x = a z²`, `n = 2 b z³`) in tangent coordinates. -/
theorem ini_math (hC : Law C) (I : IniIn C.p) {B : Point C} (hS : Scl C I.xc I.nc I.zc B) :
    TInv C (iniWin I).X (iniWin I).N ((iniWin I).H * (iniWin I).C) (iniWin I).L B := by
  obtain ⟨hz, a, b, rfl, hxa, hnb⟩ := hS
  have hz2 : I.zc * I.zc ≠ 0 := hC.mul_ne_zero hz hz
  refine ⟨⟨b * ((I.zc * I.zc) * (I.zc * I.zc) * (I.zc * I.zc)), ?_, Or.inr ⟨cube_ne_zero hC hz2, ?_, rfl⟩⟩, ?_⟩
  · simp only [iniWin, iL_No, iP_Np, iP_a, iP_ZZ0, hnb]; grind
  · simp only [iniWin, iL_Xo, iP_Xp, iP_ZZ0, iL_Ho, iL_Co, hxa]; grind
  · simp only [iniWin, iL_Xo, iP_Xp, iL_Lo, iP_Lp, iP_Z4, iP_Lr, iP_ZZ0, iL_Ho, iL_Co, fin3]; grind

end

end VG.Proof.Fe48.X86_64.P384Chain
