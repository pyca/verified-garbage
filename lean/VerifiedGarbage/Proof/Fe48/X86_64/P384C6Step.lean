module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Chain
public import VerifiedGarbage.Proof.Weierstrass.Step5r4
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

-- separate module: the chain step's blocks, whose kernel checks build in parallel with the lookup's

/-!
# P-384 on x86-64 with AVX512_IFMA: the six-base comb's column computes `2 R + T`

The column's products (`chO`, with the biases' values zero) are the step's (`Step5r4.Prods`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open Fin.CommRing Fin.NatCast

variable {m : Nat} [NeZero m]

theorem ofNat_lit (c : Nat) : Fin.ofNat m c = (c : Fin m) := Fin.ofNat_eq_cast m c

theorem ch_prods (env : Nat → Fin m) (hok : ∀ q ∈ chO, env q.1 = evF env q.2.1 * evF env q.2.2)
    (h12 : env 12 = 0) (h13 : env 13 = 0) :
    VG.Proof.Weierstrass.Step5r4.Prods (env 4) (env 5) (env 7) (2 * env 8) (env 9) (env 10) (env 11) (env 0) (env 1) (env 2)
      (env 16) (env 17) (env 18) (env 20) (env 21) (env 22) (env 24) (env 25) (env 26) (env 28) (env 29)
      (env 30) (env 31) (env 32) (env 33) (env 34) (env 35) := by
  simp only [chO, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false,
    Bool.cond_true, ofNat_lit, h12, h13, Nat.cast_one, Nat.cast_ofNat] at hok
  obtain ⟨h16, h17, h18, -, h20, h21, h22, -, h24, h25, h26, -, h28, h29, h30, h31, h32, h33, h34, h35⟩ := hok
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h16]; ring
  · rw [h17]; ring
  · rw [h18]; ring
  · rw [h20, h17, h18]; ring
  · rw [h21]; ring
  · rw [h22, h18]; ring
  · rw [h24, h20, h21, h17, h18]; ring
  · rw [h25, h20, h21]; ring
  · rw [h26]; ring
  · rw [h28, h24, h26, h20, h21, h17, h18]; ring
  · rw [h29, h24, h26, h20, h21, h17, h18]; ring
  · rw [h30, h20, h21]; ring
  · rw [h31]; ring
  · rw [h32, h24, h26, h29, h20, h21, h17, h18]; ring
  · rw [h33]; ring
  · rw [h34]; ring
  · rw [h35]; ring

theorem chO_ok : OkO 16 chO = true := by decide

/-- The column's atoms, from its inputs `I` (atoms `0`–`15`: `T`, `R4`, `R5`, the constants). -/
def cEnv (I : Nat → Fin m) : Nat → Fin m := envO I chO

theorem cEnv_in (I : Nat → Fin m) {i : Nat} (hi : i < 16) : cEnv I i = I i := envO_low chO 16 I chO_ok i hi

open VG VG.X86_64 VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64.P384N in
/-- A column, run from its inputs' values. -/
theorem col_wp (I : Nat → Fin Spec.P384.p) {s : State} (hc : Ctx parCh s) (hk : KOk kFix s)
    (hH : HoldsS U 0 8 s chK I) :
    WP isa (seqCL sqrNI mulNI chL) s fun t => VsL parCh s t ∧ Ctx parCh t ∧ KOk kFix t ∧
      HoldsS U 0 8 t chK fun i => evF (cEnv I) (chS1.getD i []) :=
  ch_ok (cEnv I) (envO_ok chO 16 I chO_ok) hc hk (hH.congr (y := fun i => evF (cEnv I) (chS0.getD i [])) fun i hi => by
    have hi' : i < 16 := hi
    rw [show chS0.getD i [] = [⟨i, 1, false⟩] by revert hi'; decide +revert]
    rw [evF_one, cEnv_in I hi'])

section Pts

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4

/-- A column on points: from inputs holding `R` (at the scale `t`), the entry `T` and the next entry `T'` (at the
table's scale `s`), away from the exceptions, the column's values hold `(R + T) + R` at the scale `t E`, and `U' =
x' z'`. -/
theorem col_math {C : Curve} (hC : Law C) (h2 : (2 : Fe C) ≠ 0) (I : Nat → Fe C)
    {R T T' : Point C} {s t : Fe C} (hs : s ≠ 0)
    (hR : ColSt s t (I 4) (I 5) (2 * I 8) (I 9) (I 10) (I 7) R) (hT : TEnt s (I 0) (I 1) T)
    (hT' : TEnt s (I 2) (I 3) T') (hU : I 11 = I 0 * I 7) (h12 : I 12 = 0) (h13 : I 13 = 0)
    (hRT : afx R ≠ afx T) (hQ : afx (add R T) ≠ afx R) :
    ColSt s (t * (cEnv I 20 - 4 * cEnv I 21)) (cEnv I 28) (I 1) (2 * cEnv I 32) (cEnv I 33) (cEnv I 34)
      (cEnv I 31) (add (add R T) R) ∧ cEnv I 35 = I 2 * cEnv I 31 := by
  have hp := ch_prods (cEnv I) (envO_ok chO 16 I chO_ok) (by rw [cEnv_in I (by decide), h12])
    (by rw [cEnv_in I (by decide), h13])
  simp only [cEnv_in I (show 0 < 16 by decide), cEnv_in I (show 1 < 16 by decide),
    cEnv_in I (show 2 < 16 by decide), cEnv_in I (show 4 < 16 by decide), cEnv_in I (show 5 < 16 by decide),
    cEnv_in I (show 7 < 16 by decide), cEnv_in I (show 8 < 16 by decide), cEnv_in I (show 9 < 16 by decide),
    cEnv_in I (show 10 < 16 by decide), cEnv_in I (show 11 < 16 by decide)] at hp
  exact col_pt hC h2 hs hR hT hT' hU hRT hQ hp

end Pts

end VG.Proof.Fe48.X86_64.P384C6
