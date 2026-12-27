module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Init
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Chain
import all Init.Data.Nat.Bitwise.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import VerifiedGarbage.Proof.Fe48.X86_64.FldFast

-- separate module: the end of the chain and the packing, built in parallel with the window's other phases

/-!
# P-384's six-base comb: the chain's end

From the chain's last state `R` (`chK`) and the table's scale `s` and `s³` (places 92 and 68), two rounds of
products (`finSteps`, blocks `fL` checked by `f_run`) give `R` in projective coordinates `(Y, X, Z)` at place 175
(`fin_pts`), which a copy moves to place 126 (`cp_wp`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384C6 VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

/-- What the end's blocks write: their slots and the products' spill. -/
def zF : List (Nat × Nat) := [(2752, 256), (3264, 32), (4320, 256), (4576, 256), (5856, 256)]

def parE : Par := { parC with zs := zF }

theorem parE_sub : SubZ parE.zs zN := by decide

theorem prodsE : ProdsS parE Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parE_sub

theorem parL_E : ParL parE := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def fK0 : List EntS := [⟨199, 0, 5, 0⟩, ⟨199, 1, 8, 0⟩, ⟨199, 2, 5, 0⟩, ⟨199, 3, 8, 0⟩, ⟨52, 0, 1, 0⟩, ⟨52, 1, 8, 0⟩, ⟨52, 2, 1, 0⟩, ⟨52, 3, 1, 0⟩, ⟨183, 0, 1, 0⟩, ⟨183, 1, 1, 0⟩, ⟨183, 2, 1, 0⟩, ⟨183, 3, 1, 0⟩, ⟨60, 0, 2, -1⟩, ⟨60, 1, 8, -7⟩, ⟨60, 2, 13, -12⟩, ⟨60, 3, 1, 0⟩, ⟨92, 0, 1, 0⟩, ⟨68, 0, 1, 0⟩]

def fL : List BlkL := [
  lpB ([⟨167, 0, [⟨5, 1, false⟩]⟩, ⟨167, 1, [⟨10, 2, false⟩, ⟨4, 8, false⟩]⟩, ⟨167, 2, [⟨7, 2, false⟩]⟩, ⟨167, 3, []⟩, ⟨118, 0, [⟨9, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨9, 1, false⟩]⟩, ⟨118, 3, []⟩] ++ idO4 [(52, 4), (183, 8), (60, 12)] ++ [⟨92, 0, [⟨16, 1, false⟩]⟩, ⟨68, 0, [⟨17, 1, false⟩]⟩]) [52, 183]
    [⟨167, [[⟨0, 1, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨0, 0, 8, false⟩], [⟨0, 3, 2, false⟩], []]⟩,
    ⟨118, [[⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩],
  .lin (idO4 [(167, 0), (118, 4), (52, 8), (183, 12), (60, 16)] ++ [⟨92, 0, [⟨20, 1, false⟩]⟩, ⟨68, 0, [⟨21, 1, false⟩]⟩]) 16 16 [],
  .prod false 4320 2752 4320,
  lpB ([⟨175, 0, [⟨8, 2, false⟩, ⟨0, 1, true⟩, ⟨12, 1, false⟩]⟩, ⟨175, 1, [⟨1, 1, false⟩]⟩, ⟨175, 2, [⟨2, 1, false⟩]⟩, ⟨175, 3, []⟩, ⟨215, 0, [⟨7, 1, false⟩]⟩, ⟨215, 1, [⟨16, 1, false⟩]⟩, ⟨215, 2, [⟨17, 1, false⟩]⟩, ⟨215, 3, []⟩]) [183, 167, 60, 52, 92, 68]
    [⟨175, [[⟨0, 0, 2, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], []]⟩,
    ⟨215, [[⟨3, 3, 1, false⟩], [⟨4, 0, 1, false⟩], [⟨5, 0, 1, false⟩], []]⟩],
  .lin (idO4 [(175, 0), (215, 4)]) 16 16 [],
  .prod false 4576 5856 4576]

def fIds : List Nat := [18, 19]

def fS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩], [⟨6, 1, false⟩], [⟨7, 1, false⟩], [⟨8, 1, false⟩], [⟨9, 1, false⟩], [⟨10, 1, false⟩], [⟨11, 1, false⟩], [⟨12, 1, false⟩], [⟨13, 1, false⟩], [⟨14, 1, false⟩], [⟨15, 1, false⟩], [⟨16, 1, false⟩], [⟨17, 1, false⟩]]

def fO : List (Nat × List Tm × List Tm) := [(72, [⟨5, 1, false⟩], [⟨9, 1, false⟩]),
  (73, [⟨10, 2, false⟩, ⟨4, 8, false⟩], [⟨9, 1, false⟩]),
  (74, [⟨7, 2, false⟩], [⟨9, 1, false⟩]),
  (75, [], []),
  (76, [⟨8, 2, false⟩, ⟨72, 1, true⟩, ⟨12, 1, false⟩], [⟨7, 1, false⟩]),
  (77, [⟨73, 1, false⟩], [⟨16, 1, false⟩]),
  (78, [⟨74, 1, false⟩], [⟨17, 1, false⟩]),
  (79, [], [])]

def fK1 : List EntS := [⟨175, 0, 1, 0⟩, ⟨175, 1, 1, 0⟩, ⟨175, 2, 1, 0⟩, ⟨175, 3, 1, 0⟩]

def fS1 : List (List Tm) := [[⟨76, 1, false⟩], [⟨77, 1, false⟩], [⟨78, 1, false⟩], [⟨79, 1, false⟩]]

theorem f_eq : (steps finSteps).inlineAll = seqCL sqrNI mulNI fL := by kernel_rfl

theorem f_run : RunL parE 8 7 14 0 64 zN fK0 fL fK1 :=
  .of_fast (by decide) (by decide +kernel)

theorem f_num : numbered (fL.map BlkL.blk) fIds = true := by decide +kernel

theorem f_sym : symRun fS0 (fL.map BlkL.blk) fIds = fS1 := by decide +kernel

theorem f_obl : oblig fS0 (fL.map BlkL.blk) fIds = fO := by decide +kernel

theorem fO_ok : OkO 18 fO = true := by decide

/-- The end's blocks, run from their inputs' values. -/
theorem fin_wp (I : Nat → Fin Spec.P384.p) {s : State} (hc : Ctx parE s) (hk : KOk kFix s)
    (hH : HoldsS U 0 8 s fK0 I) :
    WP isa (steps finSteps).inlineAll s fun t => VsL parE s t ∧ Ctx parE t ∧ KOk kFix t ∧
      HoldsS U 0 8 t fK1 fun i => evF (envO I fO) (fS1.getD i []) := by
  rw [f_eq]
  refine WP.mono (run_okL parL_E (by decide) (by decide) prodsE f_run hc hk (hH.congr (y := fun i =>
      evF (envO I fO) (fS0.getD i [])) fun i hi => ?_) fun _ _ => by
    rw [seqX_sym (envO I fO) (fL.map BlkL.blk) fS0 fIds f_num (by rw [f_obl]; exact envO_ok fO 18 I fO_ok), f_sym])
    fun _ ⟨v, c, k, H⟩ => ⟨v, c, k, H⟩
  have hi' : i < 18 := hi
  rw [show fS0.getD i [] = [⟨i, 1, false⟩] by revert hi'; decide +revert, evF_one, envO_low fO 18 I fO_ok i hi']

/-! ## The copy to place 126 -/

def zC : List (Nat × Nat) := [(3008, 256), (3264, 32)]

def parCp : Par := { parC with zs := zC }

theorem parCp_sub : SubZ parCp.zs zN := by decide

theorem prodsCp : ProdsS parCp Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parCp_sub

theorem parL_Cp : ParL parCp := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def cK1 : List EntS := [⟨126, 0, 1, 0⟩, ⟨126, 1, 1, 0⟩, ⟨126, 2, 1, 0⟩, ⟨126, 3, 1, 0⟩]

def cL : List BlkL :=
  [lpB [⟨126, 0, [⟨0, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩]⟩, ⟨126, 3, [⟨3, 1, false⟩]⟩] [175]
    [⟨126, P384Plane.idLanes 0⟩]]

theorem cp_eq : (steps [.lin [175] [⟨126, P384Plane.idLanes 0⟩]]).inlineAll = seqCL sqrNI mulNI cL := by kernel_rfl

theorem cp_run : RunL parCp 8 7 14 0 64 zN fK1 cL cK1 :=
  .of_fast (by decide) (by decide +kernel)

def cS : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩]]

theorem cp_num : numbered (cL.map BlkL.blk) [] = true := by decide +kernel

theorem cp_sym : symRun cS (cL.map BlkL.blk) [] = cS := by decide +kernel

theorem cp_obl : oblig cS (cL.map BlkL.blk) [] = [] := by decide +kernel

/-- The copy of place 175 to place 126. -/
theorem cp_wp (I : Nat → Fin Spec.P384.p) {s : State} (hc : Ctx parCp s) (hk : KOk kFix s)
    (hH : HoldsS U 0 8 s fK1 I) :
    WP isa (steps [.lin [175] [⟨126, P384Plane.idLanes 0⟩]]).inlineAll s fun t => VsL parCp s t ∧ Ctx parCp t ∧
      KOk kFix t ∧ HoldsS U 0 8 t cK1 I := by
  rw [cp_eq]
  have hl : ∀ i < 4, evF (envO I []) (cS.getD i []) = I i := fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact evF_one _ _
  refine WP.mono (run_okL parL_Cp (by decide) (by decide) prodsCp cp_run hc hk (hH.congr (y := fun i =>
      evF (envO I []) (cS.getD i [])) fun i hi => (hl i hi).symm) fun _ _ => by
    rw [seqX_sym (envO I []) (cL.map BlkL.blk) cS [] cp_num (by rw [cp_obl]; exact envO_ok [] 4 I rfl), cp_sym])
    fun _ ⟨v, c, k, H⟩ => ⟨v, c, k, H.congr fun i hi => hl i hi⟩

/-! ## The end on points -/

section Pts
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open Fin.CommRing

variable {C : Curve}

private theorem ofNat_litC (c : Nat) : Fin.ofNat C.p c = (c : Fe C) := Fin.ofNat_eq_cast C.p c

theorem fP (E : Nat → Fe C) (hok : ∀ q ∈ fO, E q.1 = evF E q.2.1 * evF E q.2.2) :
    E 72 = E 5 * E 9 ∧ E 73 = (2 * E 10 + 8 * E 4) * E 9 ∧ E 74 = (2 * E 7) * E 9 ∧
    E 76 = (2 * E 8 - E 72 + E 12) * E 7 ∧ E 77 = E 73 * E 16 ∧ E 78 = E 74 * E 17 := by
  simp only [fO, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false,
    Bool.cond_true, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, -, o4, o5, o6, -⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring⟩

/-- The end on points: from the chain's last state, `(Y, X, Z)` with `x = X / Z`, `y = Y / Z` the point's. -/
theorem fin_pts (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {S : Fe C} {P : Point C} {e : Nat → Nat → Int}
    {E : Nat → Fe C × Fe C} {I : Nat → Fe C} (hS : S ≠ 0) (hq : QC S P e E 64 fun i => I i) (hsc : I 16 = S)
    (hc : I 17 = S * S * S) :
    ∃ xR yR, zmul (acc e 64) P = .affine xR yR ∧ envO I fO 78 ≠ 0 ∧ envO I fO 77 = xR * envO I fO 78 ∧
      envO I fO 76 = yR * envO I fO 78 := by
  obtain ⟨-, -, -, h12, -, t, ht, hz, he, xR, yR, hR, hX, hW⟩ := hq
  simp only at hz he hX hW h12
  have L : ∀ i < 18, envO I fO i = I i := envO_low fO 18 I fO_ok
  obtain ⟨e72, e73, e74, e76, e77, e78⟩ := fP (envO I fO) (fun q hq => envO_ok fO 18 I fO_ok q hq)
  rw [L 5 (by decide), L 9 (by decide)] at e72
  rw [L 10 (by decide), L 4 (by decide), L 9 (by decide)] at e73
  rw [L 7 (by decide), L 9 (by decide)] at e74
  rw [L 8 (by decide), L 12 (by decide), L 7 (by decide), e72, h12] at e76
  rw [L 16 (by decide), e73, hsc] at e77
  rw [L 17 (by decide), e74, hc] at e78
  refine ⟨xR, yR, hR, ?_, ?_, ?_⟩
  · rw [e78, hz, he]
    exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero h2 (pow_ne_zero' hC ht)) (pow_ne_zero' hC ht))
      (hC.mul_ne_zero (hC.mul_ne_zero hS hS) hS)
  · rw [e77, e78, he, hz]
    linear_combination (2 * t ^ 3 * S) * hX
  · rw [e76, e78, he, hz]
    linear_combination (t ^ 2) * hW + (I 5 * t ^ 2) * he
where
  pow_ne_zero' (hC : Law C) {t : Fe C} (ht : t ≠ 0) : ∀ {n : Nat}, t ^ n ≠ 0
    | 0 => by rw [pow_zero]; exact hC.one_ne_zero
    | n + 1 => by rw [pow_succ]; exact hC.mul_ne_zero (pow_ne_zero' hC ht) ht

end Pts

end VG.Proof.Fe48.X86_64.P384C6
