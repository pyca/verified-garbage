module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6TVal
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Loop
import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Chain
import Mathlib.Tactic.Ring

/-!
# P-521's six-base comb: the table phase, from the plane's states to the chain's table

The table phase's code (`tblSteps`) runs its 16 checked parts (`P521C6Tbl`) one after the other (`tbl_run`), and its
values, the atoms `envO I tO` of the parts' products, are the points of `P521C6TVal` (`tbl_pts`): the 32 entries
`P_5 ± … ± P_0` (`entM`) at a common scale `z`, `2 P` at `z`, `z` and `z³`. Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64
open VG.Spec.P521 (p)

/-- The table phase's products, in order. -/
def tO : List (Nat × List Tm × List Tm) := tO0 ++ tO1 ++ tO2 ++ tO3 ++ tO4 ++ tO5 ++ tO6 ++ tO7 ++ tO8 ++ tO9 ++ tO10 ++ tO11 ++ tO12 ++ tO13 ++ tO14 ++ tO15

theorem tO_ok : OkO 32 tO = true := by decide +kernel

/-- Where the entries' `x`, their `n`, `2 P`'s coordinates and the scales end up among the phase's elements. -/
def tXq : List Nat := [60, 61, 62, 63, 52, 53, 54, 55, 44, 45, 46, 47, 36, 37, 38, 39, 28, 29, 30, 31, 20, 21, 22, 23, 12, 13, 14, 15, 4, 5, 6, 7]
def tNq : List Nat := [56, 57, 58, 59, 48, 49, 50, 51, 40, 41, 42, 43, 32, 33, 34, 35, 24, 25, 26, 27, 16, 17, 18, 19, 8, 9, 10, 11, 0, 1, 2, 3]
def qSx : Nat := 76
def qSy : Nat := 72
def qFsc : Nat := 68
def qFc : Nat := 64

/-- The table's entries: `P_5 ± P_4 ± P_3 ± (P_2 ± P_1 ± P_0)`, the bases' multiples of `P`. -/
def entM (i : Nat) : Int := [(((V5 + V4) + V3) + ((V2 + V1) + 1)), (((V5 + V4) + V3) + ((V2 + V1) + -1)), (((V5 + V4) + V3) + ((V2 + -V1) + 1)), (((V5 + V4) + V3) + ((V2 + -V1) + -1)), (((V5 + V4) + V3) + -((V2 + V1) + 1)), (((V5 + V4) + V3) + -((V2 + V1) + -1)), (((V5 + V4) + V3) + -((V2 + -V1) + 1)), (((V5 + V4) + V3) + -((V2 + -V1) + -1)), (((V5 + V4) + -V3) + ((V2 + V1) + 1)), (((V5 + V4) + -V3) + ((V2 + V1) + -1)), (((V5 + V4) + -V3) + ((V2 + -V1) + 1)), (((V5 + V4) + -V3) + ((V2 + -V1) + -1)), (((V5 + V4) + -V3) + -((V2 + V1) + 1)), (((V5 + V4) + -V3) + -((V2 + V1) + -1)), (((V5 + V4) + -V3) + -((V2 + -V1) + 1)), (((V5 + V4) + -V3) + -((V2 + -V1) + -1)), (((V5 + -V4) + V3) + ((V2 + V1) + 1)), (((V5 + -V4) + V3) + ((V2 + V1) + -1)), (((V5 + -V4) + V3) + ((V2 + -V1) + 1)), (((V5 + -V4) + V3) + ((V2 + -V1) + -1)), (((V5 + -V4) + V3) + -((V2 + V1) + 1)), (((V5 + -V4) + V3) + -((V2 + V1) + -1)), (((V5 + -V4) + V3) + -((V2 + -V1) + 1)), (((V5 + -V4) + V3) + -((V2 + -V1) + -1)), (((V5 + -V4) + -V3) + ((V2 + V1) + 1)), (((V5 + -V4) + -V3) + ((V2 + V1) + -1)), (((V5 + -V4) + -V3) + ((V2 + -V1) + 1)), (((V5 + -V4) + -V3) + ((V2 + -V1) + -1)), (((V5 + -V4) + -V3) + -((V2 + V1) + 1)), (((V5 + -V4) + -V3) + -((V2 + V1) + -1)), (((V5 + -V4) + -V3) + -((V2 + -V1) + 1)), (((V5 + -V4) + -V3) + -((V2 + -V1) + -1))].getD i 0

/-! ## The code -/

theorem seqCW_app (car : Prog isa) (ml : Bool → Bool → Prog isa) : ∀ (a b : List BlkW) {s : State} {Q : State → Prop}, a ≠ [] →
    WP isa (seqCW car ml a) s (fun t => WP isa (seqCW car ml b) t Q) → WP isa (seqCW car ml (a ++ b)) s Q
  | [], _, _, _, h, _ => absurd rfl h
  | [_], [], _, _, _, h => WP.mono h fun _ h => WP.block_nil_iff.1 h
  | [_], _ :: _, _, _, _, h => WP.seq_iff.2 h
  | _ :: y :: a, b, _, _, _, h =>
    WP.seq_iff.2 (WP.mono (WP.seq_iff.1 h) fun _ h => seqCW_app car ml (y :: a) b (List.cons_ne_nil _ _) h)

/-- The phase after its first parts, from `s`: the elements `K` hold the combinations `S` of the atoms `E`. -/
def TI (E : Nat → Fin p) (s : State) (K : List EntS) (S : List (List Tm)) (t : State) : Prop :=
  VsL parT s t ∧ Ctx parT t ∧ KOk kFix t ∧ HoldsW UW 0 11 t K fun i => evF E (S.getD i [])

theorem t_ch0 (E : Nat → Fin p) (hok : ∀ q ∈ tO0, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK0 tS0 t) : WP isa (seqCW (.block carA) mlW tL0) t (TI E s tK1 tS1) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run0 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL0.flatMap BlkW.blks) tS0 tIds0 t_num0 (by rw [t_obl0]; exact hok), t_sym0])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch1 (E : Nat → Fin p) (hok : ∀ q ∈ tO1, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK1 tS1 t) : WP isa (seqCW (.block carA) mlW tL1) t (TI E s tK2 tS2) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run1 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL1.flatMap BlkW.blks) tS1 tIds1 t_num1 (by rw [t_obl1]; exact hok), t_sym1])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch2 (E : Nat → Fin p) (hok : ∀ q ∈ tO2, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK2 tS2 t) : WP isa (seqCW (.block carA) mlW tL2) t (TI E s tK3 tS3) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run2 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL2.flatMap BlkW.blks) tS2 tIds2 t_num2 (by rw [t_obl2]; exact hok), t_sym2])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch3 (E : Nat → Fin p) (hok : ∀ q ∈ tO3, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK3 tS3 t) : WP isa (seqCW (.block carA) mlW tL3) t (TI E s tK4 tS4) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run3 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL3.flatMap BlkW.blks) tS3 tIds3 t_num3 (by rw [t_obl3]; exact hok), t_sym3])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch4 (E : Nat → Fin p) (hok : ∀ q ∈ tO4, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK4 tS4 t) : WP isa (seqCW (.block carA) mlW tL4) t (TI E s tK5 tS5) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run4 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL4.flatMap BlkW.blks) tS4 tIds4 t_num4 (by rw [t_obl4]; exact hok), t_sym4])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch5 (E : Nat → Fin p) (hok : ∀ q ∈ tO5, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK5 tS5 t) : WP isa (seqCW (.block carA) mlW tL5) t (TI E s tK6 tS6) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run5 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL5.flatMap BlkW.blks) tS5 tIds5 t_num5 (by rw [t_obl5]; exact hok), t_sym5])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch6 (E : Nat → Fin p) (hok : ∀ q ∈ tO6, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK6 tS6 t) : WP isa (seqCW (.block carA) mlW tL6) t (TI E s tK7 tS7) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run6 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL6.flatMap BlkW.blks) tS6 tIds6 t_num6 (by rw [t_obl6]; exact hok), t_sym6])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch7 (E : Nat → Fin p) (hok : ∀ q ∈ tO7, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK7 tS7 t) : WP isa (seqCW (.block carA) mlW tL7) t (TI E s tK8 tS8) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run7 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL7.flatMap BlkW.blks) tS7 tIds7 t_num7 (by rw [t_obl7]; exact hok), t_sym7])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch8 (E : Nat → Fin p) (hok : ∀ q ∈ tO8, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK8 tS8 t) : WP isa (seqCW (.block carA) mlW tL8) t (TI E s tK9 tS9) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run8 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL8.flatMap BlkW.blks) tS8 tIds8 t_num8 (by rw [t_obl8]; exact hok), t_sym8])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch9 (E : Nat → Fin p) (hok : ∀ q ∈ tO9, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK9 tS9 t) : WP isa (seqCW (.block carA) mlW tL9) t (TI E s tK10 tS10) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run9 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL9.flatMap BlkW.blks) tS9 tIds9 t_num9 (by rw [t_obl9]; exact hok), t_sym9])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch10 (E : Nat → Fin p) (hok : ∀ q ∈ tO10, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK10 tS10 t) : WP isa (seqCW (.block carA) mlW tL10) t (TI E s tK11 tS11) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run10 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL10.flatMap BlkW.blks) tS10 tIds10 t_num10 (by rw [t_obl10]; exact hok), t_sym10])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch11 (E : Nat → Fin p) (hok : ∀ q ∈ tO11, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK11 tS11 t) : WP isa (seqCW (.block carA) mlW tL11) t (TI E s tK12 tS12) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run11 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL11.flatMap BlkW.blks) tS11 tIds11 t_num11 (by rw [t_obl11]; exact hok), t_sym11])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem t_ch12 (E : Nat → Fin p) (hok : ∀ q ∈ tO12, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK12 tS12 t) : WP isa (seqCW (.block carA) mlW tL12) t (TI E s tK13 tS13) := by
  have hx := seqX_sym E (tL12.flatMap BlkW.blks) tS12 tIds12 t_num12 (by rw [t_obl12]; exact hok)
  rw [t_sym12] at hx
  rw [show tL12 = tL12a ++ tL12b from rfl] at hx ⊢
  rw [List.flatMap_append, seqX_append] at hx
  exact seqCW_app _ _ _ _ (List.cons_ne_nil _ _) (WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run12a h.2.1 h.2.2.1
    h.2.2.2 fun _ _ => rfl) fun _ ⟨v, c, k, H⟩ => WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run12b c k H
    fun j _ => by rw [hx]) fun _ ⟨v', c', k', H'⟩ => ⟨h.1.trans (v.trans v'), c', k', H'⟩)

theorem t_ch13 (E : Nat → Fin p) (hok : ∀ q ∈ tO13, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK13 tS13 t) : WP isa (seqCW (.block carA) mlW tL13) t (TI E s tK14 tS14) := by
  have hx := seqX_sym E (tL13.flatMap BlkW.blks) tS13 tIds13 t_num13 (by rw [t_obl13]; exact hok)
  rw [t_sym13] at hx
  rw [show tL13 = tL13a ++ tL13b from rfl] at hx ⊢
  rw [List.flatMap_append, seqX_append] at hx
  exact seqCW_app _ _ _ _ (List.cons_ne_nil _ _) (WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run13a h.2.1 h.2.2.1
    h.2.2.2 fun _ _ => rfl) fun _ ⟨v, c, k, H⟩ => WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run13b c k H
    fun j _ => by rw [hx]) fun _ ⟨v', c', k', H'⟩ => ⟨h.1.trans (v.trans v'), c', k', H'⟩)

theorem t_ch14 (E : Nat → Fin p) (hok : ∀ q ∈ tO14, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK14 tS14 t) : WP isa (seqCW (.block carA) mlW tL14) t (TI E s tK15 tS15) := by
  have hx := seqX_sym E (tL14.flatMap BlkW.blks) tS14 tIds14 t_num14 (by rw [t_obl14]; exact hok)
  rw [t_sym14] at hx
  rw [show tL14 = tL14a ++ tL14b from rfl] at hx ⊢
  rw [List.flatMap_append, seqX_append] at hx
  exact seqCW_app _ _ _ _ (List.cons_ne_nil _ _) (WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run14a h.2.1 h.2.2.1
    h.2.2.2 fun _ _ => rfl) fun _ ⟨v, c, k, H⟩ => WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run14b c k H
    fun j _ => by rw [hx]) fun _ ⟨v', c', k', H'⟩ => ⟨h.1.trans (v.trans v'), c', k', H'⟩)

theorem t_ch15 (E : Nat → Fin p) (hok : ∀ q ∈ tO15, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s tK15 tS15 t) : WP isa (seqCW (.block carA) mlW tL15) t (TI E s tK16 tS16) :=
  WP.mono (run_okW parL_T hX39 (by decide) prodsT t_run15 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (tL15.flatMap BlkW.blks) tS15 tIds15 t_num15 (by rw [t_obl15]; exact hok), t_sym15])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

/-- The table phase's code: from the elements `tK0` holding `I`, the elements `tK16` hold the combinations `tS16` of the
products' atoms. -/
theorem tbl_run {s : State} (hc : Ctx parT s) (hk : KOk kFix s)
    {I : Nat → Fin p} (hH : HoldsW UW 0 11 s tK0 I) :
    WP isa (steps tblSteps).inlineAll s fun t => VsL parT s t ∧ Ctx parT t ∧ KOk kFix t ∧
      HoldsW UW 0 11 t tK16 fun i => evF (envO I tO) (tS16.getD i []) := by
  have hok := envO_ok tO 32 I tO_ok
  rw [t_eq]
  have w0 : TI (envO I tO) s tK0 tS0 s := ⟨VsL.refl _ _, hc, hk, hH.congr fun i hi => by
    have hi' : i < 32 := hi
    rw [show tS0.getD i [] = [⟨i, 1, false⟩] by revert hi'; decide +revert, evF_one, envO_low tO 32 I tO_ok i hi']⟩
  have w1 := t_ch0 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq)))))))))))))))) w0
  have ne1 : tL0 ≠ [] := List.cons_ne_nil _ _
  have ne2 : tL0 ++ tL1 ≠ [] := List.append_ne_nil_of_left_ne_nil ne1 _
  have ne3 : tL0 ++ tL1 ++ tL2 ≠ [] := List.append_ne_nil_of_left_ne_nil ne2 _
  have ne4 : tL0 ++ tL1 ++ tL2 ++ tL3 ≠ [] := List.append_ne_nil_of_left_ne_nil ne3 _
  have ne5 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ≠ [] := List.append_ne_nil_of_left_ne_nil ne4 _
  have ne6 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ≠ [] := List.append_ne_nil_of_left_ne_nil ne5 _
  have ne7 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ≠ [] := List.append_ne_nil_of_left_ne_nil ne6 _
  have ne8 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ≠ [] := List.append_ne_nil_of_left_ne_nil ne7 _
  have ne9 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ≠ [] := List.append_ne_nil_of_left_ne_nil ne8 _
  have ne10 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ≠ [] := List.append_ne_nil_of_left_ne_nil ne9 _
  have ne11 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ≠ [] := List.append_ne_nil_of_left_ne_nil ne10 _
  have ne12 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11 ≠ [] := List.append_ne_nil_of_left_ne_nil ne11 _
  have ne13 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11 ++ tL12 ≠ [] := List.append_ne_nil_of_left_ne_nil ne12 _
  have ne14 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11 ++ tL12 ++ tL13 ≠ [] := List.append_ne_nil_of_left_ne_nil ne13 _
  have ne15 : tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11 ++ tL12 ++ tL13 ++ tL14 ≠ [] := List.append_ne_nil_of_left_ne_nil ne14 _
  have w2 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1)) s (TI (envO I tO) s tK2 tS2) :=
    seqCW_app _ _ _ _ ne1 (WP.mono w1 fun _ h => t_ch1 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))))))))))) h)
  have w3 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2)) s (TI (envO I tO) s tK3 tS3) :=
    seqCW_app _ _ _ _ ne2 (WP.mono w2 fun _ h => t_ch2 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))))))))))) h)
  have w4 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3)) s (TI (envO I tO) s tK4 tS4) :=
    seqCW_app _ _ _ _ ne3 (WP.mono w3 fun _ h => t_ch3 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))))))))) h)
  have w5 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4)) s (TI (envO I tO) s tK5 tS5) :=
    seqCW_app _ _ _ _ ne4 (WP.mono w4 fun _ h => t_ch4 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))))))))) h)
  have w6 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5)) s (TI (envO I tO) s tK6 tS6) :=
    seqCW_app _ _ _ _ ne5 (WP.mono w5 fun _ h => t_ch5 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))))))) h)
  have w7 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6)) s (TI (envO I tO) s tK7 tS7) :=
    seqCW_app _ _ _ _ ne6 (WP.mono w6 fun _ h => t_ch6 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))))))) h)
  have w8 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7)) s (TI (envO I tO) s tK8 tS8) :=
    seqCW_app _ _ _ _ ne7 (WP.mono w7 fun _ h => t_ch7 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))))) h)
  have w9 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8)) s (TI (envO I tO) s tK9 tS9) :=
    seqCW_app _ _ _ _ ne8 (WP.mono w8 fun _ h => t_ch8 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))))) h)
  have w10 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9)) s (TI (envO I tO) s tK10 tS10) :=
    seqCW_app _ _ _ _ ne9 (WP.mono w9 fun _ h => t_ch9 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))) h)
  have w11 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10)) s (TI (envO I tO) s tK11 tS11) :=
    seqCW_app _ _ _ _ ne10 (WP.mono w10 fun _ h => t_ch10 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))) h)
  have w12 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11)) s (TI (envO I tO) s tK12 tS12) :=
    seqCW_app _ _ _ _ ne11 (WP.mono w11 fun _ h => t_ch11 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))) h)
  have w13 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11 ++ tL12)) s (TI (envO I tO) s tK13 tS13) :=
    seqCW_app _ _ _ _ ne12 (WP.mono w12 fun _ h => t_ch12 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))) h)
  have w14 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11 ++ tL12 ++ tL13)) s (TI (envO I tO) s tK14 tS14) :=
    seqCW_app _ _ _ _ ne13 (WP.mono w13 fun _ h => t_ch13 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))) h)
  have w15 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11 ++ tL12 ++ tL13 ++ tL14)) s (TI (envO I tO) s tK15 tS15) :=
    seqCW_app _ _ _ _ ne14 (WP.mono w14 fun _ h => t_ch14 _ (fun q hq => hok q (List.mem_append_left _ (List.mem_append_right _ hq))) h)
  have w16 : WP isa (seqCW (.block carA) mlW (tL0 ++ tL1 ++ tL2 ++ tL3 ++ tL4 ++ tL5 ++ tL6 ++ tL7 ++ tL8 ++ tL9 ++ tL10 ++ tL11 ++ tL12 ++ tL13 ++ tL14 ++ tL15)) s (TI (envO I tO) s tK16 tS16) :=
    seqCW_app _ _ _ _ ne15 (WP.mono w15 fun _ h => t_ch15 _ (fun q hq => hok q (List.mem_append_right _ hq)) h)
  exact w16

/-! ## The table -/

theorem hdW_le {m : Nat} [NeZero m] {U : Nat → Nat} {al n : Nat} {s : State} {a e : EntS} {x : Fin m} (h : HdW U al n s a x)
    (hb : a.b = e.b) (hk : a.k = e.k) (hh : a.hi ≤ e.hi) (hl : a.lo ≤ e.lo) : HdW U al n s e x := by
  obtain ⟨b1, k1, h1, l1⟩ := a
  obtain ⟨b2, k2, h2, l2⟩ := e
  obtain rfl : b1 = b2 := hb
  obtain rfl : k1 = k2 := hk
  have e3 : h1 ≤ h2 := hh
  have e4 : l1 ≤ l2 := hl
  refine ⟨fun j hj => ?_, h.val⟩
  obtain ⟨a1, a2⟩ := h.bd j hj
  have := Int.mul_le_mul_of_nonneg_right e3 (Int.natCast_nonneg (U j))
  have := Int.mul_le_mul_of_nonneg_right e4 (Int.natCast_nonneg (U j))
  dsimp only at a1 a2 ⊢
  exact ⟨by omega, by omega⟩

theorem tab_le : ∀ i < 32, tXq.getD i 0 < tK16.length ∧ tNq.getD i 0 < tK16.length ∧
    (tK16.getD (tXq.getD i 0) .zero).b = (tX i).b ∧ (tK16.getD (tXq.getD i 0) .zero).k = (tX i).k ∧
    (tK16.getD (tXq.getD i 0) .zero).hi ≤ (tX i).hi ∧ (tK16.getD (tXq.getD i 0) .zero).lo ≤ (tX i).lo ∧
    (tK16.getD (tNq.getD i 0) .zero).b = (tN i).b ∧ (tK16.getD (tNq.getD i 0) .zero).k = (tN i).k ∧
    (tK16.getD (tNq.getD i 0) .zero).hi ≤ (tN i).hi ∧ (tK16.getD (tNq.getD i 0) .zero).lo ≤ (tN i).lo := by
  decide +kernel

/-- The phase's elements hold the table the chain reads. -/
theorem tab_of {m : Nat} [NeZero m] {t : State} {y : Nat → Fin m} (h : HoldsW UW 0 11 t tK16 y) :
    Tab t (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) := fun i hi => by
  obtain ⟨a1, a2, b1, k1, h1, l1, b2, k2, h2, l2⟩ := tab_le i hi
  exact ⟨hdW_le (h _ a1) b1 k1 h1 l1, hdW_le (h _ a2) b2 k2 h2 l2⟩

/-! ## The points -/

section Pts

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Fe48.X86_64.P384Chain
open Fin.CommRing
open VG.Proof.Fe48.X86_64.P384C6 (sc_ne)

variable {C : Curve}

private theorem ofNat_litR (c : Nat) : Fin.ofNat C.p c = (c : Fe C) := Fin.ofNat_eq_cast C.p c

/-- The table phase on points: from the plane's seven states (`2^e P` for `e` = 0, 1, 64, …, 320, at their scales),
the constants (biases of value 0, `1/24`), the table's 32 entries are `entM i` times `P` at a common scale `z`, with
`2 P` at `z`, `z` and `z³`. -/
theorem tbl_pts (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    (hn : BB < C.n) (ha : AM3 C) (h4 : (4 : Fe C) ≠ 0) (h144 : (144 : Fe C) ≠ 0) (I : Nat → Fe C) (h28 : I 28 = 0)
    (h29 : I 29 = 0) (h30 : I 30 = 0) (hI : 24 * I 31 = 1)
    (hS0 : ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (I 0) (I 1) (I 2) (I 3) k ∧ zmul 1 P = .affine c.x0 c.y0)
    (hS1 : ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (I 4) (I 5) (I 6) (I 7) k ∧ zmul 2 P = .affine c.x0 c.y0)
    (hS2 : ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (I 8) (I 9) (I 10) (I 11) k ∧ zmul V1 P = .affine c.x0 c.y0)
    (hS3 : ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (I 12) (I 13) (I 14) (I 15) k ∧ zmul V2 P = .affine c.x0 c.y0)
    (hS4 : ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (I 16) (I 17) (I 18) (I 19) k ∧ zmul V3 P = .affine c.x0 c.y0)
    (hS5 : ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (I 20) (I 21) (I 22) (I 23) k ∧ zmul V4 P = .affine c.x0 c.y0)
    (hS6 : ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (I 24) (I 25) (I 26) (I 27) k ∧ zmul V5 P = .affine c.x0 c.y0) :
    ∃ z : Fe C, z ≠ 0 ∧
      (∀ i < 32, Step5r4.TEnt z (evF (envO I tO) (tS16.getD (tXq.getD i 0) [])) (evF (envO I tO) (tS16.getD (tNq.getD i 0) [])) (zmul (entM i) P)) ∧
      Sc z (evF (envO I tO) (tS16.getD qSx [])) (evF (envO I tO) (tS16.getD qSy [])) (zmul 2 P) ∧ evF (envO I tO) (tS16.getD qFsc []) = z ∧ evF (envO I tO) (tS16.getD qFc []) = z * z * z := by
  have hok := envO_ok tO 32 I tO_ok
  have hlow := envO_low tO 32 I tO_ok
  generalize envO I tO = E at hok hlow ⊢
  obtain ⟨F, hF⟩ : ∃ F, RscOk E F := ⟨_, rscOk E⟩
  have b28 : E 28 = 0 := by rw [hlow 28 (by decide)]; exact h28
  have b29 : E 29 = 0 := by rw [hlow 29 (by decide)]; exact h29
  have b30 : E 30 = 0 := by rw [hlow 30 (by decide)]; exact h30
  have hi : 24 * E 31 = 1 := by rw [hlow 31 (by decide)]; exact hI
  obtain ⟨p0_0, p0_1, p0_2, p0_3, p1_0, p1_1, p1_2, p1_3, p2_0, p2_1, p2_2, p2_3, p3_0, p3_1, p3_2, p3_3, p4_0, p4_1, p4_2, p4_3, p5_0, p5_1, p5_2, p5_3, p6_0, p6_1, p6_2, p6_3, p7_0, p7_1, p7_2, p7_3⟩ := tP0 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))))))))))))))))
  obtain ⟨p8_0, p8_1, p8_2, p8_3, p9_0, p9_1, p9_2, p9_3, p10_0, p10_1, p10_2, p10_3, p11_0, p11_1, p11_2, p11_3, p12_0, p12_1, p12_2, p12_3, p13_0, p13_1, p13_2, p13_3, p14_0, p14_1, p14_2, p14_3, p15_0, p15_1, p15_2, p15_3⟩ := tP1 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))))))))))))
  obtain ⟨p16_0, p16_1, p16_2, p16_3, p17_0, p17_1, p17_2, p17_3, p18_0, p18_1, p18_2, p18_3, p19_0, p19_1, p19_2, p19_3, p20_0, p20_1, p20_2, p20_3, p21_0, p21_1, p21_2, p21_3, p22_0, p22_1, p22_2, p22_3, p23_0, p23_1, p23_2, p23_3⟩ := tP2 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))))))))))) b28 b29
  obtain ⟨p24_0, p24_1, p24_2, p24_3, p25_0, p25_1, p25_2, p25_3, p26_0, p26_1, p26_2, p26_3, p27_0, p27_1, p27_2, p27_3, p28_0, p28_1, p28_2, p28_3, p29_0, p29_1, p29_2, p29_3, p30_0, p30_1, p30_2, p30_3, p31_0, p31_1, p31_2, p31_3⟩ := tP3 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))))))))) b28 b29
  obtain ⟨p32_0, p32_1, p32_2, p32_3, p33_0, p33_1, p33_2, p33_3, p34_0, p34_1, p34_2, p34_3, p35_0, p35_1, p35_2, p35_3, p36_0, p36_1, p36_2, p36_3, p37_0, p37_1, p37_2, p37_3, p38_0, p38_1, p38_2, p38_3, p39_0, p39_1, p39_2, p39_3⟩ := tP4 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))))))))
  obtain ⟨p40_0, p40_1, p40_2, p40_3, p41_0, p41_1, p41_2, p41_3, p42_0, p42_1, p42_2, p42_3, p43_0, p43_1, p43_2, p43_3, p44_0, p44_1, p44_2, p44_3, p45_0, p45_1, p45_2, p45_3, p46_0, p46_1, p46_2, p46_3, p47_0, p47_1, p47_2, p47_3⟩ := tP5 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))))))) b28
  obtain ⟨p48_0, p48_1, p48_2, p48_3, p49_0, p49_1, p49_2, p49_3, p50_0, p50_1, p50_2, p50_3, p51_0, p51_1, p51_2, p51_3, p52_0, p52_1, p52_2, p52_3, p53_0, p53_1, p53_2, p53_3, p54_0, p54_1, p54_2, p54_3, p55_0, p55_1, p55_2, p55_3⟩ := tP6 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))))))) b28 b29 b30
  obtain ⟨p56_0, p56_1, p56_2, p56_3, p57_0, p57_1, p57_2, p57_3, p58_0, p58_1, p58_2, p58_3, p59_0, p59_1, p59_2, p59_3, p60_0, p60_1, p60_2, p60_3, p61_0, p61_1, p61_2, p61_3, p62_0, p62_1, p62_2, p62_3, p63_0, p63_1, p63_2, p63_3⟩ := tP7 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))))) b28
  obtain ⟨p64_0, p64_1, p64_2, p64_3, p65_0, p65_1, p65_2, p65_3, p66_0, p66_1, p66_2, p66_3, p67_0, p67_1, p67_2, p67_3, p68_0, p68_1, p68_2, p68_3, p69_0, p69_1, p69_2, p69_3, p70_0, p70_1, p70_2, p70_3, p71_0, p71_1, p71_2, p71_3⟩ := tP8 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))))) b28
  obtain ⟨p72_0, p72_1, p72_2, p72_3, p73_0, p73_1, p73_2, p73_3, p74_0, p74_1, p74_2, p74_3, p75_0, p75_1, p75_2, p75_3, p76_0, p76_1, p76_2, p76_3, p77_0, p77_1, p77_2, p77_3, p78_0, p78_1, p78_2, p78_3, p79_0, p79_1, p79_2, p79_3⟩ := tP9 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))))) b28
  obtain ⟨p80_0, p80_1, p80_2, p80_3, p81_0, p81_1, p81_2, p81_3, p82_0, p82_1, p82_2, p82_3, p83_0, p83_1, p83_2, p83_3, p84_0, p84_1, p84_2, p84_3, p85_0, p85_1, p85_2, p85_3, p86_0, p86_1, p86_2, p86_3, p87_0, p87_1, p87_2, p87_3⟩ := tP10 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))))) b28
  obtain ⟨p88_0, p88_1, p88_2, p88_3, p89_0, p89_1, p89_2, p89_3, p90_0, p90_1, p90_2, p90_3, p91_0, p91_1, p91_2, p91_3, p92_0, p92_1, p92_2, p92_3, p93_0, p93_1, p93_2, p93_3, p94_0, p94_1, p94_2, p94_3, p95_0, p95_1, p95_2, p95_3⟩ := tP11 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))))) b28
  obtain ⟨p96_0, p96_1, p96_2, p96_3, p97_0, p97_1, p97_2, p97_3, p98_0, p98_1, p98_2, p98_3, p99_0, p99_1, p99_2, p99_3, p100_0, p100_1, p100_2, p100_3, p101_0, p101_1, p101_2, p101_3, p102_0, p102_1, p102_2, p102_3, p103_0, p103_1, p103_2, p103_3⟩ := tP12 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))) b28
  obtain ⟨p104_0, p104_1, p104_2, p104_3, p105_0, p105_1, p105_2, p105_3, p106_0, p106_1, p106_2, p106_3, p107_0, p107_1, p107_2, p107_3, p108_0, p108_1, p108_2, p108_3, p109_0, p109_1, p109_2, p109_3, p110_0, p110_1, p110_2, p110_3, p111_0, p111_1, p111_2, p111_3⟩ := tP13 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))) b28
  obtain ⟨p112_0, p112_1, p112_2, p112_3, p113_0, p113_1, p113_2, p113_3, p114_0, p114_1, p114_2, p114_3, p115_0, p115_1, p115_2, p115_3, p116_0, p116_1, p116_2, p116_3, p117_0, p117_1, p117_2, p117_3, p118_0, p118_1, p118_2, p118_3, p119_0, p119_1, p119_2, p119_3⟩ := tP14 E F hF (fun q hq => hok q (List.mem_append_left _ (List.mem_append_right _ hq))) b28
  obtain ⟨p120_0, p120_1, p120_2, p120_3⟩ := tP15 E F hF (fun q hq => hok q (List.mem_append_right _ hq)) b28
  have hp : TPr F := ⟨p0_0, p0_1, p0_2, p0_3, p1_0, p1_1, p1_2, p1_3, p2_0, p2_1, p2_2, p2_3, p3_0, p3_1, p3_2, p3_3, p4_0, p4_1, p4_2, p4_3, p5_0, p5_1, p5_2, p5_3, p6_0, p6_1, p6_2, p6_3, p7_0, p7_1, p7_2, p7_3, p8_0, p8_1, p8_2, p8_3, p9_0, p9_1, p9_2, p9_3, p10_0, p10_1, p10_2, p10_3, p11_0, p11_1, p11_2, p11_3, p12_0, p12_1, p12_2, p12_3, p13_0, p13_1, p13_2, p13_3, p14_0, p14_1, p14_2, p14_3, p15_0, p15_1, p15_2, p15_3, p16_0, p16_1, p16_2, p16_3, p17_0, p17_1, p17_2, p17_3, p18_0, p18_1, p18_2, p18_3, p19_0, p19_1, p19_2, p19_3, p20_0, p20_1, p20_2, p20_3, p21_0, p21_1, p21_2, p21_3, p22_0, p22_1, p22_2, p22_3, p23_0, p23_1, p23_2, p23_3, p24_0, p24_1, p24_2, p24_3, p25_0, p25_1, p25_2, p25_3, p26_0, p26_1, p26_2, p26_3, p27_0, p27_1, p27_2, p27_3, p28_0, p28_1, p28_2, p28_3, p29_0, p29_1, p29_2, p29_3, p30_0, p30_1, p30_2, p30_3, p31_0, p31_1, p31_2, p31_3, p32_0, p32_1, p32_2, p32_3, p33_0, p33_1, p33_2, p33_3, p34_0, p34_1, p34_2, p34_3, p35_0, p35_1, p35_2, p35_3, p36_0, p36_1, p36_2, p36_3, p37_0, p37_1, p37_2, p37_3, p38_0, p38_1, p38_2, p38_3, p39_0, p39_1, p39_2, p39_3, p40_0, p40_1, p40_2, p40_3, p41_0, p41_1, p41_2, p41_3, p42_0, p42_1, p42_2, p42_3, p43_0, p43_1, p43_2, p43_3, p44_0, p44_1, p44_2, p44_3, p45_0, p45_1, p45_2, p45_3, p46_0, p46_1, p46_2, p46_3, p47_0, p47_1, p47_2, p47_3, p48_0, p48_1, p48_2, p48_3, p49_0, p49_1, p49_2, p49_3, p50_0, p50_1, p50_2, p50_3, p51_0, p51_1, p51_2, p51_3, p52_0, p52_1, p52_2, p52_3, p53_0, p53_1, p53_2, p53_3, p54_0, p54_1, p54_2, p54_3, p55_0, p55_1, p55_2, p55_3, p56_0, p56_1, p56_2, p56_3, p57_0, p57_1, p57_2, p57_3, p58_0, p58_1, p58_2, p58_3, p59_0, p59_1, p59_2, p59_3, p60_0, p60_1, p60_2, p60_3, p61_0, p61_1, p61_2, p61_3, p62_0, p62_1, p62_2, p62_3, p63_0, p63_1, p63_2, p63_3, p64_0, p64_1, p64_2, p64_3, p65_0, p65_1, p65_2, p65_3, p66_0, p66_1, p66_2, p66_3, p67_0, p67_1, p67_2, p67_3, p68_0, p68_1, p68_2, p68_3, p69_0, p69_1, p69_2, p69_3, p70_0, p70_1, p70_2, p70_3, p71_0, p71_1, p71_2, p71_3, p72_0, p72_1, p72_2, p72_3, p73_0, p73_1, p73_2, p73_3, p74_0, p74_1, p74_2, p74_3, p75_0, p75_1, p75_2, p75_3, p76_0, p76_1, p76_2, p76_3, p77_0, p77_1, p77_2, p77_3, p78_0, p78_1, p78_2, p78_3, p79_0, p79_1, p79_2, p79_3, p80_0, p80_1, p80_2, p80_3, p81_0, p81_1, p81_2, p81_3, p82_0, p82_1, p82_2, p82_3, p83_0, p83_1, p83_2, p83_3, p84_0, p84_1, p84_2, p84_3, p85_0, p85_1, p85_2, p85_3, p86_0, p86_1, p86_2, p86_3, p87_0, p87_1, p87_2, p87_3, p88_0, p88_1, p88_2, p88_3, p89_0, p89_1, p89_2, p89_3, p90_0, p90_1, p90_2, p90_3, p91_0, p91_1, p91_2, p91_3, p92_0, p92_1, p92_2, p92_3, p93_0, p93_1, p93_2, p93_3, p94_0, p94_1, p94_2, p94_3, p95_0, p95_1, p95_2, p95_3, p96_0, p96_1, p96_2, p96_3, p97_0, p97_1, p97_2, p97_3, p98_0, p98_1, p98_2, p98_3, p99_0, p99_1, p99_2, p99_3, p100_0, p100_1, p100_2, p100_3, p101_0, p101_1, p101_2, p101_3, p102_0, p102_1, p102_2, p102_3, p103_0, p103_1, p103_2, p103_3, p104_0, p104_1, p104_2, p104_3, p105_0, p105_1, p105_2, p105_3, p106_0, p106_1, p106_2, p106_3, p107_0, p107_1, p107_2, p107_3, p108_0, p108_1, p108_2, p108_3, p109_0, p109_1, p109_2, p109_3, p110_0, p110_1, p110_2, p110_3, p111_0, p111_1, p111_2, p111_3, p112_0, p112_1, p112_2, p112_3, p113_0, p113_1, p113_2, p113_3, p114_0, p114_1, p114_2, p114_3, p115_0, p115_1, p115_2, p115_3, p116_0, p116_1, p116_2, p116_3, p117_0, p117_1, p117_2, p117_3, p118_0, p118_1, p118_2, p118_3, p119_0, p119_1, p119_2, p119_3, p120_0, p120_1, p120_2, p120_3⟩
  obtain ⟨c0, k0, hc0, hpl0, hz0⟩ := hS0
  rw [← hlow 0 (by decide), ← hlow 1 (by decide), ← hlow 2 (by decide), ← hlow 3 (by decide)] at hpl0
  obtain ⟨c1, k1, hc1, hpl1, hz1⟩ := hS1
  rw [← hlow 4 (by decide), ← hlow 5 (by decide), ← hlow 6 (by decide), ← hlow 7 (by decide)] at hpl1
  obtain ⟨c2, k2, hc2, hpl2, hz2⟩ := hS2
  rw [← hlow 8 (by decide), ← hlow 9 (by decide), ← hlow 10 (by decide), ← hlow 11 (by decide)] at hpl2
  obtain ⟨c3, k3, hc3, hpl3, hz3⟩ := hS3
  rw [← hlow 12 (by decide), ← hlow 13 (by decide), ← hlow 14 (by decide), ← hlow 15 (by decide)] at hpl3
  obtain ⟨c4, k4, hc4, hpl4, hz4⟩ := hS4
  rw [← hlow 16 (by decide), ← hlow 17 (by decide), ← hlow 18 (by decide), ← hlow 19 (by decide)] at hpl4
  obtain ⟨c5, k5, hc5, hpl5, hz5⟩ := hS5
  rw [← hlow 20 (by decide), ← hlow 21 (by decide), ← hlow 22 (by decide), ← hlow 23 (by decide)] at hpl5
  obtain ⟨c6, k6, hc6, hpl6, hz6⟩ := hS6
  rw [← hlow 24 (by decide), ← hlow 25 (by decide), ← hlow 26 (by decide), ← hlow 27 (by decide)] at hpl6
  obtain ⟨-, -, -, -, sC0_0, sC0_1, sC0_2, sC0_3, sC1_0, sC1_1, sC1_2, -⟩ := tC hC F hp ha h4 h144 (by simp (disch := decide) only [hF.f1]; exact hi) c0 k0 hc0 (by simp (disch := decide) only [hF.f1]; exact hpl0) hz0 c1 k1 hc1 (by simp (disch := decide) only [hF.f1]; exact hpl1) hz1 c2 k2 hc2 (by simp (disch := decide) only [hF.f1]; exact hpl2) hz2 c3 k3 hc3 (by simp (disch := decide) only [hF.f1]; exact hpl3) hz3 c4 k4 hc4 (by simp (disch := decide) only [hF.f1]; exact hpl4) hz4 c5 k5 hc5 (by simp (disch := decide) only [hF.f1]; exact hpl5) hz5 c6 k6 hc6 (by simp (disch := decide) only [hF.f1]; exact hpl6) hz6
  obtain ⟨-, -, -, -, t1p_0, t1m_0, t1o_0, t1p_1, t1m_1, t1o_1, -, -, t1o_2, -, -, -⟩ := t1 hC hO hP hP0 hn F hp sC1_1 sC1_0 sC0_2 sC0_1 sC0_3 sC0_0 sC1_2
  obtain ⟨-, -, -, -, t2p_0, t2m_0, t2o_0, t2p_1, t2m_1, -, t2p_2, t2m_2, -, t2p_3, t2m_3, -⟩ := t2 hC hO hP hP0 hn F hp t1p_0 t1o_0 t1m_0 t1p_1 t1o_1 t1m_1 t1o_2
  obtain ⟨hQt3, ct31, ct32, ct33, xt300, xt301, xt302, xt303, xt310, xt311, xt312, xt313, xt320, xt321, xt322, xt323, xt330, xt331, xt332, xt333, hct300, hct301, hct302, hct303, hct310, hct311, hct312, hct313, hct320, hct321, hct322, hct323, hct330, hct331, hct332, hct333⟩ := t3c hC hO hP hP0 hn F hp t2p_0 t2m_0 t2p_1 t2m_1 t2p_2 t2m_2 t2p_3 t2m_3
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := t3e0 hC hP F hp t2p_0 t2p_2 t2m_2 t2p_3 t2m_3 hQt3 ct31 ct32 ct33 xt300 xt301 xt302 xt303 hct300 hct301 hct302 hct303
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := t3e1 hC hP F hp t2m_0 t2p_2 t2m_2 t2p_3 t2m_3 hQt3 ct31 ct32 ct33 xt310 xt311 xt312 xt313 hct310 hct311 hct312 hct313
  obtain ⟨e16, e17, e18, e19, e20, e21, e22, e23⟩ := t3e2 hC hP F hp t2p_1 t2p_2 t2m_2 t2p_3 t2m_3 hQt3 ct31 ct32 ct33 xt320 xt321 xt322 xt323 hct320 hct321 hct322 hct323
  obtain ⟨e24, e25, e26, e27, e28, e29, e30, e31⟩ := t3e3 hC hP F hp t2m_1 t2p_2 t2m_2 t2p_3 t2m_3 hQt3 ct31 ct32 ct33 xt330 xt331 xt332 xt333 hct330 hct331 hct332 hct333
  obtain ⟨hSF, hFsc, hFc⟩ := tF hC F hp t2o_0 hQt3
  simp (disch := decide) only [hF.f1] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 hSF hFsc hFc
  have yx0 : evF E (tS16.getD (tXq.getD 0 0) []) = E 424 - E 392 - E 388 := by
    rw [show tS16.getD (tXq.getD 0 0) [] = [⟨424, 1, false⟩, ⟨392, 1, true⟩, ⟨388, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn0 : evF E (tS16.getD (tNq.getD 0 0) []) = 2 * E 428 - 2 * E 404 := by
    rw [show tS16.getD (tNq.getD 0 0) [] = [⟨428, 2, false⟩, ⟨404, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx1 : evF E (tS16.getD (tXq.getD 1 0) []) = E 425 - E 392 - E 389 := by
    rw [show tS16.getD (tXq.getD 1 0) [] = [⟨425, 1, false⟩, ⟨392, 1, true⟩, ⟨389, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn1 : evF E (tS16.getD (tNq.getD 1 0) []) = 2 * E 429 - 2 * E 404 := by
    rw [show tS16.getD (tNq.getD 1 0) [] = [⟨429, 2, false⟩, ⟨404, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx2 : evF E (tS16.getD (tXq.getD 2 0) []) = E 426 - E 392 - E 390 := by
    rw [show tS16.getD (tXq.getD 2 0) [] = [⟨426, 1, false⟩, ⟨392, 1, true⟩, ⟨390, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn2 : evF E (tS16.getD (tNq.getD 2 0) []) = 2 * E 430 - 2 * E 404 := by
    rw [show tS16.getD (tNq.getD 2 0) [] = [⟨430, 2, false⟩, ⟨404, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx3 : evF E (tS16.getD (tXq.getD 3 0) []) = E 427 - E 392 - E 391 := by
    rw [show tS16.getD (tXq.getD 3 0) [] = [⟨427, 1, false⟩, ⟨392, 1, true⟩, ⟨391, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn3 : evF E (tS16.getD (tNq.getD 3 0) []) = 2 * E 431 - 2 * E 404 := by
    rw [show tS16.getD (tNq.getD 3 0) [] = [⟨431, 2, false⟩, ⟨404, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx4 : evF E (tS16.getD (tXq.getD 4 0) []) = E 436 - E 392 - E 388 := by
    rw [show tS16.getD (tXq.getD 4 0) [] = [⟨436, 1, false⟩, ⟨392, 1, true⟩, ⟨388, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn4 : evF E (tS16.getD (tNq.getD 4 0) []) = 2 * E 440 - 2 * E 404 := by
    rw [show tS16.getD (tNq.getD 4 0) [] = [⟨440, 2, false⟩, ⟨404, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx5 : evF E (tS16.getD (tXq.getD 5 0) []) = E 437 - E 392 - E 389 := by
    rw [show tS16.getD (tXq.getD 5 0) [] = [⟨437, 1, false⟩, ⟨392, 1, true⟩, ⟨389, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn5 : evF E (tS16.getD (tNq.getD 5 0) []) = 2 * E 441 - 2 * E 404 := by
    rw [show tS16.getD (tNq.getD 5 0) [] = [⟨441, 2, false⟩, ⟨404, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx6 : evF E (tS16.getD (tXq.getD 6 0) []) = E 438 - E 392 - E 390 := by
    rw [show tS16.getD (tXq.getD 6 0) [] = [⟨438, 1, false⟩, ⟨392, 1, true⟩, ⟨390, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn6 : evF E (tS16.getD (tNq.getD 6 0) []) = 2 * E 442 - 2 * E 404 := by
    rw [show tS16.getD (tNq.getD 6 0) [] = [⟨442, 2, false⟩, ⟨404, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx7 : evF E (tS16.getD (tXq.getD 7 0) []) = E 439 - E 392 - E 391 := by
    rw [show tS16.getD (tXq.getD 7 0) [] = [⟨439, 1, false⟩, ⟨392, 1, true⟩, ⟨391, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn7 : evF E (tS16.getD (tNq.getD 7 0) []) = 2 * E 443 - 2 * E 404 := by
    rw [show tS16.getD (tNq.getD 7 0) [] = [⟨443, 2, false⟩, ⟨404, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx8 : evF E (tS16.getD (tXq.getD 8 0) []) = E 448 - E 393 - E 388 := by
    rw [show tS16.getD (tXq.getD 8 0) [] = [⟨448, 1, false⟩, ⟨393, 1, true⟩, ⟨388, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn8 : evF E (tS16.getD (tNq.getD 8 0) []) = 2 * E 452 - 2 * E 405 := by
    rw [show tS16.getD (tNq.getD 8 0) [] = [⟨452, 2, false⟩, ⟨405, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx9 : evF E (tS16.getD (tXq.getD 9 0) []) = E 449 - E 393 - E 389 := by
    rw [show tS16.getD (tXq.getD 9 0) [] = [⟨449, 1, false⟩, ⟨393, 1, true⟩, ⟨389, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn9 : evF E (tS16.getD (tNq.getD 9 0) []) = 2 * E 453 - 2 * E 405 := by
    rw [show tS16.getD (tNq.getD 9 0) [] = [⟨453, 2, false⟩, ⟨405, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx10 : evF E (tS16.getD (tXq.getD 10 0) []) = E 450 - E 393 - E 390 := by
    rw [show tS16.getD (tXq.getD 10 0) [] = [⟨450, 1, false⟩, ⟨393, 1, true⟩, ⟨390, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn10 : evF E (tS16.getD (tNq.getD 10 0) []) = 2 * E 454 - 2 * E 405 := by
    rw [show tS16.getD (tNq.getD 10 0) [] = [⟨454, 2, false⟩, ⟨405, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx11 : evF E (tS16.getD (tXq.getD 11 0) []) = E 451 - E 393 - E 391 := by
    rw [show tS16.getD (tXq.getD 11 0) [] = [⟨451, 1, false⟩, ⟨393, 1, true⟩, ⟨391, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn11 : evF E (tS16.getD (tNq.getD 11 0) []) = 2 * E 455 - 2 * E 405 := by
    rw [show tS16.getD (tNq.getD 11 0) [] = [⟨455, 2, false⟩, ⟨405, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx12 : evF E (tS16.getD (tXq.getD 12 0) []) = E 460 - E 393 - E 388 := by
    rw [show tS16.getD (tXq.getD 12 0) [] = [⟨460, 1, false⟩, ⟨393, 1, true⟩, ⟨388, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn12 : evF E (tS16.getD (tNq.getD 12 0) []) = 2 * E 464 - 2 * E 405 := by
    rw [show tS16.getD (tNq.getD 12 0) [] = [⟨464, 2, false⟩, ⟨405, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx13 : evF E (tS16.getD (tXq.getD 13 0) []) = E 461 - E 393 - E 389 := by
    rw [show tS16.getD (tXq.getD 13 0) [] = [⟨461, 1, false⟩, ⟨393, 1, true⟩, ⟨389, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn13 : evF E (tS16.getD (tNq.getD 13 0) []) = 2 * E 465 - 2 * E 405 := by
    rw [show tS16.getD (tNq.getD 13 0) [] = [⟨465, 2, false⟩, ⟨405, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx14 : evF E (tS16.getD (tXq.getD 14 0) []) = E 462 - E 393 - E 390 := by
    rw [show tS16.getD (tXq.getD 14 0) [] = [⟨462, 1, false⟩, ⟨393, 1, true⟩, ⟨390, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn14 : evF E (tS16.getD (tNq.getD 14 0) []) = 2 * E 466 - 2 * E 405 := by
    rw [show tS16.getD (tNq.getD 14 0) [] = [⟨466, 2, false⟩, ⟨405, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx15 : evF E (tS16.getD (tXq.getD 15 0) []) = E 463 - E 393 - E 391 := by
    rw [show tS16.getD (tXq.getD 15 0) [] = [⟨463, 1, false⟩, ⟨393, 1, true⟩, ⟨391, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn15 : evF E (tS16.getD (tNq.getD 15 0) []) = 2 * E 467 - 2 * E 405 := by
    rw [show tS16.getD (tNq.getD 15 0) [] = [⟨467, 2, false⟩, ⟨405, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx16 : evF E (tS16.getD (tXq.getD 16 0) []) = E 472 - E 394 - E 388 := by
    rw [show tS16.getD (tXq.getD 16 0) [] = [⟨472, 1, false⟩, ⟨394, 1, true⟩, ⟨388, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn16 : evF E (tS16.getD (tNq.getD 16 0) []) = 2 * E 476 - 2 * E 406 := by
    rw [show tS16.getD (tNq.getD 16 0) [] = [⟨476, 2, false⟩, ⟨406, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx17 : evF E (tS16.getD (tXq.getD 17 0) []) = E 473 - E 394 - E 389 := by
    rw [show tS16.getD (tXq.getD 17 0) [] = [⟨473, 1, false⟩, ⟨394, 1, true⟩, ⟨389, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn17 : evF E (tS16.getD (tNq.getD 17 0) []) = 2 * E 477 - 2 * E 406 := by
    rw [show tS16.getD (tNq.getD 17 0) [] = [⟨477, 2, false⟩, ⟨406, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx18 : evF E (tS16.getD (tXq.getD 18 0) []) = E 474 - E 394 - E 390 := by
    rw [show tS16.getD (tXq.getD 18 0) [] = [⟨474, 1, false⟩, ⟨394, 1, true⟩, ⟨390, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn18 : evF E (tS16.getD (tNq.getD 18 0) []) = 2 * E 478 - 2 * E 406 := by
    rw [show tS16.getD (tNq.getD 18 0) [] = [⟨478, 2, false⟩, ⟨406, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx19 : evF E (tS16.getD (tXq.getD 19 0) []) = E 475 - E 394 - E 391 := by
    rw [show tS16.getD (tXq.getD 19 0) [] = [⟨475, 1, false⟩, ⟨394, 1, true⟩, ⟨391, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn19 : evF E (tS16.getD (tNq.getD 19 0) []) = 2 * E 479 - 2 * E 406 := by
    rw [show tS16.getD (tNq.getD 19 0) [] = [⟨479, 2, false⟩, ⟨406, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx20 : evF E (tS16.getD (tXq.getD 20 0) []) = E 484 - E 394 - E 388 := by
    rw [show tS16.getD (tXq.getD 20 0) [] = [⟨484, 1, false⟩, ⟨394, 1, true⟩, ⟨388, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn20 : evF E (tS16.getD (tNq.getD 20 0) []) = 2 * E 488 - 2 * E 406 := by
    rw [show tS16.getD (tNq.getD 20 0) [] = [⟨488, 2, false⟩, ⟨406, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx21 : evF E (tS16.getD (tXq.getD 21 0) []) = E 485 - E 394 - E 389 := by
    rw [show tS16.getD (tXq.getD 21 0) [] = [⟨485, 1, false⟩, ⟨394, 1, true⟩, ⟨389, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn21 : evF E (tS16.getD (tNq.getD 21 0) []) = 2 * E 489 - 2 * E 406 := by
    rw [show tS16.getD (tNq.getD 21 0) [] = [⟨489, 2, false⟩, ⟨406, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx22 : evF E (tS16.getD (tXq.getD 22 0) []) = E 486 - E 394 - E 390 := by
    rw [show tS16.getD (tXq.getD 22 0) [] = [⟨486, 1, false⟩, ⟨394, 1, true⟩, ⟨390, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn22 : evF E (tS16.getD (tNq.getD 22 0) []) = 2 * E 490 - 2 * E 406 := by
    rw [show tS16.getD (tNq.getD 22 0) [] = [⟨490, 2, false⟩, ⟨406, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx23 : evF E (tS16.getD (tXq.getD 23 0) []) = E 487 - E 394 - E 391 := by
    rw [show tS16.getD (tXq.getD 23 0) [] = [⟨487, 1, false⟩, ⟨394, 1, true⟩, ⟨391, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn23 : evF E (tS16.getD (tNq.getD 23 0) []) = 2 * E 491 - 2 * E 406 := by
    rw [show tS16.getD (tNq.getD 23 0) [] = [⟨491, 2, false⟩, ⟨406, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx24 : evF E (tS16.getD (tXq.getD 24 0) []) = E 496 - E 395 - E 388 := by
    rw [show tS16.getD (tXq.getD 24 0) [] = [⟨496, 1, false⟩, ⟨395, 1, true⟩, ⟨388, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn24 : evF E (tS16.getD (tNq.getD 24 0) []) = 2 * E 500 - 2 * E 407 := by
    rw [show tS16.getD (tNq.getD 24 0) [] = [⟨500, 2, false⟩, ⟨407, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx25 : evF E (tS16.getD (tXq.getD 25 0) []) = E 497 - E 395 - E 389 := by
    rw [show tS16.getD (tXq.getD 25 0) [] = [⟨497, 1, false⟩, ⟨395, 1, true⟩, ⟨389, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn25 : evF E (tS16.getD (tNq.getD 25 0) []) = 2 * E 501 - 2 * E 407 := by
    rw [show tS16.getD (tNq.getD 25 0) [] = [⟨501, 2, false⟩, ⟨407, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx26 : evF E (tS16.getD (tXq.getD 26 0) []) = E 498 - E 395 - E 390 := by
    rw [show tS16.getD (tXq.getD 26 0) [] = [⟨498, 1, false⟩, ⟨395, 1, true⟩, ⟨390, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn26 : evF E (tS16.getD (tNq.getD 26 0) []) = 2 * E 502 - 2 * E 407 := by
    rw [show tS16.getD (tNq.getD 26 0) [] = [⟨502, 2, false⟩, ⟨407, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx27 : evF E (tS16.getD (tXq.getD 27 0) []) = E 499 - E 395 - E 391 := by
    rw [show tS16.getD (tXq.getD 27 0) [] = [⟨499, 1, false⟩, ⟨395, 1, true⟩, ⟨391, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn27 : evF E (tS16.getD (tNq.getD 27 0) []) = 2 * E 503 - 2 * E 407 := by
    rw [show tS16.getD (tNq.getD 27 0) [] = [⟨503, 2, false⟩, ⟨407, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx28 : evF E (tS16.getD (tXq.getD 28 0) []) = E 508 - E 395 - E 388 := by
    rw [show tS16.getD (tXq.getD 28 0) [] = [⟨508, 1, false⟩, ⟨395, 1, true⟩, ⟨388, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn28 : evF E (tS16.getD (tNq.getD 28 0) []) = 2 * E 512 - 2 * E 407 := by
    rw [show tS16.getD (tNq.getD 28 0) [] = [⟨512, 2, false⟩, ⟨407, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx29 : evF E (tS16.getD (tXq.getD 29 0) []) = E 509 - E 395 - E 389 := by
    rw [show tS16.getD (tXq.getD 29 0) [] = [⟨509, 1, false⟩, ⟨395, 1, true⟩, ⟨389, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn29 : evF E (tS16.getD (tNq.getD 29 0) []) = 2 * E 513 - 2 * E 407 := by
    rw [show tS16.getD (tNq.getD 29 0) [] = [⟨513, 2, false⟩, ⟨407, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx30 : evF E (tS16.getD (tXq.getD 30 0) []) = E 510 - E 395 - E 390 := by
    rw [show tS16.getD (tXq.getD 30 0) [] = [⟨510, 1, false⟩, ⟨395, 1, true⟩, ⟨390, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn30 : evF E (tS16.getD (tNq.getD 30 0) []) = 2 * E 514 - 2 * E 407 := by
    rw [show tS16.getD (tNq.getD 30 0) [] = [⟨514, 2, false⟩, ⟨407, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yx31 : evF E (tS16.getD (tXq.getD 31 0) []) = E 511 - E 395 - E 391 := by
    rw [show tS16.getD (tXq.getD 31 0) [] = [⟨511, 1, false⟩, ⟨395, 1, true⟩, ⟨391, 1, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have yn31 : evF E (tS16.getD (tNq.getD 31 0) []) = 2 * E 515 - 2 * E 407 := by
    rw [show tS16.getD (tNq.getD 31 0) [] = [⟨515, 2, false⟩, ⟨407, 2, true⟩, ⟨28, 3, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, Bool.cond_true, ofNat_litR, b28]
    ring
  have ysx : evF E (tS16.getD qSx []) = E 396 := by
    rw [show tS16.getD qSx [] = [⟨396, 1, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, ofNat_litR]
    ring
  have ysy : evF E (tS16.getD qSy []) = E 400 := by
    rw [show tS16.getD qSy [] = [⟨400, 1, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, ofNat_litR]
    ring
  have yfs : evF E (tS16.getD qFsc []) = E 408 := by
    rw [show tS16.getD qFsc [] = [⟨408, 1, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, ofNat_litR]
    ring
  have yfc : evF E (tS16.getD qFc []) = E 416 := by
    rw [show tS16.getD qFc [] = [⟨416, 1, false⟩] by decide +kernel]
    simp only [evF, Bool.cond_false, ofNat_litR]
    ring
  have hall : ∀ i < 32, Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (evF E (tS16.getD (tXq.getD i 0) [])) (evF E (tS16.getD (tNq.getD i 0) [])) (zmul (entM i) P) := by
    intro i hi'
    match i, hi' with
    | 0, _ => rw [yx0, yn0]; exact e0
    | 1, _ => rw [yx1, yn1]; exact e1
    | 2, _ => rw [yx2, yn2]; exact e2
    | 3, _ => rw [yx3, yn3]; exact e3
    | 4, _ => rw [yx4, yn4]; exact e4
    | 5, _ => rw [yx5, yn5]; exact e5
    | 6, _ => rw [yx6, yn6]; exact e6
    | 7, _ => rw [yx7, yn7]; exact e7
    | 8, _ => rw [yx8, yn8]; exact e8
    | 9, _ => rw [yx9, yn9]; exact e9
    | 10, _ => rw [yx10, yn10]; exact e10
    | 11, _ => rw [yx11, yn11]; exact e11
    | 12, _ => rw [yx12, yn12]; exact e12
    | 13, _ => rw [yx13, yn13]; exact e13
    | 14, _ => rw [yx14, yn14]; exact e14
    | 15, _ => rw [yx15, yn15]; exact e15
    | 16, _ => rw [yx16, yn16]; exact e16
    | 17, _ => rw [yx17, yn17]; exact e17
    | 18, _ => rw [yx18, yn18]; exact e18
    | 19, _ => rw [yx19, yn19]; exact e19
    | 20, _ => rw [yx20, yn20]; exact e20
    | 21, _ => rw [yx21, yn21]; exact e21
    | 22, _ => rw [yx22, yn22]; exact e22
    | 23, _ => rw [yx23, yn23]; exact e23
    | 24, _ => rw [yx24, yn24]; exact e24
    | 25, _ => rw [yx25, yn25]; exact e25
    | 26, _ => rw [yx26, yn26]; exact e26
    | 27, _ => rw [yx27, yn27]; exact e27
    | 28, _ => rw [yx28, yn28]; exact e28
    | 29, _ => rw [yx29, yn29]; exact e29
    | 30, _ => rw [yx30, yn30]; exact e30
    | 31, _ => rw [yx31, yn31]; exact e31
    | n + 32, h => exact absurd h (by omega)
  exact ⟨_, sc_ne hSF, hall, by rw [ysx, ysy]; exact hSF, by rw [yfs]; exact hFsc, by rw [yfc]; exact hFc⟩

end Pts

end VG.Proof.Fe48.X86_64.P521C6
