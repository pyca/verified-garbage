module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52W9.VecRun
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Pass
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# The P-521 IFMA inversion on x86-64: a pass

`Inv52`'s pass with the update of eleven limbs in place: its pieces in the first group's odd
items, no lanes moved back in the second. From the words a pass starts from (`PIn`, `PassPre`),
it ends where the next pass starts (`pass_ok`), the next pass's words `PIn.next11`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52W9

open VG VG.X86_64
open VG.Impl.Weierstrass.X86_64.Inv52 hiding FRAME MV SAV STG X code dl finish pass seed side1 side2 start updLimb
  updStart w xr
open VG.Impl.Weierstrass.X86_64.Inv52W9 (xr updStart updLimb side1 side2 pass MV)
open VG.Proof.Weierstrass.X86_64.Inv52 (UIn PIn FrameOk sl sl_quad Sc1 sc1 sc1_eq sc1_ok Chain step_ok RotOk RotIn
  C1 PRegs notP not7 SlK1 VFr GKeep rest Sc2 sc2 sc2_ok Sc2Out SlK handover_ok group_ok group_snd rot1 rot2 rot3
  handover_rot rotOk2 rotIn2 rotOkI notB notH quad_cases Bd boundary_ok Cnt dec_ok keepsK3 LSlots pregs_rdi area
  qv_of_vy PSlots VOut fiW)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Divstep52 (Regs Word)

/-! ## Moving the invariants -/

theorem Base.of {U : UIn} {s s' : State} (h : Base U s) (hv : ∀ r, s'.vy r = s.vy r)
    (hk1 : s'.kreg .k1 = s.kreg .k1) (hk2 : s'.kreg .k2 = s.kreg .k2)
    (hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256) :
    Base U s' := by
  intro k hk4
  obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bx⟩ := h k hk4
  simp only [qv_of_vy hv, hk1, hk2]
  refine ⟨bM, bZ, bMi, bD, bB, bk1, bk2, by rw [hm ND (by decide) (by decide)]; exact bnd,
    by rw [hm NC (by decide) (by decide)]; exact bnc, fun j hj => ?_⟩
  rw [hm _ (by simp only [MV]; omega) (by simp only [MV]; omega)]; exact bx j hj

theorem Prog.of {U : UIn} {i : Nat} {s s' : State} (h : Prog U i s) (hv : ∀ r, s'.vy r = s.vy r)
    (hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256) :
    Prog U i s' := by
  intro k hk4
  obtain ⟨p0, p1, p2, p3, p4⟩ := h k hk4
  simp only [qv_of_vy hv]
  refine ⟨p0, p1, p2, p3, fun j hj h3 => ?_⟩
  rw [hm _ (by simp only [X0]; omega) (by simp only [X0]; omega)]; exact p4 j hj h3

/-! ## The pieces of the update -/

/-- Piece `q` of the update, as `side1` has it. -/
def vpiece (q : Nat) : List Instr :=
  ((updStart ++ updLimb 0) :: (List.range 10).map fun j => updLimb (j + 1)).getD q []

theorem piece_ok (U : UIn) {q : Nat} (hq : q < 11) {s : State} (hF : FrameOk s) (hB : Base U s)
    (hP : Prog U q s) :
    WP isa (.block (vpiece q)) s fun s' => Base U s' ∧ Prog U (q + 1) s' ∧ VOut s s' := by
  rcases q with _ | j
  · exact start_piece U hF hB hP
  by_cases h10 : j + 1 = 10
  · rw [h10] at hP ⊢; exact top_piece U hF hB hP
  · have e : vpiece (j + 1) = updLimb (j + 1) := by
      rw [vpiece, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_range (by omega : j < 10)]
      rfl
    rw [e]
    have hj10 : j + 1 < 10 := by omega
    exact limb_piece U hj10 hF hB hP fun k hk =>
      let h := hP k hk
      let a := h.2.1 (by omega)
      let b := h.2.2.1 (by omega) (by omega)
      ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2⟩

theorem side1_get (j : Nat) (h : j < side1.length) :
    side1[j] = (if j % 2 = 1 ∧ j / 2 < 11 then vpiece (j / 2) else []) ++ sc1.getD j [] := by
  simp only [side1, List.getElem_map, List.getElem_range, sc1_eq, vpiece]

/-! ## The first group -/

/-- How many pieces of the update the first `j` side items hold. -/
def vc (j : Nat) : Nat := min 11 (j / 2)

/-- The first group's side work after `j` items. -/
def S1 (U : UIn) (f g0 fh gh : BitVec 64) (sp : Addr) (m0 : Mem) (j : Nat) (s : State) : Prop :=
  Sc1 f g0 fh gh sp (min j 8) s ∧ Base U s ∧ Prog U (vc j) s ∧ SlK1 sp m0 s

theorem step1_ok (U : UIn) (f g0 fh gh : BitVec 64) (sp : Addr) (m0 : Mem) (s0 : State) (w : Regs Word) (a : Nat)
    (r : Rot) (j : Nat) (s : State) (hS : S1 U f g0 fh gh sp m0 j s) (hC : C1 s0 w a r s) :
    WP isa (.block r.step.1) s fun s' => S1 U f g0 fh gh sp m0 j s' ∧ C1 s0 w (a + 1) r.step.2 s' := by
  refine (step_ok hC.1).mono fun s' ⟨hc, hr, hg⟩ => ?_
  simp only [rest, Prod.mk.injEq] at hr
  obtain ⟨xm, yh, -, yH, -, -, kr, me, rd, wr, -, -⟩ := hr
  have hV : VFr s s' := ⟨xm, yh, yH, kr, rd, wr⟩
  have keep : ∀ y, y ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8] → y ≠ .r9 → s'.gpr y = s.gpr y := by
    intro y hy h9
    refine hg y fun hm => ?_
    rcases List.mem_cons.mp hm with e | e
    · exact h9 e
    · exact hy (hC.2.1 y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))
  have gsp := keep .rdi (by decide) (by decide)
  obtain ⟨hSc, hB, hP, hK⟩ := hS
  have hF : FrameOk s' := by unfold FrameOk; rw [wr, gsp]; exact hSc.1
  have hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256 :=
    fun _ _ _ => by rw [me, gsp]
  exact ⟨⟨hSc.of hF gsp (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
      (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide)) fun _ _ _ => by rw [me],
    hB.of hV.vy (by rw [kr]) (by rw [kr]) hm, hP.of hV.vy hm, fun o n a b c d => by rw [me]; exact hK o n a b c d⟩,
    hc, hC.2.1.step hC.1.1,
    fun y hy => (keep y (notP hy).1 (notP hy).2.1).trans (hC.2.2 y hy)⟩

theorem side1_ok (U : UIn) (f g0 fh gh : BitVec 64) (sp : Addr) (m0 : Mem) (s0 : State) (w : Regs Word)
    (j a : Nat) (r : Rot) (s : State) (h : j < side1.length) (hS : S1 U f g0 fh gh sp m0 j s)
    (hC : C1 s0 w a r s) :
    WP isa (.block side1[j]) s fun s' => S1 U f g0 fh gh sp m0 (j + 1) s' ∧ C1 s0 w a r s' := by
  rw [side1_get j h, WP.block_append_iff]
  obtain ⟨hSc, hB, hP, hK⟩ := hS
  -- the piece of the update
  have hv : WP isa (.block (if j % 2 = 1 ∧ j / 2 < 11 then vpiece (j / 2) else [])) s fun s1 =>
      Sc1 f g0 fh gh sp (min j 8) s1 ∧ Base U s1 ∧ Prog U (vc (j + 1)) s1 ∧ SlK1 sp m0 s1 ∧
        C1 s0 w a r s1 := by
    by_cases hc : j % 2 = 1 ∧ j / 2 < 11
    · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
      have e1 : vc j = j / 2 := by simp only [vc]; omega
      have e2 : vc (j + 1) = j / 2 + 1 := by simp only [vc]; omega
      rw [e1] at hP
      rw [e2]
      refine (piece_ok U hc.2 hSc.1 hB hP).mono fun s1 ⟨b, p, g, _, _, w1, m⟩ => ⟨?_, b, p, ?_, ?_⟩
      · have gsp : s1.gpr .rdi = s.gpr .rdi := by rw [g]
        have hsp : s.gpr .rdi = sp := hSc.2.1
        refine hSc.of (by unfold FrameOk; rw [w1, gsp]; exact hSc.1) gsp (by rw [g]) (by rw [g]) (by rw [g])
          (by rw [g]) fun o h1 h2 => ?_
        have := m o 64 (by decide) (by simp only [GAM128] at h2; omega)
          (Or.inl (by simp only [GAM128, X0] at h2 ⊢; omega))
        rwa [gsp, hsp] at this
      · intro o n a1 a2 a3 a4
        have gsp : s1.gpr .rdi = s.gpr .rdi := by rw [g]
        have hsp : s.gpr .rdi = sp := hSc.2.1
        have := m o n a1 a2 a4
        rw [gsp, hsp] at this
        rw [this]; exact hK o n a1 a2 a3 a4
      · exact ⟨hC.1.of (by rw [g]) (by rw [g]) (by rw [g]) (by rw [g]), hC.2.1,
          fun y hy => by rw [g]; exact hC.2.2 y hy⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
      have e : vc (j + 1) = vc j := by simp only [vc]; omega
      rw [e]
      exact WP.block_nil ⟨hSc, hB, hP, hK, hC⟩
  refine hv.mono fun s1 ⟨hSc1, hB1, hP1, hK1, hC1⟩ => ?_
  -- the scalar item
  by_cases hj : j < 8
  · rw [Nat.min_eq_left (Nat.le_of_lt hj)] at hSc1
    refine (sc1_ok hj hSc1).mono fun s2 ⟨sc, hV, hg, hsl⟩ => ?_
    have gsp : s2.gpr .rdi = s1.gpr .rdi := hg _ (by decide)
    have hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s2.mem (s2.gpr .rdi) o 256 = sl s1.mem (s1.gpr .rdi) o 256 :=
      fun o h1 h2 => by
        rw [gsp]; exact hsl o 256 (by decide) (by omega) (Or.inr (by simp only [GAM128]; omega))
    have hr := hC1.2.1
    have nB := not7 (hr _ (List.mem_cons_self ..))
    have nc := not7 (hr _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have k : ∀ y, y ≠ .r13 → y ≠ .r14 → y ≠ .r15 → s2.gpr y = s1.gpr y := fun y a b c =>
      hg y (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a, b, c⟩)
    have hsp1 : s1.gpr .rdi = sp := hSc1.2.1
    refine ⟨⟨by rw [Nat.min_eq_left (by omega : j + 1 ≤ 8)]; exact sc,
      hB1.of hV.vy (by rw [hV.2.2.2.1]) (by rw [hV.2.2.2.1]) hm,
      hP1.of hV.vy hm, fun o n a1 a2 a3 a4 => by
        rw [← hsp1, hsl o n a1 (by omega) a3, hsp1]; exact hK1 o n a1 a2 a3 a4⟩,
      hC1.1.of (k _ (by decide) (by decide) (by decide)) (k _ (by decide) (by decide) (by decide))
        (k _ nB.2.2.2.1 nB.2.2.2.2.1 nB.2.2.2.2.2.1) (k _ nc.2.2.2.1 nc.2.2.2.2.1 nc.2.2.2.2.2.1), hr,
      fun y hy => (k y (notP hy).2.2.2.2.1 (notP hy).2.2.2.2.2.1 (notP hy).2.2.2.2.2.2).trans (hC1.2.2 y hy)⟩
  · have e : sc1.getD j [] = [] := by
      have hl8 : sc1.length ≤ j := by
        simp only [sc1, List.length_cons, List.length_nil]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl8]
      rfl
    rw [e]
    have e2 : min (j + 1) 8 = min j 8 := by omega
    exact WP.block_nil ⟨⟨by rw [e2]; exact hSc1, hB1, hP1, hK1⟩, hC1⟩

theorem group1_rot : (group 26 26 Rot.init side1).2 = rot1 := by rw [group_snd]; rfl

/-- The first group: 26 steps from `w`, the update from `U`, `f_0⁻¹` and `γ`. -/
theorem group1_ok (U : UIn) (f g0 fh gh : BitVec 64) (w : Regs Word) {s : State}
    (hSc : Sc1 f g0 fh gh (s.gpr .rdi) 0 s) (hB : Base U s) (hP : Prog U 0 s) (hC : Chain w 0 Rot.init s) :
    WP isa (.block (group 26 26 Rot.init side1).1) s fun s' =>
      Sc1 f g0 fh gh (s.gpr .rdi) 8 s' ∧ Base U s' ∧ Prog U 11 s' ∧
        Chain w 26 (group 26 26 Rot.init side1).2 s' ∧ RotIn (group 26 26 Rot.init side1).2 ∧
        GKeep PRegs s s' ∧ SlK1 (s.gpr .rdi) s.mem s' := by
  have hRI : RotIn Rot.init := by
    intro x hx
    simp only [Rot.init, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have := group_ok side1 (S1 U f g0 fh gh (s.gpr .rdi) s.mem) (C1 s w)
    (fun a r j t hS hC => step1_ok U f g0 fh gh _ _ s w a r j t hS hC)
    (fun j a r t h hS hC => side1_ok U f g0 fh gh _ _ s w j a r t h hS hC)
    26 26 Rot.init 0 0 s (Nat.zero_le _) ⟨hSc, hB, hP, fun _ _ _ _ _ _ => rfl⟩ ⟨hC, hRI, fun _ _ => rfl⟩
  rw [List.drop_zero] at this
  exact this.mono fun s' ⟨⟨a, b, c, g⟩, d, e, f⟩ => ⟨a, b, c, d, e, f, g⟩

/-! ## The second group -/

theorem side2_eq : side2 = sc2 ++ List.replicate 14 [] := rfl

theorem side2_get (j : Nat) (h : j < side2.length) :
    side2[j] = if j < 11 then sc2.getD j [] else [] := by
  have l1 : sc2.length = 11 := rfl
  simp only [side2_eq]
  split_ifs with h1
  · rw [List.getElem_append_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem_append_right (by omega), List.getElem_replicate]

/-- The second group's side work after `j` items, from memory `m0`. -/
def S2 (U : UIn) (f g0 fi A B v1 r1 : BitVec 64) (sp : Addr) (m0 : Mem) (j : Nat) (s : State) : Prop :=
  Sc2 f g0 fi A B v1 r1 sp (min j 11) s ∧ Prog U 11 s ∧ Base U s ∧ SlK FIB (R1 + 8) sp m0 s

theorem step2_ok (U : UIn) (f g0 fi A B v1 r1 : BitVec 64) (sp : Addr) (m0 : Mem) (s0 : State) (w : Regs Word)
    (a : Nat) (r : Rot) (j : Nat) (s : State) (hS : S2 U f g0 fi A B v1 r1 sp m0 j s) (hC : C1 s0 w a r s) :
    WP isa (.block r.step.1) s fun s' => S2 U f g0 fi A B v1 r1 sp m0 j s' ∧ C1 s0 w (a + 1) r.step.2 s' := by
  refine (step_ok hC.1).mono fun s' ⟨hc, hr, hg⟩ => ?_
  simp only [rest, Prod.mk.injEq] at hr
  obtain ⟨xm, yh, -, yH, -, -, kr, me, rd, wr, -, -⟩ := hr
  have hV : VFr s s' := ⟨xm, yh, yH, kr, rd, wr⟩
  have keep : ∀ y, y ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8] → y ≠ .r9 → s'.gpr y = s.gpr y := by
    intro y hy h9
    refine hg y fun hm => ?_
    rcases List.mem_cons.mp hm with e | e
    · exact h9 e
    · exact hy (hC.2.1 y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))
  have gsp := keep .rdi (by decide) (by decide)
  obtain ⟨hSc, hP, hB, hK⟩ := hS
  have hF : FrameOk s' := by unfold FrameOk; rw [wr, gsp]; exact hSc.1
  have hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256 :=
    fun _ _ _ => by rw [me, gsp]
  obtain ⟨-, hsp, h15, hg0, hfi, ha, hb, hi⟩ := hSc
  refine ⟨⟨⟨hF, gsp.trans hsp, by rw [keep .r15 (by decide) (by decide)]; exact h15, by rw [me]; exact hg0,
    by rw [me]; exact hfi, by rw [me]; exact ha, by rw [me]; exact hb, ?_⟩, hP.of hV.vy hm,
    hB.of hV.vy (by rw [kr]) (by rw [kr]) hm,
    fun o n h1 h2 h3 => by rw [me]; exact hK o n h1 h2 h3⟩, hc, hC.2.1.step hC.1.1,
    fun y hy => (keep y (notP hy).1 (notP hy).2.1).trans (hC.2.2 y hy)⟩
  rw [keep .r12 (by decide) (by decide), keep .r13 (by decide) (by decide), keep .r14 (by decide) (by decide), me]
  exact hi

theorem side2_ok (U : UIn) (f g0 fi A B v1 r1 : BitVec 64) (sp : Addr) (m0 : Mem) (s0 : State) (w : Regs Word)
    (j a : Nat) (r : Rot) (s : State) (h : j < side2.length) (hS : S2 U f g0 fi A B v1 r1 sp m0 j s)
    (hC : C1 s0 w a r s) :
    WP isa (.block side2[j]) s fun s' => S2 U f g0 fi A B v1 r1 sp m0 (j + 1) s' ∧ C1 s0 w a r s' := by
  rw [side2_get j h]
  obtain ⟨hSc, hP, hB, hK⟩ := hS
  split_ifs with h1
  · rw [Nat.min_eq_left (Nat.le_of_lt h1)] at hSc
    have hsp : s.gpr .rdi = sp := hSc.2.1
    refine (sc2_ok h1 hSc).mono fun s2 ⟨sc, hV, hg, hsl⟩ => ?_
    have gsp : s2.gpr .rdi = s.gpr .rdi := hg _ (by decide)
    have hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s2.mem (s2.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256 :=
      fun o h1 h2 => by
        rw [gsp]; exact hsl o 256 (by decide) (by omega) (Or.inr (by simp only [R1]; omega))
    have hr := hC.2.1
    have nB := not7 (hr _ (List.mem_cons_self ..))
    have nc := not7 (hr _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have k : ∀ y, y ≠ .r12 → y ≠ .r13 → y ≠ .r14 → s2.gpr y = s.gpr y := fun y a b c =>
      hg y (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a, b, c⟩)
    refine ⟨⟨by rw [Nat.min_eq_left (by omega : j + 1 ≤ 11)]; exact sc, hP.of hV.vy hm,
      hB.of hV.vy (by rw [hV.2.2.2.1]) (by rw [hV.2.2.2.1]) hm, ?_⟩,
      hC.1.of (k _ (by decide) (by decide) (by decide)) (k _ (by decide) (by decide) (by decide))
        (k _ nB.2.2.1 nB.2.2.2.1 nB.2.2.2.2.1) (k _ nc.2.2.1 nc.2.2.2.1 nc.2.2.2.2.1), hr,
        fun y hy => (k y (notP hy).2.2.2.1 (notP hy).2.2.2.2.1 (notP hy).2.2.2.2.2.1).trans (hC.2.2 y hy)⟩
    intro o n a1 a2 a3
    rw [← hsp, hsl o n a1 a2 a3, hsp]; exact hK o n a1 a2 a3
  · have e2 : min (j + 1) 11 = min j 11 := by omega
    exact WP.block_nil ⟨⟨by rw [e2]; exact hSc, hP, hB, hK⟩, hC⟩

theorem group2_rot : (group 25 25 rot2 side2).2 = rot3 := by rw [group_snd]; rfl

/-- The second group: 25 steps from `w` and its side work. -/
theorem group2_ok (U : UIn) (f g0 fi A B v1 r1 : BitVec 64) (w : Regs Word) {s : State}
    (hSc : Sc2 f g0 fi A B v1 r1 (s.gpr .rdi) 0 s) (hP : Prog U 11 s) (hB : Base U s) (hC : Chain w 0 rot2 s)
    (hR : RotIn rot2) :
    WP isa (.block (group 25 25 rot2 side2).1) s fun s' =>
      Sc2 f g0 fi A B v1 r1 (s.gpr .rdi) 11 s' ∧ Prog U 11 s' ∧ Base U s' ∧
        SlK FIB (R1 + 8) (s.gpr .rdi) s.mem s' ∧ Chain w 25 rot3 s' ∧ RotIn rot3 ∧ GKeep PRegs s s' := by
  have := group_ok side2 (S2 U f g0 fi A B v1 r1 (s.gpr .rdi) s.mem) (C1 s w)
    (fun a r j t hS hC => step2_ok U f g0 fi A B v1 r1 _ _ s w a r j t hS hC)
    (fun j a r t h hS hC => side2_ok U f g0 fi A B v1 r1 _ _ s w j a r t h hS hC)
    25 25 rot2 0 0 s (Nat.zero_le _) ⟨hSc, hP, hB, fun _ _ _ _ _ => rfl⟩ ⟨hC, hR, fun _ _ => rfl⟩
  rw [List.drop_zero, group2_rot] at this
  exact this.mono fun s' ⟨⟨a, b, c, d⟩, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩

/-! ## A pass -/

/-- Where a pass starts. -/
def PassPre (P : PIn) (s : State) : Prop :=
  Sc1 P.f P.g0 P.fh P.gh (s.gpr .rdi) 0 s ∧ Base P.U s ∧ Prog P.U 0 s ∧ Chain P.w 0 Rot.init s ∧
    sl s.mem (s.gpr .rdi) K60 64 = (1 : BitVec 64) <<< (60 : Nat)

theorem pass_eq : pass = (group 26 26 Rot.init side1).1 ++ (handover rot1).1 ++ (group 25 25 rot2 side2).1 ++
    boundary rot3 := by
  have e1 : group 26 26 Rot.init side1 = ((group 26 26 Rot.init side1).1, rot1) := Prod.ext rfl group1_rot
  have e2 : handover rot1 = ((handover rot1).1, rot2) := Prod.ext rfl handover_rot
  have e3 : group 25 25 rot2 side2 = ((group 25 25 rot2 side2).1, rot3) := Prod.ext rfl group2_rot
  unfold pass
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  rw [e3]

theorem dump_quad {U : UIn} {s : State} (hP : Prog U 11 s) {j k : Nat} (hj : j < 3) (hk : k < 4) :
    sl s.mem (s.gpr .rdi) (X0 + 32 * j + 8 * k) 64 = U.outW j k := by
  rw [← sl_quad _ _ _ hk, outW_low hj]; exact (hP k hk).2.2.2.2 j (by omega) hj

/-- A pass, from where it starts to where the next starts. -/
theorem pass_ok (P : PIn) {s : State} (h : PassPre P s) :
    WP isa (.block pass) s fun s' => PassPre P.next11 s' ∧ GKeep PRegs s s' ∧ PSlots s s' := by
  obtain ⟨hSc, hB, hP0, hC, h11⟩ := h
  rw [pass_eq, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine (group1_ok P.U P.f P.g0 P.fh P.gh P.w hSc hB hP0 hC).mono fun s1 ⟨c1, b1, p1, ch1, _, k1, m1⟩ => ?_
  rw [group1_rot] at ch1
  obtain ⟨hF1, sp1, -, g01, -, -, fi1, gm64, gm128⟩ := c1
  have e1 : (⟨s1.gpr .r9, s1.gpr .r11, s1.gpr .rdx⟩ : Regs Word) = P.w1 := ch1.2.2
  have a1 : s1.gpr .r9 = P.w1.a := congrArg Regs.a e1
  have bp1 : s1.gpr .r11 = P.w1.g := congrArg Regs.g e1
  have dx1 : s1.gpr .rdx = P.w1.c := congrArg Regs.c e1
  have h11' : sl s1.mem (s1.gpr .rdi) K60 64 = (1 : BitVec 64) <<< (60 : Nat) := by
    rw [sp1, m1 _ _ (by decide) (by decide) (by decide) (by decide)]; exact h11
  refine (handover_ok hF1 h11').mono fun s2 hh => ?_
  obtain ⟨h13, h14, h9, h15, hcx, -, hk2, hv2, hF2, ao, bo, g0b, sf2⟩ := hh
  have rsp2 : s2.gpr .rdi = s1.gpr .rdi := hk2 .rdi (by decide)
  have q9 : s2.gpr .r9 = P.a2 := by rw [h9, a1, sp1, gm64]; rfl
  have q15 : s2.gpr .r15 = P.a2 >>> 6 := by rw [h15, a1, sp1, gm64]; rfl
  have qcx : s2.gpr .rcx = P.b2 ||| (1 : BitVec 64) <<< (60 : Nat) := by rw [hcx, bp1, sp1, gm128]; rfl
  have q13 : s2.gpr .r13 = P.v1 := by rw [h13, a1]; rfl
  have q14 : s2.gpr .r14 = P.r1 := by rw [h14, bp1]; rfl
  have sl2 : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ G0B ∨ BOLD + 8 ≤ o) →
      sl s2.mem (s2.gpr .rdi) o n = sl s1.mem (s1.gpr .rdi) o n := by
    intro o n a b c; rw [rsp2]; exact sf2 o n a b c
  have hm2 : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s2.mem (s2.gpr .rdi) o 256 = sl s1.mem (s1.gpr .rdi) o 256 :=
    fun o a b => sl2 o 256 (by decide) (by omega) (Or.inr (by simp only [BOLD]; omega))
  have sc2 : Sc2 (P.a2 >>> 6) P.g0 (fiW P.f) P.w1.a P.w1.g P.v1 P.r1 (s2.gpr .rdi) 0 s2 :=
    ⟨hF2, rfl, q15, by rw [sl2 _ _ (by decide) (by decide) (by decide), sp1]; exact g01,
      by rw [sl2 _ _ (by decide) (by decide) (by decide), sp1]; exact fi1,
      by rw [rsp2, ao, a1], by rw [rsp2, bo, bp1], q13, q14⟩
  have ch2 : Chain P.w2 0 rot2 s2 := by
    refine ⟨rotOk2, by rw [hk2 .r10 (by decide)]; exact ch1.2.1, ?_⟩
    show (⟨s2.gpr .r9, s2.gpr .rcx, s2.gpr .rdx⟩ : Regs Word) = P.w2
    rw [q9, qcx, hk2 .rdx (by decide), dx1]; rfl
  have kv2 : s2.kreg = s1.kreg := hv2.2.2.2.1
  refine (group2_ok P.U (P.a2 >>> 6) P.g0 (fiW P.f) P.w1.a P.w1.g P.v1 P.r1 P.w2 sc2 (p1.of hv2.vy hm2)
    (b1.of hv2.vy (by rw [kv2]) (by rw [kv2]) hm2) ch2 rotIn2).mono fun s3 ⟨c3, p3, b3, sk3, ch3, _, k3⟩ => ?_
  have rsp3 : s3.gpr .rdi = s2.gpr .rdi := k3 .rdi (by decide)
  have e3 : (⟨s3.gpr .r9, s3.gpr .rbx, s3.gpr .r8⟩ : Regs Word) = P.w3 := ch3.2.2
  obtain ⟨hF3, -, -, -, -, -, -, hv1, hr1, hu1, hq1, hfib⟩ := c3
  have sk3' : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ FIB ∨ R1 + 8 ≤ o) →
      sl s3.mem (s3.gpr .rdi) o n = sl s2.mem (s2.gpr .rdi) o n := by
    intro o n a b c; rw [rsp3]; exact sk3 o n a b c
  have bd0 : Bd P.I (s3.gpr .rdi) 0 s3 := by
    refine ⟨hF3, rfl, by rw [sk3' _ _ (by decide) (by decide) (by decide), sl2 _ _ (by decide) (by decide) (by decide)]; exact h11', congrArg Regs.c e3,
      ?_, by rw [rsp3]; exact hfib, by rw [rsp3]; exact hu1, by rw [rsp3]; exact hq1, by rw [rsp3]; exact hv1,
      by rw [rsp3]; exact hr1, dump_quad p3 (j := 0) (k := 0) (by decide) (by decide),
      dump_quad p3 (j := 0) (k := 1) (by decide) (by decide), dump_quad p3 (j := 1) (k := 0) (by decide) (by decide),
      dump_quad p3 (j := 1) (k := 1) (by decide) (by decide), dump_quad p3 (j := 2) (k := 0) (by decide) (by decide),
      dump_quad p3 (j := 2) (k := 1) (by decide) (by decide), congrArg Regs.a e3, congrArg Regs.g e3⟩
    rw [sk3' _ _ (by decide) (by decide) (by decide), rsp2, g0b, bp1, sp1, gm128]; rfl
  refine (boundary_ok bd0).mono fun s4 ⟨bd, bo⟩ => ?_
  obtain ⟨hF4, hsp4, h114, -, -, -, -, -, -, -, -, -, -, -, -, -, n9, n12, nbx, nbp, n10, nfh, ng0, ngh, nnd,
    nk1, nk2⟩ := bd
  have qv4 : ∀ r k, qv s4 r k = qv s3 r k := fun r k => by
    show VG.X86_64.qword256 (s4.vy r) k = VG.X86_64.qword256 (s3.vy r) k
    rw [bo.vy r]
  have sl4 : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ CSAVE ∨ GH + 8 ≤ o) →
      (o + n / 8 ≤ ND ∨ NC + 32 ≤ o) → sl s4.mem (s4.gpr .rdi) o n = sl s3.mem (s3.gpr .rdi) o n := by
    intro o n a b c d; rw [hsp4]; exact bo.2.2.2.2.2.2.2 o n a b c d
  refine ⟨⟨⟨hF4, rfl, n12, by rw [hsp4]; exact ng0, by rw [hsp4]; exact nfh, by rw [hsp4]; exact ngh, trivial⟩,
    fun k hk => ?_, fun k hk => ?_, ⟨rotOkI, n10, ?_⟩, by rw [hsp4]; exact h114⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨bM, bZ, bMi, bD, bB, -, -, -, -, bm⟩ := b3 k hk
    refine ⟨by rw [qv4]; exact bM, by rw [qv4]; exact bZ, by rw [qv4]; exact bMi, by rw [qv4]; exact bD,
      by rw [qv4]; exact bB, by rw [nk1]; rfl, by rw [nk2]; rfl, ?_, ?_, fun j hj => ?_⟩
    · unfold qword256
      rw [sl_quad _ _ _ hk, hsp4]
      rcases quad_cases hk with rfl | rfl | rfl | rfl
      · exact nnd.1
      · exact nnd.2.1
      · exact nnd.2.2.1
      · exact nnd.2.2.2.1
    · unfold qword256
      rw [sl_quad _ _ _ hk, hsp4]
      rcases quad_cases hk with rfl | rfl | rfl | rfl
      · exact nnd.2.2.2.2.1
      · exact nnd.2.2.2.2.2.1
      · exact nnd.2.2.2.2.2.2.1
      · exact nnd.2.2.2.2.2.2.2
    · rw [sl4 _ _ (by decide) (by simp only [MV]; omega) (Or.inr (by simp only [MV, GH]; omega))
        (Or.inr (by simp only [MV, NC]; omega))]
      exact bm j hj
  · refine ⟨fun j _ hj => ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    rw [qv4]; exact (p3 k hk).2.2.2.1 j hj
  · show (⟨s4.gpr .r9, s4.gpr .rbx, s4.gpr .r11⟩ : Regs Word) = _
    rw [n9, nbx, nbp]; rfl
  · rw [bo.2.2.2.2.2.2.1 y (notB y hy), k3 y hy, hk2 y (notH y hy), k1 y hy]
  · intro o n a b c
    have sp4 : s4.gpr .rdi = s.gpr .rdi := by rw [hsp4, rsp3, rsp2, sp1]
    simp only [CSAVE, BIASC, ND, VG.Impl.Weierstrass.X86_64.Inv52.MV] at c
    conv_lhs => rw [← sp4]
    set_option linter.unusedSimpArgs false in
    rw [sl4 o n a (by omega) (by simp only [CSAVE, GH]; omega) (by simp only [ND, NC, VG.Impl.Weierstrass.X86_64.Inv52.MV]; omega),
      sk3' o n a (by omega) (by simp only [FIB, R1]; omega), sl2 o n a (by omega) (by simp only [G0B, BOLD]; omega),
      sp1]
    exact m1 o n a b (by simp only [FI, GAM128]; omega) (by simp only [X0]; omega)

/-! ## The loop of passes -/

theorem PassPre.ofF {P : PIn} {s s' : State} (h : PassPre P s) (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r)
    (hv : ∀ r, s'.vy r = s.vy r)
    (hk : s'.kreg = s.kreg) (hF : FrameOk s')
    (hm : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ CNT ∨ CSAVE ≤ o) →
      sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) : PassPre P s' := by
  obtain ⟨hSc, hB, hP, hC, h11⟩ := h
  have hsp : s.gpr .rdi = s'.gpr .rdi := (hg .rdi (by decide)).symm
  have hm' : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256 :=
    fun o a b => by rw [← hsp]; exact hm o 256 (by decide) (by omega) (Or.inr (by simp only [CSAVE]; omega))
  refine ⟨?_, hB.of hv (by rw [hk]) (by rw [hk]) hm', hP.of hv hm',
    hC.of (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide)),
    by rw [← hsp, hm _ _ (by decide) (by decide) (Or.inl (by decide))]; exact h11⟩
  rw [← hsp]
  exact hSc.of hF (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide))
    (hg _ (by decide)) (hg _ (by decide)) fun o a b => by
      rw [← hSc.2.1]
      exact hm o 64 (by decide) (by simp only [GAM128] at b; omega) (Or.inr (by simp only [G0, CSAVE] at a ⊢; omega))

theorem PassPre.ofK {P : PIn} {s s' : State} (h : PassPre P s) (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r)
    (hv : ∀ r, s'.vy r = s.vy r) (hk1 : s'.kreg .k1 = s.kreg .k1) (hk2 : s'.kreg .k2 = s.kreg .k2)
    (hw : s'.wr = s.wr) (hm : s'.mem = s.mem) : PassPre P s' := by
  obtain ⟨hSc, hB, hP, hC, h11⟩ := h
  have hsp : s.gpr .rdi = s'.gpr .rdi := (hg .rdi (by decide)).symm
  have hF : FrameOk s' := by unfold FrameOk; rw [hw, hg .rdi (by decide)]; exact hSc.1
  have hm' : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256 :=
    fun _ _ _ => by rw [hm, ← hsp]
  refine ⟨?_, hB.of hv hk1 hk2 hm', hP.of hv hm', hC.of (hg _ (by decide)) (hg _ (by decide))
      (hg _ (by decide)) (hg _ (by decide)), by rw [hm, ← hsp]; exact h11⟩
  rw [← hsp]
  exact hSc.of hF (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide))
    (hg _ (by decide)) (hg _ (by decide)) fun o _ _ => by rw [hm]

theorem pass_keepsK3 : pass.all keepsK3 = true := by lit_decide

/-- The loop: `n0` passes, the counter from `n0` down. -/
theorem loop_ok (P0 : PIn) {n0 : Nat} (h1 : 1 ≤ n0) (h2 : n0 < 2 ^ 16) {s : State} (h : PassPre P0 s)
    (hc : Cnt s n0) :
    WP isa (.loop (.block (pass ++ cntDec)) .ne) s fun s' =>
      PassPre (Nat.repeat PIn.next11 n0 P0) s' ∧ GKeep PRegs s s' ∧ LSlots s s' := by
  refine WP.loop (M := isa) (fun m (t : State) => 1 ≤ m ∧ m ≤ n0 ∧
    PassPre (Nat.repeat PIn.next11 (n0 - m) P0) t ∧ Cnt t m ∧ GKeep PRegs s t ∧ LSlots s t) ?_ n0 s
    ⟨h1, Nat.le_refl _, by rw [Nat.sub_self]; exact h, hc, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  intro m t ⟨m1, m2, hP, hcnt, hk, hl⟩
  rw [WP.block_append_iff]
  refine (VG.Proof.Weierstrass.X86_64.Inv52.WP.k3Keep pass_keepsK3 (pass_ok _ hP)).mono
    fun t1 ⟨⟨hP1, k1, sl1⟩, x1⟩ => ?_
  have c1 : Cnt t1 m := by unfold Cnt; rw [x1]; exact hcnt
  refine (dec_ok m1 (by omega) c1).mono fun t2 ⟨g2, v2, k12, k22, w2, me2, e2, c2⟩ => ?_
  have hP2 : PassPre (PIn.next11 (Nat.repeat PIn.next11 (n0 - m) P0)) t2 := hP1.ofK g2 v2 k12 k22 w2 me2
  have k2 : GKeep PRegs s t2 := fun y hy => by
    rw [g2 y (fun e => hy (e ▸ by decide)), k1 y hy, hk y hy]
  have sp2 : t.gpr .rdi = s.gpr .rdi := hk .rdi pregs_rdi
  have l2 : LSlots s t2 := fun o n a b c => by
    rw [me2, ← sp2, sl1 o n a b (by simp only [CSAVE] at c ⊢; omega), sp2]
    exact hl o n a b c
  have e : PIn.next11 (Nat.repeat PIn.next11 (n0 - m) P0) = Nat.repeat PIn.next11 (n0 - (m - 1)) P0 := by
    rw [show n0 - (m - 1) = (n0 - m) + 1 by omega]; rfl
  rw [e] at hP2
  by_cases hm : m = 1
  · subst hm
    left
    refine ⟨by rw [e2]; rfl, by rw [show n0 = n0 - (1 - 1) by omega]; exact hP2, k2, l2⟩
  · right
    exact ⟨by rw [e2]; simp [hm], m - 1, by omega, by omega, by omega, hP2, c2, k2, l2⟩

/-- The passes, which write only the working area of the pass. -/
theorem loop_frame (P0 : PIn) {n0 : Nat} (h1 : 1 ≤ n0) (h2 : n0 < 2 ^ 16) {s : State} (h : PassPre P0 s)
    (hc : Cnt s n0) :
    WP isa (.loop (.block (pass ++ cntDec)) .ne) s fun s' =>
      PassPre (Nat.repeat PIn.next11 n0 P0) s' ∧ GKeep PRegs s s' ∧ LSlots s s' ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ Frame [area s] s.mem s'.mem := by
  have hF : FrameOk s := h.1.1
  have hF' : FrameOk (s.withRegions (s.rd ++ s.wr) [area s]) :=
    ⟨area s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl],
      by simp only [area, VG.Impl.Weierstrass.X86_64.Inv52.FRAME]; omega⟩
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area s])
    (loop_ok P0 h1 h2 (h.ofF (fun _ _ => rfl) (fun _ => rfl) rfl hF' fun _ _ _ _ _ => rfl) hc)
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf ⟨hP, hk, hl⟩ => ⟨?_, hk, hl, hr, hw, hf⟩
  have e : s'.gpr .rdi = s.gpr .rdi := hk .rdi pregs_rdi
  have hw' : s'.wr = s.wr := hw
  exact hP.ofF (fun _ _ => rfl) (fun _ => rfl) rfl (by unfold FrameOk; rw [hw', e]; exact hF)
    fun _ _ _ _ _ => rfl

end VG.Proof.Weierstrass.X86_64.Inv52W9
