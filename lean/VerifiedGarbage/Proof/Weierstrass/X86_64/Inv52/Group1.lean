module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Side1
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.VecRun
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Group
import VerifiedGarbage.Proof.Framework.Block

/-!
# The P-384 IFMA inversion on x86-64: the first group

The first group's 26 steps with its side work (the update, `f_0⁻¹`, `γ`)
spread among them (`group1_ok`): the steps keep the side work's registers
and frame slots, and each side item keeps the steps' registers.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Divstep52 (Regs Word)

/-! ## Moving the invariants -/

theorem qv_of_vy {s s' : State} (hv : ∀ r, s'.vy r = s.vy r) (r : VReg) (k : Nat) : qv s' r k = qv s r k := by
  simp only [qv, hv]

theorem Base.of {U : UIn} {s s' : State} (h : Base U s) (hv : ∀ r, s'.vy r = s.vy r) (hk : s'.kreg = s.kreg)
    (hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256) :
    Base U s' := by
  intro k hk4
  obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bx⟩ := h k hk4
  simp only [qv_of_vy hv, hk]
  refine ⟨bM, bZ, bMi, bD, bB, bk1, bk2, by rw [hm ND (by decide) (by decide)]; exact bnd,
    by rw [hm NC (by decide) (by decide)]; exact bnc, fun j hj => ⟨(bx j hj).1, ?_⟩⟩
  rw [hm _ (by simp only [MV]; omega) (by simp only [MV]; omega)]; exact (bx j hj).2

theorem Prog.of {U : UIn} {i : Nat} {s s' : State} (h : Prog U i s) (hv : ∀ r, s'.vy r = s.vy r)
    (hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256) :
    Prog U i s' := by
  intro k hk4
  obtain ⟨p1, p2, p3, p4⟩ := h k hk4
  simp only [qv_of_vy hv]
  refine ⟨p1, p2, p3, fun j hj h3 => ?_⟩
  rw [hm _ (by simp only [X0]; omega) (by simp only [X0]; omega)]; exact p4 j hj h3

theorem Sc1.of {f g0 fh gh : BitVec 64} {sp : Addr} {i : Nat} {s s' : State} (h : Sc1 f g0 fh gh sp i s)
    (hF : FrameOk s') (hsp : s'.gpr .rdi = s.gpr .rdi) (g12 : s'.gpr .r12 = s.gpr .r12)
    (g13 : s'.gpr .r13 = s.gpr .r13) (g14 : s'.gpr .r14 = s.gpr .r14) (g15 : s'.gpr .r15 = s.gpr .r15)
    (hm : ∀ o, G0 ≤ o → o ≤ GAM128 → sl s'.mem sp o 64 = sl s.mem sp o 64) : Sc1 f g0 fh gh sp i s' := by
  unfold Sc1 at h ⊢
  obtain ⟨-, hsp0, h12, hg0, hfh, hgh, hi⟩ := h
  refine ⟨hF, hsp.trans hsp0, g12.trans h12, by rw [hm G0 (by decide) (by decide)]; exact hg0,
    by rw [hm FH (by decide) (by decide)]; exact hfh, by rw [hm GH (by decide) (by decide)]; exact hgh, ?_⟩
  rw [g13, g14, g15, hm FI (by decide) (by decide), hm GAM64 (by decide) (by decide),
    hm GAM128 (by decide) (by decide)]
  exact hi

/-- The rotation's registers are among the seven the steps use. -/
def RotIn (r : Rot) : Prop :=
  ∀ x, x ∈ r.B :: r.c :: r.F → x ∈ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8]

theorem RotIn.step {r : Rot} (h : RotIn r) (ho : RotOk r) : RotIn r.step.2 := by
  obtain ⟨-, T, H, z, i, m, hF⟩ := RotOk.step ho
  intro x hx
  have e : r.step.2 = ⟨H, i, [r.B, r.c, T, z, m]⟩ := by simp [Rot.step, hF]
  rw [e] at hx
  apply h
  rw [hF]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with h | h | h | h | h | h | h <;> simp [h]

theorem RotIn.not {r : Rot} (h : RotIn r) {x : Reg} (hx : x ∈ r.B :: r.c :: r.F)
    {y : Reg} (hy : y ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8]) : x ≠ y := by
  rintro rfl; exact hy (h x hx)

theorem Chain.of {w : Regs Word} {a : Nat} {r : Rot} {s s' : State} (h : Chain w a r s)
    (h9 : s'.gpr .r9 = s.gpr .r9) (h10 : s'.gpr .r10 = s.gpr .r10) (hB : s'.gpr r.B = s.gpr r.B)
    (hc : s'.gpr r.c = s.gpr r.c) : Chain w a r s' := by
  obtain ⟨ho, z, e⟩ := h
  exact ⟨ho, by rw [h10]; exact z, by rw [h9, hB, hc]; exact e⟩

/-! ## The pieces of the update -/

/-- Piece `q` of the update, as `side1` has it. -/
def vpiece (q : Nat) : List Instr :=
  ((updStart ++ updLimb true 0) :: (List.range 7).map fun j => updLimb true (j + 1)).getD q []

theorem piece_ok (U : UIn) {q : Nat} (hq : q < 8) {s : State} (hF : FrameOk s) (hB : Base U s)
    (hP : Prog U q s) :
    WP isa (.block (vpiece q)) s fun s' => Base U s' ∧ Prog U (q + 1) s' ∧ VOut s s' := by
  rcases q with _ | j
  · exact start_piece U hF hB
  by_cases h7 : j + 1 = 7
  · rw [h7] at hP ⊢; exact top_piece U hF hB hP
  · have e : vpiece (j + 1) = updLimb true (j + 1) := by
      rw [vpiece, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_range (by omega : j < 7)]
      rfl
    rw [e]
    have hj7 : j + 1 < 7 := by omega
    exact limb_piece U hj7 hF hB hP fun k hk =>
      let h := hP k hk
      let a := h.1 (by omega)
      let b := h.2.1 (by omega) (by omega)
      ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2⟩

theorem side1_get (j : Nat) (h : j < side1.length) :
    side1[j] = (if j % 3 = 1 ∧ j / 3 < 8 then vpiece (j / 3) else []) ++ sc1.getD j [] := by
  simp only [side1, List.getElem_map, List.getElem_range, sc1_eq, vpiece]

/-! ## The group -/

/-- How many pieces of the update the first `j` side items hold. -/
def vc (j : Nat) : Nat := min 8 ((j + 1) / 3)

/-- The slots outside `[FI, GAM128 + 8)` and the dumps at `sp` are those of `m0`. -/
def SlK1 (sp : Addr) (m0 : Mem) (s : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ FI ∨ GAM128 + 8 ≤ o) → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) →
    sl s.mem sp o n = sl m0 sp o n

/-- The first group's side work after `j` items. -/
def S1 (U : UIn) (f g0 fh gh : BitVec 64) (sp : Addr) (m0 : Mem) (j : Nat) (s : State) : Prop :=
  Sc1 f g0 fh gh sp (min j 8) s ∧ Base U s ∧ Prog U (vc j) s ∧ SlK1 sp m0 s

/-- The registers a pass writes. -/
def PRegs : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8, .r9, .r10, .r12, .r13, .r14, .r15]

theorem notP {y : Reg} (h : y ∉ PRegs) : y ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8] ∧ y ≠ .r9 ∧
    y ≠ .r10 ∧ y ≠ .r12 ∧ y ≠ .r13 ∧ y ≠ .r14 ∧ y ≠ .r15 := by
  simp only [PRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
  obtain ⟨a, b, c, d, e, f, g, h9, i, j, k, l, m⟩ := h
  exact ⟨⟨a, b, c, d, e, f, g⟩, h9, i, j, k, l, m⟩

/-- The steps' invariant, from `s0`. -/
def C1 (s0 : State) (w : Regs Word) (a : Nat) (r : Rot) (s : State) : Prop :=
  Chain w a r s ∧ RotIn r ∧ GKeep PRegs s0 s

theorem not7 {x : Reg} (h : x ∈ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8]) :
    x ≠ .r9 ∧ x ≠ .r10 ∧ x ≠ .r12 ∧ x ≠ .r13 ∧ x ≠ .r14 ∧ x ≠ .r15 ∧ x ≠ .rdi := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem step1_ok (U : UIn) (f g0 fh gh : BitVec 64) (sp : Addr) (m0 : Mem) (s0 : State) (w : Regs Word) (a : Nat) (r : Rot)
    (j : Nat) (s : State) (hS : S1 U f g0 fh gh sp m0 j s) (hC : C1 s0 w a r s) :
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
    hB.of hV.vy kr hm, hP.of hV.vy hm, fun o n a b c d => by rw [me]; exact hK o n a b c d⟩, hc,
    hC.2.1.step hC.1.1,
    fun y hy => (keep y (notP hy).1 (notP hy).2.1).trans (hC.2.2 y hy)⟩

theorem side1_ok (U : UIn) (f g0 fh gh : BitVec 64) (sp : Addr) (m0 : Mem) (s0 : State) (w : Regs Word) (j a : Nat) (r : Rot)
    (s : State) (h : j < side1.length) (hS : S1 U f g0 fh gh sp m0 j s) (hC : C1 s0 w a r s) :
    WP isa (.block side1[j]) s fun s' => S1 U f g0 fh gh sp m0 (j + 1) s' ∧ C1 s0 w a r s' := by
  have hl : side1.length = 26 := rfl
  rw [side1_get j h, WP.block_append_iff]
  obtain ⟨hSc, hB, hP, hK⟩ := hS
  -- the piece of the update
  have hv : WP isa (.block (if j % 3 = 1 ∧ j / 3 < 8 then vpiece (j / 3) else [])) s fun s1 =>
      Sc1 f g0 fh gh sp (min j 8) s1 ∧ Base U s1 ∧ Prog U (vc (j + 1)) s1 ∧ SlK1 sp m0 s1 ∧
        C1 s0 w a r s1 := by
    by_cases hc : j % 3 = 1 ∧ j / 3 < 8
    · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
      have e1 : vc j = j / 3 := by simp only [vc]; omega
      have e2 : vc (j + 1) = j / 3 + 1 := by simp only [vc]; omega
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
    refine ⟨⟨by rw [Nat.min_eq_left (by omega : j + 1 ≤ 8)]; exact sc, hB1.of hV.vy hV.2.2.2.1 hm,
      hP1.of hV.vy hm, fun o n a1 a2 a3 a4 => by
        rw [← hsp1, hsl o n a1 (by omega) a3, hsp1]; exact hK1 o n a1 a2 a3 a4⟩, hC1.1.of (k _ (by decide) (by decide) (by decide)) (k _ (by decide) (by decide) (by decide))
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

/-- The first group: 26 steps from `w`, the update from `U`, `f_0⁻¹` and `γ`. -/
theorem group1_ok (U : UIn) (f g0 fh gh : BitVec 64) (w : Regs Word) {s : State}
    (hSc : Sc1 f g0 fh gh (s.gpr .rdi) 0 s) (hB : Base U s) (hC : Chain w 0 Rot.init s) :
    WP isa (.block (group 26 26 Rot.init side1).1) s fun s' =>
      Sc1 f g0 fh gh (s.gpr .rdi) 8 s' ∧ Base U s' ∧ Prog U 8 s' ∧
        Chain w 26 (group 26 26 Rot.init side1).2 s' ∧ RotIn (group 26 26 Rot.init side1).2 ∧
        GKeep PRegs s s' ∧ SlK1 (s.gpr .rdi) s.mem s' := by
  have hP : Prog U 0 s := fun _ _ =>
    ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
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

end VG.Proof.Weierstrass.X86_64.Inv52
