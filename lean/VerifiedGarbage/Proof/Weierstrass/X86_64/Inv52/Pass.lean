module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Boundary
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.ResidueKeep
public import VerifiedGarbage.Impl.Scrub.X86_64
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Side2
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Side1
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.VecRun
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Group

/-!
# The P-384 IFMA inversion on x86-64: a pass

A pass is the first group, the hand-over, the second group and the
boundary. From the words a pass starts from (`PIn`, `PassPre`), it ends
where the next pass starts (`pass_ok`): the next pass's words (`PIn.next`)
are functions of this one's.
-/

@[expose] public section

/-!
# The P-384 IFMA inversion on x86-64: the second group

The second group's 25 steps with its side work (`v1, r1, u1, q1`, the next
`f_0⁻¹`, the lanes moved back) spread among them (`group2_ok`).
-/

/-!
# The P-384 IFMA inversion on x86-64: the first group

The first group's 26 steps with its side work (the update, `f_0⁻¹`, `γ`)
spread among them (`group1_ok`): the steps keep the side work's registers
and frame slots, and each side item keeps the steps' registers.
-/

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

theorem Base.ofK {U : UIn} {s s' : State} (h : Base U s) (hv : ∀ r, s'.vy r = s.vy r)
    (hk1 : s'.kreg .k1 = s.kreg .k1) (hk2 : s'.kreg .k2 = s.kreg .k2)
    (hm : ∀ o, 160 ≤ o → o < 2 ^ 61 → sl s'.mem (s'.gpr .rdi) o 256 = sl s.mem (s.gpr .rdi) o 256) :
    Base U s' := by
  intro k hk4
  obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bx⟩ := h k hk4
  simp only [qv_of_vy hv, hk1, hk2]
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

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Divstep52 (Regs Word)

theorem sc2_ok {f g0 fi A B v1 r1 : BitVec 64} {sp : Addr} {i : Nat} (hi : i < 11) {s : State}
    (h : Sc2 f g0 fi A B v1 r1 sp i s) :
    WP isa (.block (sc2.getD i [])) s fun s' => Sc2 f g0 fi A B v1 r1 sp (i + 1) s' ∧ Sc2Out s s' := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  · exact sc2_ok0 h
  · exact sc2_ok1 h
  · exact sc2_ok2 h
  · exact sc2_ok3 h
  · exact sc2_ok4 h
  · exact sc2_ok5 h
  · exact sc2_ok6 h
  · exact sc2_ok7 h
  · exact sc2_ok8 h
  · exact sc2_ok9 h
  · exact sc2_ok10 h

/-! ## The lanes moved back -/

theorem vmoves_ok (s : State) :
    WP isa (.block vmoves) s fun s' => VKeep s s' ∧ ∀ k, k < 4 →
      (∀ j, j < 8 → qv s' (xr j) k = qv s (nxr j) k) ∧
      ∀ r, (∀ j, j < 8 → r ≠ xr j) → qv s' r k = qv s r k := by
  show WP isa (.block [.eop (.vmovdqa64 (xr 0) (nxr 0)), .eop (.vmovdqa64 (xr 1) (nxr 1)),
    .eop (.vmovdqa64 (xr 2) (nxr 2)), .eop (.vmovdqa64 (xr 3) (nxr 3)), .eop (.vmovdqa64 (xr 4) (nxr 4)),
    .eop (.vmovdqa64 (xr 5) (nxr 5)), .eop (.vmovdqa64 (xr 6) (nxr 6)), .eop (.vmovdqa64 (xr 7) (nxr 7))]) s _
  refine wp_vs (vs_mov s _ _) fun t1 v1 => ?_
  refine wp_vs (vs_mov t1 _ _) fun t2 v2 => ?_
  refine wp_vs (vs_mov t2 _ _) fun t3 v3 => ?_
  refine wp_vs (vs_mov t3 _ _) fun t4 v4 => ?_
  refine wp_vs (vs_mov t4 _ _) fun t5 v5 => ?_
  refine wp_vs (vs_mov t5 _ _) fun t6 v6 => ?_
  refine wp_vs (vs_mov t6 _ _) fun t7 v7 => ?_
  refine wp_vs (vs_mov t7 _ _) fun t8 v8 => ?_
  refine WP.block_nil_iff.mpr ⟨v1.keep.trans (v2.keep.trans (v3.keep.trans (v4.keep.trans (v5.keep.trans
    (v6.keep.trans (v7.keep.trans v8.keep)))))), fun k hk => ⟨fun j hj => ?_, fun r hr => ?_⟩⟩
  · have e : ∀ r, qv t8 r k = if r = xr 7 then qv s (nxr 7) k else if r = xr 6 then qv s (nxr 6) k else
        if r = xr 5 then qv s (nxr 5) k else if r = xr 4 then qv s (nxr 4) k else
        if r = xr 3 then qv s (nxr 3) k else if r = xr 2 then qv s (nxr 2) k else
        if r = xr 1 then qv s (nxr 1) k else if r = xr 0 then qv s (nxr 0) k else qv s r k := by
      intro r
      simp only [v8.qv_eq _ hk, v7.qv_eq _ hk, v6.qv_eq _ hk, v5.qv_eq _ hk, v4.qv_eq _ hk, v3.qv_eq _ hk,
        v2.qv_eq _ hk, v1.qv_eq _ hk]
      set_option linter.unusedSimpArgs false in
      simp only [xr, nxr, X, NX, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq, VReg.hi.injEq]
    rw [e]
    match j, hj with
    | 0, _ => set_option linter.unusedSimpArgs false in simp only [xr, X, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq]
    | 1, _ => set_option linter.unusedSimpArgs false in simp only [xr, X, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq]
    | 2, _ => set_option linter.unusedSimpArgs false in simp only [xr, X, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq]
    | 3, _ => set_option linter.unusedSimpArgs false in simp only [xr, X, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq]
    | 4, _ => set_option linter.unusedSimpArgs false in simp only [xr, X, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq]
    | 5, _ => set_option linter.unusedSimpArgs false in simp only [xr, X, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq]
    | 6, _ => set_option linter.unusedSimpArgs false in simp only [xr, X, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq]
    | 7, _ => set_option linter.unusedSimpArgs false in simp only [xr, X, List.getD_cons_zero, List.getD_cons_succ, vr, reduceCtorEq, ↓reduceIte,
        VReg.lo.injEq]
  · simp only [v8.qv_eq _ hk, v7.qv_eq _ hk, v6.qv_eq _ hk, v5.qv_eq _ hk, v4.qv_eq _ hk, v3.qv_eq _ hk,
      v2.qv_eq _ hk, v1.qv_eq _ hk, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
      hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), hr 7 (by decide), ↓reduceIte]

theorem side2_get (j : Nat) (h : j < side2.length) :
    side2[j] = if j < 11 then sc2.getD j [] else if j = 11 then vmoves else [] := by
  have l1 : sc2.length = 11 := rfl
  simp only [side2_eq]
  split_ifs with h1 h2
  · rw [List.getElem_append_left (by simp only [List.length_append, l1, List.length_cons, List.length_nil]; omega),
      List.getElem_append_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · subst h2
    rw [List.getElem_append_left (by simp only [List.length_append, l1, List.length_cons, List.length_nil]; omega),
      List.getElem_append_right (by omega)]
    simp only [l1, Nat.sub_self, List.getElem_cons_zero]
  · rw [List.getElem_append_right (by simp only [List.length_append, l1, List.length_cons, List.length_nil]; omega),
      List.getElem_replicate]

/-- The lanes after the update: the next pass's inputs. -/
def UIn.next (U : UIn) : UIn := { U with x := U.outW }

theorem xr_apart3 : ∀ j, j < 8 → xr j ≠ MASKV ∧ xr j ≠ ZERO ∧ xr j ≠ MINVV ∧ xr j ≠ DEV ∧ xr j ≠ BIASV ∧
    xr j ≠ DIAG ∧ xr j ≠ ACR ∧ xr j ≠ TT ∧ xr j ≠ UNB ∧ ∀ j', j' < 8 → xr j ≠ nxr j' := by decide

/-- The slots outside `[lo, hi)` at `sp` are those of `m0`. -/
def SlK (lo hi : Nat) (sp : Addr) (m0 : Mem) (s : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ lo ∨ hi ≤ o) → sl s.mem sp o n = sl m0 sp o n

/-- The second group's side work after `j` items, from memory `m0`. -/
def S2 (U : UIn) (f g0 fi A B v1 r1 : BitVec 64) (sp : Addr) (m0 : Mem) (j : Nat) (s : State) : Prop :=
  Sc2 f g0 fi A B v1 r1 sp (min j 11) s ∧ Prog U 8 s ∧ Base (if 12 ≤ j then U.next else U) s ∧
    SlK FIB (R1 + 8) sp m0 s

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
    by rw [me]; exact hfi, by rw [me]; exact ha, by rw [me]; exact hb, ?_⟩, hP.of hV.vy hm, hB.of hV.vy kr hm,
    fun o n h1 h2 h3 => by rw [me]; exact hK o n h1 h2 h3⟩, hc, hC.2.1.step hC.1.1,
    fun y hy => (keep y (notP hy).1 (notP hy).2.1).trans (hC.2.2 y hy)⟩
  rw [keep .r12 (by decide) (by decide), keep .r13 (by decide) (by decide), keep .r14 (by decide) (by decide), me]
  exact hi

theorem side2_ok (U : UIn) (f g0 fi A B v1 r1 : BitVec 64) (sp : Addr) (m0 : Mem) (s0 : State) (w : Regs Word)
    (j a : Nat)
    (r : Rot) (s : State) (h : j < side2.length) (hS : S2 U f g0 fi A B v1 r1 sp m0 j s) (hC : C1 s0 w a r s) :
    WP isa (.block side2[j]) s fun s' => S2 U f g0 fi A B v1 r1 sp m0 (j + 1) s' ∧ C1 s0 w a r s' := by
  rw [side2_get j h]
  obtain ⟨hSc, hP, hB, hK⟩ := hS
  split_ifs with h1 h2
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
    have e12 : ¬ 12 ≤ j + 1 := by omega
    have e12' : ¬ 12 ≤ j := by omega
    simp only [e12', ↓reduceIte] at hB
    refine ⟨⟨by rw [Nat.min_eq_left (by omega : j + 1 ≤ 11)]; exact sc, hP.of hV.vy hm, ?_, ?_⟩,
      hC.1.of (k _ (by decide) (by decide) (by decide)) (k _ (by decide) (by decide) (by decide))
        (k _ nB.2.2.1 nB.2.2.2.1 nB.2.2.2.2.1) (k _ nc.2.2.1 nc.2.2.2.1 nc.2.2.2.2.1), hr,
        fun y hy => (k y (notP hy).2.2.2.1 (notP hy).2.2.2.2.1 (notP hy).2.2.2.2.2.1).trans (hC.2.2 y hy)⟩
    · simp only [e12, ↓reduceIte]; exact hB.of hV.vy hV.2.2.2.1 hm
    · intro o n a1 a2 a3
      rw [← hsp, hsl o n a1 a2 a3, hsp]; exact hK o n a1 a2 a3
  · subst h2
    simp only [show ¬ 12 ≤ 11 by decide, ↓reduceIte] at hB ⊢
    refine (vmoves_ok s).mono fun s' ⟨hk, hv⟩ => ?_
    have hF : FrameOk s' := by unfold FrameOk; rw [hk.wr, hk.gpr]; exact hSc.1
    have K : ∀ k, k < 4 → ∀ r, (∀ j, j < 8 → r ≠ xr j) → qv s' r k = qv s r k := fun k hk r hr => (hv k hk).2 r hr
    refine ⟨⟨?_, fun k hk4 => ?_, fun k hk4 => ?_, fun o n a1 a2 a3 => by rw [hk.mem]; exact hK o n a1 a2 a3⟩,
      hC.1.of (by rw [hk.gpr]) (by rw [hk.gpr]) (by rw [hk.gpr]) (by rw [hk.gpr]), hC.2.1,
      fun y hy => by rw [hk.gpr]; exact hC.2.2 y hy⟩
    · obtain ⟨-, hsp, h15, hg0, hfi, ha, hb, hi⟩ := hSc
      exact ⟨hF, by rw [hk.gpr]; exact hsp, by rw [hk.gpr]; exact h15, by rw [hk.mem]; exact hg0,
        by rw [hk.mem]; exact hfi, by rw [hk.mem]; exact ha, by rw [hk.mem]; exact hb, by rw [hk.mem]; exact hi⟩
    · obtain ⟨p1, -, p3, p4⟩ := hP k hk4
      obtain ⟨mD, mA, mT, mU⟩ := p1 (by decide)
      have nx : ∀ r, (∀ j, j < 8 → xr j ≠ r) → ∀ j, j < 8 → r ≠ xr j := fun r h j hj e => h j hj e.symm
      refine ⟨fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ h => absurd h (by decide), fun j hj => ?_, fun j hj h3 => ?_⟩
      · rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).2.2.2.2.2.1)]; exact mD
      · rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).2.2.2.2.2.2.1)]; exact mA
      · rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).2.2.2.2.2.2.2.1)]; exact mT
      · rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).2.2.2.2.2.2.2.2.1)]; exact mU
      · rw [K k hk4 _ (nx _ fun j' hj' => (xr_apart3 j' hj').2.2.2.2.2.2.2.2.2 j hj)]; exact p3 j hj
      · rw [hk.mem, hk.gpr]; exact p4 j hj h3
    · obtain ⟨bM, bZ, bMi, bD, bB, bk1, bk2, bnd, bnc, bx⟩ := hB k hk4
      have nx : ∀ r, (∀ j, j < 8 → xr j ≠ r) → ∀ j, j < 8 → r ≠ xr j := fun r h j hj e => h j hj e.symm
      refine ⟨by rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).1)]; exact bM,
        by rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).2.1)]; exact bZ,
        by rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).2.2.1)]; exact bMi,
        by rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).2.2.2.1)]; exact bD,
        by rw [K k hk4 _ (nx _ fun j hj => (xr_apart3 j hj).2.2.2.2.1)]; exact bB,
        by rw [hk.kreg]; exact bk1, by rw [hk.kreg]; exact bk2, by rw [hk.mem, hk.gpr]; exact bnd,
        by rw [hk.mem, hk.gpr]; exact bnc, fun j hj => ⟨?_, by rw [hk.mem, hk.gpr]; exact (bx j hj).2⟩⟩
      rw [(hv k hk4).1 j hj]
      exact (hP k hk4).2.2.1 j hj
  · have e1 : 12 ≤ j := by omega
    have e2 : min (j + 1) 11 = min j 11 := by omega
    simp only [e1, ↓reduceIte] at hB
    have e3 : (if 12 ≤ j + 1 then U.next else U) = U.next := ite_eq_left_iff.mpr fun h => absurd (by omega) h
    exact WP.block_nil ⟨⟨by rw [e2]; exact hSc, hP, by rw [e3]; exact hB, hK⟩, hC⟩

/-- The second group: 25 steps from `w`, its side work, the lanes moved back. -/
theorem group2_ok (U : UIn) (f g0 fi A B v1 r1 : BitVec 64) (w : Regs Word) {s : State}
    (hSc : Sc2 f g0 fi A B v1 r1 (s.gpr .rdi) 0 s) (hP : Prog U 8 s) (hB : Base U s) (hC : Chain w 0 rot2 s)
    (hR : RotIn rot2) :
    WP isa (.block (group 25 25 rot2 side2).1) s fun s' =>
      Sc2 f g0 fi A B v1 r1 (s.gpr .rdi) 11 s' ∧ Prog U 8 s' ∧ Base U.next s' ∧
        SlK FIB (R1 + 8) (s.gpr .rdi) s.mem s' ∧ Chain w 25 rot3 s' ∧ RotIn rot3 ∧ GKeep PRegs s s' := by
  have := group_ok side2 (S2 U f g0 fi A B v1 r1 (s.gpr .rdi) s.mem) (C1 s w)
    (fun a r j t hS hC => step2_ok U f g0 fi A B v1 r1 _ _ s w a r j t hS hC)
    (fun j a r t h hS hC => side2_ok U f g0 fi A B v1 r1 _ _ s w j a r t h hS hC)
    25 25 rot2 0 0 s (Nat.zero_le _) ⟨hSc, hP, hB, fun _ _ _ _ _ => rfl⟩ ⟨hC, hR, fun _ _ => rfl⟩
  rw [List.drop_zero, group2_rot] at this
  exact this.mono fun s' ⟨⟨a, b, c, d⟩, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩

end VG.Proof.Weierstrass.X86_64.Inv52

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Divstep52 (Regs Word)

/-- What a pass starts from: the lanes' update, `f_0`, `g_0`, `f_h`, `g_h` and the steps' registers. -/
structure PIn where
  U : UIn
  f : BitVec 64
  g0 : BitVec 64
  fh : BitVec 64
  gh : BitVec 64
  w : Regs Word

namespace PIn
variable (P : PIn)
/-- The registers after the first group's steps. -/
def w1 : Regs Word := Nat.repeat doitStep 26 P.w
def gam : BitVec 64 := gamW P.f P.g0 P.fh P.gh
def v1 : BitVec 64 := v1W P.w1.a
def r1 : BitVec 64 := r1W P.w1.g
def a2 : BitVec 64 := a2W P.w1.a P.v1 (P.gam <<< 6)
def b2 : BitVec 64 := b2W P.w1.g P.r1 ((P.gam <<< 6) + (P.gam <<< 6))
/-- The registers at the second group's start, and after its steps. -/
def w2 : Regs Word := ⟨P.a2, P.b2 ||| (1 : BitVec 64) <<< (60 : Nat), P.w1.c⟩
def w3 : Regs Word := Nat.repeat doitStep 25 P.w2
/-- What the boundary starts from. -/
def I : BIn :=
  ⟨P.w3.a, P.w3.g, P.w3.c, P.b2 >>> 7, fiW (P.a2 >>> 6),
    uW (pW P.v1 P.g0 P.w1.a 0xffffffffffffffc0 20) (fiW P.f),
    uW (pW P.r1 P.g0 P.w1.g 0xffffffffffffff80 19) (fiW P.f), nd2 P.v1, nd2 P.r1,
    P.U.outW 0 0, P.U.outW 0 1, P.U.outW 1 0, P.U.outW 1 1, P.U.outW 2 0, P.U.outW 2 1⟩
/-- The next update's inputs. -/
def U' : UIn :=
  { P.U.next with
    nd := fun k => if k % 2 = 0 then P.I.a1 else P.I.a4
    nc := fun k => if k % 2 = 0 then P.I.a2 else P.I.a3
    b1 := fun k => (kmovw (smW P.I.a1 P.I.a4)).getLsbD k
    b2 := fun k => (kmovw (smW P.I.a2 P.I.a3)).getLsbD k }
/-- The next pass's words. -/
def next : PIn :=
  ⟨P.U', P.I.fl &&& 0x3ffffff, P.I.gl &&& 0x3ffffff, P.I.fl >>> 26, P.I.gl >>> 26,
    ⟨(P.I.fl <<< 38) >>> 32, ((P.I.gl <<< 38) >>> 31) ||| (1 : BitVec 64) <<< (60 : Nat), P.I.c⟩⟩
end PIn

/-- Where a pass starts. -/
def PassPre (P : PIn) (s : State) : Prop :=
  Sc1 P.f P.g0 P.fh P.gh (s.gpr .rdi) 0 s ∧ Base P.U s ∧ Chain P.w 0 Rot.init s ∧
    sl s.mem (s.gpr .rdi) K60 64 = (1 : BitVec 64) <<< (60 : Nat)

/-- The slots a pass keeps: below `CSAVE`, `BIASC`'s, from `MV` on. -/
def PSlots (s s' : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ CSAVE ∨ (BIASC ≤ o ∧ o + n / 8 ≤ ND) ∨ MV ≤ o) →
    sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n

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

theorem rotOk2 : RotOk rot2 := by unfold RotOk; decide
theorem rotIn2 : RotIn rot2 := by
  intro x hx
  simp only [rot2, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem rotOkI : RotOk Rot.init := by unfold RotOk; decide

theorem BOut.vy {s s' : State} (h : BOut s s') (r : VReg) : s'.vy r = s.vy r := by
  obtain ⟨h1, h2, h3, -⟩ := h
  cases r <;> simp only [State.vy, State.ymm, h1, h2, h3]

theorem dump_quad {U : UIn} {s : State} (hP : Prog U 8 s) {j k : Nat} (hj : j < 3) (hk : k < 4) :
    sl s.mem (s.gpr .rdi) (X0 + 32 * j + 8 * k) 64 = U.outW j k := by
  rw [← sl_quad _ _ _ hk]; exact (hP k hk).2.2.2 j (by omega) hj

theorem notB : ∀ y, y ∉ PRegs → y ∉ BRegs := by intro y; cases y <;> decide
theorem notH : ∀ y, y ∉ PRegs → y ∉ [Reg.r9, .rcx, .r12, .r13, .r14, .r15] := by intro y; cases y <;> decide

theorem quad_cases {k : Nat} (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

/-- A pass, from where it starts to where the next starts. -/
theorem pass_ok (P : PIn) {s : State} (h : PassPre P s) :
    WP isa (.block pass) s fun s' => PassPre P.next s' ∧ GKeep PRegs s s' ∧ PSlots s s' := by
  obtain ⟨hSc, hB, hC, h11⟩ := h
  rw [pass_eq, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine (group1_ok P.U P.f P.g0 P.fh P.gh P.w hSc hB hC).mono fun s1 ⟨c1, b1, p1, ch1, _, k1, m1⟩ => ?_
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
  refine (group2_ok P.U (P.a2 >>> 6) P.g0 (fiW P.f) P.w1.a P.w1.g P.v1 P.r1 P.w2 sc2 (p1.of hv2.vy hm2)
    (b1.of hv2.vy hv2.2.2.2.1 hm2) ch2 rotIn2).mono fun s3 ⟨c3, p3, b3, sk3, ch3, _, k3⟩ => ?_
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
    fun k hk => ?_, ⟨rotOkI, n10, ?_⟩, by rw [hsp4]; exact h114⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨bM, bZ, bMi, bD, bB, -, -, -, -, bx⟩ := b3 k hk
    refine ⟨by rw [qv4]; exact bM, by rw [qv4]; exact bZ, by rw [qv4]; exact bMi, by rw [qv4]; exact bD,
      by rw [qv4]; exact bB, by rw [nk1]; rfl, by rw [nk2]; rfl, ?_, ?_, fun j hj => ⟨by rw [qv4]; exact (bx j hj).1,
      ?_⟩⟩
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
      exact (bx j hj).2
  · show (⟨s4.gpr .r9, s4.gpr .rbx, s4.gpr .r11⟩ : Regs Word) = _
    rw [n9, nbx, nbp]; rfl
  · rw [bo.2.2.2.2.2.2.1 y (notB y hy), k3 y hy, hk2 y (notH y hy), k1 y hy]
  · intro o n a b c
    have sp4 : s4.gpr .rdi = s.gpr .rdi := by rw [hsp4, rsp3, rsp2, sp1]
    simp only [CSAVE, BIASC, ND, MV] at c
    conv_lhs => rw [← sp4]
    set_option linter.unusedSimpArgs false in
    rw [sl4 o n a (by omega) (by simp only [CSAVE, GH]; omega) (by simp only [ND, NC, MV]; omega),
      sk3' o n a (by omega) (by simp only [FIB, R1]; omega), sl2 o n a (by omega) (by simp only [G0B, BOLD]; omega),
      sp1]
    exact m1 o n a b (by simp only [FI, GAM128]; omega) (by simp only [X0]; omega)

/-! ## The loop of passes -/

theorem PassPre.ofF {P : PIn} {s s' : State} (h : PassPre P s) (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r)
    (hv : ∀ r, s'.vy r = s.vy r)
    (hk : s'.kreg = s.kreg) (hF : FrameOk s')
    (hm : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ CNT ∨ CSAVE ≤ o) →
      sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n) : PassPre P s' := by
  obtain ⟨hSc, hB, hC, h11⟩ := h
  have hsp : s.gpr .rdi = s'.gpr .rdi := (hg .rdi (by decide)).symm
  refine ⟨?_, hB.of hv hk fun o a b => ?_, hC.of (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide))
      (hg _ (by decide)),
    by rw [← hsp, hm _ _ (by decide) (by decide) (Or.inl (by decide))]; exact h11⟩
  · rw [← hsp]
    exact hSc.of hF (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide))
      (hg _ (by decide)) (hg _ (by decide)) fun o a b => by
        rw [← hSc.2.1]
        exact hm o 64 (by decide) (by simp only [GAM128] at b; omega) (Or.inr (by simp only [G0, CSAVE] at a ⊢; omega))
  · rw [← hsp]; exact hm o 256 (by decide) (by omega) (Or.inr (by simp only [CSAVE]; omega))

theorem PassPre.ofK {P : PIn} {s s' : State} (h : PassPre P s) (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r)
    (hv : ∀ r, s'.vy r = s.vy r) (hk1 : s'.kreg .k1 = s.kreg .k1) (hk2 : s'.kreg .k2 = s.kreg .k2)
    (hw : s'.wr = s.wr) (hm : s'.mem = s.mem) : PassPre P s' := by
  obtain ⟨hSc, hB, hC, h11⟩ := h
  have hsp : s.gpr .rdi = s'.gpr .rdi := (hg .rdi (by decide)).symm
  have hF : FrameOk s' := by unfold FrameOk; rw [hw, hg .rdi (by decide)]; exact hSc.1
  refine ⟨?_, hB.ofK hv hk1 hk2 fun o _ _ => by rw [hm, ← hsp], hC.of (hg _ (by decide)) (hg _ (by decide))
      (hg _ (by decide)) (hg _ (by decide)), by rw [hm, ← hsp]; exact h11⟩
  rw [← hsp]
  exact hSc.of hF (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide))
    (hg _ (by decide)) (hg _ (by decide)) fun o _ _ => by rw [hm]

theorem zf_setFlags (t : State) (a b c d : Option Bool) : (t.setFlags a b c d).zf = c := rfl
theorem zf_setReg' (t : State) (r : Reg) (v : BitVec 64) : (t.setReg r v).zf = t.zf := rfl
theorem zf_arithFlags' (t : State) (x : BitVec 64) (c o : Bool) : (arithFlags t x c o).zf = some (x == 0) := rfl

theorem ofNat_sub_one {m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ 64) :
    BitVec.ofNat 64 m - 1 = BitVec.ofNat 64 (m - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
  omega

theorem kmovw_ofNat {m : Nat} (h : m < 2 ^ 16) : kmovw (BitVec.ofNat 64 m) = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  simp only [kmovw, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem setK_k3 (s : State) (v : BitVec 64) : (s.setK .k3 v).kreg .k3 = v := by
  simp only [State.setK, ↓reduceIte]

theorem setK_k3_ne (s : State) (v : BitVec 64) {k : KReg} (h : k ≠ .k3) : (s.setK .k3 v).kreg k = s.kreg k := by
  simp only [State.setK, h, ↓reduceIte]

theorem gpr_setK' (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).gpr = s.gpr := rfl
theorem zf_setK' (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).zf = s.zf := rfl
theorem wr_setK' (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).wr = s.wr := rfl
theorem mem_setK' (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).mem = s.mem := rfl

/-- The count of passes, in `k3`. -/
def Cnt (s : State) (m : Nat) : Prop := s.kreg .k3 = BitVec.ofNat 64 m

/-- The counter's decrement. -/
theorem dec_ok {s : State} {m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ 16) (hc : Cnt s m) :
    WP isa (.block cntDec) s fun s' =>
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ (∀ r, s'.vy r = s.vy r) ∧ s'.kreg .k1 = s.kreg .k1 ∧
        s'.kreg .k2 = s.kreg .k2 ∧ s'.wr = s.wr ∧ s'.mem = s.mem ∧ isa.eval .ne s' = some (decide (m ≠ 1)) ∧
        Cnt s' (m - 1) := by
  unfold Cnt at hc
  have e : ((((s.kreg .k3).setWidth 16).setWidth 32).setWidth 64 : BitVec 64) = BitVec.ofNat 64 m := by
    rw [hc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  irun [cntDec, State.setReg32, RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags]
  refine ⟨fun r hr => ?_, fun r => rfl, setK_k3_ne _ _ (by decide), setK_k3_ne _ _ (by decide), rfl, rfl, ?_, ?_⟩
  · simp only [gpr_setK', RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ↓reduceIte]
  · simp only [eval]
    rw [zf_setK', zf_setReg', zf_arithFlags', e, ofNat_sub_one h1 (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    by_cases hm : m = 1
    · subst hm; decide
    · have : BitVec.ofNat 64 (m - 1) ≠ 0 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this
        omega
      have hb : (BitVec.ofNat 64 (m - 1) == 0) = false := by
        cases hb : (BitVec.ofNat 64 (m - 1) == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) this
      simp only [hb, Bool.not_false, ne_eq, hm, not_false_eq_true, decide_true]
  · unfold Cnt
    rw [setK_k3]
    simp only [e, ofNat_sub_one h1 (by omega)]
    exact kmovw_ofNat (by omega)

/-- An instruction that leaves `k3` as it is. -/
def keepsK3 (i : Instr) : Bool := !(VG.Impl.Scrub.X86_64.kWrites i).testBit 3

theorem exec_keepsK3 {i : Instr} (hi : keepsK3 i = true) {s t : State} (h : exec i s = some t) :
    t.kreg .k3 = s.kreg .k3 :=
  VG.X86_64.Residue.exec_kregQ (q := .k3) (by simpa [keepsK3, KReg.ctorIdx] using hi) h

theorem execBlock_keepsK3 : ∀ {is : List Instr}, is.all keepsK3 = true → ∀ {s s' : State}
    {t : List Leak}, execBlock isa is s = some (s', t) → s'.kreg .k3 = s.kreg .k3
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, hs, s, s', t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      rw [← he'.1]
      exact (execBlock_keepsK3 hs.2 h).trans (exec_keepsK3 hs.1 he)

theorem WP.k3Keep {is : List Instr} (hc : is.all keepsK3 = true) {s : State} {Q : State → Prop}
    (h : WP isa (.block is) s Q) : WP isa (.block is) s fun t => Q t ∧ t.kreg .k3 = s.kreg .k3 := by
  obtain ⟨t, s', e, q⟩ := h
  refine ⟨t, s', e, q, ?_⟩
  cases e with
  | block e => exact execBlock_keepsK3 hc e

/-- The slots the loop keeps: `RBP`'s, `BIASC`'s, from `MV` on. -/
def LSlots (s s' : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ CSAVE ∨ (BIASC ≤ o ∧ o + n / 8 ≤ ND) ∨ MV ≤ o) →
    sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n

theorem pregs_rdi : Reg.rdi ∉ PRegs := by decide

theorem pass_keepsK3 : pass.all keepsK3 = true := by lit_decide

/-- The loop: `n0` passes, the counter from `n0` down. -/
theorem loop_ok (P0 : PIn) {n0 : Nat} (h1 : 1 ≤ n0) (h2 : n0 < 2 ^ 16) {s : State} (h : PassPre P0 s)
    (hc : Cnt s n0) :
    WP isa (.loop (.block (pass ++ cntDec)) .ne) s fun s' =>
      PassPre (Nat.repeat PIn.next n0 P0) s' ∧ GKeep PRegs s s' ∧ LSlots s s' := by
  refine WP.loop (M := isa) (fun m (t : State) => 1 ≤ m ∧ m ≤ n0 ∧ PassPre (Nat.repeat PIn.next (n0 - m) P0) t ∧
    Cnt t m ∧ GKeep PRegs s t ∧ LSlots s t) ?_ n0 s
    ⟨h1, Nat.le_refl _, by rw [Nat.sub_self]; exact h, hc, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  intro m t ⟨m1, m2, hP, hcnt, hk, hl⟩
  rw [WP.block_append_iff]
  refine (WP.k3Keep pass_keepsK3 (pass_ok _ hP)).mono fun t1 ⟨⟨hP1, k1, sl1⟩, x1⟩ => ?_
  have sp1 : t1.gpr .rdi = t.gpr .rdi := k1 .rdi pregs_rdi
  have c1 : Cnt t1 m := by unfold Cnt; rw [x1]; exact hcnt
  refine (dec_ok m1 (by omega) c1).mono fun t2 ⟨g2, v2, k12, k22, w2, me2, e2, c2⟩ => ?_
  have hP2 : PassPre (PIn.next (Nat.repeat PIn.next (n0 - m) P0)) t2 := hP1.ofK g2 v2 k12 k22 w2 me2
  have k2 : GKeep PRegs s t2 := fun y hy => by
    rw [g2 y (fun e => hy (e ▸ by decide)), k1 y hy, hk y hy]
  have sp2 : t.gpr .rdi = s.gpr .rdi := hk .rdi pregs_rdi
  have l2 : LSlots s t2 := fun o n a b c => by
    rw [me2, ← sp2, sl1 o n a b (by simp only [CSAVE] at c ⊢; omega), sp2]
    exact hl o n a b c
  have e : PIn.next (Nat.repeat PIn.next (n0 - m) P0) = Nat.repeat PIn.next (n0 - (m - 1)) P0 := by
    rw [show n0 - (m - 1) = (n0 - m) + 1 by omega]; rfl
  rw [e] at hP2
  by_cases hm : m = 1
  · subst hm
    left
    refine ⟨by rw [e2]; rfl, by rw [show n0 = n0 - (1 - 1) by omega]; exact hP2, k2, l2⟩
  · right
    exact ⟨by rw [e2]; simp [hm], m - 1, by omega, by omega, by omega, hP2, c2, k2, l2⟩

/-- The working area at `rdi`. -/
def area (s : State) : Region := ⟨s.gpr .rdi, FRAME⟩

theorem FrameOk.covers {s : State} (h : FrameOk s) : Covers [area s] s.wr := by
  obtain ⟨r, hr, hc, -⟩ := h
  exact Covers.one ⟨r, hr, hc⟩

/-- The passes, which write only the working area. -/
theorem loop_frame (P0 : PIn) {n0 : Nat} (h1 : 1 ≤ n0) (h2 : n0 < 2 ^ 16) {s : State} (h : PassPre P0 s)
    (hc : Cnt s n0) :
    WP isa (.loop (.block (pass ++ cntDec)) .ne) s fun s' =>
      PassPre (Nat.repeat PIn.next n0 P0) s' ∧ GKeep PRegs s s' ∧ LSlots s s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
        Frame [area s] s.mem s'.mem := by
  have hF : FrameOk s := h.1.1
  have hF' : FrameOk (s.withRegions (s.rd ++ s.wr) [area s]) :=
    ⟨area s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area, FRAME]; omega⟩
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area s])
    (loop_ok P0 h1 h2 (h.ofF (fun _ _ => rfl) (fun _ => rfl) rfl hF' fun _ _ _ _ _ => rfl) hc)
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf ⟨hP, hk, hl⟩ => ⟨?_, hk, hl, hr, hw, hf⟩
  have e : s'.gpr .rdi = s.gpr .rdi := hk .rdi pregs_rdi
  have hw' : s'.wr = s.wr := hw
  exact hP.ofF (fun _ _ => rfl) (fun _ => rfl) rfl (by unfold FrameOk; rw [hw', e]; exact hF) fun _ _ _ _ _ => rfl

end VG.Proof.Weierstrass.X86_64.Inv52
