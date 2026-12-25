module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Side2
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Group1
import VerifiedGarbage.Proof.Framework.Block

/-!
# The P-384 IFMA inversion on x86-64: the second group

The second group's 25 steps with its side work (`v1, r1, u1, q1`, the next
`f_0⁻¹`, the lanes moved back) spread among them (`group2_ok`).
-/

@[expose] public section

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
