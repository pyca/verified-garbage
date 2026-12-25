module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Side1
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Group
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# The P-384 IFMA inversion on x86-64: the hand-over and the second group's side work

After the first group's steps (`B = rbp`, `c = rdx`), the hand-over
rounds `v1`, `r1` out of `A`, `B`, saves them, and starts the second group
from `A = 64 ((f1 + v1 γ) mod 2^25)`, `B = 128 ((g1 + r1 γ) mod 2^25) + 2^60`
in `r9`, `rcx` (`handover_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-- The rotation at the end of the first group. -/
def rot1 : Rot := ⟨.rbp, .rdx, [.rcx, .rsi, .rbx, .rax, .r8]⟩

theorem group1_rot : (group 26 26 Rot.init side1).2 = rot1 := by rw [group_snd]; rfl

/-- The rotation of the second group's start. -/
def rot2 : Rot := ⟨.rcx, .rdx, [.rsi, .rbx, .rax, .r8, .rbp]⟩

/-- The rotation at the end of the second group. -/
def rot3 : Rot := ⟨.rbx, .r8, [.rcx, .rdx, .rsi, .rax, .rbp]⟩

theorem group2_rot : (group 25 25 rot2 side2).2 = rot3 := by rw [group_snd]; rfl

theorem handover_rot : (handover rot1).2 = rot2 := rfl

/-- `v1 = (A + 2^32) >> 33` and `r1 = (B + 2^33) >> 34`, signed. -/
def v1W (A : BitVec 64) : BitVec 64 := (A + 4294967296).sshiftRight 33
def r1W (B : BitVec 64) : BitVec 64 := (B + 4294967296 * 2#64).sshiftRight 34
/-- The second group's `A`, and `B` without its marker. -/
def a2W (A v1 g64 : BitVec 64) : BitVec 64 := (v1 * g64 + A) &&& 0x7fffffc0
def b2W (B r1 g128 : BitVec 64) : BitVec 64 := (r1 * g128 + B) &&& 0xffffff80

theorem and32_zext' (x : BitVec 64) (c : BitVec 32) :
    ((x.setWidth 32 &&& c).setWidth 64) = x &&& c.setWidth 64 := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getElem_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · simp [h, BitVec.getLsbD_of_ge c i (by omega)]

theorem cA : BitVec.setWidth 64 (0x7fffffc0 : BitVec 32) = 0x7fffffc0 := rfl
theorem cB : BitVec.setWidth 64 (0xffffff80 : BitVec 32) = 0xffffff80 := rfl
theorem c60 : (60 : BitVec 64).toNat % 64 = 60 := rfl

/-- The bookkeeping of a block of the hand-over. -/
macro "ho_fin" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (set_option linter.unusedSimpArgs false in
    simp (config := { contextual := true }) only [VFr, GKeep, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
      RegUpd.gpr_setFlags, RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, RegUpd.rd_setReg,
      RegUpd.rd_arithFlags, RegUpd.rd_setFlags, RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.wr_setFlags,
      RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, RegUpd.xmm_setFlags, RegUpd.ymmHi_setReg, RegUpd.ymmHi_arithFlags,
      RegUpd.ymmHi_setFlags, ymmH_setReg, ymmH_setFlags, ymmH_arithFlags, kreg_setReg, kreg_setFlags,
      kreg_arithFlags, gpr_setMem, mem_setMem, rd_setMem, wr_setMem, xmm_setMem, ymmHi_setMem, ymmH_setMem,
      kreg_setMem, reduceCtorEq, ↓reduceIte, true_and, and_true, and_self, ne_eq, List.mem_cons,
      List.not_mem_nil, or_false, not_or, implies_true, BitVec.mul_one, $ls,*]))

theorem hoA_ok (s : State) :
    WP isa (.block [.movImm64 .r12 0x100000000, .lea .r13 { base := .r9, index := some .r12 }, .shift .sar .r13 33,
      .lea .r14 { base := .rbp, index := some .r12, scale := 2 }, .shift .sar .r14 34]) s fun s' =>
      s'.gpr .r13 = v1W (s.gpr .r9) ∧ s'.gpr .r14 = r1W (s.gpr .rbp) ∧ GKeep [.r12, .r13, .r14] s s' ∧
        VFr s s' ∧ s'.mem = s.mem := by
  irun [ea_idx]
  ho_fin [v1W, r1W]

theorem hoB_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.store (fr AOLD) .r9, .store (fr BOLD) .rbp]) s fun s' =>
      GKeep [] s s' ∧ VFr s s' ∧
        s'.mem = (s.mem.writeW (s.gpr .rsp + BitVec.ofNat 64 AOLD) (s.gpr .r9)).writeW
          (s.gpr .rsp + BitVec.ofNat 64 BOLD) (s.gpr .rbp) := by
  unfold FrameOk at hF
  have w1 := fr_wr hF (o := AOLD) (k := 8) (by decide)
  have w2 := fr_wr hF (o := BOLD) (k := 8) (by decide)
  irun [store64_setMem, ea_fr, w1, w2, gpr_setMem, wr_setMem]
  ho_fin []

theorem hoC_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r15 (.reg .r13), .mov .r12 (.mem (fr GAM64)), .imul .r15 .r12, .alu .add .r15 (.reg .r9),
      .alu32 .and .r15 (.imm 0x7fffffc0)]) s fun s' =>
      s'.gpr .r15 = a2W (s.gpr .r9) (s.gpr .r13) (sl s.mem (s.gpr .rsp) GAM64 64) ∧ GKeep [.r12, .r15] s s' ∧
        VFr s s' ∧ s'.mem = s.mem := by
  unfold FrameOk at hF
  have r1 := fr_rw hF (o := GAM64) (k := 8) (by decide)
  irun [State.load64, ea_fr, r1, execImul, imul_eq, execAlu32, readSrc32, State.setReg32, and32_zext']
  ho_fin [a2W, readW_sl, cA]

theorem hoD_ok {s : State} (hF : FrameOk s) :
    WP isa (.block [.mov .r12 (.reg .r14), .mov .rcx (.mem (fr GAM128)), .imul .r12 .rcx, .alu .add .r12 (.reg .rbp),
      .alu32 .and .r12 (.imm 0xffffff80)]) s fun s' =>
      s'.gpr .r12 = b2W (s.gpr .rbp) (s.gpr .r14) (sl s.mem (s.gpr .rsp) GAM128 64) ∧ GKeep [.r12, .rcx] s s' ∧
        VFr s s' ∧ s'.mem = s.mem := by
  unfold FrameOk at hF
  have r1 := fr_rw hF (o := GAM128) (k := 8) (by decide)
  irun [State.load64, ea_fr, r1, execImul, imul_eq, execAlu32, readSrc32, State.setReg32, and32_zext']
  ho_fin [b2W, readW_sl, cB]

theorem hoE_ok {s : State} (hF : FrameOk s) (h11 : s.gpr .r11 = 60) :
    WP isa (.block [.mov .r9 (.reg .r15), .mov .rcx (.reg .r12), .bts .rcx .r11, .shift .shr .r15 6,
      .shift .shr .r12 7, .store (fr G0B) .r12]) s fun s' =>
      s'.gpr .r9 = s.gpr .r15 ∧ s'.gpr .rcx = s.gpr .r12 ||| (1 : BitVec 64) <<< (60 : Nat) ∧
        s'.gpr .r15 = s.gpr .r15 >>> 6 ∧ s'.gpr .r12 = s.gpr .r12 >>> 7 ∧ GKeep [.r9, .rcx, .r12, .r15] s s' ∧
        VFr s s' ∧ s'.mem = s.mem.writeW (s.gpr .rsp + BitVec.ofNat 64 G0B) (s.gpr .r12 >>> 7) := by
  unfold FrameOk at hF
  have w1 := fr_wr hF (o := G0B) (k := 8) (by decide)
  irun [store64_setMem, ea_fr, w1, gpr_setMem, wr_setMem, execBts, h11]
  ho_fin [c60]

theorem handover_code : (handover rot1).1 =
    [.movImm64 .r12 0x100000000, .lea .r13 { base := .r9, index := some .r12 }, .shift .sar .r13 33,
      .lea .r14 { base := .rbp, index := some .r12, scale := 2 }, .shift .sar .r14 34] ++
    ([.store (fr AOLD) .r9, .store (fr BOLD) .rbp] ++
    ([.mov .r15 (.reg .r13), .mov .r12 (.mem (fr GAM64)), .imul .r15 .r12, .alu .add .r15 (.reg .r9),
      .alu32 .and .r15 (.imm 0x7fffffc0)] ++
    ([.mov .r12 (.reg .r14), .mov .rcx (.mem (fr GAM128)), .imul .r12 .rcx, .alu .add .r12 (.reg .rbp),
      .alu32 .and .r12 (.imm 0xffffff80)] ++
    [.mov .r9 (.reg .r15), .mov .rcx (.reg .r12), .bts .rcx .r11, .shift .shr .r15 6,
      .shift .shr .r12 7, .store (fr G0B) .r12]))) := rfl

theorem VFr.trans {s t u : State} (h : VFr s t) (h' : VFr t u) : VFr s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- The hand-over from the first group's `A` (`r9`) and `B` (`rbp`), `γ` in the frame. -/
theorem handover_ok {s : State} (hF : FrameOk s) (h11 : s.gpr .r11 = 60) :
    WP isa (.block (handover rot1).1) s fun s' =>
      let A := s.gpr .r9
      let B := s.gpr .rbp
      let a2 := a2W A (v1W A) (sl s.mem (s.gpr .rsp) GAM64 64)
      let b2 := b2W B (r1W B) (sl s.mem (s.gpr .rsp) GAM128 64)
      s'.gpr .r13 = v1W A ∧ s'.gpr .r14 = r1W B ∧ s'.gpr .r9 = a2 ∧ s'.gpr .r15 = a2 >>> 6 ∧
        s'.gpr .rcx = b2 ||| (1 : BitVec 64) <<< (60 : Nat) ∧ s'.gpr .r12 = b2 >>> 7 ∧
        GKeep [.r9, .rcx, .r12, .r13, .r14, .r15] s s' ∧ VFr s s' ∧ FrameOk s' ∧
        sl s'.mem (s.gpr .rsp) AOLD 64 = A ∧ sl s'.mem (s.gpr .rsp) BOLD 64 = B ∧
        sl s'.mem (s.gpr .rsp) G0B 64 = b2 >>> 7 ∧ SlFr G0B (BOLD + 8) s s' := by
  rw [handover_code, WP.block_append_iff]
  refine (hoA_ok s).mono fun s1 ⟨a13, a14, ak, av, am⟩ => ?_
  have hF1 : FrameOk s1 := by unfold FrameOk; rw [av.2.2.2.2.2, ak .rsp (by decide)]; exact hF
  rw [WP.block_append_iff]
  refine (hoB_ok hF1).mono fun s2 ⟨bk, bv, bm⟩ => ?_
  have hF2 : FrameOk s2 := by unfold FrameOk; rw [bv.2.2.2.2.2, bk .rsp (by decide)]; exact hF1
  rw [WP.block_append_iff]
  refine (hoC_ok hF2).mono fun s3 ⟨c15, ck, cv, cm⟩ => ?_
  have hF3 : FrameOk s3 := by unfold FrameOk; rw [cv.2.2.2.2.2, ck .rsp (by decide)]; exact hF2
  rw [WP.block_append_iff]
  refine (hoD_ok hF3).mono fun s4 ⟨d12, dk, dv, dm⟩ => ?_
  have hF4 : FrameOk s4 := by unfold FrameOk; rw [dv.2.2.2.2.2, dk .rsp (by decide)]; exact hF3
  have h11' : s4.gpr .r11 = 60 := by
    rw [dk .r11 (by decide), ck .r11 (by decide), bk .r11 (by decide), ak .r11 (by decide)]; exact h11
  refine (hoE_ok hF4 h11').mono fun s5 ⟨e9, ecx, e15, e12, ek, ev, em⟩ => ?_
  have sp1 : s1.gpr .rsp = s.gpr .rsp := ak .rsp (by decide)
  have sp2 : s2.gpr .rsp = s.gpr .rsp := (bk .rsp (by decide)).trans sp1
  have sp3 : s3.gpr .rsp = s.gpr .rsp := (ck .rsp (by decide)).trans sp2
  have sp4 : s4.gpr .rsp = s.gpr .rsp := (dk .rsp (by decide)).trans sp3
  have r9_1 : s1.gpr .r9 = s.gpr .r9 := ak .r9 (by decide)
  have bp1 : s1.gpr .rbp = s.gpr .rbp := ak .rbp (by decide)
  have r9_3 : s3.gpr .r9 = s.gpr .r9 := by rw [ck .r9 (by decide), bk .r9 (by decide), r9_1]
  have bp3 : s3.gpr .rbp = s.gpr .rbp := by rw [ck .rbp (by decide), bk .rbp (by decide), bp1]
  have m2 : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ AOLD ∨ BOLD + 8 ≤ o) →
      sl s2.mem (s.gpr .rsp) o n = sl s.mem (s.gpr .rsp) o n := by
    intro o n hn hl ho
    rw [bm, sp1, sl_write _ _ _ hn (by omega) (by decide) (by simp only [AOLD, BOLD] at ho ⊢; omega),
      sl_write _ _ _ hn (by omega) (by decide) (by simp only [AOLD, BOLD] at ho ⊢; omega), am]
  have g64 : sl s2.mem (s2.gpr .rsp) GAM64 64 = sl s.mem (s.gpr .rsp) GAM64 64 := by
    rw [sp2]; exact m2 _ _ (by decide) (by decide) (by decide)
  have g128 : sl s3.mem (s3.gpr .rsp) GAM128 64 = sl s.mem (s.gpr .rsp) GAM128 64 := by
    rw [sp3, cm]; exact m2 _ _ (by decide) (by decide) (by decide)
  have va : s3.gpr .r15 = a2W (s.gpr .r9) (v1W (s.gpr .r9)) (sl s.mem (s.gpr .rsp) GAM64 64) := by
    rw [c15, g64, bk .r9 (by decide), bk .r13 (by decide), a13, r9_1]
  have vb : s4.gpr .r12 = b2W (s.gpr .rbp) (r1W (s.gpr .rbp)) (sl s.mem (s.gpr .rsp) GAM128 64) := by
    rw [d12, g128, bp3, ck .r14 (by decide), bk .r14 (by decide), a14]
  have va4 : s4.gpr .r15 = s3.gpr .r15 := dk .r15 (by decide)
  have k5 : ∀ y, y ∉ [Reg.r9, .rcx, .r12, .r13, .r14, .r15] → s5.gpr y = s.gpr y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
    rw [ek y (by simp [y1, y2, y3, y6]), dk y (by simp [y2, y3]), ck y (by simp [y3, y6]), bk y (by simp),
      ak y (by simp [y3, y4, y5])]
  have sp5 : s5.gpr .rsp = s.gpr .rsp := k5 .rsp (by decide)
  have hV : VFr s s5 := av.trans (bv.trans (cv.trans (dv.trans ev)))
  have hF5 : FrameOk s5 := by unfold FrameOk; rw [ev.2.2.2.2.2, ek .rsp (by decide)]; exact hF4
  have m4 : s4.mem = s2.mem := by rw [dm, cm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, k5, hV, hF5, ?_, ?_, ?_, ?_⟩
  · rw [ek .r13 (by decide), dk .r13 (by decide), ck .r13 (by decide), bk .r13 (by decide), a13]
  · rw [ek .r14 (by decide), dk .r14 (by decide), ck .r14 (by decide), bk .r14 (by decide), a14]
  · rw [e9, va4, va]
  · rw [e15, va4, va]
  · rw [ecx, vb]
  · rw [e12, vb]
  · rw [em, sp4, sl_write _ _ _ (by decide) (by decide) (by decide) (by decide), m4, bm, sp1,
      sl_write _ _ _ (by decide) (by decide) (by decide) (by decide), sl_write_self, r9_1]
  · rw [em, sp4, sl_write _ _ _ (by decide) (by decide) (by decide) (by decide), m4, bm, sp1, sl_write_self, bp1]
  · rw [em, sp4, sl_write_self, vb]
  · intro o n hn hl ho
    rw [em, sp4, sl_write _ _ _ hn (by omega) (by decide) (by simp only [G0B, BOLD] at ho ⊢; omega), m4]
    exact m2 o n hn (by omega) (by simp only [G0B, AOLD, BOLD] at ho ⊢; omega)

end VG.Proof.Weierstrass.X86_64.Inv52
