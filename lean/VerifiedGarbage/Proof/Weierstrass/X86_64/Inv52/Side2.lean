module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Side1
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
      s'.gpr .r9 = s.gpr .r15 ∧ s'.gpr .rcx = s.gpr .r12 ||| (1 : BitVec 64) <<< (60 : Nat) ∧ GKeep [.r9, .rcx, .r12, .r15] s s' ∧
        VFr s s' ∧ s'.mem = s.mem.writeW (s.gpr .rsp + BitVec.ofNat 64 G0B) (s.gpr .r12 >>> 7) := by
  unfold FrameOk at hF
  have w1 := fr_wr hF (o := G0B) (k := 8) (by decide)
  irun [store64_setMem, ea_fr, w1, gpr_setMem, wr_setMem, execBts, h11]
  ho_fin [c60]

end VG.Proof.Weierstrass.X86_64.Inv52
