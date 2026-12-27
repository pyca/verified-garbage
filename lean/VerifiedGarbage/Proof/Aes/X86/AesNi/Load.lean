module

public import VerifiedGarbage.Proof.Aes.X86.AesNi.Counters
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.X86.RegUpd
public import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp

@[expose] public section

namespace VG.Proof.Aes.X86.AesNi
open VG.X86 VG.X86.RegUpd
open VG.Impl.Aes.X86.AesNi (at_ argOp ctrLoad)

/-- Reload the cached prefix through the scratch pointer from the immutable
arguments, make any distinct lanes, and restore the public schedule pointer
from them. -/
theorem ctrLoad_ok (regs : List XReg) (s : State) (hnd : regs.Nodup)
    (h7 : .xmm7 ∉ regs) {P : BitVec 32}
    (h5 : InRegions (s.rd ++ s.wr) (s.ea (argOp 5)) 4)
    (hP : s.mem.readW (s.ea (argOp 5)) 32 = P)
    (hp : InRegions (s.rd ++ s.wr) (addr P 16) 16)
    (ha : InRegions (s.rd ++ s.wr) (s.ea (argOp 0)) 4) :
    WP isa (.block (ctrLoad regs)) s fun s' =>
      (∀ k (h : k < regs.length), s'.xmm regs[k] = counterLane
        (s.gpr .ebx + BitVec.ofNat 32 k) (s.mem.readW (addr P 16) 128)) ∧
      s'.gpr .ebx = s.gpr .ebx + BitVec.ofNat 32 regs.length ∧
      s'.gpr .eax = s.mem.readW (s.ea (argOp 0)) 32 ∧
      CounterFrame (.xmm7 :: regs) s s' := by
  rw [ctrLoad, WP.block_append_iff, WP.block_append_iff]
  rw [WP.block_cons_iff]
  refine ⟨s.setReg .eax P, by
    simp only [isa, exec, readSrc, State.load32, h5, hP, ite_true, Option.map_some], ?_⟩
  have e₀ : (s.setReg .eax P).ea (at_ .eax 16) = addr P 16 := by
    rw [ea_mk]; simp only [at_, gpr_setReg_self]
  rw [WP.block_cons_iff]
  refine ⟨(s.setReg .eax P).setXmm .xmm7 (s.mem.readW (addr P 16) 128), by
    simp only [isa, exec, State.load128, e₀, rd_setReg, wr_setReg, mem_setReg, hp, ite_true,
      Option.map_some], ?_⟩
  rw [WP.block_nil_iff]
  refine WP.mono (counters_ok regs _ hnd h7) fun s₁ ⟨hv, hc, hf⟩ => ?_
  have ea : s₁.ea (argOp 0) = s.ea (argOp 0) := by
    rw [ea_mk, ea_mk]
    change addr (s₁.gpr .esp) 4 = addr (s.gpr .esp) 4
    rw [hf.gpr .esp (by decide) (by decide), gpr_setXmm, gpr_setReg_of_ne _ _ (by decide)]
  have ha₁ : InRegions (s₁.rd ++ s₁.wr) (s₁.ea (argOp 0)) 4 := by
    rw [ea, hf.rd, hf.wr, rd_setXmm, wr_setXmm, rd_setReg, wr_setReg]
    exact ha
  rw [WP.block_cons_iff]
  refine ⟨s₁.setReg .eax (s₁.mem.readW (s₁.ea (argOp 0)) 32), by
    simp only [isa, exec, readSrc, State.load32, ha₁, ite_true, Option.map_some], ?_⟩
  apply WP.block_nil
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [xmm_setReg, hv k hk, gpr_setXmm, gpr_setReg_of_ne _ _ (by decide), xmm_setXmm_self]
  · rw [gpr_setReg_of_ne _ _ (by decide), hc, gpr_setXmm, gpr_setReg_of_ne _ _ (by decide)]
  · rw [gpr_setReg_self, ea, hf.mem, mem_setXmm, mem_setReg]
  · refine ⟨fun r h1 h2 => ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · rw [gpr_setReg_of_ne _ _ h1, hf.gpr r h1 h2, gpr_setXmm, gpr_setReg_of_ne _ _ h1]
    · rw [mem_setReg, hf.mem, mem_setXmm, mem_setReg]
    · rw [rd_setReg, hf.rd, rd_setXmm, rd_setReg]
    · rw [wr_setReg, hf.wr, wr_setXmm, wr_setReg]
    · simp only [List.mem_cons, not_or] at hr
      rw [xmm_setReg, hf.xmm r hr.2, xmm_setXmm_of_ne _ _ hr.1, xmm_setReg]

end VG.Proof.Aes.X86.AesNi
