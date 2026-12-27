module
public import VerifiedGarbage.Proof.Aes.X86.AesNi.Setup

import VerifiedGarbage.Proof.Aes.X86.Ctr32
import VerifiedGarbage.Proof.Aes.X86.AesNi.Data
import VerifiedGarbage.Proof.Gcm.Spec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.X86.RegUpd

@[expose] public section

namespace VG.Proof.Aes.X86.AesNi
open VG VG.X86 VG.X86.RegUpd
open VG.Proof.Aes.X86 (GPre dstP dstR ctrP datP nBlk scrP ctrR scrR retR)

variable {B : Nat}
open VG.Impl.Aes.X86.AesNi (at_ argOp savedRegs)

/-- Restoring the saved GPRs does not write memory; only the final numeric
counter word is written, in big-endian byte order. The scratch pointer comes
from the immutable arguments. -/
theorem restoreCore_ok {to : Bool} {s₀ s : State} (hp : GPre to s₀ B) (saved : Saved s₀ s.mem)
    (edx : s.gpr .edx = ctrP s₀) (ebp : s.gpr .ebp = s₀.gpr .ebp)
    (arg5 : s.mem.readW (argAddr s₀ 5) 32 = scrP s₀)
    (esp : s.gpr .esp = s₀.gpr .esp) (rd : s.rd = s₀.rd) (wr : s.wr = s₀.wr) :
    WP isa (.block Impl.Aes.X86.AesNi.restore) s fun s' =>
      s'.mem = s.mem.writeW (addr (ctrP s₀) 12) (bswap (s.gpr .ebx)) ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s₀.gpr r) := by
  have hc : InRegions s.wr (addr (ctrP s₀) 12) 4 := by
    exact ⟨ctrR s₀, by rw [wr]; exact hp.wC, ctr_contains hp (by decide)⟩
  have he : s.ea (argOp 5) = argAddr s₀ 5 := by
    simp only [State.ea, argOp, at_, argAddr, esp]
  have hin : InRegions (s.rd ++ s.wr) (argAddr s₀ 5) 4 := by
    obtain ⟨r, hr, hc⟩ := hp.rA 5 (.inl (by decide))
    exact ⟨r, by rw [rd]; exact List.mem_append_left _ hr, hc⟩
  rw [show Impl.Aes.X86.AesNi.restore = .mov .eax (.mem (argOp 5)) :: .mov .ecx (.reg .ebx) :: .bswap .ecx ::
    .store (at_ .edx 12) .ecx :: (Spill.restoreCode .eax savedRegs ++ []) from rfl]
  refine Wp.cons (s' := s.setReg .eax (scrP s₀))
    (by simp only [exec, readSrc, State.load32, he, hin, ite_true, arg5, Option.map_some]) ?_
  refine Wp.wp_mov fun s₁ u₁ => Wp.wp_bswap fun s₂ u₂ => ?_
  refine Wp.wp_stm (by rw [u₂.other _ (by decide), u₁.other _ (by decide), gpr_setReg_of_ne _ _ (by decide), edx])
    (by rw [u₂.wr, u₁.wr, wr_setReg]; exact hc) fun s₃ u₃ => ?_
  have hm : s₃.mem = s.mem.writeW (addr (ctrP s₀) 12) (bswap (s.gpr .ebx)) := by
    rw [u₃.mem, u₂.gpr, u₂.mem, u₁.gpr, u₁.mem, gpr_setReg_of_ne _ _ (by decide), mem_setReg]
  have e : s₃.gpr .eax = scrP s₀ := by
    rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), gpr_setReg_self]
  have sv : Saved s₀ s₃.mem := by
    rw [hm]
    exact saved.of_readW fun p h => Mem.readW_writeW_sep (hp.dCB.symm.sep
      (scratch_contains hp (by have := savedRegs_bound p h; omega_using [this])) (ctr_contains hp (by decide))) (by decide)
  have keep : ∀ r, r ≠ .eax → r ≠ .ecx → s₃.gpr r = s.gpr r := fun r h1 h2 => by
    rw [u₃.gpr, u₂.other _ h2, u₁.other _ h2, gpr_setReg_of_ne _ _ h1]
  refine Spill.restore_ok savedRegs (by decide) (fun p h => by
      have := savedRegs_bound p h
      rw [e, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr, rd_setReg, wr_setReg]
      exact inRegions_wr (by rw [wr]; exact scratch_in hp (by omega_using [this])))
    (by rw [e]; exact sv) fun s' r' => WP.block_nil ⟨by rw [r'.mem, hm], fun r hr => ?_⟩
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact r'.regs _ (by decide)
  · exact r'.regs _ (by decide)
  · exact r'.regs _ (by decide)
  · rw [r'.other _ (by decide), keep _ (by decide) (by decide), ebp]
  · rw [r'.other _ (by decide), keep _ (by decide) (by decide), esp]

/-- The complete restore preserves the encrypted data and the return slot,
and advances only the low 32 counter bits. -/
theorem restore_ok {to : Bool} {s₀ s : State} (hp : GPre to s₀ B) (i : Nat)
    (saved : Saved s₀ s.mem) (edx : s.gpr .edx = ctrP s₀) (ebp : s.gpr .ebp = s₀.gpr .ebp)
    (esp : s.gpr .esp = s₀.gpr .esp) (rd : s.rd = s₀.rd) (wr : s.wr = s₀.wr)
    (frame : Frame [dstR to s₀, scrR s₀ B] s₀.mem s.mem)
    (low : s.gpr .ebx = (Spec.Gcm.blockAt s₀.mem ((ctrP s₀).setWidth 64)).extractLsb' 0 32 +
      BitVec.ofNat 32 i) :
    WP isa (.block Impl.Aes.X86.AesNi.restore) s fun s' =>
      abiPreserved s₀ s' ∧
      Spec.Gcm.blockAt s'.mem ((ctrP s₀).setWidth 64) =
        Nat.repeat Spec.Gcm.inc32 i (Spec.Gcm.blockAt s₀.mem ((ctrP s₀).setWidth 64)) ∧
      Spec.Gcm.blocksAt s'.mem ((dstP to s₀).setWidth 64) (nBlk s₀) =
        Spec.Gcm.blocksAt s.mem ((dstP to s₀).setWidth 64) (nBlk s₀) ∧
      Frame [ctrR s₀, dstR to s₀, scrR s₀ B] s₀.mem s'.mem ∧
      Frame [ctrR s₀] s.mem s'.mem := by
  have arg5 : s.mem.readW (argAddr s₀ 5) 32 = scrP s₀ :=
    frame.readW (arg_contains hp (.inl (by decide))) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.aD
      · exact hp.aB) (by decide)
  refine WP.mono (restoreCore_ok hp saved edx ebp arg5 esp rd wr) fun s' ⟨mem, regs⟩ => ?_
  have f : Frame [ctrR s₀, dstR to s₀, scrR s₀ B] s₀.mem s'.mem := by
    rw [mem]
    exact (frame.mono (fun r hr => List.mem_cons_of_mem _ hr)).writeW
      List.mem_cons_self _ (ctr_contains hp (by decide))
  have fstore : Frame [ctrR s₀] s.mem s'.mem := by
    rw [mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (ctr_contains hp (by decide))
  refine ⟨⟨regs, ?_⟩, ?_, ?_, f, fstore⟩
  · exact f.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.rC
      · exact hp.rD
      · exact hp.rB) (by decide)
  · apply VG.Proof.Aes.X86.ctr_after hp.fC (N := BitVec.ofNat 32 i) rfl
    · intro k hk
      rw [mem]
      change (s.mem.write (addr (ctrP s₀) 12) 4 (bswap (s.gpr .ebx))) (addr (ctrP s₀) k) = _
      rw [Mem.write_apply]
      · rw [addr_eq (by have hc := hp.fC; omega_using [hk, hc])]
        exact frame.bytes (R := ctrR s₀) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hp.dCD
          · exact hp.dCB) (by change 16 ≤ 2 ^ 64; decide) (by change k < 16; omega_using [hk])
      · rw [addr_eq (by have hc := hp.fC; omega_using [hk, hc]), addr_eq (by have hc := hp.fC; omega_using [hc])]
        exact (Offset.sep_base ((ctrP s₀).setWidth 64) (n := 12) (e := 12) (k := 4)
          (by decide) (by decide)) _ (by rw [Mem.sub_ofNat_toNat _ (by omega_using [hk])]; exact hk)
    · rw [mem, Mem.readW_writeW_self32, low, ← VG.Proof.Aes.X86.icb_lo _ hp.fC]
  · unfold Spec.Gcm.blocksAt
    refine List.map_congr_left fun j hj => Proof.Gcm.blockAt_congr fun k hk => ?_
    have bound := List.mem_range.mp hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fstore.bytes (R := dstR to s₀) (fun r hr => by
      simp only [List.mem_singleton] at hr
      subst r; exact hp.dCD.symm) (by change 16 * nBlk s₀ ≤ 2 ^ 64; have hf := hp.fD; omega_using [hf])
      (by change 16 * j + k < 16 * nBlk s₀; omega_using [hk, bound])

end VG.Proof.Aes.X86.AesNi
