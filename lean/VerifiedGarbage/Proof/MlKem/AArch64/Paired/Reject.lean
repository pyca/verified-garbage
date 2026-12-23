module

public import VerifiedGarbage.Impl.MlKem.AArch64.Paired
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Segment
public import VerifiedGarbage.Proof.Sha3.AArch64.Sums
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof

/-! # Reject the first three paired SHAKE128 blocks -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Paired
open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Impl.MlKem.AArch64

def rejectEntry (buf out : Nat) : List Instr := ptrTo .x3 .x27 out ++
  [.addImm .x .x2 .x19 buf,.movz .x .x4 256 0,.movz .x .x5 168 0]

theorem rejectEntry_ok (s : State) {buf out : Nat} (hb : buf<4096) (ho : out<65536)
    {B : Nat → Byte} (hp : Rej8.EnvW 168 B (s.gpr .x19+BitVec.ofNat 64 buf)
      (s.gpr .x27+BitVec.ofNat 64 out) s) (hc : Rej8.Constants s) :
    WP isa (.block (rejectEntry buf out)) s fun u =>
      Only [.x2,.x3,.x4,.x5] s u ∧
      Rej8.EntryW [] 168 B (s.gpr .x19+BitVec.ofNat 64 buf) (s.gpr .x27+BitVec.ofNat 64 out) u := by
  have hw : WP isa (.block (rejectEntry buf out)) s fun u =>
      Only [.x2,.x3,.x4,.x5] s u ∧
      u.gpr .x2=s.gpr .x19+BitVec.ofNat 64 buf ∧
      u.gpr .x3=s.gpr .x27+BitVec.ofNat 64 out ∧
      (u.gpr .x4).toNat=256 ∧ (u.gpr .x5).toNat=168 := by
    refine wp_ptrTo (by decide) ho fun a ha ea => wp_addImm hb fun b hb eb =>
      wp_movz fun c hc ec => wp_movz fun u hu eu => wp_nil ?_
    refine ⟨(((ha.trans hb).trans hc).trans hu).mono (by decide),?_,?_,?_,?_⟩
    · rw [hu.get .x2,hc.get .x2,eb,ha.get .x19]
    · rw [hu.get .x3,hc.get .x3,hb.get .x3,ea]
    · rw [hu.get .x4,ec]; rfl
    · rw [eu]; rfl
  have hnov : (rejectEntry buf out).all (fun i => !writesV i)=true := by
    unfold rejectEntry ptrTo
    split <;> rfl
  refine WP.mono (WP.keepV hnov hw) fun u ⟨⟨hk,x2,x3,x4,x5⟩,hv⟩ => ⟨hk,?_⟩
  refine ⟨hp.transfer hk.mem hk.rd hk.wr (hk.get .x16),?_,by simp,
    fun _ h => False.elim (Nat.not_lt_zero _ h),x2,?_,x4,x5⟩
  · exact ⟨by rw [hv]; exact hc.index,by rw [hv]; exact hc.mask,
      by simpa only [hv] using hc.q,by simpa only [hv] using hc.weights⟩
  · simpa only [List.length_nil,cAddr,Nat.mul_zero,ptr_zero] using x3

structure RejectPostW (B : Nat → Byte) (aP : Addr) (flag : Reg) (s u : State) : Prop where
  keep : Keep (flag::[.x0,.x2,.x3,.x4,.x5,.x6,.x7,.x15]) s u
  frame : Frame [polyRegion aP] s.mem u.mem
  coeffs : Rej8.CoeffsW u.mem aP (sampleAfter [] B 168)
  x3 : u.gpr .x3=cAddr true aP (sampleAfter [] B 168).length
  x4 : (u.gpr .x4).toNat=256-(sampleAfter [] B 168).length
  flagValue : (u.gpr flag).toNat=if (sampleAfter [] B 168).length=256 then 1 else 0

theorem reject_ok (s : State) {buf out : Nat} (hb : buf<4096) (ho : out<65536)
    {flag : Reg} (hf : flag≠.x3 ∧ flag≠.x4)
    {B : Nat → Byte} (hp : Rej8.EnvW 168 B (s.gpr .x19+BitVec.ofNat 64 buf)
      (s.gpr .x27+BitVec.ofNat 64 out) s) (hc : Rej8.Constants s) :
    WP isa (Impl.MlKem.AArch64.Paired.reject buf out flag) s
      (RejectPostW B (s.gpr .x27+BitVec.ofNat 64 out) flag s) := by
  refine WP.seq (WP.mono (rejectEntry_ok s hb ho hp hc) fun a ⟨ha,he⟩ => ?_)
  refine WP.seq (WP.mono (Rej8.segment_ok he (by decide) (by decide)) fun b hb => ?_)
  refine wp_mov fun u hu eu => wp_nil ?_
  refine ⟨((ha.keep.trans hb.keep).trans hu.keep).mono (by simp),?_,?_,?_,?_,?_⟩
  · rw [hu.mem,←ha.mem]; exact hb.acc.frame
  · rw [hu.mem]; exact hb.acc.coeffs
  · rw [hu.get .x3 (by simpa using hf.1.symm),hb.acc.x3]
  · rw [hu.get .x4 (by simpa using hf.2.symm),hb.acc.x4]
  · rw [eu,hb.status]

end VG.Proof.MlKem.AArch64.Paired
