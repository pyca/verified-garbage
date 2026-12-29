module

import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Impl.Bignum.Arm.PdFn
public import VerifiedGarbage.Proof.Bignum.Arm.CallOp
public import VerifiedGarbage.Proof.Bignum.Arm.PdChecked
public import VerifiedGarbage.Proof.Bignum.Arm.PdInput
public import VerifiedGarbage.Proof.Rsa.Contract
import VerifiedGarbage.Impl.Bignum.Arm.WideMul
import VerifiedGarbage.Proof.Bignum.Arm.ExportEncoding
import VerifiedGarbage.Proof.Bignum.Arm.PcDimensions
import VerifiedGarbage.Proof.Bignum.Arm.PdBody
import VerifiedGarbage.Proof.Bignum.Arm.PdBodyCT
import VerifiedGarbage.Proof.Bignum.Arm.PdEntryCT
import VerifiedGarbage.Proof.Bignum.Arm.PdEntryReady
import VerifiedGarbage.Proof.Bignum.Arm.PublicWritten
import VerifiedGarbage.Proof.Bignum.Arm.StackCT
import VerifiedGarbage.Proof.Bignum.ExportEncoding
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.PublicWritten
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.TCB.Arm.Isa
import VerifiedGarbage.TCB.Arm.Target


/-! # Checked public RSA satisfies its shared contract under AAPCS -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm

theorem pd_contract_pre (s : State) (h : (Proof.Rsa.publicPrecomputedCheckedContract abi 104).pre s) :
    PdFnInput (stackArg s 4) (s.gpr .r0) (s.gpr .r2) (stackArg s 0) (stackArg s 2)
      (stackArg s 5).toNat (s.gpr .r1).toNat (stackArg s 1).toNat
      (s.mem.read (State.addr (s.gpr .r2)) (8 * Spec.Rsa.modulusWords (s.gpr .r1).toNat)).toNat
      (s.mem.read (VG.Proof.Mont.off (State.addr (s.gpr .r2)) (8 * Spec.Rsa.modulusWords (s.gpr .r1).toNat)) (8 * Spec.Rsa.modulusWords (s.gpr .r1).toNat)).toNat
      (Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 0)) (stackArg s 1).toNat)
      (Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 2)) (s.gpr .r1).toNat) s := by
  sig_pre [Proof.Rsa.publicPrecomputedCheckedContract, Proof.Rsa.publicPrecomputedSig, abi, argRegs, reduceClassify, Loc.val, State.addr] at h
  have argAddr : stackArgAddr s 0 = State.addr s.sp := by simp [stackArgAddr]
  rw [argAddr] at h
  obtain ⟨stackFit, argFit, rd, wr, _, _, _, outWs, _, nWs, eWs, xWs, wsArgs,
    stackOut, stackN, stackE, stackX, stackWs, stackArgs, outFit, nFit, eFit, xFit, wsFit,
    valid, preLen, inputLen, ePositive, eLen, space⟩ := h
  rw [preLen] at rd nWs stackN nFit
  have preSize : Spec.Rsa.precomputedWords (s.gpr .r1).toNat * 8 = 16 * Spec.Rsa.modulusWords (s.gpr .r1).toNat := by
    simp only [Spec.Rsa.precomputedWords]; omega_arith
  rw [preSize] at rd nWs stackN nFit
  rw [inputLen] at rd xWs stackX xFit
  have fit56 : 56 ≤ s.sp.toNat := by omega_arith
  have frame : FrameStack.belowA s.sp 56 = ⟨State.addr s.sp - BitVec.ofNat 64 56, 56⟩ := by
    unfold FrameStack.belowA
    rw [FrameStack.addr_sub' fit56]
  have frame104 : FrameStack.belowA s.sp 104 = ⟨State.addr s.sp - BitVec.ofNat 64 104, 104⟩ := by
    unfold FrameStack.belowA
    rw [FrameStack.addr_sub' stackFit]
  have sub : Region.Sub ⟨State.addr s.sp - BitVec.ofNat 64 56, 56⟩ ⟨State.addr s.sp - BitVec.ofNat 64 104, 104⟩ := by
    rw [← frame, ← frame104]; exact FrameStack.belowA_sub (by decide) stackFit
  simp only [State.addr] at sub
  refine ⟨⟨?_, ?_⟩, valid.1, valid.2, space, ePositive, eLen,
    nFit, ?_, rfl, rfl, ⟨eFit, ?_, rfl⟩, ⟨xFit, ?_, rfl⟩, outFit, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, ?_, fit56, argFit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, stackFit, ?_, ?_, ?_⟩
  · simpa only [Nat.mul_comm] using wsFit
  · rw [wr]; simp [State.addr, Nat.mul_comm]
  · exact ⟨_, List.mem_append_left _ (by rw [rd]; simp [State.addr]), Region.contains_self _ _⟩
  · exact ⟨_, List.mem_append_left _ (by rw [rd]; simp [State.addr]), Region.contains_self _ _⟩
  · exact ⟨_, List.mem_append_left _ (by rw [rd]; simp [State.addr]), Region.contains_self _ _⟩
  · exact ⟨_, by rw [wr]; exact List.mem_cons_self, Region.contains_self _ _⟩
  · simpa only [State.addr, Nat.mul_comm] using nWs
  · simpa only [State.addr, Nat.mul_comm] using eWs
  · simpa only [State.addr, Nat.mul_comm] using xWs
  · simpa only [State.addr, Nat.mul_comm] using outWs.symm
  · simp
  · exact ⟨_, List.mem_append_left _ (by rw [rd]; simp [State.addr]), Region.contains_self _ _⟩
  · unfold stackArg stackArgAddr
    rw [addr_add (by omega_arith : s.sp.toNat + 4 * 4 < 2 ^ 32)]
  · simp only [stackArg, argAddr]
  · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    unfold stackArg stackArgAddr
    rw [addr_add (by omega_arith : s.sp.toNat + 4 * 1 < 2 ^ 32)]
  · unfold stackArg stackArgAddr
    rw [addr_add (by omega_arith : s.sp.toNat + 4 * 2 < 2 ^ 32)]
  · rw [frame]; simpa only [State.addr, Nat.mul_comm] using stackWs.sub_left sub
  · simpa only [State.addr, Nat.mul_comm] using wsArgs.symm
  · rw [frame]; simpa only [State.addr] using stackN.sub_left sub
  · rw [frame]; simpa only [State.addr] using stackE.sub_left sub
  · rw [frame]; simpa only [State.addr] using stackX.sub_left sub
  · rw [frame]; simpa only [State.addr] using stackOut.sub_left sub
  · rw [frame]; simpa only [State.addr] using stackArgs.sub_left sub
  · rw [frame104]; simpa only [State.addr, Nat.mul_comm] using stackWs
  · rw [frame104]; simpa only [State.addr] using stackE
  · rw [frame104]; simpa only [State.addr] using stackX

theorem pd_contract_length (s : State) (h : (Proof.Rsa.publicPrecomputedCheckedContract abi 104).pre s) :
    (s.gpr .r3).toNat = 2 * Spec.Rsa.modulusWords (s.gpr .r1).toNat := by
  sig_pre [Proof.Rsa.publicPrecomputedCheckedContract, Proof.Rsa.publicPrecomputedSig, abi, argRegs, reduceClassify, Loc.val, State.addr] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, preLen, _⟩ := h
  exact preLen

end VG.Proof.Bignum.Arm

end

/-! # The callable checked public RSA operation leaks only public arguments, modulus, and exponent -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm

theorem pdFn_ct (A : CallOp) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb1 xb2 : List Byte} :
    RelCT isa (fun s t => PdFnInput base dst np ep xp len k eLen N R eb xb1 s ∧
      PdFnInput base dst np ep xp len k eLen N R eb xb2 t ∧ s.sp = t.sp)
      (PdFn.code A.op) (fun _ _ => True) := by
  unfold PdFn.code
  apply RelCT.frame (fun _ _ h => h.2.2)
  intro s t tr1 tr2 u v hp e1 e2
  obtain ⟨s0, t0, ⟨hs, ht, sp⟩, ps, pt⟩ := hp
  have ps' := push_pushed
    (rs := [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .lr]) (by decide) hs.stackFit
  have pt' := push_pushed
    (rs := [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .lr]) (by decide) ht.stackFit
  have es : pcPushed s0 = s := Option.some.inj (ps'.symm.trans ps)
  have et : pcPushed t0 = t := Option.some.inj (pt'.symm.trans pt)
  subst s; subst t
  cases e1 with
  | seq entry1 tail1 =>
    cases e2 with
    | seq entry2 tail2 =>
      obtain ⟨trace, sp'⟩ := pdEntry_ct _ _ _ _ _ _ (by simp only [pcPushed, pushed_sp, sp]) entry1 entry2
      obtain ⟨_, s1, run1, ready1, _, _, _⟩ := pd_entry_ready s0 hs
      obtain ⟨_, t1, run2, ready2, _, _, _⟩ := pd_entry_ready t0 ht
      obtain ⟨-, rfl⟩ := Exec.det entry1 run1
      obtain ⟨-, rfl⟩ := Exec.det entry2 run2
      have body := relCT_keep_sp
        (pdBody_ct A (base := base) (dst := dst) (np := np) (ep := ep) (xp := xp)
          (len := len) (k := k) (eLen := eLen) (N := N) (R := R) (eb := eb) (xb1 := xb1) (xb2 := xb2))
        (fun _ _ h => h.2.2)
      have restore : RelCT isa (fun s t => s.sp = t.sp) (.block PcFn.restore) (fun s t => s.sp = t.sp) :=
        stackLoads_ct pcCalleeSaved
      obtain ⟨tailTrace, _⟩ := body.seq restore _ _ _ _ _ _ ⟨ready1, ready2, sp'⟩ tail1 tail2
      exact ⟨by rw [trace, tailTrace], trivial⟩

end VG.Proof.Bignum.Arm

end

/-! # The packed-key result implies the shared, modulus-quantified RSA postcondition -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Proof.Mont

theorem pdOutput_written {s t : State} {dst pp : BitVec 32} {k : Nat} {nb eb xb : List Byte}
    (hk : 64 ≤ k) (hl : nb.length = k)
    (pre : Spec.Rsa.publicPrecompute nb = some (Spec.Rsa.wordsAt s.mem (State.addr pp) (2 * Spec.Rsa.modulusWords k)))
    (result : if Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb) then
      PdOutput dst k (s.mem.read (State.addr pp) (8 * Spec.Rsa.modulusWords k)).toNat
        (s.mem.read (off (State.addr pp) (8 * Spec.Rsa.modulusWords k)) (8 * Spec.Rsa.modulusWords k)).toNat eb xb t
      else t.gpr .r0 = 0 ∧ Spec.Rsa.bytesAt t.mem (State.addr dst) k = List.replicate k 0) :
    Spec.Rsa.written t.mem (State.addr dst) k (t.gpr .r0) (Spec.Rsa.publicOpChecked nb eb xb) := by
  obtain ⟨valid, modulus, r2⟩ := VG.Proof.Bignum.pre_of_some hl hk pre
  have first : (s.mem.read (State.addr pp) (8 * Spec.Rsa.modulusWords k)).toNat = Spec.Rsa.os2ip nb := by
    have read := read_eq_wv s.mem (State.addr pp) 0 (Spec.Rsa.modulusWords k)
    simp only [off, BitVec.add_zero] at read
    exact read.trans modulus
  have second : (s.mem.read (off (State.addr pp) (8 * Spec.Rsa.modulusWords k)) (8 * Spec.Rsa.modulusWords k)).toNat =
      2 ^ (128 * Spec.Rsa.modulusWords k) % Spec.Rsa.os2ip nb :=
    (read_eq_wv _ _ _ _).trans r2
  by_cases exponent : Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb) = true
  · simp only [exponent, ite_true] at result
    rw [first, second] at result
    obtain ⟨odd, large, _⟩ := VG.Proof.Bignum.valid_facts valid hk
    have positive : 0 < Spec.Rsa.os2ip nb := by omega_using [odd]
    have accepted : pdAccepted (Spec.Rsa.os2ip nb) (2 ^ (128 * Spec.Rsa.modulusWords k) % Spec.Rsa.os2ip nb) = true := by
      simp only [pdAccepted, decide_eq_true large, decide_eq_true (Nat.mod_lt _ positive), decide_eq_true odd, Bool.and_true]
    have bound : Spec.Rsa.os2ip nb < 2 ^ (8 * k) := by
      have h := VG.Proof.Bignum.os2ip_lt nb
      rw [hl, VG.Proof.Bignum.pow256_eq] at h
      exact h
    obtain ⟨bytes, status⟩ := result accepted rfl bound
    exact publicOutput_written hl valid exponent bytes status
  · have invalid : Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb) = false := by simpa using exponent
    simp only [invalid, Bool.false_eq_true, ite_false] at result
    have failed : Spec.Rsa.publicOpChecked nb eb xb = none := by simp [Spec.Rsa.publicOpChecked, invalid]
    rw [failed]
    exact result
end VG.Proof.Bignum.Arm

end

/-! # Callable ARMv7 checked public RSA preserves AAPCS and implements the shared result -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont

theorem pdFn_ok (A : CallOp) (hfp : noFp (PdFn.code A.op) = true) (s : State) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb : List Byte}
    (h : PdFnInput base dst np ep xp len k eLen N R eb xb s) :
    WP isa (PdFn.code A.op) s fun t => abiPreserved s t ∧
      (if Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb) then PdOutput dst k N R eb xb t
       else t.gpr .r0 = 0 ∧ Spec.Rsa.bytesAt t.mem (State.addr dst) k = List.replicate k 0) := by
  refine WP.of_fp hfp ?_
  unfold PdFn.code
  refine WP.frame (by decide) h.stackFit (by decide) ?_
  rw [WP.seq_iff]
  refine WP.mono (pd_entry_ready s h) ?_
  rintro u ⟨ready, _, savedU, restU⟩
  rw [WP.seq_iff]
  refine WP.mono (pdBody_ok A u ready) ?_
  rintro v ⟨result, frameV, restV⟩
  have spV : v.sp = s.sp - BitVec.ofNat 32 56 := restV.sp.trans restU.sp
  have wrV : v.wr = (pcPushed s).wr := restV.wr.trans restU.wr
  have saved : Spill.Saved v.mem (State.addr v.sp) s.gpr pcCalleeSaved := by
    rw [restV.sp]
    apply public_callee_saved savedU frameV ready.buffers.call.fit
    · rw [restU.sp]; exact h.stackWorkspace
    · rw [restU.sp]; exact h.stackOutput
  have fit : v.sp.toNat + 56 ≤ 2 ^ 32 := by
    rw [spV, FrameStack.sub_toNat' h.stackFit]
    have := s.sp.isLt
    omega_using []
  have read : InRegions (v.rd ++ v.wr) (State.addr v.sp) 56 := by
    refine ⟨⟨State.addr v.sp, 56⟩, List.mem_append_right _ ?_, Region.contains_self _ _⟩
    rw [wrV, spV]
    exact List.mem_cons_self
  refine WP.mono (pc_restore_ok v s.gpr fit read saved) ?_
  rintro t ⟨restored, memT, restT⟩ ml ul hfl
  have ret : t.gpr .r0 = v.gpr .r0 := restT.gpr .r0 (by decide)
  refine fun hfp => ⟨⟨?_, ?_⟩, ?_⟩
  · intro r hr
    have ne : r ≠ .r12 := by intro he; subst r; simp [preserved] at hr
    rw [popped_gpr ne]
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact restored (.r4, 16) (by decide)
    · exact restored (.r5, 20) (by decide)
    · exact restored (.r6, 24) (by decide)
    · exact restored (.r7, 28) (by decide)
    · exact restored (.r8, 32) (by decide)
    · exact restored (.r9, 36) (by decide)
    · exact restored (.r10, 40) (by decide)
    · exact hfp
    · exact restored (.lr, 52) (by decide)
  · rw [popped_sp, restT.sp, spV]
    exact BitVec.sub_add_cancel _ _
  · have kFit : k < 2 ^ 64 := by have := h.maxLength; omega_using [this]
    have outEq : Spec.Rsa.bytesAt ml (State.addr dst) k = Spec.Rsa.bytesAt t.mem (State.addr dst) k :=
      rsa_bytes_frame hfl kFit (by
        intro r hr; simp only [List.mem_singleton] at hr; subst r; exact h.stackOutput.symm)
    unfold PdOutput at result ⊢
    dsimp only
    simp only [popped_gpr (by decide : Reg.r0 ≠ .r12), outEq, memT, ret]
    exact result

end VG.Proof.Bignum.Arm
