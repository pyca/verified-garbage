module

public import VerifiedGarbage.Proof.Rsa.X86.PrivTail
public import VerifiedGarbage.Proof.Rsa.X86.PrivReleaseTiming
import VerifiedGarbage.Proof.Rsa.X86.PrivCompareBuffer
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! # Fault checking and private release reveal no secret-dependent trace -/

@[expose] public section
namespace VG.Proof.Rsa.X86.PrivChecked
open VG VG.X86 VG.Impl.Rsa.X86.PrivChecked VG.Proof.Bignum.X86 VG.Proof.Dsa.X86

structure CompareReady (dst tmp xp : BitVec 32) (k : Nat) (s : State) : Prop where
  input : TailInput dst tmp xp k s
  first : s.gpr .esi = dst
  second : s.gpr .edi = xp
  count : s.gpr .ecx = BitVec.ofNat 32 k
  good : s.gpr .ebx = (0 : BitVec 32).rotateRight 1 ∨ s.gpr .ebx = (1 : BitVec 32).rotateRight 1

theorem compareArgs_ready (s : State) {dst tmp xp : BitVec 32} {k : Nat} (h : TailInput dst tmp xp k s) :
    WP isa (.block compareArgs) s (CompareReady dst tmp xp k) := by
  refine WP.mono (compareArgs_ok s h.args) ?_
  rintro t ⟨first, second, count, good, mem, rest⟩
  refine ⟨h.of_mem mem rest (rest.1 .esp (by decide)), first.trans h.release.output, second.trans h.input, count.trans h.release.count, ?_⟩
  rw [good]
  rcases successBits_cases (s.gpr .eax) (s.mem.readW (addr (s.gpr .esp) crtStatusOffset) 32)
    (s.mem.readW (addr (s.gpr .esp) precomputeStatusOffset) 32) with hz | ho
  · left; rw [hz]
  · right; rw [ho]

theorem comparison_ready (s : State) {dst tmp xp : BitVec 32} {k : Nat} (h : CompareReady dst tmp xp k s) :
    WP isa (compareBytes .ebx) s (ReleaseState dst tmp k) := by
  have outRead : InRegions (s.rd ++ s.wr) (byteAddr dst) k := by
    obtain ⟨r, hr, hc⟩ := h.input.release.outputWrite
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  refine WP.mono (compareBufferP_ok s h.input.release.positive h.input.release.countFit h.input.release.outputFit
    h.input.inputFit outRead h.input.inputRead h.first h.second h.count) ?_
  rintro t ⟨⟨d, dlt, dv, dz⟩, mem, rest⟩
  let e := decide (Spec.Rsa.bytesAt s.mem (byteAddr dst) k = Spec.Rsa.bytesAt s.mem (byteAddr xp) k)
  have de : d = 0 ↔ e = true := by simpa only [e, decide_eq_true_eq] using dz
  refine ⟨h.input.release.of_mem mem rest (rest.1 .esp (by decide)), ?_⟩
  rcases h.good with hz | ho
  · exact ⟨false, e, d, dlt, by rw [dv, hz]; rfl, de⟩
  · exact ⟨true, e, d, dlt, by rw [dv, ho]; rfl, de⟩

theorem compareArgs_relCT : RelCT isa (VG.X86.Taint.Agree (τr [.esp])) (.block compareArgs)
    (VG.X86.Taint.Agree (τr [.esp])) := checkedBlockInvariant rfl rfl

theorem tail_relCT {dst tmp xp : BitVec 32} {k : Nat} :
    RelCT isa (fun s t => TailInput dst tmp xp k s ∧ TailInput dst tmp xp k t ∧ s.gpr .esp = t.gpr .esp)
      tail (fun _ _ => True) := by
  intro s t tr ur sf tf H E F
  rcases H with ⟨hs, ht, sp⟩
  cases E with
  | seq E1 E2 =>
    cases F with
    | seq F1 F2 =>
      obtain ⟨T1, A⟩ := compareArgs_relCT _ _ _ _ _ _ (sp_agree sp) E1 F1
      have us := wp_result (compareArgs_ready s hs) E1
      have ut := wp_result (compareArgs_ready t ht) F1
      have B := loop_agree (A.rf.1 .esp (by decide))
        (us.first.trans ut.first.symm) (us.second.trans ut.second.symm) (us.count.trans ut.count.symm)
      cases E2 with
      | seq E3 E4 =>
        cases F2 with
        | seq F3 F4 =>
          obtain ⟨T2, C⟩ := compareBytes_relCT _ _ _ _ _ _ B E3 F3
          have vs := wp_result (comparison_ready _ us) E3
          have vt := wp_result (comparison_ready _ ut) F3
          have T3 := (release_relCT _ _ _ _ _ _ ⟨vs, vt, C.rf.1 .esp (by decide)⟩ E4 F4).1
          exact ⟨by rw [T1, T2, T3], trivial⟩

end VG.Proof.Rsa.X86.PrivChecked
