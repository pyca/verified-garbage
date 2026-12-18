module

public import VerifiedGarbage.Proof.Sha3.X86.Permute
public import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Sha3.Stream

-- separate module: the SHAKE `thash4`'s proof is split in a chain of modules, so that a change rebuilds only the modules after it

/-!
# A call of `vg_keccak_f1600` whose state and working space lie in larger regions

`Proof.Sha3.X86.permuteCall_ok`, for a state and a working space each within
a writable region, rather than one: the state and the 512 bytes after `C`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86

open VG VG.X86
open VG.Proof.Sha3.X86 (reg32 within permute_verified permute_nosp permute_stack)
open VG.Spec.Sha3 (stateAt keccakF)

/-- `r` lies within one of the regions `rs`. -/
def WithinOne (r : Region) (rs : List Region) : Prop :=
  ∃ r' ∈ rs, ∃ o, r.base = r'.base + BitVec.ofNat 64 o ∧ o + r.len ≤ r'.len

/-- The callee's precondition, for `vg_keccak_f1600(st, scr)` on the state at
`S` with the 512 bytes at `C` as its working space, `esp` at `E`. -/
theorem permute_callPre {st scr : Reg} (hst : st ≠ .esp) (hscr : scr ≠ .esp) {s : State}
    {S C E : BitVec 32} (hesp : s.gpr .esp = E) (hS : s.gpr st = S) (hC : s.gpr scr = C)
    (hE : 12 ≤ E.toNat) (fS : S.toNat + 200 ≤ 2 ^ 32) (fC : C.toNat + 512 ≤ 2 ^ 32)
    (d : (reg32 S 200).Disjoint (reg32 C 512)) (dS : (below E 12).Disjoint (reg32 S 200))
    (dC : (below E 12).Disjoint (reg32 C 512)) (wS : WithinOne (reg32 S 200) s.wr)
    (wC : WithinOne (reg32 C 512) s.wr) :
    CallPre Proof.Sha3.permuteX86 [scr, st] [⟨(E - BitVec.ofNat 32 8).setWidth 64, 8⟩] [reg32 S 200, reg32 C 512] s := by
  obtain fit : 4 * [scr, st].length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain hrs : Reg.esp ∉ [scr, st] := by simp [Ne.symm hst, Ne.symm hscr]
  obtain a0 : arg (pushed [scr, st] s).callEntry 0 = S := by
    rw [callEntry_arg fit hrs (by simp)]; exact hS
  obtain a1 : arg (pushed [scr, st] s).callEntry 1 = C := by
    rw [callEntry_arg fit hrs (by simp)]; exact hC
  obtain eA : argAddr (pushed [scr, st] s).callEntry 0 = (E - BitVec.ofNat 32 8).setWidth 64 := by
    rw [callEntry_argAddr0, hesp]; rfl
  obtain eSp : (pushed [scr, st] s).callEntry.gpr .esp = E - BitVec.ofNat 32 12 := by
    rw [callEntry_esp', hesp]; rfl
  obtain b8 : Region.Sub (below E 8) (below E 12) := below_sub (by omega_arith) hE
  obtain r4 : Region.Sub ⟨(E - BitVec.ofNat 32 12).setWidth 64, 4⟩ (below E 12) := by
    have := below_inner (sp := E) (a := 4) (b := 12) (k := 8) (by omega_arith) hE
    rw [show E - BitVec.ofNat 32 12 = E - BitVec.ofNat 32 8 - BitVec.ofNat 32 4 by bv_omega]
    exact this
  obtain ⟨RS, hRS, oS, bS, lS⟩ := wS
  obtain ⟨RC, hRC, oC, bC, lC⟩ := wC
  refine ⟨?_, ?_, ?_⟩
  · simp only [Proof.Sha3.permuteX86, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr,
      arg_withRegions, argAddr_withRegions, a0, a1, eA, eSp]
    refine ⟨trivial, trivial, d, dS.sub_left b8, dC.sub_left b8, dS.sub_left r4, dC.sub_left r4, fS, fC, ?_⟩
    rw [sub_toNat hE]; have := E.isLt; omega_arith
  · rw [hesp]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact within (below E (4 * [scr, st].length)) (by simp) 0 (by simp) (by simp)
    · exact within RS (by simp [hRS]) oS bS lS
    · exact within RC (by simp [hRC]) oC bC lC
  · refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact within RS (by simp [hRS]) oS bS lS
    · exact within RC (by simp [hRC]) oC bC lC

/-- After the call: the state permuted, from the callee's postcondition. -/
theorem permute_post {st scr : Reg} (hst : st ≠ .esp) (hscr : scr ≠ .esp) {s s' s₂ : State}
    {S E : BitVec 32} {rd wr : List Region} (hesp : s.gpr .esp = E) (hS : s.gpr st = S) (hE : 12 ≤ E.toNat)
    (dS : (below E 12).Disjoint (reg32 S 200))
    (m₂ : Frame [below (s.gpr .esp) (4 * [scr, st].length)] s₂.mem s'.mem)
    (post : Proof.Sha3.permuteX86.post ((pushed [scr, st] s).callEntry.withRegions rd wr) s₂) :
    stateAt s'.mem (S.setWidth 64) = keccakF (stateAt s.mem (S.setWidth 64)) := by
  obtain fit : 4 * [scr, st].length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain hrs : Reg.esp ∉ [scr, st] := by simp [Ne.symm hst, Ne.symm hscr]
  obtain a0 : arg (pushed [scr, st] s).callEntry 0 = S := by
    rw [callEntry_arg fit hrs (by simp)]; exact hS
  obtain hsE : Frame [below E 12] s.mem (pushed [scr, st] s).callEntry.mem := by
    have := callEntry_frame fit hrs
    rw [hesp] at this; exact this
  simp only [Proof.Sha3.permuteX86, arg_withRegions, State.withRegions_mem, a0] at post
  obtain fL : Frame [below E 12] s₂.mem s'.mem := by
    rw [hesp] at m₂; exact Frame.below_mono (wr := []) m₂ (by simp) hE
  rw [Proof.Sha3.stateAt_congr fun i hi =>
    fL.bytes (R := reg32 S 200) (by simpa using dS.symm) (by simp) hi, post]
  refine congrArg keccakF (Proof.Sha3.stateAt_congr fun i hi => ?_)
  exact hsE.bytes (R := reg32 S 200) (by simpa using dS.symm) (by simp) hi

/-- Calling `vg_keccak_f1600(st, scr)` on the state at `S` with the 512
bytes at `C` as its working space: the call uses the 12 bytes below `esp`
(`E`), for its arguments and return address. -/
theorem permuteCall_within {st scr : Reg} (hst : st ≠ .esp) (hscr : scr ≠ .esp) {s : State}
    {S C E : BitVec 32} (hesp : s.gpr .esp = E) (hS : s.gpr st = S) (hC : s.gpr scr = C)
    (hE : 12 ≤ E.toNat) (fS : S.toNat + 200 ≤ 2 ^ 32) (fC : C.toNat + 512 ≤ 2 ^ 32)
    (d : (reg32 S 200).Disjoint (reg32 C 512)) (dS : (below E 12).Disjoint (reg32 S 200))
    (dC : (below E 12).Disjoint (reg32 C 512)) (wS : WithinOne (reg32 S 200) s.wr)
    (wC : WithinOne (reg32 C 512) s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [reg32 S 200, reg32 C 512, below E 12] s.mem s'.mem →
      stateAt s'.mem (S.setWidth 64) = keccakF (stateAt s.mem (S.setWidth 64)) → Q s') :
    WP isa (.frame (.push [scr, st]) (.call "vg_keccak_f1600" Impl.Sha3.X86.permute) (.pop .eax 2)) s Q := by
  obtain hrs : Reg.esp ∉ [scr, st] := by simp [Ne.symm hst, Ne.symm hscr]
  refine WP.callWith (k := Proof.Sha3.permuteX86) permute_verified.1 permute_nosp (by simp) hrs
    (by rw [permute_stack, hesp]; simp only [List.length_cons, List.length_nil]; omega_arith)
    (rd := [⟨(E - BitVec.ofNat 32 8).setWidth 64, 8⟩]) (wr := [reg32 S 200, reg32 C 512])
    (permute_callPre hst hscr hesp hS hC hE fS fC d dS dC wS wC) fun s' rd' wr' cs' f' ⟨s₂, m₂, post⟩ => ?_
  rw [permute_stack, hesp] at f'
  exact hQ s' rd' wr' cs' f' (permute_post hst hscr hesp hS hE dS m₂ post)

end VG.Proof.SlhDsa.X86
