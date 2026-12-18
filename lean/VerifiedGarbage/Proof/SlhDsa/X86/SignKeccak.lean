module

public import VerifiedGarbage.Proof.MlKem.X86.Keccak
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.MlKem.Mem

-- separate module: the sponge's contracts in the registers signing passes them in, apart from the calls' geometry

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: the calls of the Keccak sponge functions

ML-KEM's lemmas on the calls of `vg_keccak_absorb`, `vg_keccak_pad` and
`vg_keccak_squeeze` (`Proof/MlKem/X86/Keccak.lean`), for the registers
`sign` passes their arguments in (`Impl.SlhDsa.X86.Shake.rs6`, `rs5`): the
state in `eax`, the rate in `ecx`, the position in `edx`, the data, the
output or the suffix in `esi`, the length (or the working space, for `pad`)
in `edi`, and the working space in `ebp`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86
open VG.Proof.Sha3.X86 (reg32 within)
open VG.Spec.Sha3 (stateAt Repr bytesAt rates squeezeFrom absorb pad)
open VG.Proof.MlKem.X86 (KBufs Within stack_parts entry_frame absorb_stack pad_stack squeeze_stack toNat_ofNat32)
open VG.Impl.SlhDsa.X86.Shake (rs6 rs5)


/-- `absorb(S, rate, pos, D, len, W)`'s arguments. -/
structure AbsArgs (s : State) (S D W : BitVec 32) (rate pos len : Nat) : Prop where
  st : s.gpr .eax = S
  rate : s.gpr .ecx = BitVec.ofNat 32 rate
  pos : s.gpr .edx = BitVec.ofNat 32 pos
  src : s.gpr .esi = D
  len : s.gpr .edi = BitVec.ofNat 32 len
  ws : s.gpr .ebp = W

theorem absorb_pre {s : State} {E S D W : BitVec 32} {rate pos len : Nat} (hesp : s.gpr .esp = E)
    (ha : AbsArgs s S D W rate pos len) (hk : KBufs E S W) (fD : D.toNat + len ≤ 2 ^ 32)
    (dDS : (reg32 D len).Disjoint (reg32 S 200)) (dDW : (reg32 D len).Disjoint (reg32 W 640))
    (bD : (below E 40).Disjoint (reg32 D len)) (hr : rate ∈ rates) (hp : pos < rate) (hlen : len < 2 ^ 32)
    (cD : Within (reg32 D len) (s.rd ++ s.wr)) (cS : Within (reg32 S 200) s.wr)
    (cW : Within (reg32 W 640) s.wr) :
    CallPre Proof.Sha3.absorbX86 rs6 [reg32 D len] [reg32 S 200, reg32 W 640, below E 24] s := by
  have hE := hk.hE
  obtain fit : 4 * rs6.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain hrate : rate < 2 ^ 32 := by simp [rates] at hr; omega_arith
  obtain a0 : arg (pushed rs6 s).callEntry 0 = S := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.st
  obtain a1 : arg (pushed rs6 s).callEntry 1 = BitVec.ofNat 32 rate := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.rate
  obtain a2 : arg (pushed rs6 s).callEntry 2 = BitVec.ofNat 32 pos := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.pos
  obtain a3 : arg (pushed rs6 s).callEntry 3 = D := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.src
  obtain a4 : arg (pushed rs6 s).callEntry 4 = BitVec.ofNat 32 len := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.len
  obtain a5 : arg (pushed rs6 s).callEntry 5 = W := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.ws
  obtain eA : argAddr (pushed rs6 s).callEntry 0 = (E - BitVec.ofNat 32 24).setWidth 64 := by
    rw [callEntry_argAddr0, hesp]; rfl
  obtain eSp : (pushed rs6 s).callEntry.gpr .esp = E - BitVec.ofNat 32 28 := by rw [callEntry_esp', hesp]; rfl
  obtain t1 : (BitVec.ofNat 32 rate).toNat = rate := toNat_ofNat32 hrate
  obtain t2 : (BitVec.ofNat 32 pos).toNat = pos := toNat_ofNat32 (by omega_arith)
  obtain t4 : (BitVec.ofNat 32 len).toNat = len := toNat_ofNat32 hlen
  obtain ⟨p24, pr, pst, -, -, -⟩ := stack_parts hE
  refine ⟨?_, ?_, ?_⟩
  · simp only [Proof.Sha3.absorbX86, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr,
      arg_withRegions, argAddr_withRegions, a0, a1, a2, a3, a4, a5, eA, eSp, t1, t2, t4]
    refine ⟨trivial, trivial, hk.dSW, dDS, dDW, hk.bS.sub_left p24, bD.sub_left p24, hk.bW.sub_left p24,
      hk.bS.sub_left pr, bD.sub_left pr, hk.bW.sub_left pr, hk.bS.sub_left pst, bD.sub_left pst,
      hk.bW.sub_left pst, hk.fS, fD, hk.fW, by rw [sub_toNat (by omega_arith)]; omega_arith,
      by rw [sub_toNat (by omega_arith)]; have := E.isLt; omega_arith, hr, hp⟩
  · refine Covers.of_sub fun r hr' => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · obtain ⟨r', hr'', o, hb, hl⟩ := cD
      refine ⟨r', ?_, o, hb, hl⟩
      rcases List.mem_append.mp hr'' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · obtain ⟨r', hr'', o, hb, hl⟩ := cS
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr''), o, hb, hl⟩
    · obtain ⟨r', hr'', o, hb, hl⟩ := cW
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr''), o, hb, hl⟩
    · exact within (below (s.gpr .esp) (4 * rs6.length)) (by simp) 0 (by rw [hesp]; simp) (by simp)
  · refine Covers.of_sub fun r hr' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · obtain ⟨r', hr'', o, hb, hl⟩ := cS
      exact ⟨r', List.mem_cons_of_mem _ hr'', o, hb, hl⟩
    · obtain ⟨r', hr'', o, hb, hl⟩ := cW
      exact ⟨r', List.mem_cons_of_mem _ hr'', o, hb, hl⟩
    · exact within (below (s.gpr .esp) (4 * rs6.length)) (by simp) 0 (by rw [hesp]; simp) (by simp)

theorem absorb_post {s s' : State} {E S D W : BitVec 32} {rate pos len : Nat} (hesp : s.gpr .esp = E)
    (ha : AbsArgs s S D W rate pos len) (hE : 40 ≤ E.toNat) (hlen : len < 2 ^ 32) (hrate : rate < 2 ^ 32)
    (hpos : pos < 2 ^ 32) (bS : (below E 40).Disjoint (reg32 S 200)) (bD : (below E 40).Disjoint (reg32 D len))
    {rd wr : List Region}
    (h : ∃ s₂ : State, Frame [below (s.gpr .esp) (4 * rs6.length)] s₂.mem s'.mem ∧
      Proof.Sha3.absorbX86.post ((pushed rs6 s).callEntry.withRegions rd wr) s₂) :
    ∀ msg, Repr s.mem (S.setWidth 64) rate msg → pos = msg.length % rate →
      Repr s'.mem (S.setWidth 64) rate (msg ++ bytesAt s.mem (D.setWidth 64) len) := by
  obtain ⟨s₂, m₂, post, -⟩ := h
  obtain fit : 4 * rs6.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain a0 : arg (pushed rs6 s).callEntry 0 = S := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.st
  obtain a1 : arg (pushed rs6 s).callEntry 1 = BitVec.ofNat 32 rate := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.rate
  obtain a2 : arg (pushed rs6 s).callEntry 2 = BitVec.ofNat 32 pos := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.pos
  obtain a3 : arg (pushed rs6 s).callEntry 3 = D := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.src
  obtain a4 : arg (pushed rs6 s).callEntry 4 = BitVec.ofNat 32 len := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.len
  obtain fr := entry_frame hesp hE (rs := rs6) (by decide) (by decide)
  simp only [arg_withRegions, State.withRegions_mem, a0, a1, a2, a3, a4, toNat_ofNat32 hlen,
    toNat_ofNat32 hrate, toNat_ofNat32 hpos] at post
  -- The pop loses the arguments' frame, below `esp`, apart from the buffers.
  obtain fL : Frame [below E 40] s₂.mem s'.mem := by
    rw [hesp] at m₂; exact Frame.below_mono (wr := []) m₂ (by decide) hE
  obtain eS' : stateAt s'.mem (S.setWidth 64) = stateAt s₂.mem (S.setWidth 64) :=
    Proof.Sha3.stateAt_congr fun i hi => fL.bytes (R := reg32 S 200) (by simpa using bS.symm) (by simp) hi
  intro msg hm hp
  obtain eS : stateAt (pushed rs6 s).callEntry.mem (S.setWidth 64) = stateAt s.mem (S.setWidth 64) :=
    Proof.Sha3.stateAt_congr fun i hi => fr.bytes (R := reg32 S 200) (by simpa using bS.symm) (by simp) hi
  obtain eD : bytesAt (pushed rs6 s).callEntry.mem (D.setWidth 64) len = bytesAt s.mem (D.setWidth 64) len :=
    Proof.MlKem.bytesAt_frame fr (by simpa using bD.symm) (by omega_arith)
  have := post msg (by unfold Spec.Sha3.Repr; rw [eS]; exact hm) hp
  rw [eD] at this
  unfold Spec.Sha3.Repr at this ⊢
  rw [eS']; exact this

/-! ## `vg_keccak_pad` -/

/-- `pad(S, rate, pos, suffix, W)`'s arguments. -/
structure PadArgs (s : State) (S W : BitVec 32) (rate pos sfx : Nat) : Prop where
  st : s.gpr .eax = S
  rate : s.gpr .ecx = BitVec.ofNat 32 rate
  pos : s.gpr .edx = BitVec.ofNat 32 pos
  sfx : s.gpr .esi = BitVec.ofNat 32 sfx
  ws : s.gpr .edi = W

theorem pad_pre {s : State} {E S W : BitVec 32} {rate pos sfx : Nat} (hesp : s.gpr .esp = E)
    (ha : PadArgs s S W rate pos sfx) (hk : KBufs E S W) (hr : rate ∈ rates) (hp : pos < rate)
    (cS : Within (reg32 S 200) s.wr) (cW : Within (reg32 W 640) s.wr) :
    CallPre Proof.Sha3.padX86 rs5 [] [reg32 S 200, reg32 W 640, below E 20] s := by
  have hE := hk.hE
  obtain fit : 4 * rs5.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain hrate : rate < 2 ^ 32 := by simp [rates] at hr; omega_arith
  obtain a0 : arg (pushed rs5 s).callEntry 0 = S := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.st
  obtain a1 : arg (pushed rs5 s).callEntry 1 = BitVec.ofNat 32 rate := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.rate
  obtain a2 : arg (pushed rs5 s).callEntry 2 = BitVec.ofNat 32 pos := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.pos
  obtain a4 : arg (pushed rs5 s).callEntry 4 = W := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.ws
  obtain eA : argAddr (pushed rs5 s).callEntry 0 = (E - BitVec.ofNat 32 20).setWidth 64 := by
    rw [callEntry_argAddr0, hesp]; rfl
  obtain eSp : (pushed rs5 s).callEntry.gpr .esp = E - BitVec.ofNat 32 24 := by rw [callEntry_esp', hesp]; rfl
  obtain t1 : (BitVec.ofNat 32 rate).toNat = rate := toNat_ofNat32 hrate
  obtain t2 : (BitVec.ofNat 32 pos).toNat = pos := toNat_ofNat32 (by omega_arith)
  obtain ⟨-, -, -, p20, pr, pst⟩ := stack_parts hE
  refine ⟨?_, ?_, ?_⟩
  · simp only [Proof.Sha3.padX86, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr,
      arg_withRegions, argAddr_withRegions, a0, a1, a2, a4, eA, eSp, t1, t2]
    refine ⟨trivial, trivial, hk.dSW, hk.bS.sub_left p20, hk.bW.sub_left p20, hk.bS.sub_left pr,
      hk.bW.sub_left pr, hk.bS.sub_left pst, hk.bW.sub_left pst, hk.fS, hk.fW,
      by rw [sub_toNat (by omega_arith)]; omega_arith, by rw [sub_toNat (by omega_arith)]; have := E.isLt; omega_arith, hr, hp⟩
  · refine Covers.of_sub fun r hr' => ?_
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · obtain ⟨r', hr'', o, hb, hl⟩ := cS
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr''), o, hb, hl⟩
    · obtain ⟨r', hr'', o, hb, hl⟩ := cW
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr''), o, hb, hl⟩
    · exact within (below (s.gpr .esp) (4 * rs5.length)) (by simp) 0 (by rw [hesp]; simp) (by simp)
  · refine Covers.of_sub fun r hr' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · obtain ⟨r', hr'', o, hb, hl⟩ := cS
      exact ⟨r', List.mem_cons_of_mem _ hr'', o, hb, hl⟩
    · obtain ⟨r', hr'', o, hb, hl⟩ := cW
      exact ⟨r', List.mem_cons_of_mem _ hr'', o, hb, hl⟩
    · exact within (below (s.gpr .esp) (4 * rs5.length)) (by simp) 0 (by rw [hesp]; simp) (by simp)

theorem pad_post {s s' : State} {E S W : BitVec 32} {rate pos sfx : Nat} (hesp : s.gpr .esp = E)
    (ha : PadArgs s S W rate pos sfx) (hE : 40 ≤ E.toNat) (hrate : rate < 2 ^ 32) (hpos : pos < 2 ^ 32)
    (bS : (below E 40).Disjoint (reg32 S 200)) {rd wr : List Region}
    (h : ∃ s₂ : State, Frame [below (s.gpr .esp) (4 * rs5.length)] s₂.mem s'.mem ∧
      Proof.Sha3.padX86.post ((pushed rs5 s).callEntry.withRegions rd wr) s₂) :
    ∀ msg, Repr s.mem (S.setWidth 64) rate msg → pos = msg.length % rate →
      stateAt s'.mem (S.setWidth 64) = absorb rate (pad rate ((BitVec.ofNat 32 sfx).setWidth 8) msg) := by
  obtain ⟨s₂, m₂, post⟩ := h
  obtain fit : 4 * rs5.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain a0 : arg (pushed rs5 s).callEntry 0 = S := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.st
  obtain a1 : arg (pushed rs5 s).callEntry 1 = BitVec.ofNat 32 rate := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.rate
  obtain a2 : arg (pushed rs5 s).callEntry 2 = BitVec.ofNat 32 pos := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.pos
  obtain a3 : arg (pushed rs5 s).callEntry 3 = BitVec.ofNat 32 sfx := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.sfx
  obtain fr := entry_frame hesp hE (rs := rs5) (by decide) (by decide)
  simp only [Proof.Sha3.padX86, arg_withRegions, State.withRegions_mem, a0, a1, a2, a3, toNat_ofNat32 hrate,
    toNat_ofNat32 hpos] at post
  -- The pop loses the arguments' frame, below `esp`, apart from the buffers.
  obtain fL : Frame [below E 40] s₂.mem s'.mem := by
    rw [hesp] at m₂; exact Frame.below_mono (wr := []) m₂ (by decide) hE
  obtain eS' : stateAt s'.mem (S.setWidth 64) = stateAt s₂.mem (S.setWidth 64) :=
    Proof.Sha3.stateAt_congr fun i hi => fL.bytes (R := reg32 S 200) (by simpa using bS.symm) (by simp) hi
  intro msg hm hp
  obtain eS : stateAt (pushed rs5 s).callEntry.mem (S.setWidth 64) = stateAt s.mem (S.setWidth 64) :=
    Proof.Sha3.stateAt_congr fun i hi => fr.bytes (R := reg32 S 200) (by simpa using bS.symm) (by simp) hi
  rw [eS']
  exact post msg (by unfold Spec.Sha3.Repr; rw [eS]; exact hm) hp

/-! ## `vg_keccak_squeeze` -/

theorem squeeze_pre {s : State} {E S O W : BitVec 32} {rate pos len : Nat} (hesp : s.gpr .esp = E)
    (ha : AbsArgs s S O W rate pos len) (hk : KBufs E S W) (fO : O.toNat + len ≤ 2 ^ 32)
    (dSO : (reg32 S 200).Disjoint (reg32 O len)) (dOW : (reg32 O len).Disjoint (reg32 W 640))
    (bO : (below E 40).Disjoint (reg32 O len)) (hr : rate ∈ rates) (hp : pos ≤ rate) (hlen : len < 2 ^ 32)
    (cS : Within (reg32 S 200) s.wr) (cO : Within (reg32 O len) s.wr) (cW : Within (reg32 W 640) s.wr) :
    CallPre Proof.Sha3.squeezeX86 rs6 [] [reg32 S 200, reg32 O len, reg32 W 640, below E 24] s := by
  have hE := hk.hE
  obtain fit : 4 * rs6.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain hrate : rate < 2 ^ 32 := by simp [rates] at hr; omega_arith
  obtain a0 : arg (pushed rs6 s).callEntry 0 = S := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.st
  obtain a1 : arg (pushed rs6 s).callEntry 1 = BitVec.ofNat 32 rate := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.rate
  obtain a2 : arg (pushed rs6 s).callEntry 2 = BitVec.ofNat 32 pos := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.pos
  obtain a3 : arg (pushed rs6 s).callEntry 3 = O := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.src
  obtain a4 : arg (pushed rs6 s).callEntry 4 = BitVec.ofNat 32 len := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.len
  obtain a5 : arg (pushed rs6 s).callEntry 5 = W := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.ws
  obtain eA : argAddr (pushed rs6 s).callEntry 0 = (E - BitVec.ofNat 32 24).setWidth 64 := by
    rw [callEntry_argAddr0, hesp]; rfl
  obtain eSp : (pushed rs6 s).callEntry.gpr .esp = E - BitVec.ofNat 32 28 := by rw [callEntry_esp', hesp]; rfl
  obtain t1 : (BitVec.ofNat 32 rate).toNat = rate := toNat_ofNat32 hrate
  obtain t2 : (BitVec.ofNat 32 pos).toNat = pos := toNat_ofNat32 (by omega_arith)
  obtain t4 : (BitVec.ofNat 32 len).toNat = len := toNat_ofNat32 hlen
  obtain ⟨p24, pr, pst, -, -, -⟩ := stack_parts hE
  refine ⟨?_, ?_, ?_⟩
  · simp only [Proof.Sha3.squeezeX86, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr,
      arg_withRegions, argAddr_withRegions, a0, a1, a2, a3, a4, a5, eA, eSp, t1, t2, t4]
    refine ⟨trivial, trivial, dSO, hk.dSW, dOW, hk.bS.sub_left p24, bO.sub_left p24, hk.bW.sub_left p24,
      hk.bS.sub_left pr, bO.sub_left pr, hk.bW.sub_left pr, hk.bS.sub_left pst, bO.sub_left pst,
      hk.bW.sub_left pst, hk.fS, fO, hk.fW, by rw [sub_toNat (by omega_arith)]; omega_arith,
      by rw [sub_toNat (by omega_arith)]; have := E.isLt; omega_arith, hr, hp⟩
  · refine Covers.of_sub fun r hr' => ?_
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · obtain ⟨r', hr'', o, hb, hl⟩ := cS
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr''), o, hb, hl⟩
    · obtain ⟨r', hr'', o, hb, hl⟩ := cO
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr''), o, hb, hl⟩
    · obtain ⟨r', hr'', o, hb, hl⟩ := cW
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr''), o, hb, hl⟩
    · exact within (below (s.gpr .esp) (4 * rs6.length)) (by simp) 0 (by rw [hesp]; simp) (by simp)
  · refine Covers.of_sub fun r hr' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · obtain ⟨r', hr'', o, hb, hl⟩ := cS
      exact ⟨r', List.mem_cons_of_mem _ hr'', o, hb, hl⟩
    · obtain ⟨r', hr'', o, hb, hl⟩ := cO
      exact ⟨r', List.mem_cons_of_mem _ hr'', o, hb, hl⟩
    · obtain ⟨r', hr'', o, hb, hl⟩ := cW
      exact ⟨r', List.mem_cons_of_mem _ hr'', o, hb, hl⟩
    · exact within (below (s.gpr .esp) (4 * rs6.length)) (by simp) 0 (by rw [hesp]; simp) (by simp)

theorem squeeze_post {s s' : State} {E S O W : BitVec 32} {rate pos len : Nat} (hesp : s.gpr .esp = E)
    (ha : AbsArgs s S O W rate pos len) (hE : 40 ≤ E.toNat) (hlen : len < 2 ^ 32) (hrate : rate < 2 ^ 32)
    (hpos : pos < 2 ^ 32) (bS : (below E 40).Disjoint (reg32 S 200)) (bO : (below E 40).Disjoint (reg32 O len))
    {rd wr : List Region}
    (h : ∃ s₂ : State, Frame [below (s.gpr .esp) (4 * rs6.length)] s₂.mem s'.mem ∧
      Proof.Sha3.squeezeX86.post ((pushed rs6 s).callEntry.withRegions rd wr) s₂) :
    bytesAt s'.mem (O.setWidth 64) len = squeezeFrom rate (stateAt s.mem (S.setWidth 64)) pos len ∧
      ∃ pos' ≤ rate, ∀ d, squeezeFrom rate (stateAt s'.mem (S.setWidth 64)) pos' d =
        squeezeFrom rate (stateAt s.mem (S.setWidth 64)) (pos + len) d := by
  obtain ⟨s₂, m₂, post⟩ := h
  obtain fit : 4 * rs6.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp]; simp only [List.length_cons, List.length_nil]; omega_arith
  obtain a0 : arg (pushed rs6 s).callEntry 0 = S := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.st
  obtain a1 : arg (pushed rs6 s).callEntry 1 = BitVec.ofNat 32 rate := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.rate
  obtain a2 : arg (pushed rs6 s).callEntry 2 = BitVec.ofNat 32 pos := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.pos
  obtain a3 : arg (pushed rs6 s).callEntry 3 = O := by rw [callEntry_arg fit (by decide) (by decide)]; exact ha.src
  obtain a4 : arg (pushed rs6 s).callEntry 4 = BitVec.ofNat 32 len := by
    rw [callEntry_arg fit (by decide) (by decide)]; exact ha.len
  obtain fr := entry_frame hesp hE (rs := rs6) (by decide) (by decide)
  simp only [Proof.Sha3.squeezeX86, arg_withRegions, State.withRegions_mem, a0, a1, a2, a3, a4,
    toNat_ofNat32 hlen, toNat_ofNat32 hrate, toNat_ofNat32 hpos] at post
  -- The pop loses the arguments' frame, below `esp`, apart from the buffers.
  obtain fL : Frame [below E 40] s₂.mem s'.mem := by
    rw [hesp] at m₂; exact Frame.below_mono (wr := []) m₂ (by decide) hE
  obtain eS' : stateAt s'.mem (S.setWidth 64) = stateAt s₂.mem (S.setWidth 64) :=
    Proof.Sha3.stateAt_congr fun i hi => fL.bytes (R := reg32 S 200) (by simpa using bS.symm) (by simp) hi
  rw [← eS', ← Proof.MlKem.bytesAt_frame fL (by simpa using bO.symm) (by omega_arith)] at post
  obtain eS : stateAt (pushed rs6 s).callEntry.mem (S.setWidth 64) = stateAt s.mem (S.setWidth 64) :=
    Proof.Sha3.stateAt_congr fun i hi => fr.bytes (R := reg32 S 200) (by simpa using bS.symm) (by simp) hi
  rw [eS] at post
  exact ⟨post.1, _, post.2.1, post.2.2⟩

/-! ## The calls, as pieces -/

theorem rate_lt {rate : Nat} (hr : rate ∈ rates) : rate < 2 ^ 32 := by simp [rates] at hr; omega_arith

/-- Everything a call of `vg_keccak_absorb` needs of the state it is made from. -/
structure AbsorbAt (s : State) (E S D W : BitVec 32) (rate pos len : Nat) : Prop where
  esp : s.gpr .esp = E
  args : AbsArgs s S D W rate pos len
  bufs : KBufs E S W
  fD : D.toNat + len ≤ 2 ^ 32
  dDS : (reg32 D len).Disjoint (reg32 S 200)
  dDW : (reg32 D len).Disjoint (reg32 W 640)
  bD : (below E 40).Disjoint (reg32 D len)
  cD : Within (reg32 D len) (s.rd ++ s.wr)
  cS : Within (reg32 S 200) s.wr
  cW : Within (reg32 W 640) s.wr

/-- Everything a call of `vg_keccak_pad` needs of the state it is made from. -/
structure PadAt (s : State) (E S W : BitVec 32) (rate pos sfx : Nat) : Prop where
  esp : s.gpr .esp = E
  args : PadArgs s S W rate pos sfx
  bufs : KBufs E S W
  cS : Within (reg32 S 200) s.wr
  cW : Within (reg32 W 640) s.wr

/-- Everything a call of `vg_keccak_squeeze` needs of the state it is made from. -/
structure SqueezeAt (s : State) (E S O W : BitVec 32) (rate pos len : Nat) : Prop where
  esp : s.gpr .esp = E
  args : AbsArgs s S O W rate pos len
  bufs : KBufs E S W
  fO : O.toNat + len ≤ 2 ^ 32
  dSO : (reg32 S 200).Disjoint (reg32 O len)
  dOW : (reg32 O len).Disjoint (reg32 W 640)
  bO : (below E 40).Disjoint (reg32 O len)
  cS : Within (reg32 S 200) s.wr
  cO : Within (reg32 O len) s.wr
  cW : Within (reg32 W 640) s.wr

/-- Two runs that push the same six registers pass the same arguments. -/
theorem args6_eq {s s' : State} (hE : 40 ≤ (s.gpr .esp).toNat) (hsp : s.gpr .esp = s'.gpr .esp)
    (hr : ∀ r ∈ rs6, s.gpr r = s'.gpr r) (rd wr : List Region) :
    ((pushed rs6 s).callEntry.withRegions rd wr).gpr .esp = ((pushed rs6 s').callEntry.withRegions rd wr).gpr .esp ∧
      ∀ i < 6, arg ((pushed rs6 s).callEntry.withRegions rd wr) i =
        arg ((pushed rs6 s').callEntry.withRegions rd wr) i := by
  refine ⟨by simp only [State.withRegions_gpr, callEntry_esp', hsp], fun i hi => ?_⟩
  simp only [arg_withRegions]
  exact callEntry_arg_eq (by decide) (by simp only [List.length_cons, List.length_nil]; omega_arith) hsp hr
    (by simpa using hi)

/-- Two runs that push the same five registers pass the same arguments. -/
theorem args5_eq {s s' : State} (hE : 40 ≤ (s.gpr .esp).toNat) (hsp : s.gpr .esp = s'.gpr .esp)
    (hr : ∀ r ∈ rs5, s.gpr r = s'.gpr r) (rd wr : List Region) :
    ((pushed rs5 s).callEntry.withRegions rd wr).gpr .esp = ((pushed rs5 s').callEntry.withRegions rd wr).gpr .esp ∧
      ∀ i < 5, arg ((pushed rs5 s).callEntry.withRegions rd wr) i =
        arg ((pushed rs5 s').callEntry.withRegions rd wr) i := by
  refine ⟨by simp only [State.withRegions_gpr, callEntry_esp', hsp], fun i hi => ?_⟩
  simp only [arg_withRegions]
  exact callEntry_arg_eq (by decide) (by simp only [List.length_cons, List.length_nil]; omega_arith) hsp hr
    (by simpa using hi)

theorem absArgs_eq {s s' : State} {S D W : BitVec 32} {rate pos len : Nat} (h : AbsArgs s S D W rate pos len)
    (h' : AbsArgs s' S D W rate pos len) : ∀ r ∈ rs6, s.gpr r = s'.gpr r := by
  intro r hr
  simp only [Impl.SlhDsa.X86.Shake.rs6, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h.ws, h'.ws]
  · rw [h.len, h'.len]
  · rw [h.src, h'.src]
  · rw [h.pos, h'.pos]
  · rw [h.rate, h'.rate]
  · rw [h.st, h'.st]

theorem padArgs_eq {s s' : State} {S W : BitVec 32} {rate pos sfx : Nat} (h : PadArgs s S W rate pos sfx)
    (h' : PadArgs s' S W rate pos sfx) : ∀ r ∈ rs5, s.gpr r = s'.gpr r := by
  intro r hr
  simp only [Impl.SlhDsa.X86.Shake.rs5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [h.ws, h'.ws]
  · rw [h.sfx, h'.sfx]
  · rw [h.pos, h'.pos]
  · rw [h.rate, h'.rate]
  · rw [h.st, h'.st]

end VG.Proof.SlhDsa.X86.Sign
