module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopPro
public import VerifiedGarbage.Proof.MlKem.X86.Keccak
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
public import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.X86.CallRet
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.Sha3.X86.Stream.Absorb
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.X86.SampleSetup
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopPro
meta import VerifiedGarbage.Impl.SlhDsa.X86.Shake
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

-- separate module: the digest's pieces, whose sponge calls' taint checks the kernel evaluates for each parameter set; apart so that editing a later piece does not re-check them

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `verify`: the digest

ML-KEM's lemmas on the calls of `vg_keccak_absorb`, `vg_keccak_pad` and
`vg_keccak_squeeze` (`Proof/MlKem/X86/Keccak.lean`), for the registers the
SLH-DSA code passes their arguments in (`Impl.SlhDsa.X86.Shake.rs6`, `rs5`),
as the proofs of `sign` have them (`SignKeccak.lean`); the moves of a call's
arguments (`setArgs_ok`, as ML-DSA's, `Proof/MlDsa/X86/Message/Hash.lean`);
and `hashM'`, the digest `H_msg(R, PK.seed, PK.root, M′)` to `oDigest`
(`hash_piece`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyTop

open VG VG.X86
open VG.Proof.Sha3.X86 (reg32 within)
open VG.Spec.Sha3 (stateAt Repr bytesAt rates squeezeFrom absorb pad)
open VG.Proof.MlKem.X86 (KBufs Within stack_parts entry_frame absorb_stack pad_stack squeeze_stack toNat_ofNat32)
open VG.Impl.SlhDsa.X86.Shake (rs6 rs5)
open VG.Spec.SlhDsa (Params scratchWords)

/-- `absorb(S, rate, pos, D, len, W)`'s arguments. -/
structure AbsArgs (s : State) (S D W : BitVec 32) (rate pos len : Nat) : Prop where
  st : s.gpr .eax = S
  rate : s.gpr .ecx = BitVec.ofNat 32 rate
  pos : s.gpr .edx = BitVec.ofNat 32 pos
  src : s.gpr .esi = D
  len : s.gpr .edi = BitVec.ofNat 32 len
  ws : s.gpr .ebx = W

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


/-! ## The moves of a call's arguments -/

section Args
open VG.X86.Wp
open VG.Proof.MlKem.X86 (Only)
open VG.Impl.SlhDsa.X86.Shake (Arg setArgs)

/-- The value of an argument in the state `s`. -/
def aval (s : State) : Arg → BitVec 32
  | .mem m => s.mem.readW (addr (s.gpr m.base) m.disp) 32
  | .scr o => s.gpr .ebx + BitVec.ofNat 32 o
  | .imm v => BitVec.ofNat 32 v
  | .ret => s.gpr .eax

/-- An argument of the function, if from memory. -/
def aok : Arg → Bool
  | .mem m => m.base == .esp && decide (20 ≤ m.disp) && decide (m.disp < 52) && m.disp % 4 == 0
  | _ => true

def aret : Arg → Bool
  | .ret => true
  | _ => false

/-- The arguments of the function are readable. -/
abbrev AOk (s : State) : Prop := ∀ i < 8, InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) (20 + 4 * i)) 4

theorem only_upd {s s' : State} {d : Reg} {v : BitVec 32} (u : Upd s s' d v) : Only [d] s s' :=
  ⟨fun r hr => u.other r (by simpa using hr), u.mem, u.rd, u.wr⟩

theorem aset_ok (d : Reg) (a : Arg) (ha : aok a = true) (s : State) (hx : AOk s) :
    WP isa (.block (a.set d)) s fun s1 => s1.gpr d = aval s a ∧ Only [d] s s1 := by
  cases a with
  | mem m =>
    obtain ⟨b, o⟩ := m
    simp only [aok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := ha
    have e : o = 20 + 4 * ((o - 20) / 4) := by omega
    refine wp_ldm (b := .esp) rfl (by rw [e]; exact hx _ (by omega)) fun s1 u => WP.block_nil ⟨u.gpr, only_upd u⟩
  | scr o =>
    simp only [Impl.SlhDsa.X86.Shake.Arg.set]
    split
    · rename_i hb
      subst hb
      exact wp_addi fun s1 u1 => WP.block_nil ⟨by rw [u1.gpr]; rfl, only_upd u1⟩
    · refine wp_mov fun s1 u1 => wp_addi fun s2 u2 => WP.block_nil ⟨?_, ?_⟩
      · rw [u2.gpr, u1.gpr]; rfl
      · exact ((only_upd u1).trans (only_upd u2)).mono fun r hr => by simpa using hr
  | imm v => exact wp_movi fun s1 u => WP.block_nil ⟨u.gpr, only_upd u⟩
  | ret => exact wp_mov fun s1 u => WP.block_nil ⟨u.gpr, only_upd u⟩

/-- Distinct registers but `esp`, and `ebx` only last (its argument is then
read from `ebx` before it is written), each argument fit, and `eax` read
only before it is written. -/
def argsOk : List (Reg × Arg) → Bool
  | [] => true
  | (d, a) :: as => aok a && d != .esp && (d != .ebx || as.isEmpty) &&
      as.all (fun da => da.1 != d && (d != .eax || !aret da.2)) && argsOk as

/-- No argument goes in `ebx`. -/
def argsNoB (as : List (Reg × Arg)) : Bool := as.all (·.1 != .ebx)

theorem aval_only {d : Reg} (hd : d ≠ .esp) (hb : d ≠ .ebx) {s s1 : State} (o : Only [d] s s1) (a : Arg)
    (ha : aok a = true) (hr : d ≠ .eax ∨ aret a = false) : aval s1 a = aval s a := by
  have hsp : s1.gpr .esp = s.gpr .esp := o.gpr _ (by simp only [List.mem_singleton]; exact fun h => hd h.symm)
  have hsb : s1.gpr .ebx = s.gpr .ebx := o.gpr _ (by simp only [List.mem_singleton]; exact fun h => hb h.symm)
  cases a with
  | ret =>
    simp only [aret, Bool.true_eq_false, or_false] at hr
    simp only [aval]
    exact o.gpr _ (by simp only [List.mem_singleton]; exact fun h => hr h.symm)
  | mem m =>
    obtain ⟨b, o'⟩ := m
    simp only [aok, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨⟨⟨rfl, -⟩, -⟩, -⟩ := ha
    simp only [aval, hsp, o.mem]
  | _ => simp only [aval, hsb]

theorem AOk.only {d : Reg} (hd : d ≠ .esp) {s s1 : State} (o : Only [d] s s1) (h : AOk s) : AOk s1 := by
  intro i hi
  rw [o.rd, o.wr, o.gpr _ (by simp only [List.mem_singleton]; exact fun h => hd h.symm)]
  exact h i hi

/-- The moves of the arguments `as`. -/
theorem setArgs_ok : ∀ (as : List (Reg × Arg)), argsOk as = true → ∀ s : State, AOk s →
    WP isa (.block (setArgs as)) s fun s1 => (∀ da ∈ as, s1.gpr da.1 = aval s da.2) ∧ Only (as.map (·.1)) s s1
  | [], _, s, _ => WP.block_nil ⟨fun _ h => by simp at h, Only.refl _ _⟩
  | (d, a) :: as, h, s, hx => by
    simp only [argsOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨ha, hd⟩, hb⟩, hall⟩, hrest⟩ := h
    have hb' : as ≠ [] → d ≠ .ebx := fun hn e => by
      rcases hb with hb | hb
      · exact hb e
      · exact hn (List.isEmpty_iff.mp hb)
    simp only [setArgs, List.flatMap_cons]
    rw [WP.block_append_iff]
    refine WP.mono (aset_ok d a ha s hx) fun s1 ⟨h1, o1⟩ => ?_
    refine WP.mono (setArgs_ok as hrest s1 (hx.only hd o1)) fun s2 ⟨h2, o2⟩ => ⟨fun da hda => ?_, ?_⟩
    · rcases List.mem_cons.mp hda with rfl | hda
      · rw [o2.gpr _ (fun hm => by
          obtain ⟨x, hx', hx''⟩ := List.mem_map.mp hm
          exact (hall x hx').1 hx''), h1]
      · have hok : aok da.2 = true := by
          revert hrest; generalize as = l at hda
          intro hrest
          induction l with
          | nil => exact absurd hda List.not_mem_nil
          | cons x l ih =>
            simp only [argsOk, Bool.and_eq_true] at hrest
            rcases List.mem_cons.mp hda with rfl | hm
            · exact hrest.1.1.1.1
            · exact ih hm hrest.2
        rw [h2 da hda, aval_only hd (hb' (List.ne_nil_of_mem hda)) o1 da.2 hok
          ((hall da hda).2.elim .inl fun h' => .inr h')]
    · exact (o1.trans o2).mono (by simp)

/-- The moves of the arguments `as` from `s` to `s₁`. -/
def SetPost (as : List (Reg × Arg)) (s s₁ : State) : Prop :=
  (∀ da ∈ as, s₁.gpr da.1 = aval s da.2) ∧ Only (as.map (·.1)) s s₁

theorem argsOk_regs : ∀ {as : List (Reg × Arg)}, argsOk as = true → ∀ r ∈ as.map (·.1), r ≠ .esp
  | [], _, _, h => by simp at h
  | (d, a) :: as, h, r, hr => by
    simp only [argsOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [List.map_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact h.1.1.1.2
    · exact argsOk_regs h.2 r hr

theorem SetPost.esp {as : List (Reg × Arg)} (ho : argsOk as = true) {s s₁ : State} (h : SetPost as s s₁) :
    s₁.gpr .esp = s.gpr .esp :=
  h.2.gpr _ fun hm => (argsOk_regs ho _ hm) rfl

theorem SetPost.ebx {as : List (Reg × Arg)} (hb : argsNoB as = true) {s s₁ : State} (h : SetPost as s s₁) :
    s₁.gpr .ebx = s.gpr .ebx :=
  h.2.gpr _ fun hm => by
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
    have := List.all_eq_true.mp hb x hx
    simp [e] at this

end Args


/-! ## In the body of `verify` -/

section Geo
open VG.Proof.MlKem.X86 (Piece P0 frameR)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (oKs)

variable {p : Params} {s₀ : State}

/-- The body's stack pointer. -/
abbrev E1 (s₀ : State) : BitVec 32 := s₀.gpr .esp - 16
/-- The Keccak state and the sponge functions' working space, as 32-bit pointers. -/
abbrev ST (s₀ : State) : BitVec 32 := arg s₀ 7 + BitVec.ofNat 32 Layout.oStream
abbrev KS (s₀ : State) : BitVec 32 := arg s₀ 7 + BitVec.ofNat 32 oKs

theorem eSt : Layout.oStream = 30560 := rfl
theorem eKs : oKs = 32160 := rfl

theorem scr32 (he : Ent p s₀) {o : Nat} (h : o < 65536) :
    (arg s₀ 7 + BitVec.ofNat 32 o).setWidth 64 = at' (SA s₀) o :=
  Proof.MlKem.X86.ea_off (by have := he.fit; omega)

theorem scr32_nat (he : Ent p s₀) {o : Nat} (h : o < 65536) :
    (arg s₀ 7 + BitVec.ofNat 32 o).toNat = (arg s₀ 7).toNat + o := by
  have := he.fit
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem reg_scr (he : Ent p s₀) {o n : Nat} (h : o < 65536) :
    reg32 (arg s₀ 7 + BitVec.ofNat 32 o) n = ⟨at' (SA s₀) o, n⟩ := by
  show (⟨_, n⟩ : Region) = _; rw [scr32 he h]

/-- A part of `scratch`, within it. -/
theorem scr_part (S : Addr) {o n : Nat} (h : o + n ≤ 65536) : Region.Sub ⟨at' S o, n⟩ ⟨S, scrLen⟩ :=
  Offset.sub_base S (by simp only [scrLen, scratchWords]; omega)

theorem E1_nat (he : Ent p s₀) : (E1 s₀).toNat = (s₀.gpr .esp).toNat - 16 := sub_toNat (by have := he.sp; have := vstk_ge p; omega)

/-- The 40 bytes a call of a sponge function uses lie in the calls' stack. -/
theorem b40 (he : Ent p s₀) {a : Nat} (ha : a ≤ 76) : Region.Sub (below (E1 s₀) a) (cStk p s₀) :=
  below_sub (by have := vstk_ge p; omega) (by rw [E1_nat he]; have := he.sp; have := vstk_ge p; omega)

/-- The calls' stack is apart from `scratch`. -/
theorem cStk_scr (he : Ent p s₀) : (cStk p s₀).Disjoint (scR s₀) := he.stkD he.pre.kScr he.cStkSub

theorem kbufs (he : Ent p s₀) : KBufs (E1 s₀) (ST s₀) (KS s₀) := by
  have hst : (⟨at' (SA s₀) Layout.oStream, 200⟩ : Region).Disjoint ⟨at' (SA s₀) oKs, 640⟩ := by
    rw [eSt, eKs]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  refine ⟨by rw [E1_nat he]; have := he.sp; have := vstk_ge p; omega, by rw [scr32_nat he (by rw [eSt]; omega)]; have := he.fit; rw [eSt]; omega,
    by rw [scr32_nat he (by rw [eKs]; omega)]; have := he.fit; rw [eKs]; omega,
    by rw [reg_scr he (by rw [eSt]; omega), reg_scr he (by rw [eKs]; omega)]; exact hst, ?_, ?_⟩
  · rw [reg_scr he (by rw [eSt]; omega)]
    exact ((cStk_scr he).sub_left (b40 he (by omega))).sub_right (scr_part _ (by rw [eSt]; omega))
  · rw [reg_scr he (by rw [eKs]; omega)]
    exact ((cStk_scr he).sub_left (b40 he (by omega))).sub_right (scr_part _ (by rw [eKs]; omega))

/-- A part of `scratch`, within a body state's writable regions. -/
theorem withinS {s : State} (he : Ent p s₀) (hc : Ctx p s₀ s) {o n : Nat} (h : o + n ≤ 65536) :
    Within ⟨at' (SA s₀) o, n⟩ s.wr :=
  ⟨⟨SA s₀, 65536⟩, hc.scrW he, o, rfl, h⟩

theorem withinS' {s : State} (he : Ent p s₀) (hc : Ctx p s₀ s) {o n : Nat} (h : o + n ≤ 65536) :
    Within ⟨at' (SA s₀) o, n⟩ (s.rd ++ s.wr) := by
  obtain ⟨r, hr, x⟩ := withinS he hc h
  exact ⟨r, List.mem_append_right _ hr, x⟩

/-- `AOk` in the body. -/
theorem Ctx.aok {s : State} (he : Ent p s₀) (hc : Ctx p s₀ s) : AOk s := fun i hi => by
  rw [addr_arg hc]; exact hc.argIn he hi

/-- What the protected bytes are apart from: the sponge's buffers, and the stack. -/
theorem kp_st {n o l : Nat} (hn : n ≤ 32) (h : KP n o l) (S : Addr) :
    Region.Disjoint ⟨at' S o, l⟩ ⟨at' S Layout.oStream, 200⟩ := by
  have := h.le hn; rw [eSt]; exact Offset.disjoint _ (by omega) (by omega) (by omega)

theorem kp_ks {n o l : Nat} (hn : n ≤ 32) (h : KP n o l) (S : Addr) :
    Region.Disjoint ⟨at' S o, l⟩ ⟨at' S oKs, 640⟩ := by
  have := h.le hn; rw [eKs]; exact Offset.disjoint _ (by omega) (by omega) (by omega)

theorem kp_stk (he : Ent p s₀) {o l : Nat} (h : KP p.n o l) {r : Region} (hr : Region.Sub r (cStk p s₀)) :
    Region.Disjoint ⟨at' (SA s₀) o, l⟩ r := by
  have := h.le he.ps.n32
  exact (((cStk_scr he).sub_left hr).sub_right (scr_part _ (by omega))).symm

end Geo


/-! ## Calls, as pieces -/

section Pieces
open VG.Proof.MlKem.X86 (Piece P0 frameR)
open VG.Impl.SlhDsa.X86.Shake (Arg setArgs)

variable {p : Params} {A B : State → State → Prop}

/-- The moves of a call's arguments. -/
theorem setArgs_piece (as : List (Reg × Arg)) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs as)) ht).isSome = true)
    (hA : ∀ s₀ s, BPre p s₀ → A s₀ s → KC p s₀ s) (hok : argsOk as = true) :
    Piece (BPre p) (VPub p) A (fun s₀ s₁ => ∃ s, A s₀ s ∧ SetPost as s s₁) (.block (setArgs as)) :=
  pieceSse [.esp, .ebx] (fun s₀ s h₀ ha => by
      have h := hA s₀ s h₀ ha
      exact (setArgs_ok as hok s (h.ctx.aok h₀.1)).mono fun s₁ h₁ => ⟨s, ha, h₁⟩)
    (fun s₀ s₀' s s' h₀ h₀' hq ha ha' r hr => by
      have h := hA s₀ s h₀ ha
      have h' := hA s₀' s' h₀' ha'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h.ctx.sp, h'.ctx.sp, hq.esp]
      · rw [h.bx, h'.bx, hq.args 7 (by decide)]) tt

/-- A call of verified code, returning a value in `eax`, with the arguments `as`. -/
theorem argsRet_piece {as : List (Reg × Arg)} {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : NoSp c) (hne : rs ≠ []) (hrs : Reg.esp ∉ rs)
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs as)) ht).isSome = true)
    (hA : ∀ s₀ s, BPre p s₀ → A s₀ s → KC p s₀ s) (hok : argsOk as = true)
    (rd wr : State → List Region)
    (hrw : ∀ s₀ s₀', BPre p s₀ → BPre p s₀' → VPub p s₀ s₀' → rd s₀ = rd s₀' ∧ wr s₀ = wr s₀')
    (hd : ∀ s₀, BPre p s₀ → 4 * rs.length + stackUse c + 4 ≤ (E1 s₀).toNat)
    (hk : ∀ s₀ s s₁, BPre p s₀ → A s₀ s → SetPost as s s₁ → CallPre k rs (rd s₀) (wr s₀) s₁)
    (hkp : ∀ s₀ s₀' s s' s₁ s₁', BPre p s₀ → BPre p s₀' → VPub p s₀ s₀' → A s₀ s → A s₀' s' →
      SetPost as s s₁ → SetPost as s' s₁' →
      k.pub ((pushed rs s₁).callEntry.withRegions (rd s₀) (wr s₀))
        ((pushed rs s₁').callEntry.withRegions (rd s₀) (wr s₀)))
    (hQ : ∀ s₀ s s₁ s', BPre p s₀ → A s₀ s → SetPost as s s₁ → s'.rd = s₁.rd → s'.wr = s₁.wr →
      (∀ r ∈ calleeSaved, s'.gpr r = s₁.gpr r) →
      Frame (wr s₀ ++ [below (s₁.gpr .esp) (4 * rs.length + stackUse c + 4)]) s₁.mem s'.mem →
      (∃ s₂ : State, Frame [below (s₁.gpr .esp) (4 * rs.length)] s₂.mem s'.mem ∧ s₂.gpr .eax = s'.gpr .eax ∧
        k.post ((pushed rs s₁).callEntry.withRegions (rd s₀) (wr s₀)) s₂) → B s₀ s') :
    Piece (BPre p) (VPub p) A B (.seq (.block (setArgs as)) (Impl.MlKem.X86.callRet rs n c)) := by
  refine Piece.seq (setArgs_piece as tt hA hok) (Piece.callRet hv hct hsp hne hrs rd wr ?_ ?_ ?_ ?_)
  · rintro s₀ s₁ h₀ ⟨s, ha, hs⟩
    rw [hs.esp hok, (hA s₀ s h₀ ha).ctx.sp]
    exact hd s₀ h₀
  · rintro s₀ s₁ h₀ ⟨s, ha, hs⟩
    exact hk s₀ s s₁ h₀ ha hs
  · rintro s₀ s₀' s₁ s₁' h₀ h₀' hq ⟨s, ha, hs⟩ ⟨s', ha', hs'⟩
    obtain ⟨e₁, e₂⟩ := hrw s₀ s₀' h₀ h₀' hq
    refine ⟨e₁, e₂, ?_, hkp s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs'⟩
    rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).ctx.sp, (hA s₀' s' h₀' ha').ctx.sp, hq.esp]
  · rintro s₀ s₁ s' h₀ ⟨s, ha, hs⟩ e₁ e₂ e₃ fr post
    exact hQ s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post

/-- A call of verified code, popping its frame into `eax`, with the arguments `as`. -/
theorem argsWith_piece {as : List (Reg × Arg)} {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hsp : NoSp c) (hne : rs ≠ []) (hrs : Reg.esp ∉ rs)
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs as)) ht).isSome = true)
    (hA : ∀ s₀ s, BPre p s₀ → A s₀ s → KC p s₀ s) (hok : argsOk as = true)
    (rd wr : State → List Region)
    (hrw : ∀ s₀ s₀', BPre p s₀ → BPre p s₀' → VPub p s₀ s₀' → rd s₀ = rd s₀' ∧ wr s₀ = wr s₀')
    (hd : ∀ s₀, BPre p s₀ → 4 * rs.length + stackUse c + 4 ≤ (E1 s₀).toNat)
    (hk : ∀ s₀ s s₁, BPre p s₀ → A s₀ s → SetPost as s s₁ → CallPre k rs (rd s₀) (wr s₀) s₁)
    (hkp : ∀ s₀ s₀' s s' s₁ s₁', BPre p s₀ → BPre p s₀' → VPub p s₀ s₀' → A s₀ s → A s₀' s' →
      SetPost as s s₁ → SetPost as s' s₁' →
      k.pub ((pushed rs s₁).callEntry.withRegions (rd s₀) (wr s₀))
        ((pushed rs s₁').callEntry.withRegions (rd s₀) (wr s₀)))
    (hQ : ∀ s₀ s s₁ s', BPre p s₀ → A s₀ s → SetPost as s s₁ → s'.rd = s₁.rd → s'.wr = s₁.wr →
      (∀ r ∈ calleeSaved, s'.gpr r = s₁.gpr r) →
      Frame (wr s₀ ++ [below (s₁.gpr .esp) (4 * rs.length + stackUse c + 4)]) s₁.mem s'.mem →
      (∃ s₂ : State, Frame [below (s₁.gpr .esp) (4 * rs.length)] s₂.mem s'.mem ∧
        k.post ((pushed rs s₁).callEntry.withRegions (rd s₀) (wr s₀)) s₂) → B s₀ s') :
    Piece (BPre p) (VPub p) A B (.seq (.block (setArgs as)) (Impl.MlKem.X86.callWith rs n c)) := by
  refine Piece.seq (setArgs_piece as tt hA hok) (Piece.callWith hv hct hsp hne hrs rd wr ?_ ?_ ?_ ?_)
  · rintro s₀ s₁ h₀ ⟨s, ha, hs⟩
    rw [hs.esp hok, (hA s₀ s h₀ ha).ctx.sp]
    exact hd s₀ h₀
  · rintro s₀ s₁ h₀ ⟨s, ha, hs⟩
    exact hk s₀ s s₁ h₀ ha hs
  · rintro s₀ s₀' s₁ s₁' h₀ h₀' hq ⟨s, ha, hs⟩ ⟨s', ha', hs'⟩
    obtain ⟨e₁, e₂⟩ := hrw s₀ s₀' h₀ h₀' hq
    refine ⟨e₁, e₂, ?_, hkp s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs'⟩
    rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).ctx.sp, (hA s₀' s' h₀' ha').ctx.sp, hq.esp]
  · rintro s₀ s₁ s' h₀ ⟨s, ha, hs⟩ e₁ e₂ e₃ fr post
    exact hQ s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post

end Pieces


/-! ## The sponge functions' calls -/

section Sponge
open VG.Proof.MlKem.X86 (Piece P0 frameR absorb_nosp pad_nosp squeeze_nosp)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (Arg setArgs oKs)

variable {p : Params} {A B : State → State → Prop}

/-- Data a sponge function may read: `nb` bytes at `D`. -/
structure DOk (p : Params) (s₀ : State) (D : BitVec 32) (nb : Nat) : Prop where
  fit : D.toNat + nb ≤ 2 ^ 32
  lt : nb < 2 ^ 32
  dS : (reg32 D nb).Disjoint ⟨at' (SA s₀) Layout.oStream, 200⟩
  dW : (reg32 D nb).Disjoint ⟨at' (SA s₀) oKs, 640⟩
  bD : (cStk p s₀).Disjoint (reg32 D nb)
  cD : Within (reg32 D nb) (s₀.rd ++ s₀.wr)

theorem within_ctx {s₀ s : State} (hc : Ctx p s₀ s) {r : Region} (h : Within r (s₀.rd ++ s₀.wr)) :
    Within r (s.rd ++ s.wr) := by
  obtain ⟨r', hr', x⟩ := h
  refine ⟨r', ?_, x⟩
  rw [hc.rd, hc.wr]
  rcases List.mem_append.mp hr' with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- What a sponge function's call changes keeps `KC`. -/
theorem KC.call {s₀ s s' : State} (he : Ent p s₀) (hk : KC p s₀ s) (e₁ : s'.rd = s.rd) (e₂ : s'.wr = s.wr)
    (e₃ : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) {rs : List Region} (hf : Frame rs s.mem s'.mem)
    (hsub : ∀ r ∈ rs, r = ⟨at' (SA s₀) Layout.oStream, 200⟩ ∨ r = ⟨at' (SA s₀) oKs, 640⟩ ∨
      (∃ o n, r = ⟨at' (SA s₀) o, n⟩ ∧ 30304 ≤ o ∧ o + n ≤ 30368) ∨ Region.Sub r (cStk p s₀)) : KC p s₀ s' := by
  have hn := he.ps.n32
  refine hk.step hn (e₃ .ebx (by decide)) (e₃ .esp (by decide)) e₁ e₂ hf (fun r hr => ?_) fun r hr o l h => ?_
  · rcases hsub r hr with rfl | rfl | ⟨o, n, rfl, h₁, h₂⟩ | h
    · exact ⟨scR s₀, by simp [W], scr_part _ (by rw [eSt]; omega)⟩
    · exact ⟨scR s₀, by simp [W], scr_part _ (by rw [eKs]; omega)⟩
    · exact ⟨scR s₀, by simp [W], scr_part _ (by omega)⟩
    · exact ⟨cStk p s₀, by simp [W], h⟩
  · rcases hsub r hr with rfl | rfl | ⟨o', n, rfl, h₁, h₂⟩ | h'
    · exact kp_st hn h _
    · exact kp_ks hn h _
    · have := h.le hn; exact Offset.disjoint _ (by omega) (by omega) (by omega)
    · exact kp_stk he h h'

/-- `KC`, for the state after a call's moves with `ebx` back at `scratch`. -/
theorem KC.regsB {s₀ s s₁ : State} (hk : KC p s₀ s) (hs : s₁.gpr .esp = s.gpr .esp) (hrd : s₁.rd = s.rd)
    (hwr : s₁.wr = s.wr) (hm : s₁.mem = s.mem) : KC p s₀ (s₁.setReg .ebx (arg s₀ 7)) :=
  hk.regs (by rw [RegUpd.gpr_setReg_self, hk.bx]) (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), hs]) hrd hwr hm

/-- A callee keeps what it keeps for the states with `ebx` set to the same value. -/
theorem calleeB {s₁ s' : State} {v : BitVec 32} (e₃ : ∀ r ∈ calleeSaved, s'.gpr r = s₁.gpr r) :
    ∀ r ∈ calleeSaved, (s'.setReg .ebx v).gpr r = (s₁.setReg .ebx v).gpr r := by
  intro r hr
  simp only [RegUpd.gpr_setReg]
  split
  · rfl
  · exact e₃ r hr

/-- `ebx` back at `scratch` (`unKs`), after a call that took the sponge's
working space in it. -/
theorem unKs_piece
    (hA : ∀ s₀ s, BPre p s₀ → A s₀ s → s.gpr .ebx = KS s₀ ∧ KC p s₀ (s.setReg .ebx (arg s₀ 7)))
    (hQ : ∀ s₀ s s', BPre p s₀ → A s₀ s → KC p s₀ s' → s'.mem = s.mem →
      (∀ r, r ≠ .ebx → s'.gpr r = s.gpr r) → B s₀ s') :
    Piece (BPre p) (VPub p) A B (.block Impl.SlhDsa.X86.Shake.unKs) :=
  pieceSse [.ebx] (fun s₀ s h₀ ha => by
      obtain ⟨hb, hc⟩ := hA s₀ s h₀ ha
      refine Wp.wp_subi fun s₁ u _ _ => WP.block_nil ?_
      refine hQ s₀ s s₁ h₀ ha (hc.regs ?_ (by rw [u.other _ (by decide)]; rfl) (by rw [u.rd]; rfl)
        (by rw [u.wr]; rfl) (by rw [u.mem]; rfl)) u.mem fun r hr => u.other r hr
      rw [u.gpr, hb, KS, BitVec.add_sub_cancel]; rfl)
    (fun s₀ s₀' s s' h₀ h₀' hq ha ha' r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [(hA s₀ s h₀ ha).1, (hA s₀' s' h₀' ha').1, KS, KS, hq.args 7 (by decide)]) (hc := .block [] 1024) rfl

/-- The arguments of a call of `vg_keccak_absorb_scratch`. -/
abbrev absArgs (src len pos : Arg) : List (Reg × Arg) :=
  [(.edx, pos), (.eax, .scr Layout.oStream), (.ecx, .imm 136), (.esi, src), (.edi, len), (.ebx, .scr oKs)]

theorem kabs_eq (src len pos : Arg) : Impl.SlhDsa.X86.Shake.kabs src len pos =
    .seq (.seq (.block (setArgs (absArgs src len pos)))
      (Impl.MlKem.X86.callRet rs6 "vg_keccak_absorb_scratch" Impl.Sha3.X86.Stream.absorb))
      (.block Impl.SlhDsa.X86.Shake.unKs) := rfl

/-- A call of `vg_keccak_absorb_scratch`, continuing the message at the
position `q s₀` with the `nb s₀` bytes at `dp s₀`. -/
theorem kabs_piece (src len pos : Arg) (dp : State → BitVec 32) (nb q : State → Nat)
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (absArgs src len pos))) ht).isSome = true)
    (hA : ∀ s₀ s, BPre p s₀ → A s₀ s → KC p s₀ s) (hok : argsOk (absArgs src len pos) = true)
    (hv : ∀ s₀ s, BPre p s₀ → A s₀ s → aval s src = dp s₀ ∧ aval s len = BitVec.ofNat 32 (nb s₀) ∧
      aval s pos = BitVec.ofNat 32 (q s₀))
    (hdn : ∀ s₀ s₀', BPre p s₀ → BPre p s₀' → VPub p s₀ s₀' → dp s₀ = dp s₀' ∧ nb s₀ = nb s₀' ∧ q s₀ = q s₀')
    (hb : ∀ s₀, BPre p s₀ → q s₀ < 136 ∧ DOk p s₀ (dp s₀) (nb s₀))
    (hQ : ∀ s₀ s s', BPre p s₀ → A s₀ s → KC p s₀ s' →
      Frame [⟨at' (SA s₀) Layout.oStream, 200⟩, ⟨at' (SA s₀) oKs, 640⟩, cStk p s₀] s.mem s'.mem →
      (∀ msg, Repr s.mem (at' (SA s₀) Layout.oStream) 136 msg → q s₀ = msg.length % 136 →
        Repr s'.mem (at' (SA s₀) Layout.oStream) 136 (msg ++ bytesAt s.mem ((dp s₀).setWidth 64) (nb s₀))) →
      (s'.gpr .eax).toNat = (q s₀ + nb s₀) % 136 → B s₀ s') :
    Piece (BPre p) (VPub p) A B (Impl.SlhDsa.X86.Shake.kabs src len pos) := by
  rw [kabs_eq]
  refine Piece.seq (B := fun s₀ u => ∃ s, A s₀ s ∧ u.gpr .ebx = KS s₀ ∧ KC p s₀ (u.setReg .ebx (arg s₀ 7)) ∧
      Frame [⟨at' (SA s₀) Layout.oStream, 200⟩, ⟨at' (SA s₀) oKs, 640⟩, cStk p s₀] s.mem u.mem ∧
      (∀ msg, Repr s.mem (at' (SA s₀) Layout.oStream) 136 msg → q s₀ = msg.length % 136 →
        Repr u.mem (at' (SA s₀) Layout.oStream) 136 (msg ++ bytesAt s.mem ((dp s₀).setWidth 64) (nb s₀))) ∧
      (u.gpr .eax).toNat = (q s₀ + nb s₀) % 136) ?_
    (unKs_piece (fun s₀ u _ ⟨_, _, hb, hc, _⟩ => ⟨hb, hc⟩)
      fun s₀ u u' h₀ ⟨s, ha, _, _, fr, hr, he⟩ hc' hm ho => hQ s₀ s u' h₀ ha hc' (by rw [hm]; exact fr)
        (fun msg h1 h2 => by rw [hm]; exact hr msg h1 h2) (by rw [ho .eax (by decide)]; exact he))
  obtain hargs : ∀ s₀ s s₁, BPre p s₀ → A s₀ s → SetPost (absArgs src len pos) s s₁ →
      AbsArgs s₁ (ST s₀) (dp s₀) (KS s₀) 136 (q s₀) (nb s₀) := by
    intro s₀ s s₁ h₀ ha hs
    have hk := hA s₀ s h₀ ha
    obtain ⟨v₁, v₂, v₃⟩ := hv s₀ s h₀ ha
    have e2 := hs.1 (.edx, pos) (by simp)
    have e0 := hs.1 (.eax, .scr Layout.oStream) (by simp)
    have e1 := hs.1 (.ecx, .imm 136) (by simp)
    have e3 := hs.1 (.esi, src) (by simp)
    have e4 := hs.1 (.edi, len) (by simp)
    have e5 := hs.1 (.ebx, .scr oKs) (by simp)
    simp only [aval, hk.bx] at e0 e1 e5
    rw [v₃] at e2
    rw [v₁] at e3
    rw [v₂] at e4
    exact ⟨e0, e1, e2, e3, e4, e5⟩
  refine argsRet_piece (Proof.Sha3.X86.Stream.Absorb.absorb_verified.1)
    Proof.Sha3.X86.Stream.Absorb.absorb_verified.2.1 absorb_nosp (by decide) (by decide) tt hA hok
    (fun s₀ => [reg32 (dp s₀) (nb s₀)]) (fun s₀ => [reg32 (ST s₀) 200, reg32 (KS s₀) 640, below (E1 s₀) 24])
    (fun s₀ s₀' h₀ h₀' hq => ?_) (fun s₀ h₀ => ?_) (fun s₀ s s₁ h₀ ha hs => ?_)
    (fun s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs' => ?_) (fun s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post => ?_)
  · obtain ⟨d₁, d₂, -⟩ := hdn s₀ s₀' h₀ h₀' hq
    refine ⟨by rw [d₁, d₂], ?_⟩
    simp only [E1, ST, KS, hq.esp, hq.args 7 (by decide)]
  · rw [absorb_stack, E1_nat h₀.1]; have := h₀.1.sp; have := vstk_ge p; simp only [List.length_cons, List.length_nil]; omega
  · have hk := hA s₀ s h₀ ha
    obtain ⟨hql, hd⟩ := hb s₀ h₀
    have hc1 : Ctx p s₀ s₁ := hk.ctx.regs (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    exact absorb_pre (by rw [hc1.sp]) (hargs s₀ s s₁ h₀ ha hs) (kbufs h₀.1) hd.fit
      (by rw [reg_scr h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)]; exact hd.dS) (by rw [reg_scr h₀.1 (o := oKs) (by rw [eKs]; omega)]; exact hd.dW)
      (hd.bD.sub_left (b40 h₀.1 (by omega))) (by decide) hql hd.lt (within_ctx hc1 hd.cD)
      (by rw [reg_scr h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)]; exact withinS h₀.1 hc1 (by rw [eSt]; omega))
      (by rw [reg_scr h₀.1 (o := oKs) (by rw [eKs]; omega)]; exact withinS h₀.1 hc1 (by rw [eKs]; omega))
  · have a := hargs s₀ s s₁ h₀ ha hs
    have a' := hargs s₀' s' s₁' h₀' ha' hs'
    obtain ⟨d₁, d₂, d₃⟩ := hdn s₀ s₀' h₀ h₀' hq
    have eS : ST s₀' = ST s₀ := by simp only [ST, hq.args 7 (by decide)]
    have eK : KS s₀' = KS s₀ := by simp only [KS, hq.args 7 (by decide)]
    rw [← d₁, ← d₂, ← d₃, eS, eK] at a'
    have hsp : s₁.gpr .esp = s₁'.gpr .esp := by
      rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).ctx.sp, (hA s₀' s' h₀' ha').ctx.sp, hq.esp]
    have hE : 40 ≤ (s₁.gpr .esp).toNat := by
      rw [hs.esp hok, (hA s₀ s h₀ ha).ctx.sp]; exact (kbufs h₀.1).hE
    exact args6_eq hE hsp (absArgs_eq a a') _ _
  · have hk := hA s₀ s h₀ ha
    have hc1 : Ctx p s₀ s₁ := hk.ctx.regs (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    have hk1 : KC p s₀ (s₁.setReg .ebx (arg s₀ 7)) := hk.regsB (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    have a := hargs s₀ s s₁ h₀ ha hs
    obtain ⟨hql, hd⟩ := hb s₀ h₀
    have hsp : s₁.gpr .esp = E1 s₀ := hc1.sp
    have hE := (kbufs h₀.1).hE
    have eS := reg_scr h₀.1 (o := Layout.oStream) (n := 200) (by rw [eSt]; omega)
    have eK := reg_scr h₀.1 (o := oKs) (n := 640) (by rw [eKs]; omega)
    have fr' : Frame [⟨at' (SA s₀) Layout.oStream, 200⟩, ⟨at' (SA s₀) oKs, 640⟩, cStk p s₀] s₁.mem s'.mem := by
      refine fr.sub fun r hr => ?_
      rw [absorb_stack, hsp] at hr
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, List.length_cons,
        List.length_nil] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [eS]; exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · rw [eK]; exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨_, by simp, b40 h₀.1 (by omega)⟩
      · exact ⟨_, by simp, b40 h₀.1 (by omega)⟩
    obtain ⟨s₂, m₂, g₂, post⟩ := post
    refine ⟨s, ha, (e₃ .ebx (by decide)).trans a.ws, hk1.call h₀.1 e₁ e₂ (calleeB e₃) fr' (fun r hr => ?_),
      by rw [← hs.2.mem]; exact fr', fun msg hm hp => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr fun _ h => h))
    · have := absorb_post hsp a hE hd.lt (by decide) (by omega) (kbufs h₀.1).bS
        (hd.bD.sub_left (b40 h₀.1 (by omega))) ⟨s₂, m₂, post⟩ msg (by rw [hs.2.mem, scr32 h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)]; exact hm) hp
      rw [hs.2.mem, scr32 h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)] at this
      exact this
    · rw [← g₂]
      have := post.2
      have fit : 4 * rs6.length + 4 ≤ (s₁.gpr .esp).toNat := by
        rw [hsp]; simp only [List.length_cons, List.length_nil]; omega
      simp only [arg_withRegions, callEntry_arg fit (by decide) (i := 1) (by decide),
        callEntry_arg fit (by decide) (i := 2) (by decide), callEntry_arg fit (by decide) (i := 4) (by decide)] at this
      simp only [rs6, List.length_cons, List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero,
        Nat.reduceSub, Nat.reduceAdd] at this
      rw [a.rate, a.pos, a.len, toNat_ofNat32 hd.lt, toNat_ofNat32 (by omega),
        toNat_ofNat32 (show 136 < 2 ^ 32 by decide)] at this
      exact this


/-- The arguments of a call of `vg_keccak_pad_scratch`. -/
abbrev padArgs (pos : Arg) : List (Reg × Arg) :=
  [(.edx, pos), (.eax, .scr Layout.oStream), (.ecx, .imm 136), (.esi, .imm 0x1f), (.edi, .scr oKs)]

theorem kpad_eq (pos : Arg) : Impl.SlhDsa.X86.Shake.kpad pos =
    .seq (.block (setArgs (padArgs pos))) (Impl.MlKem.X86.callWith rs5 "vg_keccak_pad_scratch" Impl.Sha3.X86.Stream.pad) :=
  rfl

/-- A call of `vg_keccak_pad_scratch` at the position `q s₀`, with SHAKE's suffix. -/
theorem kpad_piece (pos : Arg) (q : State → Nat) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (padArgs pos))) ht).isSome = true)
    (hA : ∀ s₀ s, BPre p s₀ → A s₀ s → KC p s₀ s) (hok : argsOk (padArgs pos) = true)
    (hv : ∀ s₀ s, BPre p s₀ → A s₀ s → aval s pos = BitVec.ofNat 32 (q s₀))
    (hdn : ∀ s₀ s₀', BPre p s₀ → BPre p s₀' → VPub p s₀ s₀' → q s₀ = q s₀')
    (hb : ∀ s₀ s, BPre p s₀ → A s₀ s → q s₀ < 136)
    (hQ : ∀ s₀ s s', BPre p s₀ → A s₀ s → KC p s₀ s' →
      Frame [⟨at' (SA s₀) Layout.oStream, 200⟩, ⟨at' (SA s₀) oKs, 640⟩, cStk p s₀] s.mem s'.mem →
      (∀ msg, Repr s.mem (at' (SA s₀) Layout.oStream) 136 msg → q s₀ = msg.length % 136 →
        stateAt s'.mem (at' (SA s₀) Layout.oStream) = absorb 136 (pad 136 Spec.Sha3.shakeSuffix msg)) → B s₀ s') :
    Piece (BPre p) (VPub p) A B (Impl.SlhDsa.X86.Shake.kpad pos) := by
  obtain hargs : ∀ s₀ s s₁, BPre p s₀ → A s₀ s → SetPost (padArgs pos) s s₁ →
      PadArgs s₁ (ST s₀) (KS s₀) 136 (q s₀) 0x1f := by
    intro s₀ s s₁ h₀ ha hs
    have hk := hA s₀ s h₀ ha
    have e2 := hs.1 (.edx, pos) (by simp)
    have e0 := hs.1 (.eax, .scr Layout.oStream) (by simp)
    have e1 := hs.1 (.ecx, .imm 136) (by simp)
    have e3 := hs.1 (.esi, .imm 0x1f) (by simp)
    have e4 := hs.1 (.edi, .scr oKs) (by simp)
    simp only [aval, hk.bx] at e0 e1 e3 e4
    rw [hv s₀ s h₀ ha] at e2
    exact ⟨e0, e1, e2, e3, e4⟩
  rw [kpad_eq]
  refine argsWith_piece (Proof.Sha3.X86.Stream.Pad.pad_verified.1)
    Proof.Sha3.X86.Stream.Pad.pad_verified.2.1 pad_nosp (by decide) (by decide) tt hA hok
    (fun _ => []) (fun s₀ => [reg32 (ST s₀) 200, reg32 (KS s₀) 640, below (E1 s₀) 20])
    (fun s₀ s₀' h₀ h₀' hq => ?_) (fun s₀ h₀ => ?_) (fun s₀ s s₁ h₀ ha hs => ?_)
    (fun s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs' => ?_) (fun s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post => ?_)
  · exact ⟨rfl, by simp only [E1, ST, KS, hq.esp, hq.args 7 (by decide)]⟩
  · rw [pad_stack, E1_nat h₀.1]; have := h₀.1.sp; have := vstk_ge p; simp only [List.length_cons, List.length_nil]; omega
  · have hk := hA s₀ s h₀ ha
    have hc1 : Ctx p s₀ s₁ := hk.ctx.regs (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    exact pad_pre (by rw [hc1.sp]) (hargs s₀ s s₁ h₀ ha hs) (kbufs h₀.1) (by decide) (hb s₀ s h₀ ha)
      (by rw [reg_scr h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)]; exact withinS h₀.1 hc1 (by rw [eSt]; omega))
      (by rw [reg_scr h₀.1 (o := oKs) (by rw [eKs]; omega)]; exact withinS h₀.1 hc1 (by rw [eKs]; omega))
  · have a := hargs s₀ s s₁ h₀ ha hs
    have a' := hargs s₀' s' s₁' h₀' ha' hs'
    have eS : ST s₀' = ST s₀ := by simp only [ST, hq.args 7 (by decide)]
    have eK : KS s₀' = KS s₀ := by simp only [KS, hq.args 7 (by decide)]
    rw [← hdn s₀ s₀' h₀ h₀' hq, eS, eK] at a'
    have hsp : s₁.gpr .esp = s₁'.gpr .esp := by
      rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).ctx.sp, (hA s₀' s' h₀' ha').ctx.sp, hq.esp]
    have hE : 40 ≤ (s₁.gpr .esp).toNat := by
      rw [hs.esp hok, (hA s₀ s h₀ ha).ctx.sp]; exact (kbufs h₀.1).hE
    exact args5_eq hE hsp (padArgs_eq a a') _ _
  · have hk := hA s₀ s h₀ ha
    have hc1 : Ctx p s₀ s₁ := hk.ctx.regs (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    have hk1 : KC p s₀ s₁ := hk.regs (hs.ebx rfl) (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    have a := hargs s₀ s s₁ h₀ ha hs
    have hsp : s₁.gpr .esp = E1 s₀ := hc1.sp
    have hE := (kbufs h₀.1).hE
    have eS := reg_scr h₀.1 (o := Layout.oStream) (n := 200) (by rw [eSt]; omega)
    have eK := reg_scr h₀.1 (o := oKs) (n := 640) (by rw [eKs]; omega)
    have fr' : Frame [⟨at' (SA s₀) Layout.oStream, 200⟩, ⟨at' (SA s₀) oKs, 640⟩, cStk p s₀] s₁.mem s'.mem := by
      refine fr.sub fun r hr => ?_
      rw [pad_stack, hsp] at hr
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, List.length_cons,
        List.length_nil] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [eS]; exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · rw [eK]; exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨_, by simp, b40 h₀.1 (by omega)⟩
      · exact ⟨_, by simp, b40 h₀.1 (by omega)⟩
    obtain ⟨s₂, m₂, post⟩ := post
    refine hQ s₀ s s' h₀ ha (hk1.call h₀.1 e₁ e₂ e₃ fr' fun r hr => ?_) (by rw [← hs.2.mem]; exact fr')
      (fun msg hm hp => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr fun _ h => h))
    · have := pad_post hsp a hE (by decide) (by have := hb s₀ s h₀ ha; omega) (kbufs h₀.1).bS ⟨s₂, m₂, post⟩ msg
        (by rw [hs.2.mem, scr32 h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)]; exact hm) hp
      rw [scr32 h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)] at this
      rw [this]; rfl

/-- The arguments of a call of `vg_keccak_squeeze_scratch`. -/
abbrev sqzArgs (dst : Arg) (len : Nat) : List (Reg × Arg) :=
  [(.eax, .scr Layout.oStream), (.ecx, .imm 136), (.edx, .imm 0), (.esi, dst), (.edi, .imm len), (.ebx, .scr oKs)]

theorem ksqz_eq (dst : Arg) (len : Nat) : Impl.SlhDsa.X86.Shake.ksqz dst len =
    .seq (.seq (.block (setArgs (sqzArgs dst len)))
      (Impl.MlKem.X86.callWith rs6 "vg_keccak_squeeze_scratch" Impl.Sha3.X86.Stream.squeeze))
      (.block Impl.SlhDsa.X86.Shake.unKs) := rfl

/-- A call of `vg_keccak_squeeze_scratch` of `len` bytes to `scratch + o`. -/
theorem ksqz_piece (o len : Nat) (ho : 30304 ≤ o ∧ o + len ≤ 30368) {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (sqzArgs (.scr o) len))) ht).isSome = true)
    (hA : ∀ s₀ s, BPre p s₀ → A s₀ s → KC p s₀ s)
    (hQ : ∀ s₀ s s', BPre p s₀ → A s₀ s → KC p s₀ s' →
      Frame [⟨at' (SA s₀) Layout.oStream, 200⟩, ⟨at' (SA s₀) o, len⟩, ⟨at' (SA s₀) oKs, 640⟩, cStk p s₀] s.mem s'.mem →
      bytesAt s'.mem (at' (SA s₀) o) len = squeezeFrom 136 (stateAt s.mem (at' (SA s₀) Layout.oStream)) 0 len →
      B s₀ s') :
    Piece (BPre p) (VPub p) A B (Impl.SlhDsa.X86.Shake.ksqz (.scr o) len) := by
  rw [ksqz_eq]
  refine Piece.seq (B := fun s₀ u => ∃ s, A s₀ s ∧ u.gpr .ebx = KS s₀ ∧ KC p s₀ (u.setReg .ebx (arg s₀ 7)) ∧
      Frame [⟨at' (SA s₀) Layout.oStream, 200⟩, ⟨at' (SA s₀) o, len⟩, ⟨at' (SA s₀) oKs, 640⟩, cStk p s₀] s.mem u.mem ∧
      bytesAt u.mem (at' (SA s₀) o) len = squeezeFrom 136 (stateAt s.mem (at' (SA s₀) Layout.oStream)) 0 len) ?_
    (unKs_piece (fun s₀ u _ ⟨_, _, hb, hc, _⟩ => ⟨hb, hc⟩)
      fun s₀ u u' h₀ ⟨s, ha, _, _, fr, hr⟩ hc' hm _ => hQ s₀ s u' h₀ ha hc' (by rw [hm]; exact fr) (by rw [hm]; exact hr))
  have hok : argsOk (sqzArgs (.scr o) len) = true := by simp [argsOk, aok, aret]
  obtain hargs : ∀ s₀ s s₁, BPre p s₀ → A s₀ s → SetPost (sqzArgs (.scr o) len) s s₁ →
      AbsArgs s₁ (ST s₀) (arg s₀ 7 + BitVec.ofNat 32 o) (KS s₀) 136 0 len := by
    intro s₀ s s₁ h₀ ha hs
    have hk := hA s₀ s h₀ ha
    have e0 := hs.1 (.eax, .scr Layout.oStream) (by simp)
    have e1 := hs.1 (.ecx, .imm 136) (by simp)
    have e2 := hs.1 (.edx, .imm 0) (by simp)
    have e3 := hs.1 (.esi, .scr o) (by simp)
    have e4 := hs.1 (.edi, .imm len) (by simp)
    have e5 := hs.1 (.ebx, .scr oKs) (by simp)
    simp only [aval, hk.bx] at e0 e1 e2 e3 e4 e5
    exact ⟨e0, e1, e2, e3, e4, e5⟩
  have eO : ∀ {s₀}, Ent p s₀ → reg32 (arg s₀ 7 + BitVec.ofNat 32 o) len = ⟨at' (SA s₀) o, len⟩ :=
    fun he => reg_scr he (by omega)
  refine argsWith_piece (Proof.Sha3.X86.Stream.Squeeze.squeeze_verified.1)
    Proof.Sha3.X86.Stream.Squeeze.squeeze_verified.2.1 squeeze_nosp (by decide) (by decide) tt hA hok
    (fun _ => []) (fun s₀ => [reg32 (ST s₀) 200, reg32 (arg s₀ 7 + BitVec.ofNat 32 o) len, reg32 (KS s₀) 640,
      below (E1 s₀) 24])
    (fun s₀ s₀' h₀ h₀' hq => ?_) (fun s₀ h₀ => ?_) (fun s₀ s s₁ h₀ ha hs => ?_)
    (fun s₀ s₀' s s' s₁ s₁' h₀ h₀' hq ha ha' hs hs' => ?_) (fun s₀ s s₁ s' h₀ ha hs e₁ e₂ e₃ fr post => ?_)
  · exact ⟨rfl, by simp only [E1, ST, KS, hq.esp, hq.args 7 (by decide)]⟩
  · rw [squeeze_stack, E1_nat h₀.1]; have := h₀.1.sp; have := vstk_ge p; simp only [List.length_cons, List.length_nil]; omega
  · have hk := hA s₀ s h₀ ha
    have hc1 : Ctx p s₀ s₁ := hk.ctx.regs (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    exact squeeze_pre (by rw [hc1.sp]) (hargs s₀ s s₁ h₀ ha hs) (kbufs h₀.1)
      (by rw [scr32_nat h₀.1 (by omega)]; have := h₀.1.fit; omega)
      (by rw [reg_scr h₀.1 (o := Layout.oStream) (by rw [eSt]; omega), eO h₀.1]
          exact Offset.disjoint _ (by rw [eSt]; omega) (by rw [eSt]; omega) (by omega))
      (by rw [reg_scr h₀.1 (o := oKs) (by rw [eKs]; omega), eO h₀.1]
          exact Offset.disjoint _ (by rw [eKs]; omega) (by omega) (by rw [eKs]; omega))
      (by rw [eO h₀.1]; exact ((cStk_scr h₀.1).sub_left (b40 h₀.1 (by omega))).sub_right (scr_part _ (by omega)))
      (by decide) (by decide) (by omega)
      (by rw [reg_scr h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)]; exact withinS h₀.1 hc1 (by rw [eSt]; omega))
      (by rw [eO h₀.1]; exact withinS h₀.1 hc1 (by omega))
      (by rw [reg_scr h₀.1 (o := oKs) (by rw [eKs]; omega)]; exact withinS h₀.1 hc1 (by rw [eKs]; omega))
  · have a := hargs s₀ s s₁ h₀ ha hs
    have a' := hargs s₀' s' s₁' h₀' ha' hs'
    have eS : ST s₀' = ST s₀ := by simp only [ST, hq.args 7 (by decide)]
    have eK : KS s₀' = KS s₀ := by simp only [KS, hq.args 7 (by decide)]
    rw [eS, eK, ← hq.args 7 (by decide)] at a'
    have hsp : s₁.gpr .esp = s₁'.gpr .esp := by
      rw [hs.esp hok, hs'.esp hok, (hA s₀ s h₀ ha).ctx.sp, (hA s₀' s' h₀' ha').ctx.sp, hq.esp]
    have hE : 40 ≤ (s₁.gpr .esp).toNat := by
      rw [hs.esp hok, (hA s₀ s h₀ ha).ctx.sp]; exact (kbufs h₀.1).hE
    exact args6_eq hE hsp (absArgs_eq a a') _ _
  · have hk := hA s₀ s h₀ ha
    have hc1 : Ctx p s₀ s₁ := hk.ctx.regs (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    have hk1 : KC p s₀ (s₁.setReg .ebx (arg s₀ 7)) := hk.regsB (hs.esp hok) hs.2.rd hs.2.wr hs.2.mem
    have a := hargs s₀ s s₁ h₀ ha hs
    have hsp : s₁.gpr .esp = E1 s₀ := hc1.sp
    have hE := (kbufs h₀.1).hE
    have eS := reg_scr h₀.1 (o := Layout.oStream) (n := 200) (by rw [eSt]; omega)
    have eK := reg_scr h₀.1 (o := oKs) (n := 640) (by rw [eKs]; omega)
    have fr' : Frame [⟨at' (SA s₀) Layout.oStream, 200⟩, ⟨at' (SA s₀) o, len⟩, ⟨at' (SA s₀) oKs, 640⟩, cStk p s₀]
        s₁.mem s'.mem := by
      refine fr.sub fun r hr => ?_
      rw [squeeze_stack, hsp] at hr
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, List.length_cons,
        List.length_nil] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [eS]; exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · rw [eO h₀.1]; exact ⟨_, by simp, fun _ h => h⟩
      · rw [eK]; exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨_, by simp, b40 h₀.1 (by omega)⟩
      · exact ⟨_, by simp, b40 h₀.1 (by omega)⟩
    obtain ⟨s₂, m₂, post⟩ := post
    refine ⟨s, ha, (e₃ .ebx (by decide)).trans a.ws, hk1.call h₀.1 e₁ e₂ (calleeB e₃) fr' (fun r hr => ?_),
      by rw [← hs.2.mem]; exact fr', ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr (.inl ⟨o, len, rfl, ho.1, ho.2⟩))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr fun _ h => h))
    · have := (squeeze_post hsp a hE (by omega) (by decide) (by decide) (kbufs h₀.1).bS
        (by rw [eO h₀.1]; exact ((cStk_scr h₀.1).sub_left (b40 h₀.1 (by omega))).sub_right (scr_part _ (by omega)))
        ⟨s₂, m₂, post⟩).1
      rw [scr32 h₀.1 (o := o) (by omega), hs.2.mem, scr32 h₀.1 (o := Layout.oStream) (by rw [eSt]; omega)] at this
      exact this

end Sponge


/-! ## Zeroing the state -/

section Zero
open VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece)
open VG.Impl.SlhDsa.X86 (Layout)

variable {p : Params} {s₀ : State}

theorem map_flatMap {α β : Type} (f : α → β) (l : List α) : l.map f = l.flatMap fun a => [f a] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem zero_wp (he : Ent p s₀) {s : State} (hk : KC p s₀ s) :
    WP isa (.block Impl.SlhDsa.X86.Shake.zeroState) s fun s' => KC p s₀ s' ∧
      Frame [⟨at' (SA s₀) Layout.oStream, 200⟩] s.mem s'.mem ∧
      stateAt s'.mem (at' (SA s₀) Layout.oStream) = Spec.Sha3.zero := by
  refine (Copy.zeroWords_wp (D := at' (SA s₀) Layout.oStream) (by decide)
    (fun j hj => by rw [hk.bx]; exact scr_off he (by rw [eSt]; omega))
    (in_scr he hk.ctx (by rw [eSt]; omega)) (by omega)).mono fun t' c => ?_
  refine ⟨hk.step he.ps.n32 (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.rd c.wr c.frame (fun r hr => ?_)
      fun r hr o l h => ?_, c.frame, Proof.MlKem.X86.Sample.stateAt_zero fun j hj => ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨scR s₀, by simp [W], scr_part _ (by rw [eSt]; omega)⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact kp_st he.ps.n32 h _
  · rw [c.bytes j (by omega)]

theorem zero_taint :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block Impl.SlhDsa.X86.Shake.zeroState) (.block [] 1024)).isSome = true := by
  taint_decide

end Zero


/-! ## The digest -/

section Digest
open VG.Proof.MlKem.X86 (Piece)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (Arg setArgs oKs oHdr)

section
variable (p : Params) (s₀ : State)

/-- `R`, the signature's first `n` bytes. -/
def rB : List Byte := bytesAt s₀.mem ((arg s₀ 5).setWidth 64) p.n
/-- What `H_msg` hashes: `R ‖ PK.seed ‖ PK.root ‖ M′`. -/
def hIn : List Byte := rB p s₀ ++ seedB p s₀ ++ rootB p s₀ ++ hdrB s₀ ++ ctxB s₀ ++ msgB s₀
/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`. -/
def digOf : List Byte := Spec.SlhDsa.hMsg p (rB p s₀) (seedB p s₀) (rootB p s₀) (hdrB s₀ ++ ctxB s₀ ++ msgB s₀)

end

/-- The digest of a SHAKE parameter set. -/
theorem digOf_shake {p : Params} (hf : p.family = .shake) (s₀ : State) :
    digOf p s₀ = Spec.Sha3.shake256 (hIn p s₀) p.m := by
  simp only [digOf, Spec.SlhDsa.hMsg, hf, hIn, List.append_assoc]

theorem rB_length (p : Params) (s₀ : State) : (rB p s₀).length = p.n := Proof.MlKem.bytesAt_length _ _ _

variable {p : Params} {s₀ : State}

theorem aval_arg (he : Ent p s₀) {s : State} (hc : Ctx p s₀ s) {i : Nat} (hi : i < 8) :
    aval s (.mem (Impl.SlhDsa.X86.argAt i)) = arg s₀ i := by
  show s.mem.readW (addr (s.gpr .esp) (20 + 4 * i)) 32 = _
  rw [addr_arg hc]; exact hc.arg he hi

theorem aval_scr {s : State} (hk : KC p s₀ s) (o : Nat) : aval s (.scr o) = arg s₀ 7 + BitVec.ofNat 32 o := by
  simp only [aval, hk.bx]

/-- Data in `scratch`. -/
theorem dok_scr (he : Ent p s₀) {o nb : Nat} (h : o + nb ≤ 30560) :
    DOk p s₀ (arg s₀ 7 + BitVec.ofNat 32 o) nb := by
  have e : reg32 (arg s₀ 7 + BitVec.ofNat 32 o) nb = ⟨at' (SA s₀) o, nb⟩ := reg_scr he (by omega)
  refine ⟨by rw [scr32_nat he (by omega)]; have := he.fit; omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [e, eSt]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  · rw [e, eKs]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  · rw [e]; exact (cStk_scr he).sub_right (scr_part _ (by omega))
  · rw [e]; exact ⟨aR s₀ 7 scrLen, List.mem_append_right _ (by rw [he.pre.wr]; simp), o, rfl,
      by simp only [scrLen, scratchWords]; omega⟩

/-- Data in an input. -/
theorem dok_in (he : Ent p s₀) {i L nb : Nat} (hR : (⟨(arg s₀ i).setWidth 64, L⟩ : Region) ∈ s₀.rd)
    (hS : Region.Disjoint ⟨(arg s₀ i).setWidth 64, L⟩ (aR s₀ 7 scrLen))
    (hK : (sStk s₀ (vstk p)).Disjoint ⟨(arg s₀ i).setWidth 64, L⟩) (hfit : (arg s₀ i).toNat + L ≤ 2 ^ 32)
    (hnb : nb ≤ L) (hlt : nb < 2 ^ 32) : DOk p s₀ (arg s₀ i) nb := by
  have hsub : Region.Sub (reg32 (arg s₀ i) nb) ⟨(arg s₀ i).setWidth 64, L⟩ := Region.sub_prefix hnb
  refine ⟨by omega, hlt, ?_, ?_, ?_, ⟨_, List.mem_append_left _ hR, 0, by simp, by simpa using hnb⟩⟩
  · exact (hS.sub_left hsub).sub_right (scr_part _ (by rw [eSt]; omega))
  · exact (hS.sub_left hsub).sub_right (scr_part _ (by rw [eKs]; omega))
  · exact (he.stkD hK he.cStkSub).sub_right hsub


theorem hash_eq (p : Params) :
    Impl.SlhDsa.X86.Shake.hashM' p [.mem Impl.SlhDsa.X86.Verify.vSig, .scr Layout.oPkSeed, .scr Layout.oPkRoot]
      (.scr Layout.oDigest) p.m =
    .seq (.block Impl.SlhDsa.X86.Shake.zeroState)
      (.seq (Impl.SlhDsa.X86.Shake.kabs (.mem Impl.SlhDsa.X86.Verify.vSig) (.imm p.n) (.imm (p.n * 0)))
      (.seq (Impl.SlhDsa.X86.Shake.kabs (.scr Layout.oPkSeed) (.imm p.n) (.imm (p.n * 1)))
      (.seq (Impl.SlhDsa.X86.Shake.kabs (.scr Layout.oPkRoot) (.imm p.n) (.imm (p.n * 2)))
      (.seq (Impl.SlhDsa.X86.Shake.kabs (.scr oHdr) (.imm 2) (.imm (p.n * 3)))
      (.seq (Impl.SlhDsa.X86.Shake.kabs (.mem Impl.SlhDsa.X86.Shake.aCtx) (.mem Impl.SlhDsa.X86.Shake.aCtxLen) .ret)
      (.seq (Impl.SlhDsa.X86.Shake.kabs (.mem Impl.SlhDsa.X86.Shake.aMsg) (.mem Impl.SlhDsa.X86.Shake.aLen) .ret)
      (.seq (Impl.SlhDsa.X86.Shake.kpad .ret) (Impl.SlhDsa.X86.Shake.ksqz (.scr Layout.oDigest) p.m)))))))) := rfl

/-- The taint checks of the moves of the calls' arguments. -/
structure HashTaints (p : Params) : Prop where
  t1 : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (absArgs (.mem Impl.SlhDsa.X86.Verify.vSig)
    (.imm p.n) (.imm (p.n * 0))))) (.block [] 1024)).isSome = true
  t2 : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (absArgs (.scr Layout.oPkSeed)
    (.imm p.n) (.imm (p.n * 1))))) (.block [] 1024)).isSome = true
  t3 : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (absArgs (.scr Layout.oPkRoot)
    (.imm p.n) (.imm (p.n * 2))))) (.block [] 1024)).isSome = true
  t4 : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (absArgs (.scr oHdr)
    (.imm 2) (.imm (p.n * 3))))) (.block [] 1024)).isSome = true
  t5 : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (absArgs (.mem Impl.SlhDsa.X86.Shake.aCtx)
    (.mem Impl.SlhDsa.X86.Shake.aCtxLen) .ret))) (.block [] 1024)).isSome = true
  t6 : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (absArgs (.mem Impl.SlhDsa.X86.Shake.aMsg)
    (.mem Impl.SlhDsa.X86.Shake.aLen) .ret))) (.block [] 1024)).isSome = true
  t7 : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (padArgs .ret))) (.block [] 1024)).isSome = true
  t8 : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (setArgs (sqzArgs (.scr Layout.oDigest) p.m)))
    (.block [] 1024)).isSome = true

theorem hashTaints {p : Params} (hP : PS3 p) : HashTaints p := by
  rcases hP with rfl | rfl | rfl <;>
    exact ⟨by taint_decide, by taint_decide, by taint_decide, by taint_decide, by taint_decide, by taint_decide,
      by taint_decide, by taint_decide⟩


theorem PS3.sigLe {p : Params} (hP : PS3 p) : p.n ≤ p.sigLen := by rcases hP with rfl | rfl | rfl <;> decide
theorem PS3.m64 {p : Params} (hP : PS3 p) : p.m ≤ 64 := by rcases hP with rfl | rfl | rfl <;> decide
theorem PSV.sigLe {p : Params} (hP : PSV p) : p.n ≤ p.sigLen := by rcases hP with (rfl | rfl | rfl) | rfl <;> decide
theorem PSV.m64 {p : Params} (hP : PSV p) : p.m ≤ 64 := by rcases hP with (rfl | rfl | rfl) | rfl <;> decide

theorem rB_eq (he : Ent p s₀) (hsl : (arg s₀ 6).toNat = p.sigLen) {s : State} (hc : Ctx p s₀ s) :
    bytesAt s.mem ((arg s₀ 5).setWidth 64) p.n = rB p s₀ := by
  have hle := he.ps.sigLe
  have hsub : Region.Sub ⟨(arg s₀ 5).setWidth 64, p.n⟩ (sigRg s₀) := Region.sub_prefix (by omega)
  exact hc.bytes he (he.pre.sigScr.symm.sub_right hsub) (he.pre.kSig.sub_right hsub)
    (by have := he.pre.nSig; omega)

theorem toByte1 (x : Nat) : Spec.SlhDsa.toByte x 1 = [BitVec.ofNat 8 x] := by simp [Spec.SlhDsa.toByte]

/-- `H_msg` of `verify`'s inputs, as the code computes it. -/
theorem hash_piece (hP : PS3 p) :
    Piece (BPre p) (VPub p) (KC p) (fun s₀ s => KC p s₀ s ∧ bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = digOf p s₀)
      (Impl.SlhDsa.X86.Shake.hashM' p [.mem Impl.SlhDsa.X86.Verify.vSig, .scr Layout.oPkSeed, .scr Layout.oPkRoot]
        (.scr Layout.oDigest) p.m) := by
  have hT := hashTaints hP
  have hn := hP.n
  have hm := hP.m64
  have eP : Layout.oPkSeed = 3232 := rfl
  have eR : Layout.oPkRoot = 3264 := rfl
  have eH : oHdr = 2808 := rfl
  have eD : Layout.oDigest = 30304 := rfl
  rw [hash_eq]
  -- Zero the state.
  refine Piece.seq (B := fun s₀ s => KC p s₀ s ∧ stateAt s.mem (at' (SA s₀) Layout.oStream) = Spec.Sha3.zero)
    (pieceSse [.esp, .ebx] (fun s₀ s h₀ hk => (zero_wp h₀.1 hk).mono fun s' ⟨k', _, z⟩ => ⟨k', z⟩)
      (fun s₀ s₀' s s' _ _ hq h h' r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [h.ctx.sp, h'.ctx.sp, hq.esp]
        · rw [h.bx, h'.bx, hq.args 7 (by decide)]) zero_taint) ?_
  -- `R`.
  refine Piece.seq (B := fun s₀ s => KC p s₀ s ∧ Repr s.mem (at' (SA s₀) Layout.oStream) 136 (rB p s₀))
    (kabs_piece (.mem Impl.SlhDsa.X86.Verify.vSig) (.imm p.n) (.imm (p.n * 0)) (fun s₀ => arg s₀ 5) (fun _ => p.n)
      (fun _ => p.n * 0) hT.t1 (fun _ _ _ h => h.1) rfl
      (fun s₀ s h₀ h => ⟨aval_arg h₀.1 h.1.ctx (by decide), rfl, rfl⟩)
      (fun s₀ s₀' _ _ hq => ⟨hq.args 5 (by decide), rfl, rfl⟩)
      (fun s₀ h₀ => ⟨by omega, dok_in h₀.1 (by rw [h₀.1.pre.rd]; simp) h₀.1.pre.sigScr h₀.1.pre.kSig h₀.1.pre.nSig
        (by rw [h₀.2.2]; exact hP.sigLe) (by omega)⟩)
      fun s₀ s s' h₀ h k' _ hR _ => ⟨k', ?_⟩) ?_
  · have := hR [] (Proof.MlKem.repr_nil h.2) rfl
    rwa [List.nil_append, rB_eq h₀.1 h₀.2.2 h.1.ctx] at this
  -- `PK.seed`.
  refine Piece.seq (B := fun s₀ s => KC p s₀ s ∧
      Repr s.mem (at' (SA s₀) Layout.oStream) 136 (rB p s₀ ++ seedB p s₀))
    (kabs_piece (.scr Layout.oPkSeed) (.imm p.n) (.imm (p.n * 1)) (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 Layout.oPkSeed)
      (fun _ => p.n) (fun _ => p.n * 1) hT.t2 (fun _ _ _ h => h.1) rfl
      (fun s₀ s h₀ h => ⟨aval_scr h.1 _, rfl, rfl⟩)
      (fun s₀ s₀' _ _ hq => ⟨by rw [hq.args 7 (by decide)], rfl, rfl⟩)
      (fun s₀ h₀ => ⟨by omega, dok_scr h₀.1 (by rw [eP]; omega)⟩)
      fun s₀ s s' h₀ h k' _ hR _ => ⟨k', ?_⟩) ?_
  · have := hR _ h.2 (by rw [rB_length]; omega)
    rwa [scr32 h₀.1 (by rw [eP]; omega), h.1.seed] at this
  -- `PK.root`.
  refine Piece.seq (B := fun s₀ s => KC p s₀ s ∧
      Repr s.mem (at' (SA s₀) Layout.oStream) 136 (rB p s₀ ++ seedB p s₀ ++ rootB p s₀))
    (kabs_piece (.scr Layout.oPkRoot) (.imm p.n) (.imm (p.n * 2)) (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 Layout.oPkRoot)
      (fun _ => p.n) (fun _ => p.n * 2) hT.t3 (fun _ _ _ h => h.1) rfl
      (fun s₀ s h₀ h => ⟨aval_scr h.1 _, rfl, rfl⟩)
      (fun s₀ s₀' _ _ hq => ⟨by rw [hq.args 7 (by decide)], rfl, rfl⟩)
      (fun s₀ h₀ => ⟨by omega, dok_scr h₀.1 (by rw [eR]; omega)⟩)
      fun s₀ s s' h₀ h k' _ hR _ => ⟨k', ?_⟩) ?_
  · have := hR _ h.2 (by rw [List.length_append, rB_length, seedB_length]; omega)
    rwa [scr32 h₀.1 (by rw [eR]; omega), h.1.root] at this
  -- `0 ‖ ctx_len`.
  refine Piece.seq (B := fun s₀ s => KC p s₀ s ∧
      Repr s.mem (at' (SA s₀) Layout.oStream) 136 (rB p s₀ ++ seedB p s₀ ++ rootB p s₀ ++ hdrB s₀) ∧
      (s.gpr .eax).toNat = (p.n * 3 + 2) % 136)
    (kabs_piece (.scr oHdr) (.imm 2) (.imm (p.n * 3)) (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 oHdr)
      (fun _ => 2) (fun _ => p.n * 3) hT.t4 (fun _ _ _ h => h.1) rfl
      (fun s₀ s h₀ h => ⟨aval_scr h.1 _, rfl, rfl⟩)
      (fun s₀ s₀' _ _ hq => ⟨by rw [hq.args 7 (by decide)], rfl, rfl⟩)
      (fun s₀ h₀ => ⟨by omega, dok_scr h₀.1 (by rw [eH]; omega)⟩)
      fun s₀ s s' h₀ h k' _ hR he => ⟨k', ?_, he⟩) ?_
  · have := hR _ h.2 (by rw [List.length_append, List.length_append, rB_length, seedB_length, rootB_length]; omega)
    rwa [scr32 h₀.1 (by rw [eH]; omega), h.1.hdr] at this
  -- The context string.
  refine Piece.seq (B := fun s₀ s => KC p s₀ s ∧
      Repr s.mem (at' (SA s₀) Layout.oStream) 136 (rB p s₀ ++ seedB p s₀ ++ rootB p s₀ ++ hdrB s₀ ++ ctxB s₀) ∧
      (s.gpr .eax).toNat = ((p.n * 3 + 2) % 136 + (arg s₀ 4).toNat) % 136)
    (kabs_piece (.mem Impl.SlhDsa.X86.Shake.aCtx) (.mem Impl.SlhDsa.X86.Shake.aCtxLen) .ret (fun s₀ => arg s₀ 3)
      (fun s₀ => (arg s₀ 4).toNat) (fun _ => (p.n * 3 + 2) % 136) hT.t5 (fun _ _ _ h => h.1) rfl
      (fun s₀ s h₀ h => ⟨aval_arg h₀.1 h.1.ctx (i := 3) (by decide),
        by rw [show aval s (.mem Impl.SlhDsa.X86.Shake.aCtxLen) = arg s₀ 4 from aval_arg h₀.1 h.1.ctx (by decide)]; simp,
        Proof.MlKem.X86.eq_ofNat_of_toNat h.2.2⟩)
      (fun s₀ s₀' _ _ hq => ⟨hq.args 3 (by decide), by rw [hq.args 4 (by decide)], rfl⟩)
      (fun s₀ h₀ => ⟨Nat.mod_lt _ (by decide), dok_in h₀.1 (by rw [h₀.1.pre.rd]; simp) h₀.1.pre.ctxScr h₀.1.pre.kCtx
        h₀.1.pre.nCtx (Nat.le_refl _) (arg s₀ 4).isLt⟩)
      fun s₀ s s' h₀ h k' _ hR he => ⟨k', ?_, he⟩) ?_
  · have := hR _ h.2.1 (by
      rw [List.length_append, List.length_append, List.length_append, rB_length, seedB_length, rootB_length]
      simp only [hdrB, List.length_cons, List.length_nil]; omega)
    rwa [h.1.ctx.ctx h₀.1] at this
  -- The message.
  refine Piece.seq (B := fun s₀ s => KC p s₀ s ∧ Repr s.mem (at' (SA s₀) Layout.oStream) 136 (hIn p s₀) ∧
      (s.gpr .eax).toNat = (((p.n * 3 + 2) % 136 + (arg s₀ 4).toNat) % 136 + (arg s₀ 2).toNat) % 136)
    (kabs_piece (.mem Impl.SlhDsa.X86.Shake.aMsg) (.mem Impl.SlhDsa.X86.Shake.aLen) .ret (fun s₀ => arg s₀ 1)
      (fun s₀ => (arg s₀ 2).toNat) (fun s₀ => ((p.n * 3 + 2) % 136 + (arg s₀ 4).toNat) % 136) hT.t6
      (fun _ _ _ h => h.1) rfl
      (fun s₀ s h₀ h => ⟨aval_arg h₀.1 h.1.ctx (i := 1) (by decide),
        by rw [show aval s (.mem Impl.SlhDsa.X86.Shake.aLen) = arg s₀ 2 from aval_arg h₀.1 h.1.ctx (by decide)]; simp,
        Proof.MlKem.X86.eq_ofNat_of_toNat h.2.2⟩)
      (fun s₀ s₀' _ _ hq => ⟨hq.args 1 (by decide), by rw [hq.args 2 (by decide)], by rw [hq.args 4 (by decide)]⟩)
      (fun s₀ h₀ => ⟨Nat.mod_lt _ (by decide), dok_in h₀.1 (by rw [h₀.1.pre.rd]; simp) h₀.1.pre.msgScr h₀.1.pre.kMsg
        h₀.1.pre.nMsg (Nat.le_refl _) (arg s₀ 2).isLt⟩)
      fun s₀ s s' h₀ h k' _ hR he => ⟨k', ?_, he⟩) ?_
  · have := hR _ h.2.1 (by
      rw [List.length_append, List.length_append, List.length_append, List.length_append, rB_length, seedB_length,
        rootB_length]
      simp only [hdrB, ctxB, List.length_cons, List.length_nil, Proof.MlKem.bytesAt_length]; omega)
    rwa [h.1.ctx.msg h₀.1] at this
  -- Pad and squeeze.
  refine Piece.seq (B := fun s₀ s => KC p s₀ s ∧ stateAt s.mem (at' (SA s₀) Layout.oStream) =
      absorb 136 (pad 136 Spec.Sha3.shakeSuffix (hIn p s₀)))
    (kpad_piece .ret (fun s₀ => (((p.n * 3 + 2) % 136 + (arg s₀ 4).toNat) % 136 + (arg s₀ 2).toNat) % 136) hT.t7
      (fun _ _ _ h => h.1) rfl (fun s₀ s h₀ h => Proof.MlKem.X86.eq_ofNat_of_toNat h.2.2)
      (fun s₀ s₀' _ _ hq => by rw [hq.args 2 (by decide), hq.args 4 (by decide)])
      (fun _ _ _ _ => Nat.mod_lt _ (by decide))
      fun s₀ s s' h₀ h k' _ hS => ⟨k', hS _ h.2.1 ?_⟩) ?_
  · simp only [hIn, hdrB, ctxB, msgB, List.length_append, rB_length, seedB_length, rootB_length, List.length_cons,
      List.length_nil, Proof.MlKem.bytesAt_length]
    omega
  exact ksqz_piece Layout.oDigest p.m (by rw [eD]; omega) hT.t8 (fun _ _ _ h => h.1)
    fun s₀ s s' h₀ h k' _ hd => ⟨k', by rw [hd, h.2, digOf_shake hP.fam, Proof.MlKem.shake256_eq]⟩

end Digest

end VG.Proof.SlhDsa.X86.VerifyTop
