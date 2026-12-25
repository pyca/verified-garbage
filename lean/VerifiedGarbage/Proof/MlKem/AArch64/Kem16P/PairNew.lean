module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairOf
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AArch64.InterleavePairs
import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairOf
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairTiming
meta import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
meta import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
meta import VerifiedGarbage.TCB.Axioms

/-!
# Two pairs of an odd matrix, with more work in their third state

`sqXof`, the main squeezes of `Kem16P.kgPairXof`: they compute the first three
blocks of the final entry's stream. `sqMix`, those of `Kem16P.kgPairMix`: they
compute a polynomial of the noise and absorb the first two blocks of `ek`. For
each, what a squeeze does and that it leaks only public data, as
`Kem16P.pairOf_ok` and `Kem16P.pairOf_relCT` ask of it.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR outAddr)
open VG.Proof.Sha3.AArch64.Neon.X2 (callR)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Paired (rateR21 Rate21 Blocks blockAt streamR block_sub suffix)
open VG.Proof.MlKem.AArch64.Noise (rateR Rate128)
open VG.Proof.MlKem.AArch64.Hybrid (stepRegs step3Writes frame startWrites startRegs3 SqLay StepLay clobbered
  hstate hstate_zero dB SrcOk regEq x3call_relCT step3_relCT blockAt_eq)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Proof.Sha3 (iterF iterF_succ)
open VG.Spec.Sha3 (stateAt bytesAt keccakF)

/-! ## The stream of the final entry in the third state -/

/-- **The third state set to the padded block of entry `a` of the matrix**, its seed at `R`. -/
theorem xofWords_ok {k a : Nat} {s : State} {st R : Addr} (h27 : s.gpr .x27 = st)
    (hR : st + BitVec.ofNat 64 KG.SB = R) (hWin : Covers [stR st] s.wr) (hRW : (stR st).Disjoint ⟨R, 32⟩)
    (hRin : Covers [⟨R, 32⟩] (s.rd ++ s.wr)) :
    WP isa (.block ((List.range 25).flatMap (Impl.MlKem.AArch64.Kem16P.xofWord k a))) s fun t =>
      Keep [.x9] s t ∧ Frame [stR st] s.mem t.mem ∧ stateAt t.mem st = Paired.seedState s.mem R a k := by
  refine WP.mono (wp_range_flatMap (M := isa) (N := 25) (fun w (t : State) =>
      Keep [.x9] s t ∧ Frame [stR st] s.mem t.mem ∧
        ∀ j < w, t.mem.readW (st + BitVec.ofNat 64 (8 * j)) 64 = (Paired.seedState s.mem R a k)[j]!)
    (fun w t hw ⟨kt, ft, wt⟩ => ?_) 25 (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun t ⟨kt, ft, wt⟩ =>
      ⟨kt, ft, Vector.ext fun i hi => by
        simp only [stateAt, Vector.getElem_ofFn]
        rw [wt i hi, getElem!_pos _ i hi]⟩
  have hc : (stR st).Contains (st + BitVec.ofNat 64 (8 * w)) 8 :=
    Offset.contains_base st (by omega_using [hw]) (by omega_using [hw])
  have store : ∀ u : State, Only [.x9] t u → u.gpr .x9 = (Paired.seedState s.mem R a k)[w]! →
      WP isa (.block [.str .x .x9 .x27 (KG.ST + 8 * w)]) u fun v =>
        Keep [.x9] s v ∧ Frame [stR st] s.mem v.mem ∧
        ∀ j < w + 1, v.mem.readW (st + BitVec.ofNat 64 (8 * j)) 64 = (Paired.seedState s.mem R a k)[j]! := by
    intro u hu e
    refine wp_strx (a := st + BitVec.ofNat 64 (8 * w))
      ⟨by simp only [KG.ST]; omega_using [], by simp only [KG.ST]; omega_using [hw]⟩
      (by rw [hu.get .x27 (by decide), kt.get .x27 (by decide), h27]; simp only [KG.ST, Nat.zero_add])
      (by rw [hu.wr, kt.wr]; exact hWin _ _ ⟨_, List.mem_singleton_self _, hc⟩) fun v hv => wp_nil ?_
    have hm : v.mem = u.mem.writeW (st + BitVec.ofNat 64 (8 * w)) (u.gpr .x9) := hv.mem
    refine ⟨(kt.trans (hu.keep.trans hv.keep)).mono (by simp), ?_, fun j hj => ?_⟩
    · rw [hm, hu.mem]; exact ft.writeW (List.mem_singleton_self _) _ hc
    · rw [hm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Mem.readW_writeW_sep (sep_off st (.inl (by omega_using [hj])) (by omega_arith) (by omega_using [hw])) (by decide),
          hu.mem]
        exact wt j hj
      · rw [Mem.readW_writeW_self64, e]
  have hget := Paired.seedState_get s.mem R a k hw
  unfold Impl.MlKem.AArch64.Kem16P.xofWord
  by_cases h4 : w < 4
  · rw [ite_eq_left h4]
    have hc' : (⟨R, 32⟩ : Region).Contains (R + BitVec.ofNat 64 (8 * w)) 8 :=
      Offset.contains_base R (by omega_using [h4]) (by omega_using [hw])
    refine wp_ldrx (a := R + BitVec.ofNat 64 (8 * w))
      ⟨by simp only [KG.SB]; omega_using [], by simp only [KG.SB]; omega_using [h4]⟩
      (by rw [kt.get .x27 (by decide), h27, ← hR, ptr_add])
      (by rw [kt.rd, kt.wr]; exact hRin _ _ ⟨_, List.mem_singleton_self _, hc'⟩) fun u hu e => ?_
    refine store u hu ?_
    rw [e, hget, ite_eq_left h4]
    exact ft.readW (r := ⟨R, 32⟩) hc' (fun r hr => by rw [List.mem_singleton.mp hr]; exact hRW.symm) (by decide)
  · rw [ite_eq_right h4]
    by_cases h4' : w = 4
    · rw [ite_eq_left h4']
      refine wp_movz fun u hu e => wp_movk1 fun v hv e' => store v ((hu.trans hv).mono (by simp)) ?_
      rw [e', e, hget, ite_eq_right h4, ite_eq_left h4']; rfl
    · rw [ite_eq_right h4']
      by_cases h20 : w = 20
      · rw [ite_eq_left h20]
        refine wp_x (d := .x9) (v := 0x8000000000000000) (by rfl) fun u hu e => store u hu ?_
        rw [e, hget, ite_eq_right h4, ite_eq_right h4', ite_eq_left h20]
      · rw [ite_eq_right h20]
        refine wp_movz fun u hu e => store u hu ?_
        rw [e, hget, ite_eq_right h4, ite_eq_right h4', ite_eq_right h20]; rfl

/-- **The first 21 words of the third state to `x2`.** -/
theorem xofOut_ok {s : State} {st Bf : Addr} {S : Spec.Sha3.State}
    (h28 : s.gpr .x27 = st) (h2 : s.gpr .x2 = Bf)
    (hS : stateAt s.mem st = S) (hin : Covers [stR st] (s.rd ++ s.wr)) (hout : Covers [rateR21 Bf] s.wr)
    (hd : (stR st).Disjoint (rateR21 Bf)) :
    WP isa (.block (Impl.MlKem.AArch64.Kem16P.xofOut)) s fun t =>
      Keep [.x9] s t ∧ Frame [rateR21 Bf] s.mem t.mem ∧ Rate21 t.mem Bf S := by
  unfold Impl.MlKem.AArch64.Kem16P.xofOut
  refine WP.mono (wp_range_flatMap (M := isa) (N := 21) (fun k (t : State) =>
      Keep [.x9] s t ∧ Frame [rateR21 Bf] s.mem t.mem ∧ ∀ j < k, t.mem.readW (outAddr Bf j) 64 = S[j]!)
    (fun k t hk ⟨kt, ft, wt⟩ => ?_) 21 (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩) fun t ⟨kt, ft, wt⟩ => ⟨kt, ft, wt⟩
  have hc : (stR st).Contains (st + BitVec.ofNat 64 (8 * k)) 8 :=
    Offset.contains_base st (by omega_using [hk]) (by omega_using [hk])
  have hbc : (rateR21 Bf).Contains (outAddr Bf k) 8 := Offset.contains_base Bf (by omega_using [hk]) (by omega_using [hk])
  refine wp_ldrx (a := st + BitVec.ofNat 64 (8 * k))
    ⟨by simp only [KG.ST]; omega_using [], by simp only [KG.ST]; omega_using [hk]⟩
    (by rw [kt.get .x27 (by decide), h28]; simp only [KG.ST, Nat.zero_add])
    (by rw [kt.rd, kt.wr]; exact hin _ _ ⟨_, List.mem_singleton_self _, hc⟩) fun u hu e => ?_
  refine wp_strx (a := outAddr Bf k) ⟨by omega_using [], by omega_using [hk]⟩
    (by rw [hu.get .x2 (by decide), kt.get .x2 (by decide), h2]; rfl)
    (by rw [hu.wr, kt.wr]; exact hout _ _ ⟨_, List.mem_singleton_self _, hbc⟩) fun v hv => wp_nil ?_
  have hm : v.mem = u.mem.writeW (outAddr Bf k) (u.gpr .x9) := hv.mem
  have hv9 : u.gpr .x9 = S[k]! := by
    rw [e, ft.readW hc (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (by decide), ← hS]
    simp only [stateAt]
    rw [getElem!_pos _ k (by omega_using [hk]), Vector.getElem_ofFn]
  refine ⟨(kt.trans (hu.keep.trans hv.keep)).mono (by simp), ?_, fun j hj => ?_⟩
  · rw [hm, hu.mem]; exact ft.writeW (List.mem_singleton_self _) _ hbc
  · rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [show outAddr Bf j = Bf + BitVec.ofNat 64 (8 * j) from rfl,
        show outAddr Bf k = Bf + BitVec.ofNat 64 (8 * k) from rfl,
        Mem.readW_writeW_sep (sep_off Bf (.inl (by omega_using [hj])) (by omega_arith) (by omega_using [hk])) (by decide), hu.mem]
      exact wt j hj
    · rw [Mem.readW_writeW_self64, hv9]

/-- The call of `xofOut` for the bytes from `off`. -/
def xofOutCall (off : Nat) : Prog isa :=
  .seq (.block (ptrTo .x2 .x27 off))
    (Impl.MlKem.AArch64.Paired.linked "vg_mlkem_xof_out" (.block Impl.MlKem.AArch64.Kem16P.xofOut))

theorem xofOutCall_ok {off : Nat} (hbo : off < 65536) {s : State} {p st Bf : Addr} {S : Spec.Sha3.State}
    (h19 : s.gpr .x19 = p) (h28 : s.gpr .x27 = st) (hB : st + BitVec.ofNat 64 off = Bf)
    (hS : stateAt s.mem st = S) (hin : Covers [stR st] (s.rd ++ s.wr)) (hout : Covers [rateR21 Bf] s.wr)
    (hC : Covers [callR (p + 1536)] s.wr) (hd : (stR st).Disjoint (rateR21 Bf))
    (hSC : (stR st).Disjoint (callR (p + 1536))) (hCF : (callR (p + 1536)).Disjoint (rateR21 Bf)) :
    WP isa (xofOutCall off) s fun t =>
      Keep [.x2, .x9, .x16, .x17] s t ∧ Frame [rateR21 Bf, callR (p + 1536)] s.mem t.mem ∧ Rate21 t.mem Bf S := by
  refine WP.seq (wp_ptrTo' (by decide) hbo fun u ku u2 => ?_)
  refine WP.mono (Paired.linked_ok (rs := [.x9]) (P := fun t =>
      Frame [rateR21 Bf, callR (p + 1536)] s.mem t.mem ∧ Rate21 t.mem Bf S) ((ku.get .x19).trans h19)
    (by rw [ku.wr]; exact hC _ _ ⟨_, List.mem_singleton_self _, Paired.linkSlot_contains p⟩) (by decide) (by decide)
    (fun u v _ mv h => by rw [mv]; exact h) fun e ke me _ => ?_)
    fun t ⟨kt, ft⟩ => ⟨(ku.keep.trans kt).mono (by decide), ft⟩
  have fe : Frame [callR (p + 1536)] s.mem e.mem := by
    rw [me, ku.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Paired.linkSlot_contains p)
  refine WP.mono (xofOut_ok ((ke.get .x27).trans ((ku.get .x27).trans h28))
    ((ke.get .x2).trans (by rw [u2, h28, hB])) ((VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fe (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hSC)).trans hS)
    (by rw [ke.rd, ke.wr, ku.rd, ku.wr]; exact hin) (by rw [ke.wr, ku.wr]; exact hout) hd) fun t ⟨kt, ft, ht⟩ => ?_
  exact ⟨kt, ft.readW (r := callR (p + 1536)) (Paired.linkSlot_contains p) (by
      intro r hr; rw [List.mem_singleton.mp hr]; exact hCF) (by decide),
    (fe.mono (by simp)).trans (ft.mono (by simp)), ht⟩

/-- **A main squeeze that also squeezes the third state** `S` into the bytes from `Bf`. -/
theorem slotXof_ok (L : KemLay) (blk : Nat) {S' : Impl.MlKem.AArch64.Hybrid.HSrc} {s : State} {p a b e st Bf : Addr}
    {A B S : Spec.Sha3.State} (hbo : KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L + 168 * blk < 65536)
    (h19 : s.gpr .x19 = p) (h20 : s.gpr .x20 = a) (h21 : s.gpr .x21 = b) (h28 : s.gpr .x27 = st)
    (hB : st + BitVec.ofNat 64 (KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L + 168 * blk) = Bf)
    (pair : PairAt s.mem p A B) (hS : stateAt s.mem st = S) (hl : StepLay S' p a b e st s)
    (hout : Covers [rateR21 Bf] s.wr) (dSF : (stR st).Disjoint (rateR21 Bf)) (dPF : (pairR p).Disjoint (rateR21 Bf))
    (dAF : (rateR21 a).Disjoint (rateR21 Bf)) (dBF : (rateR21 b).Disjoint (rateR21 Bf))
    (dCF : (callR (p + 1536)).Disjoint (rateR21 Bf)) :
    WP isa (Impl.MlKem.AArch64.Kem16P.slotXof sha3 L blk) s fun t =>
      Keep stepRegs s t ∧
      Frame (step3Writes p a b st s.sp ++ [rateR21 Bf]) s.mem t.mem ∧
      PairAt t.mem p (keccakF A) (keccakF B) ∧
      Rate21 t.mem a (keccakF A) ∧ Rate21 t.mem b (keccakF B) ∧
      t.gpr .x20 = a + 168 ∧ t.gpr .x21 = b + 168 ∧
      Rate21 t.mem Bf (keccakF S) ∧ stateAt t.mem st = keccakF S := by
  unfold Impl.MlKem.AArch64.Kem16P.slotXof
  refine WP.seq (WP.mono (Hybrid.x3call_ok (sha3 := sha3) (q := p + 1536) h19 rfl h28 pair hS hl.dPS hl.dPC hl.dSC
    hl.fC hl.cov hl.sp hl.fP hl.fS) fun v ⟨kv, fv, pv, sv⟩ => ?_)
  refine WP.seq (WP.mono (Paired.squeezeTailCall_ok (by rw [kv.get .x19, h19]) (by rw [kv.get .x20, h20])
    (by rw [kv.get .x21, h21]) pv
    (fun i hi => by rw [kv.rd, kv.wr]; exact hl.hin i hi)
    (fun i hi => by rw [kv.wr]; exact hl.hwa i hi) (fun i hi => by rw [kv.wr]; exact hl.hwb i hi)
    hl.dAB hl.dPA hl.dPB hl.dPC hl.dCA hl.dCB (by rw [kv.wr]; exact Hybrid.covers_mono hl.cov (by simp)))
    fun w ⟨kw, fw, aw, bw, w20, w21⟩ => ?_)
  have sw : stateAt w.mem st = keccakF S := by
    rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fw (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl; exact hl.dSA; exact hl.dSB; exact hl.dSC), sv]
  have kuw := kv.trans kw
  refine WP.mono (xofOutCall_ok hbo (by rw [kuw.get .x19, h19]) (by rw [kuw.get .x27, h28]) hB sw
    (by rw [kuw.rd, kuw.wr]; exact Covers.right (Hybrid.covers_mono hl.cov (by simp)))
    (by rw [kuw.wr]; exact hout) (by rw [kuw.wr]; exact Hybrid.covers_mono hl.cov (by simp)) dSF hl.dSC dCF)
    fun t ⟨kt, ft, rt⟩ => ?_
  refine ⟨(kuw.trans kt).mono (by simp [stepRegs, clobbered]), ?_, ?_,
    rate21_frame aw ft (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact dAF; exact hl.dCA.symm),
    rate21_frame bw ft (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact dBF; exact hl.dCB.symm),
    by rw [kt.get .x20 (by decide), w20], by rw [kt.get .x21 (by decide), w21], rt, ?_⟩
  · exact ((fv.mono (by simp [step3Writes])).trans (fw.mono (by simp [step3Writes]))).trans
      (ft.mono (by simp [step3Writes]))
  · exact VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame
      (VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame pv fw (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl; exact hl.dPA; exact hl.dPB; exact hl.dPC)) ft (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact dPF; exact hl.dPC)
  · rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame ft (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl; exact dSF; exact hl.dSC), sw]

theorem xofWords_relCT (k a : Nat) {σ₁ σ₂ : State} (sp : σ₁.sp = σ₂.sp) (h28 : σ₁.gpr .x27 = σ₂.gpr .x27) :
    RelCT isa (Eq2 σ₁ σ₂) (.block ((List.range 25).flatMap (Impl.MlKem.AArch64.Kem16P.xofWord k a))) TT := by
  obtain ⟨hc, h⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x27])
      (Code.eraseOff (.block ((List.range 25).flatMap (Impl.MlKem.AArch64.Kem16P.xofWord 1 0)))) hc).isSome = true :=
    ⟨_, by taint_decide⟩
  refine rel_taint [.x27] sp (fun r hr => by rw [List.mem_singleton.mp hr]; exact h28)
    ⟨hc, VG.AArch64.Taint.isSome_check_of_eraseOff ?_ h⟩
  simp only [Code.eraseOff, List.map_flatMap]
  refine congrArg (fun f => Code.block (List.flatMap f (List.range 25))) (funext fun w => ?_)
  simp only [Impl.MlKem.AArch64.Kem16P.xofWord]
  split <;> (try split) <;> (try split) <;>
    simp only [List.map_append, List.map_cons, List.map_nil, Instr.eraseOff]

theorem xofOutCall_relCT {off : Nat} (h4 : 4096 ≤ off) {σ₁ σ₂ : State}
    (sp : σ₁.sp = σ₂.sp) (h19 : σ₁.gpr .x19 = σ₂.gpr .x19) (h28 : σ₁.gpr .x27 = σ₂.gpr .x27) :
    RelCT isa (Eq2 σ₁ σ₂) (xofOutCall off) TT := by
  have hs : ¬ off < 4096 := Nat.not_lt.mpr h4
  obtain ⟨hc, h⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x27])
      (Code.eraseOff (xofOutCall 4096)) hc).isSome = true := ⟨_, by taint_decide⟩
  exact rel_taint [.x19, .x27] sp (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h19
      · exact h28) ⟨hc, VG.AArch64.Taint.isSome_check_of_eraseOff (by
    simp only [xofOutCall, Code.eraseOff, Impl.MlKem.AArch64.ptrTo, ite_eq_right hs,
      ite_eq_right (show ¬ 4096 < 4096 by decide),
      List.map_cons, List.map_nil, Instr.eraseOff]) h⟩

/-- **That main squeeze** leaks only its public pointers. -/
theorem slotXof_relCT (L : KemLay) (blk : Nat) {S' : Impl.MlKem.AArch64.Hybrid.HSrc} {σ₁ σ₂ : State}
    {p a b e st : Addr} {A₁ B₁ A₂ B₂ : Spec.Sha3.State}
    (h4 : 4096 ≤ KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L + 168 * blk)
    (h19₁ : σ₁.gpr .x19 = p) (h20₁ : σ₁.gpr .x20 = a) (h21₁ : σ₁.gpr .x21 = b) (h28₁ : σ₁.gpr .x27 = st)
    (h19₂ : σ₂.gpr .x19 = p) (h20₂ : σ₂.gpr .x20 = a) (h21₂ : σ₂.gpr .x21 = b) (h28₂ : σ₂.gpr .x27 = st)
    (sp : σ₁.sp = σ₂.sp) (pair₁ : PairAt σ₁.mem p A₁ B₁) (pair₂ : PairAt σ₂.mem p A₂ B₂)
    (hl₁ : StepLay S' p a b e st σ₁) (hl₂ : StepLay S' p a b e st σ₂) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Kem16P.slotXof sha3 L blk) TT := by
  unfold Impl.MlKem.AArch64.Kem16P.slotXof
  have c₁ := hl₁.callLay
  have c₂ := hl₂.callLay
  refine rel_seq (x3call_relCT (sha3 := sha3) c₁ c₂ h19₁ h19₂ h28₁ h28₂ sp)
    (Hybrid.x3call_ok (sha3 := sha3) (S := stateAt σ₁.mem st) h19₁ c₁.hq h28₁ pair₁ rfl c₁.d01 c₁.d02 c₁.d12 c₁.f2 c₁.cov
      c₁.sp c₁.f0 c₁.f1)
    (Hybrid.x3call_ok (sha3 := sha3) (S := stateAt σ₂.mem st) h19₂ c₂.hq h28₂ pair₂ rfl c₂.d01 c₂.d02 c₂.d12 c₂.f2 c₂.cov
      c₂.sp c₂.f0 c₂.f1)
    fun v₁ v₂ ⟨k₁, _, pv₁, _⟩ ⟨k₂, _, pv₂, _⟩ => ?_
  refine rel_seq (Hybrid.squeezeTailCall_relCT (by rw [k₁.sp, k₂.sp, sp])
      (by rw [k₁.get .x19 (by simp [clobbered]), k₂.get .x19 (by simp [clobbered]), h19₁, h19₂])
      (by rw [k₁.get .x20 (by simp [clobbered]), k₂.get .x20 (by simp [clobbered]), h20₁, h20₂])
      (by rw [k₁.get .x21 (by simp [clobbered]), k₂.get .x21 (by simp [clobbered]), h21₁, h21₂]))
    (Paired.squeezeTailCall_ok (by rw [k₁.get .x19, h19₁]) (by rw [k₁.get .x20, h20₁])
      (by rw [k₁.get .x21, h21₁]) pv₁ (fun i hi => by rw [k₁.rd, k₁.wr]; exact hl₁.hin i hi)
      (fun i hi => by rw [k₁.wr]; exact hl₁.hwa i hi) (fun i hi => by rw [k₁.wr]; exact hl₁.hwb i hi)
      hl₁.dAB hl₁.dPA hl₁.dPB hl₁.dPC hl₁.dCA hl₁.dCB
      (by rw [k₁.wr]; exact Hybrid.covers_mono hl₁.cov (by simp)))
    (Paired.squeezeTailCall_ok (by rw [k₂.get .x19, h19₂]) (by rw [k₂.get .x20, h20₂])
      (by rw [k₂.get .x21, h21₂]) pv₂ (fun i hi => by rw [k₂.rd, k₂.wr]; exact hl₂.hin i hi)
      (fun i hi => by rw [k₂.wr]; exact hl₂.hwa i hi) (fun i hi => by rw [k₂.wr]; exact hl₂.hwb i hi)
      hl₂.dAB hl₂.dPA hl₂.dPB hl₂.dPC hl₂.dCA hl₂.dCB
      (by rw [k₂.wr]; exact Hybrid.covers_mono hl₂.cov (by simp)))
    fun w₁ w₂ ⟨kw₁, _⟩ ⟨kw₂, _⟩ => ?_
  exact xofOutCall_relCT h4 (by rw [kw₁.sp, kw₂.sp, k₁.sp, k₂.sp, sp])
    (by rw [kw₁.get .x19, kw₂.get .x19, k₁.get .x19 (by simp [clobbered]),
      k₂.get .x19 (by simp [clobbered]), h19₁, h19₂])
    (by rw [kw₁.get .x27, kw₂.get .x27, k₁.get .x27 (by simp [clobbered]),
      k₂.get .x27 (by simp [clobbered]), h28₁, h28₂])

/-- The main squeezes of the pair that also squeezes the final entry's stream. -/
def sqXof (sha3 : Impl.Sha3.AArch64.PairKernel) (L : KemLay) (b : Nat) : Prog isa :=
  if b = 0 then .seq (.block ((List.range 25).flatMap
      (Impl.MlKem.AArch64.Kem16P.xofWord L.k (Impl.MlKem.AArch64.Kem16P.lastIdx L))))
    (Impl.MlKem.AArch64.Kem16P.slotXof sha3 L 0)
  else Impl.MlKem.AArch64.Kem16P.slotXof sha3 L b

/-- After `k` of them: `k` blocks of the stream from `S` at `Bf`, and the state after them. -/
def XofJ (st Bf : Addr) (S : Spec.Sha3.State) (k : Nat) (m : Mem) : Prop :=
  Blocks m Bf k S ∧ (1 ≤ k → stateAt m st = iterF k S)

/-- What the final entry's stream, at `Bf` from the seed at `R`, needs of the pair's memory. -/
structure XofLay (S' : Impl.MlKem.AArch64.Hybrid.HSrc) (p e st R Bf : Addr) (s : State) : Prop where
  lay : LayX p st [streamR Bf] s
  sq : SqLay S' p e st s
  h28 : s.gpr .x27 = st
  hR : st + BitVec.ofNat 64 KG.SB = R
  rin : Covers [⟨R, 32⟩] (s.rd ++ s.wr)
  dSR : (stR st).Disjoint ⟨R, 32⟩
  dPR : (Region.mk p 2048).Disjoint ⟨R, 32⟩
  fR : (frame s.sp).Disjoint ⟨R, 32⟩
  dRX : (Region.mk R 32).Disjoint (streamR Bf)
  bout : Covers [streamR Bf] s.wr
  dSX : (stR st).Disjoint (streamR Bf)
  fX : (frame s.sp).Disjoint (streamR Bf)

theorem pairSeed_frame {m m' : Mem} {R : Addr} {a k : Nat} {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (Region.mk R 32).Disjoint r) : Paired.seedState m' R a k = Paired.seedState m R a k := by
  apply Vector.ext; intro i hi
  simp only [Paired.seedState, Vector.getElem_ofFn]
  split
  · rw [hf.readW (r := ⟨R, 32⟩) (Offset.contains_base R (by omega_arith) (by omega_arith)) hd (by decide)]
  · rfl

/-- **The main squeezes with the final entry's stream.** -/
theorem sqXof_ok (L : KemLay) {S' : Impl.MlKem.AArch64.Hybrid.HSrc} {s₀ v : State} {p e st R Bf : Addr}
    {A B : Spec.Sha3.State} (hbo : KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L + 504 < 65536)
    (hB : st + BitVec.ofNat 64 (KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L) = Bf)
    (hl : XofLay S' p e st R Bf s₀) {k : Nat} (hk : k < 3)
    (h : SInvX s₀ p st [streamR Bf] A B
      (XofJ st Bf (Paired.seedState s₀.mem R (Impl.MlKem.AArch64.Kem16P.lastIdx L) L.k)) k v) :
    WP isa (sqXof sha3 L k) v (SqPost p st [streamR Bf] A B
      (XofJ st Bf (Paired.seedState s₀.mem R (Impl.MlKem.AArch64.Kem16P.lastIdx L) L.k)) k v) := by
  generalize hS : Paired.seedState s₀.mem R (Impl.MlKem.AArch64.Kem16P.lastIdx L) L.k = S at h ⊢
  have sub : ∀ {o n : Nat}, o + n ≤ 2048 → Region.Sub ⟨p + BitVec.ofNat 64 o, n⟩ ⟨p, 2048⟩ :=
    fun h => Offset.sub_base p h
  have bs : Region.Sub (rateR21 (blockAt Bf k)) (streamR Bf) := block_sub Bf hk
  have hBk : st + BitVec.ofNat 64 (KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L + 168 * k) = blockAt Bf k := by
    rw [← hB, blockAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h28 : v.gpr .x27 = st := (h.keep.get .x27 (by decide)).trans hl.h28
  have hkb : KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L + 168 * k < 65536 := by omega_using [hbo, hk]
  -- The squeeze itself, from a state that differs from `v` by the third state alone.
  have go : ∀ u, Keep [.x9] v u → Frame [stR st] v.mem u.mem → stateAt u.mem st = iterF k S →
      WP isa (Impl.MlKem.AArch64.Kem16P.slotXof sha3 L k) u (SqPost p st [streamR Bf] A B (XofJ st Bf S) k v) := by
    intro u ku fu su
    have kvu := h.keep.trans ku
    have sl : StepLay S' p (blockAt (p + 400) k) (blockAt (p + 904) k) e st u :=
      (hl.sq.frame kvu.rd kvu.wr kvu.sp).stepLay hk
    have pu : PairAt u.mem p (iterF k A) (iterF k B) :=
      VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame h.pair fu (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact sl.dPS)
    have wX : Covers [rateR21 (blockAt Bf k)] u.wr := by
      rw [kvu.wr]
      exact (Covers.of_sub fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact ⟨_, List.mem_singleton_self _, 168 * k, rfl, by simp only [rateR21, streamR]; omega_using [hk]⟩).trans hl.bout
    have ea : blockAt (p + 400) k = p + BitVec.ofNat 64 (400 + 168 * k) := blockAt_eq p 400 k
    have eb : blockAt (p + 904) k = p + BitVec.ofNat 64 (904 + 168 * k) := blockAt_eq p 904 k
    have dpx : ∀ {o n : Nat}, o + n ≤ 2048 → (Region.mk (p + BitVec.ofNat 64 o) n).Disjoint (rateR21 (blockAt Bf k)) :=
      fun ho => ((hl.lay.dPX _ (List.mem_singleton_self _)).sub_left (sub ho)).sub_right bs
    refine WP.mono (slotXof_ok (sha3 := sha3) L k hkb ((ku.get .x19).trans h.ptr) ((ku.get .x20).trans h.pa)
      ((ku.get .x21).trans h.pb) ((ku.get .x27).trans h28) hBk pu su sl wX (hl.dSX.sub_right bs)
      (((hl.lay.dPX _ (List.mem_singleton_self _)).sub_left (Region.sub_prefix (by decide : 400 ≤ 2048))).sub_right bs)
      (by rw [ea]; exact dpx (by omega_using [hk])) (by rw [eb]; exact dpx (by omega_using [hk]))
      (dpx (o := 1536) (n := 136) (by decide)))
      fun t ⟨kt, ft, pt, at', bt, t20, t21, rt, st'⟩ => ?_
    rw [ku.sp] at ft
    have fvt : Frame (step3Writes p (blockAt (p + 400) k) (blockAt (p + 904) k) st v.sp ++ [rateR21 (blockAt Bf k)])
        v.mem t.mem := (fu.mono (by simp [step3Writes])).trans ft
    refine ⟨(ku.trans kt).mono (by simp [stepRegs, clobbered]), fvt.sub fun r hr => ?_, pt, at', bt, t20, t21,
      fun j hj => ?_, fun _ => by rw [st', iterF_succ]⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · exact ⟨streamR Bf, by simp, by rw [List.mem_singleton.mp hr]; exact bs⟩
    · by_cases hjk : j = k
      · subst hjk; rw [iterF_succ]; exact rt
      · have hj' : j < k := by omega_using [hj, hjk]
        have bj : Region.Sub (rateR21 (blockAt Bf j)) (streamR Bf) := block_sub Bf (by omega_using [hj', hk])
        refine rate21_frame (h.extra.1 j hj') fvt fun r hr => ?_
        have dxp : ∀ {o n : Nat}, o + n ≤ 2048 → (rateR21 (blockAt Bf j)).Disjoint (Region.mk (p + BitVec.ofNat 64 o) n) :=
          fun ho => (((hl.lay.dPX _ (List.mem_singleton_self _)).sub_left (sub ho)).sub_right bj).symm
        simp only [step3Writes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
        · exact (((hl.lay.dPX _ (List.mem_singleton_self _)).sub_left (Region.sub_prefix (by decide : 400 ≤ 2048))).sub_right bj).symm
        · rw [ea]; exact dxp (by omega_using [hk])
        · rw [eb]; exact dxp (by omega_using [hk])
        · exact dxp (o := 1536) (n := 136) (by decide)
        · exact (hl.dSX.sub_right bj).symm
        · rw [h.keep.sp]; exact (hl.fX.sub_right bj).symm
        · exact Offset.disjoint Bf (by omega_using [hj']) (by omega_using [hj', hk]) (by omega_using [hk])
  unfold sqXof
  split
  · rename_i h0
    subst h0
    refine WP.seq (WP.mono (xofWords_ok (k := L.k) (a := Impl.MlKem.AArch64.Kem16P.lastIdx L) h28 hl.hR
      (by rw [h.keep.wr]; exact hl.sq.state) hl.dSR (by rw [h.keep.rd, h.keep.wr]; exact hl.rin)) fun u ⟨ku, fu, su⟩ => ?_)
    refine go u ku fu ?_
    rw [su, ← hS]
    exact pairSeed_frame h.frame fun r hr => by
      simp only [startWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl) | rfl
      · exact hl.dPR.symm
      · exact hl.dSR.symm
      · exact hl.fR.symm
      · exact hl.dRX
  · rename_i h0
    exact go v (Keep.refl _ _) (Frame.refl _ _) (h.extra.2 (Nat.one_le_iff_ne_zero.mpr h0))

theorem sqXof_relCT (L : KemLay) {S' : Impl.MlKem.AArch64.Hybrid.HSrc} {s₁ s₂ v₁ v₂ : State} {p e st R Bf : Addr}
    {A₁ B₁ A₂ B₂ : Spec.Sha3.State} {J₁ J₂ : Nat → Mem → Prop}
    (h4 : 4096 ≤ KG.AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx L)
    (hl₁ : XofLay S' p e st R Bf s₁) (hl₂ : XofLay S' p e st R Bf s₂) (sp : s₁.sp = s₂.sp) {k : Nat} (hk : k < 3)
    (h₁ : SInvX s₁ p st [streamR Bf] A₁ B₁ J₁ k v₁) (h₂ : SInvX s₂ p st [streamR Bf] A₂ B₂ J₂ k v₂) :
    RelCT isa (Eq2 v₁ v₂) (sqXof sha3 L k) TT := by
  have h28₁ : v₁.gpr .x27 = st := (h₁.keep.get .x27 (by decide)).trans hl₁.h28
  have h28₂ : v₂.gpr .x27 = st := (h₂.keep.get .x27 (by decide)).trans hl₂.h28
  have spv : v₁.sp = v₂.sp := by rw [h₁.keep.sp, h₂.keep.sp, sp]
  have go : ∀ u₁ u₂, Keep [.x9] v₁ u₁ → Frame [stR st] v₁.mem u₁.mem → Keep [.x9] v₂ u₂ →
      Frame [stR st] v₂.mem u₂.mem → RelCT isa (Eq2 u₁ u₂) (Impl.MlKem.AArch64.Kem16P.slotXof sha3 L k) TT := by
    intro u₁ u₂ k₁ f₁ k₂ f₂
    have l₁ := (hl₁.sq.frame (h₁.keep.trans k₁).rd (h₁.keep.trans k₁).wr (h₁.keep.trans k₁).sp).stepLay hk
    have l₂ := (hl₂.sq.frame (h₂.keep.trans k₂).rd (h₂.keep.trans k₂).wr (h₂.keep.trans k₂).sp).stepLay hk
    exact slotXof_relCT (sha3 := sha3) L k (Nat.le_trans h4 (Nat.le_add_right _ _))
      ((k₁.get .x19).trans h₁.ptr) ((k₁.get .x20).trans h₁.pa) ((k₁.get .x21).trans h₁.pb) ((k₁.get .x27).trans h28₁)
      ((k₂.get .x19).trans h₂.ptr) ((k₂.get .x20).trans h₂.pa) ((k₂.get .x21).trans h₂.pb) ((k₂.get .x27).trans h28₂)
      (by rw [k₁.sp, k₂.sp, spv])
      (VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame h₁.pair f₁ (fun r hr => by rw [List.mem_singleton.mp hr]; exact l₁.dPS))
      (VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame h₂.pair f₂ (fun r hr => by rw [List.mem_singleton.mp hr]; exact l₂.dPS))
      l₁ l₂
  unfold sqXof
  split
  · rename_i h0
    subst h0
    exact rel_seq (xofWords_relCT L.k (Impl.MlKem.AArch64.Kem16P.lastIdx L) spv (h28₁.trans h28₂.symm))
      (xofWords_ok h28₁ hl₁.hR (by rw [h₁.keep.wr]; exact hl₁.sq.state) hl₁.dSR (by rw [h₁.keep.rd, h₁.keep.wr]; exact hl₁.rin))
      (xofWords_ok h28₂ hl₂.hR (by rw [h₂.keep.wr]; exact hl₂.sq.state) hl₂.dSR (by rw [h₂.keep.rd, h₂.keep.wr]; exact hl₂.rin))
      fun u₁ u₂ ⟨k₁, f₁, _⟩ ⟨k₂, f₂, _⟩ => go u₁ u₂ k₁ f₁ k₂ f₂
  · exact go v₁ v₂ (Keep.refl _ _) (Frame.refl _ _) (Keep.refl _ _) (Frame.refl _ _)

/-! ## `PRF₂` and the first two blocks of `ek` in the third state -/

/-- The all-zero third state. -/
theorem zeroThird_ok {s : State} {st : Addr} (h28 : s.gpr .x27 = st) (hw : Covers [stR st] s.wr) :
    WP isa (.block (zeroState .x27 KG.ST)) s fun t =>
      Keep [.x0, .x9] s t ∧ Frame [stR st] s.mem t.mem ∧ stateAt t.mem st = Spec.Sha3.zero := by
  refine wp_ptrTo (by decide) (by decide) fun s₁ h₁ e₁ => wp_movz fun s₂ h₂ e₂ => ?_
  have k₂ := h₁.trans h₂
  have hin : ∀ k < 25, InRegions s₂.wr (st + BitVec.ofNat 64 (8 * k)) 8 := fun k hk => by
    rw [k₂.wr]
    exact hw _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base st (by omega_using [hk]) (by omega_using [hk])⟩
  refine WP.mono (WP.preservedV (Interleave.WP.of_expand (zstores_ok st 25 (by decide) (by rw [e₂]; rfl)
    (by rw [h₂.get .x0, e₁, h28]; exact BitVec.add_zero _) hin)) (hc := by lit_decide))
    fun t ⟨⟨g', r', w', p', z', f'⟩, hv⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [r', k₂.rd], by rw [w', k₂.wr], by rw [p', k₂.sp],
    fun r hr => (hv r hr).trans (k₂.keep.vcs r hr)⟩, by rw [← k₂.mem]; exact f', stateAt_zero' fun k hk => z' k hk⟩
  rw [g']; exact k₂.keep.gpr r (by simpa using hr)

/-- What that pair needs of its memory: `r` of `PRF₂(r, N)` at `R`, its output at `Bf`, the message at `e`. -/
structure MixLay (S : Impl.MlKem.AArch64.Hybrid.HSrc) (p e st R Bf : Addr) (s : State) : Prop where
  lay : LayX p st [rateR Bf] s
  sq : SqLay S p e st s
  h25 : s.gpr S.r + BitVec.ofNat 64 S.base = e
  h28 : s.gpr .x27 = st
  hR : st + BitVec.ofNat 64 KG.SG = R
  rin : Covers [⟨R, 32⟩] (s.rd ++ s.wr)
  dSR : (stR st).Disjoint ⟨R, 32⟩
  dPR : (Region.mk p 2048).Disjoint ⟨R, 32⟩
  fR : (frame s.sp).Disjoint ⟨R, 32⟩
  bout : Covers [rateR Bf] s.wr
  dSX : (stR st).Disjoint (rateR Bf)
  fX : (frame s.sp).Disjoint (rateR Bf)
  dRX : (Region.mk R 32).Disjoint (rateR Bf)
  dEX : (Region.mk e S.len).Disjoint (rateR Bf)

/-- After `k` of its main squeezes: `PRF₂(r, N)`'s output, then the state of the hash of `E`. -/
def MixJ (S : Impl.MlKem.AArch64.Hybrid.HSrc) (st R Bf : Addr) (N : Nat) (m₀ : Mem) (E : List Byte) (k : Nat)
    (m : Mem) : Prop :=
  (1 ≤ k → Rate128 m Bf (keccakF (Noise.seedState m₀ R N))) ∧ (2 ≤ k → stateAt m st = hstate E (k - 1) (dB S))

/-- The main squeezes of that pair. -/
def sqMix (sha3 : Impl.Sha3.AArch64.PairKernel) (S : Impl.MlKem.AArch64.Hybrid.HSrc) (bt N b : Nat) : Prog isa :=
  if b = 0 then Impl.MlKem.AArch64.Kem16P.slotPrf sha3 KG.SG bt N
  else if b = 1 then .seq (.block (zeroState .x27 KG.ST)) (Impl.MlKem.AArch64.Hybrid.step3 sha3 S 0)
  else Impl.MlKem.AArch64.Hybrid.step3 sha3 S 1

theorem MixLay.slotLay {S : Impl.MlKem.AArch64.Hybrid.HSrc} {p e st R Bf : Addr} {s v : State}
    (h : MixLay S p e st R Bf s) {rs : List Reg} (kv : Keep rs s v) {k : Nat} (hk : k < 3) :
    SlotLay p (blockAt (p + 400) k) (blockAt (p + 904) k) st R Bf v := by
  have sl := (h.sq.frame kv.rd kv.wr kv.sp).stepLay hk
  have ea : blockAt (p + 400) k = p + BitVec.ofNat 64 (400 + 168 * k) := blockAt_eq p 400 k
  have eb : blockAt (p + 904) k = p + BitVec.ofNat 64 (904 + 168 * k) := blockAt_eq p 904 k
  have dpx : ∀ {o n : Nat}, o + n ≤ 2048 → (Region.mk (p + BitVec.ofNat 64 o) n).Disjoint (rateR Bf) :=
    fun ho => (h.lay.dPX _ (List.mem_singleton_self _)).sub_left (Offset.sub_base p ho)
  exact ⟨sl.cov, sl.hin, sl.hwa, sl.hwb, sl.sp, sl.dAB, sl.dPA, sl.dPB, sl.dPS, sl.dPC, sl.dSC, sl.dSA, sl.dSB,
    sl.dCA, sl.dCB, sl.fP, sl.fS, sl.fC, by rw [kv.rd, kv.wr]; exact h.rin, h.dSR, by rw [kv.wr]; exact h.bout, h.dSX,
    by rw [ea]; exact dpx (by omega_using [hk]), by rw [eb]; exact dpx (by omega_using [hk]),
    (h.lay.dPX _ (List.mem_singleton_self _)).sub_left (Region.sub_prefix (by decide : 400 ≤ 2048)),
    h.dPR.sub_left (Offset.sub_base p (d := 1536) (n := 136) (by decide)), dpx (o := 1536) (n := 136) (by decide)⟩

/-- The message as the pair's entry has it. -/
theorem MixLay.ek {S : Impl.MlKem.AArch64.Hybrid.HSrc} {p e st R Bf : Addr} {s₀ v : State} (hS : SrcOk S)
    (hl : MixLay S p e st R Bf s₀) (hf : Frame (startWrites p st s₀.sp ++ [rateR Bf]) s₀.mem v.mem) :
    bytesAt v.mem e S.len = bytesAt s₀.mem e S.len :=
  VG.Proof.MlKem.bytesAt_frame hf (fun r hr => by
    simp only [startWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact hl.sq.dEP
    · exact hl.sq.dSE.symm
    · exact hl.sq.fE.symm
    · exact hl.dEX) (by have := hS.lim; omega_using [this])

/-- **The main squeezes with `PRF₂(r, N)` and two blocks of the message.** -/
theorem sqMix_ok (bt : Nat) {N : Nat} (hN : N < 256) (hbo : Impl.MlKem.AArch64.Kem16P.bufOff bt N < 65536)
    {S : Impl.MlKem.AArch64.Hybrid.HSrc} (hS : SrcOk S) (hlen : 136 * 1 < S.len) {s₀ v : State} {p e st R Bf : Addr}
    {A B : Spec.Sha3.State} (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff bt N) = Bf)
    (hl : MixLay S p e st R Bf s₀) {k : Nat} (hk : k < 3)
    (h : SInvX s₀ p st [rateR Bf] A B (MixJ S st R Bf N s₀.mem (bytesAt s₀.mem e S.len)) k v) :
    WP isa (sqMix sha3 S bt N k) v
      (SqPost p st [rateR Bf] A B (MixJ S st R Bf N s₀.mem (bytesAt s₀.mem e S.len)) k v) := by
  have h28 : v.gpr .x27 = st := (h.keep.get .x27 (by decide)).trans hl.h28
  have hek := MixLay.ek hS hl h.frame
  have sub : ∀ {o n : Nat}, o + n ≤ 2048 → Region.Sub ⟨p + BitVec.ofNat 64 o, n⟩ ⟨p, 2048⟩ :=
    fun h => Offset.sub_base p h
  have ea : blockAt (p + 400) k = p + BitVec.ofNat 64 (400 + 168 * k) := blockAt_eq p 400 k
  have eb : blockAt (p + 904) k = p + BitVec.ofNat 64 (904 + 168 * k) := blockAt_eq p 904 k
  have dxw : ∀ r ∈ step3Writes p (blockAt (p + 400) k) (blockAt (p + 904) k) st v.sp, (rateR Bf).Disjoint r := by
    intro r hr
    simp only [step3Writes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((hl.lay.dPX _ (List.mem_singleton_self _)).sub_left (Region.sub_prefix (by decide : 400 ≤ 2048))).symm
    · rw [ea]; exact ((hl.lay.dPX _ (List.mem_singleton_self _)).sub_left (sub (by omega_using [hk]))).symm
    · rw [eb]; exact ((hl.lay.dPX _ (List.mem_singleton_self _)).sub_left (sub (by omega_using [hk]))).symm
    · exact ((hl.lay.dPX _ (List.mem_singleton_self _)).sub_left (sub (o := 1536) (n := 136) (by decide))).symm
    · exact hl.dSX.symm
    · rw [h.keep.sp]; exact hl.fX.symm
  -- A squeeze that absorbs block `k - 1`, from a state that differs from `v` by the third state alone.
  have go : 1 ≤ k → ∀ u, Keep [.x0, .x9] v u → Frame [stR st] v.mem u.mem →
      stateAt u.mem st = hstate (bytesAt s₀.mem e S.len) (k - 1) (dB S) →
      WP isa (Impl.MlKem.AArch64.Hybrid.step3 sha3 S (k - 1)) u
        (SqPost p st [rateR Bf] A B (MixJ S st R Bf N s₀.mem (bytesAt s₀.mem e S.len)) k v) := by
    intro h1 u ku fu su
    have kvu := h.keep.trans ku
    have sl : StepLay S p (blockAt (p + 400) k) (blockAt (p + 904) k) e st u :=
      (hl.sq.frame kvu.rd kvu.wr kvu.sp).stepLay hk
    have pu : PairAt u.mem p (iterF k A) (iterF k B) :=
      VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame h.pair fu (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact sl.dPS)
    have eu : bytesAt u.mem e S.len = bytesAt s₀.mem e S.len :=
      (VG.Proof.MlKem.bytesAt_frame fu (fun r hr => by rw [List.mem_singleton.mp hr]; exact hl.sq.dSE.symm)
        (by have := hS.lim; omega_using [this])).trans hek
    refine WP.mono (Hybrid.step3_ok (sha3 := sha3) S hS ((ku.get .x19).trans h.ptr) ((ku.get .x20).trans h.pa)
      ((ku.get .x21).trans h.pb) (by rw [hS.keep kvu (by decide) (by decide)]; exact hl.h25)
      ((ku.get .x27).trans h28) (by omega_using [hlen, hk]) eu su pu sl)
      fun t ⟨kt, ft, pt, at', bt', st', t20, t21⟩ => ?_
    rw [ku.sp] at ft
    have fvt : Frame (step3Writes p (blockAt (p + 400) k) (blockAt (p + 904) k) st v.sp) v.mem t.mem :=
      (fu.mono (by simp [step3Writes])).trans ft
    refine ⟨(ku.trans kt).mono (by simp [stepRegs, clobbered]), fvt.mono fun r hr => List.mem_append_left _ hr,
      pt, at', bt', t20, t21, fun _ => rate128_frame (h.extra.1 h1) fvt dxw, fun _ => ?_⟩
    rw [st', Nat.sub_add_cancel h1]; rfl
  unfold sqMix
  split
  · rename_i h0
    subst h0
    refine WP.mono (slotPrf_ok (sha3 := sha3) KG.SG bt hN hbo h.ptr h.pa h.pb h28 hl.hR (by decide) hB h.pair
      (hl.slotLay h.keep (by decide))) fun t ⟨kt, ft, pt, at', bt', t20, t21, rt⟩ =>
        ⟨kt, ft, pt, at', bt', t20, t21, fun _ => ?_, fun h2 => absurd h2 (by decide)⟩
    rwa [seedState_frame h.frame (fun r hr => by
      simp only [startWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl) | rfl
      · exact hl.dPR.symm
      · exact hl.dSR.symm
      · exact hl.fR.symm
      · exact hl.dRX)] at rt
  · split
    · rename_i h0 h1
      subst h1
      exact WP.seq (WP.mono (zeroThird_ok h28 (by rw [h.keep.wr]; exact hl.sq.state)) fun u ⟨ku, fu, su⟩ =>
        go (by decide) u ku fu (by rw [su, hstate_zero]))
    · rename_i h0 h1
      have h2 : k = 2 := by omega_using [hk, h0, h1]
      subst h2
      exact go (by decide) v (Keep.refl _ _) (Frame.refl _ _) (h.extra.2 (by decide))

theorem zeroThird_relCT {σ₁ σ₂ : State} (sp : σ₁.sp = σ₂.sp) (h28 : σ₁.gpr .x27 = σ₂.gpr .x27) :
    RelCT isa (Eq2 σ₁ σ₂) (.block (zeroState .x27 KG.ST)) TT :=
  rel_taint [.x27] sp (fun r hr => by rw [List.mem_singleton.mp hr]; exact h28) ⟨_, by taint_decide⟩

theorem sqMix_relCT (bt : Nat) {N : Nat} (hN : N < 256) (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff bt N)
    {S : Impl.MlKem.AArch64.Hybrid.HSrc} (hS : SrcOk S) (hlen : 136 * 1 < S.len) {s₁ s₂ v₁ v₂ : State}
    {p e st R Bf : Addr} {A₁ B₁ A₂ B₂ : Spec.Sha3.State}
    (hl₁ : MixLay S p e st R Bf s₁) (hl₂ : MixLay S p e st R Bf s₂) (sp : s₁.sp = s₂.sp) {k : Nat} (hk : k < 3)
    (h₁ : SInvX s₁ p st [rateR Bf] A₁ B₁ (MixJ S st R Bf N s₁.mem (bytesAt s₁.mem e S.len)) k v₁)
    (h₂ : SInvX s₂ p st [rateR Bf] A₂ B₂ (MixJ S st R Bf N s₂.mem (bytesAt s₂.mem e S.len)) k v₂)
    (habs : ∀ b < 2, ∃ h, (taint.check (Taint.ofRegs [S.r, .x27])
      (.block (Impl.MlKem.AArch64.Hybrid.absorbBlock S b)) h).isSome = true) :
    RelCT isa (Eq2 v₁ v₂) (sqMix sha3 S bt N k) TT := by
  have h28₁ : v₁.gpr .x27 = st := (h₁.keep.get .x27 (by decide)).trans hl₁.h28
  have h28₂ : v₂.gpr .x27 = st := (h₂.keep.get .x27 (by decide)).trans hl₂.h28
  have spv : v₁.sp = v₂.sp := by rw [h₁.keep.sp, h₂.keep.sp, sp]
  have go : 1 ≤ k → ∀ u₁ u₂, Keep [.x0, .x9] v₁ u₁ → Frame [stR st] v₁.mem u₁.mem →
      stateAt u₁.mem st = hstate (bytesAt s₁.mem e S.len) (k - 1) (dB S) → Keep [.x0, .x9] v₂ u₂ →
      Frame [stR st] v₂.mem u₂.mem → stateAt u₂.mem st = hstate (bytesAt s₂.mem e S.len) (k - 1) (dB S) →
      RelCT isa (Eq2 u₁ u₂) (Impl.MlKem.AArch64.Hybrid.step3 sha3 S (k - 1)) TT := by
    intro h1 u₁ u₂ k₁ f₁ su₁ k₂ f₂ su₂
    have kk₁ := h₁.keep.trans k₁
    have kk₂ := h₂.keep.trans k₂
    have l₁ := (hl₁.sq.frame kk₁.rd kk₁.wr kk₁.sp).stepLay hk
    have l₂ := (hl₂.sq.frame kk₂.rd kk₂.wr kk₂.sp).stepLay hk
    have hlim : S.len ≤ 2 ^ 64 := by have := hS.lim; omega_using [this]
    exact step3_relCT (sha3 := sha3) S hS
      ((k₁.get .x19).trans h₁.ptr) ((k₁.get .x20).trans h₁.pa) ((k₁.get .x21).trans h₁.pb)
      (by rw [hS.keep kk₁ (by decide) (by decide)]; exact hl₁.h25) ((k₁.get .x27).trans h28₁)
      ((k₂.get .x19).trans h₂.ptr) ((k₂.get .x20).trans h₂.pa) ((k₂.get .x21).trans h₂.pb)
      (by rw [hS.keep kk₂ (by decide) (by decide)]; exact hl₂.h25) ((k₂.get .x27).trans h28₂)
      (by rw [k₁.sp, k₂.sp, spv]) (by omega_using [hlen, hk])
      ((VG.Proof.MlKem.bytesAt_frame f₁ (fun r hr => by rw [List.mem_singleton.mp hr]; exact hl₁.sq.dSE.symm) hlim).trans
        (MixLay.ek hS hl₁ h₁.frame)) su₁
      ((VG.Proof.MlKem.bytesAt_frame f₂ (fun r hr => by rw [List.mem_singleton.mp hr]; exact hl₂.sq.dSE.symm) hlim).trans
        (MixLay.ek hS hl₂ h₂.frame)) su₂
      (VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame h₁.pair f₁ (fun r hr => by rw [List.mem_singleton.mp hr]; exact l₁.dPS))
      (VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame h₂.pair f₂ (fun r hr => by rw [List.mem_singleton.mp hr]; exact l₂.dPS))
      l₁ l₂ (habs (k - 1) (by omega_using [hk]))
  unfold sqMix
  split
  · rename_i h0
    subst h0
    exact slotPrf_relCT (sha3 := sha3) KG.SG bt hN h4 h₁.ptr h₁.pa h₁.pb h28₁ h₂.ptr h₂.pa h₂.pb h28₂ spv hl₁.hR
      (by decide) h₁.pair h₂.pair (hl₁.slotLay h₁.keep (by decide)) (hl₂.slotLay h₂.keep (by decide))
  · split
    · rename_i h0 h1
      subst h1
      exact rel_seq (zeroThird_relCT spv (h28₁.trans h28₂.symm))
        (zeroThird_ok h28₁ (by rw [h₁.keep.wr]; exact hl₁.sq.state))
        (zeroThird_ok h28₂ (by rw [h₂.keep.wr]; exact hl₂.sq.state))
        fun u₁ u₂ ⟨k₁, f₁, z₁⟩ ⟨k₂, f₂, z₂⟩ => go (by decide) u₁ u₂ k₁ f₁ (by rw [z₁, hstate_zero]) k₂ f₂
          (by rw [z₂, hstate_zero])
    · rename_i h0 h1
      have h2 : k = 2 := by omega_using [hk, h0, h1]
      subst h2
      exact go (by decide) v₁ v₂ (Keep.refl _ _) (Frame.refl _ _) (h₁.extra.2 (by decide)) (Keep.refl _ _)
        (Frame.refl _ _) (h₂.extra.2 (by decide))

end VG.Proof.MlKem.AArch64.Kem16P
