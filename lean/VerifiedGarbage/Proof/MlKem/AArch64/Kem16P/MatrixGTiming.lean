module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.MatrixG
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.LastG
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.GSlot
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.MatrixTiming
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Env
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Reject
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.TaintEraseOff
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.RegSet
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Sums
import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.MatrixG
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.LastG
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.GSlot
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.MatrixTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Env
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Reject
meta import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Constants
meta import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintEraseOff
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.RegSet
meta import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Sums
meta import VerifiedGarbage.Proof.MlKem.AArch64.Shared
meta import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P

/-!
# The matrix with `G` in it leaks only public pointers and `ρ`

The singleton computing `G` (`lastG_relCT`): its start (`gPrep_relCT`): the
initialization, `G` (`stepG_relCT`), the first four PRF outputs
(`stepBX_relCT`) and the rejection's constants, each step relating the two
runs, as the three-state permutation's calls cannot be analysed by taint; then
the rejection, the full sampler and the restore as `lastCodeP_relCT`'s. The matrix
(`matrixG_relCT`): the pairs hashing `ek` as `matrixP_relCT`'s, the singleton
or the pair computing `G` (`pairGG_relCT`), then the pairs computing the other
PRF outputs.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Paired (LastInput seedBytes fullWrites exec_post seq_parts
  fullSampleCode_relCT restore_ct reject_relCT ct_eraseOff_eq SingleContext)

/-- The singleton's start: `G`, four PRF outputs and the rejection's constants. -/
def gPrep (sha3 : Impl.Sha3.AArch64.PairKernel) (sb ss a k tp N₀ : Nat) : Prog isa :=
  .seq (.block (Impl.MlKem.AArch64.Paired.init sb ss a a k))
    (.seq (Impl.MlKem.AArch64.Kem16P.stepG sha3)
      (.seq (.seq (.block (Impl.MlKem.AArch64.ptrTo .x21 .x27 (Impl.MlKem.AArch64.Kem16P.bufOff tp (N₀ + 2))))
        (.seq (Impl.MlKem.AArch64.Kem16P.stepBX sha3 Impl.MlKem.AArch64.KEM.RB tp N₀ (N₀ + 2))
          (Impl.MlKem.AArch64.Kem16P.stepBX sha3 Impl.MlKem.AArch64.KEM.RB tp (N₀ + 1) (N₀ + 3))))
        (.block Impl.MlKem.AArch64.Rej8.rejConsts)))

theorem ptrTo_eraseOff_big {d b : Reg} {o : Nat} (h : 4096 ≤ o) :
    (Impl.MlKem.AArch64.ptrTo d b o).map Instr.eraseOff = (Impl.MlKem.AArch64.ptrTo d b 4096).map Instr.eraseOff := by
  simp only [Impl.MlKem.AArch64.ptrTo, ite_eq_right (show ¬ o < 4096 by omega_using [h]),
    ite_eq_right (show ¬ (4096 : Nat) < 4096 by decide), List.map_cons, List.map_nil, Instr.eraseOff]

open VG.Proof.Sha3.AArch64.Neon (PairAt pairR)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Hybrid (CallLay x3call_relCT squeezeTailCall_relCT)
open VG.Proof.MlKem.AArch64.Paired (rateR21 Rate21 blockAt)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Spec.Sha3 (stateAt)

theorem regs2 {σ₁ σ₂ : State} {a b : Reg} (ha : σ₁.gpr a = σ₂.gpr a) (hb : σ₁.gpr b = σ₂.gpr b) :
    ∀ r ∈ [a, b], σ₁.gpr r = σ₂.gpr r := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ha
  · exact hb

theorem regs1 {σ₁ σ₂ : State} {a : Reg} (ha : σ₁.gpr a = σ₂.gpr a) : ∀ r ∈ [a], σ₁.gpr r = σ₂.gpr r := by
  intro r hr; rw [List.mem_singleton.mp hr]; exact ha

/-- **The main squeeze computing `G`** leaks only its public pointers. -/
theorem stepG_relCT {σ₁ σ₂ : State} {p a b st K : Addr} {A₁ B₁ A₂ B₂ : Spec.Sha3.State}
    (h19₁ : σ₁.gpr .x19 = p) (h20₁ : σ₁.gpr .x20 = a) (h21₁ : σ₁.gpr .x21 = b) (h28₁ : σ₁.gpr .x27 = st)
    (h26₁ : σ₁.gpr .x26 = K)
    (h19₂ : σ₂.gpr .x19 = p) (h20₂ : σ₂.gpr .x20 = a) (h21₂ : σ₂.gpr .x21 = b) (h28₂ : σ₂.gpr .x27 = st)
    (h26₂ : σ₂.gpr .x26 = K) (sp : σ₁.sp = σ₂.sp)
    (pair₁ : PairAt σ₁.mem p A₁ B₁) (pair₂ : PairAt σ₂.mem p A₂ B₂)
    (hl₁ : GLay p a b st K σ₁) (hl₂ : GLay p a b st K σ₂) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.MlKem.AArch64.Kem16P.stepG sha3) TT := by
  unfold Impl.MlKem.AArch64.Kem16P.stepG
  refine rel_seq (rel_taint [.x19, .x27] sp (regs2 (h19₁.trans h19₂.symm) (h28₁.trans h28₂.symm))
      ⟨_, by taint_decide⟩)
    (gBlock_lay h19₁ h28₁ pair₁ hl₁) (gBlock_lay h19₂ h28₂ pair₂ hl₂)
    fun u₁ u₂ ⟨ku₁, _, pu₁⟩ ⟨ku₂, _, pu₂⟩ => ?_
  refine rel_seq (Hybrid.plainStep_relCT (sha3 := sha3) (by rw [ku₁.sp, ku₂.sp, sp])
      (by rw [ku₁.get .x19 (by decide), ku₂.get .x19 (by decide), h19₁, h19₂])
      (by rw [ku₁.get .x20 (by decide), ku₂.get .x20 (by decide), h20₁, h20₂])
      (by rw [ku₁.get .x21 (by decide), ku₂.get .x21 (by decide), h21₁, h21₂]))
    (Paired.plainStep_ok (sha3 := sha3) (by rw [ku₁.get .x19 (by decide), h19₁])
      (by rw [ku₁.get .x20 (by decide), h20₁]) (by rw [ku₁.get .x21 (by decide), h21₁]) pu₁
      (fun i hi => by rw [ku₁.rd, ku₁.wr]; exact hl₁.hin i hi)
      (fun i hi => by rw [ku₁.wr]; exact hl₁.hwa i hi) (fun i hi => by rw [ku₁.wr]; exact hl₁.hwb i hi)
      hl₁.dAB hl₁.dPA hl₁.dPB hl₁.dPC hl₁.dCA hl₁.dCB (by rw [ku₁.wr]; exact Hybrid.covers_mono hl₁.cov (by simp))
      (by rw [ku₁.sp]; omega_using [hl₁.sp])
      (by rw [ku₁.sp]; exact (hl₁.fP.sub_left (below_sub (sp := σ₁.sp) (a := 48) (b := 128) (by decide) (by decide))).symm)
      (by rw [ku₁.sp]; exact (hl₁.fC.sub_left (below_sub (sp := σ₁.sp) (a := 48) (b := 128) (by decide) (by decide))).symm))
    (Paired.plainStep_ok (sha3 := sha3) (by rw [ku₂.get .x19 (by decide), h19₂])
      (by rw [ku₂.get .x20 (by decide), h20₂]) (by rw [ku₂.get .x21 (by decide), h21₂]) pu₂
      (fun i hi => by rw [ku₂.rd, ku₂.wr]; exact hl₂.hin i hi)
      (fun i hi => by rw [ku₂.wr]; exact hl₂.hwa i hi) (fun i hi => by rw [ku₂.wr]; exact hl₂.hwb i hi)
      hl₂.dAB hl₂.dPA hl₂.dPB hl₂.dPC hl₂.dCA hl₂.dCB (by rw [ku₂.wr]; exact Hybrid.covers_mono hl₂.cov (by simp))
      (by rw [ku₂.sp]; omega_using [hl₂.sp])
      (by rw [ku₂.sp]; exact (hl₂.fP.sub_left (below_sub (sp := σ₂.sp) (a := 48) (b := 128) (by decide) (by decide))).symm)
      (by rw [ku₂.sp]; exact (hl₂.fC.sub_left (below_sub (sp := σ₂.sp) (a := 48) (b := 128) (by decide) (by decide))).symm))
    fun v₁ v₂ ⟨kv₁, _⟩ ⟨kv₂, _⟩ => ?_
  have k₁ := ku₁.trans kv₁
  have k₂ := ku₂.trans kv₂
  have hr : ∀ r ∈ [Reg.x19, .x27, .x26], v₁.gpr r = v₂.gpr r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [k₁.get .x19 (by decide), k₂.get .x19 (by decide), h19₁, h19₂]
    · rw [k₁.get .x27 (by decide), k₂.get .x27 (by decide), h28₁, h28₂]
    · rw [k₁.get .x26 (by decide), k₂.get .x26 (by decide), h26₁, h26₂]
  exact rel_taint [.x19, .x27, .x26] (by rw [k₁.sp, k₂.sp, sp]) hr ⟨_, by taint_decide⟩

/-- **A main squeeze after `G`** leaks only its public pointers. -/
theorem stepBX_relCT (L : Impl.MlKem.AArch64.KemLay) {init₁ init₂ s₁ s₂ : State} {p st K B₀ : Addr}
    {A₁ A₂ : Spec.Sha3.State} {N₀ j N N' : Nat}
    (hNj : N = N₀ + j) (hN'j : N' = N₀ + j + 2) (hj : j < 2) (hN : N₀ + 3 < 256)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀)
    (hl₁ : LayG p st K B₀ init₁) (hl₂ : LayG p st K B₀ init₂)
    (e28₁ : init₁.gpr .x27 = st) (e28₂ : init₂.gpr .x27 = st) (sp : init₁.sp = init₂.sp)
    (h₁ : GInvB init₁ p st B₀ A₁ N₀ j s₁) (h₂ : GInvB init₂ p st B₀ A₂ N₀ j s₂) :
    RelCT isa (Eq2 s₁ s₂)
      (Impl.MlKem.AArch64.Kem16P.stepBX sha3 Impl.MlKem.AArch64.KEM.RB (Impl.MlKem.AArch64.KEM.TP L) N N') TT := by
  subst hNj hN'j
  obtain hls₁ := hl₁.frame h₁.keep.rd h₁.keep.wr h₁.keep.sp
  obtain hls₂ := hl₂.frame h₂.keep.rd h₂.keep.wr h₂.keep.sp
  obtain ⟨B₁, pair₁⟩ := h₁.pair
  obtain ⟨B₂, pair₂⟩ := h₂.pair
  obtain subP : Region.Sub (pairR p) ⟨p, 2048⟩ := Region.sub_prefix (by decide : 400 ≤ 2048)
  obtain cP₁ : Covers [pairR p] s₁.wr := by
    simpa only [BitVec.add_zero, pairR] using Hybrid.cov_scratch (o := 0) (n := 400) hls₁.scratch (by decide)
  obtain cP₂ : Covers [pairR p] s₂.wr := by
    simpa only [BitVec.add_zero, pairR] using Hybrid.cov_scratch (o := 0) (n := 400) hls₂.scratch (by decide)
  obtain s28₁ : s₁.gpr .x27 = st := (h₁.keep.get .x27).trans e28₁
  obtain s28₂ : s₂.gpr .x27 = st := (h₂.keep.get .x27).trans e28₂
  obtain sps : s₁.sp = s₂.sp := by rw [h₁.keep.sp, h₂.keep.sp, sp]
  obtain ⟨hc, hr⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x19, .x27])
      (Code.eraseOff (.block (Impl.MlKem.AArch64.Kem16P.reinitB 0 0))) hc).isSome = true := ⟨_, by taint_decide⟩
  unfold Impl.MlKem.AArch64.Kem16P.stepBX
  refine rel_seq (rel_taint [.x19, .x27] sps (regs2 (h₁.ptr.trans h₂.ptr.symm) (s28₁.trans s28₂.symm))
      ⟨hc, VG.AArch64.Taint.isSome_check_of_eraseOff (by
        simp only [Code.eraseOff, Impl.MlKem.AArch64.Kem16P.reinitB, prfWords_eraseOff]) hr⟩)
    (reinitB_ok (N := N₀ + j + 2) (by omega_arith) h₁.ptr (by rw [s28₁]) pair₁ cP₁
      (hls₁.dPR.sub_left subP) (Covers.right hls₁.rout))
    (reinitB_ok (N := N₀ + j + 2) (by omega_arith) h₂.ptr (by rw [s28₂]) pair₂ cP₂
      (hls₂.dPR.sub_left subP) (Covers.right hls₂.rout))
    fun u₁ u₂ ⟨ku₁, _, pu₁⟩ ⟨ku₂, _, pu₂⟩ => ?_
  obtain hlu₁ := hl₁.frame (ku₁.rd.trans h₁.keep.rd) (ku₁.wr.trans h₁.keep.wr) (ku₁.sp.trans h₁.keep.sp)
  obtain hlu₂ := hl₂.frame (ku₂.rd.trans h₂.keep.rd) (ku₂.wr.trans h₂.keep.wr) (ku₂.sp.trans h₂.keep.sp)
  exact slotPrf_relCT (sha3 := sha3) Impl.MlKem.AArch64.KEM.RB (Impl.MlKem.AArch64.KEM.TP L) (N := N₀ + j)
    (by omega_arith) (by simp only [Impl.MlKem.AArch64.Kem16P.bufOff] at h4 ⊢; omega_arith)
    ((ku₁.get .x19).trans h₁.ptr) ((ku₁.get .x20).trans h₁.pa) ((ku₁.get .x21).trans h₁.pb)
    ((ku₁.get .x27).trans s28₁)
    ((ku₂.get .x19).trans h₂.ptr) ((ku₂.get .x20).trans h₂.pa) ((ku₂.get .x21).trans h₂.pb)
    ((ku₂.get .x27).trans s28₂) (by rw [ku₁.sp, ku₂.sp, sps]) rfl (by decide) pu₁ pu₂
    (hlu₁.slotLay hj) (hlu₂.slotLay hj)

/-- The invariant of the squeezes after `G`, as `G` and the pointer to the PRF
buffers leave it. -/
theorem gInv0 (L : Impl.MlKem.AArch64.KemLay) {v w : State} {p st B₀ : Addr} {A B : Spec.Sha3.State} {N₀ : Nat}
    (pv : PairAt v.mem p (VG.Spec.Sha3.keccakF A) B)
    (av : Rate21 v.mem (blockAt (p + 400) 0) (VG.Spec.Sha3.keccakF A))
    (v19 : v.gpr .x19 = p) (v20 : v.gpr .x20 = blockAt (p + 400) 0 + 168) (v28 : v.gpr .x27 = st)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (ow : Only [.x21] v w)
    (e21 : w.gpr .x21 = v.gpr .x27 +
      BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2))) :
    GInvB w p st B₀ A N₀ 0 w := by
  have mw : w.mem = v.mem := ow.mem
  refine ⟨Keep.refl _ _, ⟨_, by rw [mw]; exact pv⟩, ?_, ?_, ?_, Frame.refl _ _, fun j hj => ?_,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · rw [ow.get .x19 (by decide), v19]
  · rw [ow.get .x20 (by decide), v20]
    show (p + 400 + BitVec.ofNat 64 (168 * 0)) + BitVec.ofNat 64 168 = p + 400 + BitVec.ofNat 64 (168 * (0 + 1))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [e21, v28, ← hB]; simp only [bufAt, Impl.MlKem.AArch64.Kem16P.bufOff]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n => st + BitVec.ofNat 64 n) (by omega_arith)
  · obtain rfl : j = 0 := by omega_arith
    rw [mw]; exact av

/-- The pointer to the PRF buffers and the two squeezes after `G`. -/
abbrev gX (sha3 : Impl.Sha3.AArch64.PairKernel) (tp N₀ : Nat) : Prog isa :=
  .seq (.block (Impl.MlKem.AArch64.ptrTo .x21 .x27 (Impl.MlKem.AArch64.Kem16P.bufOff tp (N₀ + 2))))
    (.seq (Impl.MlKem.AArch64.Kem16P.stepBX sha3 Impl.MlKem.AArch64.KEM.RB tp N₀ (N₀ + 2))
      (Impl.MlKem.AArch64.Kem16P.stepBX sha3 Impl.MlKem.AArch64.KEM.RB tp (N₀ + 1) (N₀ + 3)))

theorem gX_ok (L : Impl.MlKem.AArch64.KemLay) {v : State} {p st K B₀ : Addr} {A B : Spec.Sha3.State} {N₀ : Nat}
    (hN : N₀ + 3 < 256) (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2) < 65536)
    (hl : LayG p st K B₀ v)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (pv : PairAt v.mem p (VG.Spec.Sha3.keccakF A) B)
    (av : Rate21 v.mem (blockAt (p + 400) 0) (VG.Spec.Sha3.keccakF A))
    (v19 : v.gpr .x19 = p) (v20 : v.gpr .x20 = blockAt (p + 400) 0 + 168) (v28 : v.gpr .x27 = st) :
    WP isa (gX sha3 (Impl.MlKem.AArch64.KEM.TP L) N₀) v fun t => t.gpr .x19 = p ∧ t.sp = v.sp := by
  refine WP.seq (WP.mono (wp_ptrTo' (d := .x21) (b := .x27)
    (Q := fun w => Only [.x21] v w ∧ w.gpr .x21 = v.gpr .x27 +
      BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2)))
    (by decide) hbo fun w ow e21 => ⟨ow, e21⟩) fun w ⟨ow, e21⟩ => ?_)
  obtain h0 := gInv0 L pv av v19 v20 v28 hB ow e21
  obtain hlw := hl.frame ow.keep.rd ow.keep.wr ow.keep.sp
  obtain w28 : w.gpr .x27 = st := (ow.get .x27 (by decide)).trans v28
  obtain hbo1 : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 1) < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff] at hbo ⊢; omega_arith
  refine WP.seq (WP.mono (stepBX_ok (sha3 := sha3) L (j := 0) (N := N₀) (N' := N₀ + 2) rfl rfl (by decide) hN hbo1
    hlw w28 hB h0) fun t1 h1 => ?_)
  exact WP.mono (stepBX_ok (sha3 := sha3) L (j := 1) (N := N₀ + 1) (N' := N₀ + 3) rfl rfl (by decide) hN hbo1
    hlw w28 hB h1) fun t h2 => ⟨h2.ptr, h2.keep.sp.trans ow.keep.sp⟩

theorem gX_relCT (L : Impl.MlKem.AArch64.KemLay) {v₁ v₂ : State} {p st K B₀ : Addr}
    {A₁ B₁ A₂ B₂ : Spec.Sha3.State} {N₀ : Nat}
    (hN : N₀ + 3 < 256) (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2) < 65536)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (hl₁ : LayG p st K B₀ v₁) (hl₂ : LayG p st K B₀ v₂)
    (pv₁ : PairAt v₁.mem p (VG.Spec.Sha3.keccakF A₁) B₁)
    (av₁ : Rate21 v₁.mem (blockAt (p + 400) 0) (VG.Spec.Sha3.keccakF A₁))
    (pv₂ : PairAt v₂.mem p (VG.Spec.Sha3.keccakF A₂) B₂)
    (av₂ : Rate21 v₂.mem (blockAt (p + 400) 0) (VG.Spec.Sha3.keccakF A₂))
    (v19₁ : v₁.gpr .x19 = p) (v20₁ : v₁.gpr .x20 = blockAt (p + 400) 0 + 168) (v28₁ : v₁.gpr .x27 = st)
    (v19₂ : v₂.gpr .x19 = p) (v20₂ : v₂.gpr .x20 = blockAt (p + 400) 0 + 168) (v28₂ : v₂.gpr .x27 = st)
    (sp : v₁.sp = v₂.sp) :
    RelCT isa (Eq2 v₁ v₂) (gX sha3 (Impl.MlKem.AArch64.KEM.TP L) N₀) TT := by
  obtain ⟨hc, hr⟩ : ∃ hc, (taint.check (Taint.ofRegs [.x27])
      (Code.eraseOff (.block (Impl.MlKem.AArch64.ptrTo .x21 .x27 4096))) hc).isSome = true := ⟨_, by taint_decide⟩
  obtain big : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2) := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff] at h4 ⊢; omega_arith
  let Q := fun (v w : State) => Only [.x21] v w ∧ w.gpr .x21 = v.gpr .x27 +
      BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2))
  refine rel_seq (rel_taint [.x27] sp (regs1 (v28₁.trans v28₂.symm))
      ⟨hc, VG.AArch64.Taint.isSome_check_of_eraseOff (by
        simp only [Code.eraseOff, ptrTo_eraseOff_big big]) hr⟩)
    (wp_ptrTo' (d := .x21) (b := .x27) (Q := Q v₁) (by decide) hbo fun w ow e21 => ⟨ow, e21⟩)
    (wp_ptrTo' (d := .x21) (b := .x27) (Q := Q v₂) (by decide) hbo fun w ow e21 => ⟨ow, e21⟩)
    fun w₁ w₂ ⟨ow₁, e21₁⟩ ⟨ow₂, e21₂⟩ => ?_
  obtain h0₁ := gInv0 L pv₁ av₁ v19₁ v20₁ v28₁ hB ow₁ e21₁
  obtain h0₂ := gInv0 L pv₂ av₂ v19₂ v20₂ v28₂ hB ow₂ e21₂
  obtain hlw₁ := hl₁.frame ow₁.keep.rd ow₁.keep.wr ow₁.keep.sp
  obtain hlw₂ := hl₂.frame ow₂.keep.rd ow₂.keep.wr ow₂.keep.sp
  obtain w28₁ : w₁.gpr .x27 = st := (ow₁.get .x27 (by decide)).trans v28₁
  obtain w28₂ : w₂.gpr .x27 = st := (ow₂.get .x27 (by decide)).trans v28₂
  obtain spw : w₁.sp = w₂.sp := by rw [ow₁.keep.sp, ow₂.keep.sp, sp]
  obtain hbo1 : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 1) < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff] at hbo ⊢; omega_arith
  refine rel_seq (stepBX_relCT (sha3 := sha3) L (j := 0) rfl rfl (by decide) hN h4 hlw₁ hlw₂ w28₁ w28₂ spw h0₁ h0₂)
    (stepBX_ok (sha3 := sha3) L (j := 0) (N := N₀) (N' := N₀ + 2) rfl rfl (by decide) hN hbo1 hlw₁ w28₁ hB h0₁)
    (stepBX_ok (sha3 := sha3) L (j := 0) (N := N₀) (N' := N₀ + 2) rfl rfl (by decide) hN hbo1 hlw₂ w28₂ hB h0₂)
    fun t₁ t₂ h1₁ h1₂ => ?_
  exact stepBX_relCT (sha3 := sha3) L (j := 1) rfl rfl (by decide) hN h4 hlw₁ hlw₂ w28₁ w28₂ spw h1₁ h1₂

/-- **The singleton's start** leaks only its public pointers. -/
theorem gPrep_relCT (L : Impl.MlKem.AArch64.KemLay) {s₁ s₂ : State} {p seed out table st K B₀ : Addr} {a N₀ : Nat}
    (hN : N₀ + 3 < 256) (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2) < 65536)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀)
    (hp : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SS = p)
    (hseed : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SB = seed)
    (hsep : (Region.mk seed 32).Disjoint ⟨p, 2048⟩)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (g₁ : GIn p seed out table st K B₀ s₁) (g₂ : GIn p seed out table st K B₀ s₂) (sp : s₁.sp = s₂.sp) :
    RelCT isa (Eq2 s₁ s₂)
      (gPrep sha3 Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS a L.k (Impl.MlKem.AArch64.KEM.TP L) N₀) TT := by
  have initOk {s : State} (g : GIn p seed out table st K B₀ s) :=
    have iw {o l : Nat} (h : o + l ≤ 2048) := Noise.inScratch g.lay.scratch h (by decide)
    Paired.init_ok (a := a) (b := a) (k := L.k) (by decide) (by decide) (by decide)
      (by rw [g.x27]; exact hp) (by rw [g.x27]; exact hseed) g.readable
      (fun j hj => iw (by omega_arith)) (fun j hj => iw (by omega_arith))
      (hsep.sub_right (Offset.sub_base p (by decide)))
      (hsep.sub_right (Region.sub_prefix (by decide : 400 ≤ 2048)))
      (Offset.disjoint_base p (by decide) (by decide))
  unfold gPrep
  refine rel_seq (fun t v tr ur t' v' hh et ev => by
      obtain ⟨ht, hv⟩ := hh; subst t; subst v
      exact ⟨Paired.init_ct _ _ a a L.k _ _ _ _ _ _ trivial trivial
        (agree_of sp (regs1 (g₁.x27.trans g₂.x27.symm))) et ev, trivial⟩)
    (initOk g₁) (initOk g₂)
    fun u₁ u₂ ⟨ku₁, _, _, h19₁, h20₁, h21₁, _, pair₁⟩ ⟨ku₂, _, _, h19₂, h20₂, h21₂, _, pair₂⟩ => ?_
  obtain hlu₁ := g₁.lay.frame ku₁.rd ku₁.wr ku₁.sp
  obtain hlu₂ := g₂.lay.frame ku₂.rd ku₂.wr ku₂.sp
  obtain u28₁ : u₁.gpr .x27 = st := (ku₁.get .x27).trans g₁.x27
  obtain u28₂ : u₂.gpr .x27 = st := (ku₂.get .x27).trans g₂.x27
  obtain u26₁ : u₁.gpr .x26 = K := (ku₁.get .x26).trans g₁.x26
  obtain u26₂ : u₂.gpr .x26 = K := (ku₂.get .x26).trans g₂.x26
  obtain a20₁ : u₁.gpr .x20 = blockAt (p + 400) 0 := by rw [h20₁]; exact (BitVec.add_zero _).symm
  obtain a20₂ : u₂.gpr .x20 = blockAt (p + 400) 0 := by rw [h20₂]; exact (BitVec.add_zero _).symm
  obtain a21₁ : u₁.gpr .x21 = blockAt (p + 904) 0 := by rw [h21₁]; exact (BitVec.add_zero _).symm
  obtain a21₂ : u₂.gpr .x21 = blockAt (p + 904) 0 := by rw [h21₂]; exact (BitVec.add_zero _).symm
  obtain eb : p + BitVec.ofNat 64 904 = blockAt (p + 904) 0 := (Hybrid.blockAt_eq p 904 0).symm
  refine rel_seq (stepG_relCT (sha3 := sha3) h19₁ a20₁ a21₁ u28₁ u26₁ h19₂ a20₂ a21₂ u28₂ u26₂
      (by rw [ku₁.sp, ku₂.sp, sp]) pair₁ pair₂ hlu₁.gLay hlu₂.gLay)
    (stepG_ok (sha3 := sha3) h19₁ a20₁ a21₁ u28₁ u26₁ eb pair₁ hlu₁.gLay)
    (stepG_ok (sha3 := sha3) h19₂ a20₂ a21₂ u28₂ u26₂ eb pair₂ hlu₂.gLay)
    fun v₁ v₂ ⟨kv₁, _, ⟨_, pv₁⟩, av₁, v20₁, _⟩ ⟨kv₂, _, ⟨_, pv₂⟩, av₂, v20₂, _⟩ => ?_
  obtain hlv₁ := hlu₁.frame kv₁.rd kv₁.wr kv₁.sp
  obtain hlv₂ := hlu₂.frame kv₂.rd kv₂.wr kv₂.sp
  obtain v19₁ : v₁.gpr .x19 = p := (kv₁.get .x19 (by decide)).trans h19₁
  obtain v19₂ : v₂.gpr .x19 = p := (kv₂.get .x19 (by decide)).trans h19₂
  obtain v28₁ : v₁.gpr .x27 = st := (kv₁.get .x27 (by decide)).trans u28₁
  obtain v28₂ : v₂.gpr .x27 = st := (kv₂.get .x27 (by decide)).trans u28₂
  obtain spv : v₁.sp = v₂.sp := by rw [kv₁.sp, kv₂.sp, ku₁.sp, ku₂.sp, sp]
  refine rel_seq (gX_relCT (sha3 := sha3) L hN hbo h4 hB hlv₁ hlv₂ pv₁ av₁ pv₂ av₂ v19₁ v20₁ v28₁ v19₂ v20₂ v28₂ spv)
    (gX_ok (sha3 := sha3) L hN hbo hlv₁ hB pv₁ av₁ v19₁ v20₁ v28₁)
    (gX_ok (sha3 := sha3) L hN hbo hlv₂ hB pv₂ av₂ v19₂ v20₂ v28₂)
    fun w₁ w₂ ⟨w19₁, wsp₁⟩ ⟨w19₂, wsp₂⟩ => ?_
  exact rel_taint [.x19] (by rw [wsp₁, wsp₂, spv]) (regs1 (w19₁.trans w19₂.symm)) ⟨_, by taint_decide⟩

/-- After the singleton's start: what the rejection needs. -/
structure GPrepared (B : List Byte) (p seed out table : Addr) (a k : Nat) (s t : State) : Prop where
  keep : Keep (startBRegs ++ [.x9, .x16]) s t
  env : Rej8.EnvW 168 (xofByte B) (p + 400) out t
  constants : Rej8.Constants t
  pointer : t.gpr .x19 = p
  tablePtr : t.gpr .x16 = table
  saved : Noise.Saved p s t.mem
  context : SingleContext p out table t
  seed : seedBytes t.mem seed a k = B

theorem gPrep_ok (L : Impl.MlKem.AArch64.KemLay) {s : State} {p seed out table st K B₀ : Addr}
    {a N₀ : Nat} (hN : N₀ + 3 < 256)
    (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2) < 65536)
    (hk : 0 < L.k) (hk256 : L.k ≤ 256)
    (hp : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SS = p)
    (hseed : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SB = seed)
    (hsep : (Region.mk seed 32).Disjoint ⟨p, 2048⟩)
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (g : GIn p seed out table st K B₀ s) :
    WP isa (gPrep sha3 Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS a L.k (Impl.MlKem.AArch64.KEM.TP L) N₀) s
      (GPrepared (seedBytes s.mem seed a L.k) p seed out table a L.k s) := by
  refine lastGStart_ok (sha3 := sha3) L hN hbo (by decide) (by decide) (by decide) g.x27 g.x26 hp hseed g.readable
    hsep g.lay hB fun u hu syu => ?_
  obtain ctx := g.context
  obtain ctxu : SingleContext p out table u :=
    ⟨by rw [hu.keep.wr]; exact ctx.scratch, by rw [hu.keep.wr]; exact ctx.output, ctx.apart,
      ctx.artifact.frame hu.frame g.tW, by rw [hu.keep.rd, hu.keep.wr]; exact ctx.readable,
      ctx.tableScratch, ctx.tableOut, by rw [hu.keep.sp]; exact ctx.sp48, by rw [hu.keep.sp]; exact ctx.stkP,
      by rw [hu.keep.sp]; exact ctx.stkO, by rw [hu.keep.sp]; exact ctx.stkT⟩
  obtain seedEq : seedBytes u.mem seed a L.k = seedBytes s.mem seed a L.k := by
    unfold seedBytes; rw [bytesAt_frame hu.frame g.sW (by decide)]
  refine WP.mono_syms (Rej8.constants_ok u (by
    rw [hu.ptr]; exact Noise.inScratch ctxu.scratch (by decide) (by decide)))
    fun v ⟨kv, cv, mv, tv⟩ syv => ?_
  obtain fv : Frame [⟨p + 1408, 8⟩] u.mem v.mem := by
    rw [mv, hu.ptr]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ 8)
  obtain fvBig : Frame (fullWrites p out u.sp) u.mem v.mem := fv.sub (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact ⟨⟨p, 2048⟩, by simp [fullWrites], Offset.sub_base p (by decide)⟩)
  obtain ctv := ctxu.frame kv.rd kv.wr kv.sp fvBig
  obtain v19 : v.gpr .x19 = p := (kv.get .x19).trans hu.ptr
  obtain v16 : v.gpr .x16 = table := by rw [tv, syv, syu, g.symbol]
  obtain streamV : ∀ i < 504, v.mem ((p + 400) + BitVec.ofNat 64 i) = xofByte (seedBytes s.mem seed a L.k) i := by
    intro i hi
    obtain hd : ∀ r ∈ [Region.mk (p + 1408) 8], (Region.mk (p + 400) 504).Disjoint r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst r
      exact Offset.disjoint p (d := 400) (e := 1408) (n := 504) (k := 8) (by decide) (by decide) (by decide)
    exact (fv.bytes hd (by change 504 ≤ 2 ^ 64; decide) hi).trans (hu.oa.xof hk hk256 hi)
  obtain ready : Rej8.TableReady v out :=
    ⟨by rw [v16]; exact ctv.artifact, by rw [v16]; exact ctv.readable, by rw [v16]; exact ctv.tableOut⟩
  obtain env := Paired.rejection_envW (off := 400) (N := 168) (by decide) (by decide)
    ctv.scratch ctv.output ctv.apart streamV (fun _ hm => ready.read hm)
    (fun _ hm => ready.artifact.vector hm) (fun _ hm => ready.disjoint hm)
  obtain svv := hu.saved.frame fv (by
    simp only [List.mem_singleton, forall_eq]
    exact Offset.disjoint p (by decide) (by decide) (by decide))
  obtain seedV : seedBytes v.mem seed a L.k = seedBytes s.mem seed a L.k := by
    rw [← seedEq]; unfold seedBytes
    rw [bytesAt_frame fv (by
      simp only [List.mem_singleton, forall_eq]
      exact hsep.sub_right (Offset.sub_base p (by decide))) (by decide)]
  exact ⟨hu.keep.trans kv, env, cv, v19, v16, svv, ctv, seedV⟩

/-- After the singleton's rejection: what the full sampler needs. -/
structure GRejected (B : List Byte) (p seed out table : Addr) (a k : Nat) (s t : State) : Prop where
  keep : Keep Paired.lastStartRegs s t
  saved : Noise.Saved p s t.mem
  context : SingleContext p out table t
  ptr : t.gpr .x19 = p
  seed : seedBytes t.mem seed a k = B
  flag : (t.gpr .x22).toNat = if (sampleAfter [] (xofByte B) 168).length = 256 then 1 else 0

theorem GPrepared.reject {B : List Byte} {p seed out table : Addr} {a k : Nat} {s t w : State}
    (h : GPrepared B p seed out table a k s t) (r : Paired.RejectPostW (xofByte B) out .x22 t w)
    (hseedOut : (Region.mk seed 32).Disjoint (slotRegion out)) : GRejected B p seed out table a k s w := by
  obtain fwBig := r.frame.mono (rs' := fullWrites p out t.sp) (by simp [fullWrites])
  refine ⟨(h.keep.trans r.keep).mono (by
      simp [Paired.lastStartRegs, startBRegs, Paired.initRegs, Hybrid.stepRegs, Hybrid.clobbered,
        Paired.startRegs, Paired.squeezeRegs, Paired.blockRegs, VG.Proof.Sha3.AArch64.Neon.X2.volatile]),
    h.saved.frame r.frame (by
      simp only [List.mem_singleton, forall_eq]
      exact h.context.apart.sub_left (Offset.sub_base p (by decide))),
    h.context.frame r.keep.rd r.keep.wr r.keep.sp fwBig, (r.keep.get .x19).trans h.pointer, ?_, r.flagValue⟩
  rw [← h.seed]; unfold seedBytes
  rw [bytesAt_frame r.frame (by simp only [List.mem_singleton, forall_eq]; exact hseedOut) (by decide)]

theorem GRejected.input {B : List Byte} {p seed out table st K B₀ : Addr} {a k off : Nat} {s w : State}
    (g : GIn p seed out table st K B₀ s) (h : GRejected B p seed out table a k s w)
    (hp : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SS = p)
    (hseed : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SB = seed)
    (hout : st + BitVec.ofNat 64 off = out)
    (hsep : (Region.mk seed 32).Disjoint ⟨p, 2048⟩) (sy : w.syms = s.syms) :
    LastInput Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS off p seed out table w :=
  ⟨by rw [h.keep.get .x27, g.x27]; exact hp, by rw [h.keep.get .x27, g.x27]; exact hseed,
   by rw [h.keep.get .x27, g.x27]; exact hout, by rw [h.keep.rd, h.keep.wr]; exact g.readable, hsep,
   h.context, by rw [sy]; exact g.symbol, by rw [h.keep.sp]; exact g.seedK⟩

theorem lastG_exec (L : Impl.MlKem.AArch64.KemLay) {a N₀ : Nat} {s t : State} {tr : List Leak}
    (h : Exec isa (Impl.MlKem.AArch64.Kem16P.lastG sha3 L a N₀) s tr t) :
    Exec isa (.seq (gPrep sha3 Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS a L.k
        (Impl.MlKem.AArch64.KEM.TP L) N₀)
      (.seq (Impl.MlKem.AArch64.Paired.reject 400 (Impl.MlKem.AArch64.KEM.AH + 544 * a) .x22)
        (Paired.lastTail sha3 Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS a L.k
          (Impl.MlKem.AArch64.KEM.AH + 544 * a)))) s tr t := by
  simp only [Impl.MlKem.AArch64.Kem16P.lastG, Impl.MlKem.AArch64.seqs, Paired.fullSample_eq,
    Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, _, rfl, ei, h⟩ := seq_parts h
  obtain ⟨_, _, _, rfl, eg, h⟩ := seq_parts h
  obtain ⟨_, _, _, rfl, ex, h⟩ := seq_parts h
  obtain ⟨_, _, _, rfl, ec, h⟩ := seq_parts h
  obtain ⟨_, _, _, rfl, er, h⟩ := seq_parts h
  have ee := Exec.seq (Exec.seq ei (Exec.seq eg (Exec.seq ex ec))) (Exec.seq er h)
  simpa only [gPrep, Paired.lastTail, List.append_assoc] using ee

/-- **The singleton computing `G`** leaks only its public pointers and the public seed. -/
theorem lastG_relCT (L : Impl.MlKem.AArch64.KemLay) {s₁ s₂ : State} {p seed out table st K B₀ : Addr} {a N₀ : Nat}
    (hN : N₀ + 3 < 256) (hbo : Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) (N₀ + 2) < 65536)
    (h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀)
    (hoff : Impl.MlKem.AArch64.KEM.AH + 544 * a < 65536) (hk : 0 < L.k) (hk256 : L.k ≤ 256)
    (hp : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SS = p)
    (hseed : st + BitVec.ofNat 64 Impl.MlKem.AArch64.KEM.SB = seed)
    (hout : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.KEM.AH + 544 * a) = out)
    (hsep : (Region.mk seed 32).Disjoint ⟨p, 2048⟩)
    (hseedOut : (Region.mk seed 32).Disjoint (slotRegion out))
    (hB : st + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP L) N₀) = B₀)
    (g₁ : GIn p seed out table st K B₀ s₁) (g₂ : GIn p seed out table st K B₀ s₂) (sp : s₁.sp = s₂.sp)
    (seedEq : seedBytes s₁.mem seed a L.k = seedBytes s₂.mem seed a L.k) :
    RelCT isa (Eq2 s₁ s₂) (Impl.MlKem.AArch64.Kem16P.lastG sha3 L a N₀) TT := by
  let R₁ := fun t v : State => GPrepared (seedBytes s₁.mem seed a L.k) p seed out table a L.k s₁ t ∧
    GPrepared (seedBytes s₁.mem seed a L.k) p seed out table a L.k s₂ v ∧ t.syms = s₁.syms ∧ v.syms = s₂.syms
  let R₂ := fun t v : State => GRejected (seedBytes s₁.mem seed a L.k) p seed out table a L.k s₁ t ∧
    GRejected (seedBytes s₁.mem seed a L.k) p seed out table a L.k s₂ v ∧ t.syms = s₁.syms ∧ v.syms = s₂.syms
  have start : RelCT isa (Eq2 s₁ s₂)
      (gPrep sha3 Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS a L.k (Impl.MlKem.AArch64.KEM.TP L) N₀) R₁ := by
    intro t v tr ur t' v' h et ev
    rcases h with ⟨ht, hv⟩; subst t; subst v
    obtain p₂ := exec_post (gPrep_ok (sha3 := sha3) L hN hbo hk hk256 hp hseed hsep hB g₂) ev
    rw [← seedEq] at p₂
    exact ⟨(gPrep_relCT (sha3 := sha3) L hN hbo h4 hp hseed hsep hB g₁ g₂ sp _ _ tr ur t' v' ⟨rfl, rfl⟩ et ev).1,
      exec_post (gPrep_ok (sha3 := sha3) L hN hbo hk hk256 hp hseed hsep hB g₁) et,
      p₂, Exec.syms et, Exec.syms ev⟩
  have rej : RelCT isa R₁ (Impl.MlKem.AArch64.Paired.reject 400 (Impl.MlKem.AArch64.KEM.AH + 544 * a) .x22) R₂ := by
    intro t v tr ur t' v' h et ev
    obtain ⟨h1, h2, sy1, sy2⟩ := h
    obtain t28 : t.gpr .x27 = st := (h1.keep.get .x27).trans g₁.x27
    obtain v28 : v.gpr .x27 = st := (h2.keep.get .x27).trans g₂.x27
    obtain e1 : Rej8.EnvW 168 (xofByte (seedBytes s₁.mem seed a L.k)) (t.gpr .x19 + BitVec.ofNat 64 400)
        (t.gpr .x27 + BitVec.ofNat 64 (Impl.MlKem.AArch64.KEM.AH + 544 * a)) t := by
      rw [h1.pointer, t28, hout]; exact h1.env
    obtain e2 : Rej8.EnvW 168 (xofByte (seedBytes s₁.mem seed a L.k)) (v.gpr .x19 + BitVec.ofNat 64 400)
        (v.gpr .x27 + BitVec.ofNat 64 (Impl.MlKem.AArch64.KEM.AH + 544 * a)) v := by
      rw [h2.pointer, v28, hout]; exact h2.env
    obtain ⟨htr, r1, r2⟩ := reject_relCT (by decide) hoff ⟨by decide, by decide⟩ e1 e2
      h1.constants h2.constants (h1.keep.sp.trans (sp.trans h2.keep.sp.symm))
      (h1.pointer.trans h2.pointer.symm) (t28.trans v28.symm) (h1.tablePtr.trans h2.tablePtr.symm)
      t v tr ur t' v' ⟨rfl, rfl⟩ et ev
    rw [t28, hout] at r1
    rw [v28, hout] at r2
    exact ⟨htr, h1.reject r1 hseedOut, h2.reject r2 hseedOut, (Exec.syms et).trans sy1, (Exec.syms ev).trans sy2⟩
  have branch : RelCT isa R₂ (.ite (.zero .x .x22)
      (Paired.fullSampleCode sha3 Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS
        (Impl.MlKem.AArch64.KEM.AH + 544 * a) a L.k) (.block []))
      (fun t v => t.sp = v.sp ∧ t.gpr .x19 = v.gpr .x19) := by
    refine RelCT.ite ?_ ?_ (RelCT.block_nil ?_)
    · intro t v h
      have ht := h.1.flag
      have hv := h.2.1.flag
      have hx := BitVec.eq_of_toNat_eq (ht.trans hv.symm)
      change some (t.gpr .x22 == 0) = some (v.gpr .x22 == 0)
      rw [hx]
    · intro t v tr ur t' v' h et ev
      have ht := h.1.1
      have hv := h.1.2.1
      have hh := fullSampleCode_relCT (sha3 := sha3) (by decide) (by decide) (by decide) hoff hk hk256
        (ht.input g₁ hp hseed hout hsep h.1.2.2.1) (hv.input g₂ hp hseed hout hsep h.1.2.2.2) ht.ptr hv.ptr
        ht.saved hv.saved (ht.keep.sp.trans (sp.trans hv.keep.sp.symm))
        (by rw [ht.keep.get .x27, hv.keep.get .x27, g₁.x27, g₂.x27])
        (by rw [ht.seed, hv.seed])
        t v tr ur t' v' ⟨rfl, rfl⟩ et ev
      exact ⟨hh.1, hh.2.1.keep.sp.trans ((ht.keep.sp.trans (sp.trans hv.keep.sp.symm)).trans hh.2.2.keep.sp.symm),
        hh.2.1.ptr.trans hh.2.2.ptr.symm⟩
    · intro t v h
      exact ⟨h.1.1.keep.sp.trans (sp.trans h.1.2.1.keep.sp.symm), h.1.1.ptr.trans h.1.2.1.ptr.symm⟩
  have grouped : RelCT isa (Eq2 s₁ s₂)
      (.seq (gPrep sha3 Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS a L.k (Impl.MlKem.AArch64.KEM.TP L) N₀)
        (.seq (Impl.MlKem.AArch64.Paired.reject 400 (Impl.MlKem.AArch64.KEM.AH + 544 * a) .x22)
          (Paired.lastTail sha3 Impl.MlKem.AArch64.KEM.SB Impl.MlKem.AArch64.KEM.SS a L.k
            (Impl.MlKem.AArch64.KEM.AH + 544 * a)))) TT := by
    refine RelCT.seq start (RelCT.seq rej (RelCT.seq branch ?_))
    intro t v tr ur t' v' h et ev
    exact ⟨restore_ct t v tr ur t' v' trivial trivial
      (agree_of h.1 (by intro r hr; rw [List.mem_singleton.mp hr]; exact h.2)) et ev, trivial⟩
  intro t v tr ur t' v' h et ev
  exact grouped t v tr ur t' v' h (lastG_exec (sha3 := sha3) L et) (lastG_exec (sha3 := sha3) L ev)


/-! ## The matrix -/

section Matrix

open VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Encaps
open VG.Proof.MlKem.AArch64.Hybrid (Stk128 MT3 HashOk HRel Same hashPair_relCT mb_bW3 ekM)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.MlKem

variable {P : KemLay}

theorem PRel.fewer {σ τ s u : State} {ρ : List Byte} {e c c' : Nat} (h : PRel P (enL P) σ τ ρ e c s u)
    (hc : c' ≤ c) : PRel P (enL P) σ τ ρ e c' s u :=
  ⟨⟨_, h.1.choose_spec.b, h.1.choose_spec.fr, fun N hN => h.1.choose_spec.prf N (by omega_arith)⟩,
   ⟨_, h.2.1.choose_spec.b, h.2.1.choose_spec.fr, fun N hN => h.2.1.choose_spec.prf N (by omega_arith)⟩,
   h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **The singleton computing `G`**, called, after the pairs hashing `ek`. -/
theorem lastGG_relCT {σ τ : State} (hp : Pre P (enL P) σ) (hq : Pre P (enL P) τ)
    (hk : Stk128 P (enL P) σ) (hk' : Stk128 P (enL P) τ) (sm : Same (enL P) (ekM P) σ τ) (hK : kA σ 2 = kA τ 2)
    {m n : Mem} {ρ : List Byte} {s₀ u₀ : State} {H : Nat} (he : 2 * H < P.k * P.k)
    (dσ : (ekE P σ).length < 136 * (3 * H)) (dτ : (ekE P τ).length < 136 * (3 * H))
    (hmσ : bytesAt m (sA (enL P) σ MB) 32 = mE σ) (hmτ : bytesAt n (sA (enL P) τ MB) 32 = mE τ)
    (hkσ : (Region.mk (s₀.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA σ 2, 32⟩)
    (hkτ : (Region.mk (u₀.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA τ 2, 32⟩) :
    RelCT isa (fun s u => HRel P (enL P) (ekM P) σ τ m n ρ (ekE P σ) (ekE P τ) (2 * H) H s u ∧
        s.syms = s₀.syms ∧ u.syms = u₀.syms)
      (Impl.MlKem.AArch64.Kem16P.lastGCall sha3 P (2 * H) 0) (PRel P (enL P) σ τ ρ (2 * H + 1) 4) := by
  intro s u tr ur t v h et eu
  obtain ⟨⟨h₁, h₂, t₁, t₂, sh⟩, sy₁, sy₂⟩ := h
  have hw := hp.wf
  have hf := hw.facts
  have hkk : P.k * P.k ≤ 16 := hf.2.2.1
  have hk1 : 0 < P.k := hf.1
  obtain hk2 : P.k ≤ 256 := by omega_using [hf.2.1]
  obtain hoff : AH + 544 * (2 * H) < 65536 := by simp only [KEM.AH]; omega_using [he, hkk]
  obtain hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (0 + 2) < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; lom
  obtain h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 0 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; lom
  obtain key₁ : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA σ 2, 32⟩ := by rw [sy₁]; exact hkσ
  obtain key₂ : (Region.mk (u.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA τ 2, 32⟩ := by rw [sy₂]; exact hkτ
  obtain st₁ := h₁.hash
  rw [Hybrid.hstate_done dσ] at st₁
  obtain st₂ := h₂.hash
  rw [Hybrid.hstate_done dτ] at st₂
  obtain ⟨mσ, -, pσ, tσ⟩ := exec_post (singleton_stepG_call (sha3 := sha3) hp hk he h₁.b t₁
    (by rw [bytesAt_frame h₁.fr (mb_bW3 hp hk) (by decide)]; exact hmσ) st₁ key₁) et
  obtain ⟨mτ, -, pτ, tτ⟩ := exec_post (singleton_stepG_call (sha3 := sha3) hq hk' he h₂.b t₂
    (by rw [bytesAt_frame h₂.fr (mb_bW3 hq hk') (by decide)]; exact hmτ) st₂ key₂) eu
  obtain k₁ := h₁.b.kb.callEntry
  obtain k₂ := h₂.b.kb.callEntry
  obtain g₁ := singleton_gIn hp hk he k₁ t₁.callEntry key₁
  obtain g₂ := singleton_gIn hq hk' he k₂ t₂.callEntry key₂
  have ba : ∀ o, sA (enL P) σ o = sA (enL P) τ o := fun o => congrArg (fun b => b + BitVec.ofNat 64 o) sm.base
  have aa : ∀ i, aP (enL P) σ i = aP (enL P) τ i := fun i => ba _
  have sh' : s.callEntry.syms "VG_MLKEM_REJ_SHUFFLE" = u.callEntry.syms "VG_MLKEM_REJ_SHUFFLE" := sh
  obtain gb : gB₀ P τ = gB₀ P σ := (ba _).symm
  rw [← ba SS, ← ba SB, ← aa (2 * H), ← sh', ← sm.base, ← hK, gb] at g₂
  obtain seedEq : Paired.seedBytes s.callEntry.mem (sA (enL P) σ SB) (2 * H) P.k =
      Paired.seedBytes u.callEntry.mem (sA (enL P) σ SB) (2 * H) P.k := by
    show Paired.seedBytes s.mem _ _ _ = Paired.seedBytes u.mem _ _ _
    unfold Paired.seedBytes
    rw [h₁.b.rho, ba SB, h₂.b.rho]
  have ct := lastG_relCT (sha3 := sha3) P (a := 2 * H) (N₀ := 0) (by decide) hbo h4 hoff hk1 hk2 rfl rfl rfl
    (sdisj hp (by lom) (by lom) (by lom)) (sdisj hp (o₂ := AH + 544 * (2 * H)) (l₂ := 544) (by lom) (by lom) (by lom))
    rfl g₁ g₂ (by rw [k₁.sp, k₂.sp, sm.sp]) seedEq
  exact ⟨(ct _ _ _ _ _ _ ⟨rfl, rfl⟩ (call_exec et) (call_exec eu)).1, ⟨_, pσ⟩, ⟨_, pτ⟩, tσ, tτ,
    by rw [Exec.syms et, Exec.syms eu]; exact sh⟩

/-- **The pair computing `G`**, called, after the pairs hashing `ek`. -/
theorem pairGG_relCT {σ τ : State} (hp : Pre P (enL P) σ) (hq : Pre P (enL P) τ)
    (hk : Stk128 P (enL P) σ) (hk' : Stk128 P (enL P) τ)
    (hM : Hybrid.MsgOk P (enL P) (ekM P) σ) (hM' : Hybrid.MsgOk P (enL P) (ekM P) τ)
    (sm : Same (enL P) (ekM P) σ τ) (hK : kA σ 2 = kA τ 2)
    {m n : Mem} {ρ : List Byte} {s₀ u₀ : State} {H : Nat} (he : 2 * H + 1 < P.k * P.k)
    (dσ : (ekE P σ).length < 136 * (3 * H)) (dτ : (ekE P τ).length < 136 * (3 * H))
    (hmσ : bytesAt m (sA (enL P) σ MB) 32 = mE σ) (hmτ : bytesAt n (sA (enL P) τ MB) 32 = mE τ)
    (hkσ : (Region.mk (s₀.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA σ 2, 32⟩)
    (hkτ : (Region.mk (u₀.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA τ 2, 32⟩) :
    RelCT isa (fun s u => HRel P (enL P) (ekM P) σ τ m n ρ (ekE P σ) (ekE P τ) (2 * H) H s u ∧
        s.syms = s₀.syms ∧ u.syms = u₀.syms)
      (Impl.MlKem.AArch64.Kem16P.pairGCall sha3 P (2 * H)) (PRel P (enL P) σ τ ρ (2 * H + 2) 2) := by
  intro s u tr ur t v h et eu
  obtain ⟨⟨h₁, h₂, t₁, t₂, sh⟩, sy₁, sy₂⟩ := h
  have hw := hp.wf
  have hkk : P.k * P.k ≤ 16 := hw.facts.2.2.1
  obtain hoa : AH + 544 * (2 * H) < 65536 := by simp only [KEM.AH]; omega_using [he, hkk]
  obtain hob : AH + 544 * (2 * H + 1) < 65536 := by simp only [KEM.AH]; omega_using [he, hkk]
  obtain hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 1 < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; lom
  obtain h4 : 4096 ≤ TP P := by lom
  obtain key₁ : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA σ 2, 32⟩ := by rw [sy₁]; exact hkσ
  obtain key₂ : (Region.mk (u.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA τ 2, 32⟩ := by rw [sy₂]; exact hkτ
  obtain st₁ := h₁.hash
  rw [Hybrid.hstate_done dσ] at st₁
  obtain st₂ := h₂.hash
  rw [Hybrid.hstate_done dτ] at st₂
  obtain ⟨mσ, -, pσ, tσ⟩ := exec_post (pair_stepG_call (sha3 := sha3) hp hk hM he h₁.b t₁
    (by rw [bytesAt_frame h₁.fr (mb_bW3 hp hk) (by decide)]; exact hmσ) st₁ key₁) et
  obtain ⟨mτ, -, pτ, tτ⟩ := exec_post (pair_stepG_call (sha3 := sha3) hq hk' hM' he h₂.b t₂
    (by rw [bytesAt_frame h₂.fr (mb_bW3 hq hk') (by decide)]; exact hmτ) st₂ key₂) eu
  obtain k₁ := h₁.b.kb.callEntry
  obtain k₂ := h₂.b.kb.callEntry
  obtain p₁ := pair_input (L := enL P) hp he k₁ t₁.callEntry.t
  obtain p₂ := pair_input (L := enL P) hq he k₂ t₂.callEntry.t
  obtain ⟨i₁, g₁⟩ := pairG_input hp hk hM he k₁ t₁.callEntry key₁
  obtain ⟨i₂, g₂⟩ := pairG_input hq hk' hM' he k₂ t₂.callEntry key₂
  obtain ⟨z₁, f₁⟩ := pairG_keeps hp he k₁
  obtain ⟨z₂, f₂⟩ := pairG_keeps hq he k₂
  have ba : ∀ o, sA (enL P) σ o = sA (enL P) τ o := fun o => congrArg (fun b => b + BitVec.ofNat 64 o) sm.base
  have aa : ∀ i, aP (enL P) σ i = aP (enL P) τ i := fun i => ba _
  have sh' : s.callEntry.syms "VG_MLKEM_REJ_SHUFFLE" = u.callEntry.syms "VG_MLKEM_REJ_SHUFFLE" := sh
  obtain gb : gB₀ P τ = gB₀ P σ := (ba _).symm
  obtain gx : gXM P τ = gXM P σ := by simp only [gXM, ← ba RB, ← hK, gb]
  rw [← ba SS, ← ba SB, ← aa (2 * H), ← aa (2 * H + 1), ← sh'] at p₂
  rw [← ba SS, ← aa (2 * H), ← aa (2 * H + 1), ← sh', ← sm.base, gx] at i₂
  rw [← ba SS, ← ba RB, ← sm.base, ← hK, gb, ← sm.ek] at g₂
  rw [← ba SS, ← ba RB, ← sm.base, ← hK, gb] at z₂
  rw [← ba SS, ← ba RB, ← aa (2 * H), ← aa (2 * H + 1), ← sm.base, ← hK, gb] at f₂
  have seeds : ∀ j, Paired.seedState s.callEntry.mem (sA (enL P) σ SB) j P.k =
      Paired.seedState u.callEntry.mem (sA (enL P) σ SB) j P.k := by
    intro j
    show Paired.seedState s.mem _ _ _ = Paired.seedState u.mem _ _ _
    rw [Paired.seedState_eq _ _ (by lom) (by lom), Paired.seedState_eq _ _ (by lom) (by lom)]
    unfold Paired.seedBytes
    rw [h₁.b.rho, ba SB, h₂.b.rho]
  obtain sp : s.callEntry.sp = u.callEntry.sp := by rw [k₁.sp, k₂.sp, sm.sp]
  have ct := pairOf_relCT (sha3 := sha3) P (sq := sqG sha3 (TP P)) (by decide) (by decide) hoa hob p₁ i₁ p₂ i₂ z₁ z₂ f₁ f₂
    (fun k hk v hv => sqG_ok (sha3 := sha3) hbo rfl g₁ hk hv)
    (fun k hk v hv => sqG_ok (sha3 := sha3) hbo (by rw [sm.base]; exact gb) g₂ hk hv)
    (fun k hk v₁ v₂ hv₁ hv₂ => sqG_relCT (sha3 := sha3) h4 g₁ g₂ sp hk hv₁ hv₂) sp (seeds _) (seeds _)
    (call_exec et) (call_exec eu)
  exact ⟨ct, ⟨_, pσ⟩, ⟨_, pτ⟩, tσ, tτ,
    by rw [Exec.syms et, Exec.syms eu]; exact sh⟩

/-- **The matrix with `G` in it** leaks only public pointers and `ρ`. -/
theorem matrixG_relCT {σ τ : State} (hp : Pre P (enL P) σ) (hq : Pre P (enL P) τ)
    (hk : Stk128 P (enL P) σ) (hk' : Stk128 P (enL P) τ)
    (hM : Hybrid.MsgOk P (enL P) (ekM P) σ) (hM' : Hybrid.MsgOk P (enL P) (ekM P) τ)
    (sm : Same (enL P) (ekM P) σ τ) (hK : kA σ 2 = kA τ 2) (ho : HashOk P (Impl.MlKem.AArch64.Hybrid.ekSrc P))
    (hE : 2 * Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P) < P.k * P.k) {m n : Mem} {ρ : List Byte} {s₀ u₀ : State}
    (hmσ : bytesAt m (sA (enL P) σ MB) 32 = mE σ) (hmτ : bytesAt n (sA (enL P) τ MB) 32 = mE τ)
    (hkσ : (Region.mk (s₀.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA σ 2, 32⟩)
    (hkτ : (Region.mk (u₀.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA τ 2, 32⟩)
    (habs : ∀ blk, 136 * blk < (ekM P).S.len → ∃ h, (taint.check (Taint.ofRegs [(ekM P).S.r, .x27])
      (.block (Impl.MlKem.AArch64.Hybrid.absorbBlock (ekM P).S blk)) h).isSome = true) :
    RelCT isa (fun s u => HRel P (enL P) (ekM P) σ τ m n ρ (ekE P σ) (ekE P τ) 0 0 s u ∧
        s.syms = s₀.syms ∧ u.syms = u₀.syms)
      (Impl.MlKem.AArch64.Kem16P.matrixG sha3 P (Impl.MlKem.AArch64.Hybrid.ekSrc P))
      (PRel P (enL P) σ τ ρ (P.k * P.k)
        (Impl.MlKem.AArch64.Kem16P.placedG P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)))) := by
  have hw := hp.wf
  have hk1 : 0 < P.k := hw.facts.1
  have hP := ho.pairs
  have hlenE : ∀ x : State, (ekE P x).length = P.ekLen := fun x => bytesAt_length _ _ _
  obtain hdone : P.ekLen < 136 * (3 * Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)) := by
    have h3 : (P.ekLen / 136 + 1) % 3 = 0 := ho.three
    simp only [Impl.MlKem.AArch64.Hybrid.hashPairs, Impl.MlKem.AArch64.Hybrid.blocks, Impl.MlKem.AArch64.Hybrid.ekSrc]
    omega_using [h3]
  have hlen : ∀ i < Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P),
      136 * (3 * i + 2) < (ekM P).S.len := by
    intro i hi
    have := ho.part; have := ho.three
    simp only [Impl.MlKem.AArch64.Hybrid.hashPairs, Impl.MlKem.AArch64.Hybrid.blocks] at hi
    simp only [ekM]
    omega_arith
  obtain h9 := placedG_le (P := P) (hp := Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)) hw
  generalize hH : Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P) = H at hP h9 hdone hlen hE ⊢
  have hpairs : Impl.MlKem.AArch64.Kem16P.pairs P = P.k * P.k / 2 := rfl
  unfold Impl.MlKem.AArch64.Kem16P.matrixG
  simp only [hH]
  apply RelCTs.seqs (List.append_ne_nil_of_right_ne_nil _ (by split <;> exact List.cons_ne_nil _ _))
  -- The pairs hashing `ek`.
  have hashes := RelCTs.range (n := H) (f := fun i => Impl.MlKem.AArch64.Hybrid.pair3 sha3 P (Impl.MlKem.AArch64.Hybrid.ekSrc P) (2 * i) i)
    (I := fun i s u => HRel P (enL P) (ekM P) σ τ m n ρ (ekE P σ) (ekE P τ) (2 * i) i s u ∧
      s.syms = s₀.syms ∧ u.syms = u₀.syms)
    fun i hi => by
      rw [show 2 * (i + 1) = 2 * i + 2 by omega_arith]
      exact relCT_syms (hashPair_relCT (sha3 := sha3) hp hq hk hk' hM hM' sm (by omega_arith) (hlen i hi) habs)
  rw [Nat.mul_zero] at hashes
  refine RelCTs.append hashes ?_
  by_cases hs : Impl.MlKem.AArch64.Kem16P.single P = true
  case neg =>
    -- The pair computing `G` and two PRF outputs, then the pairs computing the others.
    obtain ⟨he, h1, idx, h2⟩ := even_facts hw hs hE
    obtain ⟨p1, pe⟩ := prfStart_even hs
    rw [ite_eq_right hs, (pe H).1]
    refine ⟨_, pairGG_relCT (sha3 := sha3) hp hq hk hk' hM hM' sm hK he (by rw [hlenE]; exact hdone)
      (by rw [hlenE]; exact hdone) hmσ hmτ hkσ hkτ, ?_⟩
    have r := RelCTs.range (n := Impl.MlKem.AArch64.Kem16P.pairs P - H - 1)
      (I := fun j => PRel P (enL P) σ τ ρ (2 * (H + (j + 1)))
        (min (Impl.MlKem.AArch64.Kem16P.placed P H) (Impl.MlKem.AArch64.Kem16P.prfStart P (j + 1))))
      (f := fun j => Impl.MlKem.AArch64.Kem16P.prfPair sha3 P H (j + 1))
      fun j hj => prfPairAt_relCT (sha3 := sha3) hp hq hk hk' sm (by omega_using [hj, idx])
    obtain hl : Impl.MlKem.AArch64.Kem16P.placed P H ≤
        Impl.MlKem.AArch64.Kem16P.prfStart P (Impl.MlKem.AArch64.Kem16P.pairs P - H) := by
      rw [(pe H).2]; exact Nat.min_le_right _ _
    rw [idx, Nat.sub_add_cancel h1, Nat.min_eq_left hl, Nat.zero_add, p1, h2] at r
    exact r
  obtain hodd : P.k * P.k % 2 = 1 := by simpa [Impl.MlKem.AArch64.Kem16P.single] using hs
  rw [ite_eq_left hs]
  -- The singleton: `G` and four PRF outputs.
  rw [← List.singleton_append]
  refine RelCTs.append (R := PRel P (enL P) σ τ ρ (2 * (H + 0) + 1)
      (min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * 0)))
    ⟨_, lastGG_relCT (sha3 := sha3) hp hq hk hk' sm hK hE (by rw [hlenE]; exact hdone)
      (by rw [hlenE]; exact hdone) hmσ hmτ hkσ hkτ,
     fun _ _ h => by rw [Nat.add_zero]; exact h.fewer (by omega_arith)⟩ ?_
  -- The pairs computing the other PRF outputs.
  · have r := RelCTs.range (n := Impl.MlKem.AArch64.Kem16P.pairs P - H)
      (I := fun j => PRel P (enL P) σ τ ρ (2 * (H + j) + 1) (min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * j)))
      (f := fun j => if Impl.MlKem.AArch64.Kem16P.pairCountG P H j = 0 then
          Impl.MlKem.AArch64.Kem16P.plainPairCall sha3 P (2 * (H + j) + 1)
        else Impl.MlKem.AArch64.Kem16P.pairPCall sha3 SB SS AH RB (TP P) P (2 * (H + j) + 1) (4 + 3 * j)
          (Impl.MlKem.AArch64.Kem16P.pairCountG P H j))
      fun j hj => by
        have he : 2 * (H + j) + 1 + 1 < P.k * P.k := by omega_arith
        rw [show 2 * (H + (j + 1)) + 1 = 2 * (H + j) + 1 + 2 by omega_arith]
        by_cases hc : Impl.MlKem.AArch64.Kem16P.pairCountG P H j = 0
        · rw [ite_eq_left hc]
          obtain hc' : Impl.MlKem.AArch64.Kem16P.placedG P H ≤ 4 + 3 * j := by
            simp only [Impl.MlKem.AArch64.Kem16P.pairCountG] at hc; omega_arith
          rw [show min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * (j + 1)) =
            min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * j) by omega_arith]
          exact plainPairP_relCT (sha3 := sha3) hp hq sm he (by omega_arith)
        · rw [ite_eq_right hc]
          obtain hc' : 4 + 3 * j < Impl.MlKem.AArch64.Kem16P.placedG P H := by
            simp only [Impl.MlKem.AArch64.Kem16P.pairCountG] at hc; omega_arith
          rw [show min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * j) = 4 + 3 * j by omega_arith,
            show min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * (j + 1)) =
              4 + 3 * j + Impl.MlKem.AArch64.Kem16P.pairCountG P H j by
              simp only [Impl.MlKem.AArch64.Kem16P.pairCountG]; omega_arith]
          exact prfPair_relCT (sha3 := sha3) hp hq hk hk' sm he (by omega_arith)
            (by simp only [Impl.MlKem.AArch64.Kem16P.pairCountG]; omega_arith)
    obtain idx : 2 * (H + (Impl.MlKem.AArch64.Kem16P.pairs P - H)) + 1 = P.k * P.k := by omega_arith
    rw [idx, show min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * (Impl.MlKem.AArch64.Kem16P.pairs P - H)) =
      Impl.MlKem.AArch64.Kem16P.placedG P H by rw [placedG_odd hs]; omega_arith] at r
    exact r

end Matrix

end VG.Proof.MlKem.AArch64.Kem16P
