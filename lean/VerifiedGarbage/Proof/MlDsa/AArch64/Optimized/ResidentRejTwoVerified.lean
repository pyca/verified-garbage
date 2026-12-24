module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejTwo
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
public import VerifiedGarbage.Proof.MlDsa.Local
public import VerifiedGarbage.Proof.Sha3.AArch64.Link
public import VerifiedGarbage.Proof.Framework.AArch64.Depth
public import VerifiedGarbage.Proof.Framework.AArch64.ModeSim
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejLit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParsePublic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejPrefix
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejThree
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejWideStep
public import VerifiedGarbage.Proof.MlDsa.Contract
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegSet
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.TaintSumGeneric
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejFourLoop
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejPhase
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejScalarLoop
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejSegmentLayout
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejWideLoop
import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
meta import Std.Tactic.BVDecide.Normalize.BitVec
meta import Std.Tactic.BVDecide.Normalize.Prop
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Simd
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegSet
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.TaintSumGeneric
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejLit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParse
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejParsePublic
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejPhase
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejScalarLoop
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejSegmentLayout
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejThree
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejWideStep
meta import VerifiedGarbage.Proof.MlKem.Bits
meta import VerifiedGarbage.Proof.Sha3.AArch64.Sums
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejTwo
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified

/-! # ML-DSA on AArch64: two polynomials of the matrix beside a hash leak only their seeds -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej.Two

open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (eval_zero eval_nonzero)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej (segments)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej.Two (step serialize absorb flags sixth start main moveState oSt rejNTT2Absorb)
open VG.Spec.MlDsa (Zq)

theorem start_relCT {n : Nat} {σ τ : State} (hp : Pre2 n σ) (hq : Pre2 n τ) (pub : Pub 2 σ τ) (h3 : msgP σ = msgP τ) :
    RelCT isa (Eq2 σ τ) (.block start) (fun s t => AbsAt n 0 σ s ∧ AbsAt n 0 τ t) := by
  refine ((rel_taint [.x0, .x1, .x2, .x3, .x4] pub.2.2.2.1 (fun r hr => ?_) ⟨_, by taint_decide⟩).wp
    fun s t h => ?_).mono (fun _ _ h => h) fun _ _ h => h.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact pub.1
    · exact pub.2.1
    · exact pub.2.2.1
    · exact h3
    · rw [hp.x4, hq.x4]
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨start_ok hp, start_ok hq⟩

theorem step_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {σ τ s t : State} {b : Nat} {L M : Nat → List Zq} (hp : Pre 2 σ) (hq : Pre 2 τ)
    (pub : Pub 2 σ τ) (hs : Rows 2 b σ L s) (ht : Rows 2 b τ M t) (h24 : s.gpr .x24 = t.gpr .x24) :
    RelCT isa (Eq2 s t) (step sha3) TT := by
  have e : scr τ = scr σ := pub.2.2.1.symm
  have ha := callAt hp hs.env
  have hb := callAt hq ht.env
  have hb' : Sha3.AArch64.Hybrid.X3.CallAt .x19 400 3872 (stateP σ 0) (stateP σ 1) (scr σ + BitVec.ofNat 64 3872) t := by
    have e0 : stateP τ 0 = stateP σ 0 := congrArg (· + BitVec.ofNat 64 (400 * 0)) e
    have e1 : stateP τ 1 = stateP σ 1 := congrArg (· + BitVec.ofNat 64 (400 * 1)) e
    rw [e, e0, e1] at hb; exact hb
  have hsp : s.sp = t.sp := hs.env.sp.trans (pub.2.2.2.1.trans ht.env.sp.symm)
  have hPs := hs.pairs 0 (by decide)
  have hPt := ht.pairs 0 (by decide)
  have e0 : stateP τ 0 = stateP σ 0 := congrArg (· + BitVec.ofNat 64 (400 * 0)) e
  rw [e0] at hPt
  have check : ∃ h, (VG.AArch64.taint.check (Taint.ofRegs [.x19, .x24]) (.block serialize) h).isSome = true :=
    ⟨_, by taint_decide⟩
  refine rel_seq (Sha3.AArch64.Hybrid.X3.call_relCT ha hb' (by decide) (by decide) (by decide) (by decide) hsp
      ⟨_, by taint_decide⟩ ⟨_, by taint_decide⟩)
    (Sha3.AArch64.Hybrid.X3.call_ok ha (by decide) (by decide) (by decide) (by decide) (by decide) hPs)
    (Sha3.AArch64.Hybrid.X3.call_ok hb' (by decide) (by decide) (by decide) (by decide) (by decide) hPt)
    fun u v hu hv => rel_taint [.x19, .x24] (hu.1.sp.trans (hsp.trans hv.1.sp.symm)) (fun r hr => ?_) check
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hu.1.gpr _ (by decide), hv.1.gpr _ (by decide), ha.base, hb'.base]
  · rw [hu.1.gpr _ (by decide), hv.1.gpr _ (by decide), h24]

theorem blk_pub {σ τ : State} (pub : Pub 2 σ τ) (b : Nat) : blk σ b 0 = blk τ b 0 :=
  congrArg (· + BitVec.ofNat 64 _) pub.2.2.1

theorem absorb_check : ∃ h, (VG.AArch64.taint.check (Taint.ofRegs [.x19, .x23]) (.block absorb) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem absorbs_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {n : Nat} {σ τ : State} (hp : Pre2 n σ) (hq : Pre2 n τ) (pub : Pub 2 σ τ)
    (h3 : msgP σ = msgP τ) :
    RelCT isa (fun s t => AbsAt n 0 σ s ∧ AbsAt n 0 τ t) (.loop (.seq (.block absorb) (step sha3)) (.nonzero .x .x22))
      (fun s t => AbsAt n n σ s ∧ AbsAt n n τ t) := by
  have hn := hp.le
  have ct : RelCT isa (fun s t => AbsAt n 0 σ s ∧ AbsAt n 0 τ t) (.loop (.seq (.block absorb) (step sha3)) (.nonzero .x .x22))
      (fun _ _ => True) := by
    refine (RelCT.loop (M := isa) (fun m s t => ∃ j, j < n ∧ m = n - j ∧ AbsAt n j σ s ∧ AbsAt n j τ t) (fun m => ?_) n).mono
      (fun s t h => ⟨0, hp.pos, rfl, h⟩) (fun _ _ h => h)
    rintro s t tr ur s' t' ⟨j, hj, hm, hs, ht⟩ es et
    have hl := (rel_seq (rel_taint [.x19, .x23] (hs.rows.env.sp.trans (pub.2.2.2.1.trans ht.rows.env.sp.symm)) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hs.rows.env.x19, ht.rows.env.x19, pub.2.2.1]
        · rw [hs.args.x23, ht.args.x23, h3]) absorb_check)
      (absorb_ok hp hs hj) (absorb_ok hq ht hj)
      (fun u v hu hv => step_relCT (sha3 := sha3) hp.pre hq.pre pub hu.1 hv.1 (by rw [hu.2.1, hv.2.1, blk_pub pub]))
      _ _ _ _ _ _ ⟨rfl, rfl⟩ es et).1
    obtain ⟨_, u, eu, hu⟩ := absorbStep_ok (sha3 := sha3) hp hs hj
    obtain ⟨_, v, ev, hv⟩ := absorbStep_ok (sha3 := sha3) hq ht hj
    obtain ⟨_, rfl⟩ := Exec.det es eu
    obtain ⟨_, rfl⟩ := Exec.det et ev
    refine ⟨hl, by rw [eval_nonzero, eval_nonzero, hu.x22, hv.x22], fun _ => trivial, fun he => ?_⟩
    have hne : j + 1 < n := by
      rw [eval_nonzero, hu.x22] at he
      by_contra hc
      rw [show n - (j + 1) = 0 by omega] at he
      exact absurd he (by decide)
    exact ⟨n - (j + 1), by omega, j + 1, hne, rfl, hu, hv⟩
  exact (ct.wp fun s t h => ⟨absorbs_ok hp h.1, absorbs_ok hq h.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2

/-- One block squeezed, in two runs. -/
theorem sqStep_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {n b m : Nat} {L M : Nat → List Zq} {σ τ : State} (hp : Pre 2 σ) (hq : Pre 2 τ)
    (pub : Pub 2 σ τ) (hb : b < 6) :
    RelCT isa (fun s t => SqAt n b (m + 1) L σ s ∧ SqAt n b (m + 1) M τ t) (step sha3)
      (fun s t => SqAt n (b + 1) m L σ s ∧ SqAt n (b + 1) m M τ t) := by
  have ct : RelCT isa (fun s t => SqAt n b (m + 1) L σ s ∧ SqAt n b (m + 1) M τ t) (step sha3) (fun _ _ => True) :=
    fun s t tr ur s' t' h es et => ⟨(step_relCT (sha3 := sha3) hp hq pub h.1.rows h.2.rows (by rw [h.1.x24, h.2.x24, blk_pub pub])
      _ _ _ _ _ _ ⟨rfl, rfl⟩ es et).1, trivial⟩
  exact (ct.wp fun s t h => ⟨sqStep_ok hp h.1 hb, sqStep_ok hq h.2 hb⟩).mono (fun _ _ h => h) fun _ _ h => h.2

theorem rest_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {n : Nat} {L M : Nat → List Zq} {σ τ : State} (hp : Pre2 n σ) (hq : Pre2 n τ)
    (pub : Pub 2 σ τ) :
    RelCT isa (fun s t => SqAt n n (5 - n) L σ s ∧ SqAt n n (5 - n) M τ t)
      (.ite (.zero .x .x22) (.block []) (.loop (step sha3) (.nonzero .x .x22)))
      (fun s t => SqAt n 5 0 L σ s ∧ SqAt n 5 0 M τ t) := by
  have hn := hp.le
  have ct : RelCT isa (fun s t => SqAt n n (5 - n) L σ s ∧ SqAt n n (5 - n) M τ t)
      (.ite (.zero .x .x22) (.block []) (.loop (step sha3) (.nonzero .x .x22))) (fun _ _ => True) := by
    apply RelCT.ite
    · intro s t h; rw [eval_zero, eval_zero, h.1.x22, h.2.x22]
    · exact RelCT.block_nil fun _ _ _ => True.intro
    · refine (RelCT.loop (M := isa) (fun m s t => ∃ j, n + j < 5 ∧ m = 5 - n - j ∧ SqAt n (n + j) (5 - n - j) L σ s ∧
        SqAt n (n + j) (5 - n - j) M τ t) (fun m => ?_) (5 - n)).mono
        (fun s t h => ⟨0, by
          by_contra hc
          have h5 : 5 - n = 0 := by omega
          have hx := h.2
          rw [eval_zero, h.1.1.x22, h5] at hx
          exact absurd hx (by decide), rfl, h.1⟩) (fun _ _ h => h)
      rintro s t tr ur s' t' ⟨j, hj, hm, h⟩ es et
      rw [show 5 - n - j = (5 - n - (j + 1)) + 1 by omega] at h
      obtain ⟨hl, hu, hv⟩ := sqStep_relCT (sha3 := sha3) hp.pre hq.pre pub (by omega) _ _ _ _ _ _ h es et
      refine ⟨hl, by rw [eval_nonzero, eval_nonzero, hu.x22, hv.x22], fun _ => trivial, fun he => ?_⟩
      have hne : n + (j + 1) < 5 := by
        rw [eval_nonzero, hu.x22] at he
        by_contra hc
        rw [show 5 - n - (j + 1) = 0 by omega] at he
        exact absurd he (by decide)
      exact ⟨5 - n - (j + 1), by omega, j + 1, hne, rfl, hu, hv⟩
  exact (ct.wp fun s t h => ⟨rest_ok hp h.1, rest_ok hq h.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2

theorem flags_relCT {blocks n : Nat} {σ τ : State} (hp : Pre 2 σ) (hq : Pre 2 τ) (pub : Pub 2 σ τ) :
    RelCT isa (PrefixPair 2 blocks n σ τ) (.block flags) (fun s t => Flagged 2 blocks n σ s ∧ Flagged 2 blocks n τ t) :=
  env_relCT pub (fun _ h => h.env) (fun _ h => h.env)
    (VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h => h) (by taint_decide))
    (fun _ h => flagsSemantic_ok hp h) (fun _ h => flagsSemantic_ok hq h)

theorem sixth_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {n : Nat} {σ τ : State} (hp : Pre 2 σ) (hq : Pre 2 τ) (pub : Pub 2 σ τ) :
    RelCT isa (fun s t => (Flagged 2 5 840 σ s ∧ Spec.Sha3.stateAt s.mem (stP σ) = absK σ n) ∧
        Flagged 2 5 840 τ t ∧ Spec.Sha3.stateAt t.mem (stP τ) = absK τ n) (sixth sha3)
      (fun s t => Done 2 σ s ∧ Done 2 τ t) := by
  have ct : RelCT isa (fun s t => (Flagged 2 5 840 σ s ∧ Spec.Sha3.stateAt s.mem (stP σ) = absK σ n) ∧
        Flagged 2 5 840 τ t ∧ Spec.Sha3.stateAt t.mem (stP τ) = absK τ n) (sixth sha3) (fun _ _ => True) := by
    apply RelCT.ite
    · intro s t h
      rw [eval_zero, eval_zero]
      exact congrArg some (flags_zero_eq pub h.1.1.2 h.2.1.2)
    · exact RelCT.block_nil fun _ _ _ => True.intro
    · refine RelCT.seq (R := fun s t => SqAt n 5 (0 + 1) (fun k => prefixRow σ k 840) σ s ∧
        SqAt n 5 (0 + 1) (fun k => prefixRow τ k 840) τ t) ?_ (RelCT.seq (sqStep_relCT hp hq pub (by decide)) ?_)
      · exact (env_relCT pub (P := fun s => Flagged 2 5 840 σ s ∧ Spec.Sha3.stateAt s.mem (stP σ) = absK σ n)
          (Q := fun s => Flagged 2 5 840 τ s ∧ Spec.Sha3.stateAt s.mem (stP τ) = absK τ n) (fun _ h => h.1.1.env) (fun _ h => h.1.1.env)
          (VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h => h) (by taint_decide))
          (fun _ h => sixthInit_ok h.1.1 h.2) (fun _ h => sixthInit_ok h.1.1 h.2)).mono (fun _ _ h => h.1) fun _ _ h => h
      · refine RelCT.seq ((prefix_relCT hp hq pub (by decide : 840 + 3 * 56 ≤ 168 * 6) (by decide) (by decide)
          (by apply SegmentChecks.mk; taint_decide) (by apply InitCheck.mk; taint_decide)).mono
          (fun _ _ h => ⟨h.1.rows, h.2.rows⟩) fun _ _ h => h) ?_
        exact (flags_relCT hp hq pub).mono (fun _ _ h => h) fun _ _ _ => True.intro
  exact (ct.wp fun _ _ h => ⟨WP.mono (sixth_ok hp h.1.1.1 h.1.1.2 h.1.2) fun _ h => h.1,
    WP.mono (sixth_ok hq h.2.1.1 h.2.1.2 h.2.2) fun _ h => h.1⟩).mono (fun _ _ h => h) fun _ _ h => h.2

/-- The sampler leaks only the seeds, its pointers, the number of blocks and `sp`. -/
theorem main_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {n : Nat} {σ τ : State} (hp : Pre2 n σ) (hq : Pre2 n τ) (pub : Pub 2 σ τ)
    (h3 : msgP σ = msgP τ) : RelCT isa (Eq2 σ τ) (main sha3) TT := by
  have p2 := hp.pre
  have q2 := hq.pre
  refine RelCT.seq (start_relCT hp hq pub h3) (RelCT.seq (absorbs_relCT hp hq pub h3) ?_)
  refine RelCT.seq (env_relCT pub (fun _ h => h.rows.env) (fun _ h => h.rows.env)
    (VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h => h) (by taint_decide))
    (fun _ h => back_ok hp h) (fun _ h => back_ok hq h)) (RelCT.seq (rest_relCT hp hq pub) ?_)
  have smp : RelCT isa (fun s t => SqAt n 5 0 (fun _ => []) σ s ∧ SqAt n 5 0 (fun _ => []) τ t) (.seq (segments 0 0 280 2) (.block flags))
      (fun s t => (Flagged 2 5 840 σ s ∧ Spec.Sha3.stateAt s.mem (stP σ) = absK σ n) ∧
        Flagged 2 5 840 τ t ∧ Spec.Sha3.stateAt t.mem (stP τ) = absK τ n) := by
    have ct : RelCT isa (fun s t => SqAt n 5 0 (fun _ => []) σ s ∧ SqAt n 5 0 (fun _ => []) τ t) (.seq (segments 0 0 280 2) (.block flags))
        (fun _ _ => True) := by
      refine RelCT.seq ((prefix_relCT (blocks := 5) (off := 0) (n := 280) p2 q2 pub (by decide) (by decide) (by decide)
        (by apply SegmentChecks.mk; taint_decide) (by apply InitCheck.mk; taint_decide)).mono
          (fun _ _ h => ⟨h.1.rows, h.2.rows⟩) fun _ _ h => h) ?_
      exact (flags_relCT p2 q2 pub).mono (fun _ _ h => h) fun _ _ _ => True.intro
    exact (ct.wp fun _ _ h => ⟨sample_ok (R := fun k => prefixRow σ k 840) p2 h.1.rows (by decide) (by decide) (fun k _ => rfl) h.1.st,
      sample_ok (R := fun k => prefixRow τ k 840) q2 h.2.rows (by decide) (by decide) (fun k _ => rfl) h.2.st⟩).mono
        (fun _ _ h => h) fun _ _ h => h.2
  apply RelCT.assoc
  refine RelCT.seq smp (RelCT.seq (sixth_relCT p2 q2 pub) ?_)
  exact (env_relCT pub (fun _ h => h.env) (fun _ h => h.env)
    (VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x19]) (fun _ _ _ _ h => h) (by taint_decide))
    (fun _ h => finish_ok p2 h) (fun _ h => finish_ok q2 h)).mono (fun _ _ h => h) fun _ _ _ => True.intro

/-! ## The contract -/

def preProps (s : State) : Prop := s.rd = [seedsR 2 s, ⟨s.gpr .x3, (s.gpr .x4).toNat * 136⟩] ∧ s.wr = [aR 2 s, scrR s] ∧
  (seedsR 2 s).Disjoint (aR 2 s) ∧ (seedsR 2 s).Disjoint (scrR s) ∧ (aR 2 s).Disjoint (scrR s) ∧
  Region.Disjoint ⟨s.gpr .x3, (s.gpr .x4).toNat * 136⟩ (aR 2 s) ∧ Region.Disjoint ⟨s.gpr .x3, (s.gpr .x4).toNat * 136⟩ (scrR s) ∧
  48 ≤ s.sp.toNat ∧ Region.Disjoint ⟨s.sp - 48, 48⟩ (seedsR 2 s) ∧ Region.Disjoint ⟨s.sp - 48, 48⟩ (aR 2 s) ∧
  Region.Disjoint ⟨s.sp - 48, 48⟩ (scrR s) ∧ Region.Disjoint ⟨s.sp - 48, 48⟩ ⟨s.gpr .x3, (s.gpr .x4).toNat * 136⟩ ∧
  1 ≤ (s.gpr .x4).toNat ∧ (s.gpr .x4).toNat ≤ 5

theorem pre_two {S : Nat} (hS : 48 ≤ S) (hS' : S < 2 ^ 64) {σ : State}
    (h : (Proof.MlDsa.rejNTT2AbsorbContract AArch64.abi S).pre σ) : Pre2 (σ.gpr .x4).toNat σ := by
  have hp : ∀ s, (Proof.MlDsa.rejNTT2AbsorbContract AArch64.abi 48).pre s → preProps s := by
    sig_implies_pre [Proof.MlDsa.rejNTT2AbsorbContract, Proof.MlDsa.rejNTT2AbsorbSig, preProps,
      seedsR, aR, scrR, seedP, aP, scr, AArch64.abi, AArch64.argRegs,
      VG.Proof.MlDsa.AArch64.Sample.Rej4.seedP, VG.Proof.MlDsa.AArch64.Sample.Rej4.aP,
      VG.Proof.MlDsa.AArch64.Sample.Rej4.scr, VG.Proof.MlDsa.AArch64.Sample.Rej4.scrR]
  obtain ⟨hr, hw, hsa, hss, has, hma, hms, hsp, k1, k2, k3, k4, n1, n2⟩ := hp σ (pre_stack hS hS' h)
  have em : msgR (σ.gpr .x4).toNat σ = ⟨σ.gpr .x3, (σ.gpr .x4).toNat * 136⟩ := congrArg (Region.mk _) (Nat.mul_comm _ _)
  exact ⟨⟨by decide, by rw [hr]; exact List.mem_cons_self, hw, hsa, hss, has, hsp, k1.symm, k2.symm, k3.symm⟩,
    by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], n1, n2, by rw [hr, em]; simp, em ▸ hma, em ▸ hms, em ▸ k4.symm⟩

theorem pub_two {S : Nat} {σ τ : State} (h : (Proof.MlDsa.rejNTT2AbsorbContract AArch64.abi S).pub σ τ) :
    Pub 2 σ τ ∧ msgP σ = msgP τ ∧ σ.gpr .x4 = τ.gpr .x4 := by
  sig_pub [Proof.MlDsa.rejNTT2AbsorbContract, Proof.MlDsa.rejNTT2AbsorbSig, AArch64.abi, AArch64.argRegs] at h
  obtain ⟨hsp, hb, h0, h1, h2, h3, h4⟩ := h
  exact ⟨⟨h0, h1, h2, hsp, VG.Proof.MlKem.map_toNat_inj hb⟩, h3, h4⟩

/-- Whole blocks absorbed after a message of whole blocks. -/
theorem absorbed_absorb {m : Mem} {p : Addr} {P : List Byte} (hP : P.length % 136 = 0) (n : Nat) :
    Proof.Sha3.AArch64.Blocks.absorbed 136 m p (Spec.Sha3.absorb 136 P) n =
      Spec.Sha3.absorb 136 (P ++ Spec.Sha3.bytesAt m p (136 * n)) := by
  have hl (n : Nat) : (P ++ Spec.Sha3.bytesAt m p (136 * n)).length / 136 = P.length / 136 + n := by
    rw [List.length_append, VG.Proof.MlKem.bytesAt_length]; omega
  induction n with
  | zero => rw [show Spec.Sha3.bytesAt m p (136 * 0) = [] from rfl, List.append_nil, Proof.Sha3.AArch64.Blocks.absorbed, List.range_zero, List.foldl_nil]
  | succ n ih =>
    have e : P ++ Spec.Sha3.bytesAt m p (136 * (n + 1)) =
        (P ++ Spec.Sha3.bytesAt m p (136 * n)) ++ Spec.Sha3.bytesAt m (p + BitVec.ofNat 64 (136 * n)) 136 := by
      rw [List.append_assoc, Nat.mul_succ, VG.Proof.MlKem.bytesAt_add]
    rw [Proof.Sha3.AArch64.Blocks.absorbed_succ, ih, Proof.Sha3.absorb_eq, Proof.Sha3.absorb_eq, hl, hl, ← Nat.add_assoc,
      Proof.Sha3.absorbN_succ, e, Proof.Sha3.absorbN_append (P := P ++ Spec.Sha3.bytesAt m p (136 * n)) _ (by rw [List.length_append, VG.Proof.MlKem.bytesAt_length]; omega)]
    refine congrArg (fun b => Spec.Sha3.keccakF (Spec.Sha3.xorBytes _ b)) ?_
    unfold Spec.Sha3.block
    have h0 : 136 * (P.length / 136 + n) = (P ++ Spec.Sha3.bytesAt m p (136 * n)).length := by
      rw [List.length_append, VG.Proof.MlKem.bytesAt_length]; omega
    rw [h0, List.drop_left, List.take_of_length_le (Nat.le_of_eq (VG.Proof.MlKem.bytesAt_length _ _ _))]

/-- What the sampler does with the state, as the contract says it. -/
theorem absK_absorb {σ t : State} (h : Spec.Sha3.stateAt t.mem (stP σ) = absK σ (σ.gpr .x4).toNat) (P : List Byte) (hP : P.length % 136 = 0)
    (hs : Spec.Sha3.stateAt σ.mem (scr σ + 4016) = Spec.Sha3.absorb 136 P) :
    Spec.Sha3.stateAt t.mem (scr σ + 4016) =
      Spec.Sha3.absorb 136 (P ++ Spec.Sha3.bytesAt σ.mem (msgP σ) (136 * (σ.gpr .x4).toNat)) := by
  rw [← absorbed_absorb hP, ← hs]
  exact h

def twoSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x4000 | .x3 => 0x7000 | .x4 => 1 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, 68⟩, ⟨0x7000, 136⟩]
  wr := [⟨0x2000, 2048⟩, ⟨0x4000, 8192⟩]

theorem main_verified (sha3 : Impl.Sha3.AArch64.PairKernel) : Verified target (main sha3) (Proof.MlDsa.rejNTT2AbsorbContract abi 64) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨tr, t, he, ht, hst⟩ := main_ok (sha3 := sha3) (pre_two (by decide) (by decide) hs)
    refine ⟨tr, t, he, ht.abi, ?_⟩
    have h := absK_absorb hst
    sig_post [Proof.MlDsa.rejNTT2AbsorbContract, Proof.MlDsa.rejNTT2AbsorbSig, abi, argRegs]
    exact ⟨ht.outcome.1, ht.outcome.2, h⟩
  · intro s t tr ur s' t' hs ht hp es et
    obtain ⟨pub, h3, h4⟩ := pub_two hp
    have q := pre_two (by decide) (by decide) ht
    rw [← h4] at q
    exact (main_relCT (sha3 := sha3) (pre_two (by decide) (by decide) hs) q pub h3 _ _ _ _ _ _ ⟨rfl, rfl⟩ es et).1
  · sig_implies_sat [Proof.MlDsa.rejNTT2AbsorbContract, Proof.MlDsa.rejNTT2AbsorbSig, abi, argRegs]
      [twoSat] using twoSat

theorem two_verified (sha3 : Bool) : Verified target (rejNTT2Absorb sha3) (Proof.MlDsa.rejNTT2AbsorbContract abi 80) :=
  (main_verified sha3).framedL .abi (rejNTT2Absorb_local _) (by decide)
    (by sig_implies_sat [Proof.MlDsa.rejNTT2AbsorbContract, Proof.MlDsa.rejNTT2AbsorbSig, abi, argRegs]
      [twoSat] using twoSat)

theorem two_depth (sha3 : Bool) : (rejNTT2Absorb sha3).aarch64Depth ≤ 4 := by
  have h : (main sha3).aarch64Depth ≤ 3 := by cases sha3 <;> lit_decide
  rw [rejNTT2Absorb, depth_framed]
  omega

theorem two_noDit (sha3 : Bool) : (rejNTT2Absorb sha3).all (fun i => !i.touchesDit) = true :=
  (Proof.Sha3.AArch64.noDit_framed _).trans (by cases sha3 <;> lit_decide)

/-- What the sampler does, from a state of the contract's precondition: what its code does, from
the state the code runs from. -/
theorem two_run {sha3 : Bool} {s s' : State} {t : List Leak}
    (h : (Proof.MlDsa.rejNTT2AbsorbContract AArch64.abi 80).pre s) (e : Exec isa (rejNTT2Absorb sha3) s t s') :
    ∃ u, Result 2 (inner s) u ∧ s'.gpr .x0 = u.gpr .x0 := by
  obtain ⟨hp, _, u, e₀, hx⟩ := Proof.Sha3.AArch64.framed_code_run .abi (by decide) (main_verified sha3) h e
  obtain ⟨_, _, x, r, _⟩ := main_ok (sha3 := sha3) (pre_two (by decide) (by decide) hp)
  obtain ⟨_, rfl⟩ := Exec.det e₀ x
  exact ⟨u, r, hx⟩

/-- The sampler succeeds only if `RejNTTPoly` does within `maxBounds`. -/
theorem two_max {sha3 : Bool} {s s' : State} {t : List Leak}
    (h : (Proof.MlDsa.rejNTT2AbsorbContract AArch64.abi 80).pre s) (e : Exec isa (rejNTT2Absorb sha3) s t s')
    (h1 : (s'.gpr .x0).setWidth 32 = 1) {k : Nat} (hk : k < 2) :
    (Spec.MlDsa.rejNTTPoly Spec.MlDsa.maxBounds.rejNTT (Proof.MlDsa.seed4 s.mem (s.gpr .x0) k)).isSome := by
  obtain ⟨u, r, hx⟩ := two_run h e
  have := r.status_max (hx ▸ h1) hk
  rwa [inner_mem, show seedP _ = _ from inner_gpr (by decide)] at this

/-- The result is public. -/
theorem two_ret (sha3 : Bool) : RetPub (Proof.MlDsa.rejNTT2AbsorbContract AArch64.abi 80) (rejNTT2Absorb sha3) :=
  RetPub.of_noDit (two_noDit _) (fun _ d h => pre_withDit d h) fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ => by
    obtain ⟨u₁, r₁, x₁⟩ := two_run h₁ e₁
    obtain ⟨u₂, r₂, x₂⟩ := two_run h₂ e₂
    refine ⟨(two_verified sha3).2.1 _ _ _ _ _ _ h₁ h₂ hp e₁ e₂, congrArg (BitVec.setWidth 32) ?_⟩
    rw [x₁, x₂]
    exact r₁.status_pub r₂ (pub_two (S := 64) (FrameAbi.abi.contractPub (by decide) hp).2).1

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej.Two
