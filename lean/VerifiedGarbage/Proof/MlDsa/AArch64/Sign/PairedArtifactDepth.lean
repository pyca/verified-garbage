module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedPairedChecks
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLoop
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedInitialization
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedOutput
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedHintFinish
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedResponse
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLow
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedChecksCorrect
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedLoop
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedChecksEnd

/-! ### `MlDsa.AArch64.Sign.OptimizedPairedDepth`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Sign.OptimizedPairedLoopCorrect`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

theorem pairedIter_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) (hb : bChk p=true) {checks : Prog isa}
    (hchecks : ∀σ s t,LazyIB p S σ t s → (s.gpr .x0).setWidth 32=1 →
      WP isa checks s fun u => LazyEP p S σ t u ∨ LazyEF p S σ t u)
    {σ s : State} {t : Nat} (h : LazyIL p S σ t s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.iterWith keccak.callee P p checks)
      s (LazyLP p S σ t) := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.iterWith
  refine WP.seq (WP.mono (lazyCommit_ok hP hp h) fun a ha => ?_)
  refine WP.seq (WP.mono (lazyBall_ok hP hp hb ha) fun b hball => ?_)
  refine WP.seq (WP.ite (M := isa) _ (eval_w0 b) (fun he => ?_) fun he => ?_)
  · have h1 : (b.gpr .x0).setWidth 32=1 := by
      rcases hball.r01 with e | e
      · rw [e] at he; exact absurd he (by decide)
      · exact e
    refine WP.mono (hchecks σ b t hball h1) fun u hu => ?_
    exact lazyDecEnd hp (paramsOk hp) (lChk_ok hp) (hu.elim .inl (fun h => .inr (.inl h)))
  · refine WP.mono (lazyBallFailure_ok hp (lChk_ok hp) hball (by simpa using he)) fun u hu => ?_
    exact lazyDecEnd hp (paramsOk hp) (lChk_ok hp) (.inr (.inr hu))

theorem pairedSignLoop_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) (hb : bChk p=true) {checks : Prog isa}
    (hchecks : ∀σ s t,LazyIB p S σ t s → (s.gpr .x0).setWidth 32=1 →
      WP isa checks s fun u => LazyEP p S σ t u ∨ LazyEF p S σ t u)
    {σ s : State} (h : LazyIK p S σ s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith keccak.callee P p checks)
      s (LazyXS p S σ) := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith
  refine WP.seq (WP.mono (lazyLoopInit_ok (lChk_ok hp) h) fun a ha => ?_)
  refine WP.loop (M := isa) (fun n s => ∃t,n=814-t ∧ LazyIL p S σ t s)
    (fun n s ⟨t,hn,hs⟩ => ?_) 814 a ⟨0,rfl,ha⟩
  refine WP.mono (pairedIter_ok hP hp hb hchecks hs) fun u hu => ?_
  rcases hu with ⟨hz,hi⟩ | ⟨hz,hx⟩
  · exact .inr ⟨by rw [eval_x9]; simpa using hz,814-(t+1),by have := hs.t_lt; omega_using [hn, this],t+1,rfl,hi⟩
  · exact .inl ⟨by rw [eval_x9,hz]; rfl,hx⟩

end VG.Proof.MlDsa.AArch64.Sign

end

end

/-! ## From `OptimizedDepth.lean` -/

@[expose] public section

/-! ## From `OptimizedPairedDepth.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Message
open VG VG.AArch64

theorem pairedCommit_dle (v : Proof.Sha3.AArch64.Permutation)
    {p : Spec.MlDsa.Params} (hp3 : Sign.Ok3 p) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.Optimized.commitWith v.callee (Sign.primsWith v.callee) p) := by
  have C := Sign.prims_okWith (keccak := v)
  obtain ⟨ha,hp,hs⟩ := keccak_dle v
  have hm := DLe.of_fd C.expandMask.fd C.expandMask.nd
  have hm2 := DLe.of_fd C.expandMaskPair.fd C.expandMaskPair.nd
  have hn : DLe 5 Impl.MlDsa.AArch64.Optimized.Ntt.outNtt := ⟨by decide +kernel, by lit_decide⟩
  have hd : DLe 5 (Impl.MlDsa.AArch64.Optimized.DotInverse.staticCode p.ℓ) := by
    rcases hp3 with rfl|rfl|rfl <;> exact ⟨by decide +kernel, by lit_decide⟩
  have hh : DLe 5 ((Sign.primsWith v.callee).highPack p.γ₂) := by
    rcases hp3 with rfl|rfl|rfl <;>
    (dsimp only [Sign.primsWith,Impl.MlDsa.AArch64.Optimized.W1.highPack]; dle_tac)
  unfold Impl.MlDsa.AArch64.Sign.Optimized.commitWith
  dle_tac
  unfold Impl.MlDsa.AArch64.Sign.Optimized.masks
  split <;> dle_tac

theorem pairedBall_dle (v : Proof.Sha3.AArch64.Permutation) (p : Spec.MlDsa.Params) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.ballAt (Sign.primsWith v.callee)
      (Impl.MlDsa.AArch64.Sign.cLen p) p.τ Impl.MlDsa.AArch64.Sign.cP) := by
  have hb := DLe.of_fd (Sign.prims_okWith (keccak := v)).ball.fd (Sign.prims_okWith (keccak := v)).ball.nd
  dle_tac

theorem secretTables_dle {p : Spec.MlDsa.Params} (hp : Sign.Ok3 p) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.secretTables p) := by
  have h2 : DLe 5 (Impl.MlDsa.AArch64.Optimized.Small.smallTable 2) := ⟨by decide +kernel, by lit_decide⟩
  have h4 : DLe 5 (Impl.MlDsa.AArch64.Optimized.Small.smallTable 4) := ⟨by decide +kernel, by lit_decide⟩
  have h (j) : DLe 5 (Impl.MlDsa.AArch64.Sign.smallTableAt p j) := by
    refine DLe.seq (by dle_tac) ?_
    rcases hp with rfl|rfl|rfl
    · exact DLe.call _ h2
    · exact DLe.call _ h4
    · exact DLe.call _ h2
  exact DLe.seqR h _ _

theorem maskSeed_dle (v : Proof.Sha3.AArch64.Permutation) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.maskSeed v.callee) := by
  obtain ⟨ha,hp,hs⟩ := keccak_dle v
  unfold Impl.MlDsa.AArch64.Sign.maskSeed
  dle_tac

end VG.Proof.MlDsa.AArch64.Message

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Message
open VG VG.AArch64

theorem seqOk_dle {c : Nat → Prog isa} (h : ∀ k, DLe 5 (c k)) :
    ∀ n a, DLe 5 (Impl.MlDsa.AArch64.Sign.Optimized.seqOk c a n)
  | 0,_ => DLe.block [] rfl
  | n+1,a => DLe.seq (h a) (DLe.ite (seqOk_dle h n (a+1)) (DLe.block [] rfl))

theorem pairedChecks_dle {p : Spec.MlDsa.Params} (hp : Sign.Ok3 p) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) := by
  have hw : DLe 5 Impl.MlDsa.AArch64.Optimized.Small.windows := ⟨by decide +kernel, by lit_decide⟩
  have hs (j) : DLe 5 (Impl.MlDsa.AArch64.Sign.sumWindowsAt p j) := by
    have h2 : DLe 5 (Impl.MlDsa.AArch64.Optimized.Small.sumWindows 2) := ⟨by decide +kernel, by lit_decide⟩
    have h4 : DLe 5 (Impl.MlDsa.AArch64.Optimized.Small.sumWindows 4) := ⟨by decide +kernel, by lit_decide⟩
    refine DLe.seq (by dle_tac) ?_
    rcases hp with rfl|rfl|rfl
    · exact DLe.call _ h2
    · exact DLe.call _ h4
    · exact DLe.call _ h2
  have hm (g) : DLe 5 (Impl.MlDsa.AArch64.Sign.prodAt p g) := by
    unfold Impl.MlDsa.AArch64.Sign.prodAt
    split
    · exact hs _
    · exact DLe.block [] rfl
  have hz : DLe 5 Impl.MlDsa.AArch64.Optimized.Response.addNorm := ⟨by decide +kernel, by lit_decide⟩
  have hl : DLe 5 Impl.MlDsa.AArch64.Optimized.Response.subLowNorm := ⟨by decide +kernel, by lit_decide⟩
  have ht : DLe 5 Impl.MlDsa.AArch64.Optimized.T0.hintT0 := ⟨by decide +kernel, by lit_decide⟩
  unfold Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks
  dle_tac
  · exact seqOk_dle (fun r => by unfold Impl.MlDsa.AArch64.Sign.Optimized.zR; exact DLe.seq (hm _) (by dle_tac)) _ _
  · exact seqOk_dle (fun r => by unfold Impl.MlDsa.AArch64.Sign.Optimized.r0R; exact DLe.seq (hm _) (by dle_tac)) _ _

theorem pairedSignLoop_dle (v : Proof.Sha3.AArch64.Permutation)
    {p : Spec.MlDsa.Params} (hp3 : Sign.Ok3 p) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith v.callee (Sign.primsWith v.callee) p
      (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) := by
  have hcommit := pairedCommit_dle v hp3
  have hb := pairedBall_dle v p
  have hc := pairedChecks_dle hp3
  unfold Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith Impl.MlDsa.AArch64.Sign.Optimized.iterWith
  dle_tac

theorem output_dle (v : Proof.Sha3.AArch64.Permutation) (p : Spec.MlDsa.Params) :
    DLe 5 (Impl.MlDsa.AArch64.Sign.Optimized.output (Sign.primsWith v.callee) p) := by
  have C := Sign.prims_okWith (keccak:=v)
  have hbp := DLe.of_fd C.bitPack.fd C.bitPack.nd
  have hhp := DLe.of_fd C.hintBitPack.fd C.hintBitPack.nd
  have hn : DLe 5 Impl.MlDsa.AArch64.Optimized.Response.canonicalize := ⟨by decide +kernel, by lit_decide⟩
  unfold Impl.MlDsa.AArch64.Sign.Optimized.output
  dle_tac

end VG.Proof.MlDsa.AArch64.Message
