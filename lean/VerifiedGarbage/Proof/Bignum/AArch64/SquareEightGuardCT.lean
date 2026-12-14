module

public import VerifiedGarbage.Proof.Bignum.AArch64.ProductEightCtSetup
public import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightCtRows
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightDispatch
import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcMont
import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightCT
import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightGuard
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Bignum.AArch64.ProductEightCtSetup
meta import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightCtRows
meta import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightDispatch
meta import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcMont
meta import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TaintBatch

@[expose] public section
namespace VG.Proof.Bignum.AArch64.SquareEightDispatch
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Proof.Bignum
open VG.Proof.Bignum.AArch64
open VG.Proof.Bignum.AArch64.BlockedRedc
open VG.Proof.Bignum.AArch64.ProductEight (preparation finishRaw)
open VG.Proof.MlKem.AArch64 (eval_nonzero eval_zero)

theorem guarded_ct {o a : Nat} (ho : o < 8) (ha : a < 8)
    (ha1 : a ≠ Public.aAcc) (ha2 : a ≠ Public.aTmp)
    (hu : MmUse o a a)
    {hs hp ht hh hf he hv : VG.Taint.Hint VG.AArch64.Taint.T}
    (hS : (taint.check (Taint.ofRegs [.x0])
      (.block (VG.Impl.Bignum.AArch64.Square.squareSetup a)) hs).isSome = true)
    (hP : (taint.check (Taint.ofRegs [.x0, .x8, .x12, .x7]) (preparation a) hp).isSome = true)
    (hT : (taint.check (Taint.ofRegs [.x0])
      (.block (VG.Impl.Bignum.AArch64.ProductEight.outputPtr true a)) ht).isSome = true)
    (hH : (taint.check (Taint.ofRegs [.x0])
      (.block (SquareEight.headSuffix a)) hh).isSome = true)
    (hF : (taint.check (Taint.ofRegs [.x0]) (.block (finishRaw a)) hf).isSome = true)
    (hE : (taint.check (Taint.ofRegs [.x0])
      (.block (VG.Impl.Bignum.AArch64.Square.finishBases o)) he).isSome = true)
    (hV : (taint.check (Taint.ofRegs [.x0]) (.block [ldh .x16 (sArr o)]) hv).isSome = true) :
    RelCT isa (Two GoodW) (VG.Impl.Bignum.AArch64.SquareEightDispatch.guarded o a)
      (fun _ _ => True) := by
  unfold VG.Impl.Bignum.AArch64.SquareEightDispatch.guarded
  refine RelCT.seq (two_piece _ pins_goodW (by taint_decide) guard_ctx) ?_
  refine RelCT.seq (two_piece [.x0, .x4] (fun L s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact pins_goodW L s₁ s₂ h₁.good h₂.good .x0 (List.mem_singleton_self _)
      · exact h₁.rem.trans h₂.rem.symm)
    (by taint_decide) oneTest_ctx) ?_
  refine two_ite (Φ := GuardOne) ?_ ?_ ?_
  · intro L s t hs ht
    rw [eval_nonzero, eval_nonzero, hs.one, ht.one]
  · exact two_map id (fun _ _ h => ⟨h.1.good, (guard_one h.1 h.2).1, (guard_one h.1 h.2).2⟩)
      (SquareEight.square_ct ho ha ha1 ha2 hS hP hT hH hF hE hV)
  · exact two_map id (fun _ _ h => h.1.good) (Mont.blocked.ct hu)

end VG.Proof.Bignum.AArch64.SquareEightDispatch
