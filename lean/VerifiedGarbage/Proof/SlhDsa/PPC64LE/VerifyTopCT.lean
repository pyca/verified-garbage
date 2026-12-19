module

-- separate module: the taint analyses of the blocks, for the seven parameter sets, which the correctness proofs do not need

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenCT
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Verify
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenCT
public meta import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Verify

/-!
# SLH-DSA on PPC64LE, `verify`: the blocks in constant time

Each block of `verify` by the taint analysis, from the registers that hold
the same public values in both runs, for each of the seven parameter sets.
As AArch64's (`Proof/SlhDsa/AArch64/VerifyTopCT.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.VerifyTop

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (Set7)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (taintR)

section
variable {P : State → State → Prop}

/-- The test of `ctx_len` and `sig_len`. -/
theorem ct_chk {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r7, .r9], x.gpr r = y.gpr r) :
    RelCT isa P (.block (([.lsr .d .r11 .r7 8] : List Instr) ++ Impl.SlhDsa.PPC64LE.movV .r12 p.sigLen ++
      ([.sub .r12 .r9 .r12, .logic .or .r11 .r11 .r12] : List Instr))) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_ret0 (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ ([] : List Reg), x.gpr r = y.gpr r) :
    RelCT isa P (.block [.li .r3 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

/-- The prologue: the return address and the registers saved, the arguments
kept, the header, the keys. -/
theorem ct_pro {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.saveRegsAt Layout.oTop .r10 Impl.SlhDsa.PPC64LE.Shake.topSaved ++
      ([mov .r19 .r10, mov .r20 .r4, mov .r21 .r5, mov .r22 .r6, mov .r23 .r7, mov .r24 .r8,
        .addi .r28 .r19 Layout.oStream, .li .r9 0, .stb .r9 .r19 Layout.oHdr, .stb .r23 .r19 (Layout.oHdr + 1)] :
        List Instr) ++
      (List.range 2).flatMap (fun c => Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.oPkSeed + 32 * c) .r3 (p.n * c)
        (p.n / 8)))) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

/-- The lanes, the indices, and `forsPk`'s arguments. -/
theorem ct_fblock {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r19, .r24], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Shake.seedLanes p ++ Impl.SlhDsa.PPC64LE.Shake.parseIdx p ++
      ([.li .r10 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r10 .r22 ++
      ([mov .r3 .r19, .addi .r4 .r24 p.n, mov .r5 .r23] : List Instr))) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

/-- Before the layers. -/
theorem ct_init {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r24], x.gpr r = y.gpr r) :
    RelCT isa P (.block (([.li .r21 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r20 .r24 (p.n + p.forsSigLen)))
      fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

/-- A layer's lanes and `xmssPk`'s arguments. -/
theorem ct_lblock {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r19, .r20, .r21], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r21 .r22 ++
      ([mov .r3 .r19, mov .r4 .r23, mov .r5 .r20, .li .r6 p.hp] : List Instr))) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

/-- After a layer's call. -/
theorem ct_next {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r20, .r21], x.gpr r = y.gpr r) :
    RelCT isa P (.block (([.addi .r20 .r20 p.xmssSigLen] : List Instr) ++
      Impl.SlhDsa.PPC64LE.movV .r11 (2 ^ p.hp - 1) ++
      ([.logic .and .r23 .r22 .r11, .lsr .d .r22 .r22 p.hp, .addi .r21 .r21 1, .subi .r9 .r21 p.d] :
        List Instr))) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

/-- The comparison of the root and the epilogue. -/
theorem ct_tail {p : Params} (hp : Set7 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r19], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.compareRoot p ++
      Impl.SlhDsa.PPC64LE.restoreRegsAt Layout.oTop Impl.SlhDsa.PPC64LE.Shake.topSaved ++
      ([mov .r3 .r9] : List Instr))) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

end

end VG.Proof.SlhDsa.PPC64LE.VerifyTop
