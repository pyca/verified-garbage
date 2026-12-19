module

-- separate module: the taint checks of `forsPk`'s blocks, rebuilt only when its blocks change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsGroup
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsGroup
public meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public meta import VerifiedGarbage.Proof.Framework.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT

/-!
# SLH-DSA on PPC64LE: `forsPk` is constant time, its blocks

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsCTBase.lean`). The taint
analysis checks each block of `forsPk` (`Impl/SlhDsa/PPC64LE/Verify.lean`)
from the stack pointer and the registers both runs agree on, for each of the
six parameter sets (`As`, `X86_64.ForsCT.P6`): `r19` (`scratch`), `r20`
(`kp`), `r21` (`sig`), `r22` (the group's first tree), `r23` (the height) and
the lanes' indices `r24`–`r27`, all public in verification. The lanes'
indices are loaded from memory, which the analysis treats as secret: the
proofs of the blocks that branch on them start from their values
(`VerifyForsCT.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE (Layout thashArgs)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (taintR)

/-- `(n, a, k)` of the six SHAKE parameter sets. -/
abbrev As (p : Params) : Prop := X86_64.ForsCT.P6 p

/-- What the checks need of two related states: the same stack pointer and
registers `rs`. -/
abbrev Agree (P : State → State → Prop) (rs : List Reg) : Prop :=
  ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ rs, x.gpr r = y.gpr r

section
variable {P : State → State → Prop}

theorem ct_r23 (hr : Agree P []) : RelCT isa P (.block [.li .r23 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_frestore (hr : Agree P [.r19]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.restoreRegs 2 Impl.SlhDsa.PPC64LE.Verify.fsaved)) fun _ _ => True :=
  taintR _ hr (by taint_decide)

variable {p : Params} (hA : As p)
include hA

/-- The prologue and the indices. -/
theorem ct_fentry (hr : Agree P [.r3]) :
    RelCT isa P (.seq (.block Impl.SlhDsa.PPC64LE.Verify.fpro) (.seq (Impl.SlhDsa.PPC64LE.Fors.indices p.a p.k)
      (.block ([.li .r22 0] : List Instr)))) fun _ _ => True := by
  rcases hA with ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ <;>
    simp only [ha, hk] <;> exact taintR _ hr (by taint_decide)

/-- The leaves' block. -/
theorem ct_leaves (hr : Agree P [.r19, .r20, .r21, .r22]) :
    RelCT isa P (.block ((List.range 4).flatMap (leafL p))) fun _ _ => True := by
  show RelCT isa P (.block ((List.range 4).flatMap fun k' => leafL p k')) fun _ _ => True
  simp only [leafL, Impl.SlhDsa.PPC64LE.Verify.treeT, Impl.SlhDsa.PPC64LE.Verify.treeSig,
    Impl.SlhDsa.PPC64LE.Shake.layout, Layout.adrsOff, Layout.msgOff]
  rcases hA with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [hn, ha, hk] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of the call of `thash4` of the leaves. -/
theorem ct_argsA (hr : Agree P [.r19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (2 * p.n + 32))) fun _ _ => True := by
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hn, thashArgs, Layout.msgOff] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of the call of `thash4` of a height. -/
theorem ct_argsH (hr : Agree P [.r19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (3 * p.n + 32))) fun _ _ => True := by
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hn, thashArgs, Layout.msgOff] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of `pkFors`' call of `thash4` on the lanes `B`. -/
theorem ct_argsB (hr : Agree P [.r19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oB Layout.strideB (p.n + 32 + p.k * p.n)))
      fun _ _ => True := by
  rcases hA with ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ <;>
    simp only [hn, hk, thashArgs, Layout.msgOff] <;> exact taintR _ hr (by taint_decide)

/-- A lane at a height, which branches on its index's bit. -/
theorem ct_upLane {k' : Nat} (hk' : k' < 4) (hr : Agree P [.r19, .r21, .r22, .r23, idxReg k']) :
    RelCT isa P (Impl.SlhDsa.PPC64LE.Verify.forsUpLane p k') fun _ _ => True := by
  simp only [Impl.SlhDsa.PPC64LE.Verify.forsUpLane, Impl.SlhDsa.PPC64LE.Verify.treeT,
    Impl.SlhDsa.PPC64LE.Verify.treeSig, Impl.SlhDsa.PPC64LE.Shake.layout, Layout.adrsOff, Layout.msgOff]
  rcases k4 hk' with rfl | rfl | rfl | rfl <;>
  rcases hA with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [hn, ha, hk] <;> exact taintR _ hr (by taint_decide)

/-- The end of a height. -/
theorem ct_utail (hr : Agree P []) :
    RelCT isa P (.block [.addi .r23 .r23 1, .subi .r9 .r23 p.a]) fun _ _ => True := by
  rcases hA with ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ <;>
    simp only [ha] <;> exact taintR _ hr (by taint_decide)

/-- The roots' block. -/
theorem ct_roots (hr : Agree P [.r19, .r22]) :
    RelCT isa P (.block ((List.range 4).flatMap (rootL p) ++
      ([.addi .r22 .r22 4, .subi .r9 .r22 p.k, .lsr .d .r9 .r9 63] : List Instr))) fun _ _ => True := by
  show RelCT isa P (.block ((List.range 4).flatMap (fun k' => rootL p k') ++
      ([.addi .r22 .r22 4, .subi .r9 .r22 p.k, .lsr .d .r9 .r9 63] : List Instr))) fun _ _ => True
  simp only [rootL, Impl.SlhDsa.PPC64LE.Verify.treeT, Impl.SlhDsa.PPC64LE.Shake.layout, Layout.msgOff]
  rcases hA with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [hn, hk] <;> exact taintR _ hr (by taint_decide)

/-- The fields of `T_k`'s address. -/
theorem ct_pkFields (hr : Agree P [.r19]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++
      Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r20 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0)) fun _ _ => True := by
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hn, Layout.adrsOff] <;> exact taintR _ hr (by taint_decide)

/-- The public key to `oMsg`. -/
theorem ct_pkCopy (hr : Agree P [.r19]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.copyWords .r19 Layout.oMsg .r19
      (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).msgOff) ((⟨p.n, p.len⟩ : Layout).n / 8))) fun _ _ => True := by
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hn, Layout.msgOff] <;> exact taintR _ hr (by taint_decide)

end

end VG.Proof.SlhDsa.PPC64LE.ForsPk
