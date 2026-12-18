module

-- separate module: the taint checks of `xmssPk`'s blocks, rebuilt only when its blocks change

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Verify
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sz
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public meta import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Verify
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sz
public meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public meta import VerifiedGarbage.Proof.Framework.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT

/-!
# SLH-DSA on PPC64LE: `xmssPk` is constant time, its blocks

As AArch64's (`Proof/SlhDsa/AArch64/VerifyXmssCTBase.lean`). The taint
analysis checks each block of `xmssPk` (`Impl/SlhDsa/PPC64LE/Verify.lean`)
from the stack pointer and the registers both runs agree on: `r19`
(`scratch`), `r20` (`idx`), `r21` (`sig`), `r22` (the group's first chain),
`r23` (the step), `r25` and `r26` (the height and `idx` shifted), and the
registers a block's branches and addresses read, which hold functions of
the digits and the counters, the same in both runs (`VerifyXmssCT.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.XmssPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE (Layout thashArgs)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (taintR)

/-- Two runs' states agree on the stack pointer and the registers `rs`. -/
abbrev Ag (P : State → State → Prop) (rs : List Reg) : Prop :=
  ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ rs, x.gpr r = y.gpr r

section
variable {P : State → State → Prop}

theorem ct_xnil (hr : Ag P []) : RelCT isa P (.block []) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_mid (hr : Ag P []) :
    RelCT isa P (.block [Impl.SlhDsa.PPC64LE.Thash4.mov .r23 .r24, .subi .r9 .r24 15]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_stail (hr : Ag P []) :
    RelCT isa P (.block [.addi .r23 .r23 1, .subi .r9 .r23 15]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_pinit (hr : Ag P [.r20]) :
    RelCT isa P (.block [.li .r25 0, Impl.SlhDsa.PPC64LE.Thash4.mov .r26 .r20]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_lanePre (hr : Ag P []) : RelCT isa P (.block [.li .r24 15]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_permPre (hr : Ag P []) : RelCT isa P (.block [.li .r10 0, .li .r12 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_permIPre (hr : Ag P []) : RelCT isa P (.block [.li .r10 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_clearCounts (hr : Ag P [.r19]) :
    RelCT isa P (.block Impl.SlhDsa.PPC64LE.Verify.clearCounts) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_readKey (hr : Ag P [.r19, .r10]) :
    RelCT isa P (.block Impl.SlhDsa.PPC64LE.Verify.key) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_readCursor (hr : Ag P [.r19, .r11]) :
    RelCT isa P (.block Impl.SlhDsa.PPC64LE.Verify.cursor) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_sendIndex (f : Bool) (hr : Ag P [.r19, .r7]) :
    RelCT isa P (.block (if f then Impl.SlhDsa.PPC64LE.Verify.emitIndex else [])) fun _ _ => True := by
  cases f <;> exact taintR _ hr (by taint_decide)

theorem ct_prefixStep (hr : Ag P [.r19, .r10]) :
    RelCT isa P (.block Impl.SlhDsa.PPC64LE.Verify.prefixStep) fun _ _ => True :=
  taintR _ hr (by taint_decide)

/-- A lane's chain from the table, from `r19` and `r22`. -/
theorem ct_chainIdx {k : Nat} (hk : k < 4) (hr : Ag P [.r19, .r22]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.chainIdx k)) fun _ _ => True := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    exact taintR _ hr (by taint_decide)

/-- The rest of the head of `restoreLane k`, from its chain in `r10`: the
digit, and `r8 ← [j < digit]`. -/
theorem ct_rdig (hr : Ag P [.r19, .r10, .r23]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.chainDig ++
      ([.sub .r8 .r23 .r11, .lsr .d .r8 .r8 63] : List Instr))) fun _ _ => True := by
  simp only [Impl.SlhDsa.PPC64LE.Verify.chainDig]
  exact taintR _ hr (by taint_decide)

variable {p : Params} (hz : Sz p)
include hz

/-- The prologue and the digits. -/
theorem ct_xentry (hr : Ag P [.r3]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.xpro ++ Impl.SlhDsa.PPC64LE.Xmss.digits ⟨p.n, p.len⟩ ++
      ([.li .r22 0] : List Instr))) fun _ _ => True := by
  have hl := hz.len
  rcases hz.nv with hn | hn | hn <;> simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

theorem ct_repeatLast (hr : Ag P [.r19]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.repeatLast p)) fun _ _ => True := by
  have hl := hz.len
  rcases hz.nv with hn | hn | hn <;> simp only [Impl.SlhDsa.PPC64LE.Verify.repeatLast, hl, hn] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_advance (hr : Ag P [.r8]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.advance p)) fun _ _ => True := by
  have hl := hz.len
  simp only [Impl.SlhDsa.PPC64LE.Verify.advance]
  rcases hz.nv with hn | hn | hn <;> simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The rest of a lane's setup, from its chain in `r10`. -/
theorem ct_laneRest {k : Nat} (hk : k < 4) (hr : Ag P [.r19, .r20, .r21, .r10]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.chainDig ++
      (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA k + p.n + 16) 0 ++
        Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA k + p.n + 20) .r20 ++
        Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA k + p.n + 24) .r10 ++
        Impl.SlhDsa.PPC64LE.Verify.chainSig p ++
        Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA k + (p.n + 32)) .r12 0 (p.n / 8) ++
        ([.sub .r8 .r24 .r11, .lsr .d .r8 .r8 63, .li .r6 0, .sub .r6 .r6 .r8,
          .logic .xor .r8 .r11 .r24, .logic .and .r8 .r8 .r6, .logic .xor .r24 .r8 .r11] : List Instr))))
      fun _ _ => True := by
  simp only [Impl.SlhDsa.PPC64LE.Verify.chainDig, Impl.SlhDsa.PPC64LE.Verify.chainSig]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

/-- The rest of a lane's end, from its chain in `r10`. -/
theorem ct_endRest {k : Nat} (hk : k < 4) (hr : Ag P [.r19, .r10]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.chainDig ++
      ([Impl.SlhDsa.PPC64LE.Thash4.mov .r12 .r10] ++ Impl.SlhDsa.PPC64LE.mulN p.n .r12 .r8 ++
        ([.add .r12 .r12 .r19] : List Instr) ++
        Impl.SlhDsa.PPC64LE.copyWords .r12 (Layout.laneB 0 + (p.n + 32)) .r19 (Layout.laneA k + (p.n + 32)) (p.n / 8))))
      fun _ _ => True := by
  simp only [Impl.SlhDsa.PPC64LE.Verify.chainDig]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

/-- A group's counter, after its ends. -/
theorem ct_endFin (hr : Ag P []) :
    RelCT isa P (.block ([.addi .r22 .r22 4, .subi .r9 .r22 p.len, .lsr .d .r9 .r9 63] : List Instr))
      fun _ _ => True := by
  have hl := hz.len
  rcases hz.nv with hn | hn | hn <;> simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- A step's hash addresses. -/
theorem ct_hfields (hr : Ag P [.r19, .r23]) :
    RelCT isa P (.block ((List.range 4).flatMap fun k => Impl.SlhDsa.PPC64LE.setFieldR .r19
      (Layout.laneA k + p.n + 28) .r23)) fun _ _ => True := by
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of a step's call of `thash4`. -/
theorem ct_argsS (hr : Ag P [.r19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (2 * p.n + 32))) fun _ _ => True := by
  rcases hz.nv with hn | hn | hn <;> simp only [hn, thashArgs, Layout.msgOff] <;>
    exact taintR _ hr (by taint_decide)

/-- The arguments of the call of `thash4` of a height. -/
theorem ct_argsP (hr : Ag P [.r19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (3 * p.n + 32))) fun _ _ => True := by
  rcases hz.nv with hn | hn | hn <;> simp only [hn, thashArgs, Layout.msgOff] <;>
    exact taintR _ hr (by taint_decide)

/-- The arguments of the call of `thash4` of the WOTS⁺ public key. -/
theorem ct_argsW (hr : Ag P [.r19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oB Layout.strideB (p.n + 32 + p.len * p.n)))
      fun _ _ => True := by
  have hl := hz.len
  rcases hz.nv with hn | hn | hn <;> simp only [hl, hn, thashArgs, Layout.msgOff] <;>
    exact taintR _ hr (by taint_decide)

/-- The copy of `restoreLane k`: lane `k`'s signature value back. -/
theorem ct_rcopy {k : Nat} (hk : k < 4) (hr : Ag P [.r19, .r10, .r21]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.Verify.chainSig p ++
      Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA k + (p.n + 32)) .r12 0 (p.n / 8))) fun _ _ => True := by
  simp only [Impl.SlhDsa.PPC64LE.Verify.chainSig]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

/-- The fields of lane 0 of `B`'s address. -/
theorem ct_fieldsB (hr : Ag P [.r19, .r20]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + p.n + 16) 1 ++
      Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + p.n + 20) .r20 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + p.n + 24) 0 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + p.n + 28) 0)) fun _ _ => True := by
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

/-- The WOTS⁺ public key to lane 0 of `A`. -/
theorem ct_copyW (hr : Ag P [.r19]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA 0 + (p.n + 32)) .r19
      (Layout.laneB 0 + (p.n + 32)) (p.n / 8))) fun _ _ => True := by
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

/-- The first block of a height. -/
theorem ct_pb1 (hr : Ag P [.r21, .r25, .r26]) :
    RelCT isa P (.block ([Impl.SlhDsa.PPC64LE.Thash4.mov .r12 .r25] ++ Impl.SlhDsa.PPC64LE.mulN p.n .r12 .r8 ++
      ([.add .r12 .r12 .r21, .addi .r12 .r12 (p.len * p.n), .li .r9 1, .logic .and .r9 .r26 .r9] : List Instr)))
      fun _ _ => True := by
  have hl := hz.len
  rcases hz.nv with hn | hn | hn <;> simp only [hl, hn] <;> exact taintR _ hr (by taint_decide)

/-- The branch of a height, on bit `z` of `idx`. -/
theorem ct_pite (hr : Ag P [.r9, .r12, .r19]) :
    RelCT isa P (.ite (.zero .d .r9)
      (.block (Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA 0 + (p.n + 32) + p.n) .r12 0 (p.n / 8)))
      (.block (Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA 0 + (p.n + 32) + p.n) .r19
          (Layout.laneA 0 + (p.n + 32)) (p.n / 8) ++
        Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA 0 + (p.n + 32)) .r12 0 (p.n / 8))))
      fun _ _ => True := by
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

/-- The fields of a height's address. -/
theorem ct_pfields (hr : Ag P [.r19, .r25, .r26]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA 0 + p.n + 16) 2 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA 0 + p.n + 20) 0 ++
      ([.addi .r10 .r25 1] : List Instr) ++ Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA 0 + p.n + 24) .r10 ++
      ([.lsr .d .r26 .r26 1] : List Instr) ++ Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA 0 + p.n + 28) .r26))
      fun _ _ => True := by
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

omit hz in
/-- The end of a height. -/
theorem ct_ptail (hh : p.hp = 3 ∨ p.hp = 4 ∨ p.hp = 8 ∨ p.hp = 9) (hr : Ag P []) :
    RelCT isa P (.block [.addi .r25 .r25 1, .subi .r9 .r25 p.hp]) fun _ _ => True := by
  rcases hh with h | h | h | h <;> simp only [h] <;> exact taintR _ hr (by taint_decide)

/-- The root to `oMsg`, and the restores. -/
theorem ct_xepi (hr : Ag P [.r19]) :
    RelCT isa P (.block (Impl.SlhDsa.PPC64LE.copyWords .r19 Layout.oMsg .r19 (Layout.laneA 0 + (p.n + 32)) (p.n / 8) ++
      Impl.SlhDsa.PPC64LE.restoreRegs 1 Impl.SlhDsa.PPC64LE.Verify.xsaved)) fun _ _ => True := by
  rcases hz.nv with hn | hn | hn <;> simp only [hn] <;> exact taintR _ hr (by taint_decide)

end

end VG.Proof.SlhDsa.PPC64LE.XmssPk
