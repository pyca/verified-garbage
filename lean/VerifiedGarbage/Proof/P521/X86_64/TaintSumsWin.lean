module

public import VerifiedGarbage.Proof.P521.X86_64.TaintSumsBase
public import VerifiedGarbage.Proof.P521.X86_64.FieldTmpl
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsBase
meta import VerifiedGarbage.Proof.P521.X86_64.FieldTmpl
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# P-521 on x86-64: summaries of ECDH's window method, for constant time

See `TaintSums`.
-/

@[expose] public section

namespace VG.Proof.P521.X86_64

open VG VG.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass.X86_64

/-- ECDH's window method in Jacobian coordinates: the table, its
normalization, the loop and the last addition. -/
def winBuildJ : Prog isa := WinCfg.build winK (WinCfg.rcb3Call winK "vg_p521_rcb3_tail" winK.E winK.P winK.D)
def winNormJ : Prog isa := WinCfg.normTbl winK (Impl.Ecdh.X86_64.Cfg.invWinProg p521)
def winLoopJ : Prog isa := .loop (WinCfg.stepJ winK) .ne
def winLastJ : Prog isa := WinCfg.stepLast winK (WinCfg.rcb3Call winK "vg_p521_rcb3_tail" winK.R winK.E winK.D)

materialize_code winBuildJ

theorem winK_ok : p521T.Ok winK.M := p521HT_ok

theorem winK_lazy : WinCfg.lazyOk winK = false := by decide +kernel
theorem winK_quad : WinCfg.quadJ winK = WinCfg.quadG winK := by rw [WinCfg.quadJ, winK_lazy]; rfl
theorem winK_madd : WinCfg.maddP winK = fprogB winK.M (maddJ winK.S winK.R winK.E winK.D) := by
  rw [WinCfg.maddP, winK_lazy]; rfl

theorem winK_callOf : Impl.Weierstrass.X86_64.Mont.callOf winK.M =
    some ("vg_p521_mul_mod_p", Impl.Weierstrass.X86_64.Mont.mulFn) := by kernel_rfl

/-- The table's normalization makes entries `8` to `3` in a loop (`WinCfg.backL`). -/
theorem winK_callL : WinCfg.callL winK = some ("vg_p521_mul_mod_p", Impl.Weierstrass.X86_64.Mont.mulFn) := by
  kernel_rfl

/-- A product of the loop of `WinCfg.backL` without its displacements: its
arguments', then the call of the templates (`FieldTmpl.call`). -/
theorem winK_mulCallL_erase (xo xa xb : WinCfg.ArgL) :
    Code.mapBlocks Instr.erase (WinCfg.mulCallL "vg_p521_mul_mod_p" Impl.Weierstrass.X86_64.Mont.mulFn xo xa xb) =
      .seq (.block [(WinCfg.argL .rsi xo).erase, (WinCfg.argL .rdx xa).erase, (WinCfg.argL .rcx xb).erase])
        (match p521T.call with | .seq _ c => c | c => c) := by
  rw [← winK_ok.call _ _ winK_callOf 0 8 16]; rfl

taint_summary winBuildJSum : taintS τB winBuildJ
taint_summary_map winNormJSum : taintS τB winNormJ via taintS_eraseInv
  (by simp only [winNormJ, WinCfg.normTbl, WinCfg.seqRange, WinCfg.prodStep, WinCfg.backStep,
    WinCfg.backOne, WinCfg.mulTb, WinCfg.mulTx, WinCfg.backL, winK_callL, WinCfg.backStepL, progs,
    Code.mapBlocks, winK_ok.fprogB]; rw [winK_mulCallL_erase, winK_mulCallL_erase, winK_mulCallL_erase,
    winK_mulCallL_erase] :
    Code.mapBlocks Instr.erase winNormJ = _)
taint_summary_map winLoopJSum : taintS τL winLoopJ via taintS_eraseInv
  (by simp only [winLoopJ, WinCfg.stepJ, winK_quad, WinCfg.quadG, WinCfg.dblCopy, id, WinCfg.sumJ, winK_madd, Code.mapBlocks,
    winK_ok.fprogB]; rfl : Code.mapBlocks Instr.erase winLoopJ = _)
taint_summary_map winLastJSum : taintS τL winLastJ via taintS_eraseInv
  (by simp only [winLastJ, WinCfg.stepLast, WinCfg.toProjR, WinCfg.rcb3Call, Code.mapBlocks,
    winK_ok.fprogB]; rfl : Code.mapBlocks Instr.erase winLastJ = _)

end VG.Proof.P521.X86_64
