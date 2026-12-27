module

public import VerifiedGarbage.Impl.Modes.X86_64.CbcChained
public import VerifiedGarbage.Impl.Modes.X86_64.CbcEnc
public import VerifiedGarbage.Impl.Modes.X86_64.Cfb8
public import VerifiedGarbage.Impl.Modes.X86_64.CfbDec
public import VerifiedGarbage.Impl.Modes.X86_64.Ctr32
public import VerifiedGarbage.Impl.Modes.X86_64.FbFinal
public import VerifiedGarbage.Proof.Modes.X86_64.Core
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# The modes leave `rbp` alone

A mode never writes `rbp`, the caller's frame pointer, when its core does not (`fb_noFp`, …), so what it
leaves can be shown from `rbp` being as it was (`WP.of_fp`).
-/

public section

namespace VG.Proof.Modes.X86_64

open VG VG.X86_64 VG.Impl.Aes.X86_64 VG.Impl.Modes.X86_64

variable {c : Core}

/-- The instructions of a mode's own pieces, whatever its core. -/
local macro "own_fp" hr:term "," hf:term "," ds:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (
    obtain ⟨hd, hl⟩ := regsOk_fp $hr
    obtain ⟨hp, hc⟩ := $hf
    simp only [noFp] at hp hc ⊢
    simp only [$ds,*, Code.all, hp, hc, Bool.and_true, Bool.true_and, Bool.and_eq_true]
    simp [$ds,*, Core.saveRegs, Core.restoreRegs, Core.savedRegs, Core.ctrEntry, Core.ctrArgs,
      Core.advance, Core.xorArgs, List.all_flatMap, List.range_succ, copyW, xorW, st, movS, movR, reduceClobbers,
      reduceDstOf, sb, hd, hl]))

theorem fb_noFp (hr : regsOk c = true) (hf : noFp c.prepare = true ∧ noFp c.crypt = true) (m : VG.Impl.Modes.FbMode)
    (r : CtrRegs) : noFp (c.fb m r) = true := by
  cases m <;> own_fp hr, hf, Core.fb, Core.fbEntry, Core.fbLoad, Core.fbStore, Core.fbBlock, Core.fbOp, Core.fbNext

theorem fbFinal_noFp (hr : regsOk c = true) (hf : noFp c.prepare = true ∧ noFp c.crypt = true)
    (m : VG.Impl.Modes.FbMode) (r : CtrRegs) : noFp (c.fbFinal m r) = true := by
  cases m <;> own_fp hr, hf, Core.fbFinal, Core.fbEntry, Core.fbLoad, Core.fbStore, Core.fbSeg, Core.fbSegOp, Core.fbOp,
    Core.fbNextBytes, Core.fbTailStart, xorByte

theorem ctr_noFp (hr : regsOk c = true) (hf : noFp c.prepare = true ∧ noFp c.crypt = true) (r : CtrRegs) :
    noFp (c.ctr r) = true := by
  own_fp hr, hf, Core.ctr, Core.ctrSetup, Core.ctrGroup, Core.ctrBlocks, Core.ctrBlock, Core.groupCount, Core.xorBlocks

theorem ctr32_noFp (hr : regsOk c = true) (hf : noFp c.prepare = true ∧ noFp c.crypt = true) (r : CtrRegs) :
    noFp (c.ctr32 r) = true := by
  own_fp hr, hf, Core.ctr32, Core.ctr32Setup, Core.ctr32Group, Core.ctr32Blocks, Core.ctr32Block, Core.inc32By,
    Core.groupCount, Core.xorBlocks

theorem cbcDecryptChained_noFp (hr : regsOk c = true) (hf : noFp c.prepare = true ∧ noFp c.crypt = true)
    {r : CtrRegs} (hn : r.n ≠ .rbp) : noFp (c.cbcDecryptChained r) = true := by
  own_fp hr, hf, hn, Core.cbcDecryptChained, Core.cbcSetup, Core.cbcLastToIv, Core.lastAddr, Core.cbcDecGroup,
    Core.groupCount, Core.copyBlocks, Core.unchainBlocks, Core.nextBlock

theorem cbcEncryptChained_noFp (hr : regsOk c = true) (hf : noFp c.prepare = true ∧ noFp c.crypt = true)
    {r : CtrRegs} (hn : r.n ≠ .rbp) : noFp (c.cbcEncryptChained r) = true := by
  own_fp hr, hf, hn, Core.cbcEncryptChained, Core.cbcWhiten, Core.cbcEncBlock, Core.encIn, Core.encOut, Core.encChain,
    Core.encNext, Core.fbStore

theorem cfbDecryptBatched_noFp (hr : regsOk c = true) (hf : noFp c.prepare = true ∧ noFp c.crypt = true)
    {r : CtrRegs} (hn : r.n ≠ .rbp) : noFp (c.cfbDecryptBatched r) = true := by
  own_fp hr, hf, hn, Core.cfbDecryptBatched, Core.cbcSetup, Core.cbcLastToIv, Core.lastAddr, Core.cfbDecGroup,
    Core.groupCount, Core.cfbDecGather, Core.cfbDecGatherArgs, Core.copyBlocks, Core.nextBlock, Core.xorBlocks

theorem cfb8_noFp (hr : regsOk c = true) (hf : noFp c.prepare = true ∧ noFp c.crypt = true) (enc : Bool)
    (r : CtrRegs) : noFp (c.cfb8 enc r) = true := by
  cases enc <;> own_fp hr, hf, Core.cfb8, Core.fbEntry, Core.cfb8Block, Core.fbLoad, Core.cfb8Xor, Core.cfb8Shift,
    Core.shiftByte, Core.cfb8Next

end VG.Proof.Modes.X86_64
