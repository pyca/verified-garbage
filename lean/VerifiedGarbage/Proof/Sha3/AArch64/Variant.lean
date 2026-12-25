module

public import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed
public import VerifiedGarbage.Proof.Sha3.AArch64.Permute
public import VerifiedGarbage.Proof.Sha3.AArch64.Blocks
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
public import VerifiedGarbage.Impl.Sha3.AArch64.Instances
public import VerifiedGarbage.Proof.Framework.AArch64.GoFill
public import VerifiedGarbage.Proof.Framework.AArch64.Depth
public import VerifiedGarbage.Proof.Framework.AArch64.ModeSim
import VerifiedGarbage.Proof.Framework.AArch64.FramedRun
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Lit
public meta import VerifiedGarbage.TCB.Code
public meta import VerifiedGarbage.TCB.AArch64.Isa
public meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
public meta import VerifiedGarbage.Proof.Framework.TaintSum
public meta import VerifiedGarbage.Proof.Framework.AArch64.TaintMono
public meta import VerifiedGarbage.Impl.Sha3.AArch64.Callee
public meta import VerifiedGarbage.Impl.Sha3.AArch64.Stream
public meta import VerifiedGarbage.Proof.Sha3.AArch64.Sums
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.ExpandMask
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ball
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Sign
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Verify
meta import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Verify
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.ExpandMask
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ball
meta import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.Proof.Sha3.AArch64.Sums
public import VerifiedGarbage.Proof.Framework.TaintSumGeneric
meta import VerifiedGarbage.Proof.Framework.TaintSumGeneric

/-! ### `Sha3.AArch64.Callers.MlDsa`, which this module and modules that import it used -/

section

/-! ### `Sha3.AArch64.Callers.Sums`, which this module and modules that import it used -/

section

/-!
# The summaries of the sponge's callers, for any Keccak backend

The constant-time checks of the sponge's callers (ML-KEM, ML-DSA) use the
summaries of the sponge's functions over a backend's permutation
(`sponge_taint_summaries`) and of ML-KEM's functions. `checkSum` looks
neither at the code of a summarized call nor at the names of calls, so each
caller is checked once for any backend `c` (`taint_decide_generic`,
`Callers/MlDsa.lean`) from the summaries `sums c`, whose
`pre`, `post` and frame are the same for every backend: each function of the
sponge from each set of callee-saved registers public at some call, as
`sponge_taint_summaries ns c saving` states them, ending with the registers
the callers need public. Each backend gives them from its own summaries, those
of a permutation that saves and restores the callee-saved registers (but
`x28`, which it keeps) as well as those of one that keeps them, from their
frames (`Taint.SumOk.restrict`).
-/

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Callers

open VG VG.AArch64

/-- The calls of the sponge's functions of the backend `c`, as its summaries
state them (`sponge_taint_summaries`). -/
abbrev absorbCall (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  .call ("vg_keccak_absorb_scratch" ++ c.suffix) (Impl.Sha3.AArch64.Stream.absorbWith c)
abbrev padCall (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  .call ("vg_keccak_pad_scratch" ++ c.suffix) (Impl.Sha3.AArch64.Stream.padWith c)
abbrev squeezeCall (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  .call ("vg_keccak_squeeze_scratch" ++ c.suffix) (Impl.Sha3.AArch64.Stream.squeezeWith c)

/-- ML-KEM's functions' summaries (`MlKemSums`), the same for every backend. -/
abbrev mlkem : List (Taint.Summary isa VectorTaint.taint.T) :=
  [Taint.sumOf MlKemSums.addCompress4,
    Taint.sumOf MlKemSums.addCompress5,
    Taint.sumOf MlKemSums.addCompress10,
    Taint.sumOf MlKemSums.addCompress11,
    Taint.sumOf MlKemSums.subCompress1,
    Taint.sumOf MlKemSums.decompress1,
    Taint.sumOf MlKemSums.decompress4,
    Taint.sumOf MlKemSums.decompress5,
    Taint.sumOf MlKemSums.decompress10,
    Taint.sumOf MlKemSums.decompress11,
    Taint.sumOf MlKemSums.decode12,
    Taint.sumOf MlKemSums.encode12]

theorem mlkem_ok : Taint.AllOk VectorTaint.taint mlkem :=
  ⟨MlKemSums.addCompress4, MlKemSums.addCompress5, MlKemSums.addCompress10,
    MlKemSums.addCompress11, MlKemSums.subCompress1, MlKemSums.decompress1,
    MlKemSums.decompress4, MlKemSums.decompress5, MlKemSums.decompress10,
    MlKemSums.decompress11, MlKemSums.decode12, MlKemSums.encode12,
    trivial⟩

/-- The summaries of the sponge's callers' checks, for the backend `c`, in
`sponge_taint_decide`'s order: each function of the sponge from each set of
callee-saved registers public at some call, with the registers public at its
end, then ML-KEM's functions'. -/
def sums (c : Impl.Sha3.AArch64.Callee) : List (Taint.Summary isa VectorTaint.taint.T) :=
  let sum (f : Prog isa) (pre post : List Reg) : Taint.Summary isa VectorTaint.taint.T :=
    (f, VectorTaint.ofRegs pre, VectorTaint.ofRegs post, Taint.Frame.bot (A := VectorTaint.taint))
  let perm : Prog isa := .call c.name c.code
  [sum (absorbCall c) [.x0, .x1, .x2, .x3, .x4, .x5, .x23, .x25, .x26, .x27, .x28]
      [.x0, .x25, .x26, .x27, .x28],
    sum (absorbCall c) [.x0, .x1, .x2, .x3, .x4, .x5, .x24, .x25, .x26, .x27, .x28]
      [.x0, .x25, .x26, .x27, .x28],
    sum (absorbCall c) [.x0, .x1, .x2, .x3, .x4, .x5, .x25, .x26, .x27, .x28]
      [.x0, .x25, .x26, .x27, .x28],
    sum (absorbCall c) [.x0, .x1, .x2, .x3, .x4, .x5, .x25, .x26, .x27]
      [.x0, .x25, .x26, .x27],
    sum (absorbCall c) [.x0, .x1, .x2, .x3, .x4, .x5, .x24, .x25, .x26]
      [.x0, .x25, .x26],
    sum (padCall c) [.x0, .x1, .x2, .x4, .x25, .x26, .x27, .x28]
      [.x25, .x26, .x27, .x28],
    sum (padCall c) [.x0, .x1, .x2, .x4, .x25, .x26, .x27]
      [.x25, .x26, .x27],
    sum (padCall c) [.x0, .x1, .x2, .x4, .x25, .x26]
      [.x25, .x26],
    sum (squeezeCall c) [.x0, .x1, .x2, .x3, .x4, .x5, .x25, .x26, .x27, .x28]
      [.x0, .x25, .x26, .x27, .x28],
    sum (squeezeCall c) [.x0, .x1, .x2, .x3, .x4, .x5, .x25, .x26, .x27]
      [.x0, .x25, .x26, .x27],
    sum (squeezeCall c) [.x0, .x1, .x2, .x3, .x4, .x5, .x25, .x26]
      [.x0, .x25, .x26],
    sum perm [.x0, .x1, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]
      [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28],
    sum perm [.x0, .x1, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
      [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27],
    sum perm [.x0, .x1, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26]
      [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26],
    sum perm [.x0, .x1, .x19, .x20, .x21, .x22, .x23, .x24]
      [.x19, .x20, .x21, .x22, .x23, .x24],
    sum perm [.x0, .x1, .x25, .x26, .x27, .x28]
      [.x25, .x26, .x27, .x28],
    sum perm [.x0, .x1, .x25, .x26, .x27]
      [.x25, .x26, .x27],
    sum perm [.x0, .x1, .x25, .x26]
      [.x25, .x26],
    sum perm [.x0, .x1]
      []] ++ mlkem

/-- `sums c` holds, from the backend's summaries, in `sums`'s order. -/
theorem sums_ok {c : Impl.Sha3.AArch64.Callee}
    (h : Taint.AllOk VectorTaint.taint (sums c |>.take 19)) : Taint.AllOk VectorTaint.taint (sums c) := by
  have e : sums c = (sums c).take 19 ++ mlkem := rfl
  rw [e]
  exact .append h mlkem_ok

end VG.Proof.Sha3.AArch64.Callers

end

end

/-!
# Constant time of ML-DSA's calls of the sponge, for any Keccak backend

Each check, once for any backend `c` with the summaries `sums c`
(`Callers/Sums.lean`, `taint_decide_generic`), for each backend's
`Permutation` (`Proof/Sha3/AArch64/Variant.lean`).
-/

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Callers

open VG VG.AArch64

/-- The first block of `SampleInBall`'s output, and a branch on the position it
leaves in `x0`, which the check then shows to be public. -/
abbrev ballFirst (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  .seq (Impl.MlDsa.AArch64.Sample.spongeWith c 136 136) (.ite (.nonzero .x .x0) (.block []) (.block []))

theorem mldsaNttTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27, .x3, .x4])
      (Impl.MlDsa.AArch64.Sample.spongeWith c 168 1008) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaBallTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27, .x3, .x4]) (ballFirst c) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaBallNextTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0, .x25, .x26, .x27])
      (Impl.MlDsa.AArch64.Optimized.Ball.next c) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaMaskTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27, .x3, .x4])
      (Impl.MlDsa.AArch64.Sample.expandMaskTailWith c) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaSeedsTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
      (Impl.MlDsa.AArch64.KeyGen.shake256With c [⟨.x26, 904, 32⟩, ⟨.x26, 896, 2⟩] [⟨.x26, 1024, 128⟩]) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaTrHashTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∀ p : Spec.MlDsa.Params,
      (p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) → ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
      (Impl.MlDsa.AArch64.KeyGen.trHashWith c p) h).isSome = true := by
  intro p hp
  rcases hp with rfl | rfl | rfl <;>
    taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaVerifyHashTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∀ p : Spec.MlDsa.Params,
      (p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) → ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
      (Impl.MlDsa.AArch64.KeyGen.shake256With c [⟨.x26, 896, 64⟩,
        ⟨.x26, (Impl.MlDsa.AArch64.Verify.bP p).2, p.k * Impl.MlDsa.AArch64.Verify.w1Len p⟩]
        [⟨.x26, 1024, p.ctildeLen⟩]) h).isSome = true := by
  intro p hp
  rcases hp with rfl | rfl | rfl <;>
    taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaVerifyStartTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
      (Impl.MlDsa.AArch64.PreparedKey.Verify.hashStart c Spec.MlDsa.mlDsa87) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaVerifyFiveTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
      (Impl.MlDsa.AArch64.PreparedKey.Verify.hashFive c Spec.MlDsa.mlDsa87) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaVerifyRestTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
      (Impl.MlDsa.AArch64.PreparedKey.Verify.hashRest c Spec.MlDsa.mlDsa87) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaSignDecodeTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x23, .x25, .x26, .x27])
      (Impl.MlDsa.AArch64.Sign.shakeAtWith c [⟨.x25, 32, 32⟩, ⟨.x26, 1152, 32⟩, ⟨.x27, 0, 64⟩] ⟨.x26, 960, 64⟩) h).isSome = true := by
  taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

theorem mldsaSignCommitTaint (c : Impl.Sha3.AArch64.Callee) (hS : Taint.AllOk VectorTaint.taint (sums c)) :
    ∀ p : Spec.MlDsa.Params,
      (p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) → ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x23, .x25, .x26, .x27])
      (Impl.MlDsa.AArch64.Sign.shakeAtWith c [⟨.x27, 0, 64⟩,
        ⟨.x26, 2048, p.k * Impl.MlDsa.AArch64.Sign.w1Len p⟩]
        ⟨.x26, 1040, Impl.MlDsa.AArch64.Sign.cLen p⟩) h).isSome = true := by
  intro p hp
  rcases hp with rfl | rfl | rfl <;>
    taint_decide_generic c := Impl.Sha3.AArch64.Callee.scalar using hS

end VG.Proof.Sha3.AArch64.Callers

end

end

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64

/-- The permutation contract and mechanical facts needed by generic sponge callers. -/
structure Permutation where
  callee : Impl.Sha3.AArch64.Callee
  features : List String
  /-- The `target_vendor` of the CPUs it is faster on, which callers that are
  faster with it only there give their implementations (`Artifact.vendor`). -/
  vendor : Option String := none
  /-- Its code writes, of the registers the calling convention does not
  preserve, only those `callee.clear` lists, writes no PSTATE.DIT and calls
  nothing indirectly (`Scrub.calleeSide`, which the kernel evaluates where
  the implementation is defined): what the cleanup of every function that
  calls it needs of it, so that each proves the rest of its own instructions
  only, whatever the implementation. -/
  scrub : AArch64.Scrub.calleeSide callee.code callee.clear = true
  /-- The same of its function for whole blocks. -/
  blocksScrub : ∀ n code, callee.blocks = some (n, code) → AArch64.Scrub.calleeSide code callee.clear = true
  ok : ∀ s, Proof.Sha3.permuteAArch64.pre s →
    ∃ t s', Exec isa callee.code s t s' ∧ abiPreserved s s' ∧
      Proof.Sha3.permuteAArch64.post s s'
  /-- Its frames use at most 48 bytes below the stack pointer. -/
  depth : callee.code.aarch64Depth ≤ 3
  /-- Calling it, it and the functions it calls may have frame records between their stack pointer and its caller's: it
  loads nothing through the stack pointer but in frames of their own, so its callers can save frame records
  (`Verified.recordCalls`), and Go's give it the frames Go's assembler writes (`goVerified`). -/
  recOk : VG.AArch64.recOk 0 (.call callee.name callee.code) = true
  notLeaf : Impl.Frame.AArch64.isLeaf callee.code = false
  /-- The permutation never reads or writes PSTATE.DIT, so its callers' runs agree from any
  mode (`ConstantTime.withDit`). -/
  noDit : callee.code.all (fun i => !i.touchesDit) = true
  /-- The summaries of the sponge's and the permutation's calls (`Callers.sums`), with
  which callers' constant-time checks are decided once for every backend. -/
  callerSums : Taint.AllOk VectorTaint.taint (Callers.sums callee)
  blocksOk : ∀ n code, callee.blocks = some (n, code) → ∀ s, Blocks.blocksK.pre s →
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ Blocks.blocksK.post s s'
  blocksDepth : ∀ n code, callee.blocks = some (n, code) → code.aarch64Depth ≤ 3
  blocksNoDit : ∀ n code, callee.blocks = some (n, code) → code.all (fun i => !i.touchesDit) = true
  blocksGoOk : ∀ n code, callee.blocks = some (n, code) → Impl.Frame.AArch64.goOk 0 (.call n code) = true
  absorbTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5])
    (Impl.Sha3.AArch64.Stream.absorbWith callee) h).isSome = true
  padTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0, .x1, .x2, .x4])
    (Impl.Sha3.AArch64.Stream.padWith callee) h).isSome = true
  squeezeTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5])
    (Impl.Sha3.AArch64.Stream.squeezeWith callee) h).isSome = true

  mldsaNttTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27, .x3, .x4])
    (Impl.MlDsa.AArch64.Sample.spongeWith callee 168 1008) h).isSome = true
  mldsaBallTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27, .x3, .x4])
    (Callers.ballFirst callee) h).isSome = true
  mldsaBallNextTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0, .x25, .x26, .x27])
    (Impl.MlDsa.AArch64.Optimized.Ball.next callee) h).isSome = true
  mldsaMaskTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27, .x3, .x4])
    (Impl.MlDsa.AArch64.Sample.expandMaskTailWith callee) h).isSome = true

  mldsaSeedsTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (Impl.MlDsa.AArch64.KeyGen.shake256With callee [⟨.x26, 904, 32⟩, ⟨.x26, 896, 2⟩] [⟨.x26, 1024, 128⟩]) h).isSome = true
  mldsaTrHashTaint : ∀ p : Spec.MlDsa.Params,
    (p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) → ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (Impl.MlDsa.AArch64.KeyGen.trHashWith callee p) h).isSome = true
  mldsaVerifyHashTaint : ∀ p : Spec.MlDsa.Params,
    (p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) → ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (Impl.MlDsa.AArch64.KeyGen.shake256With callee [⟨.x26, 896, 64⟩,
      ⟨.x26, (Impl.MlDsa.AArch64.Verify.bP p).2, p.k * Impl.MlDsa.AArch64.Verify.w1Len p⟩]
      [⟨.x26, 1024, p.ctildeLen⟩]) h).isSome = true
  mldsaVerifyStartTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (Impl.MlDsa.AArch64.PreparedKey.Verify.hashStart callee Spec.MlDsa.mlDsa87) h).isSome = true
  mldsaVerifyFiveTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (Impl.MlDsa.AArch64.PreparedKey.Verify.hashFive callee Spec.MlDsa.mlDsa87) h).isSome = true
  mldsaVerifyRestTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (Impl.MlDsa.AArch64.PreparedKey.Verify.hashRest callee Spec.MlDsa.mlDsa87) h).isSome = true

  mldsaSignDecodeTaint : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x23, .x25, .x26, .x27])
    (Impl.MlDsa.AArch64.Sign.shakeAtWith callee [⟨.x25, 32, 32⟩, ⟨.x26, 1152, 32⟩, ⟨.x27, 0, 64⟩] ⟨.x26, 960, 64⟩) h).isSome = true
  mldsaSignCommitTaint : ∀ p : Spec.MlDsa.Params,
    (p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) → ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x23, .x25, .x26, .x27])
    (Impl.MlDsa.AArch64.Sign.shakeAtWith callee [⟨.x27, 0, 64⟩,
      ⟨.x26, 2048, p.k * Impl.MlDsa.AArch64.Sign.w1Len p⟩]
      ⟨.x26, 1040, Impl.MlDsa.AArch64.Sign.cLen p⟩) h).isSome = true
  /-- The permutation and the function for whole blocks call functions only in frames that hold a
  frame record, and code that calls them may be given one. -/
  codeF : CallsFramed callee.code := by calls_framed
  callF : ∀ n, CallsFramed.PlainCall n callee.code .rust true := by intro _; calls_framed
  blocksF : CallsFramed.SomeFramed callee.blocks := by calls_framed
  blocksCallF : CallsFramed.SomePlain callee.blocks .rust true := by calls_framed

attribute [instance] Permutation.codeF Permutation.callF Permutation.blocksF Permutation.blocksCallF

theorem fdepth_of_noFrames {c : Prog isa} (h : c.noFrames = true) : c.aarch64Depth = 0 := by
  induction c <;> simp_all [Code.noFrames, Code.aarch64Depth]

theorem Permutation.tryBlocks_depth (v : Permutation) : (Impl.Sha3.AArch64.Stream.tryBlocks v.callee).aarch64Depth ≤ 3 := by
  rcases h : v.callee.blocks with _ | ⟨n, code⟩
  · simp only [Impl.Sha3.AArch64.Stream.tryBlocks, h, Code.aarch64Depth]; exact Nat.zero_le _
  · simp only [Impl.Sha3.AArch64.Stream.tryBlocks, h, Code.aarch64Depth, Nat.max_le,
      v.blocksDepth n code h, Nat.zero_le, and_self]

private theorem noDit_framed (c : Prog isa) :
    (Impl.Frame.AArch64.framed c).all (fun i => !i.touchesDit) = c.all (fun i => !i.touchesDit) := by
  simp [Impl.Frame.AArch64.framed, Code.all, Instr.touchesDit]

theorem Permutation.absorbMain_depth (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.absorbMainWith v.callee).aarch64Depth ≤ 3 := by
  simp only [Impl.Sha3.AArch64.Stream.absorbMainWith, Impl.Sha3.AArch64.Stream.absorbBodyWith,
    Impl.Sha3.AArch64.Stream.permuteAtWith, Code.aarch64Depth, Nat.max_le, v.depth, v.tryBlocks_depth,
    Nat.zero_le, and_self]

theorem Permutation.absorb_depth (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.absorbWith v.callee).aarch64Depth ≤ 4 := by
  rw [Impl.Sha3.AArch64.Stream.absorbWith, depth_framed]
  exact Nat.add_le_add_right v.absorbMain_depth 1

theorem Permutation.padMain_depth (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.padMainWith v.callee).aarch64Depth ≤ 3 := by
  simp only [Impl.Sha3.AArch64.Stream.padMainWith, Code.aarch64Depth, Nat.max_le, v.depth,
    Nat.zero_le, and_self]

theorem Permutation.pad_depth (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.padWith v.callee).aarch64Depth ≤ 4 := by
  rw [Impl.Sha3.AArch64.Stream.padWith, depth_framed]
  exact Nat.add_le_add_right v.padMain_depth 1

theorem Permutation.squeezeMain_depth (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.squeezeMainWith v.callee).aarch64Depth ≤ 3 := by
  simp only [Impl.Sha3.AArch64.Stream.squeezeMainWith, Impl.Sha3.AArch64.Stream.squeezeBodyWith,
    Impl.Sha3.AArch64.Stream.permuteAtWith, Code.aarch64Depth, Nat.max_le, v.depth,
    Nat.zero_le, and_self]

theorem Permutation.squeeze_depth (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.squeezeWith v.callee).aarch64Depth ≤ 4 := by
  rw [Impl.Sha3.AArch64.Stream.squeezeWith, depth_framed]
  exact Nat.add_le_add_right v.squeezeMain_depth 1

theorem Permutation.tryBlocks_noDit (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.tryBlocks v.callee).all (fun i => !i.touchesDit) = true := by
  rcases h : v.callee.blocks with _ | ⟨n, code⟩
  · simp only [Impl.Sha3.AArch64.Stream.tryBlocks, h, Code.all]; decide
  · simp only [Impl.Sha3.AArch64.Stream.tryBlocks, h, Code.all, v.blocksNoDit n code h]
    decide

theorem Permutation.absorb_noDit (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.absorbWith v.callee).all (fun i => !i.touchesDit) = true := by
  rw [Impl.Sha3.AArch64.Stream.absorbWith, noDit_framed]
  simp only [Impl.Sha3.AArch64.Stream.absorbMainWith,
    Impl.Sha3.AArch64.Stream.absorbBodyWith, Impl.Sha3.AArch64.Stream.permuteAtWith, Code.all, v.noDit,
    v.tryBlocks_noDit, Bool.and_true]
  decide

theorem Permutation.pad_noDit (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.padWith v.callee).all (fun i => !i.touchesDit) = true := by
  rw [Impl.Sha3.AArch64.Stream.padWith, noDit_framed]
  simp only [Impl.Sha3.AArch64.Stream.padMainWith, Code.all, v.noDit,
    Bool.and_true]
  decide

theorem Permutation.squeeze_noDit (v : Permutation) :
    (Impl.Sha3.AArch64.Stream.squeezeWith v.callee).all (fun i => !i.touchesDit) = true := by
  rw [Impl.Sha3.AArch64.Stream.squeezeWith, noDit_framed]
  simp only [Impl.Sha3.AArch64.Stream.squeezeMainWith,
    Impl.Sha3.AArch64.Stream.squeezeBodyWith, Impl.Sha3.AArch64.Stream.permuteAtWith, Code.all, v.noDit,
    Bool.and_true]
  decide

sponge_taint_summaries ScalarSums Impl.Sha3.AArch64.Callee.scalar

/-- The summaries the sponge's callers' checks use (`Callers.sums`, from this backend's summaries
with their frames: `Taint.SumOk.restrict`). -/
theorem scalarSums : Taint.AllOk VectorTaint.taint (Callers.sums .scalar) :=
  Callers.sums_ok (by
    exact
      .cons (ScalarSums.absorb.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.absorb.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.absorb.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.absorb.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.absorb.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.pad.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.pad.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.pad.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.squeeze.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.squeeze.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.squeeze.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.perm.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.perm.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.perm.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.perm.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.perm.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.perm.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.perm.restrict (by decide) (by decide)) <|
      .cons (ScalarSums.perm.restrict (by decide) (by decide)) <|
      .nil)

theorem Permutation.plain (v : Permutation) :
    Impl.Frame.AArch64.plain (.call v.callee.name v.callee.code) .rust true = true := plain_of_recOk v.recOk

theorem Permutation.goOk (v : Permutation) : Impl.Frame.AArch64.goOk 0 (.call v.callee.name v.callee.code) = true :=
  (goOk_recordFrom 0 0 (by decide) _ v.recOk).2

def Permutation.scalar : Permutation where
  callee := .scalar
  features := []
  scrub := by lit_decide
  blocksScrub := by intro _ _ h; cases h
  ok := permute_correct
  depth := Nat.le_trans (Nat.le_of_eq (fdepth_of_noFrames permute_noFrames)) (by decide)
  notLeaf := by lit_decide
  recOk := by lit_decide
  noDit := by lit_decide
  callerSums := scalarSums
  blocksOk := by intro _ _ h; cases h
  blocksDepth := by intro _ _ h; cases h
  blocksNoDit := by intro _ _ h; cases h
  blocksGoOk := by intro _ _ h; cases h
  absorbTaint := Taint.exists_check_of_sumOk_call ScalarSums.absorb (VG.AArch64.VectorTaint.le_refl _) rfl
  padTaint := Taint.exists_check_of_sumOk_call ScalarSums.pad (VG.AArch64.VectorTaint.le_refl _) rfl
  squeezeTaint := Taint.exists_check_of_sumOk_call ScalarSums.squeeze (VG.AArch64.VectorTaint.le_refl _) rfl
  mldsaNttTaint := Callers.mldsaNttTaint _ scalarSums
  mldsaBallTaint := Callers.mldsaBallTaint _ scalarSums
  mldsaBallNextTaint := Callers.mldsaBallNextTaint _ scalarSums
  mldsaMaskTaint := Callers.mldsaMaskTaint _ scalarSums

  mldsaSeedsTaint := Callers.mldsaSeedsTaint _ scalarSums
  mldsaTrHashTaint := Callers.mldsaTrHashTaint _ scalarSums
  mldsaVerifyHashTaint := Callers.mldsaVerifyHashTaint _ scalarSums
  mldsaVerifyStartTaint := Callers.mldsaVerifyStartTaint _ scalarSums
  mldsaVerifyFiveTaint := Callers.mldsaVerifyFiveTaint _ scalarSums
  mldsaVerifyRestTaint := Callers.mldsaVerifyRestTaint _ scalarSums

  mldsaSignDecodeTaint := Callers.mldsaSignDecodeTaint _ scalarSums
  mldsaSignCommitTaint := Callers.mldsaSignCommitTaint _ scalarSums

end VG.Proof.Sha3.AArch64
