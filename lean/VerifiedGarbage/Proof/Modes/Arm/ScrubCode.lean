module

public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Impl.Modes.Arm.SeqFinal

-- separate module: the ARMv7 scrub proofs of every block cipher's modes share it (Blowfish, CAST5, IDEA, SEED, Camellia, SM4, AES)

/-!
# The frames of the block cipher modes on ARMv7

What the cleanup of a mode's code needs of it (`armStack c ≤ stack`,
`calleeOk c`: `Arm.Scrub.CodeOk`, which `Arm.Scrub.scrubSideF_of` takes), from
its core's: the one-block-at-a-time modes
(`Core.seq`, `Core.seqFinal`) use the stack only in the call of their core,
in a frame of 8 bytes if the core takes a working space. Each block cipher's ARMv7 scrub proof composes these with what its
ECB function's code is evaluated to (`lit_decide`), rather than evaluating
the modes with it.
-/

@[expose] public section

namespace VG.Proof.Modes.Arm

open VG.Arm VG.Arm.FrameStack VG.Arm.Scrub VG.Impl.Modes.Arm

/-- The stack a call of the core uses beyond its code's: the frame that
pushes its working space's address, if it takes one. -/
def callExtraArm (c : Core) : Nat := if c.stackScratch = 0 then 0 else 8

theorem callStep_scrubArm {c : Core} {n : Nat}
    (hc : armStack c.code + callExtraArm c ≤ n ∧ calleeOk c.code = true) :
    armStack c.callStep ≤ n ∧ calleeOk c.callStep = true := by
  unfold Core.callStep callExtraArm at *
  split <;> rename_i h <;> simp only [h, ite_true, ite_false, armStack, calleeOk, List.length_cons,
    List.length_nil, Bool.and_eq_true] at hc ⊢
  · exact ⟨by omega, hc.2⟩
  · exact ⟨by omega, ⟨rfl, hc.2⟩, rfl⟩

private theorem blk {n : Nat} (is : List Instr) (h : fpOk (.block is) = true := by block_fp) :
    CodeOk (.block is) n := (CodeOk.block is h).mono (Nat.zero_le n)

private theorem callArgs_fpOk (c : Core) (x : Blk) (ops : List Op) :
    fpOk (.block (c.opsCode ops ++ c.callArgs x)) = true := by
  unfold Core.callArgs Core.dReg Core.nReg
  cases c.rounds <;> block_fp

/-- A mode one block at a time uses the stack only in its core's call. -/
theorem seq_scrubArm {c : Core} {n : Nat}
    (hc : armStack c.code + callExtraArm c ≤ n ∧ calleeOk c.code = true) (m : Mode) :
    armStack (c.seq m) ≤ n ∧ calleeOk (c.seq m) = true :=
  CodeOk.seq (blk _) (CodeOk.seq (CodeOk.ite (blk _) (CodeOk.loop
    (CodeOk.seq (blk _ (callArgs_fpOk c _ _)) (CodeOk.seq (callStep_scrubArm hc) (blk _))))) (blk _))

/-- So does a mode over a message's last piece. -/
theorem seqFinal_scrubArm {c : Core} {n : Nat}
    (hc : armStack c.code + callExtraArm c ≤ n ∧ calleeOk c.code = true) (m : Mode) :
    armStack (c.seqFinal m) ≤ n ∧ calleeOk (c.seqFinal m) = true :=
  CodeOk.seq (blk _) (CodeOk.seq (CodeOk.ite (blk _) (CodeOk.loop
    (CodeOk.seq (blk _ (callArgs_fpOk c _ [])) (CodeOk.seq (callStep_scrubArm hc)
      (CodeOk.seq (blk _) (CodeOk.ite (CodeOk.seq (blk _) (CodeOk.loop (blk _))) (blk _))))))) (blk _))

end VG.Proof.Modes.Arm
