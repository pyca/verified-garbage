module

public import VerifiedGarbage.TCB.Arm.Isa

/-!
# Zeroing words in ARMv7 code

A run of zero words stored by a loop, a few words an iteration, rather than
by one store a word: `zeroLoop z p c w n` zeroes the `4 · w · n` bytes from
`p`, `w` words an iteration, `n` times. It leaves zero in `z`, `p` past the
bytes and zero in `c`, and changes no other register. Its lemmas are in
`Proof/Framework/Arm/ZeroLoop.lean`.
-/

@[expose] public section

namespace VG.Impl.Words.Arm

open VG.Arm

/-- `w` words zeroed from `p` (`z` holds zero), then `p` moved past them and
the count in `c` decremented: an iteration of `zeroLoop`. -/
def zeroStep (z p c : Reg) (w : Nat) : List Instr :=
  (List.range w).flatMap (fun k => [.str z p (4 * k)]) ++
    [.dp .add p p (.imm (BitVec.ofNat 32 (4 * w))), .subs c c (.imm 1)]

/-- The `4 · w · n` bytes from `p` zeroed, `w` words an iteration. -/
def zeroLoop (z p c : Reg) (w n : Nat) : Prog isa :=
  .seq (.block [.mov z (.imm 0), .mov c (.imm (BitVec.ofNat 32 n))]) (.loop (.block (zeroStep z p c w)) .ne)

end VG.Impl.Words.Arm
