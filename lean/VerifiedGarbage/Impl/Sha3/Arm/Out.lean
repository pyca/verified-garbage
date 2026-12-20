module

public import VerifiedGarbage.Impl.Sha3.Arm

/-!
# Keccak-f[1600] on ARMv7: a permutation of a single block, for a short output

`vg_keccak_f1600_rate_out{k}(state = r0, scratch = r1)` is `vg_keccak_f1600`
(`Impl.Sha3.Arm.permute`) for a caller that absorbed a single block into a
zeroed state and reads only the first `k` lanes of the result, as SLH-DSA's
`thash4` does for each message shorter than a block
(`Impl/SlhDsa/Arm/Thash4.lean`):

* its capacity lanes (17 to 24, past SHAKE256's rate of 136 bytes) are zero,
  and so are their interleaved words: `enterRate` interleaves lanes 0 to 16
  only, and stores zero for the others;
* the round constants are already in `scratch[200, 392)`, where `enter`
  would store them (`Impl.Sha3.Arm.rcStore`), and the rounds leave them
  there: the caller stores them once (`rcStores`) for all its permutations,
  and `enterRate` does not store them;
* `leaveOut k` brings back only lanes 0 to `k - 1`; the state's other lanes
  are left as they were.

`vg_keccak_f1600_rounds_out{k}` (`permOut k`) is the same without
`enterRate`, for a caller that has interleaved the state into `scratch`
itself.

Their registers, saved registers and scratch space are `vg_keccak_f1600`'s: they
keep `r0`, `r1` and the callee-saved registers, which they save in
`scratch[396, 432)`, and call the same rounds (`roundsCall`).
-/

@[expose] public section

namespace VG.Impl.Sha3.Arm

open VG.Arm

/-- `++`, grouping to the right: the kernel evaluates the code, and
`(a ++ b) ++ c` has it copy `a` twice. -/
local infixr:65 " +++ " => HAppend.hAppend

/-- Interleave lanes 0 to 16 of the state into `scratch`, and store zero for
lanes 17 to 24, which are zero in the state. -/
def enterRate : List Instr :=
  masks +++ (List.range 17).flatMap toStored +++
    (.mov X (.imm 0) :: (List.range 16).map fun i => .str X .r1 (136 + 4 * i))

/-- Bring lanes 0 to `k - 1` back from `scratch`. -/
def leaveOut (k : Nat) : List Instr := masks +++ (List.range k).flatMap fun j => ofStored .r0 (8 * j) j

/-- The 24 round constants, interleaved, at `scratch + 200` (`r1`), as
`enter` stores them. -/
def rcStores : List Instr := (List.range 24).flatMap rcStore

/-- Save the registers; interleave the rate's lanes, run the rounds and
bring back the first `k` lanes; restore the registers. -/
def permRateOut (k : Nat) : Prog isa :=
  .seq (.block (saved.map fun (r, d) => .str r .r1 d))
    (.seq (.block enterRate) (.seq roundsCall (.seq (.block (leaveOut k)) (.block restore))))

/-- Save the registers; run the rounds on the state already interleaved in
`scratch`, with lanes 17 to 24 zero or not, and bring back the first `k`
lanes; restore the registers. For a caller that interleaves the state
itself (SLH-DSA's `thash4`, which absorbs a message shorter than a block
straight into the interleaved state). -/
def permOut (k : Nat) : Prog isa :=
  .seq (.block (saved.map fun (r, d) => .str r .r1 d))
    (.seq roundsCall (.seq (.block (leaveOut k)) (.block restore)))

/-- Its name, for `k` 2, 3 or 4, as a literal. -/
def outName : Nat → String
  | 2 => "vg_keccak_f1600_rounds_out2"
  | 3 => "vg_keccak_f1600_rounds_out3"
  | _ => "vg_keccak_f1600_rounds_out4"

/-- A call of it. -/
def outCall (k : Nat) : Prog isa := .call (outName k) (permOut k)

/-- Its name, for `k` 2, 3 or 4, as a literal (the kernel compares names when
it checks the calls of it). -/
def rateOutName : Nat → String
  | 2 => "vg_keccak_f1600_rate_out2"
  | 3 => "vg_keccak_f1600_rate_out3"
  | _ => "vg_keccak_f1600_rate_out4"

/-- A call of it. -/
def rateOutCall (k : Nat) : Prog isa := .call (rateOutName k) (permRateOut k)

end VG.Impl.Sha3.Arm
