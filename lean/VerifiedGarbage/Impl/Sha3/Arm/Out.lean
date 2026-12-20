module

public import VerifiedGarbage.Impl.Sha3.Arm

/-!
# Keccak-f[1600] on ARMv7: the rounds of a state already interleaved, for a short output

`vg_keccak_f1600_rounds_out{k}(state = r0, scratch = r1)` (`permOut k`) is
`vg_keccak_f1600` (`Impl.Sha3.Arm.permute`) for a caller that has
interleaved the state into `scratch` itself and reads only the first `k`
lanes of the result, as SLH-DSA's `thash4` does for each message shorter
than a block (`Impl/SlhDsa/Arm/Thash4.lean`):

* it has no `enter`: the state is already in `scratch[0, 200)`, as stored;
* the round constants are already in `scratch[200, 392)`, where `enter`
  would store them (`Impl.Sha3.Arm.rcStore`), and the rounds leave them
  there: the caller stores them once (`rcStores`) for all its permutations;
* `leaveOut k` brings back only lanes 0 to `k - 1`; the state's other lanes
  are left as they were.

Its registers, saved registers and scratch space are `vg_keccak_f1600`'s: it
keeps `r0`, `r1` and the callee-saved registers, which it saves in
`scratch[396, 432)`, and calls the same rounds (`roundsCall`).
-/

@[expose] public section

namespace VG.Impl.Sha3.Arm

open VG.Arm

/-- `++`, grouping to the right: the kernel evaluates the code, and
`(a ++ b) ++ c` has it copy `a` twice. -/
local infixr:65 " +++ " => HAppend.hAppend

/-- Bring lanes 0 to `k - 1` back from `scratch`. -/
def leaveOut (k : Nat) : List Instr := masks +++ (List.range k).flatMap fun j => ofStored .r0 (8 * j) j

/-- The 24 round constants, interleaved, at `scratch + 200` (`r1`), as
`enter` stores them. -/
def rcStores : List Instr := (List.range 24).flatMap rcStore

/-- Save the registers; run the rounds on the state already interleaved in
`scratch`, and bring back the first `k` lanes; restore the registers. -/
def permOut (k : Nat) : Prog isa :=
  .seq (.block (saved.map fun (r, d) => .str r .r1 d))
    (.seq roundsCall (.seq (.block (leaveOut k)) (.block restore)))

/-- Its name, for `k` 2, 3 or 4, as a literal (the kernel compares names when
it checks the calls of it). -/
def outName : Nat → String
  | 2 => "vg_keccak_f1600_rounds_out2"
  | 3 => "vg_keccak_f1600_rounds_out3"
  | _ => "vg_keccak_f1600_rounds_out4"

/-- A call of it. -/
def outCall (k : Nat) : Prog isa := .call (outName k) (permOut k)

end VG.Impl.Sha3.Arm
