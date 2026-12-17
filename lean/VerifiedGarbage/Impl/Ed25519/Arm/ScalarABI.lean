module

public import VerifiedGarbage.Impl.Ed25519.Arm.Scalar
public import VerifiedGarbage.Impl.Ed25519.Arm.Packed

/-! The zero-stack ARM ABI wrappers for scalar arithmetic. -/

@[expose] public section

namespace VG.Impl.Ed25519.Arm
open VG VG.Arm

abbrev scalarSavedReg := Impl.X25519.Arm.savedReg

def scalarSave (base : Reg) : List Instr :=
  (List.range 8).flatMap fun i => [.str (scalarSavedReg i) base (4 * i)]

def scalarRestore : List Instr :=
  (List.range 8).flatMap fun i => [.ldr (scalarSavedReg i) .r0 (4 * i)]

/-- `out` is kept in `r8`, which the reduction leaves alone: the rows of its
products store through `r7`, an address the taint analysis does not track,
so it would not know a word of the working space to be `out` afterwards. -/
def scalarReduceSetup : List Instr :=
  scalarSave .r2 ++ [.mov .r8 (.reg .r0), .mov .r0 (.reg .r2), .mov .r12 (.reg .r1)]

/-- The remainder at `SR` to `out`, kept in `r8`. -/
def scalarPack : List Instr := [.mov .r12 (.reg .r8)] ++ packField SR 0

/-- `vg_ed25519_scalar_reduce_tail`: the 32 limbs at `ACC` modulo `L`
(`scalarFold`), to `out` (in `r8`). Reduction and multiply-add share it. -/
def scalarTail : Prog isa := .seq scalarFold (.block scalarPack)

/-- The call of `vg_ed25519_scalar_reduce_tail`: the caller's `lr` kept in
`r11`, which the tail leaves alone. -/
def scalarTailCall : Prog isa :=
  .seq (.block [.mov .r11 (.reg .lr)]) (.call "vg_ed25519_scalar_reduce_tail" scalarTail)

/-- `lr` back from `r11`, and the callee-saved registers restored. -/
def scalarFinish : List Instr := .mov .lr (.reg .r11) :: scalarRestore

def scalarReduce : Prog isa :=
  .seq (.block scalarReduceSetup) <| .seq (.block scalarUnpackWide) <|
    .seq scalarTailCall (.block scalarFinish)

end VG.Impl.Ed25519.Arm
