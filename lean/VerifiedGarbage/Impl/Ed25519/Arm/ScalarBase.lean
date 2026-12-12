module

public import VerifiedGarbage.Impl.Ed25519.Arm.Comb
public import VerifiedGarbage.Impl.Ed25519.Arm.PointEncode
public import VerifiedGarbage.Impl.Ed25519.Arm.ScalarABI
public import VerifiedGarbage.Impl.Ed25519.Arm.PointTableIO

/-! Ed25519 base-point multiplication with the reviewed zero-stack ARM ABI. -/

@[expose] public section

namespace VG.Impl.Ed25519.Arm
open VG.Arm

/-- The slots cleared, `[s]B` by the comb (`combMultiply`), and its encoding. -/
def scalarBaseEngine (umaal : Bool) : Prog isa :=
  .seq (.block initFields) (.seq (combMultiply umaal) (pointEncode umaal))

def scalarBaseSetup : List Instr :=
  scalarSave .r2 ++ [.str .r0 .r2 48, .mov .r0 (.reg .r2)] ++ scratchAddr LRS ++
    [.str .lr .r12 0, .mov .r12 (.reg .r1)]

def scalarBaseFinish : List Instr :=
  scratchAddr LRS ++ [.ldr .lr .r12 0, .ldr .r12 .r0 48] ++ packField FR 0 ++ scalarRestore

/-- `vg_ed25519_scalar_base` but its alignment. -/
def scalarBaseBody (umaal : Bool) : Prog isa :=
  .seq (.block scalarBaseSetup) (.seq (scalarBaseEngine umaal) (.block scalarBaseFinish))

/-- `vg_ed25519_scalar_base`: `scalarBaseBody` with its start on a 32-byte boundary (`align 5`,
which runs as nothing before its first instruction). -/
def scalarBase (umaal : Bool) : Prog isa := .seq (.block [.align 5]) (scalarBaseBody umaal)

end VG.Impl.Ed25519.Arm
