module

public import VerifiedGarbage.Impl.Ed25519.Arm.Recover
public import VerifiedGarbage.Impl.Ed25519.Arm.FieldCheck

/-! Validate the candidate and choose the public encoded sign, saved at offset 60. -/

@[expose] public section

namespace VG.Impl.Ed25519.Arm
open VG.Arm

def recoverParity : List Instr :=
  [.ldr .r3 .r0 FR, .dp .and .r9 .r3 (.imm 1), .ldr .r2 .r0 60,
    .dp .eor .r9 .r9 (.reg .r2), .cmp .r9 (.imm 0)]

def recoverSuccessOps : List FieldOp := [.const 2 1, .mulc 3 0 1]
def recoverSuccess (umaal : Bool) : Prog isa := .seq (fieldCode umaal recoverSuccessOps) (.block [.mov .r9 (.imm 1)])
def recoverInvalid : Prog isa := .block [.mov .r9 (.imm 0)]

def recoverAdjustSign (umaal : Bool) : Prog isa :=
  .seq (.seq (freeze 0) (.block recoverParity))
    (.seq (.ite .eq (.block []) (fieldCode false [.const 5 0, .sub 0 5 0])) (recoverSuccess umaal))

def signTest : List Instr := [.ldr .r3 .r0 60, .cmp .r3 (.imm 0)]

/-- Z clear iff the sign must be rejected: `x` (slot 0) is zero and the encoded sign is set. -/
def signCheck : Prog isa :=
  .seq (fieldZero 0) (.ite .eq (.block signTest) (.block [.cmp .r3 (.reg .r3)]))

/-- The sign checked once, and `recoverAdjustSign` run once, on either path to it. -/
def recoverSign (umaal : Bool) : Prog isa :=
  .seq signCheck (.ite .ne recoverInvalid (recoverAdjustSign umaal))

/-- Z set iff the candidate in slot 0 is a root (`v x² = u`), or becomes one times `√-1`
(`v x² = -u`, slot 0 then multiplied by `√-1`). -/
def rootCheck (umaal : Bool) : Prog isa :=
  .seq (fieldEqual 11 6) (.ite .eq (.block [])
    (.seq (fieldEqual 11 12) (.ite .eq
      (.seq (fieldCode umaal [.const 18 Spec.Ed25519.sqrtM1, .mulc 0 0 18]) (.block [.cmp .r3 (.reg .r3)]))
      (.block []))))

/-- The candidate, its check, and `recoverSign` once, on either root. -/
def recoverPoint (umaal : Bool) : Prog isa :=
  .seq (recoverCandidate umaal) (.seq (rootCheck umaal) (.ite .eq (recoverSign umaal) recoverInvalid))

end VG.Impl.Ed25519.Arm
