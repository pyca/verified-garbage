module

public import VerifiedGarbage.Impl.Ed25519.AArch64.Recover
public import VerifiedGarbage.Impl.Ed25519.AArch64.FieldCheck

/-! Check negative zero and choose the public sign of a decoded point. -/

@[expose] public section

namespace VG.Impl.Ed25519.AArch64
open VG.AArch64

def recoverParity : List Instr :=
  [.movz .w .x9 1 0, .logic .and .x .x8 .x4 .x9, .logic .eor .x .x8 .x8 .x1]

def recoverSuccessOps : List FieldOp := [.const 2 1, .mul 3 0 1]
def recoverSuccess : Prog isa := .seq (fieldCalls recoverSuccessOps) (.block [.movz .w .x8 1 0])

def recoverAdjustSign : Prog isa :=
  .seq (.block (freeze (offset 0) ++ recoverParity))
    (.seq (.ite (.zero .x .x8) (.block []) (.block (fieldCode [.const 5 0, .sub 0 5 0])))
      recoverSuccess)

def recoverInvalid : Prog isa := .block [.movz .w .x8 0 0]

/-- `x8` not 0 exactly when the sign in `x1` can be `x`'s, from the zero test of `x` in `x8`: `x`
is not 0, or the sign is 0. -/
def recoverSignOk : Prog isa :=
  .ite (.zero .x .x8) (.block [.movz .w .x9 1 0, .logic .eor .x .x8 .x1 .x9]) (.block [])

def recoverSign : Prog isa :=
  .seq (.block (fieldZero 0)) <| .seq recoverSignOk <|
    .ite (.nonzero .x .x8) recoverAdjustSign recoverInvalid

/-- The candidate times `sqrt(-1)`, if its square is `-u/v`; `x8` is 0 exactly then. -/
def recoverMinus : Prog isa :=
  .seq (.block (fieldEqual 11 12)) (.ite (.zero .x .x8)
    (.seq (fieldCalls [.const 18 Spec.Ed25519.sqrtM1, .mul 0 0 18]) recoverInvalid) (.block []))

/-- The root into slot 0, and `x8` 0 exactly when there is one. -/
def recoverRoot : Prog isa :=
  .seq (.block (fieldEqual 11 6)) (.ite (.zero .x .x8) (.block []) recoverMinus)

def recoverPoint : Prog isa :=
  .seq recoverCandidate <| .seq recoverRoot <| .ite (.zero .x .x8) recoverSign recoverInvalid

end VG.Impl.Ed25519.AArch64
