module

public import VerifiedGarbage.Impl.Ed25519.X86.Power
public import VerifiedGarbage.Impl.Ed25519.X86.Field
public import VerifiedGarbage.Spec.Ed25519

/-! Recover a candidate x-coordinate from y, before checking its square and sign. -/

@[expose] public section

namespace VG.Impl.Ed25519.X86

open VG.X86

/-- A field operation, its product (if it is one) by a call of
`vg_gf25519_r32_mul` (`Field32.cmul`, through the slots 19 and 20) rather
than written out. -/
def callOp : FieldOp → Prog isa
  | .mul o a b => VG.Impl.X25519.X86.Field32.cmul (offset o) (offset a) (offset b)
  | op => .block op.code

/-- Field operations in order, their products by calls (`callOp`). -/
def fieldCalls : List FieldOp → Prog isa
  | [] => .block []
  | op :: ops => .seq (callOp op) (fieldCalls ops)

/-- y is in slot 1. Prepare u, v, v^3, and the root exponentiation input. -/
def recoverInitOps : List FieldOp := [
  .const 16 Spec.Ed25519.d, .const 4 1, .mul 5 1 1, .sub 6 5 4,
  .mul 7 16 1, .mul 7 7 1, .add 7 7 4,
  .mul 8 7 7, .mul 9 8 7, .mul 10 9 9, .mul 10 10 7, .mul 2 6 10]

def recoverFinishOps : List FieldOp := [
  .const 5 0, .sub 12 5 6, .mul 0 6 9, .mul 0 0 15, .mul 11 7 0, .mul 11 11 0]

/-- The candidate, once per decoding: its products by calls. -/
def recoverCandidate : Prog isa :=
  .seq (fieldCalls recoverInitOps) (.seq rootPower (fieldCalls recoverFinishOps))

end VG.Impl.Ed25519.X86
