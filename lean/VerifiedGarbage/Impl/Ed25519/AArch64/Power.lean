module

public import VerifiedGarbage.Impl.Ed25519.AArch64.Pairs
public import VerifiedGarbage.Spec.X25519

/-!
# The shared addition chain for inversion and square-root recovery, and its product and squarings

`vg_gf25519_r64_mul` is the product of two field elements in registers: the words x3, x11, x20,
x24 and x12–x15, into x4–x7. `vg_gf25519_r64_sqrn` squares the element x12–x15 `x19` times, into
x4–x7 and x12–x15, without memory between the squarings. They keep nothing for their callers but
what the field code keeps.

`power250` leaves `z^(2^250 - 1)` and `z^11` in `T1` and `T0`, for `z` in `Z2`:
the offsets of `vg_gf25519_r64_pow250` (AAPCS64: `ws` in `x0`), which runs it as a
function (`powFn`), keeping the callee-saved
registers it writes (`x19`, the squarings' counter, and `x20`–`x24`) and the return address in
lanes of `v16`–`v18` and `v0`, which are not callee-saved, so that it needs no stack.
Decoding's square root (`rootPower`, `z^((p-5)/8)`) calls it (`powCall`, with
the return address kept in a lane of `v31`, which it does not write) and
finishes with a few squarings and a product, by calls too (`linked`).
-/

@[expose] public section

namespace VG.Impl.Ed25519.AArch64
open VG.AArch64

def Z2 : Nat := 128
def T0 : Nat := 512
def T1 : Nat := 544
def T2 : Nat := 576

/-- The element at `o` into four registers, in pairs where their offsets reach. -/
def loadE (o : Nat) (a b c d : Reg) : List Instr :=
  if o ≤ 488 then Pairs.loadPairs o a b c d else loads o a b c d

/-- Four registers to the element at `o`, in pairs where their offsets reach. -/
def storeE (o : Nat) (a b c d : Reg) : List Instr :=
  if o ≤ 488 then Pairs.storePairs o a b c d else stores o a b c d

/-- `vg_gf25519_r64_mul`. -/
def mulFn : Prog isa := .block ([.movz .w .x10 0 0] ++ mulRegs ++ reduceWide)

def mulCall : Prog isa := .call "vg_gf25519_r64_mul" mulFn

/-- One squaring of x12–x15, also in x4–x7, and the count down. -/
def sqrBody : List Instr :=
  sqrRegs ++ reduceWide ++
    [mov .x12 .x4, mov .x13 .x5, mov .x14 .x6, mov .x15 .x7, .subImm .x .x19 .x19 1]

/-- `vg_gf25519_r64_sqrn`. -/
def sqrnFn : Prog isa := .seq (.block [.movz .w .x10 0 0]) (.loop (.block sqrBody) (.nonzero .x .x19))

def sqrnCall : Prog isa := .call "vg_gf25519_r64_sqrn" sqrnFn

/-- The element at `a` squared `n` times, in x4–x7 and x12–x15. -/
def sqrTo (a n : Nat) : Prog isa :=
  .seq (.block (loadE a .x12 .x13 .x14 .x15 ++ [.movz .w .x19 (BitVec.ofNat 16 n) 0])) sqrnCall

/-- `[o] := [a]^(2^n)`. -/
def sqrN (o a n : Nat) : Prog isa := .seq (sqrTo a n) (.block (storeE o .x4 .x5 .x6 .x7))

/-- `[o] := [a] (x12–x15)`. -/
def mulTo (o a : Nat) : Prog isa :=
  .seq (.block (loadE a .x3 .x11 .x20 .x24)) (.seq mulCall (.block (storeE o .x4 .x5 .x6 .x7)))

/-- `[o] := [a] [b]`. -/
def mulC (o a b : Nat) : Prog isa := .seq (.block (loadE b .x12 .x13 .x14 .x15)) (mulTo o a)

/-- `[o] := [b] [a]^(2^n)`. -/
def sqrMul (o a n b : Nat) : Prog isa := .seq (sqrTo a n) (mulTo o b)

/-- From z in Z2, leave z^(2^250 - 1) in T1 and z^11 in T0. -/
def power250 : Prog isa :=
  .seq (sqrN T0 Z2 1) <| .seq (sqrMul T1 T0 2 Z2) <| .seq (mulC T0 T0 T1) <|
  .seq (sqrMul T1 T0 1 T1) <| .seq (sqrMul T1 T1 5 T1) <| .seq (sqrMul T2 T1 10 T1) <|
  .seq (sqrMul T2 T2 20 T2) <| .seq (sqrMul T1 T2 10 T1) <| .seq (sqrMul T2 T1 50 T1) <|
  .seq (sqrMul T2 T2 100 T2) (sqrMul T1 T2 50 T1)

/-- Where `vg_gf25519_r64_pow250` keeps the callee-saved registers it writes. -/
def powKept : List (Reg × VReg × Nat) :=
  [(.x19, .v16, 0), (.x20, .v16, 1), (.x21, .v17, 0), (.x22, .v17, 1), (.x23, .v18, 0),
    (.x24, .v18, 1), (.x30, .v0, 0)]

/-- `vg_gf25519_r64_pow250`: `power250`, the registers it writes kept in lanes. -/
def powFn : Prog isa :=
  .seq (.block (powKept.map fun k => .vop (.ins .d2 k.2.1 k.2.2 k.1)))
    (.seq power250 (.block (powKept.map fun k => .umov .x k.1 k.2.1 k.2.2)))

/-- A call of `vg_gf25519_r64_pow250` (`ws` in `x0`), with the return address kept in `v31`. -/
def powCall : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v31 0 .x30)]) <|
    .seq (.call "vg_gf25519_r64_pow250" powFn) (.block [.umov .x .x30 .v31 0])

/-- `p`, whose calls change the return address, with it kept in a lane of `v31`. -/
def linked (p : Prog isa) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v31 0 .x30)]) (.seq p (.block [.umov .x .x30 .v31 0]))

/-- `op`, as `FieldOp.codeS`, its product or square a call of `vg_gf25519_r64_mul`. -/
def FieldOp.prog (S : Slot → Bool) : FieldOp → Prog isa
  | .mul o a b => mulC (offset o) (offset a) (offset b)
  | .sqr o a => mulC (offset o) (offset a) (offset a)
  | op => .block (op.codeS S)

/-- `ops`, with the slots `S` small before them, as `fieldCodeFrom`. -/
def fieldCallsFrom : (Slot → Bool) → List FieldOp → Prog isa
  | _, [] => .block []
  | S, op :: ops => .seq (op.prog S) (fieldCallsFrom (op.small S) ops)

/-- `fieldCode ops`, with calls for its products and squares. -/
def fieldCalls (ops : List FieldOp) : Prog isa := linked (fieldCallsFrom (fun _ => false) ops)

def rootPower : Prog isa := .seq powCall (linked (sqrMul T1 T1 2 Z2))

end VG.Impl.Ed25519.AArch64
