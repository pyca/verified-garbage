module

public import VerifiedGarbage.Impl.Dsa.Arm.Pow
public import VerifiedGarbage.Impl.Dsa.Arm.Stream
public import VerifiedGarbage.Impl.Dsa.HelperLayout

/-! # DSA's reductions and products as functions on 32-bit ARM

`vg_dsa_reduce_{n}` and `vg_dsa_mulmod_{n}` (`Proof/Dsa/ModArithContract.lean`) reduce
the `r3` bytes at `r2` (`reduceStream`) or multiply slots 8 and 11
(`ordinaryMul`), into slot 9, with the register saves of `Pow.lean`.
Multiplication sets up the complete Montgomery context; byte reduction
needs only the modulus and inverse, so it avoids computing unused R².
The reduction keeps the bytes' address in `lr` and that of their end in the
header, at byte 44, across the lightweight setup.
-/

@[expose] public section
namespace VG.Impl.Dsa.Arm.Arith
open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Impl.Dsa.Arm.Pow

variable (umaal : Bool)

def reduceBody (n : Nat) : Prog isa :=
  .seq (.block (save ++ [.mov .lr (.reg .r2), .dp .add .r3 .r3 (.reg .r2), .str .r3 .r12 endAt])) <|
  .seq (Context.light n) <|
  .seq (reduceStream n) (.block restore)

def mulBody (n : Nat) : Prog isa :=
  .seq (.block save) (.seq (Context.call umaal n) (.seq (ordinaryMul umaal n) (.block restore)))

def reduceLayout (n : Nat) : Impl.Dsa.ModArith.ReduceLayout where
  n := n
  modulus := modS n
  result := resS n
  scratch := scratch n
  size := contextBytes n

def mulLayout (n : Nat) : Impl.Dsa.ModArith.MulLayout where
  n := n
  modulus := modS n
  a := baseS n
  b := expS n
  result := resS n
  scratch := scratch n
  size := contextBytes n

def reduceName (n : Nat) : String := s!"vg_dsa_reduce_{(reduceLayout n).n}"

def mulName (n : Nat) : String := s!"vg_dsa_mulmod_{(mulLayout n).n}" ++ suffix umaal

/-- The arguments of a call: the working space `r12`, kept in `r10` across the
call, and its length. -/
def head (n : Nat) : List Instr :=
  [.mov .r10 (.reg .r12), .mov .r0 (.reg .r12), .movw .r1 (BitVec.ofNat 16 (contextBytes n / 8))]

/-- A reduction of the `lr - r10` bytes at `r10`. -/
def reduceCall (n : Nat) : Prog isa :=
  .seq (.block ([.mov .r2 (.reg .r10), .dp .sub .r3 .lr (.reg .r10)] ++ head n))
    (.seq (.call (reduceName n) (reduceBody n)) (.block [.mov .r12 (.reg .r10)]))

def mulCall (n : Nat) : Prog isa :=
  .seq (.block (head n)) (.seq (.call (mulName umaal n) (mulBody umaal n)) (.block [.mov .r12 (.reg .r10)]))

end VG.Impl.Dsa.Arm.Arith
