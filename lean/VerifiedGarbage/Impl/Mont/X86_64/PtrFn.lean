module

public import VerifiedGarbage.Impl.Mont.X86_64
public import VerifiedGarbage.Impl.Outline.X86_64

/-! # Montgomery products as functions, on x86-64

The code of a product that does not depend on its operands (`ptrBody`,
`Impl/Mont/X86_64.lean`), as a function that `Code.outline` moves it to. -/

@[expose] public section

namespace VG.Impl.Mont.X86_64

open VG.X86_64

/-- Whether `ptrBody` starts here, for `n` words. -/
def ptrHead (n : Nat) (i : Instr) (l : List Instr) : Bool :=
  match i, l with
  | .alu32 .xor .r9 (.reg .r9), _ :: _ :: .mov .rcx (.mem { index := some .r13, .. }) :: _ => n == 8
  | .mov .rcx (.mem { index := some .r14, .. }), _ => n == 4
  | .xop (.movq .xmm6 .rbx), _ => n == 5 || n == 6
  | _, _ => false

/-- Whether the first word that code puts in `rcx` is `minv`, as the
reduction's does. -/
def ptrKey (minv : BitVec 64) : List Instr → Bool
  | .movImm64 .rcx v :: _ => v == minv
  | _ :: l => ptrKey minv l
  | [] => false

/-- The instructions of `ptrBody` after its first. -/
def ptrLen (n : Nat) : Nat := if n = 8 then 878 else if n = 6 then 540 else if n = 5 then 381 else 244

/-- A function of the product of `n` words modulo the modulus whose
`-m⁻¹ mod 2⁶⁴` is `minv`. -/
def ptrFn (name : String) (n : Nat) (minv : BitVec 64) : OutFn where
  name := name
  starts i l := ptrHead n i l && ptrKey minv l
  len := ptrLen n

end VG.Impl.Mont.X86_64
