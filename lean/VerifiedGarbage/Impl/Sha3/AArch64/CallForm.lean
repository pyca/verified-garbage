module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Impl.Frame.AArch64

/-!
# How a function calls a Keccak permutation

By its name (`bl`), or by the address its caller left in its frame (`callS`:
`ldr x16, [sp, #off]`, then `blr x16`, an indirect call of one function): a
generator that takes the form (`via`) makes either the code that calls one
implementation, or the code that is the same for every one.

The kernels for paired states are `PairKernel`'s.
-/

@[expose] public section

namespace VG.Impl.Sha3.AArch64

open VG.AArch64

/-- The call of `n`, whose code is `b`, by the address at `sp + off`. -/
def callS (off : Nat) (n : String) (b : Prog isa) : Prog isa :=
  .seq (.block [.ldrSp .x16 off]) (.icall (.blr .x16) n b (.block []))

/-- The call of `n`, whose code is `b`: by the address at `sp + off` if `via`. -/
def callAs (via : Bool) (off : Nat) (n : String) (b : Prog isa) : Prog isa :=
  match via with
  | false => .call n b
  | true => callS off n b

/-- The kernels that permute two or three states at once: in general registers, or with FEAT_SHA3. -/
inductive PairKernel where
  | general
  | simd
  deriving DecidableEq

/-- With FEAT_SHA3, or in general registers. -/
@[reducible] def PairKernel.ofBool : Bool → PairKernel
  | false => .general
  | true => .simd

instance : Coe Bool PairKernel := ⟨PairKernel.ofBool⟩

end VG.Impl.Sha3.AArch64
