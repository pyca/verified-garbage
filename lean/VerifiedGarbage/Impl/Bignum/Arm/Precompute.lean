module

public import VerifiedGarbage.Impl.Bignum.Arm.LoadBEFn
public import VerifiedGarbage.Impl.Bignum.Arm.InitInverse
public import VerifiedGarbage.Impl.Bignum.Arm.R2

/-! # RSA modulus precomputation in an initialized workspace

r0 is the workspace, r4 the modulus byte pointer, and r6 its byte count.
The outer frame saves the workspace base at stack offset zero.
-/

@[expose] public section

namespace VG.Impl.Bignum.Arm
open VG VG.Arm

def importModulus : Prog isa := .seq (.block [.mov .r2 (.imm 0)]) loadBEFn
def inverseArgs : List Instr := [.mov .r12 (.reg .r0), .ldr .r0 .r0 64]
/-- `−n⁻¹ mod 2^64` into the header from the workspace in r0: the code of `precomputeInverse`. It
sets r12 before it reads it and never writes `lr`, so it returns as it is called. -/
def precomputeInverseBody : Prog isa := .seq (.block inverseArgs) initInverse
/-- `precomputeInverseBody`, as the function every caller shares. -/
def precomputeInverse : Prog isa := .call "vg_bignum_precompute_inverse" precomputeInverseBody
def precomputeWith (phase : Prog isa) : Prog isa := .seq importModulus (.seq precomputeInverse phase)

def precompute : Prog isa := precomputeWith r2

end VG.Impl.Bignum.Arm
