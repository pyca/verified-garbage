module

public import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmComb
public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.Arm
public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.Scrub.Arm
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Spec.Ecdsa.Verify.BrainpoolP224r1

/-!
# ECDSA over brainpoolP224r1 on 32-bit ARM, as emitted

`vg_ecdsa_brainpoolp224r1_verify` and `vg_ecdsa_brainpoolp224r1_sign`, with their `_umaal`
variants: each one's code, then the instructions that zero the stack its
contract reserves (96 bytes for verification, whose frame keeps the hash's
working values; 560 for signing, whose frames keep the nonce's HMAC states,
and those of the HMAC functions it calls through its table) and set the
registers a callee may change, but the result, and the flags to constants
(`Impl.Scrub.Arm.scrubAll`). Signing takes the HMAC functions of its table
(`f`), as its registration gives them. Each runs in a frame that holds its frame
record and copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_ecdsa_brainpoolp224r1_verify`. -/
def verifyBrainpoolP224r1 : Prog isa :=
  Impl.Frame.Arm.framed 1 (scrubAll 32 96
    (Impl.Ecdsa.Arm.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP224r1.inst.curve.len false Impl.Ecdsa.Arm.verifyBrainpoolP224r1Comb))

/-- `vg_ecdsa_brainpoolp224r1_verify_umaal`. -/
def verifyBrainpoolP224r1U : Prog isa :=
  Impl.Frame.Arm.framed 1 (scrubAll 32 96
    (Impl.Ecdsa.Arm.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP224r1.inst.curve.len false Impl.Ecdsa.Arm.verifyBrainpoolP224r1CombU))

/-- The configuration of signing's code: the HMAC functions `f` of its table,
and its core with `umaal` if `u`. -/
def signCfgBrainpoolP224r1 (f : Impl.Ecdsa.Rfc6979.Arm.Fns) (u : Bool) : Impl.Ecdsa.Rfc6979.Arm.Cfg where
  f := f
  w := 2 * Impl.Ecdsa.Arm.brainpoolp224r1.n - (if Impl.Ecdsa.Arm.brainpoolp224r1.C.len = 28 then 1 else 0)
  len := Impl.Ecdsa.Arm.brainpoolp224r1.C.len
  big := false
  sh := 0
  n := Impl.Ecdsa.Arm.brainpoolp224r1.C.n
  tries := Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1.tries
  coreN := bif u then "vg_ecdsa_brainpoolp224r1_sign_k" ++ "_umaal" else "vg_ecdsa_brainpoolp224r1_sign_k"
  coreC := bif u then Impl.Ecdsa.Arm.signBrainpoolP224r1CombU else Impl.Ecdsa.Arm.signBrainpoolP224r1Comb
  bodyN := "vg_ecdsa_brainpoolp224r1_sign_rfc6979"

/-- `vg_ecdsa_brainpoolp224r1_sign`, calling the HMAC functions `f` through its table. -/
def signBrainpoolP224r1 (f : Impl.Ecdsa.Rfc6979.Arm.Fns) : Prog isa := Impl.Frame.Arm.framed 2 (scrubAll 32 560 (signCfgBrainpoolP224r1 f false).sign)

/-- `vg_ecdsa_brainpoolp224r1_sign_umaal`, calling the HMAC functions `f` through its table. -/
def signBrainpoolP224r1U (f : Impl.Ecdsa.Rfc6979.Arm.Fns) : Prog isa := Impl.Frame.Arm.framed 2 (scrubAll 32 560 (signCfgBrainpoolP224r1 f true).sign)

end VG.Impl.Ecdsa.Arm.Fn
