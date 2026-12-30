module

public import VerifiedGarbage.Impl.Ecdsa.ArmShared
public import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.Arm
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.ArmComb
public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.Scrub.Arm
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Spec.Ecdsa.Verify.Secp256k1

/-!
# ECDSA over secp256k1 on 32-bit ARM, as emitted

`vg_ecdsa_secp256k1_verify` and `vg_ecdsa_secp256k1_sign`, with their `_umaal`
variants: each one's code, then the instructions that zero the stack its
contract reserves (128 bytes for verification, whose frames keep the hash's
working values and the addresses of the field operations; 568 for signing, whose frames keep the nonce's HMAC
states, and those of the HMAC functions it calls through its table) and set the
registers a callee may change, but the result, and the flags to constants
(`Impl.Scrub.Arm.scrubAll`). Signing takes the HMAC functions of its table
(`f`), as its registration gives them. Each runs in a frame that holds its frame
record and copies of its stack arguments (`Impl.Frame.Arm.framed`). The variants of each share
one body (`Impl.Ecdsa.Arm.Cfg.shared`).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_ecdsa_secp256k1_verify`, or with `u` `vg_ecdsa_secp256k1_verify_umaal`. -/
def verifySecp256k1 (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 1 (scrubAll 32 128
    (Impl.StackScratch.Arm.withStackScratch VerifyHash.frameBytes 1 ((secp256k1With u).shared 32 2 (secp256k1With u).verifyFns
      "vg_ecdsa_secp256k1_verify_core" (VerifyHash.hashed Spec.Ecdsa.Secp256k1.inst.curve.len false (verifySecp256k1CombWith u)))))

/-- The configuration of signing's code: the HMAC functions `f` of its table,
and its core with `umaal` if `u`. -/
def signCfgSecp256k1 (f : Impl.Ecdsa.Rfc6979.Arm.Fns) (u : Bool) : Impl.Ecdsa.Rfc6979.Arm.Cfg where
  f := f
  w := 2 * Impl.Ecdsa.Arm.secp256k1.n - (if Impl.Ecdsa.Arm.secp256k1.C.len = 28 then 1 else 0)
  len := Impl.Ecdsa.Arm.secp256k1.C.len
  big := false
  sh := 0
  n := Impl.Ecdsa.Arm.secp256k1.C.n
  tries := Spec.Ecdsa.Rfc6979.Curves.secp256k1.tries
  coreN := if u then "vg_ecdsa_secp256k1_sign_k" ++ "_umaal" else "vg_ecdsa_secp256k1_sign_k"
  coreC := (secp256k1With u).shared 32 1 (secp256k1With u).signFns "vg_ecdsa_secp256k1_sign_k_core" (signSecp256k1CombWith u)
  bodyN := "vg_ecdsa_secp256k1_sign_rfc6979"

/-- `vg_ecdsa_secp256k1_sign`, or with `u` `vg_ecdsa_secp256k1_sign_umaal`, calling the HMAC functions `f` through its table. -/
def signSecp256k1 (f : Impl.Ecdsa.Rfc6979.Arm.Fns) (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 2 (scrubAll 32 568 (signCfgSecp256k1 f u).sign)

end VG.Impl.Ecdsa.Arm.Fn
