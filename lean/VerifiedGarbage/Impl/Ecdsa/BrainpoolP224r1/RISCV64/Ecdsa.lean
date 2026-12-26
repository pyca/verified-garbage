module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Len
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.RISCV64
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyHash
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP224r1
public import VerifiedGarbage.Impl.Frame.RISCV64

/-! # ECDSA over brainpoolp224r1 on RISC-V: `vg_ecdsa_brainpoolp224r1_sign` and `vg_ecdsa_brainpoolp224r1_verify`

Signing computes `[k]G` by the comb, `vg_brainpoolp224r1_mul_g`; verification
computes `[u]G + [v]Q` as `Impl/Ecdsa/RISCV64/VerifyComb.lean` does, with its
numbers of 28 bytes (`Impl/Ecdsa/RISCV64/Len.lean`): `[v]Q` by
the windows of `vg_brainpoolp224r1_mul`, `[u]G` by the comb, and their sum by
the complete addition for any `a` (`brainpoolp224r1.am3 = false`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64

open VG.RISCV64

/-- `vg_ecdsa_brainpoolp224r1_sign`, the signature for a nonce, which RFC 6979's
function calls. -/
def signBrainpoolP224r1 : Prog isa :=
  Len.Cfg.sign brainpoolp224r1 brainpoolp224r1Order Comb.mulGBrainpoolP224r1Name Comb.mulGBrainpoolP224r1

/-- `vg_ecdsa_brainpoolp224r1_verify`. -/
def verifyBrainpoolP224r1 : Prog isa :=
  Len.Cfg.verify brainpoolp224r1 brainpoolp224r1Order "vg_brainpoolp224r1_check_point" Ecdh.RISCV64.checkBrainpoolP224r1
    "vg_brainpoolp224r1_mul" mulBrainpoolP224r1 Comb.mulGBrainpoolP224r1Name Comb.mulGBrainpoolP224r1

end VG.Impl.Ecdsa.RISCV64

/-! ## Verification as emitted

`vg_ecdsa_brainpoolp224r1_verify`: `VerifyHash.verifyHash` of the curve's verification,
then its cleanup (`Impl.Scrub.RISCV64.scrubAll`): the caller-saved registers
cleared but the 32 bits of its result, and the 80 bytes of stack its frames
use zeroed, so that it returns without secret residue. -/

namespace VG.Impl.Ecdsa.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed)

open VG.RISCV64

/-- `vg_ecdsa_brainpoolp224r1_verify` as emitted. -/
def verifyBrainpoolP224r1 : Prog isa :=
  framed (Impl.Scrub.RISCV64.scrubAll 32 80
    (Impl.Ecdsa.RISCV64.VerifyHash.verifyHash Spec.Ecdsa.BrainpoolP224r1.inst.curve.len false
      Impl.Ecdsa.RISCV64.verifyBrainpoolP224r1))

end VG.Impl.Ecdsa.RISCV64.Fn
