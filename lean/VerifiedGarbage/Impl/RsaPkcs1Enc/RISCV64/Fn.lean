module

public import VerifiedGarbage.Impl.RsaPkcs1Enc.RISCV64.Random
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64.Args

/-!
# RSAES-PKCS1-v1_5 on RISC-V, as emitted

Each function is its code, then its cleanup (`Impl.Scrub.RISCV64.scrubAll`):
the caller-saved registers cleared but the 32 bits of its result, and the
stack its frames use, so that it returns without secret residue, in a frame
that holds its frame record and copies of its arguments on the stack
(`framedArgs`).
-/

@[expose] public section

namespace VG.Impl.RsaPkcs1Enc.RISCV64.Fn

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)

/-- `vg_rsa_pkcs1_encrypt_random`. -/
def encryptRandom : Prog isa := VG.Impl.Frame.RISCV64.framedArgs 7 <| scrubAll 32 4304 Random.code

end VG.Impl.RsaPkcs1Enc.RISCV64.Fn
