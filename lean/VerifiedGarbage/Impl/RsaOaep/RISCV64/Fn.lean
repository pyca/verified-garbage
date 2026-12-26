module

public import VerifiedGarbage.Impl.RsaOaep.RISCV64.Decrypt
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64.Args

/-!
# RSAES-OAEP on RISC-V, as emitted

Each function, over the hash functions `f` of its tables, is its code, then
its cleanup (`Impl.Scrub.RISCV64.scrubAll`): the caller-saved registers cleared
but the 32 bits of its result, and the stack its frames use, so that it
returns without secret residue. Those with arguments on the stack run in a
frame that holds their frame record and copies of those arguments
(`framedArgs`).
-/

@[expose] public section

namespace VG.Impl.RsaOaep.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed framedArgs)

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)

/-- `vg_rsa_oaep_decrypt_precomputed`. -/
def decryptPrecomputed (f : Fns) : Prog isa := framedArgs 19 <| scrubAll 32 3488 (Dec.decryptP f)

/-- `vg_rsa_oaep_encrypt_precomputed`. -/
def encryptPrecomputed (f : Fns) : Prog isa := framedArgs 10 <| scrubAll 32 336 (encrypt f)

end VG.Impl.RsaOaep.RISCV64.Fn
