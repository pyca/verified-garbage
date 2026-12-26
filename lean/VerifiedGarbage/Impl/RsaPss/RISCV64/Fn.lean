module

public import VerifiedGarbage.Impl.RsaPss.RISCV64.Sign
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64.Args

/-!
# RSASSA-PSS on RISC-V, as emitted

Each function, over the hash functions `f` and `g` of its tables, is its
code, then its cleanup (`Impl.Scrub.RISCV64.scrubAll`): the caller-saved
registers cleared but the 32 bits of its result, and the stack its frames
use, so that it returns without secret residue. Both take arguments on the
stack, and run in a frame that holds their frame record and copies of
those arguments (`framedArgs`): signing's inside it, verification's inside
the cleanup, which zeroes the copies too, since one of its arguments on the
stack is a 32-bit word whose high half a copy would otherwise leave behind.
-/

@[expose] public section

namespace VG.Impl.RsaPss.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed framedArgs)

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)
open VG.Impl.RsaOaep.RISCV64 (Fns)

/-- `vg_rsa_pss_verify_precomputed`. -/
def verifyPrecomputed (f : MdFns) (g : Fns) : Prog isa :=
  scrubAll 32 416 (framedArgs 8 (VG.Impl.RsaPss.RISCV64.verifyPrecomputed f g))

/-- `vg_rsa_pss_sign_precomputed`. -/
def signPrecomputed (f : MdFns) (g : Fns) : Prog isa := framedArgs 18 <| scrubAll 32 3488 (Sign.signP f g)

end VG.Impl.RsaPss.RISCV64.Fn
