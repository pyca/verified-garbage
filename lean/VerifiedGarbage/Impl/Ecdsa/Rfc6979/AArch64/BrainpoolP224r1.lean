module

public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.AArch64.Fn
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.AArch64.Comb

/-! # Deterministic ECDSA (RFC 6979) over brainpoolP224r1 on AArch64: the function as emitted -/

@[expose] public section

namespace VG.Impl.Ecdsa.Rfc6979.AArch64.Fn

open VG VG.AArch64
open VG.Impl.Pbkdf2.Md.AArch64 (Hash)

/-- `vg_ecdsa_brainpoolp224r1_sign`, with the tables of `hs`. -/
def brainpoolp224r1 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.BrainpoolP224r1.combCfg false 0 128
    "vg_ecdsa_brainpoolp224r1_sign_k" Impl.Ecdsa.AArch64.BrainpoolP224r1.signComb hs

end VG.Impl.Ecdsa.Rfc6979.AArch64.Fn
