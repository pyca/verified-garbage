module

public import VerifiedGarbage.Impl.Ecdh.PPC64LE
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.PPC64LE
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.WindowA

/-! # ECDH over secp256k1 on PPC64LE: four-word field elements and scalars, `[d]P` by windows -/

@[expose] public section

namespace VG.Impl.Ecdh.PPC64LE

open VG.PPC64LE

/-- `vg_ecdh_secp256k1`: `[d]P` by the four-bit windows for any `a` that its
verification calls (`vg_secp256k1_windows`), with `3 b R mod p` at `B3P`. -/
def exchangeSecp256k1 : Prog isa :=
  Cfg.exchangeWith Impl.Ecdsa.PPC64LE.secp256k1 (Impl.Ecdsa.PPC64LE.Cfg.winCall Impl.Ecdsa.PPC64LE.secp256k1 <| Impl.Ecdsa.PPC64LE.WindowA.Cfg.mul Impl.Ecdsa.PPC64LE.secp256k1 PX PY Impl.Ecdsa.PPC64LE.B3P)

end VG.Impl.Ecdh.PPC64LE
