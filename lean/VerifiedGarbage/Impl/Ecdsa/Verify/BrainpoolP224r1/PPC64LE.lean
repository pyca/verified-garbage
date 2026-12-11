module

public import VerifiedGarbage.Impl.Ecdsa.Verify.PPC64LE
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.PPC64LEComb
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.WindowA

/-! # `vg_ecdsa_brainpoolp224r1_verify` on PPC64LE

`[u]G` by Hamburg's signed comb of brainpoolP224r1's public keys, from `u` in `XM`
(`Impl/Ecdsa/BrainpoolP224r1/PPC64LEComb.lean`), `[v]Q` by ECDH's four-bit windows
for any `a` (`Impl/Ecdsa/PPC64LE/WindowA.lean`, with `3 b` at `B3P`), and their sum
(`Cfg.pointsWith`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.PPC64LE

open VG.PPC64LE

/-- `[u]G + [v]Q` for brainpoolP224r1. -/
def pointsBrainpoolP224r1 : Prog isa :=
  Cfg.pointsWith Impl.Ecdsa.PPC64LE.brainpoolp224r1 Impl.Weierstrass.PPC64LE.mulGeneratorVBrainpoolP224r1
    (Impl.Ecdsa.PPC64LE.Cfg.winCall Impl.Ecdsa.PPC64LE.brainpoolp224r1 <| Impl.Ecdsa.PPC64LE.WindowA.Cfg.mul Impl.Ecdsa.PPC64LE.brainpoolp224r1 Impl.Ecdh.PPC64LE.PX
      Impl.Ecdh.PPC64LE.PY Impl.Ecdsa.PPC64LE.B3P)

/-- `vg_ecdsa_brainpoolp224r1_verify`. -/
def verifyBrainpoolP224r1 : Prog isa := Cfg.verifyWith Impl.Ecdsa.PPC64LE.brainpoolp224r1 pointsBrainpoolP224r1

end VG.Impl.Ecdsa.Verify.PPC64LE
