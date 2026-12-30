module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP256r1.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP320r1.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP384r1.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP512r1.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.P192.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.P224.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.P256.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.P384.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.P521.PPC64LE
public import VerifiedGarbage.Impl.Ecdh.Secp256k1.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# Ecdh on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Ecdh/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.Ecdh.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `Spec.Ecdh.P192.exchangeApi`'s function, as emitted. -/
def p192Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeP192))

/-- `Spec.Ecdh.P224.exchangeApi`'s function, as emitted. -/
def p224Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeP224))

/-- `Spec.Ecdh.P256.exchangeApi`'s function, as emitted. -/
def p256Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeP256))

/-- `Spec.Ecdh.P384.exchangeApi`'s function, as emitted. -/
def p384Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeP384))

/-- `Spec.Ecdh.P521.exchangeApi`'s function, as emitted. -/
def p521Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeP521))

/-- `Spec.Ecdh.Secp256k1.exchangeApi`'s function, as emitted. -/
def secp256k1Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeSecp256k1))

/-- `Spec.Ecdh.BrainpoolP224r1.exchangeApi`'s function, as emitted. -/
def brainpoolp224r1Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeBrainpoolP224r1))

/-- `Spec.Ecdh.BrainpoolP256r1.exchangeApi`'s function, as emitted. -/
def brainpoolp256r1Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeBrainpoolP256r1))

/-- `Spec.Ecdh.BrainpoolP320r1.exchangeApi`'s function, as emitted. -/
def brainpoolp320r1Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeBrainpoolP320r1))

/-- `Spec.Ecdh.BrainpoolP384r1.exchangeApi`'s function, as emitted. -/
def brainpoolp384r1Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeBrainpoolP384r1))

/-- `Spec.Ecdh.BrainpoolP512r1.exchangeApi`'s function, as emitted. -/
def brainpoolp512r1Exchange : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ecdh.PPC64LE.exchangeBrainpoolP512r1))

end VG.Impl.Ecdh.PPC64LE.Fn
