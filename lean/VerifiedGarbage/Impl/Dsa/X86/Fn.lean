module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Impl.Scrub.X86
public import VerifiedGarbage.Impl.Dsa.X86.CombKey
public import VerifiedGarbage.Impl.Dsa.X86.Generate
public import VerifiedGarbage.Impl.Dsa.X86.PrevalidatedSign
public import VerifiedGarbage.Impl.Dsa.X86.RandomSign
public import VerifiedGarbage.Impl.Dsa.X86.Prevalidated
public import VerifiedGarbage.Impl.Dsa.X86.Generation

/-! # DSA's functions on x86 (32-bit), as emitted

Each function, then its cleanup (`Impl.Scrub.X86.scrub rb`, or
`Impl.Scrub.X86.scrubAll rb W` for one with frames or calls: the `W` bytes of
stack below `esp` that it and its callees use zeroed), the registers a
callee may change cleared but the `rb` bits of the result, so that it
returns without secret residue. -/

@[expose] public section

namespace VG.Impl.Dsa.X86.Fn

open VG.X86

/-- `generateKey` without its frame record. -/
def generateKeyBody : Prog isa := Impl.Scrub.X86.scrubAll 32 232 Comb.generateKey

/-- `vg_dsa_generate_key`, as emitted. -/
def generateKey : Prog isa := Impl.Frame.X86.framedWiped 11 generateKeyBody

/-- `deriveKey` without its frame record. -/
def deriveKeyBody : Prog isa := Impl.Scrub.X86.scrubAll 32 108 Generate.deriveKey

/-- `vg_dsa_derive_key`, as emitted. -/
def deriveKey : Prog isa := Impl.Frame.X86.framedWiped 9 deriveKeyBody

/-- `validatePrivateKey` without its frame record. -/
def validatePrivateKeyBody : Prog isa := Impl.Scrub.X86.scrubAll 32 108 PrevalidatedSign.validate

/-- `vg_dsa_validate_private_key`, as emitted. -/
def validatePrivateKey : Prog isa := Impl.Frame.X86.framedWiped 6 validatePrivateKeyBody

/-- `randomSignPrevalidated` without its frame record. -/
def randomSignPrevalidatedBody : Prog isa :=
  Impl.Scrub.X86.scrubAll 32 236 (RandomSign.code "vg_dsa_sign_prevalidated" PrevalidatedSign.sign)

/-- `vg_dsa_sign_random_prevalidated`, calling the signer for a validated
private key, `vg_dsa_sign_prevalidated`, as emitted. -/
def randomSignPrevalidated : Prog isa := Impl.Frame.X86.framedWiped 13 randomSignPrevalidatedBody

/-- `validatePublicKey` without its frame record. -/
def validatePublicKeyBody : Prog isa := Impl.Scrub.X86.scrubAll 32 108 Prevalidated.validate

/-- `vg_dsa_validate_public_key`, as emitted. -/
def validatePublicKey : Prog isa := Impl.Frame.X86.framedWiped 6 validatePublicKeyBody

/-- `verifyPrevalidated` without its frame record. -/
def verifyPrevalidatedBody : Prog isa := Impl.Scrub.X86.scrubAll 32 112 Prevalidated.verify

/-- `vg_dsa_verify_prevalidated`, as emitted. -/
def verifyPrevalidated : Prog isa := Impl.Frame.X86.framedWiped 10 verifyPrevalidatedBody

/-- `vg_dsa_parameter_search_init`, which calls nothing and has no frame, as
emitted. -/
def parameterInit : Prog isa := Impl.Scrub.X86.scrub 32 Generation.init

/-- `parameterSearch` without its frame record. -/
def parameterSearchBody (name : String) (g1 g2 g3 : Generation.Geo) : Prog isa :=
  Impl.Scrub.X86.scrubAll 32 272 (Generation.code name g1 g2 g3)

/-- `vg_dsa_parameter_search`, with the geometries `g1` (1024/160), `g2`
(2048/256) and `g3` (3072/256), the last two by one body, `name`, as emitted. -/
def parameterSearch (name : String) (g1 g2 g3 : Generation.Geo) : Prog isa := Impl.Frame.X86.framedWiped 8 (parameterSearchBody name g1 g2 g3)

end VG.Impl.Dsa.X86.Fn
