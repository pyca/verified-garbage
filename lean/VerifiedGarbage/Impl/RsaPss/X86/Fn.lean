module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Impl.RsaPss.X86.Table
public import VerifiedGarbage.Impl.Scrub.X86

/-! # RSASSA-PSS's functions on x86 (32-bit), as emitted

Each function, then its cleanup (`Impl.Scrub.X86.scrub rb`, or
`Impl.Scrub.X86.scrubAll rb W` for one with frames or calls: the `W` bytes of
stack below `esp` that it and its callees use zeroed), the registers a
callee may change cleared but the `rb` bits of the result, so that it
returns without secret residue. -/

@[expose] public section

namespace VG.Impl.RsaPss.X86.Fn

open VG.X86

/-- `verifyPrecomputed` without its frame record. -/
def verifyPrecomputedBody (f : Impl.RsaPss.X86.MdFns) (g : Impl.RsaOaep.X86.Fns) (pubN : String) (pubC : Prog isa) : Prog isa :=
  Impl.Scrub.X86.scrubAll 32 260 (Impl.RsaPss.X86.verifyPrecomputed f g pubN pubC)

/-- `vg_rsa_pss_verify_precomputed`, with the hash functions `f` and MGF1's
`g` of its tables and calling the public-key operation `pubC` by its name
`pubN`, as emitted. -/
def verifyPrecomputed (f : Impl.RsaPss.X86.MdFns) (g : Impl.RsaOaep.X86.Fns) (pubN : String) (pubC : Prog isa) : Prog isa := Impl.Frame.X86.framedWiped 16 (verifyPrecomputedBody f g pubN pubC)

/-- `signPrecomputed` without its frame record. -/
def signPrecomputedBody (f : Impl.RsaPss.X86.MdFns) (g : Impl.RsaOaep.X86.Fns) (privN : String) (priv : Prog isa) : Prog isa :=
  Impl.Scrub.X86.scrubAll 32 3608 (Impl.RsaPss.X86.sign f g privN priv Impl.RsaPss.X86.privArgsP)

/-- `vg_rsa_pss_sign_precomputed`, with the hash functions `f` and MGF1's
`g` of its tables and calling the private-key operation `priv` by its name
`privN`, as emitted. -/
def signPrecomputed (f : Impl.RsaPss.X86.MdFns) (g : Impl.RsaOaep.X86.Fns) (privN : String) (priv : Prog isa) : Prog isa := Impl.Frame.X86.framedWiped 26 (signPrecomputedBody f g privN priv)

end VG.Impl.RsaPss.X86.Fn
