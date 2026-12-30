module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.Cached
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.CheckPrivate
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.Derive
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.Domain
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.Generation.Search
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.ParameterCandidate
public import VerifiedGarbage.Impl.Ffdh.PPC64LE.VettedValidation
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# Ffdh on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Ffdh/PPC64LE/Scrub.lean`): one that uses the stack calls the
shared cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes that stack
and every volatile register; one that uses none clears the registers it wrote
(`scrubAll`).
-/

@[expose] public section

namespace VG.Impl.Ffdh.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed framedArgs)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared)

/-- `vg_ffdh_check_public`, as emitted. -/
def checkPublic : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ffdh.PPC64LE.Domain.checkPublic))

/-- `vg_ffdh_exchange`, as emitted. -/
def exchange : Prog isa :=
  framedArgs 3 (scrubAllShared 32 96
    (Impl.Ffdh.PPC64LE.Domain.exchange))

/-- `vg_ffdh_derive_public`, as emitted. -/
def derivePublic : Prog isa :=
  framedArgs 1 (scrubAllShared 32 96
    (Impl.Ffdh.PPC64LE.Derive.derivePublic))

/-- `vg_ffdh_check_private`, as emitted. -/
def checkPrivate : Prog isa :=
  framedArgs 1 (scrubAllShared 32 96
    (Impl.Ffdh.PPC64LE.CheckPrivate.checkPrivate))

/-- `vg_ffdh_generate_key_precompute`, as emitted. -/
def precompute : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ffdh.PPC64LE.Cached.Precompute.code))

/-- `vg_ffdh_check_domain`, as emitted. -/
def checkDomain : Prog isa :=
  framed (scrubAllShared 32 96
    (Impl.Ffdh.PPC64LE.VettedValidation.code))

/-- `vg_ffdh_generate_key_search_cached`, as emitted: the search, calling
`vg_ffdh_generate_key_cached`, then the clearing of the 192 bytes of stack
its frames use. -/
def cachedKeySearch : Prog isa :=
  framedArgs 7 (scrubAllShared 32 224
    (Impl.Ffdh.PPC64LE.Cached.Search.code (.call "vg_ffdh_generate_key_cached" Impl.Ffdh.PPC64LE.Cached.Generate.code)))

/-- `vg_ffdh_generate_parameters<suffix>`, as emitted, with the Miller–Rabin
round `round` (`vg_miller_rabin_round<suffix>`): the search, calling
`vg_ffdh_parameter_candidate_sieved<suffix>`, then the clearing of the 336
bytes of stack its frames use, in a frame record that holds copies of its two
stack arguments (`framedArgs`). -/
def sievedParameterSearch (suffix : String) (round : Prog isa) : Prog isa :=
  framedArgs 2 (scrubAllShared 32 352
    (Impl.Ffdh.PPC64LE.Generation.Search.code (.call ("vg_ffdh_parameter_candidate_sieved" ++ suffix)
      (Impl.Ffdh.PPC64LE.ParameterCandidate.code ("vg_miller_rabin_round" ++ suffix) round))))

end VG.Impl.Ffdh.PPC64LE.Fn
