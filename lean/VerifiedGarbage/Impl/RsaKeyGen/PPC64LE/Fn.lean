module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.RsaKeyGen.PPC64LE.KeyInit
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.RsaKeyGen.PPC64LE.Candidate
public import VerifiedGarbage.Impl.RsaKeyGen.PPC64LE.Generate
public import VerifiedGarbage.Impl.RsaKeyGen.PPC64LE.Key
public import VerifiedGarbage.Impl.RsaKeyGen.PPC64LE.Search
public import VerifiedGarbage.Impl.RsaKeyGen.PPC64LE.Trial

/-!
# RsaKeyGen on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/RsaKeyGen/PPC64LE/Scrub.lean`): one that uses the stack calls
the shared cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes that
stack and every volatile register; one that uses none clears the registers it
wrote (`scrubAll`).
-/

@[expose] public section

namespace VG.Impl.RsaKeyGen.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared)
open VG.Impl.Frame.PPC64LE (framed)

/-- `vg_rsa_generate_init`, as emitted. -/
def keyInit : Prog isa :=
  scrubAll 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.RsaKeyGen.PPC64LE.KeyInit.init)

/-- `vg_rsa_generate_search<suffix>`, as emitted, with the Miller–Rabin round
`round` (`vg_miller_rabin_round<suffix>`): the controller, calling the prime
search `vg_rsa_prime_search<suffix>` (which calls the candidate test
`vg_rsa_keygen_candidate<suffix>`) and the key `vg_rsa_keygen_key`, then the
clearing of the 1088 bytes of stack its frames use. -/
def keySearch (suffix : String) (round : Prog isa) : Prog isa :=
  framed (scrubAllShared 32 1120
    (Impl.RsaKeyGen.PPC64LE.Generate.code
      (.call ("vg_rsa_prime_search" ++ suffix)
        (Impl.RsaKeyGen.PPC64LE.Search.code (.call ("vg_rsa_keygen_candidate" ++ suffix)
          (Impl.RsaKeyGen.PPC64LE.Candidate.code
            (Impl.RsaKeyGen.PPC64LE.Trial.trial Impl.RsaKeyGen.PPC64LE.Candidate.hTrial)
            ("vg_miller_rabin_round" ++ suffix) round))))
      (.call "vg_rsa_keygen_key" Impl.RsaKeyGen.PPC64LE.Key.code)))

end VG.Impl.RsaKeyGen.PPC64LE.Fn
