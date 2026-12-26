module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Derive
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Generate
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Generation
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Params
public import VerifiedGarbage.Impl.Dsa.PPC64LE.ProbablePrime
public import VerifiedGarbage.Impl.Dsa.PPC64LE.Prevalidated
public import VerifiedGarbage.Impl.Dsa.PPC64LE.PrevalidatedSign
public import VerifiedGarbage.Impl.Dsa.PPC64LE.RandomSign
public import VerifiedGarbage.Impl.Scrub.PPC64LE

/-!
# Dsa on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAll`): the
result's bits, the bytes of stack its frames use, which the cleanup zeroes
(none for a function that wipes its own frame before it releases it), and the
volatile registers it writes, which the cleanup clears, so that it returns
without secret residue (`Proof/Dsa/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Dsa.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed framedArgs)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll)

/-- `vg_dsa_derive_key`, as emitted. -/
def deriveKey : Prog isa :=
  framedArgs 1 (scrubAll 32 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (Impl.Dsa.PPC64LE.Derive.derive))

/-- `vg_dsa_sign_random_prevalidated`, as emitted. -/
def randomSignPrevalidated : Prog isa :=
  framedArgs 5 (scrubAll 32 304 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (Impl.Dsa.PPC64LE.RandomSign.code))

/-- `vg_dsa_generate_key`, as emitted. -/
def generateKey : Prog isa :=
  framedArgs 3 (scrubAll 32 304 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (Impl.Dsa.PPC64LE.Generate.code))

/-- `vg_dsa_validate_public_key`, as emitted. -/
def validatePublicKey : Prog isa :=
  framed (scrubAll 32 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (Impl.Dsa.PPC64LE.Prevalidated.validate))

/-- `vg_dsa_validate_private_key`, as emitted. -/
def validatePrivateKey : Prog isa :=
  framed (scrubAll 32 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (Impl.Dsa.PPC64LE.PrevalidatedSign.validate))

/-- `vg_dsa_verify_prevalidated`, as emitted. -/
def verifyPrevalidated : Prog isa :=
  framedArgs 2 (scrubAll 32 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], true, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10], []⟩
    (Impl.Dsa.PPC64LE.Prevalidated.verify))

/-- `vg_dsa_probable_prime_{L}<suffix>` for `p_len` octets, with the
Miller-Rabin round `round` (`vg_miller_rabin_round<suffix>`): its name. -/
def primeName (pLen : Nat) (suffix : String) : String :=
  s!"vg_dsa_probable_prime_{(Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * pLen)).bits}" ++ suffix

/-- Its code: the parameters of its width, and a call of the test of every
width, `vg_dsa_probable_prime<suffix>`. -/
def primeCode (pLen : Nat) (suffix : String) (round : Prog isa) : Prog isa :=
  Impl.Dsa.PPC64LE.ProbablePrime.code (8 * pLen) ("vg_dsa_probable_prime" ++ suffix)
    ("vg_miller_rabin_round" ++ suffix) round

/-- The search's geometry for a subgroup of `qLen` octets, hashing with `G`,
testing q with `vg_dsa_probable_prime_{8 qLen}<suffix>` and p by `pCall`,
checking with `vg_dsa_check_parameters`. -/
def searchGeo (qLen : Nat) (G : Impl.Dsa.PPC64LE.Generation.Hash) (suffix : String) (round : Prog isa)
    (pCall : Prog isa) : Impl.Dsa.PPC64LE.Generation.Geo where
  qLen := qLen
  G := G
  qName := primeName qLen suffix
  qCode := primeCode qLen suffix round
  pCall := pCall
  checkName := "vg_dsa_check_parameters"
  checkCode := Impl.Dsa.PPC64LE.Params.checkParameters

/-- `vg_dsa_parameter_search<suffix>`, as emitted, with the Miller-Rabin
round `round`: the search for (1024, 160) parameters, and for (2048, 256)
and (3072, 256) ones, whose p it tests by the probable-prime test of its
width, then the clearing of the 176 bytes of stack its frames use. -/
def parameterSearch (suffix : String) (round : Prog isa) : Prog isa :=
  framed (scrubAll 32 176 .all
    (Impl.Dsa.PPC64LE.Generation.code
      (searchGeo 20 Impl.Dsa.PPC64LE.Generation.sha1 suffix round
        (.call (primeName 128 suffix) (primeCode 128 suffix round)))
      (searchGeo 32 Impl.Dsa.PPC64LE.Generation.sha256 suffix round
        (Impl.Dsa.PPC64LE.Generation.pCall2 256 (primeName 256 suffix) (primeCode 256 suffix round)
          (primeName 384 suffix) (primeCode 384 suffix round)))))

end VG.Impl.Dsa.PPC64LE.Fn
