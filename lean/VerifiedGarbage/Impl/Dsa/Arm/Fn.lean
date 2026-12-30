module

public import VerifiedGarbage.Impl.Dsa.Arm.Generate
public import VerifiedGarbage.Impl.Dsa.Arm.GenerateKey
public import VerifiedGarbage.Impl.Dsa.Arm.Generation
public import VerifiedGarbage.Impl.Dsa.Arm.Pow
public import VerifiedGarbage.Impl.Dsa.Arm.Prevalidated
public import VerifiedGarbage.Impl.Dsa.Arm.PrevalidatedSign
public import VerifiedGarbage.Impl.Dsa.Arm.ProbablePrime
public import VerifiedGarbage.Impl.Dsa.Arm.RandomSign
public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.ICall.ArmFrame
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# DSA's functions on ARMv7, as emitted

Each function is its code, with either multiplication (`umaal`), then its
cleanup (`Impl/Scrub/Arm.lean`): the registers a callee may change set to
constants, but the 32 bits of its result. The verification and the
initialization of the parameter search have no
frames (`scrub`); the others first zero the stack they use (`scrubAll`).

But for the verification, a function is the same code with either
multiplication (`Impl.Arm.shared`): it calls the arithmetic that differs, `powFns` and
that which only it calls, by its addresses in a frame. In all of them the addresses of `powFns` are 184 bytes above the
stack pointer where an exponentiation runs (a function with frames of its own around those puts them as much lower),
so that the exponentiations, and the checks that call them, are the same code in all.

The parameter search calls the Miller–Rabin round of a variant (its
`suffix` and `round` code) through the probable-prime test: `geo` is its
geometry for each modulus width.
Each exported function that makes a call runs in a frame that holds its frame
record and copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.Dsa.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- The functions that exponentiations modulo `p` call, which differ between the multiplications: the Montgomery
context, the table of powers and the windows of the exponent, for each width of `p`. -/
def powFns (umaal : Bool) : List String := [
  Context.name umaal 16, Context.name umaal 32, Context.name umaal 48,
  Pow.nameP umaal 16, Pow.nameP umaal 32, Pow.nameP umaal 48,
  Mont.Arm.Dynamic.windowsName umaal 16, Mont.Arm.Dynamic.windowsName umaal 32, Mont.Arm.Dynamic.windowsName umaal 48]

/-- `powFns`, and the products and exponentiations modulo `q` that signing calls. The verification calls those
exponentiations with either multiplication, so there are two of each in any case. -/
def signFns (umaal : Bool) : List String := powFns umaal ++ [
  Arith.mulName umaal 3, Arith.mulName umaal 4, Pow.name umaal 3 5, Pow.name umaal 4 7, Pow.name umaal 4 8]

/-- `vg_dsa_validate_private_key`. -/
def validatePrivateKey (umaal : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 2 (scrubAll 32 (0 + 224)
    (Impl.Arm.shared 224 2 (powFns umaal) "vg_dsa_validate_private_key_core" (PrevalidatedSign.validate umaal) 184))

/-- `vg_dsa_derive_key`. -/
def deriveKey (umaal : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 5 (scrubAll 32 (0 + 224)
    (Impl.Arm.shared 224 5 (powFns umaal) "vg_dsa_derive_key_core" (Generate.deriveKey umaal) 184))

/-- `vg_dsa_validate_public_key`. -/
def validatePublicKey (umaal : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 2 (scrubAll 32 (0 + 224)
    (Impl.Arm.shared 224 2 (powFns umaal) "vg_dsa_validate_public_key_core" (Prevalidated.validate umaal) 184))

/-- `vg_dsa_verify_prevalidated`. -/
def verifyPrevalidated (umaal : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 6 (scrub 32 (Prevalidated.verify umaal))

/-- `vg_dsa_parameter_init`. -/
def parameterInit : Prog isa := scrub 32 Generation.init

/-- `vg_dsa_random_sign_prevalidated`, calling its signer as the internal
function `PrevalidatedSign.signerName umaal`. -/
def randomSignPrevalidated (umaal : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 9 (scrubAll 32 (144 + 104)
    (Impl.Arm.shared 104 9 (signFns umaal) "vg_dsa_sign_random_prevalidated_core"
      (RandomSign.code (PrevalidatedSign.signerName umaal) (PrevalidatedSign.sign umaal)) 40))

/-- `vg_dsa_generate_key`, calling the check of the parameters and the
derivation as the internal functions `Generate.checkName umaal` and
`Generate.deriveName umaal`. -/
def generateKey (umaal : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 7 (scrubAll 32 (144 + 80)
    (Impl.Arm.shared 80 7 (powFns umaal) "vg_dsa_generate_key_core"
      (GenerateKey.code (Generate.checkName umaal) (Generate.deriveName umaal) (Generate.checkParameters umaal)
        (Generate.deriveChecked umaal)) 40))

/-- The geometry of the parameter search for `(pLen, qLen)`, hashing with
`G`, testing with the probable-prime function over the Miller–Rabin round
`round` of the variant `suffix` and the Montgomery product `op`, and
exponentiating with `vg_dsa_pow_{pLen/8}_{e}`. -/
@[reducible] def geo (umaal : Bool) (pLen qLen : Nat) (G : Generation.Hash) (suffix : String)
    (round : Prog isa) (op : Nat → Nat → Nat → Prog isa) (dbl : Prog isa) : Generation.Geo where
  pLen := pLen
  qLen := qLen
  e := (8 * pLen - 8 * qLen) / 32 + 1
  G := G
  qName := "vg_dsa_probable_prime" ++ suffix
  qCode := ProbablePrime.code ("vg_miller_rabin_round" ++ suffix) round op dbl
  pName := "vg_dsa_probable_prime" ++ suffix
  pCode := ProbablePrime.code ("vg_miller_rabin_round" ++ suffix) round op dbl
  powName := Pow.name umaal (pLen / 8) ((8 * pLen - 8 * qLen) / 32 + 1)
  powCode := Pow.body umaal (pLen / 8) ((8 * pLen - 8 * qLen) / 32 + 1)
  powMod := Mont.Arm.Dynamic.modS (pLen / 8)
  powBase := Mont.Arm.Dynamic.baseS (pLen / 8)
  powExp := Mont.Arm.Dynamic.expS (pLen / 8)
  powRes := Mont.Arm.Dynamic.resS (pLen / 8)
  checkName := Generate.checkName umaal
  checkCode := Generate.checkParameters umaal

/-- The parameter search's code, for the three modulus widths, over the
Miller–Rabin round `round` of the variant `suffix`, the product `op` and the
doubling `dbl`. -/
def search (umaal : Bool) (suffix : String) (round : Prog isa) (op : Nat → Nat → Nat → Prog isa) (dbl : Prog isa) :
    Prog isa :=
  Generation.code (geo umaal 128 20 Generation.sha1 suffix round op dbl)
    (geo umaal 256 32 Generation.sha256 suffix round op dbl) (geo umaal 384 32 Generation.sha256 suffix round op dbl)

/-- `vg_dsa_parameter_search`, its working space in a frame that is then
zeroed; `fns` are the functions of the probable-prime test that it calls by their addresses. -/
def parameterSearch (fns : List String) (umaal : Bool) (suffix : String) (round : Prog isa)
    (op : Nat → Nat → Nat → Prog isa) (dbl : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 4 (scrubAll 32 (352 + 80)
    (Impl.Arm.shared 80 4 (powFns umaal ++ fns) "vg_dsa_parameter_search_core" (search umaal suffix round op dbl) 24))

end VG.Impl.Dsa.Arm.Fn
