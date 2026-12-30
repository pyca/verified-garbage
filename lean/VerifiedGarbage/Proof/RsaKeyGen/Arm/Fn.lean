module

public import VerifiedGarbage.Impl.RsaKeyGen.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.SlotFrame
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubOut
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubTab
public import VerifiedGarbage.Proof.Rsa.Local
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Generate.Verified
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.KeyInit
public import VerifiedGarbage.Proof.RsaKeyGen.KeySearchPublic
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# RSA key generation on ARMv7, as emitted

`Impl.RsaKeyGen.Arm.Fn` has each function with its cleanup; `Fn` below has
the theorem of each: it meets its contract in constant time and returns
without secret residue (`VerifiedScrubbed`), which is what its registration
binds.

`vg_rsa_generate_init` has no frame (`Arm.Scrub.verifiedScrubbed`,
`Code.noFrames` by `lit_decide`). `vg_rsa_generate` calls its one body from a
frame that holds the addresses of the arithmetic, and zeroes that and the 304
bytes of stack the body uses (`Arm.Rec.framedShared`), for any
implementation of the Miller–Rabin round: what the cleanup needs of its code
(`CodeOk`) is proven once by `code_okT` (`Proof/Rsa/Arm/ScrubTab.lean`), for
code whose round is a variable, from what each round states of its own code
(`RoundImpl.stack`, `RoundImpl.icallFree`) and of the product it calls
(`MontBackend.mulOk`).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Scrub

open VG.Arm VG.Arm.Scrub VG.Proof.Rsa.Arm.Scrub

/-! ## What the cleanup needs of the code -/

theorem generateInit_side : VG.Arm.Scrub.scrubSide Impl.RsaKeyGen.Arm.KeyInit.init = true := by lit_decide

/-- Key generation's code, for any round, the code of each call by its name. -/
theorem generate_okT {N₁ N₂ N₃ N₄ N₅ N₆ : String} {R Mm Md : Prog isa} {um : Bool} (h : CodeOk R 104)
    (hm : CodeOk Mm 40) (hd : CodeOk Md 40) :
    CodeOkT (Impl.RsaKeyGen.Arm.Generate.code
      (.call N₁ (Impl.RsaKeyGen.Arm.Search.code
        (.call N₂ (Impl.RsaKeyGen.Arm.Candidate.code N₃ R (Impl.Bignum.Arm.MontCall.op N₄ Mm)
          (Impl.Bignum.Arm.MontCall.op N₅ Md 4 7 4) um))))
      (.call N₆ (Impl.RsaKeyGen.Arm.Key.code um))) 304 [] := by
  code_okT

end VG.Proof.RsaKeyGen.Arm.Scrub

namespace VG.Proof.RsaKeyGen.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec VG.Proof.Rsa.Arm.Scrub VG.Proof.RsaKeyGen.Arm.Scrub
open VG.Proof.MillerRabin.Arm (RoundImpl)

/-- `vg_rsa_generate_init`. -/
theorem generateInit_asked :
    VerifiedScrubbed target Impl.RsaKeyGen.Arm.Fn.generateInit (Proof.RsaKeyGen.keyInitAskedContract abi) 32 :=
  verifiedScrubbed (api := Proof.RsaKeyGen.keyInitAskedApi)
    { code := Impl.RsaKeyGen.Arm.KeyInit.init, verified := Proof.RsaKeyGen.Arm.KeyInit.init_verified }
    generateInit_side

theorem generateInit :
    VerifiedScrubbed target Impl.RsaKeyGen.Arm.Fn.generateInit
      (Spec.RsaKeyGen.keyInitContract abi) 32 :=
  Proof.RsaKeyGen.keyInit_imp generateInit_asked id

theorem generateInit_public :
    Spec.RsaKeyGen.keyInitOut.Of abi Impl.RsaKeyGen.Arm.Fn.generateInit
      (Spec.RsaKeyGen.keyInitContract abi) :=
  Proof.RsaKeyGen.keyInit_public generateInit_asked

open VG.Impl.RsaKeyGen.Arm.Candidate (trialConsts)

/-- The functions that key generation calls by their addresses: those of the round `v`, and `inverse`. The round is
last, since it calls the product. -/
def generateFns (v : RoundImpl) (um : Bool) : List String :=
  [v.mont.name, v.mont.dblName, Impl.Rsa.Arm.Keys.inverseName um, v.name]

/-- The code of `vg_rsa_generate`, calling the prime search over the round `v`, and the key, both calling
`inverse`'s `umaal` variant where `um`. -/
abbrev generateCode [Proof.Rsa.Arm.Keys.InvLaw] (v : RoundImpl) (um : Bool) : Prog isa :=
  Impl.RsaKeyGen.Arm.Fn.generate (generateFns v um)
    (.call ("vg_rsa_prime_search" ++ v.suffix) (Proof.RsaKeyGen.Arm.Search.searchCode v um))
    (.call (Impl.RsaKeyGen.Arm.Key.name um) (Impl.RsaKeyGen.Arm.Key.code um))

/-- `vg_rsa_generate`, calling the prime search over the round `v`, and the key, both calling
`inverse`'s `umaal` variant where `um`. -/
theorem generate_asked [Proof.Rsa.Arm.Keys.InvLaw] (v : RoundImpl) (um : Bool) :
    VerifiedScrubbed target (generateCode v um)
      (Proof.RsaKeyGen.keySearchAskedContract ((abi.withConsts trialConsts).withFns (generateFns v um)) (304 + 40 + 24))
      32 :=
  framedShared (Proof.Rsa.keySearchAsked_local _)
    (Verified.withFns _ _ (Proof.RsaKeyGen.Arm.Generate.gen_verified v um))
    (generate_okT ⟨v.stack, v.icallFree⟩ v.mont.mulOk v.mont.dblOk).toOk
    (sat_grow (.fns (.consts _) _) Proof.RsaKeyGen.Arm.Generate.gen_sat) (FrameAbi.fns' (FrameAbi.consts _ _ (by decide)) _ _)

theorem generate [Proof.Rsa.Arm.Keys.InvLaw] (v : RoundImpl) (um : Bool) :
    VerifiedScrubbed target (generateCode v um)
      (Spec.RsaKeyGen.keySearchContract ((abi.withConsts trialConsts).withFns (generateFns v um)) (304 + 40 + 24)) 32 :=
  keySearch_imp (generate_asked v um) id

theorem generate_public [Proof.Rsa.Arm.Keys.InvLaw] (v : RoundImpl) (um : Bool) :
    Spec.RsaKeyGen.keySearchOut.Of abi (generateCode v um)
      (Spec.RsaKeyGen.keySearchContract ((abi.withConsts trialConsts).withFns (generateFns v um)) (304 + 40 + 24)) :=
  keySearch_public (generate_asked v um)

end VG.Proof.RsaKeyGen.Arm.Fn
