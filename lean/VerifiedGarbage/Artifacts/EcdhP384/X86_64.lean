module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Frame.X86_64.Dispatchers
public import VerifiedGarbage.Spec.Ecdh.P384
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvInterface
import VerifiedGarbage.Impl.Ecdh.P384.X86_64
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Verified
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Lit
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.VerifiedIfma
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.LitIfma
import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.LitErase
import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.X25519.X86_64.Adx.MulProd
import VerifiedGarbage.Proof.X25519.X86_64.Adx.SqrProd
import VerifiedGarbage.Proof.EcKey.PublicKey
import VerifiedGarbage.Proof.Ecdh.X86_64.Peer
import VerifiedGarbage.Proof.Ecdsa.Sign
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bytes
import VerifiedGarbage.Proof.Weierstrass.X86_64.CachedJacField
import VerifiedGarbage.Proof.Weierstrass.X86_64.CachedJacOps
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Weierstrass.X86_64.DoubleIn
import VerifiedGarbage.Proof.Weierstrass.X86_64.FprogJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacAdd
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacState
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJLoop
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacIter
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacBuild
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacEntry
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacStep
import VerifiedGarbage.Proof.P384.X86_64.Law
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Code
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDH over P-384 (SP 800-56A) on x86-64 -/

namespace VG.Artifacts.EcdhP384.X86_64

open VG.Proof.P384.X86_64 (hasLaw)

/-- The comb with 256-bit products, never chosen on the cores in `notWith`. -/
def ifma (notWith : List String) : Artifact X86_64.target :=
  Spec.Ecdh.P384.exchangeApi.artifact X86_64.target
    { suffix := "_ifma"
      notWith := notWith
      code := Impl.Ecdh.X86_64.Fn.exchangeP384Ifma
      verified := Proof.Ecdh.X86_64.P384.exchangeIfma_scrubbed hasLaw.law hasLaw.inv Proof.Weierstrass.X86_64.Inv52.invSoundsI hasLaw.prime hasLaw.killed
      spSafe := Proof.Ecdh.X86_64.P384.exchangeIfma_spSafe }

/-- Without IFMA, and without anything. -/
def rest : List (Artifact X86_64.target) := [
  Spec.Ecdh.P384.exchangeApi.artifact X86_64.target
    { suffix := "_avx2"
      code := Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx
      verified := Proof.Ecdh.X86_64.P384.NoAdx.exchangeAvx2_scrubbed hasLaw.law hasLaw.inv hasLaw.prime hasLaw.killed
      spSafe := Proof.Ecdh.X86_64.P384.NoAdx.exchangeAvx2_spSafe },
  Spec.Ecdh.P384.exchangeApi.artifact X86_64.target
    { code := Impl.Ecdh.X86_64.Fn.exchangeP384
      verified := Proof.Ecdh.X86_64.P384.exchange_scrubbed hasLaw.law hasLaw.inv hasLaw.prime
      spSafe := Proof.Ecdh.X86_64.P384.exchange_spSafe }]

/-- The comb whose doublings multiply in 512-bit vectors, for Zen 5, where the 256-bit comb is vetoed: on an
EPYC 9V45 a key exchange takes 30.5 µs with it against 33.7 µs. On Zen 4 and Intel's IFMA CPUs it is slower. -/
def zmm : Artifact X86_64.target :=
  Spec.Ecdh.P384.exchangeApi.artifact X86_64.target
    { suffix := "_ifma_zmm"
      code := Impl.Ecdh.X86_64.Fn.exchangeP384Zmm
      verified := Proof.Ecdh.X86_64.P384.exchangeZmm_scrubbed hasLaw.law hasLaw.inv Proof.Weierstrass.X86_64.Inv52.invSoundsI hasLaw.prime hasLaw.killed
      spSafe := Proof.Ecdh.X86_64.P384.exchangeZmm_spSafe }

/-- The implementations for Rust's dispatchers (`.rust`), or for Go's (`.go`), which never choose the
512-bit comb: Go cannot see the veto of the 256-bit one, and would run it on every other CPU, where it is slower. -/
public def artifactsFor (dispatchers : Impl.Frame.X86_64.Dispatchers) : List (Artifact X86_64.target) :=
  match dispatchers with
  | .rust => ifma ["zen5"] :: zmm :: rest
  | .go => ifma [] :: rest

spec_apis artifactsFor

/-- The implementations for Rust's dispatchers. -/
public def artifacts : List (Artifact X86_64.target) := artifactsFor .rust

spec_apis artifacts

end VG.Artifacts.EcdhP384.X86_64
