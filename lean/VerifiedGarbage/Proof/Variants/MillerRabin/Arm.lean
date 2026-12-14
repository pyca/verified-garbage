module

public import VerifiedGarbage.Proof.Variants.MillerRabin.Arm.Backend
public import VerifiedGarbage.Proof.Variants.RsaMont.Arm
public import VerifiedGarbage.Proof.Variants.RsaInverse.Arm

/-! # The implementations of `MillerRabin` on 32-bit ARM

And the pairs of one of them and an implementation of RSA's inverse that key
generation is emitted for (`withInverse`). -/

@[expose] public section

namespace VG.Proof.Variants.MillerRabin.Arm

/-- Every implementation, best first, one for each Montgomery product it
calls (`RsaMont.Arm.variants`): each function generic over them is emitted
with each (the registration files that import this), and its dispatcher
tries them in this order. -/
def variants : List Proof.MillerRabin.Arm.RoundImpl :=
  Proof.Variants.RsaMont.Arm.variants.map Proof.Variants.MillerRabin.Arm.Backend.variant

/-- The pairs of an implementation and one of RSA's inverse
(`RsaInverse.Arm.variants`) that key generation is emitted for, best first:
each implementation with the inverse of its suffix, or the baseline inverse
where there is none. -/
def withInverse : List (Proof.MillerRabin.Arm.RoundImpl × Proof.Variants.RsaInverse.Arm.Variant) :=
  variants.map fun v =>
    (v, (Proof.Variants.RsaInverse.Arm.variants.find? (·.suffix == v.suffix)).getD
      Proof.Variants.RsaInverse.Arm.base)

end VG.Proof.Variants.MillerRabin.Arm
