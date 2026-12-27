module

public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
public import VerifiedGarbage.Proof.MlDsa.PolyBytes
public import VerifiedGarbage.Spec.Zeroize

/-!
# ML-DSA signing: the matrix it may leave in `scratch`, for every target

Signing may leave the matrix `Â` in its working space, which is public, being
a function of `ρ`: the bytes of its entries as stored (`aBytes`), if the
target's sampler, which stops after `B` bytes of each seed's stream, found
every entry (`AOkB`), and zeros if not.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Sign

open VG.Spec.MlDsa

/-- Each entry of `Â` has its 256 coefficients within `B` bytes of its stream. -/
def AOkB (B : Nat) (p : Params) (ρ : List Byte) : Prop :=
  ∀ e < p.k * p.ℓ, (rejNTTPoly B (aSeed ρ (e / p.ℓ) (e % p.ℓ))).isSome = true

instance (B : Nat) (p : Params) (ρ : List Byte) : Decidable (AOkB B p ρ) := by unfold AOkB; infer_instance

/-- The entries of `Â`, row by row, as stored, if a sampler that stops after
`B` bytes finds them all, and zeros if not. -/
def aBytes (B : Nat) (p : Params) (ρ : List Byte) : List Byte :=
  if AOkB B p ρ then VG.Proof.MlDsa.polysBytes (fun e => aF maxBounds.rejNTT ρ (e / p.ℓ) (e % p.ℓ)) (p.k * p.ℓ)
  else Spec.Zeroize.zeros (1024 * (p.k * p.ℓ))

theorem length_aBytes (B : Nat) (p : Params) (ρ : List Byte) : (aBytes B p ρ).length = 1024 * (p.k * p.ℓ) := by
  unfold aBytes; split
  · exact VG.Proof.MlDsa.length_polysBytes _ _
  · exact List.length_replicate

end VG.Proof.MlDsa.Sign

end
