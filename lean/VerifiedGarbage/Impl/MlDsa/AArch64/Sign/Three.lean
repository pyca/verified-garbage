module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MaskThree
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Optimized
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.CachedLoop

/-!
# ML-DSA signing on AArch64: three SHAKE256 states at a time

For cores that permute a third Keccak state in general registers in the time
two take in vector registers (`Callee.threeStates`), every permutation of an
attempt's masks and of the first 680 bytes of its commitment hash is one of
three (`MaskThree`):

* The masks are expanded three at a time. The third state absorbs the padded
  seed and then zeros, which leaves each squeezed block as it is.
* The commitment hash's first five blocks are absorbed along with the next
  attempt's first two masks, which are needed only if this attempt is rejected.

So an attempt starts with up to two masks' bytes already squeezed (`carried`,
at `oR4`): ℓ mod 3 of them, so that the others are in groups of three. The
first attempt's are squeezed before the loop.

The message of the third state is at `oMG`, 64 bytes before `w₁` (`oW1`), so
that `μ`, once copied there, and `w₁` are the commitment hash's message.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign.Three
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.Optimized.MaskThree (zeroMessage padSeed)

/-- The message of the third state. -/
def oMG : Nat := 1984

/-- The masks an attempt takes from the previous one. -/
abbrev carried (p : Params) : Nat := p.ℓ % 3

/-- Five blocks of the two seeds at `oMP` and of the message. -/
def permute (P : Prims) (p : Params) : Prog isa :=
  callAt (VG.Impl.MlDsa.AArch64.Optimized.MaskThree.name true) (VG.Impl.MlDsa.AArch64.Optimized.MaskThree.code true P.frames)
    [(.x0,.ptr (sc oMP)),(.x1,.ptr (sc oMG)),(.x2,.ptr (sc (oR4 p))),(.x3,.ptr (sc oPS)),(.x4,.imm 5)]

/-- Mask `r` from the bytes of stream `j`. -/
def unpack (P : Prims) (p : Params) (j r : Nat) : Prog isa :=
  .seq (bitUnpackAt P (sc (oR4 p+680*j)) (zLen p) (p.γ₁-1) p.γ₁ (yP p r)) (Optimized.maskFinish p r)

/-- The padded seed of mask `r`, a whole block, and zeros: absorbing a block of
zeros only permutes the state, so the third state squeezes the mask. -/
def thirdSeed (r : Nat) : Prog isa :=
  .seq (.block (zeroMessage oMG)) (.seq (maskSeedAt oMG r) (.block (padSeed oMG)))

/-- The seeds of masks `r` and `r+1`. -/
def seeds (r : Nat) : Prog isa := .seq (maskSeedAt oMP r) (maskSeedAt (oMP+66) (r+1))

/-- Masks `r` to `r+2`. -/
def triple (P : Prims) (p : Params) (r : Nat) : Prog isa :=
  .seq (seeds r) (.seq (thirdSeed (r+2)) (.seq (permute P p) (seqR (fun j => unpack P p j (r+j)) 0 3)))

/-- The masks of an attempt: those carried over, then the others in threes. -/
def masks (P : Prims) (p : Params) : Prog isa :=
  .seq (seqR (fun j => unpack P p j j) 0 (carried p))
    (seqR (fun g => triple P p (carried p+3*g)) 0 (p.ℓ/3))

/-- The commitment, from the state that has absorbed the first 680 bytes of its message. -/
def rest (c : VG.Impl.Sha3.AArch64.Callee) (p : Params) : Prog isa :=
  Impl.MlKem.AArch64.hashFromWith c .x26 (oPS+400) 200 136 0x1f [⟨.x26,oW1+616,p.k*w1Len p-616⟩] [⟨.x26,oCT,cLen p⟩]

/-- `μ`, to the 64 bytes before `w₁`. -/
def muCopy : Prog isa :=
  .seq (.block (lea .x10 .x26 oMG ++ Impl.MlKem.AArch64.copy32 .x27 0 .x10 0))
    (.block (lea .x10 .x26 (oMG+32) ++ Impl.MlKem.AArch64.copy32 .x27 32 .x10 0))

/-- The commitment hash, and the bytes of the next attempt's first two masks. -/
def hash (c : VG.Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  .seq muCopy (.seq (seeds p.ℓ) (.seq (permute P p) (rest c p)))

/-- The masks, `w₁` and the commitment hash of an attempt. -/
def commit (c : VG.Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) : Prog isa :=
  .seq (masks P p) (.seq (seqR (Optimized.rowW p) 0 p.k)
    (.seq (seqR (w1R P p) 0 p.k) (hash c P p)))

/-- The attempts, after the first one's first masks. -/
def signLoop (c : VG.Impl.Sha3.AArch64.Callee) (P : Prims) (p : Params) (checks : Prog isa) : Prog isa :=
  .seq (.block (setQ (sc oKAP) 0++setQ (sc oCNT) 814))
    (.seq (.seq (seeds 0) (permute P p)) (.loop (Cached.iter (commit c P p) P p checks) (.nonzero .x .x9)))

end VG.Impl.MlDsa.AArch64.Sign.Three
