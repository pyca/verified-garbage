module

public import VerifiedGarbage.Proof.MlDsa.Contract

/-!
# ML-DSA: the contract of fused products and inverse transforms

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.

Internal fused arithmetic interfaces. Inputs may use signed, noncanonical
representatives up to 10q in size; outputs are canonical ordinary coefficients.
These specifications express composition of the existing field operations.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- Nonnegative representatives below `3 * q`, which x86-64's sums of products take. -/
def PositiveReduced (m : Mem) (p : Addr) : Prop :=
  ∀ i<n, (coeffAt m p i).toNat<3*q

/-- Interpret each stored 32-bit coefficient as a signed integer modulo q. -/
def signedPolyAt (m : Mem) (p : Addr) : Poly :=
  Vector.ofFn fun i => ofInt (coeffAt m p i.val).toInt

/-- Signed representatives at most `b * q` in size. -/
def SignedReduced (m : Mem) (p : Addr) (b : Int) : Prop :=
  ∀ i<n, -(b*q)≤(coeffAt m p i).toInt ∧ (coeffAt m p i).toInt≤b*q

/-- The bound of the forward transform, which leaves its output unreduced. -/
def LazyReduced (m : Mem) (p : Addr) : Prop := SignedReduced m p 10

/-- What the forward transform leaves: signed representatives, not canonical residues. -/
structure LazyPolyIs (m : Mem) (p : Addr) (f : Poly) : Prop where
  bound : LazyReduced m p
  value : signedPolyAt m p=f

/-- The bound of the first factor `j` of a row's products, whose other factors are all lazy: only
the first may be lazy too, so that the sum of eight products fits its reduction. -/
def rowBound (j : Nat) : Int := if j=0 then 10 else 1

/-- The first factors of a row's products, at `a`. -/
def RowReduced (count : Nat) (m : Mem) (a : Addr) : Prop :=
  ∀ j<count, SignedReduced m (a+BitVec.ofNat 64 (1024*j)) (rowBound j)

def multiplyInverseSig : Sig where
  params := [("out",.array true .u32 256),("a",.array false .u32 256),
    ("b",.array false .u32 256),("scratch",.array true .u64 128)]

/-- A matrix row's coefficientwise products accumulated in the NTT domain. -/
def dotNTT (f g : Nat → Poly) (count : Nat) : Poly :=
  ((List.range count).map fun j => multiplyNTT (f j) (g j)).foldl add zero

def dotInverseSig (count : Nat) : Sig where
  params := [("out",.array true .u32 256),("a",.array false .u32 (count*256)),
    ("b",.array false .u32 (count*256)),("scratch",.array true .u64 128)]

def dotInverseContract {M : ISA} (count : Nat) (A : Abi M) (stack : Nat := 0) : Contract M :=
  (dotInverseSig count).contract A
    (pre := fun _out a b _scratch m =>
      RowReduced count m a ∧ (∀ j<count, LazyReduced m (b+BitVec.ofNat 64 (1024*j))))
    (post := fun out a b _scratch m m' _ => PolyIs m' out
      (nttInv (dotNTT (fun j => signedPolyAt m (a+BitVec.ofNat 64 (1024*j)))
        (fun j => signedPolyAt m (b+BitVec.ofNat 64 (1024*j))) count)))
    (writeArgs := true) (stack := stack)

end VG.Proof.MlDsa
