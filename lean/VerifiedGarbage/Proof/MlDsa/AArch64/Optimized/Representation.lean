module
public import VerifiedGarbage.Proof.MlDsa.FusedInverseContract
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.Arith.Zq
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp


/-! Internal storage relations for lazy arithmetic. The canonical public
`Reduced` and `PolyIs` predicates retain their original meanings. -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.MlDsa

/-- Signed representatives, with explicit inclusive integer bounds.
`polyAt` cannot express this relation: it interprets words as unsigned. -/
structure SignedPolyIs (m : Mem) (p : Addr) (f : Poly) (lo hi : Int) : Prop where
  bound : ∀ i < n, lo ≤ (coeffAt m p i).toInt ∧ (coeffAt m p i).toInt ≤ hi
  value : ∀ i < n, ofInt (coeffAt m p i).toInt = f[i]!

theorem signedPolyAt_get (m : Mem) (p : Addr) {i : Nat} (hi : i<n) :
    (signedPolyAt m p)[i]! = ofInt (coeffAt m p i).toInt := by
  rw [getElem!_pos _ i hi]
  exact Vector.getElem_ofFn _

theorem SignedPolyIs.lazy {m : Mem} {p : Addr} {f : Poly}
    (h : SignedPolyIs m p f (-(10*8380417)) (10*8380417)) : LazyPolyIs m p f :=
  ⟨h.bound,by
    apply VG.Proof.MlDsa.Arith.ext_getElem!
    intro i hi
    rw [signedPolyAt_get m p hi]
    exact h.value i hi⟩

theorem SignedPolyIs.mono {m : Mem} {p : Addr} {f : Poly} {lo hi lo' hi' : Int}
    (h : SignedPolyIs m p f lo hi) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    SignedPolyIs m p f lo' hi' :=
  ⟨fun i hn => by have := h.bound i hn; omega_using [hl, hh, this], h.value⟩

theorem SignedPolyIs.congr {m m' : Mem} {p p' : Addr} {f : Poly} {lo hi : Int}
    (h : SignedPolyIs m p f lo hi)
    (he : ∀ i < n, coeffAt m' p' i = coeffAt m p i) : SignedPolyIs m' p' f lo hi := by
  constructor
  · intro i hn
    rw [he i hn]
    exact h.bound i hn
  · intro i hn
    rw [he i hn]
    exact h.value i hn

theorem SignedReduced.mono {m : Mem} {p : Addr} {b b' : Int} (h : SignedReduced m p b)
    (hb : b≤b') : SignedReduced m p b' := by
  intro i hi
  have hh := h i hi
  change -(b*8380417)≤_ ∧ _≤b*8380417 at hh
  change -(b'*8380417)≤_ ∧ _≤b'*8380417
  omega_using [hh, hb]

/-- A canonical coefficient is its own signed representative. -/
theorem canonical_int {m : Mem} {p : Addr} (h : Reduced m p) {i : Nat} (hi : i<n) :
    (coeffAt m p i).toInt=(coeffAt m p i).toNat := by
  have hh := h i hi
  change _<8380417 at hh
  exact BitVec.toInt_eq_toNat_of_lt (by omega_using [hh])

theorem signedReduced_of_canonical {m : Mem} {p : Addr} (h : Reduced m p) :
    SignedReduced m p 1 := by
  intro i hi
  have hh := h i hi
  change _<8380417 at hh
  rw [canonical_int h hi]
  change -(1*8380417)≤_ ∧ _≤1*8380417
  omega_using [hh]

theorem LazyPolyIs.of_canonical {m : Mem} {p : Addr} {f : Poly} (h : PolyIs m p f) :
    LazyPolyIs m p f := by
  refine ⟨SignedReduced.mono (signedReduced_of_canonical h.1) (by decide),?_⟩
  rw [← h.2]
  apply VG.Proof.MlDsa.Arith.ext_getElem!
  intro i hi
  rw [signedPolyAt_get m p hi,canonical_int h.1 hi,VG.Proof.MlDsa.Arith.polyAt_get m p hi,
    ofInt_nat_eq]

/-- What bounds a row's first factors when all but the first are canonical. -/
theorem rowReduced_of {m : Mem} {a : Addr} {count : Nat} (h0 : LazyReduced m a)
    (h : ∀ j<count, j≠0 → Reduced m (a+BitVec.ofNat 64 (1024*j))) : RowReduced count m a := by
  intro j hj
  unfold rowBound
  split
  · rename_i he
    subst he
    rw [Nat.mul_zero,BitVec.add_zero]
    exact h0
  · rename_i he
    exact signedReduced_of_canonical (h j hj he)

theorem rowReduced_of_canonical {m : Mem} {a : Addr} {count : Nat}
    (h : ∀ j<count, Reduced m (a+BitVec.ofNat 64 (1024*j))) : RowReduced count m a := by
  intro j hj
  refine SignedReduced.mono (signedReduced_of_canonical (h j hj)) ?_
  unfold rowBound
  split <;> decide

/-- What Montgomery-scaled products leave: signed representatives within `q`. -/
abbrev SmallPolyIs (m : Mem) (p : Addr) (f : Poly) : Prop :=
  SignedReduced m p 1 ∧ signedPolyAt m p=f

theorem signedPolyAt_congr {m m' : Mem} {p p' : Addr}
    (h : ∀ i<n, coeffAt m' p' i=coeffAt m p i) : signedPolyAt m' p'=signedPolyAt m p := by
  apply VG.Proof.MlDsa.Arith.ext_getElem!
  intro i hi
  rw [signedPolyAt_get _ _ hi,signedPolyAt_get _ _ hi,h i hi]

theorem SignedReduced.congr {m m' : Mem} {p p' : Addr} {b : Int} (h : SignedReduced m p b)
    (he : ∀ i<n, coeffAt m' p' i=coeffAt m p i) : SignedReduced m' p' b := by
  intro i hi
  rw [he i hi]
  exact h i hi

theorem LazyPolyIs.congr {m m' : Mem} {p p' : Addr} {f : Poly} (h : LazyPolyIs m p f)
    (he : ∀ i<n, coeffAt m' p' i=coeffAt m p i) : LazyPolyIs m' p' f :=
  ⟨SignedReduced.congr h.bound he,(signedPolyAt_congr he).trans h.value⟩

end VG.Proof.MlDsa.AArch64.Optimized
