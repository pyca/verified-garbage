module

public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Proof.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
public import VerifiedGarbage.Proof.MlDsa.Verify.Spec
public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.PublicOut
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-DSA: preparing matrix keys

What every architecture's preparation of a matrix key proves. An entry of `Â`
is sampled if the first 1008 bytes of output of its seed have 256 coefficients
(`Full`), which `ρ` alone decides, and is then `RejNTTPoly`'s within that bound,
and so within `maxBounds` (`ent`). The key's flag is 1 exactly if every entry is
(`AllF`), and then its rows are there (`Prepared`), of which the contracts of
`Spec/MlDsa/MatrixKey.lean` follow (`Prepared.public`, `Prepared.secret`), and
that the flag is public (`secret_public`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Prepare

open VG
open VG.Impl.MlDsa (KeyKind)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vRho aSeed t1Hat)
open VG.Proof.MlDsa.Sample (rnFold rejNTT_some rejNTT_none)

/-- The size of the matrix key. -/
abbrev keyB (p : Params) (k : KeyKind) : Nat := matrixKeyBytes p (k.len p)

/-- Both kinds of key, to check facts of each by evaluation. -/
def kinds : List KeyKind := [.verifying, .signing]
theorem mem_kinds (k : KeyKind) : k ∈ kinds := by cases k <;> decide

/-! ## The entries of `Â` -/

/-- Whether the first 1008 bytes of output of the seed have 256 coefficients, so that the samplers
sample them. -/
def Full (ρ : List Byte) : Prop := (rnFold [] (G ρ 1008)).length = 256

instance (ρ : List Byte) : Decidable (Full ρ) := by unfold Full; infer_instance

/-- The polynomial sampled from a seed. -/
def ent (ρ : List Byte) : Poly := (rejNTTPoly 1008 ρ).getD zero

theorem Full.some {ρ : List Byte} (h : Full ρ) : rejNTTPoly 1008 ρ = Option.some (ent ρ) := by
  unfold ent
  rw [rejNTT_some h]; rfl

theorem Full.max {ρ : List Byte} (h : Full ρ) : rejNTTPoly maxBounds.rejNTT ρ = Option.some (ent ρ) :=
  Proof.MlDsa.KeyGen.rejNTTPoly_mono (show 1008 ≤ maxBounds.rejNTT by decide) h.some

/-- A sample of a seed that has them, within any bound, is it. -/
theorem Full.eq {ρ : List Byte} (h : Full ρ) {b : Nat} {f : Poly} (hf : rejNTTPoly b ρ = Option.some f) : f = ent ρ := by
  have h1 := Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_left b 1008) hf
  have h2 := Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_right b 1008) h.some
  exact Option.some.inj (h1.symm.trans h2)

/-- A seed that has not enough coefficients has none within the least bounds. -/
theorem not_full_min {ρ : List Byte} (h : ¬ Full ρ) : rejNTTPoly minBounds.rejNTT ρ = none :=
  rejNTT_none (show 894 ≤ 1008 by decide) (by decide) h

/-- The seed of entry `e` of `Â`. -/
abbrev eSeed (p : Params) (key : List Byte) (e : Nat) : List Byte := aSeed key (e / p.ℓ) (e % p.ℓ)

/-- Whether the first `e` entries are sampled. -/
def AllF (p : Params) (key : List Byte) (e : Nat) : Prop := ∀ e' < e, Full (eSeed p key e')

instance (p : Params) (key : List Byte) (e : Nat) : Decidable (AllF p key e) := by unfold AllF; infer_instance

theorem allF_congr {p : Params} {key key' : List Byte} {e : Nat} (h : vRho key = vRho key') :
    AllF p key e ↔ AllF p key' e := by
  unfold AllF eSeed aSeed; rw [h]

theorem allF_zero (p : Params) (key : List Byte) : AllF p key 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- If some entry is not sampled, `ExpandA` does not finish within the least bounds. -/
theorem expandA_none_of {p : Params} {key : List Byte} (h : ¬ AllF p key (p.k * p.ℓ)) :
    expandA p minBounds (vRho key) = none := by
  unfold AllF at h
  simp only [Classical.not_forall] at h
  obtain ⟨e, he, hn⟩ := h
  have hl : 0 < p.ℓ := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; exact Nat.not_lt_zero _ he
  exact Proof.MlDsa.KeyGen.expandA_none ⟨e / p.ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he),
    e % p.ℓ, Nat.mod_lt _ hl, not_full_min hn⟩

/-- The first `e + m` entries are sampled if the first `e` and the next `m` are. -/
theorem allF_add {p : Params} {key : List Byte} {e m : Nat} :
    (AllF p key e ∧ ∀ j < m, Full (eSeed p key (e + j))) ↔ AllF p key (e + m) := by
  constructor
  · intro ⟨h1, h2⟩ e' he'
    rcases (by omega_using [] : e' < e ∨ e ≤ e') with hlt | hge
    · exact h1 e' hlt
    · have := h2 (e' - e) (by omega_using [he', hge])
      rwa [show e + (e' - e) = e' by omega_using [hge]] at this
  · exact fun h => ⟨fun e' he' => h e' (by omega_using [he']), fun j hj => h (e + j) (by omega_using [hj])⟩

theorem allF_succ {p : Params} {key : List Byte} {e : Nat} :
    (AllF p key e ∧ Full (eSeed p key e)) ↔ AllF p key (e + 1) := by
  rw [← allF_add]
  exact ⟨fun h => ⟨h.1, fun j hj => by obtain rfl : j = 0 := (by omega_using [hj]); exact h.2⟩,
    fun h => ⟨h.1, h.2 0 (by decide)⟩⟩

/-- Entry `c` of row `r`. -/
theorem entry_eq {l r c : Nat} (hc : c < l) : (l * r + c) / l = r ∧ (l * r + c) % l = c := by
  constructor
  · rw [Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hc, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem entry_lt {k l r c : Nat} (hr : r < k) (hc : c < l) : l * r + c < k * l := by
  have := Nat.mul_le_mul_left l (show r + 1 ≤ k from hr)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm l k] at this
  omega_using [this, hc]

/-! ## The key's polynomials -/

/-- The polynomial of the key that row `r` begins with. -/
def keyPoly (p : Params) : KeyKind → List Byte → Nat → Poly
  | .verifying, key, r => t1Hat key r
  | .signing, key, r => Proof.MlDsa.Sign.t0F p key r

/-- Where polynomial `r` of `t₀` is in a private key. -/
abbrev t0Off (p : Params) (r : Nat) : Nat := 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) + 416 * r

/-- `keyPoly` before its NTT. -/
def keyPoly0 (p : Params) : KeyKind → List Byte → Nat → Poly
  | .verifying, key, r => (Proof.MlDsa.Verify.vT1 key r).map fun c => ofInt (c * 2 ^ d : Nat)
  | .signing, key, r => toRq (bitUnpack ((key.drop (t0Off p r)).take 416) 4095 4096)

theorem keyPoly_eq (p : Params) (k : KeyKind) (key : List Byte) (r : Nat) :
    ntt (keyPoly0 p k key r) = keyPoly p k key r := by
  cases k
  · rfl
  · show ntt (toRq (bitUnpack ((key.drop (t0Off p r)).take 416) 4095 4096)) = Proof.MlDsa.Sign.t0F p key r
    unfold Proof.MlDsa.Sign.t0F
    rw [show t0Off p r = 128 + Proof.MlDsa.Sign.lenS p * p.ℓ + Proof.MlDsa.Sign.lenS p * p.k + 32 * d * r by
      show 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) + 416 * r = _
      rw [Nat.mul_add, ← Nat.add_assoc]; rfl]
    rfl

/-- The polynomials of the key that its rows begin with. -/
def keyPolys (p : Params) : KeyKind → List Byte → List Poly
  | .verifying => preparedPublicPolys p
  | .signing => secretT0Polys p

theorem keyPolys_eq (p : Params) (k : KeyKind) (key : List Byte) {r : Nat} (hr : r < p.k) :
    (keyPolys p k key)[r]! = keyPoly p k key r := by
  cases k
  · exact MatrixKey.public_poly p key hr
  · exact MatrixKey.secret_poly p key hr

/-- A polynomial in bytes copied from elsewhere. -/
theorem polyIs_copy {m m' : Mem} {a b : Addr} {N : Nat} (h : bytesAt m' b N = bytesAt m a N) {o : Nat} (ho : o + 1024 ≤ N)
    {f : Poly} (hf : PolyIs m (a + BitVec.ofNat 64 o) f) : PolyIs m' (b + BitVec.ofNat 64 o) f := by
  refine Proof.MlDsa.Sign.polyIs_of_bytes ?_ hf
  rw [← Proof.MlKem.bytesAt_slice _ _ ho, h, Proof.MlKem.bytesAt_slice _ _ ho]

/-! ## The matrix key -/

/-- The flag of the matrix key of `key`. -/
def keyF (p : Params) (key : List Byte) : BitVec 64 := if AllF p key (p.k * p.ℓ) then 1 else 0

/-- What the functions leave in `prepared`, of the key `key`: a matrix key, whose flag is a
function of `ρ`. -/
def Prepared (p : Params) (k : KeyKind) (key : List Byte) (m : Mem) (prepared : Addr) : Prop :=
  bytesAt m prepared (k.len p) = key ∧
    MatrixKey p (k.len p) (vRho key) (keyPolys p k key) m prepared ∧
      matrixKeyFlag (k.len p) m prepared = keyF p key

theorem Prepared.congr {p : Params} {k : KeyKind} {key : List Byte} {m m' : Mem} {a : Addr}
    (hb : ∀ i < keyB p k, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h : Prepared p k key m a) : Prepared p k key m' a := by
  have hl : k.len p + 8 ≤ keyB p k := MatrixKey.len_le p (k.len p)
  refine ⟨?_, MatrixKey.matrixKey_congr hb h.2.1, (MatrixKey.flag_congr hb).trans h.2.2⟩
  rw [← h.1]
  exact List.map_congr_left fun i hi => hb i (by have := List.mem_range.mp hi; omega_using [hl, this])

/-- A matrix key, from its parts: the encoded key, the flag, the key's polynomials, and, if every
entry of `Â` is sampled, those. -/
theorem Prepared.of {p : Params} {k : KeyKind} {key : List Byte} {m : Mem} {a : Addr}
    (he : bytesAt m a (k.len p) = key) (hf : matrixKeyFlag (k.len p) m a = keyF p key)
    (ht : ∀ r < p.k, PolyIs m (a + BitVec.ofNat 64 (matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r))) (keyPoly p k key r))
    (hA : AllF p key (p.k * p.ℓ) → ∀ r < p.k, ∀ c < p.ℓ,
      PolyIs m (a + BitVec.ofNat 64 (matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r + (c + 1)))) (ent (aSeed key r c))) :
    Prepared p k key m a := by
  refine ⟨he, ?_, hf⟩
  by_cases hall : AllF p key (p.k * p.ℓ)
  · refine .inr ⟨hf.trans (ite_eq_left hall), MatrixKey.rows_to
      (A := fun r c => ent (aSeed key r c)) (fun r hr c hc => ?_) fun r hr => ⟨?_, fun c hc => ?_⟩⟩
    · have := hall (p.ℓ * r + c) (entry_lt hr hc)
      rw [eSeed, (entry_eq hc).1, (entry_eq hc).2] at this
      exact this.max
    · have q := keyPolys_eq p k key hr
      have h := ht r hr
      rw [← q, BitVec.ofNat_add, ← BitVec.add_assoc] at h
      exact h
    · have h := hA hall r hr c hc
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact h
  · exact .inl ⟨hf.trans (ite_eq_right hall), expandA_none_of hall⟩

/-- What `publicContract` leaves is what the contract asks for. -/
theorem Prepared.public {p : Params} {pk : List Byte} {m : Mem} {a : Addr} (h : Prepared p .verifying pk m a) :
    bytesAt m a p.pkLen = pk ∧ MatrixPublicKey p m a := by
  refine ⟨h.1, ?_⟩
  unfold MatrixPublicKey
  rw [show bytesAt m a p.pkLen = pk from h.1]
  dsimp only
  rw [MatrixKey.rho_public]
  exact h.2.1

/-- What `secretContract` leaves is what the contract asks for. -/
theorem Prepared.secret {p : Params} {sk : List Byte} {m : Mem} {a : Addr} (h : Prepared p .signing sk m a) :
    bytesAt m a p.skLen = sk ∧ MatrixSecretKey p m a := by
  refine ⟨h.1, ?_⟩
  unfold MatrixSecretKey
  rw [show bytesAt m a p.skLen = sk from h.1]
  dsimp only
  rw [MatrixKey.rho_secret]
  exact h.2.1

/-! ## The contracts -/

/-- `preparePublicKeyMatrixContract`, with what the flag is. -/
def publicContract (p : Params) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (preparePublicKeyMatrixSig p).contract A
    (post := fun pk prepared _scratch m m' _ => Prepared p .verifying (bytesAt m pk p.pkLen) m' prepared)
    (writeArgs := true) (stack := stack)
    (leak := some fun pk _prepared _scratch m => leakBytes (bytesAt m pk p.pkLen))

/-- `prepareSecretKeyMatrixContract`, with what the flag is. -/
def secretContract (p : Params) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (prepareSecretKeyMatrixSig p).contract A
    (post := fun sk prepared _scratch m m' _ => Prepared p .signing (bytesAt m sk p.skLen) m' prepared)
    (writeArgs := true) (stack := stack)
    (leak := some fun sk _prepared _scratch m => leakBytes (skDecode p (bytesAt m sk p.skLen)).1)

/-- `F` at the arguments `vs`. -/
theorem secret_apply {α : Type} (p : Params) (pb : Nat) (F : Curry ((prepareSecretKeyMatrixSig p).words pb) α) :
    ∀ vs, Curry.apply ((prepareSecretKeyMatrixSig p).words pb) F vs =
      @id (Addr → Addr → Addr → α) F (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0)
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => rfl

/-- The flag that code which meets `secretContract` writes is public. -/
theorem secret_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {p : Params} {stack : Nat}
    (h : Verified T c (secretContract p A stack)) :
    (prepareSecretKeyMatrixOut p).Of A c (prepareSecretKeyMatrixContract p A stack) := by
  refine PublicOut.of_post h fun vals hv s₁ s₂ s₁' s₂' _ _ hpub _ h₁ h₂ => ?_
  simp only [Sig.contract] at hpub
  rw [hv] at hpub
  have hk := (congrFun (secret_apply p A.ptrBits _ _) _).symm.trans
    (hpub.1.2.trans (congrFun (secret_apply p A.ptrBits _ _) _))
  replace h₁ := (congrFun (congrFun (congrFun (secret_apply p A.ptrBits _ _) _) _) _).mp h₁
  replace h₂ := (congrFun (congrFun (congrFun (secret_apply p A.ptrBits _ _) _) _) _).mp h₂
  have ho (s s' : T.isa.State) := congrFun (congrFun (congrFun
    (secret_apply p A.ptrBits ((prepareSecretKeyMatrixOut p).out A.ptrBits) (vals s)) (A.mem s)) (A.mem s'))
    ((A.ret s').setWidth _)
  refine (ho s₁ s₁').trans (Eq.trans ?_ (ho s₂ s₂').symm)
  dsimp only [id, prepareSecretKeyMatrixOut, matrixKeyLeak] at hk ⊢
  have e₁ := h₁.2.2
  have e₂ := h₂.2.2
  dsimp only [KeyKind.len] at e₁ e₂
  rw [e₁, e₂, keyF, keyF, ite_congr (propext (allF_congr (Proof.MlDsa.KeyGen.leakBytes_inj hk))) (fun _ => rfl) fun _ => rfl]

end VG.Proof.MlDsa.Prepare
