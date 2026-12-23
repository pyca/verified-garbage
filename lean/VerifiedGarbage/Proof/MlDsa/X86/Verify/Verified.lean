module

public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Base
public import VerifiedGarbage.Proof.MlKem.X86.DecapsCmp
import VerifiedGarbage.Impl.MlKem.X86.Ntt
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.X86.SseDword
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Samp
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
import VerifiedGarbage.Proof.MlKem.X86.CheckEkBody
import VerifiedGarbage.Proof.MlKem.X86.Leaf
import VerifiedGarbage.Proof.MlKem.X86.Pack
import VerifiedGarbage.Proof.MlKem.X86.TopKem
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
import VerifiedGarbage.Proof.MlKem.X86.Unpack
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
meta import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
meta import VerifiedGarbage.Proof.MlKem.X86.DecapsCmp
meta import VerifiedGarbage.Proof.MlKem.X86.TopKem
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-! ### `MlDsa.X86.Verify.Hint`, which this module and modules that import it used -/

section

/-!
# ML-DSA verification on x86 (32-bit): the hint and `z`

The pieces of the signature and of the public key are the bytes of their
arguments (`sig_slice`, `pk_slice`), which no piece writes. `HintBitUnpack`
gives the result: 1 with the hint stored (`HOk`), or 0 if it is malformed
(`hint_piece`); then each `z[i]` is unpacked and the result ANDed with
`‖z[i]‖∞ < γ₁ - β` (`zOne_piece`, `ZI`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Spec.MlDsa (Params Poly toRq normRq)
open VG.Proof.MlDsa (PolyIs Reduced polyAt HintIs)
open VG.Proof.MlDsa.Verify (vZ vHint)
open VG.Spec.Sha3 (bytesAt)

theorem accB_YV (p : Params) : accB (YV p) = sb oACC 4 := rfl

/-! ## The inputs -/

section
variable {p : Params} (hF : VFacts p) {s₀ s : State} (hp : TPre (YV p) s₀) (h : Ctx (YV p) s₀ s)
include hF hp h

theorem sig_slice {o l : Nat} (hok : (YV p).ok ⟨2, o, l⟩ = true) :
    bytesAt s.mem (Buf.addr s₀ ⟨2, o, l⟩) l = ((vSig p s₀).drop o).take l := by
  obtain ⟨-, -, hl⟩ := Lay.ok_iff.mp hok
  have e := bytes_sub hp s₀.mem (a := 2) (o := 0) (k := o) (c := l) (L := p.sigLen) hl (by lvd)
    (by rw [Nat.zero_add]; exact hok)
  rw [Nat.zero_add] at e
  exact (h.roBytes hp hok rfl).trans e

theorem pk_slice {o l : Nat} (hok : (YV p).ok ⟨0, o, l⟩ = true) :
    bytesAt s.mem (Buf.addr s₀ ⟨0, o, l⟩) l = ((vPk p s₀).drop o).take l := by
  obtain ⟨-, -, hl⟩ := Lay.ok_iff.mp hok
  have e := bytes_sub hp s₀.mem (a := 0) (o := 0) (k := o) (c := l) (L := p.pkLen) hl (by lvd)
    (by rw [Nat.zero_add]; exact hok)
  rw [Nat.zero_add] at e
  exact (h.roBytes hp hok rfl).trans e

end

/-! ## The hint -/

section
variable (p : Params) (s₀ : State)

/-- The hint of the signature, or `⊥`. -/
abbrev hOf : Option (List (Vector Bool Spec.MlDsa.n)) := vHint p (vSig p s₀)

/-- The hint, well formed and stored. -/
def HOk (s : State) : Prop := ∃ h, hOf p s₀ = some h ∧ HintIs s.mem (Buf.addr s₀ (hB p.k)) p.k h

/-- The word `KEYS` and the slots of `Â`, as on entry. -/
structure Kept (s : State) : Prop where
  keys : s.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32 = s₀.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32
  a : ∀ r < p.k, ∀ s' < p.ℓ, ∀ i < 1024, s.mem (Buf.addr s₀ (pA r s') + BitVec.ofNat 64 i) =
    s₀.mem (Buf.addr s₀ (pA r s') + BitVec.ofNat 64 i)

/-- After `HintBitUnpack`: the result 1 and the hint stored, or 0 if it is malformed. -/
def H1 (s : State) : Prop :=
  Ctx (YV p) s₀ s ∧ ((accV s₀ s = 1 ∧ HOk p s₀ s) ∨ (accV s₀ s = 0 ∧ hOf p s₀ = none)) ∧ Kept p s₀ s

/-- The postcondition, at the end. -/
def VFin (s : State) : Prop :=
  Ctx (YV p) s₀ s ∧ ((accV s₀ s = 1 ∧ ∃ b, Spec.MlDsa.verifyMu p b (vPk p s₀) (vMu s₀) (vSig p s₀) = some true) ∨
    (accV s₀ s = 0 ∧ Spec.MlDsa.verifyMu p Spec.MlDsa.minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true))

end

theorem keepHint {p : Params} {s₀ : State} (hp : TPre (YV p) s₀) {bs : List Buf} {N : Nat} (hN : N + 16 ≤ 96)
    (hs : (YV p).apart (hB p.k) bs = true) {m m' : Mem} (fr : Frame (FR s₀ bs N) m m')
    {h : List (Vector Bool Spec.MlDsa.n)} (hh : HintIs m (Buf.addr s₀ (hB p.k)) p.k h) :
    HintIs m' (Buf.addr s₀ (hB p.k)) p.k h :=
  Proof.MlDsa.Verify.hintIs_congr (fun i hi => Top.keep hp (stkV hN) hs fr i (by show i < 256 * p.k * 4; omega_using [hi])) hh

theorem Kept.keep {p : Params} {s₀ s s' : State} (h : Kept p s₀ s) (hp : TPre (YV p) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (hk : (YV p).apart (sb oKEYS 4) bs = true)
    (ha : ∀ r < p.k, ∀ s' < p.ℓ, (YV p).apart (pA r s') bs = true) (fr : Frame (FR s₀ bs N) s.mem s'.mem) :
    Kept p s₀ s' :=
  ⟨(keepW hp (stkV hN) hk fr).trans h.keys, fun r hr s' hs i hi =>
    (Top.keep hp (stkV hN) (ha r hr s' hs) fr i hi).trans (h.a r hr s' hs i hi)⟩

theorem Kept.mem {p : Params} {s₀ s s' : State} (h : Kept p s₀ s) (e : s'.mem = s.mem) : Kept p s₀ s' :=
  ⟨by rw [e]; exact h.keys, by rw [e]; exact h.a⟩

theorem HOk.keep {p : Params} {s₀ s s' : State} (h : HOk p s₀ s) (hp : TPre (YV p) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (hs : (YV p).apart (hB p.k) bs = true) (fr : Frame (FR s₀ bs N) s.mem s'.mem) :
    HOk p s₀ s' := by
  obtain ⟨hh, e, hi⟩ := h
  exact ⟨hh, e, keepHint hp hN hs fr hi⟩

theorem acc_keepV {p : Params} {s₀ s s' : State} (hp : TPre (YV p) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (hs : (YV p).apart (sb oACC 4) bs = true) (fr : Frame (FR s₀ bs N) s.mem s'.mem) :
    accV s₀ s' = accV s₀ s :=
  keepW hp (stkV hN) hs fr

theorem acc_write {p : Params} {s₀ : State} (m : Mem) (v : BitVec 32) :
    (m.writeW (Buf.addr s₀ (accB (YV p))) v).readW (Buf.addr s₀ (sb oACC 4)) 32 = v :=
  Mem.readW_writeW_self32 _ _ _

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hP hF

theorem hint_piece : VP p (fun s₀ s => Ctx (YV p) s₀ s ∧ Kept p s₀ s) (H1 p) (hint P p) := by
  unfold hint
  refine Piece.seq (B := fun s₀ s => Ctx (YV p) s₀ s ∧ ((s.gpr .eax = 1 ∧ HOk p s₀ s) ∨
      (s.gpr .eax = 0 ∧ hOf p s₀ = none)) ∧ Kept p s₀ s)
    (hu_piece hP.hintUnpack 2 (oHint p) p.ω p.k vS (oP 0) hF.hint (by lvd) (Nat.le_of_eq (YV_stk p).symm)
      (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1)
      (fun s₀ s₀' s s' hp hp' hq h h' => by
        rw [sig_slice hF hp h.1 (by lvd), sig_slice hF hp' h'.1 (by lvd), (inputs_pub hq).2.2])
      fun s₀ s s' hp h h' fr post => ⟨h', ?_, h.2.keep hp (N := 80) (by omega_using []) (by lvd)
        (fun r hr s hs => by lvd) fr⟩) ?_
  · rw [sig_slice hF hp h.1 (by lvd)] at post
    change (match vHint p (vSig p s₀) with
      | some hint => s'.gpr .eax = 1 ∧ HintIs s'.mem (Buf.addr s₀ (hB p.k)) p.k hint
      | none => s'.gpr .eax = 0) at post
    cases e : vHint p (vSig p s₀) with
    | none => rw [e] at post; exact .inr ⟨post, e⟩
    | some hh => rw [e] at post; exact .inl ⟨post.1, hh, e, post.2⟩
  refine stAcc_piece (Y := YV p) (by lvd) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1)
    fun s₀ s s' hp h h' g m' => ?_
  have ea : accV s₀ s' = s.gpr .eax := by rw [accV, m', acc_write]
  have fr : Frame (FR s₀ [sb oACC 4] 0) s.mem s'.mem := by rw [m']; exact frW32 (Y := YV p)
  refine ⟨h', ?_, h.2.2.keep hp (N := 0) (by omega_using []) (by lvd) (fun r hr s hs => by lvd) fr⟩
  rcases h.2.1 with ⟨e, ho⟩ | ⟨e, hn⟩
  · exact .inl ⟨by rw [ea, e], ho.keep hp (N := 0) (by omega_using []) (by lvd) fr⟩
  · exact .inr ⟨by rw [ea, e], hn⟩

end

/-! ## `z` -/

section
variable (p : Params) (s₀ : State)

/-- The first `i` norms of `z` are within the bound. -/
abbrev NormsOk (i : Nat) : Prop := ∀ j < i, normRq [toRq (vZ p (vSig p s₀) j)] < p.γ₁ - p.β

/-- After the first `i` entries of `z`. -/
structure ZI (i : Nat) (s : State) : Prop where
  ctx : Ctx (YV p) s₀ s
  hint : HOk p s₀ s
  z : ∀ j < i, PolyIs s.mem (Buf.addr s₀ (pZ j)) (toRq (vZ p (vSig p s₀) j))
  acc : accV s₀ s = if NormsOk p s₀ i then 1 else 0
  kept : Kept p s₀ s

end

theorem ZI.keep {p : Params} {i : Nat} {s₀ s s' : State} (h : ZI p s₀ i s) (hp : TPre (YV p) s₀) {bs : List Buf}
    {N : Nat} (hN : N + 16 ≤ 96) (sh : (YV p).apart (hB p.k) bs = true) (sa : (YV p).apart (sb oACC 4) bs = true)
    (sz : ∀ j < i, (YV p).apart (pZ j) bs = true) (sk : (YV p).apart (sb oKEYS 4) bs = true)
    (sA : ∀ r < p.k, ∀ s' < p.ℓ, (YV p).apart (pA r s') bs = true) (fr : Frame (FR s₀ bs N) s.mem s'.mem)
    (h' : Ctx (YV p) s₀ s') : ZI p s₀ i s' :=
  ⟨h', h.hint.keep hp hN sh fr, fun j hj => keepPolyD hp (stkV hN) (sz j hj) fr (h.z j hj),
    by rw [acc_keepV hp hN sa fr]; exact h.acc, h.kept.keep hp hN sk sA fr⟩

theorem ite_and_ite {P Q : Prop} [Decidable P] [Decidable Q] :
    ((if P then 1 else 0 : BitVec 32) &&& (if Q then 1 else 0)) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem normsOk_succ {p : Params} {s₀ : State} {i : Nat} :
    (NormsOk p s₀ i ∧ normRq [toRq (vZ p (vSig p s₀) i)] < p.γ₁ - p.β) ↔ NormsOk p s₀ (i + 1) := by
  constructor
  · rintro ⟨h₁, h₂⟩ j hj
    rcases (by omega_using [hj] : j < i ∨ j = i) with hj | rfl
    exacts [h₁ j hj, h₂]
  · intro h
    exact ⟨fun j hj => h j (by omega_using [hj]), h i (by omega_using [])⟩

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hP hF

theorem zOne_piece {i : Nat} (hi : i < p.ℓ) : VP p (ZI p · i) (ZI p · (i + 1)) (zOne P p i) := by
  have hzr := mul_row (a := lenZ p) hi
  unfold zOne
  refine Piece.seq (B := fun s₀ s => ZI p s₀ i s ∧ PolyIs s.mem (Buf.addr s₀ (pZ i)) (toRq (vZ p (vSig p s₀) i)))
    (bu_piece hP.bitUnpack 2 (p.ctildeLen + lenZ p * i) (lenZ p) (p.γ₁ - 1) p.γ₁ vS (oP (8 + i)) hF.bp.1 hF.bp.2
      (by lvd) (Nat.le_of_eq (YV_stk p).symm) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.ctx)
      fun s₀ s s' hp h h' fr post => ⟨h.keep hp (N := 80) (by omega_using []) (by lvd) (by lvd)
        (fun j hj => by lvd) (by lvd) (fun r hr s hs => by lvd) fr h', ?_⟩) ?_
  · rw [sig_slice hF hp h.ctx (by lvd)] at post
    exact post
  refine Piece.seq (B := fun s₀ s => (ZI p s₀ i s ∧ PolyIs s.mem (Buf.addr s₀ (pZ i)) (toRq (vZ p (vSig p s₀) i))) ∧
      s.gpr .eax = if normRq [toRq (vZ p (vSig p s₀) i)] < p.γ₁ - p.β then 1 else 0)
    (normLt_piece hP.normLt vS (oP (8 + i)) (p.γ₁ - p.β) hF.beta.2 (by lvd) (Nat.le_of_eq (YV_stk p).symm)
      (ht := .block []) (by kernel_rfl) (fun _ _ _ h => ⟨h.1.ctx, h.2.1⟩)
      fun s₀ s s' hp h h' fr e => ⟨⟨h.1.keep hp (N := 80) (by omega_using []) (by lvd) (by lvd)
        (fun j hj => by lvd) (by lvd) (fun r hr s hs => by lvd) fr h', keepPolyD hp (stkV (by omega_using [])) (by lvd) fr h.2⟩, ?_⟩) ?_
  · rw [e, h.2.2]
  refine accAnd_piece (Y := YV p) (by lvd) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1.1.ctx)
    fun s₀ s s' hp h h' m' => ?_
  have fr : Frame (FR s₀ [sb oACC 4] 0) s.mem s'.mem := by rw [m']; exact frW32 (Y := YV p)
  obtain ⟨⟨hz, hzi⟩, he⟩ := h
  refine ⟨h', hz.hint.keep hp (N := 0) (by omega_using []) (by lvd) fr, fun j hj => ?_, ?_,
    hz.kept.keep hp (N := 0) (by omega_using []) (by lvd) (fun r hr s hs => by lvd) fr⟩
  · rcases (by omega_using [hj] : j < i ∨ j = i) with hj | rfl
    · have : (YV p).apart (pZ j) [sb oACC 4] = true := by lvd
      exact keepPolyD hp (stkV (by omega_using [])) this fr (hz.z j hj)
    · have : (YV p).apart (pZ j) [sb oACC 4] = true := by lvd
      exact keepPolyD hp (stkV (by omega_using [])) this fr hzi
  · rw [accV, m', acc_write, accB_YV, ← accV, hz.acc, he, ite_and_ite]
    exact ite_congr (propext normsOk_succ) (fun _ => rfl) (fun _ => rfl)

end

end VG.Proof.MlDsa.X86.Verify

end

end

/-!
# ML-DSA verification on x86 (32-bit): the samplers

Once the hint is well formed and the norms of `z` within the bound (`VB`), `ρ`
is copied to the seed, and each entry `e = 8r + s` of `Â` sampled from `ρ ‖ s
‖ r` (`aOne_piece`), the sampler's result ANDed into the result and the
polynomial masked with it, as in key generation; then `c` from `c̃`
(`samples_piece`). The result is 1 if the samplers' outputs are those of the
standard for some bounds, and 0 if verification is not true within the least
bounds (`GA`, `GC`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Spec.MlDsa (Params Poly IPoly Bounds minBounds rejNTTPoly sampleInBall toRq)
open VG.Proof.MlDsa (PolyIs Reduced polyAt)
open VG.Proof.MlDsa.Verify (vZ vHint vRho vCt aSeed)
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params) (s₀ : State)

/-- After `z`: the hint and `z` stored, and the norms of `z` within the bound. -/
structure VB (s : State) : Prop where
  ctx : Ctx (YV p) s₀ s
  hint : HOk p s₀ s
  z : ∀ j < p.ℓ, PolyIs s.mem (Buf.addr s₀ (pZ j)) (toRq (vZ p (vSig p s₀) j))
  norms : NormsOk p s₀ p.ℓ

/-- Verification is not true within the least bounds. -/
abbrev VFail : Prop := Spec.MlDsa.verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true

/-- The entries `(r, s)` of `Â` before `e = 8r + s`. -/
abbrev Before (e r s : Nat) : Prop := s < p.ℓ ∧ 8 * r + s < e

/-- The result after the entries of `Â` before `e`, those of `A`. -/
def GA (e : Nat) (A : Nat → Nat → Poly) (v : BitVec 32) : Prop :=
  (v = 1 ∧ ∃ b : Bounds, ∀ r s, Before p e r s → rejNTTPoly b.rejNTT (aSeed (vPk p s₀) r s) = some (A r s)) ∨
    (v = 0 ∧ VFail p s₀)

/-- After the entries of `Â` before `e`. -/
structure SA (e : Nat) (s : State) : Prop where
  vb : VB p s₀ s
  rho : bytesAt s.mem (Buf.addr s₀ (sb oSB 32)) 32 = vRho (vPk p s₀)
  ex : ∃ A : Nat → Nat → Poly, (∀ r s', Before p e r s' → PolyIs s.mem (Buf.addr s₀ (pA r s')) (A r s')) ∧
    GA p s₀ e A (accV s₀ s)

/-- The result after `Â` and `c`, those of `A` and `C`. -/
def GC (A : Nat → Nat → Poly) (C : Poly) (v : BitVec 32) : Prop :=
  (v = 1 ∧ ∃ (b : Bounds) (c : IPoly), (∀ r < p.k, ∀ s < p.ℓ,
      rejNTTPoly b.rejNTT (aSeed (vPk p s₀) r s) = some (A r s)) ∧
      sampleInBall p.τ b.ball (vCt p (vSig p s₀)) = some c ∧ toRq c = C) ∨
    (v = 0 ∧ VFail p s₀)

/-- After `Â` and `c`. -/
structure SC (s : State) : Prop where
  vb : VB p s₀ s
  ex : ∃ (A : Nat → Nat → Poly) (C : Poly), (∀ r < p.k, ∀ s' < p.ℓ, PolyIs s.mem (Buf.addr s₀ (pA r s')) (A r s')) ∧
    PolyIs s.mem (Buf.addr s₀ pC) C ∧ GC p s₀ A C (accV s₀ s)

end

/-! ## Keeping the facts -/

theorem VB.keep {p : Params} {s₀ s s' : State} (h : VB p s₀ s) (hp : TPre (YV p) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (sh : (YV p).apart (hB p.k) bs = true) (sz : ∀ j < p.ℓ, (YV p).apart (pZ j) bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YV p) s₀ s') : VB p s₀ s' :=
  ⟨h', h.hint.keep hp hN sh fr, fun j hj => keepPolyD hp (stkV hN) (sz j hj) fr (h.z j hj), h.norms⟩

theorem SA.keep {p : Params} {e : Nat} {s₀ s s' : State} (h : SA p s₀ e s) (hp : TPre (YV p) s₀) {bs : List Buf}
    {N : Nat} (hN : N + 16 ≤ 96) (sh : (YV p).apart (hB p.k) bs = true)
    (sz : ∀ j < p.ℓ, (YV p).apart (pZ j) bs = true) (sr : (YV p).apart (sb oSB 32) bs = true)
    (sa : (YV p).apart (sb oACC 4) bs = true) (sA : ∀ r s, Before p e r s → (YV p).apart (pA r s) bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YV p) s₀ s') : SA p s₀ e s' := by
  obtain ⟨A, hA, hG⟩ := h.ex
  refine ⟨h.vb.keep hp hN sh sz fr h', by rw [keepBytes hp (stkV hN) sr fr]; exact h.rho,
    A, fun r s hb => keepPolyD hp (stkV hN) (sA r s hb) fr (hA r s hb), ?_⟩
  rw [acc_keepV hp hN sa fr]; exact hG

theorem SA.congr {p : Params} {e e' : Nat} {s₀ s : State} (h : SA p s₀ e s)
    (he : ∀ r s, s < p.ℓ → (8 * r + s < e ↔ 8 * r + s < e')) : SA p s₀ e' s := by
  obtain ⟨A, hA, hG⟩ := h.ex
  refine ⟨h.vb, h.rho, A, fun r s hb => hA r s ⟨hb.1, (he r s hb.1).mpr hb.2⟩, ?_⟩
  rcases hG with ⟨h1, b, hb⟩ | h0
  · exact .inl ⟨h1, b, fun r s hb' => hb r s ⟨hb'.1, (he r s hb'.1).mpr hb'.2⟩⟩
  · exact .inr h0

/-! ## An entry of `Â` -/

theorem aSeed_eq (pk : List Byte) (r s : Nat) :
    aSeed pk r s = vRho pk ++ ([BitVec.ofNat 8 s] ++ [BitVec.ofNat 8 r]) := by
  simp only [aSeed, Proof.MlDsa.KeyGen.integerToBytes_one, List.append_assoc]

theorem pA_eq (e : Nat) : pA (e / 8) (e % 8) = pB (20 + e) := by
  show pB (20 + 8 * (e / 8) + e % 8) = pB (20 + e)
  rw [show 20 + 8 * (e / 8) + e % 8 = 20 + e by omega_using []]

section
variable (p : Params)

/-- After the first byte of the seed of entry `e`. -/
abbrev SA1 (e : Nat) (s₀ s : State) : Prop :=
  SA p s₀ e s ∧ bytesAt s.mem (Buf.addr s₀ (sb (oSB + 32) 1)) 1 = [BitVec.ofNat 8 (e % 8)]

/-- With the seed of entry `e`. -/
abbrev SA2 (e : Nat) (s₀ s : State) : Prop :=
  SA p s₀ e s ∧ bytesAt s.mem (Buf.addr s₀ (sb oSB 34)) 34 = aSeed (vPk p s₀) (e / 8) (e % 8)

/-- After `RejNTTPoly` for entry `e`. -/
structure SA3 (e : Nat) (s₀ s : State) : Prop where
  vb : VB p s₀ s
  rho : bytesAt s.mem (Buf.addr s₀ (sb oSB 32)) 32 = vRho (vPk p s₀)
  ex : ∃ A : Nat → Nat → Poly, (∀ r s', Before p e r s' → PolyIs s.mem (Buf.addr s₀ (pA r s')) (A r s')) ∧
    GA p s₀ e A (accV s₀ s)
  red : s.gpr .eax = 1 → Reduced s.mem (Buf.addr s₀ (pB (20 + e)))
  out : Spec.MlDsa.Outcome (fun b => rejNTTPoly b.rejNTT (aSeed (vPk p s₀) (e / 8) (e % 8))) (s.gpr .eax)
    (polyAt s.mem (Buf.addr s₀ (pB (20 + e))))

end

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p) {e : Nat} (he : e < 8 * p.k)
  (hel : e % 8 < p.ℓ)
include hF he

theorem sa_st1 : VP p (SA p · e) (SA1 p e) (.block (st8 (oSB + 32) (e % 8))) :=
  st8_piece (Y := YV p) (oSB + 32) (e % 8) (by lvd) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ h => h.vb.ctx) fun s₀ s s' hp h h' m' =>
      ⟨h.keep hp (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd) (by lvd) (by lvd)
        (fun r s hb => by have := hb.1; have := hb.2; lv hF) (m' ▸ frW8 (Y := YV p)) h',
        by rw [m']; exact st8_bytes _ _ _ _ _⟩

theorem sa_st2 : VP p (SA1 p e) (SA2 p e) (.block (st8 (oSB + 33) (e / 8))) :=
  st8_piece (Y := YV p) (oSB + 33) (e / 8) (by lvd) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ h => h.1.vb.ctx) fun s₀ s s' hp h h' m' => by
      have fr : Frame (FR s₀ [sb (oSB + 33) 1] 0) s.mem s'.mem := m' ▸ frW8 (Y := YV p)
      refine ⟨h.1.keep hp (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd) (by lvd) (by lvd)
        (fun r s hb => by have := hb.1; have := hb.2; lv hF) fr h', ?_⟩
      have k32 := keepBytes hp (N := 0) (stkV (by omega_using [])) (b := sb oSB 32) (by lvd) fr
      have k1 := keepBytes hp (N := 0) (stkV (by omega_using [])) (b := sb (oSB + 32) 1) (by lvd) fr
      rw [show (34 : Nat) = 32 + (1 + 1) from rfl, bytes_cat hp _ (l₁ := 32) (by lvd) (by lvd),
        bytes_cat hp _ (l₁ := 1) (l₂ := 1) (by lvd) (by lvd), k32, k1, h.1.rho, h.2, aSeed_eq, m']
      exact congrArg (fun x => vRho (vPk p s₀) ++ ([BitVec.ofNat 8 (e % 8)] ++ x)) (st8_bytes _ _ _ _ _)

include hP in
theorem sa_rej : VP p (SA2 p e) (SA3 p e)
    (Impl.MlDsa.X86.KeyGen.callPR vS "vg_mldsa_rej_ntt_poly" P.rejNtt
      [.buf (sb oSB 34), .buf (pB (20 + e)), .buf (ssB 2048)]) :=
  rejNtt_piece (Y := YV p) hP.rejNtt vS oSB vS (oP (20 + e)) vS oSS (by lvd) (Nat.le_of_eq (YV_stk p).symm)
    (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1.vb.ctx)
    (fun s₀ s₀' s s' _ _ hq h h' => by rw [h.2, h'.2, (inputs_pub hq).1])
    fun s₀ s s' hp h h' fr red out => by
      obtain ⟨A, hA, hG⟩ := h.1.ex
      refine ⟨h.1.vb.keep hp (N := 80) (by omega_using []) (by lvd) (fun j hj => by lvd) fr h',
        by rw [keepBytes hp (N := 80) (stkV (by omega_using [])) (by lvd) fr]; exact h.1.rho,
        ⟨A, fun r s hb => keepPolyD hp (stkV (by omega_using [])) (by have := hb.1; have := hb.2; lv hF) fr (hA r s hb), ?_⟩,
        red, by rw [← h.2]; exact out⟩
      rw [acc_keepV hp (N := 80) (by omega_using []) (by lvd) fr]; exact hG

include hel in
theorem sa_mask : VP p (SA3 p e) (SA p · (e + 1)) (maskA oACC (oP (20 + e))) := by
  have hl := hF.l
  refine maskA_piece (Y := YV p) oACC (oP (20 + e)) (by lvd) (maskA_tt _) (fun _ _ _ h => h.vb.ctx)
    fun s₀ s s' hp h h' fr ha hc => ?_
  simp only [YV_sc] at fr ha hc
  obtain ⟨A, hA, hG⟩ := h.ex
  have r01 : s.gpr .eax = 0 ∨ s.gpr .eax = 1 := by
    rcases h.out with ⟨e, _⟩ | ⟨e, _⟩
    exacts [.inr e, .inl e]
  obtain ⟨m1, m0⟩ := Proof.MlDsa.KeyGen.masked r01 hc
  have a01 : accV s₀ s = 0 ∨ accV s₀ s = 1 := by
    rcases hG with ⟨e, _⟩ | ⟨e, _⟩
    exacts [.inr e, .inl e]
  obtain ⟨-, aiff⟩ := Proof.MlDsa.KeyGen.acc_and a01 r01
  have fr' : Frame (FR s₀ [sb oACC 4, pB (20 + e)] 0) s.mem s'.mem := fr2 fr
  have ea : accV s₀ s' = accV s₀ s &&& s.gpr .eax := ha
  have hr : e / 8 < p.k := by omega_using [he]
  have hq : 8 * (e / 8) + e % 8 = e := Nat.div_add_mod e 8
  refine ⟨h.vb.keep hp (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd) fr' h',
    by rw [keepBytes hp (N := 0) (stkV (by omega_using [])) (by lvd) fr']; exact h.rho,
    fun r s => if r = e / 8 ∧ s = e % 8 then polyAt s'.mem (Buf.addr s₀ (pB (20 + e))) else A r s,
    fun r s hb => ?_, ?_⟩
  · dsimp only
    by_cases hrs : r = e / 8 ∧ s = e % 8
    · obtain ⟨rfl, rfl⟩ := hrs
      rw [ifp ⟨rfl, rfl⟩, pA_eq e]
      refine ⟨?_, rfl⟩
      rcases r01 with e0 | e1
      · exact (m0 e0).1
      · exact (m1 e1).2.2 (h.red e1)
    · rw [ifn hrs]
      have hb' : Before p e r s := ⟨hb.1, by
        have := hb.2
        rcases (by omega_using [this] : 8 * r + s < e ∨ 8 * r + s = e) with h | h
        · exact h
        · exact absurd ⟨by omega, by omega⟩ hrs⟩
      exact keepPolyD hp (stkV (by omega_using [])) (by have := hb'.1; have := hb'.2; lv hF) fr' (hA r s hb')
  · rw [ea]
    rcases hG with ⟨h1, b, hb⟩ | ⟨h0, hn⟩
    · rcases h.out with ⟨ho, b', hb'⟩ | ⟨ho, hn⟩
      · refine .inl ⟨aiff.mpr ⟨h1, ho⟩, Proof.MlDsa.Verify.bmax b b', fun r s hb₁ => ?_⟩
        dsimp only
        by_cases hrs : r = e / 8 ∧ s = e % 8
        · obtain ⟨rfl, rfl⟩ := hrs
          rw [ifp ⟨rfl, rfl⟩, (m1 ho).2.1]
          exact Proof.MlDsa.Verify.rejNTTPoly_mono (Proof.MlDsa.Verify.bmax_right b b').rejNTT hb'
        · rw [ifn hrs]
          refine Proof.MlDsa.Verify.rejNTTPoly_mono (Proof.MlDsa.Verify.bmax_left b b').rejNTT (hb r s ⟨hb₁.1, ?_⟩)
          have := hb₁.2
          rcases (by omega_using [this] : 8 * r + s < e ∨ 8 * r + s = e) with h | h
          · exact h
          · exact absurd ⟨by omega, by omega⟩ hrs
      · rw [ho, h1]
        obtain ⟨hh, ehh, -⟩ := h.vb.hint
        exact .inr ⟨by decide, by
          show Spec.MlDsa.verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true
          rw [Proof.MlDsa.Verify.verifyMu_rej_none minBounds _ _ ehh hr hel hn]; exact fun h => nomatch h⟩
    · rw [h0]
      exact .inr ⟨BitVec.zero_and, hn⟩

include hP hel in
theorem aOne_piece : VP p (SA p · e) (SA p · (e + 1)) (aOne P e) := by
  unfold aOne
  exact (sa_st1 hF he).seq ((sa_st2 hF he).seq ((sa_rej hP hF he).seq (sa_mask hF he hel)))

end

/-! ## `Â` and `c` -/

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hP hF

theorem aRow_piece {r : Nat} (hr : r < p.k) : VP p (SA p · (8 * r)) (SA p · (8 * (r + 1))) (aRow P p r) := by
  have hl := hF.l
  unfold aRow
  refine (seqR_piece (I := fun e => (SA p · e)) p.ℓ (8 * r) fun e h₁ h₂ =>
    aOne_piece hP hF (by omega_using [hr, hl, h₂]) (by omega_using [h₁, h₂])).mono (fun _ _ _ h => h) fun _ _ _ h => h.congr fun r' s hs => ?_
  omega_using [hl, hs]

end

end VG.Proof.MlDsa.X86.Verify

end

/-! ### `MlDsa.X86.Verify.Compute`, which this module and modules that import it used -/

section

/-!
# ML-DSA verification on x86 (32-bit): what holds while computing `w′₁`

From the hint `h`, `Â` (`A`) and `c` (`C`) the samplers gave, `CX` says what
`scratch` holds while computing: `ẑ[i]` for `i < j` (and `z[i]` for the
others), `ĉ` once `cd`, and the packed rows `w₁[r]` for `r < nr`; and the
result (`GC`). It is kept by pieces that write only buffers apart from those
(`SafeC`, `CX.keep`). The NTTs of `z` and `c` (`nttZ_piece`, `nttC_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt simpleBitPack)
open VG.Proof.MlDsa (PolyIs Reduced polyAt HintIs)
open VG.Proof.MlDsa.Verify (vZ vHint zHat w1Row)
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params) (s₀ : State)

/-- The row `r` of `w₁` packed in `scratch`. -/
abbrev wB (r : Nat) : Buf := sb (oB + w1Len p * r) (w1Len p)

/-- While computing `w′₁`, with the hint `h`, `Â` and `c` of the samplers. -/
structure CX (h : List (Vector Bool Spec.MlDsa.n)) (A : Nat → Nat → Poly) (C : Poly) (j : Nat) (cd : Bool)
    (nr : Nat) (s : State) : Prop where
  ctx : Ctx (YV p) s₀ s
  norms : NormsOk p s₀ p.ℓ
  hh : hOf p s₀ = some h
  hint : HintIs s.mem (Buf.addr s₀ (hB p.k)) p.k h
  a : ∀ r < p.k, ∀ s' < p.ℓ, PolyIs s.mem (Buf.addr s₀ (pA r s')) (A r s')
  z : ∀ i < p.ℓ, PolyIs s.mem (Buf.addr s₀ (pZ i))
    (if i < j then zHat p (vSig p s₀) i else toRq (vZ p (vSig p s₀) i))
  c : PolyIs s.mem (Buf.addr s₀ pC) (if cd then ntt C else C)
  gc : GC p s₀ A C (accV s₀ s)
  w : ∀ r < nr, bytesAt s.mem (Buf.addr s₀ (wB p r)) (w1Len p) =
    simpleBitPack (w1Row p (vPk p s₀) (vSig p s₀) A (ntt C) h r) (w1Max p)

/-- While computing `w′₁`. -/
def CI (j : Nat) (cd : Bool) (nr : Nat) (s : State) : Prop :=
  ∃ h A C, CX p s₀ h A C j cd nr s

end

/-- The buffers of `CX` but `z` and `c` are apart from `bs`. -/
structure SafeC (p : Params) (nr : Nat) (bs : List Buf) : Prop where
  h : (YV p).apart (hB p.k) bs = true
  a : ∀ r < p.k, ∀ s < p.ℓ, (YV p).apart (pA r s) bs = true
  acc : (YV p).apart (sb oACC 4) bs = true
  w : ∀ r < nr, (YV p).apart (wB p r) bs = true

/-- `CX` after a piece that writes only `bs`, with `z` and `c` as they are after it. -/
theorem CX.update {p : Params} {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat → Nat → Poly} {C : Poly} {j : Nat}
    {cd : Bool} {nr : Nat} {s₀ s s' : State} (hc : CX p s₀ h A C j cd nr s) (hp : TPre (YV p) s₀)
    {bs : List Buf} {N : Nat} (hN : N + 16 ≤ 96) (sf : SafeC p nr bs) (fr : Frame (FR s₀ bs N) s.mem s'.mem)
    (h' : Ctx (YV p) s₀ s') {j' : Nat} {cd' : Bool}
    (hz : ∀ i < p.ℓ, PolyIs s'.mem (Buf.addr s₀ (pZ i))
      (if i < j' then zHat p (vSig p s₀) i else toRq (vZ p (vSig p s₀) i)))
    (hcc : PolyIs s'.mem (Buf.addr s₀ pC) (if cd' then ntt C else C)) : CX p s₀ h A C j' cd' nr s' :=
  ⟨h', hc.norms, hc.hh, keepHint hp hN sf.h fr hc.hint,
    fun r hr s hs => keepPolyD hp (stkV hN) (sf.a r hr s hs) fr (hc.a r hr s hs), hz, hcc,
    by rw [acc_keepV hp hN sf.acc fr]; exact hc.gc,
    fun r hr => by rw [keepBytes hp (stkV hN) (sf.w r hr) fr]; exact hc.w r hr⟩

/-- `CX` after a piece that writes only `bs`, apart from `z` and `c`. -/
theorem CX.keep {p : Params} {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat → Nat → Poly} {C : Poly} {j : Nat}
    {cd : Bool} {nr : Nat} {s₀ s s' : State} (hc : CX p s₀ h A C j cd nr s) (hp : TPre (YV p) s₀)
    {bs : List Buf} {N : Nat} (hN : N + 16 ≤ 96) (sf : SafeC p nr bs)
    (sz : ∀ i < p.ℓ, (YV p).apart (pZ i) bs = true) (sc : (YV p).apart pC bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YV p) s₀ s') : CX p s₀ h A C j cd nr s' :=
  hc.update hp hN sf fr h' (fun i hi => keepPolyD hp (stkV hN) (sz i hi) fr (hc.z i hi))
    (keepPolyD hp (stkV hN) sc fr hc.c)

theorem w_row {p : Params} {r : Nat} (hr : r < p.k) : w1Len p * r + w1Len p ≤ p.k * w1Len p := by
  rw [Nat.mul_comm p.k]; exact mul_row hr

theorem w_rows {p : Params} {r nr : Nat} (hr : r < nr) (hnr : nr ≤ p.k) :
    w1Len p * r + w1Len p ≤ w1Len p * nr ∧ w1Len p * r + w1Len p ≤ p.k * w1Len p :=
  ⟨mul_row hr, w_row (Nat.lt_of_lt_of_le hr hnr)⟩

/-- Proves `SafeC` for buffers checked by `lv`, with `hnr : nr ≤ p.k`. -/
tactic_template "safeC " hF:term:max hnr:term:max : tactic => `(tactic| exact
  ⟨by lv $hF, fun r hr s hs => by lv $hF, by lv $hF, fun r hr => by
    have := VG.Proof.MlDsa.X86.Verify.w_rows hr $hnr
    lv $hF⟩)

theorem apart_append {Y : Lay} {b : Buf} {bs₁ bs₂ : List Buf} (h₁ : Y.apart b bs₁ = true)
    (h₂ : Y.apart b bs₂ = true) : Y.apart b (bs₁ ++ bs₂) = true := by
  simp only [Lay.apart, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁.1, h₁.2, h₂.2⟩

/-- `SafeC` of two lists of buffers, for both. -/
theorem SafeC.append {p : Params} {nr : Nat} {bs₁ bs₂ : List Buf} (h₁ : SafeC p nr bs₁) (h₂ : SafeC p nr bs₂) :
    SafeC p nr (bs₁ ++ bs₂) :=
  ⟨apart_append h₁.h h₂.h, fun r hr s hs => apart_append (h₁.a r hr s hs) (h₂.a r hr s hs),
    apart_append h₁.acc h₂.acc, fun r hr => apart_append (h₁.w r hr) (h₂.w r hr)⟩

/-- `SafeC` of a buffer of `scratch` below `Â`, apart from the hint, the result and the rows of `w₁`
so far, proved once for any buffer (`safeC` on a literal list of buffers costs seconds). -/
theorem SafeC.sc {p : Params} (hF : VFacts p) {nr : Nat} (hnr : nr ≤ p.k) {o l : Nat} (h0 : 0 < l)
    (h1 : o + l ≤ oACC ∨ oACC + 4 ≤ o) (h2 : o + l ≤ oB ∨ oB + w1Len p * nr ≤ o) (h3 : o + l ≤ oP 0 ∨ oP 8 ≤ o)
    (h4 : o + l ≤ oP 20) : SafeC p nr [sb o l] := by
  simp only [oACC, oB, oP] at h1 h2 h3 h4
  safeC hF hnr

/-- `SafeC` of no buffers. -/
theorem SafeC.nil {p : Params} (hF : VFacts p) {nr : Nat} (hnr : nr ≤ p.k) : SafeC p nr [] := by
  safeC hF hnr

theorem SafeC.cons_sc {p : Params} (hF : VFacts p) {nr : Nat} (hnr : nr ≤ p.k) {o l : Nat} {bs : List Buf}
    (h0 : 0 < l) (h1 : o + l ≤ oACC ∨ oACC + 4 ≤ o) (h2 : o + l ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o)
    (h3 : o + l ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + l ≤ oP 20) (h : SafeC p nr bs) : SafeC p nr (sb o l :: bs) := by
  have : w1Len p * nr ≤ 1024 := by
    have := Nat.mul_le_mul_left (w1Len p) hnr; rw [Nat.mul_comm (w1Len p) p.k] at this; have := hF.w1; omega_arith
  exact (SafeC.sc hF hnr h0 h1 (by omega_using [h2, this]) h3 h4).append (bs₁ := [_]) h

/-- Proves `SafeC` of a list of buffers of `scratch` below `Â` by `SafeC.cons_sc`, with `hnr : nr ≤ p.k`. -/
tactic_template "safeCs " hF:term:max hnr:term:max : tactic => `(tactic| (
                   repeat' (first
                     | with_reducible exact VG.Proof.MlDsa.X86.Verify.SafeC.nil $hF $hnr
                     | apply VG.Proof.MlDsa.X86.Verify.SafeC.cons_sc $hF $hnr)
                   all_goals (
                     have := ($hF).w1; have := ($hF).k; have := ($hF).l; have := ($hF).ct
                     try simp only [VG.Impl.MlDsa.X86.Verify.oP, VG.Impl.MlDsa.X86.Verify.oB, VG.Impl.MlDsa.X86.Verify.oACC,
                       VG.Impl.MlDsa.X86.Verify.oSS, VG.Impl.MlDsa.X86.Verify.oCT]
                     omega_arith)))

theorem ci_of_sc {p : Params} {s₀ s : State} (h : SC p s₀ s) : CI p s₀ 0 false 0 s := by
  obtain ⟨hh, ehh, hi⟩ := h.vb.hint
  obtain ⟨A, C, hA, hC, hG⟩ := h.ex
  exact ⟨hh, A, C, h.vb.ctx, h.vb.norms, ehh, hi, hA, fun i hi => by
    rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.not_lt_zero _)]; exact h.vb.z i hi, hC, hG,
    fun r hr => absurd hr (Nat.not_lt_zero _)⟩

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hP hF

theorem nttZ_piece {j : Nat} (hj : j < p.ℓ) :
    VP p (CI p · j false 0) (CI p · (j + 1) false 0) (nttAt P (pZ j)) :=
  inPlace_piece (Y := YV p) hP.ntt vS (oP (8 + j)) vS oSS (by lvd) (Nat.le_of_eq (YV_stk p).symm)
    (ht := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h⟩ => ⟨h.ctx, by have := (h.z j hj).1; exact this⟩)
    fun s₀ s s' hp ⟨hh, A, C, h⟩ h' fr post => by
      refine ⟨hh, A, C, h.update hp (N := 80) (by omega_using []) (by safeCs hF (Nat.zero_le p.k)) fr h' (fun i hi => ?_)
        (keepPolyD hp (stkV (by omega_using [])) (by lvd) fr h.c)⟩
      rcases (by omega_using [] : i < j ∨ i = j ∨ j < i) with hij | rfl | hij
      · have e := keepPolyD hp (stkV (by omega_using [])) (by lvd) fr (h.z i hi)
        simp only [hij, show i < j + 1 by omega_using [hij], ite_true] at e ⊢
        exact e
      · rw [ite_eq_left_iff.mpr fun h => absurd (Nat.lt_succ_self i) h]
        have e := (h.z i hi).2
        rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.lt_irrefl _)] at e
        rw [e] at post
        exact post
      · have e := keepPolyD hp (stkV (by omega_using [])) (by lvd) fr (h.z i hi)
        simp only [show ¬ i < j by omega_using [hij], show ¬ i < j + 1 by omega_using [hij], ite_false] at e ⊢
        exact e

theorem nttC_piece : VP p (CI p · p.ℓ false 0) (CI p · p.ℓ true 0) (nttAt P pC) :=
  inPlace_piece (Y := YV p) hP.ntt vS (oP 15) vS oSS (by lvd) (Nat.le_of_eq (YV_stk p).symm)
    (ht := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h⟩ => ⟨h.ctx, h.c.1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h⟩ h' fr post => by
      refine ⟨hh, A, C, h.update hp (N := 80) (by omega_using []) (by safeCs hF (Nat.zero_le p.k)) fr h'
        (fun i hi => keepPolyD hp (stkV (by omega_using [])) (by lvd) fr (h.z i hi)) ?_⟩
      have e := h.c.2
      simp only [Bool.false_eq_true, ite_false] at e
      rw [e] at post
      simpa using post

end

end VG.Proof.MlDsa.X86.Verify

end

end

/-!
# ML-DSA verification on x86 (32-bit): a row of `w′₁`

Row `r`, step by step, with what the temporaries hold (`RI`): `w′ = Σₛ Â[r, s]
ẑ[s]` (`dotAcc`), `ĉ t̂₁[r]` with `t̂₁[r]` from the argument `t1` (`T1Ok`), `w′ = NTT⁻¹(… - ĉ
t̂₁[r])` (`wRow`), its `UseHint`s with `h[r]` (`w1Row`), and their
`SimpleBitPack` to row `r` of `w1Encode(w′₁)` (`row_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Impl.MlDsa.X86.KeyGen (callP)
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt nttInv simpleBitPack)
open VG.Proof.MlDsa (PolyIs NatPolyIs Reduced polyAt HintIs)
open VG.Proof.MlDsa.Verify (vZ vHint zHat dotAcc t1Hat wRow w1Row vT1)
open VG.Spec.Sha3 (bytesAt)

/-- In row `r`, with the facts `Q` about the temporaries. -/
def RI (p : Params) (r : Nat)
    (Q : List (Vector Bool Spec.MlDsa.n) → (Nat → Nat → Poly) → Poly → State → Mem → Prop) (s₀ s : State) : Prop :=
  ∃ h A C, CX p s₀ h A C p.ℓ true r s ∧ Q h A C s₀ s.mem

theorem CX.zh {p : Params} {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat → Nat → Poly} {C : Poly} {cd : Bool}
    {nr : Nat} {s₀ s : State} (hc : CX p s₀ h A C p.ℓ cd nr s) {i : Nat} (hi : i < p.ℓ) :
    PolyIs s.mem (Buf.addr s₀ (pZ i)) (zHat p (vSig p s₀) i) := by
  have e := hc.z i hi
  simp only [hi, ite_true] at e
  exact e

theorem CX.ch {p : Params} {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat → Nat → Poly} {C : Poly} {j nr : Nat}
    {s₀ s : State} (hc : CX p s₀ h A C j true nr s) : PolyIs s.mem (Buf.addr s₀ pC) (ntt C) := by
  have e := hc.c
  simp only [ite_true] at e
  exact e

theorem natPoly_le {m : Mem} {a : Addr} {f : Vector Nat Spec.MlDsa.n} (h : NatPolyIs m a f) {b : Nat}
    (hb : ∀ i (hi : i < Spec.MlDsa.n), f[i] ≤ b) : ∀ i < Spec.MlDsa.n, (Proof.MlDsa.coeffAt m a i).toNat ≤ b :=
  fun i hi => by
    have e := congrArg (·[i]'hi) h
    simp only [Proof.MlDsa.natPolyAt, Vector.getElem_ofFn] at e
    rw [e]; exact hb i hi

/-- `t1` holds `t̂₁` of the public key, on entry. -/
abbrev T1Ok (p : Params) (s₀ : State) : Prop :=
  ∀ r < p.k, PolyIs s₀.mem (Buf.addr s₀ (tB r)) (t1Hat (vPk p s₀) r)

/-- A piece with a precondition `φ` on the initial state, which it keeps. -/
theorem piece_pure {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece Pre Pub A B c) :
    Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) (fun s₀ s => B s₀ s ∧ φ s₀) c where
  wp s₀ s hp ha := (h.wp s₀ s hp ha.1).mono fun _ hb => ⟨hb, ha.2⟩
  ct s₀ s₀' hp hp' hq := (h.ct s₀ s₀' hp hp' hq).mono (fun _ _ ⟨a, a'⟩ => ⟨a.1, a'.1⟩) fun _ _ h => h

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p) {r : Nat} (hr : r < p.k)
include hP hF hr

theorem mulW_row : VP p (CI p · p.ℓ true r)
    (RI p r fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r 1))
    (callP vS "vg_mldsa_multiply_ntt" P.mul [.buf pW, .buf (pA r 0), .buf (pZ 0)]) := by
  have hl := hF.l
  refine mul_piece (Y := YV p) _ _ _ _ _ _ hP.mul (by lvd) (Nat.le_of_eq (YV_stk p).symm)
    (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨_, _, _, h⟩ => ⟨h.ctx, (h.a r hr 0 (by omega_using [hl])).1, (h.zh (by omega_using [hl])).1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr)) (fun i hi => by lvd) (by lvd) fr h', ?_⟩
  rw [(h.a r hr 0 (by omega_using [hl])).2, (h.zh (by omega_using [hl])).2] at out
  show PolyIs _ _ (Spec.MlDsa.add Spec.MlDsa.zero _)
  rw [Proof.MlDsa.Verify.add_zero_left]
  exact out

theorem mulAddW_row {j : Nat} (hj : j < p.ℓ) :
    VP p (RI p r fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r j))
      (RI p r fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r (j + 1)))
      (mulAddS P r j) := by
  have hl := hF.l
  refine mulAdd_piece (Y := YV p) _ _ _ _ _ _ hP.mulAdd (by lvd) (Nat.le_of_eq (YV_stk p).symm)
    (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨_, _, _, h, hw⟩ => ⟨h.ctx, hw.1, (h.a r hr j hj).1, (h.zh hj).1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr)) (fun i hi => by lvd) (by lvd) fr h', ?_⟩
  rw [hw.2, (h.a r hr j hj).2, (h.zh hj).2] at out
  exact out

theorem mulT_row : VP p (fun s₀ s => RI p r (fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r p.ℓ)) s₀ s ∧
      T1Ok p s₀)
    (fun s₀ s => RI p r (fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r p.ℓ) ∧
      PolyIs m (Buf.addr s₀ pT2) (Spec.MlDsa.multiplyNTT (ntt C) (t1Hat (vPk p s₀) r))) s₀ s ∧ T1Ok p s₀)
    (callP vS "vg_mldsa_multiply_ntt" P.mul [.buf pT2, .buf pC, .buf (tB r)]) := by
  have tp : ∀ {s₀ s : State}, TPre (YV p) s₀ → Ctx (YV p) s₀ s → T1Ok p s₀ →
      PolyIs s.mem (Buf.addr s₀ (tB r)) (t1Hat (vPk p s₀) r) := fun hp hc ht =>
    Proof.MlDsa.Verify.polyIs_congr (fun k hk => hc.ro hp (b := tB r) (by lvd) rfl hk) (ht r hr)
  exact mul_piece (Y := YV p) _ _ _ _ _ _ hP.mul (by lvd) (Nat.le_of_eq (YV_stk p).symm)
    (ht := .block []) (by kernel_rfl) (fun _ _ hp ⟨⟨_, _, _, h, _⟩, ht⟩ => ⟨h.ctx, h.ch.1, (tp hp h.ctx ht).1⟩)
    fun s₀ s s' hp ⟨⟨hh, A, C, h, hw⟩, ht⟩ h' fr out => ⟨⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr)) (fun i hi => by lvd) (by lvd) fr h',
      keepPolyD hp (stkV (by omega_using [])) (by lvd) fr hw, by rw [h.ch.2, (tp hp h.ctx ht).2] at out; exact out⟩, ht⟩

theorem sub_row : VP p (RI p r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r p.ℓ) ∧
      PolyIs m (Buf.addr s₀ pT2) (Spec.MlDsa.multiplyNTT (ntt C) (t1Hat (vPk p s₀) r)))
    (RI p r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (Spec.MlDsa.sub (dotAcc p (vSig p s₀) A r p.ℓ)
      (Spec.MlDsa.multiplyNTT (ntt C) (t1Hat (vPk p s₀) r))))
    (callP vS "vg_mldsa_sub" P.sub [.buf pW, .buf pT2]) :=
  acc_piece (Y := YV p) hP.sub _ _ _ _ (by lvd) (Nat.le_of_eq (YV_stk p).symm)
    (ht := .block []) (by kernel_rfl) (fun _ _ _ ⟨_, _, _, h, hw, ht⟩ => ⟨h.ctx, hw.1, ht.1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw, ht⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr)) (fun i hi => by lvd) (by lvd) fr h', by rw [hw.2, ht.2] at out; exact out⟩

theorem inv_rowV : VP p (RI p r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (Spec.MlDsa.sub
      (dotAcc p (vSig p s₀) A r p.ℓ) (Spec.MlDsa.multiplyNTT (ntt C) (t1Hat (vPk p s₀) r))))
    (RI p r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (wRow p (vPk p s₀) (vSig p s₀) A (ntt C) r))
    (callP vS "vg_mldsa_inv_ntt" P.invNtt [.buf pW, .buf (ssB 1024)]) :=
  inPlace_piece (Y := YV p) hP.invNtt vS (oP 18) vS oSS (by lvd) (Nat.le_of_eq (YV_stk p).symm)
    (ht := .block []) (by kernel_rfl) (fun _ _ _ ⟨_, _, _, h, hw⟩ => ⟨h.ctx, hw.1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr)) (fun i hi => by lvd) (by lvd) fr h', by rw [hw.2] at out; exact out⟩

omit hP in
theorem addr_pB {s₀ : State} (hp : TPre (YV p) s₀) :
    Buf.addr s₀ (pB r) = Buf.addr s₀ (hB p.k) + BitVec.ofNat 64 (1024 * r) := by
  rw [Buf.addr_eq hp (b := pB r) (by lvd), Buf.addr_eq hp (b := hB p.k) (by lvd), BitVec.add_assoc,
    ← BitVec.ofNat_add]
  simp only [oP]

theorem hint_row : VP p (RI p r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (wRow p (vPk p s₀) (vSig p s₀) A (ntt C) r))
    (RI p r fun h A C s₀ m => NatPolyIs m (Buf.addr s₀ pW1) (w1Row p (vPk p s₀) (vSig p s₀) A (ntt C) h r))
    (callP vS "vg_mldsa_use_hint" P.useHint [.buf (pB r), .buf pW, .imm p.γ₂, .buf pW1]) :=
  useHint_piece (Y := YV p) hP.useHint vS (oP r) vS (oP 18) p.γ₂ vS (oP 19) hF.g2 (by lvd)
    (Nat.le_of_eq (YV_stk p).symm) (ht := .block []) (by kernel_rfl) (fun _ _ _ ⟨_, _, _, h, hw⟩ => ⟨h.ctx, hw.1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr)) (fun i hi => by lvd) (by lvd) fr h', by
        have e := addr_pB hF hr hp
        simp only [pB, sb] at e
        rw [hw.2, e, Proof.MlDsa.Verify.hintAt_row h.hint hr] at out
        exact out⟩

theorem pack_row : VP p (RI p r fun h A C s₀ m =>
      NatPolyIs m (Buf.addr s₀ pW1) (w1Row p (vPk p s₀) (vSig p s₀) A (ntt C) h r))
    (CI p · p.ℓ true (r + 1))
    (callP vS "vg_mldsa_simple_bit_pack" P.simpleBitPack
      [.buf pW1, .imm (w1Max p), .buf (sb (oB + w1Len p * r) (w1Len p)), .imm (w1Len p)]) := by
  have hwr := w_row hr
  refine sbp_piece (Y := YV p) hP.simpleBitPack vS (oP 19) (w1Max p) vS (oB + w1Len p * r) (w1Len p) hF.sbp.1
    hF.sbp.2 (by lvd) (Nat.le_of_eq (YV_stk p).symm) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h, hw⟩ => ⟨h.ctx, natPoly_le hw fun i hi => by
      simp only [w1Row, Vector.getElem_zipWith]
      exact Proof.MlDsa.Verify.useHint_le hF.g2 _ _⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw⟩ h' fr out => ⟨hh, A, C, ?_⟩
  have hc := h.keep hp (N := 80) (by omega_using []) (by safeCs hF (Nat.le_of_lt hr)) (fun i hi => by lvd) (by lvd) fr h'
  refine ⟨hc.ctx, hc.norms, hc.hh, hc.hint, hc.a, hc.z, hc.c, hc.gc, fun r' hr' => ?_⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
  · have := w_rows hr' (Nat.le_of_lt hr)
    rw [keepBytes hp (stkV (by omega_using [])) (by lvd) fr]; exact h.w r' hr'
  · rw [hw] at out; exact out

theorem row_piece : VP p (fun s₀ s => CI p s₀ p.ℓ true r s ∧ T1Ok p s₀)
    (fun s₀ s => CI p s₀ p.ℓ true (r + 1) s ∧ T1Ok p s₀) (row P p r) := by
  have hl := hF.l
  unfold row
  refine (piece_pure (T1Ok p) (mulW_row hP hF hr)).seq ?_
  refine Piece.seq (B := fun s₀ s => RI p r (fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r p.ℓ)) s₀ s ∧
      T1Ok p s₀)
    (piece_pure (T1Ok p) ((seqR_piece (I := fun j => RI p r fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r j))
      (p.ℓ - 1) 1 fun j _ hj => mulAddW_row hP hF hr (by omega_using [hl, hj])).mono (fun _ _ _ h => h)
      fun _ _ _ h => by rwa [show 1 + (p.ℓ - 1) = p.ℓ by omega_using [hl]] at h)) ?_
  exact (mulT_row hP hF hr).seq ((piece_pure (T1Ok p) (sub_row hP hF hr)).seq
    ((piece_pure (T1Ok p) (inv_rowV hP hF hr)).seq ((piece_pure (T1Ok p) (hint_row hP hF hr)).seq
      (piece_pure (T1Ok p) (pack_row hP hF hr)))))

end

end VG.Proof.MlDsa.X86.Verify

end

/-!
# ML-DSA verification on x86 (32-bit): `Â` and `c`

`ρ` copied to the seed, the rows of `Â` (`aRow_piece`), then `c =
SampleInBall(c̃)` masked with its result (`samples_piece`): from the result 1
to `SC`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Spec.MlDsa (Params Poly IPoly Bounds minBounds rejNTTPoly sampleInBall toRq)
open VG.Proof.MlDsa (PolyIs Reduced polyAt)
open VG.Proof.MlDsa.Verify (vZ vHint vRho vCt aSeed)
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params)

/-- After `SampleInBall`. -/
structure SB (s₀ s : State) : Prop where
  vb : VB p s₀ s
  ex : ∃ A : Nat → Nat → Poly, (∀ r s', Before p (8 * p.k) r s' → PolyIs s.mem (Buf.addr s₀ (pA r s')) (A r s')) ∧
    GA p s₀ (8 * p.k) A (accV s₀ s)
  red : s.gpr .eax = 1 → Reduced s.mem (Buf.addr s₀ pC)
  out : Spec.MlDsa.Outcome (fun b => (sampleInBall p.τ b.ball (vCt p (vSig p s₀))).map toRq) (s.gpr .eax)
    (polyAt s.mem (Buf.addr s₀ pC))

end

/-- Whether `Â` is given. -/
def keyB (s₀ : State) : Bool := s₀.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32 != 0

/-- If `Â` is given, its slots hold it on entry. -/
def KIn (p : Params) (s₀ : State) : Prop := keyB s₀ = true → ∃ A : Nat → Nat → Poly, ∀ r < p.k, ∀ s < p.ℓ,
  rejNTTPoly Spec.MlDsa.maxBounds.rejNTT (aSeed (vPk p s₀) r s) = some (A r s) ∧
    PolyIs s₀.mem (Buf.addr s₀ (pA r s)) (A r s)

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hF

theorem keyB_pub {s₀ s₀' : State} (hp : TPre (YV p) s₀) (hp' : TPre (YV p) s₀') (hq : TPub (YV p) (lkC p) s₀ s₀') :
    keyB s₀ = keyB s₀' := by
  have e := (List.cons.inj hq.2.2).1
  unfold keyB
  rw [Buf.addr_eq hp (b := sb oKEYS 4) (by lvd), Buf.addr_eq hp' (b := sb oKEYS 4) (by lvd)]
  simp only [keysAt] at e
  by_cases h₁ : s₀.mem.readW ((arg s₀ 3).setWidth 64 + BitVec.ofNat 64 oKEYS) 32 = 0 <;>
    by_cases h₂ : s₀'.mem.readW ((arg s₀' 3).setWidth 64 + BitVec.ofNat 64 oKEYS) 32 = 0 <;>
    simp only [vS, h₁, h₂, ↓reduceIte] at e ⊢
  · cases e
  · cases e
  · rw [bne_iff_ne.mpr h₁, bne_iff_ne.mpr h₂]

theorem rho_piece : VP p (fun s₀ s => (VB p s₀ s ∧ accV s₀ s = 1) ∧ Kept p s₀ s)
    (fun s₀ s => SA p s₀ 0 s ∧ Kept p s₀ s) (copyW vS ⟨0, 0, 32⟩ (sb oSB 32) 8) :=
  copyW_piece (Y := YV p) 0 0 vS oSB 8 (by decide) (by decide) (by lvd) (h₁ := .block []) (by kernel_rfl)
    (by native_taint_decide) (fun _ _ _ h => h.1.1.ctx) fun s₀ s s' hp ⟨h, hk⟩ h' fr cp => by
      have fr' : Frame (FR s₀ [sb oSB 32] 0) s.mem s'.mem := fr1 fr
      refine ⟨?_, hk.keep hp (N := 0) (by omega_using []) (by lvd) (fun r hr s hs => by lvd) fr'⟩
      refine ⟨h.1.keep hp (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd) fr' h', ?_,
        fun _ _ => toRq Proof.MlDsa.KeyGen.zeroI, fun r s hb => absurd hb.2 (by omega_using []),
        .inl ⟨by rw [acc_keepV hp (N := 0) (by omega_using []) (by lvd) fr']; exact h.2, minBounds,
          fun r s hb => absurd hb.2 (by omega_using [])⟩⟩
      rw [show (32 : Nat) = 4 * 8 from rfl, cp, ← show (32 : Nat) = 4 * 8 from rfl,
        pk_slice hF hp h.1.ctx (by lvd), List.drop_zero]
      rfl

include hP

/-- `Â`, given or sampled. -/
theorem matrix_piece : VP p (fun s₀ s => (SA p s₀ 0 s ∧ Kept p s₀ s) ∧ KIn p s₀) (SA p · (8 * p.k))
    (ifNoKeys (Impl.MlDsa.X86.KeyGen.seqR (aRow P p) 0 p.k)) := by
  have hl := hF.l
  refine ifNoKeys_piece (Y := YV p) keyB (by lvd) (by native_taint_decide) (fun _ _ _ h => h.1.1.vb.ctx)
    (fun s₀ s s' hp h h' m => ⟨⟨h.1.1.keep hp (bs := []) (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd)
      (by lvd) (by lvd) (fun r s hb => absurd hb.2 (Nat.not_lt_zero _)) (by rw [m]; exact Frame.refl _ _) h',
      h.1.2.mem m⟩, h.2⟩)
    (fun s₀ s _ h => by
      show (s.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32 != 0) = _
      rw [h.1.2.keys]; rfl)
    (fun _ _ hp hp' hq => keyB_pub hF hp hp' hq)
    (((seqR_piece (I := fun r => (SA p · (8 * r))) p.k 0 fun r _ hr => aRow_piece hP hF (by omega_using [hr])).mono
      (fun _ _ _ h => h.1.1.1) fun _ _ _ h => by simpa using h))
    fun s₀ s hp h hb => ?_
  obtain ⟨A, hA⟩ := h.2 hb
  obtain ⟨_, -, hG⟩ := h.1.1.ex
  have lt : ∀ {r s' : Nat}, Before p (8 * p.k) r s' → r < p.k := fun hb => by
    have := hb.1; have := hb.2; omega
  refine ⟨h.1.1.vb, h.1.1.rho, A, fun r s' hb => ?_, ?_⟩
  · exact Proof.MlDsa.Verify.polyIs_congr (h.1.2.a r (lt hb) s' hb.1) (hA r (lt hb) s' hb.1).2
  · rcases hG with ⟨e, _⟩ | hG
    · exact .inl ⟨e, Spec.MlDsa.maxBounds, fun r s' hb => (hA r (lt hb) s' hb.1).1⟩
    · exact .inr hG

theorem ball_call : VP p (SA p · (8 * p.k)) (SB p)
    (Impl.MlDsa.X86.KeyGen.callPR vS "vg_mldsa_sample_in_ball" P.ball
      [.buf ⟨2, 0, p.ctildeLen⟩, .imm p.ctildeLen, .imm p.τ, .buf pC, .buf (ssB 2048)]) :=
  ball_piece (Y := YV p) hP.ball 2 0 p.ctildeLen p.τ vS (oP 15) vS oSS hF.ball (by lvd)
    (Nat.le_of_eq (YV_stk p).symm) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.vb.ctx)
    (fun s₀ s₀' s s' hp hp' hq h h' => by
      rw [sig_slice hF hp h.vb.ctx (by lvd), sig_slice hF hp' h'.vb.ctx (by lvd), (inputs_pub hq).2.2])
    fun s₀ s s' hp h h' fr red out => by
      obtain ⟨A, hA, hG⟩ := h.ex
      refine ⟨h.vb.keep hp (N := 80) (by omega_using []) (by lvd) (fun j hj => by lvd) fr h',
        ⟨A, fun r s hb => keepPolyD hp (stkV (by omega_using [])) (by have := hb.1; have := hb.2; lv hF) fr (hA r s hb), ?_⟩,
        red, ?_⟩
      · rw [acc_keepV hp (N := 80) (by omega_using []) (by lvd) fr]; exact hG
      · rw [sig_slice hF hp h.vb.ctx (by lvd), List.drop_zero] at out
        exact out

omit hP in
theorem ball_mask : VP p (SB p) (SC p) (maskA oACC (oP 15)) := by
  have hl := hF.l
  refine maskA_piece (Y := YV p) oACC (oP 15) (by lvd) (maskA_tt _) (fun _ _ _ h => h.vb.ctx)
    fun s₀ s s' hp h h' fr ha hc => ?_
  simp only [YV_sc] at fr ha hc
  obtain ⟨A, hA, hG⟩ := h.ex
  have r01 : s.gpr .eax = 0 ∨ s.gpr .eax = 1 := by
    rcases h.out with ⟨e, _⟩ | ⟨e, _⟩
    exacts [.inr e, .inl e]
  obtain ⟨m1, m0⟩ := Proof.MlDsa.KeyGen.masked r01 hc
  have a01 : accV s₀ s = 0 ∨ accV s₀ s = 1 := by
    rcases hG with ⟨e, _⟩ | ⟨e, _⟩
    exacts [.inr e, .inl e]
  obtain ⟨-, aiff⟩ := Proof.MlDsa.KeyGen.acc_and a01 r01
  have fr' : Frame (FR s₀ [sb oACC 4, pC] 0) s.mem s'.mem := fr2 fr
  have ea : accV s₀ s' = accV s₀ s &&& s.gpr .eax := ha
  have bf : ∀ r < p.k, ∀ s < p.ℓ, Before p (8 * p.k) r s := fun r hr s hs => ⟨hs, by omega_using [hl, hr, hs]⟩
  refine ⟨h.vb.keep hp (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd) fr' h', A,
    polyAt s'.mem (Buf.addr s₀ pC), fun r hr s hs => keepPolyD hp (stkV (by omega_using [])) (by lvd) fr'
      (hA r s (bf r hr s hs)), ⟨?_, rfl⟩, ?_⟩
  · rcases r01 with e0 | e1
    · exact (m0 e0).1
    · exact (m1 e1).2.2 (h.red e1)
  · rw [ea]
    rcases hG with ⟨h1, b, hb⟩ | ⟨h0, hn⟩
    · rcases h.out with ⟨ho, b', hb'⟩ | ⟨ho, hn⟩
      · obtain ⟨c, hc, hcC⟩ := Option.map_eq_some_iff.mp hb'
        refine .inl ⟨aiff.mpr ⟨h1, ho⟩, Proof.MlDsa.Verify.bmax b b', c, fun r hr s hs =>
          Proof.MlDsa.Verify.rejNTTPoly_mono (Proof.MlDsa.Verify.bmax_left b b').rejNTT (hb r s (bf r hr s hs)),
          Proof.MlDsa.Verify.sampleInBall_mono (Proof.MlDsa.Verify.bmax_right b b').ball hc, ?_⟩
        rw [hcC, (m1 ho).2.1]
      · rw [ho, h1]
        obtain ⟨hh, ehh, -⟩ := h.vb.hint
        refine .inr ⟨by decide, ?_⟩
        show Spec.MlDsa.verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true
        rw [Proof.MlDsa.Verify.verifyMu_ball_none minBounds _ _ ehh (Option.map_eq_none_iff.mp hn)]
        exact fun h => nomatch h
    · rw [h0]
      exact .inr ⟨BitVec.zero_and, hn⟩

theorem samples_piece : VP p (fun s₀ s => ((VB p s₀ s ∧ accV s₀ s = 1) ∧ Kept p s₀ s) ∧ KIn p s₀) (SC p)
    (samples P p) := by
  unfold samples
  exact (piece_pure (KIn p) (rho_piece hF)).seq ((matrix_piece hP hF).seq ((ball_call hP hF).seq (ball_mask hF)))

end

end VG.Proof.MlDsa.X86.Verify

end

/-!
# ML-DSA verification on x86 (32-bit): `c̃′` and the result

`c̃′ = H(μ ‖ w1Encode(w′₁), λ/4)` (`hash_piece`), and the result ANDed with
`c̃′ = c̃` (`cmp_piece`): with the samplers' outputs those of the standard for
bounds `b`, the result is 1 exactly when `verifyMu` is true for `b`
(`verifyMu_rows`), and it stays 0 if verification is not true within the least
bounds, which is the contract's postcondition (`VFin`, `compute_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt simpleBitPack minBounds)
open VG.Proof.MlDsa (PolyIs polyAt HintIs)
open VG.Proof.MlDsa.Verify (vZ vHint vCt w1Row)
open VG.Spec.Sha3 (bytesAt)

theorem flatMap_congr_mem' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr_mem' fun y hy => h y (List.mem_cons_of_mem _ hy)]

section
variable (p : Params) (s₀ : State)

/-- `c̃′`, with the hint `h`, `Â` and `c` of the samplers. -/
abbrev ctOf (h : List (Vector Bool Spec.MlDsa.n)) (A : Nat → Nat → Poly) (C : Poly) : List Byte :=
  Spec.MlDsa.H (vMu s₀ ++ (List.range p.k).flatMap fun r =>
    simpleBitPack (w1Row p (vPk p s₀) (vSig p s₀) A (ntt C) h r) (w1Max p)) p.ctildeLen

/-- After the hash. -/
def CH (s : State) : Prop :=
  ∃ h A C, CX p s₀ h A C p.ℓ true p.k s ∧ bytesAt s.mem (Buf.addr s₀ (sb oCT p.ctildeLen)) p.ctildeLen = ctOf p s₀ h A C

end

section
variable {p : Params} (hF : VFacts p)
include hF

theorem hash_piece : VP p (CI p · p.ℓ true p.k) (CH p)
    (hash2 vS 0 200 136 0x1f ⟨1, 0, 64⟩ (sb oB (p.k * w1Len p)) (sb oCT p.ctildeLen)) := by
  have hw := hF.w1; have hct := hF.ct
  refine hash2_piece (Y := YV p) 0 200 136 0x1f ⟨1, 0, 64⟩ (sb oB (p.k * w1Len p)) (sb oCT p.ctildeLen)
    Proof.MlKem.rate136 (by lvd) (by rw [YV_stk]; omega_using []) (by decide) (by show p.k * w1Len p < 2 ^ 32; omega_using [hw])
    (by show p.ctildeLen < 2 ^ 32; omega_using [hct]) (by native_taint_decide) (h₁ := .block []) (by kernel_rfl)
    (h₂ := .block []) (by kernel_rfl) (h₃ := .block []) (by kernel_rfl) (h₄ := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h⟩ => h.ctx) fun s₀ s s' hp ⟨hh, A, C, h⟩ h' fr out => ⟨hh, A, C,
      h.keep hp (N := 40) (by omega_using []) (by safeCs hF (Nat.le_refl p.k)) (fun i hi => by lvd) (by lvd) fr h', ?_⟩
  rw [out, sponge_H, Ctx.roBytes hp h.ctx (b := ⟨1, 0, 64⟩) (by lvd) rfl]
  refine congrArg (fun x => Spec.MlDsa.H (vMu s₀ ++ x) p.ctildeLen) ?_
  have a0 := Buf.addr_eq hp (b := sb oB (p.k * w1Len p)) (by lvd)
  show bytesAt s.mem (Buf.addr s₀ (sb oB (p.k * w1Len p))) (p.k * w1Len p) = _
  rw [a0, Nat.mul_comm, Proof.MlDsa.KeyGen.bytesAt_pieces]
  refine flatMap_congr_mem' fun r hr => ?_
  have hr := List.mem_range.mp hr
  have := w_rows hr (Nat.le_refl _)
  rw [← Buf.addr_eq hp (b := wB p r) (by lvd)]
  exact h.w r hr

omit hF in
theorem mask_and {P : Prop} [Decidable P] {x : Bool} (hx : x = true ↔ P) :
    (1 : BitVec 32) &&& Proof.MlKem.X86.Decaps.mask P = if x then 1 else 0 := by
  by_cases hP : P
  · rw [show x = true from hx.mpr hP]; simp [Proof.MlKem.X86.Decaps.mask, hP]
  · rw [show x = false by cases x <;> simp_all]; simp [Proof.MlKem.X86.Decaps.mask, hP]

theorem cmp_piece' : VP p (CH p) (VFin p) (cmpAnd (sb oCT p.ctildeLen) ⟨2, 0, p.ctildeLen⟩ p.ctildeLen) := by
  have hct := hF.ct
  refine cmpAnd_piece (Y := YV p) (a := sb oCT p.ctildeLen) (b := ⟨2, 0, p.ctildeLen⟩) rfl (by lvd) (by lvd)
    (by lvd) rfl (by show p.ctildeLen < 2 ^ 32; omega_using [hct]) (h₁ := .block []) (by kernel_rfl) (by native_taint_decide)
    (by native_taint_decide) (fun _ _ _ ⟨_, _, _, h, _⟩ => h.ctx) fun s₀ s s' hp ⟨hh, A, C, h, hct'⟩ h' m' => ⟨h', ?_⟩
  have ea : accV s₀ s' = accV s₀ s &&& Proof.MlKem.X86.Decaps.mask
      (ctOf p s₀ hh A C = vCt p (vSig p s₀)) := by
    rw [accV, m', acc_write]
    show _ &&& Proof.MlKem.X86.Decaps.mask (bytesAt s.mem (Buf.addr s₀ (sb oCT p.ctildeLen)) p.ctildeLen =
      bytesAt s.mem (Buf.addr s₀ ⟨2, 0, p.ctildeLen⟩) p.ctildeLen) = _
    rw [hct', sig_slice hF hp h.ctx (by lvd), List.drop_zero]
    rfl
  rw [ea]
  rcases h.gc with ⟨h1, b, c, hA, hc, rfl⟩ | ⟨h0, hn⟩
  · have hv := Proof.MlDsa.Verify.verifyMu_rows p b (vPk p s₀) (vMu s₀) (vSig p s₀) h.hh h.hint.1 hA hc
    have hn : decide (Spec.MlDsa.normR ((List.range p.ℓ).map (vZ p (vSig p s₀))) < p.γ₁ - p.β) = true :=
      decide_eq_true ((Proof.MlDsa.Verify.normR_vZ_iff hF.beta.1 p hF.g1 _).mpr h.norms)
    rw [hn, Bool.true_and] at hv
    rw [h1]
    exact Proof.MlDsa.Verify.post_of_value (fun _ _ _ h₁ h₂ h => Proof.MlDsa.Verify.verifyMu_mono h₁ h₂ h) hv _
      (mask_and (by rw [beq_iff_eq]; exact eq_comm))
  · rw [h0]
    exact .inr ⟨BitVec.zero_and, hn⟩

end

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hP hF

theorem compute_piece : VP p (fun s₀ s => SC p s₀ s ∧ T1Ok p s₀) (fun s₀ s => VFin p s₀ s ∧ T1Ok p s₀)
    (compute P p) := by
  have hl := hF.l; have hk := hF.k
  unfold compute
  refine Piece.seq (B := fun s₀ s => CI p s₀ p.ℓ false 0 s ∧ T1Ok p s₀)
    (piece_pure (T1Ok p) ((seqR_piece (I := fun j => (CI p · j false 0)) p.ℓ 0
      fun j _ hj => nttZ_piece hP hF (by omega_using [hj])).mono (fun _ _ _ h => ci_of_sc h)
        fun _ _ _ h => by simpa using h)) ?_
  refine (piece_pure (T1Ok p) (nttC_piece hP hF)).seq ?_
  refine Piece.seq (B := fun s₀ s => CI p s₀ p.ℓ true p.k s ∧ T1Ok p s₀)
    ((seqR_piece (I := fun r s₀ s => CI p s₀ p.ℓ true r s ∧ T1Ok p s₀) p.k 0
      fun r _ hr => row_piece hP hF (by omega_using [hr])).mono (fun _ _ _ h => h) fun _ _ _ h => by simpa using h) ?_
  exact piece_pure (T1Ok p) ((hash_piece hF).seq (cmp_piece' hF))

end

end VG.Proof.MlDsa.X86.Verify

end

/-!
# ML-DSA verification on x86 (32-bit): the body

The body, piece by piece (`body_piece`), for any parameter set of Table 1 and
any verified implementations of the primitives: `HintBitUnpack`, a branch on
its result (which depends only on the signature), `z` and its norms, a branch
on them (which depend only on the signature), the samplers and the rest; it
returns the result, as the contract says (`VFin`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Impl.MlDsa.X86.KeyGen (seqR)
open VG.Spec.MlDsa (Params minBounds)
open VG.Spec.Sha3 (bytesAt)

/-- The body's end: the postcondition, and `eax` the result. -/
abbrev Done (p : Params) (s₀ s : State) : Prop := VFin p s₀ s ∧ s.gpr .eax = accV s₀ s

/-- What the core is given: `t̂₁`, and maybe `Â`. -/
abbrev Given (p : Params) (s₀ : State) : Prop := T1Ok p s₀ ∧ KIn p s₀

theorem hOf_pub {p : Params} {s₀ s₀' : State} (hq : TPub (YV p) (lkC p) s₀ s₀') : hOf p s₀ = hOf p s₀' := by
  simp only [hOf, (inputs_pub hq).2.2]

theorem norms_pub {p : Params} {s₀ s₀' : State} (hq : TPub (YV p) (lkC p) s₀ s₀') :
    decide (NormsOk p s₀ p.ℓ) = decide (NormsOk p s₀' p.ℓ) := by
  simp only [NormsOk, (inputs_pub hq).2.2]

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hP hF

/-- Once the norms of `z` are within the bound. -/
theorem ok2_piece : VP p (fun s₀ s => (ZI p s₀ p.ℓ s ∧ Given p s₀) ∧ decide (NormsOk p s₀ p.ℓ) = true)
    (fun s₀ s => VFin p s₀ s ∧ Given p s₀) (.seq (samples P p) (compute P p)) :=
  (piece_pure (Given p) ((piece_pure (T1Ok p) (samples_piece hP hF)).seq (compute_piece hP hF))).mono
    (fun _ _ _ ⟨⟨h, hg⟩, hn⟩ => by
      have hn := of_decide_eq_true hn
      exact ⟨⟨⟨⟨⟨⟨h.ctx, h.hint, h.z, hn⟩, by rw [h.acc, ifp hn _ _]⟩, h.kept⟩, hg.2⟩, hg.1⟩, hg⟩)
    fun _ _ _ h => ⟨h.1.1, h.2⟩

/-- Once the hint is well formed. -/
theorem ok1_piece : VP p (fun s₀ s => (H1 p s₀ s ∧ (hOf p s₀).isSome = true) ∧ Given p s₀)
    (fun s₀ s => VFin p s₀ s ∧ Given p s₀)
    (.seq (seqR (zOne P p) 0 p.ℓ) (ifOk (.seq (samples P p) (compute P p)))) := by
  refine Piece.seq (B := fun s₀ s => ZI p s₀ p.ℓ s ∧ Given p s₀)
    (piece_pure (Given p) ((seqR_piece (I := fun i => (ZI p · i)) p.ℓ 0
    fun i _ hi => zOne_piece hP hF (by omega_using [hi])).mono (fun s₀ s _ ⟨h, hs⟩ => ?_) fun _ _ _ h => by simpa using h)) ?_
  · rcases h.2.1 with ⟨e, ho⟩ | ⟨_, hn⟩
    · exact ⟨h.1, ho, fun j hj => absurd hj (Nat.not_lt_zero _), by
        rw [e, ifp (fun j hj => absurd hj (Nat.not_lt_zero _)) _ _], h.2.2⟩
    · rw [hn] at hs; exact absurd hs (by decide)
  refine ifOk_piece (Y := YV p) (fun s₀ => decide (NormsOk p s₀ p.ℓ)) (by lvd) (by native_taint_decide)
    (fun _ _ _ h => h.1.ctx) (fun s₀ s s' _ h h' m => ⟨⟨h', ?_, ?_, ?_, h.1.kept.mem m⟩, h.2⟩) (fun s₀ s _ h => ?_)
    (fun _ _ _ _ hq => norms_pub hq) (ok2_piece hP hF) fun s₀ s _ h hn => ⟨⟨h.1.ctx, .inr ⟨?_, ?_⟩⟩, h.2⟩
  · obtain ⟨hh, e, hi⟩ := h.1.hint; exact ⟨hh, e, by rw [m]; exact hi⟩
  · intro j hj; rw [m]; exact h.1.z j hj
  · rw [accV, m]; exact h.1.acc
  · show (accV s₀ s != 0) = _
    rw [h.1.acc]
    by_cases hn : NormsOk p s₀ p.ℓ
    · rw [ifp hn _ _, decide_eq_true hn]; rfl
    · rw [ifn hn _ _, decide_eq_false hn]; rfl
  · rw [h.1.acc, ifn (of_decide_eq_false hn) _ _]
  · obtain ⟨hh, e, -⟩ := h.1.hint
    show Spec.MlDsa.verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true
    exact Proof.MlDsa.Verify.verifyMu_norm minBounds _ _ e fun hlt =>
      of_decide_eq_false hn ((Proof.MlDsa.Verify.normR_vZ_iff hF.beta.1 p hF.g1 _).mp hlt)

omit hP in
theorem ret_piece : VP p (VFin p) (Done p) (.block [.mov .eax (.mem (at_ .esi oACC))]) :=
  ld32_piece (Y := YV p) oACC (by lvd) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1)
    fun s₀ s s' _ h h' m e => ⟨⟨h', by rw [accV, m]; exact h.2⟩, by rw [e, accV, m]; rfl⟩

omit hP in
theorem kept_p0 {s₀ s : State} (hp : TPre (YV p) s₀) (m : s.mem = (P0 s₀).mem) : Kept p s₀ s := by
  refine ⟨?_, fun r hr s' hs i hi => ?_⟩
  · rw [m]; exact Mem.readW_congr fun i hi => p0_keep hp (b := sb oKEYS 4) (by lvd) i hi
  · rw [m]; exact p0_keep hp (b := pA r s') (by lvd) i hi

theorem body_piece : VP p (fun s₀ s => s = P0 s₀ ∧ Given p s₀) (fun s₀ s => Done p s₀ s ∧ Given p s₀) (body P p) := by
  unfold body
  refine (piece_pure (Given p) ((ldscM_piece (Y := YV p) (ht := .block []) (by kernel_rfl)).mono (fun _ _ _ h => h)
    fun s₀ s hp h => ⟨h.1, kept_p0 hF hp h.2⟩)).seq
    ((piece_pure (Given p) (hint_piece hP hF)).seq ?_)
  refine Piece.seq (ifOk_piece (Y := YV p) (fun s₀ => (hOf p s₀).isSome) (by lvd) (by native_taint_decide)
    (fun _ _ _ h => h.1.1) (fun s₀ s s' _ h h' m => ⟨⟨h', ?_, h.1.2.2.mem m⟩, h.2⟩) (fun s₀ s _ h => ?_) (fun _ _ _ _ hq => by
      rw [hOf_pub hq]) ((ok1_piece hP hF).mono (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) fun _ _ _ h => h)
      fun s₀ s _ h hn => ⟨⟨h.1.1, .inr ⟨?_, ?_⟩⟩, h.2⟩) (piece_pure (Given p) (ret_piece hF))
  · rcases h.1.2.1 with ⟨e, hh, eh, hi⟩ | ⟨e, hn⟩
    · exact .inl ⟨by rw [accV, m]; exact e, hh, eh, by rw [m]; exact hi⟩
    · exact .inr ⟨by rw [accV, m]; exact e, hn⟩
  · show (accV s₀ s != 0) = _
    rcases h.1.2.1 with ⟨e, _, eh, _⟩ | ⟨e, hn⟩
    · rw [e, eh]; rfl
    · rw [e, hn]; rfl
  · rcases h.1.2.1 with ⟨_, _, eh, _⟩ | ⟨e, _⟩
    · rw [eh] at hn; simp at hn
    · exact e
  · have e : hOf p s₀ = none := by
      cases e : hOf p s₀ with
      | none => rfl
      | some _ => rw [e] at hn; simp at hn
    show Spec.MlDsa.verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true
    rw [Proof.MlDsa.Verify.verifyMu_hint_none minBounds _ _ e]
    exact fun h => nomatch h

end

/-! ## The stack -/

theorem NoSp.ite {cnd : Cond} {a b : Prog isa} (ha : NoSp a) (hb : NoSp b) : NoSp (.ite cnd a b) := fun i hi => by
  simp only [VG.instrs, List.mem_append] at hi
  rcases hi with h | h
  exacts [ha i h, hb i h]

theorem NoSp.ifNoKeys {c : Prog isa} (hc : NoSp c) : NoSp (ifNoKeys c) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.ite hc (NoSp.of_all (by kernel_rfl)))

theorem NoSp.ifOk {c : Prog isa} (hc : NoSp c) : NoSp (ifOk c) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.ite hc (NoSp.of_all (by kernel_rfl)))

theorem body_nosp {P : Prims} (hP : PrimsOk P) (p : Params) : NoSp (body P p) := by
  unfold body
  refine NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq ?_ (NoSp.seq (NoSp.ifOk (NoSp.seq (NoSp.seqR (fun i => ?_) _ _)
    (NoSp.ifOk (NoSp.seq ?_ ?_)))) (NoSp.of_all (by kernel_rfl))))
  · unfold hint
    exact NoSp.seq (NoSp.callPR hP.hintUnpack.nosp) (NoSp.of_all (by kernel_rfl))
  · unfold zOne
    exact NoSp.seq (NoSp.callP hP.bitUnpack.nosp) (NoSp.seq (NoSp.callPR hP.normLt.nosp) (NoSp.of_all (by kernel_rfl)))
  · unfold samples
    refine NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.ifNoKeys (NoSp.seqR (fun r => NoSp.seqR (fun e => ?_) _ _) _ _))
      (NoSp.seq (NoSp.callPR hP.ball.nosp) (NoSp.of_all (by kernel_rfl))))
    unfold aOne
    exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by kernel_rfl))
      (NoSp.seq (NoSp.callPR hP.rejNtt.nosp) (NoSp.of_all (by kernel_rfl))))
  · unfold compute
    refine NoSp.seq (NoSp.seqR (fun i => NoSp.callP hP.ntt.nosp) _ _) (NoSp.seq (NoSp.callP hP.ntt.nosp)
      (NoSp.seq (NoSp.seqR (fun r => ?_) _ _) (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.of_all (by kernel_rfl)))))
    unfold row
    exact NoSp.seq (NoSp.callP hP.mul.nosp) (NoSp.seq (NoSp.seqR (fun j => NoSp.callP hP.mulAdd.nosp) _ _)
      (NoSp.seq (NoSp.callP hP.mul.nosp)
        (NoSp.seq (NoSp.callP hP.sub.nosp) (NoSp.seq (NoSp.callP hP.invNtt.nosp) (NoSp.seq
          (NoSp.callP hP.useHint.nosp) (NoSp.callP hP.simpleBitPack.nosp))))))

end VG.Proof.MlDsa.X86.Verify

end

/-!
# ML-DSA verification on x86 (32-bit): the contract

`vg_mldsa*_verify_core` of the parameter sets of Table 1 meets
`verifyCoreContract` with 96 bytes of stack (`verify_verified`), for any
verified implementations of the primitives it calls (`PrimsOk`): the body,
as a leaf, from the contract's precondition and public data (`pre_of`,
`pub_of`, `t1Ok_of`), to its postcondition (`VFin`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Spec.MlDsa (Params)

/-- The contract's precondition on `t1`, as the proof's. -/
theorem t1Ok_of {p : Params} (hF : VFacts p) {s₀ : State} (hp : TPre (YV p) s₀)
    (h : T1In p s₀.mem ((arg s₀ 4).setWidth 64) (Spec.Sha3.bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.pkLen)) :
    T1Ok p s₀ := fun r hr => by
  have e := h r hr
  rw [PreparedKey.public_poly p _ hr] at e
  rw [Buf.addr_eq hp (b := tB r) (by lvd)]
  simp only [vPk, addr0]
  exact e

/-- The contract's precondition on `scratch`, as the proof's. -/
theorem kIn_of {p : Params} (hF : VFacts p) {s₀ : State} (hp : TPre (YV p) s₀)
    (h : AIn p s₀.mem ((arg s₀ 3).setWidth 64) (Spec.Sha3.bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.pkLen)) :
    KIn p s₀ := fun hk => by
  rcases h with h | ⟨A, hA⟩
  · rw [keyB, Buf.addr_eq hp (b := sb oKEYS 4) (by lvd), h] at hk; exact absurd hk (by decide)
  refine ⟨A, fun r hr s hs => ?_⟩
  rw [Buf.addr_eq hp (b := pA r s) (by lvd)]
  simp only [vPk, addr0]
  exact hA r hr s hs

/-! ## The precondition can hold -/

/-- `m` below `base`, and the polynomials `f` from `base` on. -/
def polyMem (base : Nat) (f : Nat → Spec.MlDsa.Poly) (m : Mem) : Mem := fun a =>
  if a.toNat < base then m a
  else (BitVec.ofNat 32 (f ((a.toNat - base) / 1024))[(a.toNat - base) % 1024 / 4]!.val).extractLsb'
    (8 * ((a.toNat - base) % 4)) 8

theorem polyMem_low {base : Nat} {f : Nat → Spec.MlDsa.Poly} {m : Mem} {a : Addr} (h : a.toNat < base) :
    polyMem base f m a = m a := ite_eq_left h

theorem polyMem_is {base : Nat} (f : Nat → Spec.MlDsa.Poly) (m : Mem) {r : Nat} (hb : base < 2 ^ 32) (hr : r < 2 ^ 20) :
    PolyIs (polyMem base f m) (BitVec.ofNat 64 base + BitVec.ofNat 64 (1024 * r)) (f r) := by
  have key : ∀ i < 256, Proof.MlDsa.coeffAt (polyMem base f m) (BitVec.ofNat 64 base + BitVec.ofNat 64 (1024 * r)) i =
      BitVec.ofNat 32 (f r)[i]!.val := fun i hi => by
    unfold Proof.MlDsa.coeffAt
    have w := Mem.readW_writeW_self32 (fun _ => 0) (BitVec.ofNat 64 base + BitVec.ofNat 64 (1024 * r) +
      BitVec.ofNat 64 (4 * i)) (BitVec.ofNat 32 (f r)[i]!.val)
    rw [← w]
    refine Mem.readW_congr fun j hj => ?_
    have hj : j < 4 := hj
    rw [X86.writeW_byte _ _ _ (by omega_using [hj]) (by decide)]
    have e : (BitVec.ofNat 64 base + BitVec.ofNat 64 (1024 * r) + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat =
        base + (1024 * r + 4 * i + j) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hb, hr, hi, hj]
    simp only [polyMem, e, Nat.add_sub_cancel_left, show ¬(base + (1024 * r + 4 * i + j) < base) by omega_using [],
      ↓reduceIte, show (1024 * r + 4 * i + j) / 1024 = r by omega_using [hi, hj],
      show (1024 * r + 4 * i + j) % 1024 / 4 = i by omega_using [hi, hj],
      show (1024 * r + 4 * i + j) % 4 = j by omega_using [hj]]
  refine Proof.MlDsa.Arith.polyIs_of_toNat fun i hi => ?_
  rw [key i hi, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (f r)[i]!.isLt (by decide))

/-- Memory with the arguments `0x8000`, `0x1000`, `0x2000`, `0x40000` and `0x100000` at `0x5004`. -/
def satMemC : Mem := fun a =>
  if a = 0x5005 then 0x80 else if a = 0x5009 then 0x10 else if a = 0x500d then 0x20 else
  if a = 0x5012 then 4 else if a = 0x5016 then 0x10 else 0

theorem verify_core_sat {p : Params} (hp3 : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    ∃ s, (verifyCoreContract p X86.abi 96).pre s := by
  obtain ⟨m, hm⟩ : ∃ m, m = polyMem 0x100000 (fun r => (Spec.MlDsa.preparedPublicPolys p
    (Spec.Sha3.bytesAt satMemC 0x8000 p.pkLen))[r]!) satMemC := ⟨_, rfl⟩
  have hF := vfacts hp3
  have low : ∀ {a : Addr}, a.toNat < 0x100000 → m a = satMemC a := fun h => by rw [hm]; exact polyMem_low h
  have rd : ∀ a : Addr, a.toNat < 0x80000 → m.readW a 32 = satMemC.readW a 32 := fun a h =>
    Mem.readW_congr fun j hj => low (by
      have hj : j < 4 := hj
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [h, hj])
  have hpk : p.pkLen < 0x1000 := by rcases hp3 with rfl | rfl | rfl <;> decide
  have hb : Spec.Sha3.bytesAt m 0x8000 p.pkLen = Spec.Sha3.bytesAt satMemC 0x8000 p.pkLen :=
    Proof.MlKem.bytesAt_congr fun i hi => low (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega_using [hpk, hi])
  have ht : T1In p m 0x100000 (Spec.Sha3.bytesAt m 0x8000 p.pkLen) := fun r hr => by
    rw [hb, hm]
    exact polyMem_is (base := 0x100000) (fun r => (Spec.MlDsa.preparedPublicPolys p
      (Spec.Sha3.bytesAt satMemC 0x8000 p.pkLen))[r]!) satMemC (by decide)
      (by have := hF.k; have := hF.scr; have := hF.sw; rcases hp3 with rfl | rfl | rfl <;> exact Nat.lt_trans hr (by decide))
  have ha : AIn p m 0x40000 (Spec.Sha3.bytesAt m 0x8000 p.pkLen) :=
    .inl ((rd _ (by decide)).trans (by decide +kernel))
  refine ⟨satState m [⟨0x8000, p.pkLen⟩, ⟨0x1000, 64⟩, ⟨0x2000, p.sigLen⟩, ⟨0x100000, 1024 * p.k⟩]
    [⟨0x40000, (Spec.MlDsa.scratchWords p - 128 * p.k) * 8⟩, ⟨0x5004, 20⟩], ?_⟩
  have a0 : ∀ τ : State, τ.mem = m → τ.gpr .esp = 0x5000 → arg τ 0 = 0x8000 ∧ arg τ 1 = 0x1000 ∧ arg τ 2 = 0x2000 ∧
      arg τ 3 = 0x40000 ∧ arg τ 4 = 0x100000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [rd _ (by decide)] <;> kernel_rfl
  obtain ⟨b0, b1, b2, b3, b4⟩ := a0 (satState m [⟨0x8000, p.pkLen⟩, ⟨0x1000, 64⟩, ⟨0x2000, p.sigLen⟩,
    ⟨0x100000, 1024 * p.k⟩] [⟨0x40000, (Spec.MlDsa.scratchWords p - 128 * p.k) * 8⟩, ⟨0x5004, 20⟩]) rfl rfl
  have ag : argAddr (satState m [⟨0x8000, p.pkLen⟩, ⟨0x1000, 64⟩, ⟨0x2000, p.sigLen⟩,
    ⟨0x100000, 1024 * p.k⟩] [⟨0x40000, (Spec.MlDsa.scratchWords p - 128 * p.k) * 8⟩, ⟨0x5004, 20⟩]) 0 = 0x5004 := rfl
  sig_pre [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, ag]
  clear hm low rd hb
  rcases hp3 with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact ht
      | exact ha
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-- `vg_mldsa{44,65,87}_verify_core` of the parameter sets of Table 1 meets
`verifyCoreContract` with 96 bytes of stack. -/
theorem verify_verified {P : Prims} (hP : PrimsOk P) (p : Params)
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    Verified X86.target (verify P p) (verifyCoreContract p X86.abi 96) := by
  have hF := vfacts hp
  have hb : Piece (fun s => TPre (YV p) s ∧ Given p s) (TPub (YV p) (lkC p)) (fun s₀ s => s = P0 s₀)
      (fun s₀ s => Ctx (YV p) s₀ s ∧ Done p s₀ s) (body P p) :=
    { wp := fun s₀ s h₀ ha => ((body_piece hP hF).wp s₀ s h₀.1 ⟨ha, h₀.2⟩).mono fun _ h => ⟨h.1.1.1, h.1⟩
      ct := fun s₀ s₀' h₀ h₀' hq => ((body_piece hP hF).ct s₀ s₀' h₀.1 h₀'.1 hq).mono
        (fun _ _ ⟨a, a'⟩ => ⟨⟨a, h₀.2⟩, ⟨a', h₀'.2⟩⟩) fun _ _ h => h }
  have hl := Piece.leaf (W (YV p)) (body_nosp hP p) (fun _ hp => ⟨hp.1.E0_big, by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1) (hb.mono (fun _ _ _ h => h)
      fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h.2⟩)
  refine Piece.verified ((hl.pre_mono (fun _ h => ⟨(pre_of h).1, t1Ok_of hF (pre_of h).1 (pre_of h).2.1,
      kIn_of hF (pre_of h).1 (pre_of h).2.2⟩)
    fun _ _ _ _ h => pub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) (verify_core_sat hp)
  obtain ⟨habi, -, -, s, ⟨⟨-, hd⟩, hax⟩, hm, hax'⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  rw [sw_app, hax', hax]
  simp only [vPk, vMu, vSig, addr0] at hd
  exact hd

end VG.Proof.MlDsa.X86.Verify
