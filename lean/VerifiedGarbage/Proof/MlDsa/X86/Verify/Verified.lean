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
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.Prepare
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

theorem accB_YV (p : Params) (g : Nat) : accB (YV p g) = sb oACC 4 := rfl

/-! ## The inputs -/

section
variable {p : Params} {g : Nat} (hF : GFacts p g) {s₀ s : State} (hp : TPre (YV p g) s₀) (h : Ctx (YV p g) s₀ s)
include hF hp h

theorem sig_slice {o l : Nat} (hok : (YV p g).ok ⟨2, o, l⟩ = true) :
    bytesAt s.mem (Buf.addr s₀ ⟨2, o, l⟩) l = ((vSig p s₀).drop o).take l := by
  obtain ⟨-, -, hl⟩ := Lay.ok_iff.mp hok
  have e := bytes_sub hp s₀.mem (a := 2) (o := 0) (k := o) (c := l) (L := p.sigLen) hl (by lvd)
    (by rw [Nat.zero_add]; exact hok)
  rw [Nat.zero_add] at e
  exact (h.roBytes hp hok rfl).trans e

theorem pk_slice {o l : Nat} (h0 : 0 < l) (hl : o + l ≤ p.pkLen) :
    bytesAt s.mem (Buf.addr s₀ ⟨0, o, l⟩) l = ((vPk p s₀).drop o).take l := by
  have hok : (YV p g).ok ⟨0, o, l⟩ = true := okPk h0 hl
  have e := bytes_sub hp s₀.mem (a := 0) (o := 0) (k := o) (c := l) (L := p.pkLen) hl (by lvd)
    (by rw [Nat.zero_add]; exact hok)
  rw [Nat.zero_add] at e
  exact (h.roBytes hp hok rfl).trans e

end

/-! ## The hint -/

section
variable (p : Params) (g : Nat) (s₀ : State)

/-- The hint of the signature, or `⊥`. -/
abbrev hOf : Option (List (Vector Bool Spec.MlDsa.n)) := vHint p (vSig p s₀)

/-- The hint, well formed and stored. -/
def HOk (s : State) : Prop := ∃ h, hOf p s₀ = some h ∧ HintIs s.mem (Buf.addr s₀ (hB p.k)) p.k h

/-- The word `KEYS`, as on entry. -/
structure Kept (s : State) : Prop where
  keys : s.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32 = s₀.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32

/-- After `HintBitUnpack`: the result 1 and the hint stored, or 0 if it is malformed. -/
def H1 (s : State) : Prop :=
  Ctx (YV p g) s₀ s ∧ ((accV s₀ s = 1 ∧ HOk p s₀ s) ∨ (accV s₀ s = 0 ∧ hOf p s₀ = none)) ∧ Kept s₀ s

/-- The postcondition, at the end. -/
def VFin (s : State) : Prop :=
  Ctx (YV p g) s₀ s ∧ ((accV s₀ s = 1 ∧ ∃ b, Spec.MlDsa.verifyMu p b (vPk p s₀) (vMu s₀) (vSig p s₀) = some true) ∨
    (accV s₀ s = 0 ∧ Spec.MlDsa.verifyMu p Spec.MlDsa.minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true))

end

theorem keepHint {p : Params} {g : Nat} {s₀ : State} (hp : TPre (YV p g) s₀) {bs : List Buf} {N : Nat} (hN : N + 16 ≤ 96)
    (hs : (YV p g).apart (hB p.k) bs = true) {m m' : Mem} (fr : Frame (FR s₀ bs N) m m')
    {h : List (Vector Bool Spec.MlDsa.n)} (hh : HintIs m (Buf.addr s₀ (hB p.k)) p.k h) :
    HintIs m' (Buf.addr s₀ (hB p.k)) p.k h :=
  Proof.MlDsa.Verify.hintIs_congr (fun i hi => Top.keep hp (stkV hN) hs fr i (by show i < 256 * p.k * 4; omega_using [hi])) hh

theorem Kept.keep {p : Params} {g : Nat} {s₀ s s' : State} (h : Kept s₀ s) (hp : TPre (YV p g) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (hk : (YV p g).apart (sb oKEYS 4) bs = true) (fr : Frame (FR s₀ bs N) s.mem s'.mem) :
    Kept s₀ s' :=
  ⟨(keepW hp (stkV hN) hk fr).trans h.keys⟩

theorem Kept.mem {s₀ s s' : State} (h : Kept s₀ s) (e : s'.mem = s.mem) : Kept s₀ s' :=
  ⟨by rw [e]; exact h.keys⟩

theorem HOk.keep {p : Params} {g : Nat} {s₀ s s' : State} (h : HOk p s₀ s) (hp : TPre (YV p g) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (hs : (YV p g).apart (hB p.k) bs = true) (fr : Frame (FR s₀ bs N) s.mem s'.mem) :
    HOk p s₀ s' := by
  obtain ⟨hh, e, hi⟩ := h
  exact ⟨hh, e, keepHint hp hN hs fr hi⟩

theorem acc_keepV {p : Params} {g : Nat} {s₀ s s' : State} (hp : TPre (YV p g) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (hs : (YV p g).apart (sb oACC 4) bs = true) (fr : Frame (FR s₀ bs N) s.mem s'.mem) :
    accV s₀ s' = accV s₀ s :=
  keepW hp (stkV hN) hs fr

theorem acc_write {p : Params} {g : Nat} {s₀ : State} (m : Mem) (v : BitVec 32) :
    (m.writeW (Buf.addr s₀ (accB (YV p g))) v).readW (Buf.addr s₀ (sb oACC 4)) 32 = v :=
  Mem.readW_writeW_self32 _ _ _

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g)
include hP hF

theorem hint_piece : VP p g (fun s₀ s => Ctx (YV p g) s₀ s ∧ Kept s₀ s) (H1 p g) (hint P p) := by
  unfold hint
  refine Piece.seq (B := fun s₀ s => Ctx (YV p g) s₀ s ∧ ((s.gpr .eax = 1 ∧ HOk p s₀ s) ∨
      (s.gpr .eax = 0 ∧ hOf p s₀ = none)) ∧ Kept s₀ s)
    (hu_piece hP.hintUnpack 2 (oHint p) p.ω p.k vS (oP 0) hF.hint (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
      (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1)
      (fun s₀ s₀' s s' hp hp' hq h h' => by
        rw [sig_slice hF hp h.1 (by lvd), sig_slice hF hp' h'.1 (by lvd), (inputs_pub hq).2.2])
      fun s₀ s s' hp h h' fr post => ⟨h', ?_, h.2.keep hp (N := 80) (by omega_using []) (by lvd) fr⟩) ?_
  · rw [sig_slice hF hp h.1 (by lvd)] at post
    change (match vHint p (vSig p s₀) with
      | some hint => s'.gpr .eax = 1 ∧ HintIs s'.mem (Buf.addr s₀ (hB p.k)) p.k hint
      | none => s'.gpr .eax = 0) at post
    cases e : vHint p (vSig p s₀) with
    | none => rw [e] at post; exact .inr ⟨post, e⟩
    | some hh => rw [e] at post; exact .inl ⟨post.1, hh, e, post.2⟩
  refine stAcc_piece (Y := YV p g) (by lvd) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1)
    fun s₀ s s' hp h h' _ m' => ?_
  have ea : accV s₀ s' = s.gpr .eax := by rw [accV, m', acc_write]
  have fr : Frame (FR s₀ [sb oACC 4] 0) s.mem s'.mem := by rw [m']; exact frW32 (Y := YV p g)
  refine ⟨h', ?_, h.2.2.keep hp (N := 0) (by omega_using []) (by lvd) fr⟩
  rcases h.2.1 with ⟨e, ho⟩ | ⟨e, hn⟩
  · exact .inl ⟨by rw [ea, e], ho.keep hp (N := 0) (by omega_using []) (by lvd) fr⟩
  · exact .inr ⟨by rw [ea, e], hn⟩

end

/-! ## `z` -/

section
variable (p : Params) (g : Nat) (s₀ : State)

/-- The first `i` norms of `z` are within the bound. -/
abbrev NormsOk (i : Nat) : Prop := ∀ j < i, normRq [toRq (vZ p (vSig p s₀) j)] < p.γ₁ - p.β

/-- After the first `i` entries of `z`. -/
structure ZI (i : Nat) (s : State) : Prop where
  ctx : Ctx (YV p g) s₀ s
  hint : HOk p s₀ s
  z : ∀ j < i, PolyIs s.mem (Buf.addr s₀ (pZ j)) (toRq (vZ p (vSig p s₀) j))
  acc : accV s₀ s = if NormsOk p s₀ i then 1 else 0
  kept : Kept s₀ s

end

theorem ZI.keep {p : Params} {g : Nat} {i : Nat} {s₀ s s' : State} (h : ZI p g s₀ i s) (hp : TPre (YV p g) s₀) {bs : List Buf}
    {N : Nat} (hN : N + 16 ≤ 96) (sh : (YV p g).apart (hB p.k) bs = true) (sa : (YV p g).apart (sb oACC 4) bs = true)
    (sz : ∀ j < i, (YV p g).apart (pZ j) bs = true) (sk : (YV p g).apart (sb oKEYS 4) bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem)
    (h' : Ctx (YV p g) s₀ s') : ZI p g s₀ i s' :=
  ⟨h', h.hint.keep hp hN sh fr, fun j hj => keepPolyD hp (stkV hN) (sz j hj) fr (h.z j hj),
    by rw [acc_keepV hp hN sa fr]; exact h.acc, h.kept.keep hp hN sk fr⟩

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
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g)
include hP hF

theorem zOne_piece {i : Nat} (hi : i < p.ℓ) : VP p g (ZI p g · i) (ZI p g · (i + 1)) (zOne P p i) := by
  have hzr := mul_row (a := lenZ p) hi
  unfold zOne
  refine Piece.seq (B := fun s₀ s => ZI p g s₀ i s ∧ PolyIs s.mem (Buf.addr s₀ (pZ i)) (toRq (vZ p (vSig p s₀) i)))
    (bu_piece hP.bitUnpack 2 (p.ctildeLen + lenZ p * i) (lenZ p) (p.γ₁ - 1) p.γ₁ vS (oP (8 + i)) hF.bp.1 hF.bp.2
      (by lvd) (Nat.le_of_eq (YV_stk p g).symm) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.ctx)
      fun s₀ s s' hp h h' fr post => ⟨h.keep hp (N := 80) (by omega_using []) (by lvd) (by lvd)
        (fun j hj => by lvd) (by lvd) fr h', ?_⟩) ?_
  · rw [sig_slice hF hp h.ctx (by lvd)] at post
    exact post
  refine Piece.seq (B := fun s₀ s => (ZI p g s₀ i s ∧ PolyIs s.mem (Buf.addr s₀ (pZ i)) (toRq (vZ p (vSig p s₀) i))) ∧
      s.gpr .eax = if normRq [toRq (vZ p (vSig p s₀) i)] < p.γ₁ - p.β then 1 else 0)
    (normLt_piece hP.normLt vS (oP (8 + i)) (p.γ₁ - p.β) hF.beta.2 (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
      (ht := .block []) (by kernel_rfl) (fun _ _ _ h => ⟨h.1.ctx, h.2.1⟩)
      fun s₀ s s' hp h h' fr e => ⟨⟨h.1.keep hp (N := 80) (by omega_using []) (by lvd) (by lvd)
        (fun j hj => by lvd) (by lvd) fr h', keepPolyD hp (stkV (by omega_using [])) (by lvd) fr h.2⟩, ?_⟩) ?_
  · rw [e, h.2.2]
  refine accAnd_piece (Y := YV p g) (by lvd) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1.1.ctx)
    fun s₀ s s' hp h h' m' => ?_
  have fr : Frame (FR s₀ [sb oACC 4] 0) s.mem s'.mem := by rw [m']; exact frW32 (Y := YV p g)
  obtain ⟨⟨hz, hzi⟩, he⟩ := h
  refine ⟨h', hz.hint.keep hp (N := 0) (by omega_using []) (by lvd) fr, fun j hj => ?_, ?_,
    hz.kept.keep hp (N := 0) (by omega_using []) (by lvd) fr⟩
  · rcases (by omega_using [hj] : j < i ∨ j = i) with hj | rfl
    · have : (YV p g).apart (pZ j) [sb oACC 4] = true := by lvd
      exact keepPolyD hp (stkV (by omega_using [])) this fr (hz.z j hj)
    · have : (YV p g).apart (pZ j) [sb oACC 4] = true := by lvd
      exact keepPolyD hp (stkV (by omega_using [])) this fr hzi
  · rw [accV, m', acc_write, accB_YV, ← accV, hz.acc, he, ite_and_ite]
    exact ite_congr (propext normsOk_succ) (fun _ => rfl) (fun _ => rfl)

end

end VG.Proof.MlDsa.X86.Verify

end

end

/-!
# ML-DSA verification on x86 (32-bit): the samplers

Once the hint is well formed and the norms of `z` within the bound (`VB`),
what the samplers of `c` and of `Â` give (`GD`): the result is 1 if their
outputs are those of the standard for some bounds, and 0 if verification is
not true within the least bounds.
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
variable (p : Params) (g : Nat) (s₀ : State)

/-- After `z`: the hint and `z` stored, and the norms of `z` within the bound. -/
structure VB (s : State) : Prop where
  ctx : Ctx (YV p g) s₀ s
  hint : HOk p s₀ s
  z : ∀ j < p.ℓ, PolyIs s.mem (Buf.addr s₀ (pZ j)) (toRq (vZ p (vSig p s₀) j))
  norms : NormsOk p s₀ p.ℓ

/-- Verification is not true within the least bounds. -/
abbrev VFail : Prop := Spec.MlDsa.verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true

/-- The entry `(r', s')` of `Â` comes before `(r, c)`. -/
abbrev Dn (r c r' s' : Nat) : Prop := r' < r ∨ (r' = r ∧ s' < c)

/-- The result after `c` and the entries of `Â` before `(nr, na)`, those of `C` and `A`. -/
def GD (A : Nat → Nat → Poly) (C : Poly) (nr na : Nat) (v : BitVec 32) : Prop :=
  (v = 1 ∧ ∃ (b : Bounds) (c : IPoly), (∀ r s, s < p.ℓ → Dn nr na r s →
      rejNTTPoly b.rejNTT (aSeed (vPk p s₀) r s) = some (A r s)) ∧
      sampleInBall p.τ b.ball (vCt p (vSig p s₀)) = some c ∧ toRq c = C) ∨
    (v = 0 ∧ VFail p s₀)

/-- After `ρ`. -/
structure SR (s : State) : Prop where
  vb : VB p g s₀ s
  keys : Kept s₀ s
  rho : bytesAt s.mem (Buf.addr s₀ (sb oSB 32)) 32 = vRho (vPk p s₀)

/-- After `c`. -/
structure SC (s : State) : Prop extends SR p g s₀ s where
  ex : ∃ C : Poly, PolyIs s.mem (Buf.addr s₀ pC) C ∧ GD p s₀ (fun _ _ => Spec.MlDsa.zero) C 0 0 (accV s₀ s)

end

/-! ## Keeping the facts -/

theorem VB.keep {p : Params} {g : Nat} {s₀ s s' : State} (h : VB p g s₀ s) (hp : TPre (YV p g) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (sh : (YV p g).apart (hB p.k) bs = true) (sz : ∀ j < p.ℓ, (YV p g).apart (pZ j) bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YV p g) s₀ s') : VB p g s₀ s' :=
  ⟨h', h.hint.keep hp hN sh fr, fun j hj => keepPolyD hp (stkV hN) (sz j hj) fr (h.z j hj), h.norms⟩

theorem SR.keep {p : Params} {g : Nat} {s₀ s s' : State} (h : SR p g s₀ s) (hp : TPre (YV p g) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (sh : (YV p g).apart (hB p.k) bs = true) (sz : ∀ j < p.ℓ, (YV p g).apart (pZ j) bs = true)
    (sk : (YV p g).apart (sb oKEYS 4) bs = true) (sr : (YV p g).apart (sb oSB 32) bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YV p g) s₀ s') : SR p g s₀ s' :=
  ⟨h.vb.keep hp hN sh sz fr h', h.keys.keep hp hN sk fr, by rw [keepBytes hp (stkV hN) sr fr]; exact h.rho⟩

theorem aSeed_eq (pk : List Byte) (r s : Nat) :
    aSeed pk r s = vRho pk ++ ([BitVec.ofNat 8 s] ++ [BitVec.ofNat 8 r]) := by
  simp only [aSeed, Proof.MlDsa.KeyGen.integerToBytes_one, List.append_assoc]

section
variable {p : Params} {s₀ : State} {A : Nat → Nat → Poly} {C : Poly} {v : BitVec 32}

theorem GD.v01 {nr na : Nat} (h : GD p s₀ A C nr na v) : v = 0 ∨ v = 1 := by
  rcases h with ⟨e, _⟩ | ⟨e, _⟩
  exacts [.inr e, .inl e]

theorem GD.next {r : Nat} (h : GD p s₀ A C r p.ℓ v) : GD p s₀ A C (r + 1) 0 v :=
  h.imp_left fun ⟨e, b, c, hA, hc⟩ => ⟨e, b, c, fun r' s' hs hd => hA r' s' hs (by
    simp only [Dn] at hd ⊢; omega), hc⟩

/-- `A` with the entry `(r, c)` `v`. -/
def setE (A : Nat → Nat → Poly) (r c : Nat) (v : Poly) (r' s' : Nat) : Poly :=
  if r' = r ∧ s' = c then v else A r' s'

theorem setE_eq (A : Nat → Nat → Poly) (r c : Nat) (v : Poly) : setE A r c v r c = v := ifp ⟨rfl, rfl⟩ _ _

theorem setE_ne {A : Nat → Nat → Poly} {r c : Nat} {v : Poly} {r' s' : Nat} (h : ¬ (r' = r ∧ s' = c)) :
    setE A r c v r' s' = A r' s' := ifn h _ _

/-- `A` with the row `r` of `B`. -/
def setR (A B : Nat → Nat → Poly) (r r' s' : Nat) : Poly := if r' = r then B r' s' else A r' s'

theorem setR_eq (A B : Nat → Nat → Poly) (r s' : Nat) : setR A B r r s' = B r s' := ifp rfl _ _

theorem setR_ne {A B : Nat → Nat → Poly} {r r' s' : Nat} (h : r' ≠ r) : setR A B r r' s' = A r' s' := ifn h _ _

/-- An entry sampled: its result ANDed into the result. -/
theorem GD.step {r c : Nat} {x : BitVec 32} {f : Poly} (hr : r < p.k) (hc : c < p.ℓ) (h : GD p s₀ A C r c v)
    (hh : ∃ h, vHint p (vSig p s₀) = some h)
    (out : Spec.MlDsa.Outcome (fun b => rejNTTPoly b.rejNTT (aSeed (vPk p s₀) r c)) x f) {f' : Poly}
    (e : x = 1 → f' = f) : GD p s₀ (setE A r c f') C r (c + 1) (v &&& x) := by
  have r01 : x = 0 ∨ x = 1 := by
    rcases out with ⟨e, _⟩ | ⟨e, _⟩
    exacts [.inr e, .inl e]
  obtain ⟨-, aiff⟩ := Proof.MlDsa.KeyGen.acc_and h.v01 r01
  rcases h with ⟨h1, b, cc, hA, hcc, hC⟩ | ⟨h0, hn⟩
  · rcases out with ⟨ho, b', hb'⟩ | ⟨ho, hn⟩
    · refine .inl ⟨aiff.mpr ⟨h1, ho⟩, Proof.MlDsa.Verify.bmax b b', cc, fun r' s' hs hd => ?_,
        Proof.MlDsa.Verify.sampleInBall_mono (Proof.MlDsa.Verify.bmax_left b b').ball hcc, hC⟩
      by_cases hrs : r' = r ∧ s' = c
      · obtain ⟨rfl, rfl⟩ := hrs
        rw [setE_eq, e ho]
        exact Proof.MlDsa.Verify.rejNTTPoly_mono (Proof.MlDsa.Verify.bmax_right b b').rejNTT hb'
      · rw [setE_ne hrs]
        exact Proof.MlDsa.Verify.rejNTTPoly_mono (Proof.MlDsa.Verify.bmax_left b b').rejNTT (hA r' s' hs (by
          simp only [Dn] at hd ⊢; omega))
    · rw [ho, h1]
      obtain ⟨hh, ehh⟩ := hh
      exact .inr ⟨by decide, by
        show Spec.MlDsa.verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true
        rw [Proof.MlDsa.Verify.verifyMu_rej_none minBounds _ _ ehh hr hc hn]; exact fun h => nomatch h⟩
  · rw [h0]
    exact .inr ⟨BitVec.zero_and, hn⟩

/-- A row given. -/
theorem GD.row {r : Nat} (hr : r < p.k) (h : GD p s₀ A C r 0 v) {B : Nat → Nat → Poly}
    (hB : ∀ r < p.k, ∀ s < p.ℓ, rejNTTPoly Spec.MlDsa.maxBounds.rejNTT (aSeed (vPk p s₀) r s) = some (B r s)) :
    GD p s₀ (setR A B r) C r p.ℓ v :=
  h.imp_left fun ⟨e, b, c, hA, hc, hC⟩ => ⟨e, Proof.MlDsa.Verify.bmax b Spec.MlDsa.maxBounds, c, fun r' s' hs hd => by
    by_cases hrr : r' = r
    · subst hrr
      rw [setR_eq]
      exact Proof.MlDsa.Verify.rejNTTPoly_mono (Proof.MlDsa.Verify.bmax_right b _).rejNTT (hB r' hr s' hs)
    · rw [setR_ne hrr]
      exact Proof.MlDsa.Verify.rejNTTPoly_mono (Proof.MlDsa.Verify.bmax_left b _).rejNTT (hA r' s' hs (by
        simp only [Dn] at hd ⊢; omega)),
    Proof.MlDsa.Verify.sampleInBall_mono (Proof.MlDsa.Verify.bmax_left b _).ball hc, hC⟩

end

end VG.Proof.MlDsa.X86.Verify

end

/-! ### `MlDsa.X86.Verify.Compute`, which this module and modules that import it used -/

section

/-!
# ML-DSA verification on x86 (32-bit): what holds while computing `w′₁`

From the hint `h`, and `Â` (`A`) and `c` (`C`) as the samplers give them, `CX`
says what `scratch` holds while computing: `ẑ[i]` for `i < j` (and `z[i]` for
the others), `ĉ` once `cd`, the packed rows `w₁[r]` for `r < nr`, and the first
`na` entries of row `nr` of `Â`; and the result (`GD`). It is kept by pieces that write only buffers apart from those
(`SafeC`, `CX.keep`). The NTTs of `z` and `c` (`nttZ_piece`, `nttC_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Verify

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top VG.Proof.MlDsa.X86.KeyGen
open VG.Impl.MlDsa.X86.Verify
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt simpleBitPack)
open VG.Proof.MlDsa (PolyIs Reduced polyAt HintIs)
open VG.Proof.MlDsa.Verify (vZ vHint vRho zHat w1Row)
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params) (g : Nat) (s₀ : State)

/-- The row `r` of `w₁` packed in `scratch`. -/
abbrev wB (r : Nat) : Buf := sb (oB + w1Len p * r) (w1Len p)

/-- While computing `w′₁`, with the hint `h`, `Â` and `c` of the samplers. -/
structure CX (h : List (Vector Bool Spec.MlDsa.n)) (A : Nat → Nat → Poly) (C : Poly) (j : Nat) (cd : Bool)
    (nr na : Nat) (s : State) : Prop where
  ctx : Ctx (YV p g) s₀ s
  norms : NormsOk p s₀ p.ℓ
  hh : hOf p s₀ = some h
  hint : HintIs s.mem (Buf.addr s₀ (hB p.k)) p.k h
  keys : Kept s₀ s
  rho : bytesAt s.mem (Buf.addr s₀ (sb oSB 32)) 32 = vRho (vPk p s₀)
  a : ∀ s' < na, PolyIs s.mem (Buf.addr s₀ (pA s')) (A nr s')
  z : ∀ i < p.ℓ, PolyIs s.mem (Buf.addr s₀ (pZ i))
    (if i < j then zHat p (vSig p s₀) i else toRq (vZ p (vSig p s₀) i))
  c : PolyIs s.mem (Buf.addr s₀ pC) (if cd then ntt C else C)
  gd : GD p s₀ A C nr na (accV s₀ s)
  w : ∀ r < nr, bytesAt s.mem (Buf.addr s₀ (wB p r)) (w1Len p) =
    simpleBitPack (w1Row p (vPk p s₀) (vSig p s₀) A (ntt C) h r) (w1Max p)

/-- While computing `w′₁`. -/
def CI (j : Nat) (cd : Bool) (nr na : Nat) (s : State) : Prop :=
  ∃ h A C, CX p g s₀ h A C j cd nr na s

end

/-- The buffers of `CX` but `z` and `c` are apart from `bs`. -/
structure SafeC (p : Params) (g nr na : Nat) (bs : List Buf) : Prop where
  h : (YV p g).apart (hB p.k) bs = true
  keys : (YV p g).apart (sb oKEYS 4) bs = true
  rho : (YV p g).apart (sb oSB 32) bs = true
  a : ∀ s < na, (YV p g).apart (pA s) bs = true
  acc : (YV p g).apart (sb oACC 4) bs = true
  w : ∀ r < nr, (YV p g).apart (wB p r) bs = true

/-- `CX` after a piece that writes only `bs`, with `z` and `c` as they are after it. -/
theorem CX.update {p : Params} {g : Nat} {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat → Nat → Poly} {C : Poly} {j : Nat}
    {cd : Bool} {nr na : Nat} {s₀ s s' : State} (hc : CX p g s₀ h A C j cd nr na s) (hp : TPre (YV p g) s₀)
    {bs : List Buf} {N : Nat} (hN : N + 16 ≤ 96) (sf : SafeC p g nr na bs) (fr : Frame (FR s₀ bs N) s.mem s'.mem)
    (h' : Ctx (YV p g) s₀ s') {j' : Nat} {cd' : Bool}
    (hz : ∀ i < p.ℓ, PolyIs s'.mem (Buf.addr s₀ (pZ i))
      (if i < j' then zHat p (vSig p s₀) i else toRq (vZ p (vSig p s₀) i)))
    (hcc : PolyIs s'.mem (Buf.addr s₀ pC) (if cd' then ntt C else C)) : CX p g s₀ h A C j' cd' nr na s' :=
  ⟨h', hc.norms, hc.hh, keepHint hp hN sf.h fr hc.hint, hc.keys.keep hp hN sf.keys fr,
    by rw [keepBytes hp (stkV hN) sf.rho fr]; exact hc.rho,
    fun s hs => keepPolyD hp (stkV hN) (sf.a s hs) fr (hc.a s hs), hz, hcc,
    by rw [acc_keepV hp hN sf.acc fr]; exact hc.gd,
    fun r hr => by rw [keepBytes hp (stkV hN) (sf.w r hr) fr]; exact hc.w r hr⟩

/-- `CX` after a piece that writes only `bs`, apart from `z` and `c`. -/
theorem CX.keep {p : Params} {g : Nat} {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat → Nat → Poly} {C : Poly} {j : Nat}
    {cd : Bool} {nr na : Nat} {s₀ s s' : State} (hc : CX p g s₀ h A C j cd nr na s) (hp : TPre (YV p g) s₀)
    {bs : List Buf} {N : Nat} (hN : N + 16 ≤ 96) (sf : SafeC p g nr na bs)
    (sz : ∀ i < p.ℓ, (YV p g).apart (pZ i) bs = true) (sc : (YV p g).apart pC bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YV p g) s₀ s') : CX p g s₀ h A C j cd nr na s' :=
  hc.update hp hN sf fr h' (fun i hi => keepPolyD hp (stkV hN) (sz i hi) fr (hc.z i hi))
    (keepPolyD hp (stkV hN) sc fr hc.c)

/-- A row of `w′₁` is computed from the same row of `Â`. -/
theorem w1Row_congr {p : Params} {pk sg : List Byte} {A B : Nat → Nat → Poly} {ch : Poly}
    {h : List (Vector Bool Spec.MlDsa.n)} {r : Nat} (e : ∀ s, B r s = A r s) :
    w1Row p pk sg B ch h r = w1Row p pk sg A ch h r := by
  have ed : ∀ j, Proof.MlDsa.Verify.dotAcc p sg B r j = Proof.MlDsa.Verify.dotAcc p sg A r j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Proof.MlDsa.Verify.dotAcc, Proof.MlDsa.Verify.dotAcc, ih, e j]
  simp only [w1Row, Proof.MlDsa.Verify.wRow, ed]

theorem w_row {p : Params} {r : Nat} (hr : r < p.k) : w1Len p * r + w1Len p ≤ p.k * w1Len p := by
  rw [Nat.mul_comm p.k]; exact mul_row hr

theorem w_rows {p : Params} {r nr : Nat} (hr : r < nr) (hnr : nr ≤ p.k) :
    w1Len p * r + w1Len p ≤ w1Len p * nr ∧ w1Len p * r + w1Len p ≤ p.k * w1Len p :=
  ⟨mul_row hr, w_row (Nat.lt_of_lt_of_le hr hnr)⟩

/-- Proves `SafeC` for buffers checked by `lv`, with `hnr : nr ≤ p.k` and `hna : na ≤ p.ℓ`. -/
tactic_template "safeC " hF:term:max hnr:term:max hna:term:max : tactic => `(tactic| exact
  ⟨by lv $hF, by show (VG.Proof.MlDsa.X86.Verify.YV _ _).apart (VG.Impl.MlDsa.X86.Verify.sb 1088 4) _ = true; lv $hF, by lv $hF, fun s hs => by have := $hna; lv $hF, by lv $hF, fun r hr => by
    have := VG.Proof.MlDsa.X86.Verify.w_rows hr $hnr
    lv $hF⟩)

theorem apart_append {Y : Lay} {b : Buf} {bs₁ bs₂ : List Buf} (h₁ : Y.apart b bs₁ = true)
    (h₂ : Y.apart b bs₂ = true) : Y.apart b (bs₁ ++ bs₂) = true := by
  simp only [Lay.apart, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁.1, h₁.2, h₂.2⟩

/-- `SafeC` of two lists of buffers, for both. -/
theorem SafeC.append {p : Params} {g nr na : Nat} {bs₁ bs₂ : List Buf} (h₁ : SafeC p g nr na bs₁) (h₂ : SafeC p g nr na bs₂) :
    SafeC p g nr na (bs₁ ++ bs₂) :=
  ⟨apart_append h₁.h h₂.h, apart_append h₁.keys h₂.keys, apart_append h₁.rho h₂.rho,
    fun s hs => apart_append (h₁.a s hs) (h₂.a s hs), apart_append h₁.acc h₂.acc,
    fun r hr => apart_append (h₁.w r hr) (h₂.w r hr)⟩

/-- `SafeC` of a buffer of `scratch` apart from the hint, the result, `KEYS`, `ρ`, the rows of `w₁`
so far and the entries of `Â` so far, proved once for any buffer (`safeC` on a literal list of buffers
costs seconds). -/
theorem SafeC.sc {p : Params} {g : Nat} (hF : GFacts p g) {nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ) {o l : Nat}
    (h0 : 0 < l) (h1 : o + l ≤ oACC ∨ oSB + 32 ≤ o) (h2 : o + l ≤ oB ∨ oB + w1Len p * nr ≤ o)
    (h3 : o + l ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + l ≤ oP 20 ∨ oP (20 + na) ≤ o ∧ o + l ≤ oP (20 + p.ℓ)) :
    SafeC p g nr na [sb o l] := by
  simp only [oACC, oSB, oB, oP] at h1 h2 h3 h4
  have hsb : ∀ {o l : Nat}, sb o l = ⟨3, o, l⟩ := rfl
  exact ⟨by lv hF, by show (YV _ _).apart (sb 1088 4) _ = true; lv hF, by lv hF, fun s hs => by lv hF, by lv hF, fun r hr => by
    have := w_rows hr hnr
    lv hF⟩

/-- `SafeC` of no buffers. -/
theorem SafeC.nil {p : Params} {g : Nat} (hF : GFacts p g) {nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ) :
    SafeC p g nr na [] := by
  safeC hF hnr hna

theorem SafeC.cons_sc {p : Params} {g : Nat} (hF : GFacts p g) {nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ) {o l : Nat}
    {bs : List Buf} (h0 : 0 < l) (h1 : o + l ≤ oACC ∨ oSB + 32 ≤ o)
    (h2 : o + l ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o) (h3 : o + l ≤ oP 0 ∨ oP 8 ≤ o)
    (h4 : o + l ≤ oP 20 ∨ oP (20 + na) ≤ o ∧ o + l ≤ oP (20 + p.ℓ)) (h : SafeC p g nr na bs) :
    SafeC p g nr na (sb o l :: bs) := by
  have : w1Len p * nr ≤ 1024 := by
    have := Nat.mul_le_mul_left (w1Len p) hnr; rw [Nat.mul_comm (w1Len p) p.k] at this; have := hF.w1; omega_arith
  exact (SafeC.sc hF hnr hna h0 h1 (by omega_using [h2, this]) h3 h4).append (bs₁ := [_]) h

/-- Proves `SafeC` of a list of buffers of `scratch` by `SafeC.cons_sc`, with `hnr : nr ≤ p.k` and `hna : na ≤ p.ℓ`. -/
tactic_template "safeCs " hF:term:max hnr:term:max hna:term:max : tactic => `(tactic| (
                   repeat' (first
                     | with_reducible exact VG.Proof.MlDsa.X86.Verify.SafeC.nil $hF $hnr $hna
                     | apply VG.Proof.MlDsa.X86.Verify.SafeC.cons_sc $hF $hnr $hna)
                   all_goals (
                     have := ($hF).w1; have := ($hF).k; have := ($hF).l; have := ($hF).ct
                     try simp only [VG.Impl.MlDsa.X86.Verify.oP, VG.Impl.MlDsa.X86.Verify.oB, VG.Impl.MlDsa.X86.Verify.oACC,
                       VG.Impl.MlDsa.X86.Verify.oSB, VG.Impl.MlDsa.X86.Verify.oSS, VG.Impl.MlDsa.X86.Verify.oCT]
                     omega_arith)))

theorem ci_of_sc {p : Params} {g : Nat} {s₀ s : State} (h : SC p g s₀ s) : CI p g s₀ 0 false 0 0 s := by
  obtain ⟨hh, ehh, hi⟩ := h.vb.hint
  obtain ⟨C, hC, hG⟩ := h.ex
  exact ⟨hh, _, C, h.vb.ctx, h.vb.norms, ehh, hi, h.keys, h.rho, fun s hs => absurd hs (Nat.not_lt_zero _), fun i hi => by
    rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.not_lt_zero _)]; exact h.vb.z i hi, hC, hG,
    fun r hr => absurd hr (Nat.not_lt_zero _)⟩

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g)
include hP hF

theorem nttZ_piece {j : Nat} (hj : j < p.ℓ) :
    VP p g (CI p g · j false 0 0) (CI p g · (j + 1) false 0 0) (nttAt P (pZ j)) :=
  inPlace_piece (Y := YV p g) hP.ntt vS (oP (8 + j)) vS oSS (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
    (ht := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h⟩ => ⟨h.ctx, by have := (h.z j hj).1; exact this⟩)
    fun s₀ s s' hp ⟨hh, A, C, h⟩ h' fr post => by
      refine ⟨hh, A, C, h.update hp (N := 80) (by omega_using []) (by safeCs hF (Nat.zero_le p.k) (Nat.zero_le p.ℓ)) fr h' (fun i hi => ?_)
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

theorem nttC_piece : VP p g (CI p g · p.ℓ false 0 0) (CI p g · p.ℓ true 0 0) (nttAt P pC) :=
  inPlace_piece (Y := YV p g) hP.ntt vS (oP 15) vS oSS (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
    (ht := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h⟩ => ⟨h.ctx, h.c.1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h⟩ h' fr post => by
      refine ⟨hh, A, C, h.update hp (N := 80) (by omega_using []) (by safeCs hF (Nat.zero_le p.k) (Nat.zero_le p.ℓ)) fr h'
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

Row `r`, step by step, with what the temporaries hold (`RI`): its entries of
`Â`, sampled (`aOne_piece`) or copied from the key (`copyA_piece`); `w′ = Σₛ Â[r, s]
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
open VG.Spec.MlDsa (Params Poly IPoly rejNTTPoly toRq ntt nttInv simpleBitPack)
open VG.Proof.MlDsa (PolyIs NatPolyIs Reduced polyAt HintIs)
open VG.Proof.MlDsa.Verify (vZ vHint vRho aSeed zHat dotAcc t1Hat wRow w1Row vT1)
open VG.Spec.Sha3 (bytesAt)

/-- In row `r`, with the facts `Q` about the temporaries. -/
def RI (p : Params) (g r : Nat)
    (Q : List (Vector Bool Spec.MlDsa.n) → (Nat → Nat → Poly) → Poly → State → Mem → Prop) (s₀ s : State) : Prop :=
  ∃ h A C, CX p g s₀ h A C p.ℓ true r p.ℓ s ∧ Q h A C s₀ s.mem

theorem CX.zh {p : Params} {g : Nat} {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat → Nat → Poly} {C : Poly} {cd : Bool}
    {nr na : Nat} {s₀ s : State} (hc : CX p g s₀ h A C p.ℓ cd nr na s) {i : Nat} (hi : i < p.ℓ) :
    PolyIs s.mem (Buf.addr s₀ (pZ i)) (zHat p (vSig p s₀) i) := by
  have e := hc.z i hi
  simp only [hi, ite_true] at e
  exact e

theorem CX.ch {p : Params} {g : Nat} {h : List (Vector Bool Spec.MlDsa.n)} {A : Nat → Nat → Poly} {C : Poly} {j nr na : Nat}
    {s₀ s : State} (hc : CX p g s₀ h A C j true nr na s) : PolyIs s.mem (Buf.addr s₀ pC) (ntt C) := by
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

/-- Whether `Â` is given. -/
def keyB (s₀ : State) : Bool := s₀.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32 != 0

/-- If `Â` is given, `pk` is a matrix key that holds it, on entry. -/
def KIn (p : Params) (g : Nat) (s₀ : State) : Prop := keyB s₀ = true → g = 1 ∧ ∃ A : Nat → Nat → Poly, ∀ r < p.k, ∀ s < p.ℓ,
  rejNTTPoly Spec.MlDsa.maxBounds.rejNTT (aSeed (vPk p s₀) r s) = some (A r s) ∧
    PolyIs s₀.mem (Buf.addr s₀ (rowA p r) + BitVec.ofNat 64 (1024 * s)) (A r s)

/-- What the core is given: `t̂₁`, and maybe `Â`. -/
abbrev Given (p : Params) (g : Nat) (s₀ : State) : Prop := T1Ok p s₀ ∧ KIn p g s₀

/-- A piece with a precondition `φ` on the initial state, which it keeps. -/
theorem piece_pure {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece Pre Pub A B c) :
    Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) (fun s₀ s => B s₀ s ∧ φ s₀) c where
  wp s₀ s hp ha := (h.wp s₀ s hp ha.1).mono fun _ hb => ⟨hb, ha.2⟩
  ct s₀ s₀' hp hp' hq := (h.ct s₀ s₀' hp hp' hq).mono (fun _ _ ⟨a, a'⟩ => ⟨a.1, a'.1⟩) fun _ _ h => h

/-! ## An entry of `Â`, sampled -/

section
variable (p : Params) (g : Nat)

/-- After the first byte of the seed of the entry `(r, c)`. -/
abbrev E1 (r c : Nat) (s₀ s : State) : Prop :=
  CI p g s₀ p.ℓ true r c s ∧ bytesAt s.mem (Buf.addr s₀ (sb (oSB + 32) 1)) 1 = [BitVec.ofNat 8 c]

/-- With the seed of the entry `(r, c)`. -/
abbrev E2 (r c : Nat) (s₀ s : State) : Prop :=
  CI p g s₀ p.ℓ true r c s ∧ bytesAt s.mem (Buf.addr s₀ (sb oSB 34)) 34 = aSeed (vPk p s₀) r c

/-- After `RejNTTPoly` for the entry `(r, c)`. -/
abbrev E3 (r c : Nat) (s₀ s : State) : Prop :=
  CI p g s₀ p.ℓ true r c s ∧ (s.gpr .eax = 1 → Reduced s.mem (Buf.addr s₀ (pA c))) ∧
    Spec.MlDsa.Outcome (fun b => rejNTTPoly b.rejNTT (aSeed (vPk p s₀) r c)) (s.gpr .eax)
      (polyAt s.mem (Buf.addr s₀ (pA c)))

end

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g) {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ)
include hF hr hc

theorem e_st1 : VP p g (CI p g · p.ℓ true r c) (E1 p g r c) (.block (st8 (oSB + 32) c)) :=
  st8_piece (Y := YV p g) (oSB + 32) c (by lvd) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h⟩ => h.ctx) fun s₀ s s' hp ⟨hh, A, C, h⟩ h' m' =>
      ⟨⟨hh, A, C, h.keep hp (N := 0) (by omega_using []) (by safeCs hF (Nat.le_of_lt hr) (Nat.le_of_lt hc))
        (fun j hj => by lvd) (by lvd) (m' ▸ frW8 (Y := YV p g)) h'⟩, by rw [m']; exact st8_bytes _ _ _ _ _⟩

theorem e_st2 : VP p g (E1 p g r c) (E2 p g r c) (.block (st8 (oSB + 33) r)) :=
  st8_piece (Y := YV p g) (oSB + 33) r (by lvd) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨⟨_, _, _, h⟩, _⟩ => h.ctx) fun s₀ s s' hp ⟨⟨hh, A, C, h⟩, hb⟩ h' m' => by
      have fr : Frame (FR s₀ [sb (oSB + 33) 1] 0) s.mem s'.mem := m' ▸ frW8 (Y := YV p g)
      refine ⟨⟨hh, A, C, h.keep hp (N := 0) (by omega_using []) (by safeCs hF (Nat.le_of_lt hr) (Nat.le_of_lt hc))
        (fun j hj => by lvd) (by lvd) fr h'⟩, ?_⟩
      have k32 := keepBytes hp (N := 0) (stkV (by omega_using [])) (b := sb oSB 32) (by lvd) fr
      have k1 := keepBytes hp (N := 0) (stkV (by omega_using [])) (b := sb (oSB + 32) 1) (by lvd) fr
      rw [show (34 : Nat) = 32 + (1 + 1) from rfl, bytes_cat hp _ (l₁ := 32) (by lvd) (by lvd),
        bytes_cat hp _ (l₁ := 1) (l₂ := 1) (by lvd) (by lvd), k32, k1, h.rho, hb, aSeed_eq, m']
      exact congrArg (fun x => vRho (vPk p s₀) ++ ([BitVec.ofNat 8 c] ++ x)) (st8_bytes _ _ _ _ _)

include hP in
theorem e_rej : VP p g (E2 p g r c) (E3 p g r c)
    (Impl.MlDsa.X86.KeyGen.callPR vS "vg_mldsa_rej_ntt_poly" P.rejNtt
      [.buf (sb oSB 34), .buf (pA c), .buf (ssB 2048)]) :=
  rejNtt_piece (Y := YV p g) hP.rejNtt vS oSB vS (oP (20 + c)) vS oSS (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
    (ht := .block []) (by kernel_rfl) (fun _ _ _ ⟨⟨_, _, _, h⟩, _⟩ => h.ctx)
    (fun s₀ s₀' s s' _ _ hq h h' => by rw [h.2, h'.2, (inputs_pub hq).1])
    fun s₀ s s' hp ⟨⟨hh, A, C, h⟩, hb⟩ h' fr red out => ⟨⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr) (Nat.le_of_lt hc)) (fun j hj => by lvd) (by lvd) fr h'⟩, red, by
        rw [hb] at out; exact out⟩

theorem e_mask : VP p g (E3 p g r c) (CI p g · p.ℓ true r (c + 1)) (maskA oACC (oP (20 + c))) := by
  have hl := hF.l
  refine maskA_piece (Y := YV p g) oACC (oP (20 + c)) (by lvd) (maskA_tt _) (fun _ _ _ ⟨⟨_, _, _, h⟩, _⟩ => h.ctx)
    fun s₀ s s' hp ⟨⟨hh, A, C, h⟩, red, out⟩ h' fr ha hc' => ?_
  simp only [YV_sc] at fr ha hc'
  have r01 : s.gpr .eax = 0 ∨ s.gpr .eax = 1 := by
    rcases out with ⟨e, _⟩ | ⟨e, _⟩
    exacts [.inr e, .inl e]
  obtain ⟨m1, m0⟩ := Proof.MlDsa.KeyGen.masked r01 hc'
  have fr' : Frame (FR s₀ [sb oACC 4, pA c] 0) s.mem s'.mem := fr2 fr
  have ea : accV s₀ s' = accV s₀ s &&& s.gpr .eax := ha
  have ew : ∀ r' < r, ∀ s, setE A r c (polyAt s'.mem (Buf.addr s₀ (pA c))) r' s = A r' s := fun r' hr' s =>
    setE_ne (by omega_using [hr'])
  refine ⟨hh, setE A r c (polyAt s'.mem (Buf.addr s₀ (pA c))), C, h', h.norms, h.hh,
    keepHint hp (N := 0) (by omega_using []) (by lvd) fr' h.hint, h.keys.keep hp (N := 0) (by omega_using []) (by lvd) fr',
    by rw [keepBytes hp (N := 0) (stkV (by omega_using [])) (by lvd) fr']; exact h.rho, fun s hs => ?_,
    fun i hi => keepPolyD hp (N := 0) (stkV (by omega_using [])) (by lvd) fr' (h.z i hi),
    keepPolyD hp (N := 0) (stkV (by omega_using [])) (by lvd) fr' h.c, by
      rw [ea]; exact h.gd.step hr hc ⟨hh, h.hh⟩ out fun e => (m1 e).2.1, fun r' hr' => ?_⟩
  · rcases (by omega_using [hs] : s < c ∨ s = c) with hs | rfl
    · rw [setE_ne (by omega_using [hs])]
      exact keepPolyD hp (N := 0) (stkV (by omega_using [])) (by lvd) fr' (h.a s hs)
    · rw [setE_eq]
      refine ⟨?_, rfl⟩
      rcases r01 with e0 | e1
      · exact (m0 e0).1
      · exact (m1 e1).2.2 (red e1)
  · have := w_rows hr' (Nat.le_of_lt hr)
    rw [keepBytes hp (N := 0) (stkV (by omega_using [])) (by simp only [wB]; lv hF) fr', w1Row_congr (ew r' hr')]
    exact h.w r' hr'

include hP in
theorem aOne_piece : VP p g (CI p g · p.ℓ true r c) (CI p g · p.ℓ true r (c + 1)) (aOne P r c) := by
  unfold aOne
  exact (e_st1 hF hr hc).seq ((e_st2 hF hr hc).seq ((e_rej hP hF hr hc).seq (e_mask hF hr hc)))

end

/-! ## A row of `Â` -/

theorem keyB_pub {p : Params} {g : Nat} (hF : GFacts p g) {s₀ s₀' : State} (hp : TPre (YV p g) s₀)
    (hp' : TPre (YV p g) s₀') (hq : TPub (YV p g) (lkC p) s₀ s₀') : keyB s₀ = keyB s₀' := by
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

/-- A piece never reached. -/
theorem piece_never {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (h : ∀ s₀ s, Pre s₀ → ¬ A s₀ s) : Piece Pre Pub A B c where
  wp s₀ s hp ha := absurd ha (h s₀ s hp)
  ct s₀ _ hp _ _ := fun _ _ _ _ _ _ ⟨a, _⟩ => absurd a (h s₀ _ hp)

theorem rowA_ok {p : Params} (hl : 1 ≤ p.ℓ ∧ p.ℓ ≤ 7) {r : Nat} (hr : r < p.k) : (YV p 1).ok (rowA p r) = true := by
  have := Proof.MlDsa.MatrixKey.poly_le p p.pkLen hr (i := p.ℓ) (by omega_using [])
  refine Lay.ok_iff.mpr ⟨show 0 < 5 by decide, Nat.mul_pos (by decide) hl.1, ?_⟩
  show Spec.MlDsa.matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r + 1) + 1024 * p.ℓ ≤ keyLen p 1
  rw [show keyLen p 1 = Spec.MlDsa.matrixKeyBytes p p.pkLen from rfl]
  omega_using [this]

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g) {r : Nat} (hr : r < p.k)
include hF hr

/-- Row `r` of `Â` copied from the key. -/
theorem copyA_piece : VP p g (fun s₀ s => (CI p g s₀ p.ℓ true r 0 s ∧ Given p g s₀) ∧ keyB s₀ = true)
    (fun s₀ s => CI p g s₀ p.ℓ true r p.ℓ s ∧ Given p g s₀)
    (copyW vS (rowA p r) (sb (oP 20) (1024 * p.ℓ)) (256 * p.ℓ)) := by
  have hl := hF.l; have hscr := hF.scr
  rcases (by have := hF.key; omega_using [this] : g = 0 ∨ g = 1) with rfl | rfl
  · exact piece_never fun s₀ s _ h => absurd (h.1.2.2 h.2).1 (by decide)
  have ra := rowA_ok hl hr
  have kd : (YV p 1).okW (sb (oP 20) (1024 * p.ℓ)) = true :=
    okWS (by omega_using [hl]) (by simp only [oP]; omega_using [hscr])
  refine copyW_piece' (Y := YV p 1) 0 _ vS _ (256 * p.ℓ) (1024 * p.ℓ) (by omega_using []) (by omega_using [hl]) (by omega_using [hl])
    (by simp only [Bool.and_eq_true]; exact ⟨⟨ra, kd⟩, sepRS (.inl (by decide))⟩)
    (h₁ := .block []) (by kernel_rfl) (by native_taint_decide) (fun _ _ _ ⟨⟨⟨_, _, _, h⟩, _⟩, _⟩ => h.ctx)
    fun s₀ s s' hp ⟨⟨⟨hh, A, C, h⟩, hG⟩, hk⟩ h' fr cp => ⟨?_, hG⟩
  obtain ⟨-, B, hB⟩ := hG.2 hk
  have k := h.keep hp (N := 0) (by omega_using []) (by safeCs hF (Nat.le_of_lt hr) (Nat.zero_le p.ℓ)) (fun j hj => by lvd)
    (by lvd) (fr1 fr) h'
  refine ⟨hh, setR A B r, C, k.ctx, k.norms, k.hh, k.hint, k.keys, k.rho, fun s hs => ?_, k.z, k.c,
    k.gd.row hr fun r hr s hs => (hB r hr s hs).1, fun r' hr' => ?_⟩
  · rw [setR_eq]
    have ka : (YV p 1).ok (pA s) = true := by lvd
    have a : Buf.addr s₀ (pA s) = Buf.addr s₀ (sb (oP 20) (1024 * p.ℓ)) + BitVec.ofNat 64 (1024 * s) := by
      rw [Buf.addr_eq hp ka, Buf.addr_eq hp (Lay.okW_iff.mp kd).1, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [oP, Nat.mul_add, Nat.add_assoc]
    rw [a]
    exact VG.Proof.MlDsa.Prepare.polyIs_copy (cp.trans (h.ctx.roBytes hp ra rfl)) (by omega_using [hs]) (hB r hr s hs).2
  · rw [w1Row_congr fun s => setR_ne (by omega_using [hr'])]
    exact k.w r' hr'

include hP

theorem aRow_piece : VP p g (fun s₀ s => CI p g s₀ p.ℓ true r 0 s ∧ Given p g s₀)
    (fun s₀ s => CI p g s₀ p.ℓ true r p.ℓ s ∧ Given p g s₀) (aRow P p r) := by
  unfold aRow
  refine ifNoKeys_piece (Y := YV p g) keyB (by lvd) (by native_taint_decide) (fun _ _ _ ⟨⟨_, _, _, h⟩, _⟩ => h.ctx)
    (fun s₀ s s' hp ⟨⟨hh, A, C, h⟩, hG⟩ h' m => ⟨⟨hh, A, C, h.keep hp (bs := []) (N := 0) (by omega_using [])
      (SafeC.nil hF (Nat.le_of_lt hr) (Nat.zero_le _)) (fun j hj => by lvd) (by lvd) (by rw [m]; exact Frame.refl _ _) h'⟩, hG⟩)
    (fun s₀ s _ ⟨⟨_, _, _, h⟩, _⟩ => by
      show (s.mem.readW (Buf.addr s₀ (sb oKEYS 4)) 32 != 0) = _
      rw [h.keys.keys]; rfl)
    (fun _ _ hp hp' hq => keyB_pub hF hp hp' hq) ?_ (copyA_piece hF hr)
  exact (piece_pure (Given p g) ((seqR_piece (I := fun c => (CI p g · p.ℓ true r c)) p.ℓ 0 fun c _ hc =>
    aOne_piece hP hF hr (by omega_using [hc])).mono (fun _ _ _ h => h) fun _ _ _ h => by simpa using h)).mono
      (fun _ _ _ h => h.1) fun _ _ _ h => h

end

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g) {r : Nat} (hr : r < p.k)
include hP hF hr

theorem mulW_row : VP p g (CI p g · p.ℓ true r p.ℓ)
    (RI p g r fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r 1))
    (callP vS "vg_mldsa_multiply_ntt" P.mul [.buf pW, .buf (pA 0), .buf (pZ 0)]) := by
  have hl := hF.l
  refine mul_piece (Y := YV p g) _ _ _ _ _ _ hP.mul (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
    (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨_, _, _, h⟩ => ⟨h.ctx, (h.a 0 (by omega_using [hl])).1, (h.zh (by omega_using [hl])).1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr) (Nat.le_refl p.ℓ)) (fun i hi => by lvd) (by lvd) fr h', ?_⟩
  rw [(h.a 0 (by omega_using [hl])).2, (h.zh (by omega_using [hl])).2] at out
  show PolyIs _ _ (Spec.MlDsa.add Spec.MlDsa.zero _)
  rw [Proof.MlDsa.Verify.add_zero_left]
  exact out

theorem mulAddW_row {j : Nat} (hj : j < p.ℓ) :
    VP p g (RI p g r fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r j))
      (RI p g r fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r (j + 1)))
      (mulAddS P j) := by
  have hl := hF.l
  refine mulAdd_piece (Y := YV p g) _ _ _ _ _ _ hP.mulAdd (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
    (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨_, _, _, h, hw⟩ => ⟨h.ctx, hw.1, (h.a j hj).1, (h.zh hj).1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr) (Nat.le_refl p.ℓ)) (fun i hi => by lvd) (by lvd) fr h', ?_⟩
  rw [hw.2, (h.a j hj).2, (h.zh hj).2] at out
  exact out

theorem mulT_row : VP p g (fun s₀ s => RI p g r (fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r p.ℓ)) s₀ s ∧
      T1Ok p s₀)
    (fun s₀ s => RI p g r (fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r p.ℓ) ∧
      PolyIs m (Buf.addr s₀ pT2) (Spec.MlDsa.multiplyNTT (ntt C) (t1Hat (vPk p s₀) r))) s₀ s ∧ T1Ok p s₀)
    (callP vS "vg_mldsa_multiply_ntt" P.mul [.buf pT2, .buf pC, .buf (tB r)]) := by
  have tp : ∀ {s₀ s : State}, TPre (YV p g) s₀ → Ctx (YV p g) s₀ s → T1Ok p s₀ →
      PolyIs s.mem (Buf.addr s₀ (tB r)) (t1Hat (vPk p s₀) r) := fun hp hc ht =>
    Proof.MlDsa.Verify.polyIs_congr (fun k hk => hc.ro hp (b := tB r) (by lvd) rfl hk) (ht r hr)
  exact mul_piece (Y := YV p g) _ _ _ _ _ _ hP.mul (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
    (ht := .block []) (by kernel_rfl) (fun _ _ hp ⟨⟨_, _, _, h, _⟩, ht⟩ => ⟨h.ctx, h.ch.1, (tp hp h.ctx ht).1⟩)
    fun s₀ s s' hp ⟨⟨hh, A, C, h, hw⟩, ht⟩ h' fr out => ⟨⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr) (Nat.le_refl p.ℓ)) (fun i hi => by lvd) (by lvd) fr h',
      keepPolyD hp (stkV (by omega_using [])) (by lvd) fr hw, by rw [h.ch.2, (tp hp h.ctx ht).2] at out; exact out⟩, ht⟩

theorem sub_row : VP p g (RI p g r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r p.ℓ) ∧
      PolyIs m (Buf.addr s₀ pT2) (Spec.MlDsa.multiplyNTT (ntt C) (t1Hat (vPk p s₀) r)))
    (RI p g r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (Spec.MlDsa.sub (dotAcc p (vSig p s₀) A r p.ℓ)
      (Spec.MlDsa.multiplyNTT (ntt C) (t1Hat (vPk p s₀) r))))
    (callP vS "vg_mldsa_sub" P.sub [.buf pW, .buf pT2]) :=
  acc_piece (Y := YV p g) hP.sub _ _ _ _ (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
    (ht := .block []) (by kernel_rfl) (fun _ _ _ ⟨_, _, _, h, hw, ht⟩ => ⟨h.ctx, hw.1, ht.1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw, ht⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr) (Nat.le_refl p.ℓ)) (fun i hi => by lvd) (by lvd) fr h', by rw [hw.2, ht.2] at out; exact out⟩

theorem inv_rowV : VP p g (RI p g r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (Spec.MlDsa.sub
      (dotAcc p (vSig p s₀) A r p.ℓ) (Spec.MlDsa.multiplyNTT (ntt C) (t1Hat (vPk p s₀) r))))
    (RI p g r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (wRow p (vPk p s₀) (vSig p s₀) A (ntt C) r))
    (callP vS "vg_mldsa_inv_ntt" P.invNtt [.buf pW, .buf (ssB 1024)]) :=
  inPlace_piece (Y := YV p g) hP.invNtt vS (oP 18) vS oSS (by lvd) (Nat.le_of_eq (YV_stk p g).symm)
    (ht := .block []) (by kernel_rfl) (fun _ _ _ ⟨_, _, _, h, hw⟩ => ⟨h.ctx, hw.1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr) (Nat.le_refl p.ℓ)) (fun i hi => by lvd) (by lvd) fr h', by rw [hw.2] at out; exact out⟩

omit hP in
theorem addr_pB {s₀ : State} (hp : TPre (YV p g) s₀) :
    Buf.addr s₀ (pB r) = Buf.addr s₀ (hB p.k) + BitVec.ofNat 64 (1024 * r) := by
  rw [Buf.addr_eq hp (b := pB r) (by lvd), Buf.addr_eq hp (b := hB p.k) (by lvd), BitVec.add_assoc,
    ← BitVec.ofNat_add]
  simp only [oP]

theorem hint_row : VP p g (RI p g r fun _ A C s₀ m => PolyIs m (Buf.addr s₀ pW) (wRow p (vPk p s₀) (vSig p s₀) A (ntt C) r))
    (RI p g r fun h A C s₀ m => NatPolyIs m (Buf.addr s₀ pW1) (w1Row p (vPk p s₀) (vSig p s₀) A (ntt C) h r))
    (callP vS "vg_mldsa_use_hint" P.useHint [.buf (pB r), .buf pW, .imm p.γ₂, .buf pW1]) :=
  useHint_piece (Y := YV p g) hP.useHint vS (oP r) vS (oP 18) p.γ₂ vS (oP 19) hF.g2 (by lvd)
    (Nat.le_of_eq (YV_stk p g).symm) (ht := .block []) (by kernel_rfl) (fun _ _ _ ⟨_, _, _, h, hw⟩ => ⟨h.ctx, hw.1⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw⟩ h' fr out => ⟨hh, A, C, h.keep hp (N := 80) (by omega_using [])
      (by safeCs hF (Nat.le_of_lt hr) (Nat.le_refl p.ℓ)) (fun i hi => by lvd) (by lvd) fr h', by
        have e := addr_pB hF hr hp
        simp only [pB, sb] at e
        rw [hw.2, e, Proof.MlDsa.Verify.hintAt_row h.hint hr] at out
        exact out⟩

theorem pack_row : VP p g (RI p g r fun h A C s₀ m =>
      NatPolyIs m (Buf.addr s₀ pW1) (w1Row p (vPk p s₀) (vSig p s₀) A (ntt C) h r))
    (CI p g · p.ℓ true (r + 1) 0)
    (callP vS "vg_mldsa_simple_bit_pack" P.simpleBitPack
      [.buf pW1, .imm (w1Max p), .buf (sb (oB + w1Len p * r) (w1Len p)), .imm (w1Len p)]) := by
  have hwr := w_row hr
  refine sbp_piece (Y := YV p g) hP.simpleBitPack vS (oP 19) (w1Max p) vS (oB + w1Len p * r) (w1Len p) hF.sbp.1
    hF.sbp.2 (by lvd) (Nat.le_of_eq (YV_stk p g).symm) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h, hw⟩ => ⟨h.ctx, natPoly_le hw fun i hi => by
      simp only [w1Row, Vector.getElem_zipWith]
      exact Proof.MlDsa.Verify.useHint_le hF.g2 _ _⟩)
    fun s₀ s s' hp ⟨hh, A, C, h, hw⟩ h' fr out => ⟨hh, A, C, ?_⟩
  have hc := h.keep hp (N := 80) (by omega_using []) (by safeCs hF (Nat.le_of_lt hr) (Nat.le_refl p.ℓ)) (fun i hi => by lvd) (by lvd) fr h'
  refine ⟨hc.ctx, hc.norms, hc.hh, hc.hint, hc.keys, hc.rho, fun s hs => absurd hs (Nat.not_lt_zero _), hc.z, hc.c,
    hc.gd.next, fun r' hr' => ?_⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
  · have := w_rows hr' (Nat.le_of_lt hr)
    rw [keepBytes hp (stkV (by omega_using [])) (by lvd) fr]; exact h.w r' hr'
  · rw [hw] at out; exact out

theorem row_piece : VP p g (fun s₀ s => CI p g s₀ p.ℓ true r 0 s ∧ Given p g s₀)
    (fun s₀ s => CI p g s₀ p.ℓ true (r + 1) 0 s ∧ Given p g s₀) (row P p r) := by
  have hl := hF.l
  unfold row
  refine (aRow_piece hP hF hr).seq ?_
  refine (piece_pure (KIn p g) (A := fun s₀ s => CI p g s₀ p.ℓ true r p.ℓ s ∧ T1Ok p s₀)
    (B := fun s₀ s => CI p g s₀ p.ℓ true (r + 1) 0 s ∧ T1Ok p s₀) ?_).mono (fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩
  refine (piece_pure (T1Ok p) (mulW_row hP hF hr)).seq ?_
  refine Piece.seq (B := fun s₀ s => RI p g r (fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r p.ℓ)) s₀ s ∧
      T1Ok p s₀)
    (piece_pure (T1Ok p) ((seqR_piece (I := fun j => RI p g r fun _ A _ s₀ m => PolyIs m (Buf.addr s₀ pW) (dotAcc p (vSig p s₀) A r j))
      (p.ℓ - 1) 1 fun j _ hj => mulAddW_row hP hF hr (by omega_using [hl, hj])).mono (fun _ _ _ h => h)
      fun _ _ _ h => by rwa [show 1 + (p.ℓ - 1) = p.ℓ by omega_using [hl]] at h)) ?_
  exact (mulT_row hP hF hr).seq ((piece_pure (T1Ok p) (sub_row hP hF hr)).seq
    ((piece_pure (T1Ok p) (inv_rowV hP hF hr)).seq ((piece_pure (T1Ok p) (hint_row hP hF hr)).seq
      (piece_pure (T1Ok p) (pack_row hP hF hr)))))

end

end VG.Proof.MlDsa.X86.Verify

end

/-!
# ML-DSA verification on x86 (32-bit): `c`

`ρ` copied to the seed, then `c =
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
variable (p : Params) (g : Nat)

/-- After `SampleInBall`. -/
structure SB (s₀ s : State) : Prop where
  sr : SR p g s₀ s
  acc : accV s₀ s = 1
  red : s.gpr .eax = 1 → Reduced s.mem (Buf.addr s₀ pC)
  out : Spec.MlDsa.Outcome (fun b => (sampleInBall p.τ b.ball (vCt p (vSig p s₀))).map toRq) (s.gpr .eax)
    (polyAt s.mem (Buf.addr s₀ pC))

end

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g)
include hF

theorem rho_piece : VP p g (fun s₀ s => (VB p g s₀ s ∧ accV s₀ s = 1) ∧ Kept s₀ s)
    (fun s₀ s => SR p g s₀ s ∧ accV s₀ s = 1) (copyW vS ⟨0, 0, 32⟩ (sb oSB 32) 8) :=
  copyW_piece (Y := YV p g) 0 0 vS oSB 8 (by decide) (by decide) (by lvd) (h₁ := .block []) (by kernel_rfl)
    (by native_taint_decide) (fun _ _ _ h => h.1.1.ctx) fun s₀ s s' hp ⟨h, hk⟩ h' fr cp => by
      have fr' : Frame (FR s₀ [sb oSB 32] 0) s.mem s'.mem := fr1 fr
      refine ⟨⟨h.1.keep hp (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd) fr' h',
        hk.keep hp (N := 0) (by omega_using []) (by lvd) fr', ?_⟩,
        by rw [acc_keepV hp (N := 0) (by omega_using []) (by lvd) fr']; exact h.2⟩
      rw [show (32 : Nat) = 4 * 8 from rfl, cp, ← show (32 : Nat) = 4 * 8 from rfl,
        pk_slice hF hp h.1.ctx (by decide) (by have := hF.pk; omega_using [this]), List.drop_zero]
      rfl

include hP in
theorem ball_call : VP p g (fun s₀ s => SR p g s₀ s ∧ accV s₀ s = 1) (SB p g)
    (Impl.MlDsa.X86.KeyGen.callPR vS "vg_mldsa_sample_in_ball" P.ball
      [.buf ⟨2, 0, p.ctildeLen⟩, .imm p.ctildeLen, .imm p.τ, .buf pC, .buf (ssB 2048)]) :=
  ball_piece (Y := YV p g) hP.ball 2 0 p.ctildeLen p.τ vS (oP 15) vS oSS hF.ball (by lvd)
    (Nat.le_of_eq (YV_stk p g).symm) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1.vb.ctx)
    (fun s₀ s₀' s s' hp hp' hq h h' => by
      rw [sig_slice hF hp h.1.vb.ctx (by lvd), sig_slice hF hp' h'.1.vb.ctx (by lvd), (inputs_pub hq).2.2])
    fun s₀ s s' hp h h' fr red out => by
      refine ⟨h.1.keep hp (N := 80) (by omega_using []) (by lvd) (fun j hj => by lvd) (by lvd) (by lvd) fr h',
        by rw [acc_keepV hp (N := 80) (by omega_using []) (by lvd) fr]; exact h.2, red, ?_⟩
      rw [sig_slice hF hp h.1.vb.ctx (by lvd), List.drop_zero] at out
      exact out

theorem ball_mask : VP p g (SB p g) (SC p g) (maskA oACC (oP 15)) := by
  have hl := hF.l
  refine maskA_piece (Y := YV p g) oACC (oP 15) (by lvd) (maskA_tt _) (fun _ _ _ h => h.sr.vb.ctx)
    fun s₀ s s' hp h h' fr ha hc => ?_
  simp only [YV_sc] at fr ha hc
  have r01 : s.gpr .eax = 0 ∨ s.gpr .eax = 1 := by
    rcases h.out with ⟨e, _⟩ | ⟨e, _⟩
    exacts [.inr e, .inl e]
  obtain ⟨m1, m0⟩ := Proof.MlDsa.KeyGen.masked r01 hc
  have fr' : Frame (FR s₀ [sb oACC 4, pC] 0) s.mem s'.mem := fr2 fr
  have ea : accV s₀ s' = accV s₀ s &&& s.gpr .eax := ha
  refine ⟨h.sr.keep hp (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd) (by lvd) (by lvd) fr' h',
    polyAt s'.mem (Buf.addr s₀ pC), ⟨?_, rfl⟩, ?_⟩
  · rcases r01 with e0 | e1
    · exact (m0 e0).1
    · exact (m1 e1).2.2 (h.red e1)
  · rw [ea, h.acc]
    rcases h.out with ⟨ho, b', hb'⟩ | ⟨ho, hn⟩
    · obtain ⟨c, hc, hcC⟩ := Option.map_eq_some_iff.mp hb'
      exact .inl ⟨by rw [ho]; decide, b', c, fun r s _ hd => absurd hd (by simp only [Dn]; omega), hc,
        by rw [hcC, (m1 ho).2.1]⟩
    · rw [ho]
      obtain ⟨hh, ehh, -⟩ := h.sr.vb.hint
      refine .inr ⟨by decide, ?_⟩
      show Spec.MlDsa.verifyMu p minBounds (vPk p s₀) (vMu s₀) (vSig p s₀) ≠ some true
      rw [Proof.MlDsa.Verify.verifyMu_ball_none minBounds _ _ ehh (Option.map_eq_none_iff.mp hn)]
      exact fun h => nomatch h

include hP in
theorem samples_piece : VP p g (fun s₀ s => (VB p g s₀ s ∧ accV s₀ s = 1) ∧ Kept s₀ s) (SC p g) (samples P p) := by
  unfold samples
  exact (rho_piece hF).seq ((ball_call hP hF).seq (ball_mask hF))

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
variable (p : Params) (g : Nat) (s₀ : State)

/-- `c̃′`, with the hint `h`, `Â` and `c` of the samplers. -/
abbrev ctOf (h : List (Vector Bool Spec.MlDsa.n)) (A : Nat → Nat → Poly) (C : Poly) : List Byte :=
  Spec.MlDsa.H (vMu s₀ ++ (List.range p.k).flatMap fun r =>
    simpleBitPack (w1Row p (vPk p s₀) (vSig p s₀) A (ntt C) h r) (w1Max p)) p.ctildeLen

/-- After the hash. -/
def CH (s : State) : Prop :=
  ∃ h A C, CX p g s₀ h A C p.ℓ true p.k 0 s ∧ bytesAt s.mem (Buf.addr s₀ (sb oCT p.ctildeLen)) p.ctildeLen = ctOf p s₀ h A C

end

section
variable {p : Params} {g : Nat} (hF : GFacts p g)
include hF

theorem hash_piece : VP p g (CI p g · p.ℓ true p.k 0) (CH p g)
    (hash2 vS 0 200 136 0x1f ⟨1, 0, 64⟩ (sb oB (p.k * w1Len p)) (sb oCT p.ctildeLen)) := by
  have hw := hF.w1; have hct := hF.ct
  refine hash2_piece (Y := YV p g) 0 200 136 0x1f ⟨1, 0, 64⟩ (sb oB (p.k * w1Len p)) (sb oCT p.ctildeLen)
    Proof.MlKem.rate136 (by lvd) (by rw [YV_stk]; omega_using []) (by decide) (by show p.k * w1Len p < 2 ^ 32; omega_using [hw])
    (by show p.ctildeLen < 2 ^ 32; omega_using [hct]) (by native_taint_decide) (h₁ := .block []) (by kernel_rfl)
    (h₂ := .block []) (by kernel_rfl) (h₃ := .block []) (by kernel_rfl) (h₄ := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, _, h⟩ => h.ctx) fun s₀ s s' hp ⟨hh, A, C, h⟩ h' fr out => ⟨hh, A, C,
      h.keep hp (N := 40) (by omega_using []) (by safeCs hF (Nat.le_refl p.k) (Nat.zero_le p.ℓ)) (fun i hi => by lvd) (by lvd) fr h', ?_⟩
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

theorem cmp_piece' : VP p g (CH p g) (VFin p g) (cmpAnd (sb oCT p.ctildeLen) ⟨2, 0, p.ctildeLen⟩ p.ctildeLen) := by
  have hct := hF.ct
  refine cmpAnd_piece (Y := YV p g) (a := sb oCT p.ctildeLen) (b := ⟨2, 0, p.ctildeLen⟩) rfl (by lvd) (by lvd)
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
  rcases h.gd with ⟨h1, b, c, hA, hc, rfl⟩ | ⟨h0, hn⟩
  · have hv := Proof.MlDsa.Verify.verifyMu_rows p b (vPk p s₀) (vMu s₀) (vSig p s₀) h.hh h.hint.1
      (fun r hr s hs => hA r s hs (.inl hr)) hc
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
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g)
include hP hF

theorem compute_piece : VP p g (fun s₀ s => SC p g s₀ s ∧ Given p g s₀) (fun s₀ s => VFin p g s₀ s ∧ Given p g s₀)
    (compute P p) := by
  have hl := hF.l; have hk := hF.k
  unfold compute
  refine Piece.seq (B := fun s₀ s => CI p g s₀ p.ℓ false 0 0 s ∧ Given p g s₀)
    (piece_pure (Given p g) ((seqR_piece (I := fun j => (CI p g · j false 0 0)) p.ℓ 0
      fun j _ hj => nttZ_piece hP hF (by omega_using [hj])).mono (fun _ _ _ h => ci_of_sc h)
        fun _ _ _ h => by simpa using h)) ?_
  refine (piece_pure (Given p g) (nttC_piece hP hF)).seq ?_
  refine Piece.seq (B := fun s₀ s => CI p g s₀ p.ℓ true p.k 0 s ∧ Given p g s₀)
    ((seqR_piece (I := fun r s₀ s => CI p g s₀ p.ℓ true r 0 s ∧ Given p g s₀) p.k 0
      fun r _ hr => row_piece hP hF (by omega_using [hr])).mono (fun _ _ _ h => h) fun _ _ _ h => by simpa using h) ?_
  exact piece_pure (Given p g) ((hash_piece hF).seq (cmp_piece' hF))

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
abbrev Done (p : Params) (g : Nat) (s₀ s : State) : Prop := VFin p g s₀ s ∧ s.gpr .eax = accV s₀ s

theorem hOf_pub {p : Params} {g : Nat} {s₀ s₀' : State} (hq : TPub (YV p g) (lkC p) s₀ s₀') : hOf p s₀ = hOf p s₀' := by
  simp only [hOf, (inputs_pub hq).2.2]

theorem norms_pub {p : Params} {g : Nat} {s₀ s₀' : State} (hq : TPub (YV p g) (lkC p) s₀ s₀') :
    decide (NormsOk p s₀ p.ℓ) = decide (NormsOk p s₀' p.ℓ) := by
  simp only [NormsOk, (inputs_pub hq).2.2]

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} {g : Nat} (hF : GFacts p g)
include hP hF

/-- Once the norms of `z` are within the bound. -/
theorem ok2_piece : VP p g (fun s₀ s => (ZI p g s₀ p.ℓ s ∧ Given p g s₀) ∧ decide (NormsOk p s₀ p.ℓ) = true)
    (fun s₀ s => VFin p g s₀ s ∧ Given p g s₀) (.seq (samples P p) (compute P p)) :=
  ((piece_pure (Given p g) (samples_piece hP hF)).seq (compute_piece hP hF)).mono
    (fun _ _ _ ⟨⟨h, hg⟩, hn⟩ => by
      have hn := of_decide_eq_true hn
      exact ⟨⟨⟨⟨h.ctx, h.hint, h.z, hn⟩, by rw [h.acc, ifp hn _ _]⟩, h.kept⟩, hg⟩)
    fun _ _ _ h => h

/-- Once the hint is well formed. -/
theorem ok1_piece : VP p g (fun s₀ s => (H1 p g s₀ s ∧ (hOf p s₀).isSome = true) ∧ Given p g s₀)
    (fun s₀ s => VFin p g s₀ s ∧ Given p g s₀)
    (.seq (seqR (zOne P p) 0 p.ℓ) (ifOk (.seq (samples P p) (compute P p)))) := by
  refine Piece.seq (B := fun s₀ s => ZI p g s₀ p.ℓ s ∧ Given p g s₀)
    (piece_pure (Given p g) ((seqR_piece (I := fun i => (ZI p g · i)) p.ℓ 0
    fun i _ hi => zOne_piece hP hF (by omega_using [hi])).mono (fun s₀ s _ ⟨h, hs⟩ => ?_) fun _ _ _ h => by simpa using h)) ?_
  · rcases h.2.1 with ⟨e, ho⟩ | ⟨_, hn⟩
    · exact ⟨h.1, ho, fun j hj => absurd hj (Nat.not_lt_zero _), by
        rw [e, ifp (fun j hj => absurd hj (Nat.not_lt_zero _)) _ _], h.2.2⟩
    · rw [hn] at hs; exact absurd hs (by decide)
  refine ifOk_piece (Y := YV p g) (fun s₀ => decide (NormsOk p s₀ p.ℓ)) (by lvd) (by native_taint_decide)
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
theorem ret_piece : VP p g (VFin p g) (Done p g) (.block [.mov .eax (.mem (at_ .esi oACC))]) :=
  ld32_piece (Y := YV p g) oACC (by lvd) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.1)
    fun s₀ s s' _ h h' m e => ⟨⟨h', by rw [accV, m]; exact h.2⟩, by rw [e, accV, m]; rfl⟩

omit hP in
theorem kept_p0 {s₀ s : State} (hp : TPre (YV p g) s₀) (m : s.mem = (P0 s₀).mem) : Kept s₀ s := by
  refine ⟨?_⟩
  rw [m]; exact Mem.readW_congr fun i hi => p0_keep hp (b := sb oKEYS 4) (by lvd) i hi

theorem body_piece : VP p g (fun s₀ s => s = P0 s₀ ∧ Given p g s₀) (fun s₀ s => Done p g s₀ s ∧ Given p g s₀) (body P p) := by
  unfold body
  refine (piece_pure (Given p g) ((ldscM_piece (Y := YV p g) (ht := .block []) (by kernel_rfl)).mono (fun _ _ _ h => h)
    fun s₀ s hp h => ⟨h.1, kept_p0 hF hp h.2⟩)).seq
    ((piece_pure (Given p g) (hint_piece hP hF)).seq ?_)
  refine Piece.seq (ifOk_piece (Y := YV p g) (fun s₀ => (hOf p s₀).isSome) (by lvd) (by native_taint_decide)
    (fun _ _ _ h => h.1.1) (fun s₀ s s' _ h h' m => ⟨⟨h', ?_, h.1.2.2.mem m⟩, h.2⟩) (fun s₀ s _ h => ?_) (fun _ _ _ _ hq => by
      rw [hOf_pub hq]) ((ok1_piece hP hF).mono (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) fun _ _ _ h => h)
      fun s₀ s _ h hn => ⟨⟨h.1.1, .inr ⟨?_, ?_⟩⟩, h.2⟩) (piece_pure (Given p g) (ret_piece hF))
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

theorem NoSp.ifNoKeys {c d : Prog isa} (hc : NoSp c) (hd : NoSp d) : NoSp (ifNoKeys c d) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.ite hc hd)

theorem NoSp.ifOk {c : Prog isa} (hc : NoSp c) : NoSp (ifOk c) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.ite hc (NoSp.of_all (by kernel_rfl)))

theorem copyW_nosp (a b : Buf) (w : Nat) : NoSp (copyW vS a b w) :=
  NoSp.of_all (by unfold copyW ptrTo; split <;> split <;> rfl)

theorem body_nosp {P : Prims} (hP : PrimsOk P) (p : Params) : NoSp (body P p) := by
  unfold body
  refine NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq ?_ (NoSp.seq (NoSp.ifOk (NoSp.seq (NoSp.seqR (fun i => ?_) _ _)
    (NoSp.ifOk (NoSp.seq ?_ ?_)))) (NoSp.of_all (by kernel_rfl))))
  · unfold hint
    exact NoSp.seq (NoSp.callPR hP.hintUnpack.nosp) (NoSp.of_all (by kernel_rfl))
  · unfold zOne
    exact NoSp.seq (NoSp.callP hP.bitUnpack.nosp) (NoSp.seq (NoSp.callPR hP.normLt.nosp) (NoSp.of_all (by kernel_rfl)))
  · unfold samples
    exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.callPR hP.ball.nosp) (NoSp.of_all (by kernel_rfl)))
  · unfold compute
    refine NoSp.seq (NoSp.seqR (fun i => NoSp.callP hP.ntt.nosp) _ _) (NoSp.seq (NoSp.callP hP.ntt.nosp)
      (NoSp.seq (NoSp.seqR (fun r => ?_) _ _) (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.of_all (by kernel_rfl)))))
    unfold row aRow
    refine NoSp.seq (NoSp.ifNoKeys (NoSp.seqR (fun s => ?_) _ _) (copyW_nosp _ _ _)) ?_
    · unfold aOne
      exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by kernel_rfl))
        (NoSp.seq (NoSp.callPR hP.rejNtt.nosp) (NoSp.of_all (by kernel_rfl))))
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
theorem t1Ok_of {p : Params} {g : Nat} (hF : GFacts p g) {s₀ : State} (hp : TPre (YV p g) s₀)
    (h : T1In p s₀.mem ((arg s₀ 4).setWidth 64) (Spec.Sha3.bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.pkLen)) :
    T1Ok p s₀ := fun r hr => by
  have e := h r hr
  rw [PreparedKey.public_poly p _ hr] at e
  rw [Buf.addr_eq hp (b := tB r) (by lvd)]
  simp only [vPk, addr0]
  exact e

/-- The contract's precondition on the rows of `pk`, as the proof's. -/
theorem kIn_of {p : Params} {g : Nat} (hF : GFacts p g) {s₀ : State} (hp : TPre (YV p g) s₀)
    (h : AIn p g s₀.mem ((arg s₀ 3).setWidth 64) ((arg s₀ 0).setWidth 64)
      (Spec.Sha3.bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.pkLen)) : KIn p g s₀ := fun hk => by
  rcases h with h | ⟨rfl, A, hA⟩
  · rw [keyB, Buf.addr_eq hp (b := sb oKEYS 4) (by lvd), h] at hk; exact absurd hk (by decide)
  refine ⟨rfl, A, fun r hr s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hA r hr s hs
  rw [Buf.addr_eq hp (rowA_ok hF.l hr)]
  simp only [vPk, addr0]
  refine ⟨h1, ?_⟩
  rw [show 1024 * ((p.ℓ + 1) * r + 1 + s) = 1024 * ((p.ℓ + 1) * r + 1) + 1024 * s by omega_using [],
    BitVec.ofNat_add (x := 1024 * ((p.ℓ + 1) * r + 1))] at h2
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using h2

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

theorem verify_core_sat {p : Params} {g : Nat} (hg : g < 2) (hp3 : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    ∃ s, (verifyCoreContract p g X86.abi 96).pre s := by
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
  have ha : AIn p g m 0x40000 0x8000 (Spec.Sha3.bytesAt m 0x8000 p.pkLen) :=
    .inl ((rd _ (by decide)).trans (by decide +kernel))
  refine ⟨satState m [⟨0x8000, keyLen p g⟩, ⟨0x1000, 64⟩, ⟨0x2000, p.sigLen⟩, ⟨0x100000, 1024 * p.k⟩]
    [⟨0x40000, (Spec.MlDsa.verifyScratchWords p - 128 * p.k) * 8⟩, ⟨0x5004, 20⟩], ?_⟩
  have a0 : ∀ τ : State, τ.mem = m → τ.gpr .esp = 0x5000 → arg τ 0 = 0x8000 ∧ arg τ 1 = 0x1000 ∧ arg τ 2 = 0x2000 ∧
      arg τ 3 = 0x40000 ∧ arg τ 4 = 0x100000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [rd _ (by decide)] <;> kernel_rfl
  obtain ⟨b0, b1, b2, b3, b4⟩ := a0 (satState m [⟨0x8000, keyLen p g⟩, ⟨0x1000, 64⟩, ⟨0x2000, p.sigLen⟩,
    ⟨0x100000, 1024 * p.k⟩] [⟨0x40000, (Spec.MlDsa.verifyScratchWords p - 128 * p.k) * 8⟩, ⟨0x5004, 20⟩]) rfl rfl
  have ag : argAddr (satState m [⟨0x8000, keyLen p g⟩, ⟨0x1000, 64⟩, ⟨0x2000, p.sigLen⟩,
    ⟨0x100000, 1024 * p.k⟩] [⟨0x40000, (Spec.MlDsa.verifyScratchWords p - 128 * p.k) * 8⟩, ⟨0x5004, 20⟩]) 0 = 0x5004 := rfl
  sig_pre [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, ag]
  clear hm low rd hb
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega_using [hg]
  all_goals rcases hp3 with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact ht
      | exact ha
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-- `vg_mldsa{44,65,87}_verify_core` of the parameter sets of Table 1 meets
`verifyCoreContract` with 96 bytes of stack. -/
theorem verify_verified {P : Prims} (hP : PrimsOk P) (p : Params) {g : Nat} (hg : g < 2)
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    Verified X86.target (verify P p) (verifyCoreContract p g X86.abi 96) := by
  have hF : GFacts p g := { vfacts hp with key := hg }
  have hb : Piece (fun s => TPre (YV p g) s ∧ Given p g s) (TPub (YV p g) (lkC p)) (fun s₀ s => s = P0 s₀)
      (fun s₀ s => Ctx (YV p g) s₀ s ∧ Done p g s₀ s) (body P p) :=
    { wp := fun s₀ s h₀ ha => ((body_piece hP hF).wp s₀ s h₀.1 ⟨ha, h₀.2⟩).mono fun _ h => ⟨h.1.1.1, h.1⟩
      ct := fun s₀ s₀' h₀ h₀' hq => ((body_piece hP hF).ct s₀ s₀' h₀.1 h₀'.1 hq).mono
        (fun _ _ ⟨a, a'⟩ => ⟨⟨a, h₀.2⟩, ⟨a', h₀'.2⟩⟩) fun _ _ h => h }
  have hl := Piece.leaf (W (YV p g)) (body_nosp hP p) (fun _ hp => ⟨hp.1.E0_big, by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1) (hb.mono (fun _ _ _ h => h)
      fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h.2⟩)
  refine Piece.verified ((hl.pre_mono (fun _ h => ⟨(pre_of h).1, t1Ok_of hF (pre_of h).1 (pre_of h).2.1,
      kIn_of hF (pre_of h).1 (pre_of h).2.2⟩)
    fun _ _ _ _ h => pub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) (verify_core_sat hg hp)
  obtain ⟨habi, -, -, s, ⟨⟨-, hd⟩, hax⟩, hm, hax'⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  rw [sw_app, hax', hax]
  simp only [vPk, vMu, vSig, addr0] at hd
  exact hd

end VG.Proof.MlDsa.X86.Verify
