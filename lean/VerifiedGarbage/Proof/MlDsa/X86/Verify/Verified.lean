module

public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Base
public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Row
public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Samp
public import VerifiedGarbage.Proof.MlKem.X86.DecapsCmp
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
import VerifiedGarbage.Proof.MlKem.X86.TopKem
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
meta import VerifiedGarbage.Proof.MlDsa.X86.Verify.Local
meta import VerifiedGarbage.Proof.MlDsa.X86.Verify.Row
meta import VerifiedGarbage.Proof.MlDsa.X86.Verify.Samp
meta import VerifiedGarbage.Proof.MlKem.X86.DecapsCmp
meta import VerifiedGarbage.Proof.MlKem.X86.TopKem
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal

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

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hF

theorem rho_piece : VP p (fun s₀ s => VB p s₀ s ∧ accV s₀ s = 1) (SA p · 0) (copyW vS ⟨0, 0, 32⟩ (sb oSB 32) 8) :=
  copyW_piece (Y := YV p) 0 0 vS oSB 8 (by decide) (by decide) (by lvd) (h₁ := .block []) (by kernel_rfl)
    (by native_taint_decide) (fun _ _ _ h => h.1.ctx) fun s₀ s s' hp h h' fr cp => by
      have fr' : Frame (FR s₀ [sb oSB 32] 0) s.mem s'.mem := fr1 fr
      refine ⟨h.1.keep hp (N := 0) (by omega_using []) (by lvd) (fun j hj => by lvd) fr' h', ?_,
        fun _ _ => toRq Proof.MlDsa.KeyGen.zeroI, fun r s hb => absurd hb.2 (by omega_using []),
        .inl ⟨by rw [acc_keepV hp (N := 0) (by omega_using []) (by lvd) fr']; exact h.2, minBounds,
          fun r s hb => absurd hb.2 (by omega_using [])⟩⟩
      rw [show (32 : Nat) = 4 * 8 from rfl, cp, ← show (32 : Nat) = 4 * 8 from rfl,
        pk_slice hF hp h.1.ctx (by lvd), List.drop_zero]
      rfl

include hP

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

theorem samples_piece : VP p (fun s₀ s => VB p s₀ s ∧ accV s₀ s = 1) (SC p) (samples P p) := by
  unfold samples
  refine (rho_piece hF).seq ?_
  refine Piece.seq (B := (SA p · (8 * p.k))) ((seqR_piece (I := fun r => (SA p · (8 * r))) p.k 0
    fun r _ hr => aRow_piece hP hF (by omega_using [hr])).mono (fun _ _ _ h => h) fun _ _ _ h => by simpa using h) ?_
  exact (ball_call hP hF).seq (ball_mask hF)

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

theorem hOf_pub {p : Params} {s₀ s₀' : State} (hq : TPub (YV p) (lkV p) s₀ s₀') : hOf p s₀ = hOf p s₀' := by
  simp only [hOf, (inputs_pub hq).2.2]

theorem norms_pub {p : Params} {s₀ s₀' : State} (hq : TPub (YV p) (lkV p) s₀ s₀') :
    decide (NormsOk p s₀ p.ℓ) = decide (NormsOk p s₀' p.ℓ) := by
  simp only [NormsOk, (inputs_pub hq).2.2]

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : VFacts p)
include hP hF

/-- Once the norms of `z` are within the bound. -/
theorem ok2_piece : VP p (fun s₀ s => (ZI p s₀ p.ℓ s ∧ T1Ok p s₀) ∧ decide (NormsOk p s₀ p.ℓ) = true)
    (fun s₀ s => VFin p s₀ s ∧ T1Ok p s₀) (.seq (samples P p) (compute P p)) :=
  ((piece_pure (T1Ok p) (samples_piece hP hF)).mono (fun _ _ _ ⟨⟨h, ht⟩, hn⟩ => by
    have hn := of_decide_eq_true hn
    exact ⟨⟨⟨h.ctx, h.hint, h.z, hn⟩, by rw [h.acc, ifp hn _ _]⟩, ht⟩) fun _ _ _ h => h).seq (compute_piece hP hF)

/-- Once the hint is well formed. -/
theorem ok1_piece : VP p (fun s₀ s => (H1 p s₀ s ∧ (hOf p s₀).isSome = true) ∧ T1Ok p s₀)
    (fun s₀ s => VFin p s₀ s ∧ T1Ok p s₀)
    (.seq (seqR (zOne P p) 0 p.ℓ) (ifOk (.seq (samples P p) (compute P p)))) := by
  refine Piece.seq (B := fun s₀ s => ZI p s₀ p.ℓ s ∧ T1Ok p s₀)
    (piece_pure (T1Ok p) ((seqR_piece (I := fun i => (ZI p · i)) p.ℓ 0
    fun i _ hi => zOne_piece hP hF (by omega_using [hi])).mono (fun s₀ s _ ⟨h, hs⟩ => ?_) fun _ _ _ h => by simpa using h)) ?_
  · rcases h.2 with ⟨e, ho⟩ | ⟨_, hn⟩
    · exact ⟨h.1, ho, fun j hj => absurd hj (Nat.not_lt_zero _), by
        rw [e, ifp (fun j hj => absurd hj (Nat.not_lt_zero _)) _ _]⟩
    · rw [hn] at hs; exact absurd hs (by decide)
  refine ifOk_piece (Y := YV p) (fun s₀ => decide (NormsOk p s₀ p.ℓ)) (by lvd) (by native_taint_decide)
    (fun _ _ _ h => h.1.ctx) (fun s₀ s s' _ h h' m => ⟨⟨h', ?_, ?_, ?_⟩, h.2⟩) (fun s₀ s _ h => ?_)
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

theorem body_piece : VP p (fun s₀ s => s = P0 s₀ ∧ T1Ok p s₀) (fun s₀ s => Done p s₀ s ∧ T1Ok p s₀) (body P p) := by
  unfold body
  refine (piece_pure (T1Ok p) (ldsc_piece (Y := YV p) (ht := .block []) (by kernel_rfl))).seq
    ((piece_pure (T1Ok p) (hint_piece hP hF)).seq ?_)
  refine Piece.seq (ifOk_piece (Y := YV p) (fun s₀ => (hOf p s₀).isSome) (by lvd) (by native_taint_decide)
    (fun _ _ _ h => h.1.1) (fun s₀ s s' _ h h' m => ⟨⟨h', ?_⟩, h.2⟩) (fun s₀ s _ h => ?_) (fun _ _ _ _ hq => by
      rw [hOf_pub hq]) ((ok1_piece hP hF).mono (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) fun _ _ _ h => h)
      fun s₀ s _ h hn => ⟨⟨h.1.1, .inr ⟨?_, ?_⟩⟩, h.2⟩) (piece_pure (T1Ok p) (ret_piece hF))
  · rcases h.1.2 with ⟨e, hh, eh, hi⟩ | ⟨e, hn⟩
    · exact .inl ⟨by rw [accV, m]; exact e, hh, eh, by rw [m]; exact hi⟩
    · exact .inr ⟨by rw [accV, m]; exact e, hn⟩
  · show (accV s₀ s != 0) = _
    rcases h.1.2 with ⟨e, _, eh, _⟩ | ⟨e, hn⟩
    · rw [e, eh]; rfl
    · rw [e, hn]; rfl
  · rcases h.1.2 with ⟨_, _, eh, _⟩ | ⟨e, _⟩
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
    refine NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.seqR (fun r => NoSp.seqR (fun e => ?_) _ _) _ _)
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

/-- `vg_mldsa{44,65,87}_verify_core` of the parameter sets of Table 1 meets
`verifyCoreContract` with 96 bytes of stack (given that its precondition can
hold, which a run of `vg_mldsa*_prepare_verifying_key` shows). -/
theorem verify_verified {P : Prims} (hP : PrimsOk P) (p : Params)
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87)
    (hsat : ∃ s, (verifyCoreContract p X86.abi 96).pre s) :
    Verified X86.target (verify P p) (verifyCoreContract p X86.abi 96) := by
  have hF := vfacts hp
  have hb : Piece (fun s => TPre (YV p) s ∧ T1Ok p s) (TPub (YV p) (lkV p)) (fun s₀ s => s = P0 s₀)
      (fun s₀ s => Ctx (YV p) s₀ s ∧ Done p s₀ s) (body P p) :=
    { wp := fun s₀ s h₀ ha => ((body_piece hP hF).wp s₀ s h₀.1 ⟨ha, h₀.2⟩).mono fun _ h => ⟨h.1.1.1, h.1⟩
      ct := fun s₀ s₀' h₀ h₀' hq => ((body_piece hP hF).ct s₀ s₀' h₀.1 h₀'.1 hq).mono
        (fun _ _ ⟨a, a'⟩ => ⟨⟨a, h₀.2⟩, ⟨a', h₀'.2⟩⟩) fun _ _ h => h }
  have hl := Piece.leaf (W (YV p)) (body_nosp hP p) (fun _ hp => ⟨hp.1.E0_big, by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1) (hb.mono (fun _ _ _ h => h)
      fun _ _ _ h => ⟨⟨h.1.frame, h.1.esp, h.1.rd, h.1.wr⟩, h.2⟩)
  refine Piece.verified ((hl.pre_mono (fun _ h => ⟨(pre_of h).1, t1Ok_of hF (pre_of h).1 (pre_of h).2⟩)
    fun _ _ _ _ h => pub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) hsat
  obtain ⟨habi, -, -, s, ⟨⟨-, hd⟩, hax⟩, hm, hax'⟩ := hq
  refine ⟨habi, ?_⟩
  sig_post [verifyCoreContract, verifyCoreSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  rw [sw_app, hax', hax]
  simp only [vPk, vMu, vSig, addr0] at hd
  exact hd

end VG.Proof.MlDsa.X86.Verify
