module

public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Compute
import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Control
import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Piece
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.Prepare
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Blocks
import VerifiedGarbage.Proof.MlKem.Arm.Loops
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Compute
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.MlKem.Arm.Loops

/-!
# ML-DSA verification on 32-bit ARM: the rows of `w′₁`

Row `r`: the sum of the products `Â[r, s] ẑ[s]` in `W` (polynomial 18),
`t̂₁[r]` (polynomial 16), from the key's row or unpacked and transformed,
`ĉ t̂₁[r]` (polynomial 17) subtracted from the sum, `NTT⁻¹` of it, `w′₁[r]`
(polynomial 19) by `UseHint`, and its `SimpleBitPack` to `B` (`row_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Verify

open VG VG.Arm VG.Arm.RegUpd VG.Proof.MlKem.Arm
open VG.Proof.MlDsa.Arm.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv Callee ip_ok ip_tr
  mul_ok mul_tr mulAdd_ok mulAdd_tr sub_ok sub_tr MulOk AccOk T1Ok t1_ok t1_tr UhOk uh_ok uh_tr SbpOk sbp_ok sbp_tr
  polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD inB_bounds)
open VG.Impl.MlDsa.Arm.Verify
open VG.Impl.MlDsa.Arm.KeyGen (seqR)
open VG.Spec.MlDsa (Params toRq ntt nttInv multiplyNTT sub simpleBitPack useHint ofInt simpleBitUnpack t1Max d n q)
open VG.Proof.MlDsa (HintIs PolyIs NatPolyIs polyAt natPolyAt coeffAt Reduced)
open VG.Proof.MlDsa.Verify (vZ zHat w1Row wRow dotAcc t1Hat vT1)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

/-- The polynomial `j` of the working space is `f`. -/
abbrev PIs (p : Params) (STK : Nat) (σ : State) (j : Nat) (f : Spec.MlDsa.Poly) (s : State) : Prop :=
  PolyIs s.mem ((vlay p STK σ).A 0 (oP j)) f

/-- In row `r`, with `f` holding of the memory. -/
abbrev RowI (p : Params) (STK : Nat) (r : Nat)
    (f : State → (Nat → Nat → Spec.MlDsa.Poly) → Spec.MlDsa.Poly → List (Vector Bool n) → State → Prop)
    (σ s : State) : Prop :=
  ∃ A' cc h R, KC5 p STK σ A' cc h R p.ℓ true r p.ℓ s ∧ f σ A' cc h s

/-- `t₁[r]` unpacked. -/
abbrev t1Raw (pk : List Byte) (r : Nat) : Spec.MlDsa.Poly := (vT1 pk r).map fun c => ofInt (c * 2 ^ d : Nat)

theorem KC5.aR {p : Params} {STK : Nat} {σ : State} {A' cc h R nz nc nr} {s : State}
    (hk : KC5 p STK σ A' cc h R nz nc nr p.ℓ s) {j : Nat} (hj : j < p.ℓ) :
    PIs p STK σ (20 + j) (A' nr j) s := hk.a j hj

theorem KC5.zR {p : Params} {STK : Nat} {σ : State} {A' cc h R nc nr na} {s : State}
    (hk : KC5 p STK σ A' cc h R p.ℓ nc nr na s) {j : Nat} (hj : j < p.ℓ) :
    PIs p STK σ (8 + j) (zHat p (sgOf p σ) j) s := by
  have := hk.z j hj; rwa [ifp hj] at this

theorem KC5.cR {p : Params} {STK : Nat} {σ : State} {A' cc h R nr na} {s : State}
    (hk : KC5 p STK σ A' cc h R p.ℓ true nr na s) : PIs p STK σ 15 (ntt cc) s := by
  have := hk.c; rwa [ifp rfl] at this

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p) {STK : Nat} (hS : S + 8 ≤ STK)
  {r : Nat} (hr : r < p.k)
include hP hF hS hr

/-! ## `W = Σₛ Â[r, s] ẑ[s]` -/

omit hP hS hr in
theorem mulW_m {σ : State} {j : Nat} (hj : j < p.ℓ) : MulOk (vlay p STK σ) vWb pW (pA j) (pZ j) := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF,
    by vsep hF⟩

theorem mulW_piece :
    VPiece p STK (KA p STK p.ℓ true r p.ℓ) (RowI p STK r fun σ A' _ _ => PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r 1))
      (mulAt P pW (pA 0) (pZ 0)) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5⟩ => ?_, ?_⟩
  · have ha := hk5.aR (j := 0) (by omega_using [hl])
    have hz := hk5.zR (j := 0) (by omega_using [hl])
    refine mul_ok hP.mul hk5.vc.site (by omega_using [hS]) (mulW_m hF (by omega_using [hl])) ha.1 hz.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    show PolyIs s'.mem (lpa (vlay p STK σ) pW) _
    rw [show dotAcc p (sgOf p σ) A' r 1 = _ from Proof.MlDsa.Verify.add_zero_left _]
    have e1 : polyAt s.mem (lpa (vlay p STK σ) (pA 0)) = A' r 0 := ha.2
    have e2 : polyAt s.mem (lpa (vlay p STK σ) (pZ 0)) = zHat p (sgOf p σ) 0 := hz.2
    rw [e1, e2] at hb
    exact hb
  · refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      (Reduced x.mem (lpa (vlay p STK σ) (pA 0)) ∧ Reduced x.mem (lpa (vlay p STK σ) (pZ 0))) ∧
      (Reduced y.mem (lpa (vlay p STK σ) (pA 0)) ∧ Reduced y.mem (lpa (vlay p STK σ) (pZ 0))))
      (RelCT.exists_ fun σ => mul_tr hP.mul (by omega_using [hS]) (mulW_m hF (σ := σ) (by omega_using [hl]))
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ?_
    have a₂ : Reduced _ (lpa (vlay p STK _) (pA 0)) := (h₂.aR (j := 0) (by omega_using [hl])).1
    have z₂ : Reduced _ (lpa (vlay p STK _) (pZ 0)) := (h₂.zR (j := 0) (by omega_using [hl])).1
    rw [← vlay_pub pub] at a₂ z₂
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, ⟨(h₁.aR (j := 0) (by omega_using [hl])).1, (h₁.zR (j := 0) (by omega_using [hl])).1⟩, ⟨a₂, z₂⟩⟩

theorem mulAddW_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p STK (RowI p STK r fun σ A' _ _ => PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r j))
      (RowI p STK r fun σ A' _ _ => PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r (j + 1)))
      (mulAddAt P pW (pA j) (pZ j)) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · have ha := hk5.aR hj
    have hz := hk5.zR hj
    refine mulAdd_ok hP.mulAdd hk5.vc.site (by omega_using [hS]) (mulW_m hF hj) hw.1 ha.1 hz.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    show PolyIs s'.mem (lpa (vlay p STK σ) pW) _
    have e0 : polyAt s.mem (lpa (vlay p STK σ) pW) = dotAcc p (sgOf p σ) A' r j := hw.2
    have e1 : polyAt s.mem (lpa (vlay p STK σ) (pA j)) = A' r j := ha.2
    have e2 : polyAt s.mem (lpa (vlay p STK σ) (pZ j)) = zHat p (sgOf p σ) j := hz.2
    rw [e0, e1, e2] at hb
    exact hb
  · refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      (Reduced x.mem (lpa (vlay p STK σ) pW) ∧ Reduced x.mem (lpa (vlay p STK σ) (pA j)) ∧
        Reduced x.mem (lpa (vlay p STK σ) (pZ j))) ∧
      (Reduced y.mem (lpa (vlay p STK σ) pW) ∧ Reduced y.mem (lpa (vlay p STK σ) (pA j)) ∧
        Reduced y.mem (lpa (vlay p STK σ) (pZ j))))
      (RelCT.exists_ fun σ => mulAdd_tr hP.mulAdd (by omega_using [hS]) (mulW_m hF (σ := σ) hj)
        fun x y ⟨T, ⟨a, b, c⟩, ⟨d, e, f⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d, e, f⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p STK _) pW) := w₂.1
    have a₂ : Reduced _ (lpa (vlay p STK _) (pA j)) := (h₂.aR hj).1
    have z₂ : Reduced _ (lpa (vlay p STK _) (pZ j)) := (h₂.zR hj).1
    rw [← vlay_pub pub] at w₂' a₂ z₂
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, ⟨w₁.1, (h₁.aR hj).1, (h₁.zR hj).1⟩, ⟨w₂', a₂, z₂⟩⟩

theorem dot_piece :
    VPiece p STK (KA p STK p.ℓ true r p.ℓ) (RowI p STK r fun σ A' _ _ => PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ))
      (dot P p) := by
  have hl := hF.l
  unfold dot
  refine (mulW_piece hP hF hS hr).seq (Piece.mono (Piece.seqR
    (I := fun j => RowI p STK r fun σ A' _ _ => PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r j)) (p.ℓ - 1) 1
    fun j h1 h2 => mulAddW_piece hP hF hS hr (by omega_using [hl, h2])) (fun _ _ _ h => h) fun _ _ _ h => ?_)
  rwa [show 1 + (p.ℓ - 1) = p.ℓ by omega_using [hl]] at h

/-! ## `t̂₁[r]` -/

/-- After `t₁[r]`. -/
abbrev F2 (p : Params) (STK r : Nat) (t : State → Spec.MlDsa.Poly) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly)
    (_cc : Spec.MlDsa.Poly) (_h : List (Vector Bool n)) (s : State) : Prop :=
  PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ) s ∧ PIs p STK σ 16 (t σ) s

omit hP hS in
theorem t1_m {σ : State} : T1Ok (vlay p STK σ) vWb (.r4, 32 + 320 * r) pT := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF⟩

theorem t1_piece :
    VPiece p STK (RowI p STK r fun σ A' _ _ => PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ))
      (RowI p STK r (F2 p STK r fun σ => t1Raw (pkOf p σ) r)) (unpackT1At P (.r4, 32 + 320 * r) pT) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · unfold unpackT1At
    refine t1_ok hP.unpackT1 hk5.vc.site (by omega_using [hS]) (t1_m hF hr) fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)),
        polyIs_keepW hk5.vc.site.ok k'.frame (by vsep hF) (by decide) rfl hw, ?_⟩
    have e : bytesAt s.mem (lpa (vlay p STK σ) (.r4, 32 + 320 * r)) 320 =
        ((pkOf p σ).drop (32 + 320 * r)).take 320 := pk_slice hk5.vc (by rw [hF.pk]; omega_using [hr])
    rw [e] at hb
    exact hb
  · unfold unpackT1At
    exact rel_of (RelCT.exists_ fun σ => t1_tr hP.unpackT1 (by omega_using [hS]) (t1_m hF (σ := σ) hr) fun x y h => h)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩

omit hP hS hr in
theorem nttT_m {σ : State} : PtrIn (vlay p STK σ) pT 1024 ∧ PtrIn (vlay p STK σ) (sc oSS) 1024 ∧
    sepB (vlay p STK σ).sizes (tri pT 1024) (tri (sc oSS) 1024) = true := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, by vsep hF⟩

theorem nttT_piece :
    VPiece p STK (RowI p STK r (F2 p STK r fun σ => t1Raw (pkOf p σ) r))
      (RowI p STK r (F2 p STK r fun σ => t1Hat (pkOf p σ) r)) (nttAt P pT) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw, ht⟩ => ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := nttT_m hF (STK := STK) (σ := σ)
    unfold nttAt
    refine ip_ok (t := ntt) hP.ntt hk5.vc.site (by omega_using [hS]) m1 m2 (show ix Reg.r7 ∈ vWb by decide)
      (show ix Reg.r7 ∈ vWb by decide) m3 ht.1 fun s' k' hb => ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)),
        polyIs_keepW hk5.vc.site.ok k'.frame (by vsep hF) (by decide) rfl hw, ?_⟩
    have e : polyAt s.mem (lpa (vlay p STK σ) pT) = t1Raw (pkOf p σ) r := ht.2
    rw [e] at hb
    exact hb
  · unfold nttAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p STK σ) pT) ∧ Reduced y.mem (lpa (vlay p STK σ) pT))
      (RelCT.exists_ fun σ => by
        obtain ⟨m1, m2, m3⟩ := nttT_m hF (STK := STK) (σ := σ)
        exact ip_tr (t := ntt) hP.ntt (by omega_using [hS]) m1 m2 (show ix Reg.r7 ∈ vWb by decide)
          (show ix Reg.r7 ∈ vWb by decide) m3 fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, _, t₁⟩ ⟨_, _, _, _, h₂, _, t₂⟩ => ?_
    have t₂' : Reduced _ (lpa (vlay p STK _) pT) := t₂.1
    rw [← vlay_pub pub] at t₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, t₁.1, t₂'⟩

/-! ## `W = NTT⁻¹(W - ĉ t̂₁[r])` -/

/-- After `ĉ t̂₁[r]`. -/
abbrev F4 (p : Params) (STK r : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (_h : List (Vector Bool n)) (s : State) : Prop :=
  PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ) s ∧ PIs p STK σ 17 (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r)) s

omit hP hS hr in
theorem mulT_m {σ : State} : MulOk (vlay p STK σ) vWb pT2 pC pT := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF,
    by vsep hF⟩

theorem mulT_piece :
    VPiece p STK (RowI p STK r (F2 p STK r fun σ => t1Hat (pkOf p σ) r)) (RowI p STK r (F4 p STK r))
      (mulAt P pT2 pC pT) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw, ht⟩ => ?_, ?_⟩
  · have hc := hk5.cR
    refine mul_ok hP.mul hk5.vc.site (by omega_using [hS]) (mulT_m hF) hc.1 ht.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)),
        polyIs_keepW hk5.vc.site.ok k'.frame (by vsep hF) (by decide) rfl hw, ?_⟩
    have e1 : polyAt s.mem (lpa (vlay p STK σ) pC) = ntt cc := hc.2
    have e2 : polyAt s.mem (lpa (vlay p STK σ) pT) = t1Hat (pkOf p σ) r := ht.2
    rw [e1, e2] at hb
    exact hb
  · refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      (Reduced x.mem (lpa (vlay p STK σ) pC) ∧ Reduced x.mem (lpa (vlay p STK σ) pT)) ∧
      (Reduced y.mem (lpa (vlay p STK σ) pC) ∧ Reduced y.mem (lpa (vlay p STK σ) pT)))
      (RelCT.exists_ fun σ => mul_tr hP.mul (by omega_using [hS]) (mulT_m hF (σ := σ))
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, _, t₁⟩ ⟨_, _, _, _, h₂, _, t₂⟩ => ?_
    have c₂ : Reduced _ (lpa (vlay p STK _) pC) := h₂.cR.1
    have t₂' : Reduced _ (lpa (vlay p STK _) pT) := t₂.1
    rw [← vlay_pub pub] at c₂ t₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, ⟨h₁.cR.1, t₁.1⟩, ⟨c₂, t₂'⟩⟩

omit hP hS hr in
theorem subW_m {σ : State} : AccOk (vlay p STK σ) vWb pW pT2 := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF⟩

theorem subW_piece :
    VPiece p STK (RowI p STK r (F4 p STK r))
      (RowI p STK r fun σ A' cc _ => PIs p STK σ 18
        (sub (dotAcc p (sgOf p σ) A' r p.ℓ) (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r))))
      (subAt P pW pT2) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw, ht⟩ => ?_, ?_⟩
  · refine sub_ok hP.sub hk5.vc.site (by omega_using [hS]) (subW_m hF) hw.1 ht.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    have e1 : polyAt s.mem (lpa (vlay p STK σ) pW) = dotAcc p (sgOf p σ) A' r p.ℓ := hw.2
    have e2 : polyAt s.mem (lpa (vlay p STK σ) pT2) = _ := ht.2
    rw [e1, e2] at hb
    exact hb
  · refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      (Reduced x.mem (lpa (vlay p STK σ) pW) ∧ Reduced x.mem (lpa (vlay p STK σ) pT2)) ∧
      (Reduced y.mem (lpa (vlay p STK σ) pW) ∧ Reduced y.mem (lpa (vlay p STK σ) pT2)))
      (RelCT.exists_ fun σ => sub_tr hP.sub (by omega_using [hS]) (subW_m hF (σ := σ))
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁, t₁⟩ ⟨_, _, _, _, h₂, w₂, t₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p STK _) pW) := w₂.1
    have t₂' : Reduced _ (lpa (vlay p STK _) pT2) := t₂.1
    rw [← vlay_pub pub] at w₂' t₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, ⟨w₁.1, t₁.1⟩, ⟨w₂', t₂'⟩⟩

omit hP hS hr in
theorem invW_m {σ : State} : PtrIn (vlay p STK σ) pW 1024 ∧ PtrIn (vlay p STK σ) (sc oSS) 1024 ∧
    sepB (vlay p STK σ).sizes (tri pW 1024) (tri (sc oSS) 1024) = true := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, by vsep hF⟩

theorem invW_piece :
    VPiece p STK (RowI p STK r fun σ A' cc _ => PIs p STK σ 18
        (sub (dotAcc p (sgOf p σ) A' r p.ℓ) (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r))))
      (RowI p STK r fun σ A' cc _ => PIs p STK σ 18 (wRow p (pkOf p σ) (sgOf p σ) A' (ntt cc) r))
      (invNttAt P pW) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := invW_m hF (STK := STK) (σ := σ)
    unfold invNttAt
    refine ip_ok (t := nttInv) hP.invNtt hk5.vc.site (by omega_using [hS]) m1 m2 (show ix Reg.r7 ∈ vWb by decide)
      (show ix Reg.r7 ∈ vWb by decide) m3 hw.1 fun s' k' hb => ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p STK σ) pW) = _ := hw.2
    rw [e] at hb
    exact hb
  · unfold invNttAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p STK σ) pW) ∧ Reduced y.mem (lpa (vlay p STK σ) pW))
      (RelCT.exists_ fun σ => by
        obtain ⟨m1, m2, m3⟩ := invW_m hF (STK := STK) (σ := σ)
        exact ip_tr (t := nttInv) hP.invNtt (by omega_using [hS]) m1 m2 (show ix Reg.r7 ∈ vWb by decide)
          (show ix Reg.r7 ∈ vWb by decide) m3 fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p STK _) pW) := w₂.1
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w₁.1, w₂'⟩

/-! ## `w′₁[r]`, packed to `B` -/

omit hP hS in
theorem uh_m {σ : State} : UhOk (vlay p STK σ) vWb (pH r) pW p.γ₂ pW1 := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF,
    by vsep hF, hF.g2.1, hF.g2.2⟩

omit hP hF hS in
theorem hint_row {σ : State} {m : Mem} {h : List (Vector Bool n)}
    (hh : HintIs m ((vlay p STK σ).A 0 (oP 0)) p.k h) :
    (Proof.MlDsa.hintAt m (lpa (vlay p STK σ) (pH r)) 1).headD (Vector.replicate n false) =
      h.getD r (Vector.replicate n false) := by
  have e : lpa (vlay p STK σ) (pH r) = (vlay p STK σ).A 0 (oP 0) + BitVec.ofNat 64 (1024 * r) := by
    show (vlay p STK σ).A 0 (oP r) = _
    rw [Lay.A, Lay.A, add_ofNat_add, show oP 0 + 1024 * r = oP r by simp only [oP]]
  rw [e]
  exact Proof.MlDsa.Verify.hintAt_row hh hr

theorem uh_piece :
    VPiece p STK (RowI p STK r fun σ A' cc _ => PIs p STK σ 18 (wRow p (pkOf p σ) (sgOf p σ) A' (ntt cc) r))
      (RowI p STK r fun σ A' cc h s => NatPolyIs s.mem ((vlay p STK σ).A 0 (oP 19))
        (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r))
      (useHintAt P (pH r) pW p.γ₂ pW1) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · unfold useHintAt
    refine uh_ok hP.useHint hk5.vc.site (by omega_using [hS]) (uh_m hF hr) hw.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p STK σ) pW) = _ := hw.2
    rw [e, hint_row hr hk5.hint] at hb
    exact hb
  · unfold useHintAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p STK σ) pW) ∧ Reduced y.mem (lpa (vlay p STK σ) pW))
      (RelCT.exists_ fun σ => uh_tr hP.useHint (by omega_using [hS]) (uh_m hF (σ := σ) hr)
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p STK _) pW) := w₂.1
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w₁.1, w₂'⟩

omit hP hS in
theorem sbpW_m {σ : State} : SbpOk (vlay p STK σ) vWb pW1 (w1Max p) (sc (oB + w1Len p * r)) (w1Len p) := by
  have hk := hF.k
  rcases hF.w1l with e | ⟨e, _⟩ <;>
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF [e]⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF [e],
    hF.sbp.1, hF.sbp.2.1⟩

omit hP hS hr in
theorem w1_bound {σ : State} {m : Mem} {a : Addr} {A' : Nat → Nat → Spec.MlDsa.Poly} {ch : Spec.MlDsa.Poly}
    {h : List (Vector Bool n)} {r : Nat} (h1 : NatPolyIs m a (w1Row p (pkOf p σ) (sgOf p σ) A' ch h r)) :
    ∀ i < n, (coeffAt m a i).toNat ≤ w1Max p := fun i hi => by
  rw [show (coeffAt m a i).toNat = (w1Row p (pkOf p σ) (sgOf p σ) A' ch h r)[i]'hi from by
    rw [← h1]; simp only [natPolyAt, Vector.getElem_ofFn]]
  simp only [w1Row, Vector.getElem_zipWith]
  exact Proof.MlDsa.Verify.useHint_le hF.g2.1 _ _

theorem sbpW_piece :
    VPiece p STK (RowI p STK r fun σ A' cc h s => NatPolyIs s.mem ((vlay p STK σ).A 0 (oP 19))
        (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r))
      (KX p STK p.ℓ true (r + 1)) (sbpAt P pW1 (w1Max p) (sc (oB + w1Len p * r)) (w1Len p)) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · unfold sbpAt
    refine sbp_ok hP.simpleBitPack hk5.vc.site (by omega_using [hS]) (sbpW_m hF hr) (w1_bound hF hw) fun s' k' hb =>
      ⟨A', cc, h, R, ?_⟩
    have hk' := hk5.keep hF k' (by
      have : w1Len p * r + w1Len p ≤ p.k * w1Len p := by
        rw [← Nat.mul_succ, Nat.mul_comm p.k]; exact Nat.mul_le_mul_left _ hr
      k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _))
    refine ⟨⟨hk'.vc, hk'.hh, hk'.hint, hk'.rho, fun _ h => absurd h (Nat.not_lt_zero _), hk'.z, hk'.c,
      fun r' hr' => ?_⟩, hk'.r11, hk'.gd.next⟩
    rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
    · exact hk'.rows r' hr'
    · show bytesAt s'.mem (lpa (vlay p STK σ) (sc (oB + w1Len p * r'))) (w1Len p) = _
      rw [hb]
      exact congrArg (simpleBitPack · (w1Max p)) hw
  · unfold sbpAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      (∀ i < n, (coeffAt x.mem (lpa (vlay p STK σ) pW1) i).toNat ≤ w1Max p) ∧
      (∀ i < n, (coeffAt y.mem (lpa (vlay p STK σ) pW1) i).toNat ≤ w1Max p))
      (RelCT.exists_ fun σ => sbp_tr hP.simpleBitPack (by omega_using [hS]) (sbpW_m hF (σ := σ) hr)
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : ∀ i < n, (coeffAt _ (lpa (vlay p STK _) pW1) i).toNat ≤ w1Max p := w1_bound hF w₂
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w1_bound hF w₁, w₂'⟩

/-! ## Copies from the rows of a matrix key -/

omit hP hF hS hr in
/-- The offsets of polynomials, and their numbers of words, are encodable. -/
theorem enc1024 : ∀ r < 96, encodable (BitVec.ofNat 32 (1024 * r)) = true := by decide

omit hP hF hS hr in
theorem encW : ∀ l < 8, encodable (BitVec.ofNat 32 (1024 * l / 4)) = true := by decide

omit hP hF hS hr in
/-- Two runs of a copy from the rows leak the same when they agree on `r7` and `r8`. -/
theorem copyKey_tr {so dO n : Nat} (hse : encodable (BitVec.ofNat 32 so) = true)
    (hde : encodable (BitVec.ofNat 32 dO) = true) (hne : encodable (BitVec.ofNat 32 (n / 4)) = true)
    {Q : State → State → Prop} (hQ : ∀ x y, Q x y → x.gpr .r8 = y.gpr .r8 ∧ x.gpr .r7 = y.gpr .r7) :
    RelCT isa Q (copyKey so dO n) fun _ _ => True := by
  unfold copyKey
  have hw : ∀ s : State, WP isa (.block [Impl.MlKem.Arm.ptrTo .r0 .r8 so, Impl.MlKem.Arm.ptrTo .r1 .r7 dO, .mov .r2 (.imm (BitVec.ofNat 32 (n / 4)))])
      s fun s' => s'.gpr .r0 = s.gpr .r8 + BitVec.ofNat 32 so ∧ s'.gpr .r1 = s.gpr .r7 + BitVec.ofNat 32 dO ∧
        s'.gpr .r2 = BitVec.ofNat 32 (n / 4) := fun s =>
    WP.mono (copy_setup (by decide) (by decide) hse hde hne) fun _ h => h.2
  refine RelCT.seq (R := fun (x y : State) => ∀ r ∈ [Reg.r0, .r1, .r2], x.gpr r = y.gpr r)
    (RelCT.mono (RelCT.wpDep (relct_noMem rfl) fun x y _ => ⟨hw x, hw y⟩) (fun _ _ h => h) ?_)
    (taint_prog [.r0, .r1, .r2] (fun _ _ h => h) (by native_taint_decide))
  rintro _ _ ⟨-, x, y, hq, ⟨a0, a1, a2⟩, ⟨c0, c1, c2⟩⟩ r hr
  obtain ⟨e8, e7⟩ := hQ x y hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [a0, c0, e8]
  · rw [a1, c1, e7]
  · rw [a2, c2]

omit hP hF hS hr in
/-- A copy of `n` bytes at `so` in the rows to `dO` in `scratch`. -/
theorem copyKey_ok {σ s : State} (hp : VPre p STK σ) (hne : stackArg σ 0 ≠ 0) (vc : VC p STK σ s) {so dO n : Nat}
    (hse : encodable (BitVec.ofNat 32 so) = true) (hde : encodable (BitVec.ofNat 32 dO) = true)
    (hn : encodable (BitVec.ofNat 32 (n / 4)) = true) (h0 : 0 < n) (h4 : n % 4 = 0) (hso : so + n ≤ rowB p)
    (pd : PtrIn (vlay p STK σ) (sc dO) n) :
    WP isa (copyKey so dO n) s fun s' => Kept ((vlay p STK σ).RL [tri (sc dO) n]) s s' ∧
      bytesAt s'.mem ((vlay p STK σ).A 0 dO) n = bytesAt σ.mem (State.addr (stackArg σ 0) + BitVec.ofNat 64 so) n := by
  have hs := vc.site
  obtain ⟨-, -, cf, -⟩ := hp.cache hne
  obtain ⟨c0, -, cl, cb⟩ := vc.ck hne
  obtain ⟨eb, fb⟩ := hs.addr pd.2 h0
  have hc0 : 0 < (stackArg σ 0).toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
  have e8 : s.gpr .r8 = stackArg σ 0 := vc.r8
  have esrc : State.addr (stackArg σ 0 + BitVec.ofNat 32 so) =
      State.addr (stackArg σ 0) + BitVec.ofNat 64 so := addr_add (by omega_using [hso, h0, cf])
  have hsub : Region.Sub ⟨State.addr (stackArg σ 0) + BitVec.ofNat 64 so, n⟩ (cacheRV p σ) := Offset.sub_base _ hso
  refine WP.seq (WP.mono (copy_setup (sb := .r8) (db := .r7) (so := so) (dO := dO) (len := n / 4)
    (by decide) (by decide) hse hde hn) fun s₁ ⟨o₁, g0, g1, g2⟩ => ?_)
  rw [e8] at g0
  rw [hs.r7] at g1
  have hdj : Region.Disjoint ⟨State.addr (stackArg σ 0 + BitVec.ofNat 32 so), n⟩
      ⟨State.addr ((vlay p STK σ).ptr (ix (sc dO).1) + BitVec.ofNat 32 (sc dO).2), n⟩ := by
    rw [esrc, eb]
    exact (c0.sub_left hsub).sub_right (Lay.R_sub (L := vlay p STK σ) (i := 0) (inB_bounds pd.2).2.2)
  refine WP.mono (Sign.copyW_loopB (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := so) (by omega_using [hso, h0, cf]),
        Nat.mod_eq_of_lt (by omega_using [hso, h0, cf])]
      omega_using [hso, cf]) fb (by omega_using [hso, cf, h0, hc0]) h0 h4 hdj
    (by
      rw [o₁.rd, o₁.wr, esrc]
      refine Covers.one ⟨cacheRV p σ, List.mem_append_left _ ?_, ?_⟩
      · rw [vc.rd, hp.rd]
        exact List.mem_append_right _ (by rw [cacheRdV, ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact List.mem_singleton_self _)
      · exact Offset.contains_base _ hso (by omega_using [hso, cf, h0]))
    (by rw [eb, o₁.wr]; exact hs.cwE pd (show ix (Reg.r7) ∈ vWb by decide)) g0 g1 g2) fun s' ⟨cs, rd, wr, sp, fr, hb⟩ => ?_
  rw [eb] at fr hb
  rw [esrc, o₁.mem] at hb
  refine ⟨(o₁.kept _).trans ⟨fun r hr _ => cs r hr, sp, rd, wr, fr⟩, hb.trans ?_⟩
  rw [← VG.Proof.MlKem.bytesAt_slice _ _ hso, ← VG.Proof.MlKem.bytesAt_slice _ _ hso, cb]

omit hP hF hS in
/-- Row `r` of a matrix key's rows, and what is in them. -/
theorem row_le {i : Nat} (hi : i < p.ℓ + 1) : 1024 * ((p.ℓ + 1) * r + i) + 1024 ≤ rowB p := by
  have h : (p.ℓ + 1) * (r + 1) ≤ (p.ℓ + 1) * p.k := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p.ℓ + 1) p.k] at h
  unfold rowB
  omega_using [h, hi]

omit hP hF hS hr in
theorem rowB_le (hF : VFacts p) : rowB p ≤ 65536 := by
  have := hF.k; have := hF.kl
  unfold rowB
  rw [Nat.mul_add, Nat.mul_one]
  omega

omit hP hS in
/-- The copy of the polynomial of row `r` to `T`. -/
theorem copyT_ok {σ s : State} (hp : VPre p STK σ) (hne : stackArg σ 0 ≠ 0)
    (hI : RowI p STK r (fun σ A' _ _ => PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ)) σ s) :
    WP isa (copyKey (1024 * ((p.ℓ + 1) * r)) (oP 16) 1024) s (RowI p STK r (F2 p STK r fun σ => t1Hat (pkOf p σ) r) σ) := by
  have hk := hF.k; have hl := hF.l
  obtain ⟨A', cc, h, R, hk5, hw⟩ := hI
  have hle := row_le (p := p) hr (i := 0) (by omega_using [])
  have hB := rowB_le hF
  obtain ⟨-, -, -, hrows⟩ := hp.cache hne
  obtain ⟨A, -, hM⟩ := VG.Proof.MlDsa.MatrixKey.rows_of hrows
  refine WP.mono (copyKey_ok hp hne hk5.vc (enc1024 _ (by omega_using [hle, hB])) (by decide) (by decide) (by decide)
    (by decide) (by omega_using [hle]) ⟨rfl, by vsep hF⟩) fun s' ⟨k', hb⟩ => ?_
  refine ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)),
    polyIs_keepW hk5.vc.site.ok k'.frame (by vsep hF) (by decide) rfl hw, ?_⟩
  have := (hM r hr).1
  dsimp only at this
  rw [VG.Proof.MlDsa.MatrixKey.public_poly _ _ hr] at this
  exact VG.Proof.MlDsa.PreparedKey.polyIs_of_copy hb this

omit hP hF hS hr in
theorem cmp8_ok (s : State) :
    WP isa (.block [.cmp .r8 (.imm 0)]) s (· = subFlags s (s.gpr .r8) 0) := by
  have he : encodable 0 = true := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, he, ↓reduceIte,
    Option.map_some, Option.some.injEq, exists_eq_left']

omit hP hF hS hr in
theorem eval_cmp8 (s : State) : isa.eval .ne (subFlags s (s.gpr .r8) 0) = some (decide (s.gpr .r8 ≠ 0)) := by
  show some (!(s.gpr .r8 - 0 == 0)) = _
  rw [show s.gpr .r8 - 0 = s.gpr .r8 from by simp]
  by_cases h : s.gpr .r8 = 0
  · simp [h]
  · rw [beq_eq_false_iff_ne.mpr h]; simp only [Bool.not_false, Option.some.injEq]; exact (decide_eq_true h).symm

omit hP hF hS hr in
/-- A branch on `r8` (`cache`), a function of the public data. -/
theorem ifR8_piece {I J : State → State → Prop} {c e : Prog isa}
    (hv : ∀ σ s, VPre p STK σ → I σ s → s.gpr .r8 = stackArg σ 0)
    (hI : ∀ σ s (a b : BitVec 32), I σ s → I σ (subFlags s a b))
    (hc : VPiece p STK (fun σ s => I σ s ∧ stackArg σ 0 ≠ 0) J c)
    (he : VPiece p STK (fun σ s => I σ s ∧ stackArg σ 0 = 0) J e) :
    VPiece p STK I J (ifRows c e) := by
  refine ⟨fun σ s hp hs => WP.seq (WP.mono (cmp8_ok s) fun s₁ e₁ => ?_), ?_⟩
  · subst e₁
    have h8 := hv σ s hp hs
    refine WP.ite _ (eval_cmp8 s) (fun hb => hc.ok σ _ hp ⟨hI σ s _ _ hs, ?_⟩) fun hb =>
      he.ok σ _ hp ⟨hI σ s _ _ hs, ?_⟩
    · rw [← h8]; exact of_decide_eq_true hb
    · rw [← h8]; simpa using hb
  · refine RelCT.seq (R := Rel2 (VPre p STK) (vPub p) fun σ s => ∃ s₀, I σ s₀ ∧ s = subFlags s₀ (s₀.gpr .r8) 0)
      ?_ (RelCT.ite ?_ ?_ ?_)
    · refine relInv (I' := fun σ s => ∃ s₀, I σ s₀ ∧ s = subFlags s₀ (s₀.gpr .r8) 0)
        (fun σ s _ hs => WP.mono (cmp8_ok s) fun s' e => ⟨s, hs, e⟩) ?_
      exact relct_noMem (by decide)
    · rintro _ _ ⟨σ₁, σ₂, p₁, p₂, pub, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      rw [eval_cmp8, eval_cmp8, hv _ _ p₁ hx, hv _ _ p₂ hy, pub.2.2.2.2.2.2.2.2]
    · refine RelCT.mono hc.tr (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, pub, ⟨x, hx, e₁⟩, ⟨y, hy, e₂⟩⟩, hb⟩ =>
        ⟨σ₁, σ₂, p₁, p₂, pub, ⟨e₁ ▸ hI _ _ _ _ hx, ?_⟩, ⟨e₂ ▸ hI _ _ _ _ hy, ?_⟩⟩) fun _ _ h => h
      · subst e₁; rw [eval_cmp8] at hb
        rw [← hv _ _ p₁ hx]; simpa using hb
      · subst e₁ e₂; rw [eval_cmp8] at hb
        rw [← pub.2.2.2.2.2.2.2.2, ← hv _ _ p₁ hx]; simpa using hb
    · refine RelCT.mono he.tr (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, pub, ⟨x, hx, e₁⟩, ⟨y, hy, e₂⟩⟩, hb⟩ =>
        ⟨σ₁, σ₂, p₁, p₂, pub, ⟨e₁ ▸ hI _ _ _ _ hx, ?_⟩, ⟨e₂ ▸ hI _ _ _ _ hy, ?_⟩⟩) fun _ _ h => h
      · subst e₁; rw [eval_cmp8] at hb
        rw [← hv _ _ p₁ hx]; simpa using hb
      · subst e₁ e₂; rw [eval_cmp8] at hb
        rw [← pub.2.2.2.2.2.2.2.2, ← hv _ _ p₁ hx]; simpa using hb

omit hP hF hS hr in
theorem KC5.flags {σ s : State} {A' cc h R nz nc nr na} (hk5 : KC5 p STK σ A' cc h R nz nc nr na s) (a b : BitVec 32) :
    KC5 p STK σ A' cc h R nz nc nr na (subFlags s a b) :=
  ⟨⟨hk5.vc.congr (fun _ _ => rfl) rfl rfl rfl rfl, hk5.hh, hk5.hint, hk5.rho, hk5.a, hk5.z, hk5.c, hk5.rows⟩,
    hk5.r11, hk5.gd⟩

omit hP hF hS hr in
theorem rowI_flags {f : State → (Nat → Nat → Spec.MlDsa.Poly) → Spec.MlDsa.Poly → List (Vector Bool n) → State → Prop}
    (hf : ∀ σ A' cc h s (a b : BitVec 32), f σ A' cc h s → f σ A' cc h (subFlags s a b))
    {σ s : State} (a b : BitVec 32) (h : RowI p STK r f σ s) : RowI p STK r f σ (subFlags s a b) := by
  obtain ⟨A', cc, hh, R, hk5, hw⟩ := h
  exact ⟨A', cc, hh, R, hk5.flags a b, hf _ _ _ _ _ a b hw⟩

theorem keyRow_piece :
    VPiece p STK (RowI p STK r fun σ A' _ _ => PIs p STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ))
      (RowI p STK r (F2 p STK r fun σ => t1Hat (pkOf p σ) r)) (keyRow P p r) := by
  unfold keyRow
  refine ifR8_piece (fun σ s _ ⟨_, _, _, _, hk5, _⟩ => hk5.vc.r8)
    (fun σ s a b h => rowI_flags (fun _ _ _ _ _ _ _ h => h) a b h) ⟨fun σ s hp ⟨h, hne⟩ => copyT_ok hF hr hp hne h, ?_⟩
    (Piece.mono ((t1_piece hP hF hS hr).seq (nttT_piece hP hF hS hr)) (fun _ _ _ h => h.1) fun _ _ _ h => h)
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨σ₁, σ₂, _, _, pub, ⟨⟨_, _, _, _, h₁, _⟩, _⟩, ⟨⟨_, _, _, _, h₂, _⟩, _⟩⟩ e₁ e₂
  have hle := row_le (p := p) hr (i := 0) (by omega_using [])
  have hB := rowB_le hF
  refine copyKey_tr (Q := fun a b => a = s₁ ∧ b = s₂) (enc1024 _ (by omega_using [hle, hB])) (by decide) (by decide) (fun a b ⟨ea, eb⟩ => ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  subst ea eb
  exact ⟨by rw [h₁.vc.r8, h₂.vc.r8, pub.2.2.2.2.2.2.2.2], by rw [h₁.vc.site.r7, h₂.vc.site.r7, vlay_pub pub]⟩

/-! ## A row of `Â` -/

omit hP hF hS hr in
theorem rowA_le (hr : r < p.k) (hl : 0 < p.ℓ) : 1024 * ((p.ℓ + 1) * r + 1) + 1024 * p.ℓ ≤ rowB p := by
  have := row_le (p := p) hr (i := p.ℓ) (by omega_using [])
  omega_using [this, hl]

omit hP hS in
theorem encA : encodable (BitVec.ofNat 32 (1024 * ((p.ℓ + 1) * r + 1))) = true ∧
    encodable (BitVec.ofNat 32 (1024 * p.ℓ / 4)) = true := by
  have hl := hF.l; have hk := hF.k
  have hle := rowA_le hr (by omega_using [hl])
  have hB := rowB_le hF
  exact ⟨enc1024 _ (by omega_using [hle, hB, hl]), encW _ (by omega_using [hl])⟩

omit hP hS in
/-- The row `r` copied from a matrix key is that of `Â`. -/
theorem restoreA_ok {σ s : State} (hp : VPre p STK σ) (hne : stackArg σ 0 ≠ 0) (h : KX p STK p.ℓ true r σ s) :
    WP isa (restoreA p r) s (KA p STK p.ℓ true r p.ℓ σ) := by
  obtain ⟨A', cc, hh, R, h⟩ := h
  have hk := hF.k; have hl := hF.l
  obtain ⟨e1, e3⟩ := encA hF hr
  obtain ⟨-, -, -, hrows⟩ := hp.cache hne
  obtain ⟨A, hA, hM⟩ := VG.Proof.MlDsa.MatrixKey.rows_of hrows
  refine WP.mono (copyKey_ok hp hne h.vc e1 (by decide) e3 (by omega_using [hl]) (by omega_using [])
    (rowA_le hr (by omega_using [hl])) ⟨rfl, by vsep hF⟩) fun s' ⟨k', hb⟩ => ?_
  have h' := h.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _))
  refine ⟨setR A' A r, cc, hh, R,
    h'.toKM.entries (nb := p.ℓ) (fun r' hr' s' => setR_ne (Nat.ne_of_lt hr')) (fun j hj => ?_), h'.r11, ?_⟩
  · rw [setR_eq]
    have q := VG.Proof.MlDsa.Prepare.polyIs_copy hb (o := 1024 * j) (by omega_using [hj]) (f := A r j) (by
      have := (hM r hr).2 j hj
      rw [add_ofNat_add]
      rwa [Nat.mul_add 1024 _ j] at this)
    rw [Lay.A, add_ofNat_add] at q
    rw [aA, Lay.A]
    rwa [show oP 20 + 1024 * j = oP (20 + j) by simp only [oP]; omega_using []] at q
  · obtain ⟨q, hq, hok, hbad⟩ := h.gd
    refine ⟨q, hq, fun hq' => ⟨fun r' s' hs' hd => ?_, (hok hq').2⟩, fun hq' => (hbad hq').imp_left
      fun ⟨r', s', hs', hd, hn⟩ => ⟨r', s', hs', by omega, hn⟩⟩
    rcases (by omega : r' < r ∨ r' = r) with hd | rfl
    · rw [setR_ne (Nat.ne_of_lt hd)]; exact (hok hq').1 r' s' hs' (.inl hd)
    · rw [setR_eq]
      have := hA r' hr s' hs'
      rw [VG.Proof.MlDsa.MatrixKey.rho_public] at this
      exact ⟨_, this⟩

omit hP hS in
theorem restoreA_piece :
    VPiece p STK (fun σ s => KX p STK p.ℓ true r σ s ∧ stackArg σ 0 ≠ 0) (KA p STK p.ℓ true r p.ℓ) (restoreA p r) := by
  obtain ⟨e1, e3⟩ := encA hF hr
  refine ⟨fun σ s hp ⟨h, hne⟩ => restoreA_ok hF hr hp hne h, ?_⟩
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨σ₁, σ₂, _, _, pub, ⟨⟨_, _, _, _, h₁⟩, _⟩, ⟨⟨_, _, _, _, h₂⟩, _⟩⟩ x₁ x₂
  refine copyKey_tr (Q := fun a b => a = s₁ ∧ b = s₂) e1 (by decide) e3 (fun a b ⟨ea, eb⟩ => ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ x₁ x₂
  subst ea eb
  exact ⟨by rw [h₁.vc.r8, h₂.vc.r8, pub.2.2.2.2.2.2.2.2], by rw [h₁.vc.site.r7, h₂.vc.site.r7, vlay_pub pub]⟩

theorem aRow_piece : VPiece p STK (KX p STK p.ℓ true r) (KA p STK p.ℓ true r p.ℓ) (aRow P p r) := by
  unfold aRow
  refine ifR8_piece (fun σ s _ ⟨_, _, _, _, hk5⟩ => hk5.vc.r8)
    (fun σ s a b ⟨A', cc, h, R, hk5⟩ => ⟨A', cc, h, R, hk5.flags a b⟩) (restoreA_piece hF hr)
    (Piece.mono (Piece.seqR (I := fun c σ s => KA p STK p.ℓ true r c σ s) p.ℓ 0
      fun c _ hc => aOne_piece hP hF hS hr (by omega_using [hc])) (fun _ _ _ h => h.1) fun σ s _ h => ?_)
  rwa [Nat.zero_add] at h

theorem row_piece : VPiece p STK (KX p STK p.ℓ true r) (KX p STK p.ℓ true (r + 1)) (row P p r) :=
  (aRow_piece hP hF hS hr).seq <| (dot_piece hP hF hS hr).seq ((keyRow_piece hP hF hS hr).seq
    ((mulT_piece hP hF hS hr).seq ((subW_piece hP hF hS hr).seq ((invW_piece hP hF hS hr).seq
      ((uh_piece hP hF hS hr).seq (sbpW_piece hP hF hS hr))))))

end

end VG.Proof.MlDsa.Arm.Verify
