module

public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Hint
import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Piece
import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Control
import VerifiedGarbage.Proof.Sha256.Stream
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.NativeTaint
meta import VerifiedGarbage.Proof.Framework.Arm.RelCT
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Call
meta import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Piece
meta import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Samp
meta import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Control
meta import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Hint
meta import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
meta import VerifiedGarbage.Proof.MlDsa.Verify.Norm
meta import VerifiedGarbage.Proof.MlKem.Arm.Loops
meta import VerifiedGarbage.Proof.MlKem.Arm.NttInv
meta import VerifiedGarbage.Proof.MlKem.Arm.RowSum
meta import VerifiedGarbage.Proof.MlKem.Arm.SampleCT
meta import VerifiedGarbage.Proof.Sha256.Stream
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Sha3.Arm.Stream.Absorb
meta import VerifiedGarbage.Proof.Sha3.Arm.Stream.Pad
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-! ### `MlDsa.Arm.Verify.Z`, which only this module used -/

section

/-!
# ML-DSA verification on 32-bit ARM: `z`

Once the hint is well formed: each `z[i]`, unpacked from the signature to
polynomial `8 + i`, and its norm checked, with `r11` 1 exactly when every
`‖z[i]‖∞` so far is less than `γ₁ - β` (`V2`, `zOne_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Verify

open VG VG.Arm VG.Arm.RegUpd VG.Proof.MlKem.Arm
open VG.Proof.MlDsa.Arm.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv Callee BuOk bu_okS
  bu_tr nl_ok nl_tr polyIs_keepW keepD)
open VG.Impl.MlDsa.Arm.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlDsa.Arm.KeyGen (and11)
open VG.Spec.MlDsa (Params toRq normRq)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-- `‖z[i]‖∞ < γ₁ - β` for every `i < j`. -/
abbrev zOk (p : Params) (σ : State) (j : Nat) : Bool :=
  decide (∀ i < j, normRq [toRq (vZ p (sgOf p σ) i)] < p.γ₁ - p.β)

/-- A hint kept by a part that writes apart from it. -/
theorem hintIs_keepW {L : Lay} {Wb : List Nat} (hL : OkW L Wb) {W : List (Nat × Nat × Nat)} {m m' : Mem}
    (hf : Frame (L.RL W) m m') {i o k : Nat} (h : sepAll L.sizes (i, o, 1024 * k) W = true) (hw : i ∈ Wb)
    (hk : 1024 * k ≤ 2 ^ 64) {hh : List (Vector Bool Spec.MlDsa.n)} (hi : HintIs m (L.A i o) k hh) :
    HintIs m' (L.A i o) k hh :=
  Proof.MlDsa.Verify.hintIs_frame hf hk (keepD hL h hw) hi

/-- After the hint and the first `j` of `z`. -/
structure V2 (p : Params) (kf : KeyForm) (STK : Nat) (j : Nat) (σ s : State) : Prop where
  vc : VC p kf STK σ s
  hint : ∃ h, hintOf p σ = some h ∧ HintIs s.mem ((vlay p kf STK σ).A 0 (oP 0)) p.k h
  z : ∀ i < j, PolyIs s.mem ((vlay p kf STK σ).A 0 (oP (8 + i))) (toRq (vZ p (sgOf p σ) i))
  r11 : s.gpr .r11 = flag (zOk p σ j)

theorem V2.keep {p : Params} (hF : VFacts p kf) {STK j : Nat} {σ s s' : State} (h : V2 p kf STK j σ s)
    {W : List (Nat × Nat × Nat)} (hk : Kept ((vlay p kf STK σ).RL W) s s') (hc : vcChk p kf STK W = true)
    (hh : sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true)
    (hz : ∀ i < j, sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true)
    (h11 : s'.gpr .r11 = s.gpr .r11) : V2 p kf STK j σ s' := by
  have hL := h.vc.site.ok
  obtain ⟨hh', e, hi⟩ := h.hint
  exact ⟨h.vc.keep hk hc, ⟨hh', e, hintIs_keepW hL hk.frame hh (by decide) (by have := hF.k; omega_arith) hi⟩,
    fun i hi' => polyIs_keepW hL hk.frame (hz i hi') (by decide) rfl (h.z i hi'), by rw [h11]; exact h.r11⟩

theorem flag_and (a b : Bool) : flag a &&& flag b = flag (a && b) := by
  cases a <;> cases b <;> decide

theorem zOk_succ (p : Params) (σ : State) (j : Nat) :
    zOk p σ (j + 1) = (zOk p σ j && decide (normRq [toRq (vZ p (sgOf p σ) j)] < p.γ₁ - p.β)) := by
  simp only [zOk]
  rw [← Bool.decide_and]
  refine decide_eq_decide.mpr (Iff.intro (fun h => ⟨fun i hi => h i (by omega_arith), h j (by omega_arith)⟩) fun h i hi => ?_)
  rcases (by omega_arith : i < j ∨ i = j) with hi | rfl
  exacts [h.1 i hi, h.2]

/-! ## One `z[i]` -/

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S + 8 ≤ STK)
include hP hF hS

omit hP hS in
theorem bu_m {σ : State} {j : Nat} (hj : j < p.ℓ) :
    BuOk (vlay p kf STK σ) vWb (.r6, p.ctildeLen + lenZ p * j) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ j) := by
  have hl := hF.l
  obtain ⟨hb, hlz, hg⟩ := hF.bu
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, ?_, hb, hlz, ?_⟩
  · rcases hF.lz with e | e <;> vsep hF [hF.sig, hF.hint, e]
  · rcases hF.lz with e | e <;> vsep hF [hF.sig, hF.hint, e]
  · rcases hF.lz with e | e <;> rw [e] <;> omega_arith

/-- After `z[j]` is unpacked. -/
abbrev Z1 (p : Params) (kf : KeyForm) (STK j : Nat) (σ s : State) : Prop :=
  V2 p kf STK j σ s ∧ PolyIs s.mem ((vlay p kf STK σ).A 0 (oP (8 + j))) (toRq (vZ p (sgOf p σ) j))

theorem bu_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p kf STK (V2 p kf STK j) (Z1 p kf STK j)
      (bitUnpackAt P (.r6, p.ctildeLen + lenZ p * j) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ j)) := by
  have hl := hF.l
  refine ⟨fun σ s _ h => ?_, ?_⟩
  · unfold bitUnpackAt
    refine bu_okS hP.bitUnpack h.vc.site (by omega_arith) (bu_m hF hj) fun s' k' hz => ⟨h.keep hF k' ?_ ?_ ?_
      (k'.cs .r11 (by decide) (by decide)), ?_⟩
    · rcases hF.lz with e | e <;> vsep hF [vcChk, hF.sig, hF.hint, e]
    · vsep hF
    · intro i hi; vsep hF
    · have e : bytesAt s.mem (lpa (vlay p kf STK σ) (.r6, p.ctildeLen + lenZ p * j)) (lenZ p) =
          ((sgOf p σ).drop (p.ctildeLen + lenZ p * j)).take (lenZ p) :=
        sig_slice h.vc (by rw [hF.sig, hF.hint]; rcases hF.lz with e | e <;> rw [e] <;> omega_arith)
      rw [e] at hz
      exact hz
  · unfold bitUnpackAt
    exact rel_of (RelCT.exists_ fun σ => bu_tr hP.bitUnpack (by omega_arith) (bu_m hF hj) fun x y h => h)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩

/-- After the norm of `z[j]`. -/
abbrev Z2 (p : Params) (kf : KeyForm) (STK j : Nat) (σ s : State) : Prop :=
  Z1 p kf STK j σ s ∧ s.gpr .r0 = flag (decide (normRq [toRq (vZ p (sgOf p σ) j)] < p.γ₁ - p.β))

theorem nl_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p kf STK (Z1 p kf STK j) (Z2 p kf STK j) (normLtAt P (pZ j) (p.γ₁ - p.β)) := by
  have hl := hF.l
  refine ⟨fun σ s _ h => ?_, ?_⟩
  · unfold normLtAt
    have hr0 : Reduced s.mem (lpa (vlay p kf STK σ) (pZ j)) := h.2.1
    have pf : PtrIn (vlay p kf STK σ) (pZ j) 1024 := ⟨rfl, by vsep hF⟩
    have hb : p.γ₁ - p.β < 2 ^ 32 := hF.nb.1
    refine nl_ok hP.normLt h.1.vc.site (by omega_arith) (bd := p.γ₁ - p.β) pf hb hr0 fun s' k' hr => ⟨⟨h.1.keep hF k'
      (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF) (k'.cs .r11 (by decide) (by decide)),
      polyIs_keepW h.1.vc.site.ok k'.frame (by vsep hF) (by decide) rfl h.2⟩, ?_⟩
    rw [hr, show polyAt s.mem (lpa (vlay p kf STK σ) (pZ j)) = _ from h.2.2, flag]
    simp only [decide_eq_true_eq]
  · unfold normLtAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) (pZ j)) ∧ Reduced y.mem (lpa (vlay p kf STK σ) (pZ j)))
      (RelCT.exists_ fun σ => nl_tr hP.normLt (by omega_arith) (bd := p.γ₁ - p.β)
        (⟨rfl, by vsep hF⟩ : PtrIn (vlay p kf STK σ) (pZ j) 1024) fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ?_
    have r₂ : Reduced _ (lpa (vlay p kf STK _) (pZ j)) := h₂.2.1
    rw [← vlay_pub pub] at r₂
    exact ⟨σ₁, vc_twoL pub h₁.1.vc h₂.1.vc, h₁.2.1, r₂⟩

omit hP hF hS in
theorem and11_piece {j : Nat} : VPiece p kf STK (Z2 p kf STK j) (V2 p kf STK (j + 1)) (.block and11) := by
  refine ⟨fun σ s _ h => ?_, vrel7 (fun _ _ h => h.1.1.vc) (by native_taint_decide)⟩
  apply WP.of_runBlock
  simp only [and11, runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some,
    Option.some.injEq, exists_eq_left']
  refine ⟨h.1.1.vc.r11 _, h.1.1.hint, fun i hi => ?_, ?_⟩
  · rcases (by omega_arith : i < j ∨ i = j) with hi | rfl
    exacts [h.1.1.z i hi, h.1.2]
  · rw [gpr_setReg_self, h.1.1.r11, h.2, flag_and, zOk_succ]

theorem zOne_piece {j : Nat} (hj : j < p.ℓ) : VPiece p kf STK (V2 p kf STK j) (V2 p kf STK (j + 1)) (zOne P p j) :=
  (bu_piece hP hF hS hj).seq ((nl_piece hP hF hS hj).seq and11_piece)

end

end VG.Proof.MlDsa.Arm.Verify

end

end

/-!
# ML-DSA verification on 32-bit ARM: the seed of `Â`

Once the hint is well formed and `z` small (`VB`): `ρ` to the seed (`rho_ok`),
and two runs of the sampling of an `Â[r, s]` to polynomial `20 + s`, its
result ANDed into `r11` and the polynomial masked with it (`aOne_two`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Verify

open VG VG.Arm VG.Arm.RegUpd VG.Proof.MlKem.Arm
open VG.Proof.MlDsa.Arm.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv Callee RnOk rn_ok
  rn_tr polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD setB_ok copyS andMask_ok masked_poly seedA_eq
  taint7)
open VG.Impl.MlDsa.Arm.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlDsa.Arm.KeyGen (and11 mask setB seqR sampled)
open VG.Impl.MlKem.Arm (copy)
open VG.Spec.MlDsa (Params toRq normRq rejNTTPoly minBounds Outcome)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ vRho aSeed)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-! ## After the checks of the signature -/

/-- The hint well formed and `z` small, in memory. -/
structure VB (p : Params) (kf : KeyForm) (STK : Nat) (σ s : State) : Prop where
  vc : VC p kf STK σ s
  hint : ∃ h, hintOf p σ = some h ∧ HintIs s.mem ((vlay p kf STK σ).A 0 (oP 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs s.mem ((vlay p kf STK σ).A 0 (oP (8 + i))) (toRq (vZ p (sgOf p σ) i))
  zok : zOk p σ p.ℓ = true

theorem VB.keep {p : Params} (hF : VFacts p kf) {STK : Nat} {σ s s' : State} (h : VB p kf STK σ s)
    {W : List (Nat × Nat × Nat)} (hk : Kept ((vlay p kf STK σ).RL W) s s') (hc : vcChk p kf STK W = true)
    (hh : sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true)
    (hz : ∀ i < p.ℓ, sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true) :
    VB p kf STK σ s' := by
  have hL := h.vc.site.ok
  obtain ⟨hh', e, hi⟩ := h.hint
  exact ⟨h.vc.keep hk hc, ⟨hh', e, hintIs_keepW hL hk.frame hh (by decide) (by have := hF.k; omega_arith) hi⟩,
    fun i hi' => polyIs_keepW hL hk.frame (hz i hi') (by decide) rfl (h.z i hi'), h.zok⟩

theorem VB.r11 {p : Params} {STK : Nat} {σ s : State} (h : VB p kf STK σ s) (v : BitVec 32) :
    VB p kf STK σ (s.setReg .r11 v) :=
  ⟨h.vc.r11 v, h.hint, h.z, h.zok⟩

/-- The entry `(r', s')` comes before `(r, c)`. -/
abbrev Dn (r c r' s' : Nat) : Prop := r' < r ∨ (r' = r ∧ s' < c)

/-- The address of `Â[r, s]`, for the row `r` in use. -/
abbrev aA (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (s : Nat) : Addr := (vlay p kf STK σ).A 0 (oP (20 + s))

/-- After `ρ`. -/
structure VS (p : Params) (kf : KeyForm) (STK : Nat) (σ s : State) : Prop where
  vb : VB p kf STK σ s
  rho : bytesAt s.mem ((vlay p kf STK σ).A 0 oSB) 32 = vRho (pkOf p σ)
  r11 : s.gpr .r11 = 1

theorem flag_and01 (q : Bool) {r : BitVec 32} (hr : r = 0 ∨ r = 1) : flag q &&& r = flag (q && decide (r = 1)) := by
  rcases hr with rfl | rfl <;> cases q <;> decide

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S + 8 ≤ STK)
include hP hF hS

/-! ## `ρ` to the seed -/

omit hP hS in
theorem rho_ok {σ s : State} (h : VB p kf STK σ s) (h11 : s.gpr .r11 = 1) :
    WP isa (copy .r4 0 .r7 oSB 32) s (VS p kf STK σ) := by
  obtain hk := hF.k; have hl := hF.l
  refine WP.mono (copyS h.vc.site (sb := .r4) (so := 0) (db := .r7) (dO := oSB) (len := 32) ⟨rfl, by vsep hF⟩
    ⟨rfl, by vsep hF⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by vsep hF))
    fun s' ⟨k', b'⟩ => ⟨h.keep hF k' (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF), ?_,
      by rw [k'.cs .r11 (by decide) (by decide), h11]⟩
  show bytesAt s'.mem (lpa (vlay p kf STK σ) (.r7, oSB)) 32 = _
  rw [b', show lpa (vlay p kf STK σ) (.r4, 0) = (vlay p kf STK σ).A 2 0 from rfl, pk_slice h.vc (by rw [hF.pk]; omega_arith),
    List.drop_zero]
  rfl

/-! ## One entry -/

omit hP hS in
theorem rn_m (he : kf = .encoded) {σ : State} {c : Nat} (hc : c < p.ℓ) :
    RnOk (vlay p kf STK σ) vWb (sc oSB) (pA c) (sc oSS) := by
  obtain hk := hF.k; have hl := hF.l
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide,
    show ix Reg.r7 ∈ vWb by decide, by vsep hF, by vsep hF, by vsep hF⟩

/-! ## Constant time -/

omit hP hF hS in
theorem vsetB2_taint : ∀ v < 8, ∀ w < 8, (VG.Arm.taint.check (Taint.ofRegs [.r7])
    (.block (setB (sc (oSB + 32)) v ++ setB (sc (oSB + 33)) w)) (.block [])).isSome = true := by decide +kernel

omit hP hF hS in
/-- The check is the same for every offset: its hint is computed once. -/
theorem vAndMask_taint : ∀ j < 128, (VG.Arm.taint.check (Taint.ofRegs [.r7]) (.seq (.block and11) (mask (sc (oP j))))
    (VG.Taint.hintOf VG.Arm.taint (Taint.ofRegs [.r7]) (.seq (.block and11) (mask (sc 0))))).isSome = true := by
  decide +kernel

theorem aOne_two (he : kf = .encoded) {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) (σ : State) :
    RelCT isa (fun x y => Two (vlay p kf STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p kf STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p kf STK σ).A 0 oSB) 32) (aOne P r c)
      fun _ _ => True := by
  obtain hk := hF.k; have hl := hF.l
  unfold aOne sampled
  let F := fun (x x' : State) => (∃ rs, Kept rs x x') ∧
    bytesAt x'.mem ((vlay p kf STK σ).A 0 oSB) 34 = bytesAt x.mem ((vlay p kf STK σ).A 0 oSB) 32 ++
      [BitVec.ofNat 8 c, BitVec.ofNat 8 r]
  obtain hF1 : ∀ x, Site (vlay p kf STK σ) vWb STK x →
      WP isa (.block (setB (sc (oSB + 32)) c ++ setB (sc (oSB + 33)) r)) x (F x) := fun x hs =>
    WP.block_append (WP.mono (setB_ok hs (q := sc (oSB + 32)) ⟨rfl, by vsep hF⟩ (by decide) (by decide) c)
      fun s₁ ⟨k₁, b₁⟩ => WP.mono (setB_ok (hs.kept k₁) (q := sc (oSB + 33)) ⟨rfl, by vsep hF⟩
        (by decide) (by decide) r) fun s₂ ⟨k₂, b₂⟩ => ⟨⟨_, (k₁.monoL (W' := [tri (sc (oSB + 32)) 1,
          tri (sc (oSB + 33)) 1]) (by simp)).trans (k₂.monoL (by simp))⟩, by
        have hL := hs.ok
        obtain b₁' := bytes_keepW hL k₂.frame (i := 0) (o := oSB + 32) (l := 1) (by vsep hF) (by decide) (by decide)
        obtain b₀ := (bytes_keepW hL k₂.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide)).trans
          (bytes_keepW hL k₁.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide))
        rw [show (34 : Nat) = 32 + 1 + 1 from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, b₀,
          add_ofNat_add, add_ofNat_add, List.append_assoc]
        refine congrArg _ ?_
        obtain e1 : bytesAt s₂.mem ((vlay p kf STK σ).A 0 (oSB + 32)) 1 = [BitVec.ofNat 8 c] := b₁'.trans b₁
        have e2 : bytesAt s₂.mem ((vlay p kf STK σ).A 0 (oSB + 32 + 1)) 1 = [BitVec.ofNat 8 r] := b₂
        rw [e1, e2]; rfl⟩)
  refine RelCT.seq ((RelCT.wpDep (M := isa) (P := fun x y => Two (vlay p kf STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p kf STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p kf STK σ).A 0 oSB) 32)
    (taint7 (fun _ _ h => h.1) (vsetB2_taint _ (by omega_arith) _ (by omega_arith))) (F := F)
    fun x y h => ⟨hF1 x h.1.1, hF1 y h.1.2.1⟩).mono (fun _ _ h => h)
      (Q' := fun (x y : State) => Two (vlay p kf STK σ) vWb STK x y ∧
        bytesAt x.mem ((vlay p kf STK σ).A 0 oSB) 34 = bytesAt y.mem ((vlay p kf STK σ).A 0 oSB) 34)
      fun x' y' ⟨_, x, y, ⟨T, e32⟩, ⟨⟨_, kx⟩, bx⟩, ⟨⟨_, ky⟩, by'⟩⟩ =>
        ⟨⟨T.1.kept kx, T.2.1.kept ky, by rw [kx.sp, ky.sp]; exact T.2.2⟩, by rw [bx, by', e32]⟩) ?_
  obtain ok := fun x (hs : Site (vlay p kf STK σ) vWb STK x) =>
    rn_ok hP.rejNtt hs (by omega_arith) (name := "vg_mldsa_rej_ntt_poly") (rn_m hF he (σ := σ) hc)
      (Q := fun x' => ∃ rs, Kept rs x x') fun _ k _ _ => ⟨_, k⟩
  refine RelCT.seq (VG.Proof.MlDsa.Arm.KeyGen.RelCT.two (fun _ _ h => h.1) (rn_tr hP.rejNtt (by omega_arith) (rn_m hF he hc)
      fun x y h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩) fun x hs => ok x hs) ?_
  exact taint7 (fun _ _ h => h) (vAndMask_taint _ (by omega_arith))

end

end VG.Proof.MlDsa.Arm.Verify

end

/-!
# ML-DSA verification on 32-bit ARM: after `c`, and the entries of `Â`

Once `c` is sampled, the rest of the function computes `w′₁` from it, and
from the rows of `Â`, one in memory at a time, whatever the samplers gave:
`cc` and `A'`, with `r11` as `R` (`KC5`); which writes keep it (`K5Chk`,
`k5chks`); the NTTs of `z` and `c`; and an entry of a row, sampled
(`aOne_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Verify

open VG VG.Arm VG.Arm.RegUpd VG.Proof.MlKem.Arm
open VG.Proof.MlDsa.Arm.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv Callee ip_ok ip_tr
  polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD rn_ok setB_ok andMask_ok masked_poly)
open VG.Impl.MlDsa.Arm.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlDsa.Arm.KeyGen (setB seqR sampled)
open VG.Spec.MlDsa (Params toRq ntt simpleBitPack)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ vRho zHat w1Row)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-- What the samplers of `c` and of the entries of `Â` before `(nr, na)` give,
with `R` their result: `A'` and `cc` those of the standard for some bounds if
`R` is 1, and a sampler failing within the least bounds if 0. -/
def Gd (p : Params) (σ : State) (nr na : Nat) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (R : BitVec 32) : Prop :=
  ∃ q : Bool, R = flag q ∧
    (q = true → (∀ r s', s' < p.ℓ → Dn nr na r s' → ∃ b : Nat,
      Spec.MlDsa.rejNTTPoly b (Proof.MlDsa.Verify.aSeed (pkOf p σ) r s') = some (A' r s')) ∧
      ∃ b : Nat, (Spec.MlDsa.sampleInBall p.τ b (Proof.MlDsa.Verify.vCt p (sgOf p σ))).map toRq = some cc) ∧
    (q = false → (∃ r s', s' < p.ℓ ∧ Dn nr na r s' ∧ Spec.MlDsa.rejNTTPoly Spec.MlDsa.minBounds.rejNTT
      (Proof.MlDsa.Verify.aSeed (pkOf p σ) r s') = none) ∨
      Spec.MlDsa.sampleInBall p.τ Spec.MlDsa.minBounds.ball (Proof.MlDsa.Verify.vCt p (sgOf p σ)) = none)

theorem Gd.next {p : Params} {σ : State} {r : Nat} {A' : Nat → Nat → Spec.MlDsa.Poly} {cc : Spec.MlDsa.Poly}
    {R : BitVec 32} (h : Gd p σ r p.ℓ A' cc R) : Gd p σ (r + 1) 0 A' cc R := by
  have e : ∀ r' s', s' < p.ℓ → (Dn (r + 1) 0 r' s' ↔ Dn r p.ℓ r' s') := fun r' s' hs => by
    simp only [Dn]; omega_arith
  obtain ⟨q, hq, hok, hbad⟩ := h
  exact ⟨q, hq, fun hq' => ⟨fun r' s' hs hd => (hok hq').1 r' s' hs ((e r' s' hs).mp hd), (hok hq').2⟩,
    fun hq' => (hbad hq').imp_left fun ⟨r', s', hs, hd, hn⟩ => ⟨r', s', hs, (e r' s' hs).mpr hd, hn⟩⟩

/-- The memory after `c`: `w′₁` from `A'` and `cc`, `nr` rows of it so far, and
the first `na` entries of the next row of `Â`. -/
structure KM (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool Spec.MlDsa.n)) (nz : Nat) (nc : Bool) (nr na : Nat) (s : State) : Prop where
  vc : VC p kf STK σ s
  hh : hintOf p σ = some h
  hint : HintIs s.mem ((vlay p kf STK σ).A 0 (oP 0)) p.k h
  rho : bytesAt s.mem ((vlay p kf STK σ).A 0 oSB) 32 = vRho (pkOf p σ)
  a : kf = .encoded → ∀ s' < na, PolyIs s.mem (aA p kf STK σ s') (A' nr s')
  z : ∀ i < p.ℓ, PolyIs s.mem ((vlay p kf STK σ).A 0 (oP (8 + i)))
    (if i < nz then zHat p (sgOf p σ) i else toRq (vZ p (sgOf p σ) i))
  c : PolyIs s.mem ((vlay p kf STK σ).A 0 (oP 15)) (if nc then ntt cc else cc)
  rows : ∀ r < nr, bytesAt s.mem ((vlay p kf STK σ).A 0 (oB + w1Len p * r)) (w1Len p) =
    simpleBitPack (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r) (w1Max p)

/-- `KM`, with the samplers' result so far, `R`, in `r11`. -/
structure KC5 (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool Spec.MlDsa.n)) (R : BitVec 32) (nz : Nat) (nc : Bool) (nr na : Nat) (s : State) : Prop
    extends KM p kf STK σ A' cc h nz nc nr na s where
  r11 : s.gpr .r11 = R
  gd : Gd p σ nr na A' cc R

/-- A part that writes `W` keeps what `KC5` says of the polynomials it does not write. -/
structure K5Chk (p : Params) (kf : KeyForm) (STK : Nat) (nr na : Nat) (W : List (Nat × Nat × Nat)) : Prop where
  vc : vcChk p kf STK W = true
  hint : sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true
  rho : sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oSB, 32) W = true
  a : kf = .encoded → ∀ s' < na, sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP (20 + s'), 1024) W = true
  z : ∀ i < p.ℓ, sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true
  c : sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP 15, 1024) W = true
  rows : ∀ r < nr, sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oB + w1Len p * r, w1Len p) W = true

/-- Proves a `K5Chk`, in each case of `w1Len`. -/
tactic_template "k5chk " hF:term:max : tactic => `(tactic| (
      rcases ($hF).w1l with hw1 | ⟨hw1, _⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> vsep $hF [vcChk, hw1]))

theorem sepAll_append {sz : List Nat} {a : Nat × Nat × Nat} {W₁ W₂ : List (Nat × Nat × Nat)}
    (h₁ : sepAll sz a W₁ = true) (h₂ : sepAll sz a W₂ = true) : sepAll sz a (W₁ ++ W₂) = true := by
  simp only [sepAll, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁, h₂⟩

theorem vcChk_append {p : Params} {STK : Nat} {W₁ W₂ : List (Nat × Nat × Nat)} (h₁ : vcChk p kf STK W₁ = true)
    (h₂ : vcChk p kf STK W₂ = true) : vcChk p kf STK (W₁ ++ W₂) = true := by
  simp only [vcChk, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨sepAll_append h₁.1.1.1.1 h₂.1.1.1.1, h₁.1.1.1.2, h₂.1.1.1.2⟩, sepAll_append h₁.1.1.2 h₂.1.1.2⟩,
    sepAll_append h₁.1.2 h₂.1.2⟩, sepAll_append h₁.2 h₂.2⟩

/-- The checks of two parts of writes, for both. -/
theorem K5Chk.append {p : Params} {STK nr na : Nat} {W₁ W₂ : List (Nat × Nat × Nat)} (h₁ : K5Chk p kf STK nr na W₁)
    (h₂ : K5Chk p kf STK nr na W₂) : K5Chk p kf STK nr na (W₁ ++ W₂) :=
  ⟨vcChk_append h₁.vc h₂.vc, sepAll_append h₁.hint h₂.hint,
    sepAll_append h₁.rho h₂.rho,
    fun he s hs => sepAll_append (h₁.a he s hs) (h₂.a he s hs), fun i hi => sepAll_append (h₁.z i hi) (h₂.z i hi),
    sepAll_append h₁.c h₂.c, fun r hr => sepAll_append (h₁.rows r hr) (h₂.rows r hr)⟩

/-! `K5Chk` of the writes of a part, from those of each region, each proved once for
any region (`k5chk` on a literal list of writes costs seconds). -/

theorem K5Chk.nil {p : Params} (_ : VFacts p kf) {STK nr na : Nat} (_ : nr ≤ p.k) (_ : na ≤ p.ℓ) : K5Chk p kf STK nr na [] :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem K5Chk.stk {p : Params} (hF : VFacts p kf) {STK nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ) : K5Chk p kf STK nr na [(1, 0, STK)] := by
  k5chk hF

/-- A write to `scratch` apart from what `KC5` holds: within the first `oP 19` bytes, or, where the
rows of `Â` are sampled, before its entries or to those after the first `na`. -/
theorem K5Chk.c0 {p : Params} (hF : VFacts p kf) {STK nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ) {o n : Nat}
    (h1 : o + n ≤ 840 ∨ oSB + 32 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o) (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o)
    (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 19 ∨ kf = .encoded ∧
      (o + n ≤ oP 20 ∨ oP (20 + na) ≤ o ∧ o + n ≤ oP (20 + p.ℓ))) : K5Chk p kf STK nr na [(0, o, n)] := by
  simp only [oB, oP, oSB] at h1 h2 h3 h4 h5
  rcases h5 with h5 | ⟨he, h5⟩ <;>
  rcases hF.w1l with hw1 | ⟨hw1, _⟩ <;> rw [hw1] at h2 <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> vsep hF [vcChk, hw1]

theorem K5Chk.cons_w {p : Params} (hF : VFacts p kf) {STK nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ) {o n : Nat}
    {W : List (Nat × Nat × Nat)}
    (h1 : o + n ≤ 840 ∨ oSB + 32 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 19 ∨ kf = .encoded ∧
      (o + n ≤ oP 20 ∨ oP (20 + na) ≤ o ∧ o + n ≤ oP (20 + p.ℓ))) (h : K5Chk p kf STK nr na W) :
    K5Chk p kf STK nr na ((0, o, n) :: W) := by
  have : w1Len p * nr ≤ 1024 := by
    have := Nat.mul_le_mul_left (w1Len p) hnr; rw [Nat.mul_comm (w1Len p) p.k] at this; have := hF.w1.1; omega
  exact (K5Chk.c0 hF hnr hna h1 (by omega_using [h2, this]) h3 h4 h5).append (W₁ := [_]) h

theorem K5Chk.cons_c0 {p : Params} (hF : VFacts p kf) {STK nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ) {o n : Nat}
    {W : List (Nat × Nat × Nat)}
    (h1 : o + n ≤ 840 ∨ oSB + 32 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 19) (h : K5Chk p kf STK nr na W) :
    K5Chk p kf STK nr na ((0, o, n) :: W) :=
  K5Chk.cons_w hF hnr hna h1 h2 h3 h4 (.inl h5) h

/-- `K5Chk.cons_c0` where the rows of `Â` are sampled. -/
theorem K5Chk.cons_s {p : Params} (hF : VFacts p kf) {STK nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ)
    (he : kf = .encoded) {o n : Nat} {W : List (Nat × Nat × Nat)}
    (h1 : o + n ≤ 840 ∨ oSB + 32 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o)
    (h5 : o + n ≤ oP 20 ∨ oP (20 + na) ≤ o ∧ o + n ≤ oP (20 + p.ℓ)) (h : K5Chk p kf STK nr na W) :
    K5Chk p kf STK nr na ((0, o, n) :: W) :=
  K5Chk.cons_w hF hnr hna h1 h2 h3 h4 (.inr ⟨he, h5⟩) h

theorem K5Chk.cons_stk {p : Params} (hF : VFacts p kf) {STK nr na : Nat} (hnr : nr ≤ p.k) (hna : na ≤ p.ℓ) {W : List (Nat × Nat × Nat)}
    (h : K5Chk p kf STK nr na W) : K5Chk p kf STK nr na ((1, 0, STK) :: W) :=
  (K5Chk.stk hF hnr hna).append (W₁ := [_]) h

/-- Proves a `K5Chk` of writes to `scratch` and the stack, with
`hnr : nr ≤ p.k` and `hna : na ≤ p.ℓ`. -/
tactic_template "k5chks " hF:term:max hnr:term:max hna:term:max : tactic => `(tactic| (
                   repeat' (first
                     | with_reducible exact VG.Proof.MlDsa.Arm.Verify.K5Chk.nil $hF $hnr $hna
                     | apply VG.Proof.MlDsa.Arm.Verify.K5Chk.cons_stk $hF $hnr $hna
                     | apply VG.Proof.MlDsa.Arm.Verify.K5Chk.cons_s $hF $hnr $hna (by with_reducible assumption)
                     | apply VG.Proof.MlDsa.Arm.Verify.K5Chk.cons_c0 $hF $hnr $hna)
                   all_goals (
                     have := ($hF).w1.1; have := ($hF).k; have := ($hF).l
                     try simp only [VG.Impl.MlDsa.Arm.Verify.oP, VG.Impl.MlDsa.Arm.Verify.oB, VG.Impl.MlDsa.Arm.Verify.oSS,
                       VG.Impl.MlDsa.Arm.Verify.oSB, VG.Impl.MlDsa.Arm.Verify.oCT]
                     omega_arith)))

section
variable {p : Params} {STK : Nat} {σ : State} {A' : Nat → Nat → Spec.MlDsa.Poly} {cc : Spec.MlDsa.Poly}
  {h : List (Vector Bool Spec.MlDsa.n)} {R : BitVec 32} {nz : Nat} {nc : Bool} {nr na : Nat} {s s' : State}

theorem KM.keep (hF : VFacts p kf) (hk5 : KM p kf STK σ A' cc h nz nc nr na s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((vlay p kf STK σ).RL W) s s') (hc : K5Chk p kf STK nr na W) : KM p kf STK σ A' cc h nz nc nr na s' := by
  have hL := hk5.vc.site.ok
  have hle : w1Len p ≤ 2 ^ 64 := by rcases hF.w1l with e | ⟨e, _⟩ <;> omega_using [e]
  exact ⟨hk5.vc.keep hk hc.vc, hk5.hh, hintIs_keepW hL hk.frame hc.hint (by decide) (by have := hF.k; omega_using [this]) hk5.hint,
    (bytes_keepW hL hk.frame hc.rho (by decide) (by decide)).trans hk5.rho,
    fun he s' hs' => polyIs_keepW hL hk.frame (hc.a he s' hs') (by decide) rfl (hk5.a he s' hs'),
    fun i hi => polyIs_keepW hL hk.frame (hc.z i hi) (by decide) rfl (hk5.z i hi),
    polyIs_keepW hL hk.frame hc.c (by decide) rfl hk5.c,
    fun r hr => by rw [bytes_keepW hL hk.frame (hc.rows r hr) (by decide) hle]; exact hk5.rows r hr⟩

theorem KM.r11 (hk5 : KM p kf STK σ A' cc h nz nc nr na s) (v : BitVec 32) :
    KM p kf STK σ A' cc h nz nc nr na (s.setReg .r11 v) :=
  ⟨hk5.vc.r11 v, hk5.hh, hk5.hint, hk5.rho, hk5.a, hk5.z, hk5.c, hk5.rows⟩

theorem KC5.keep (hF : VFacts p kf) (hk5 : KC5 p kf STK σ A' cc h R nz nc nr na s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((vlay p kf STK σ).RL W) s s') (hc : K5Chk p kf STK nr na W) : KC5 p kf STK σ A' cc h R nz nc nr na s' :=
  ⟨hk5.toKM.keep hF hk hc, (hk.cs .r11 (by decide) (by decide)).trans hk5.r11, hk5.gd⟩

/-- A row of `w′₁` is computed from the same row of `Â`. -/
theorem w1Row_congr {pk sg : List Byte} {A B : Nat → Nat → Spec.MlDsa.Poly} {ch : Spec.MlDsa.Poly} {r : Nat}
    (e : ∀ s, B r s = A r s) : w1Row p pk sg B ch h r = w1Row p pk sg A ch h r := by
  have ed : ∀ j, Proof.MlDsa.Verify.dotAcc p sg B r j = Proof.MlDsa.Verify.dotAcc p sg A r j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Proof.MlDsa.Verify.dotAcc, Proof.MlDsa.Verify.dotAcc, ih, e j]
  simp only [w1Row, Proof.MlDsa.Verify.wRow, ed]

/-- With other entries of row `nr` in memory. -/
theorem KM.entries (hk5 : KM p kf STK σ A' cc h nz nc nr na s) {B : Nat → Nat → Spec.MlDsa.Poly} {nb : Nat}
    (e : ∀ r < nr, ∀ s, B r s = A' r s) (hb : kf = .encoded → ∀ s' < nb, PolyIs s.mem (aA p kf STK σ s') (B nr s')) :
    KM p kf STK σ B cc h nz nc nr nb s :=
  ⟨hk5.vc, hk5.hh, hk5.hint, hk5.rho, hb, hk5.z, hk5.c, fun r hr => by
    rw [w1Row_congr (e r hr)]; exact hk5.rows r hr⟩

end

/-- The states of `compute` with `nz`, `nc`, `nr` and `na`, for some `A'`, `cc`, `h` and `R`. -/
abbrev KA (p : Params) (kf : KeyForm) (STK : Nat) (nz : Nat) (nc : Bool) (nr na : Nat) (σ s : State) : Prop :=
  ∃ A' cc h R, KC5 p kf STK σ A' cc h R nz nc nr na s

/-- `KA` between rows. -/
abbrev KX (p : Params) (kf : KeyForm) (STK : Nat) (nz : Nat) (nc : Bool) (nr : Nat) (σ s : State) : Prop :=
  KA p kf STK nz nc nr 0 σ s

/-! ## The NTTs of `z` and `c` -/

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S + 8 ≤ STK)
include hP hF hS

theorem nttZ_ok {j : Nat} (hj : j < p.ℓ) {σ : State} {A' cc h R} {s : State}
    (hk5 : KC5 p kf STK σ A' cc h R j false 0 0 s) : WP isa (nttAt P (pZ j)) s (KC5 p kf STK σ A' cc h R (j + 1) false 0 0) := by
  have hk := hF.k; have hl := hF.l
  have hs := hk5.vc.site
  have hL := hs.ok
  have hz := hk5.z j hj
  rw [ifn (Nat.lt_irrefl j)] at hz
  unfold nttAt
  refine ip_ok (t := ntt) hP.ntt hs (by omega_using [hS]) (f := pZ j) (w := sc oSS) ⟨rfl, by vsep hF⟩ ⟨rfl, by vsep hF⟩
    (show ix Reg.r7 ∈ vWb by decide) (show ix Reg.r7 ∈ vWb by decide) (by vsep hF) hz.1 fun s' k' hb => ?_
  refine ⟨⟨hk5.vc.keep k' (by vsep hF [vcChk]), hk5.hh,
    hintIs_keepW hL k'.frame (by vsep hF) (by decide) (by omega_using [hk]) hk5.hint,
    (bytes_keepW hL k'.frame (by vsep hF) (by decide) (by decide)).trans hk5.rho, fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun i hi => ?_, polyIs_keepW hL k'.frame (by vsep hF) (by decide) rfl hk5.c,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩, (k'.cs .r11 (by decide) (by decide)).trans hk5.r11, hk5.gd⟩
  by_cases e : i = j
  · subst e
    rw [ifp (Nat.lt_succ_self _)]
    show PolyIs s'.mem (lpa (vlay p kf STK σ) (pZ i)) _
    have e2 : polyAt s.mem (lpa (vlay p kf STK σ) (pZ i)) = _ := hz.2
    rw [e2] at hb
    exact hb
  · have := polyIs_keepW hL k'.frame (i := 0) (o := oP (8 + i)) (by vsep hF) (by decide) rfl (hk5.z i hi)
    by_cases hlt : i < j
    · rwa [ifp hlt, ← ifp (show i < j + 1 by omega_using [hlt]) (zHat p (sgOf p σ) i) (toRq (vZ p (sgOf p σ) i))] at this
    · rwa [ifn hlt, ← ifn (show ¬ i < j + 1 by omega_using [e, hlt]) (zHat p (sgOf p σ) i) (toRq (vZ p (sgOf p σ) i))] at this

theorem nttZ_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p kf STK (KX p kf STK j false 0) (KX p kf STK (j + 1) false 0) (nttAt P (pZ j)) := by
  have hl := hF.l
  refine ⟨fun _ _ _ ⟨A', cc, h, R, hk5⟩ => WP.mono (nttZ_ok hP hF hS hj hk5) fun _ h' => ⟨A', cc, h, R, h'⟩, ?_⟩
  unfold nttAt
  refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
    Reduced x.mem (lpa (vlay p kf STK σ) (pZ j)) ∧ Reduced y.mem (lpa (vlay p kf STK σ) (pZ j)))
    (RelCT.exists_ fun σ => ip_tr (t := ntt) hP.ntt (by omega_using [hS]) (f := pZ j) (w := sc oSS)
      (⟨rfl, by vsep hF⟩ : PtrIn (vlay p kf STK σ) (pZ j) 1024) ⟨rfl, by vsep hF⟩ (show ix Reg.r7 ∈ vWb by decide)
      (show ix Reg.r7 ∈ vWb by decide) (by vsep hF) fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
    fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ?_
  have r₂ : Reduced _ (lpa (vlay p kf STK _) (pZ j)) := (h₂.z j hj).1
  rw [← vlay_pub pub] at r₂
  exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, (h₁.z j hj).1, r₂⟩

theorem nttC_ok {σ : State} {A' cc h R} {s : State} (hk5 : KC5 p kf STK σ A' cc h R p.ℓ false 0 0 s) :
    WP isa (nttAt P pC) s (KC5 p kf STK σ A' cc h R p.ℓ true 0 0) := by
  have hk := hF.k; have hl := hF.l
  have hs := hk5.vc.site
  have hL := hs.ok
  unfold nttAt
  refine ip_ok (t := ntt) hP.ntt hs (by omega_using [hS]) (f := pC) (w := sc oSS) ⟨rfl, by vsep hF⟩ ⟨rfl, by vsep hF⟩
    (show ix Reg.r7 ∈ vWb by decide) (show ix Reg.r7 ∈ vWb by decide) (by vsep hF) hk5.c.1 fun s' k' hb => ?_
  refine ⟨⟨hk5.vc.keep k' (by vsep hF [vcChk]), hk5.hh,
    hintIs_keepW hL k'.frame (by vsep hF) (by decide) (by omega_using [hk]) hk5.hint,
    (bytes_keepW hL k'.frame (by vsep hF) (by decide) (by decide)).trans hk5.rho, fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun i hi => polyIs_keepW hL k'.frame (by vsep hF) (by decide) rfl (hk5.z i hi), ?_,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩, (k'.cs .r11 (by decide) (by decide)).trans hk5.r11, hk5.gd⟩
  show PolyIs s'.mem (lpa (vlay p kf STK σ) pC) _
  have e2 : polyAt s.mem (lpa (vlay p kf STK σ) pC) = cc := hk5.c.2
  rw [e2] at hb
  exact hb

theorem nttC_piece : VPiece p kf STK (KX p kf STK p.ℓ false 0) (KX p kf STK p.ℓ true 0) (nttAt P pC) := by
  refine ⟨fun _ _ _ ⟨A', cc, h, R, hk5⟩ => WP.mono (nttC_ok hP hF hS hk5) fun _ h' => ⟨A', cc, h, R, h'⟩, ?_⟩
  unfold nttAt
  refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
    Reduced x.mem (lpa (vlay p kf STK σ) pC) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pC))
    (RelCT.exists_ fun σ => ip_tr (t := ntt) hP.ntt (by omega_using [hS]) (f := pC) (w := sc oSS)
      (⟨rfl, by vsep hF⟩ : PtrIn (vlay p kf STK σ) pC 1024) ⟨rfl, by vsep hF⟩ (show ix Reg.r7 ∈ vWb by decide)
      (show ix Reg.r7 ∈ vWb by decide) (by vsep hF) fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
    fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ?_
  have r₂ : Reduced _ (lpa (vlay p kf STK _) pC) := h₂.c.1
  rw [← vlay_pub pub] at r₂
  exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, h₁.c.1, r₂⟩

/-! ## An entry of `Â` -/

/-- `A` with the entry `(r, c)` `v`. -/
def setE (A : Nat → Nat → Spec.MlDsa.Poly) (r c : Nat) (v : Spec.MlDsa.Poly) (r' s' : Nat) : Spec.MlDsa.Poly :=
  if r' = r ∧ s' = c then v else A r' s'

omit hP hF hS in
theorem setE_eq (A : Nat → Nat → Spec.MlDsa.Poly) (r c : Nat) (v : Spec.MlDsa.Poly) : setE A r c v r c = v :=
  ifp ⟨rfl, rfl⟩ _ _

omit hP hF hS in
theorem setE_ne {A : Nat → Nat → Spec.MlDsa.Poly} {r c : Nat} {v : Spec.MlDsa.Poly} {r' s' : Nat}
    (h : ¬ (r' = r ∧ s' = c)) : setE A r c v r' s' = A r' s' := ifn h _ _

/-- `A` with the row `r` of `B`. -/
def setR (A B : Nat → Nat → Spec.MlDsa.Poly) (r r' s' : Nat) : Spec.MlDsa.Poly := if r' = r then B r' s' else A r' s'

omit hP hF hS in
theorem setR_eq (A B : Nat → Nat → Spec.MlDsa.Poly) (r s' : Nat) : setR A B r r s' = B r s' := ifp rfl _ _

omit hP hF hS in
theorem setR_ne {A B : Nat → Nat → Spec.MlDsa.Poly} {r r' s' : Nat} (h : r' ≠ r) : setR A B r r' s' = A r' s' :=
  ifn h _ _

omit hP hF hS in
/-- An entry sampled: its result ANDed into `r11`. -/
theorem Gd.step {σ : State} {r c : Nat} {A' B : Nat → Nat → Spec.MlDsa.Poly} {cc : Spec.MlDsa.Poly} {R : BitVec 32}
    {x : BitVec 32} (hx : x = 0 ∨ x = 1) (hc : c < p.ℓ) (h : Gd p σ r c A' cc R)
    (e : ∀ r' s', Dn r c r' s' → B r' s' = A' r' s')
    (h1 : x = 1 → ∃ b : Nat, Spec.MlDsa.rejNTTPoly b (Proof.MlDsa.Verify.aSeed (pkOf p σ) r c) = some (B r c))
    (h0 : x ≠ 1 → Spec.MlDsa.rejNTTPoly Spec.MlDsa.minBounds.rejNTT
      (Proof.MlDsa.Verify.aSeed (pkOf p σ) r c) = none) :
    Gd p σ r (c + 1) B cc (R &&& x) := by
  obtain ⟨q, hq, hok, hbad⟩ := h
  refine ⟨q && decide (x = 1), by rw [hq, flag_and01 q hx], fun hq' => ?_, fun hq' => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
    refine ⟨fun r' s' hs' hd => ?_, (hok hq'.1).2⟩
    rcases (by omega : Dn r c r' s' ∨ (r' = r ∧ s' = c)) with hd | ⟨rfl, rfl⟩
    · rw [e r' s' hd]; exact (hok hq'.1).1 r' s' hs' hd
    · exact h1 hq'.2
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hq'
    rcases hq' with hq' | hq'
    · exact (hbad hq').imp_left fun ⟨r', s', hs', hd, hn⟩ => ⟨r', s', hs', by omega, hn⟩
    · exact .inl ⟨r, c, hc, by omega, h0 hq'⟩

theorem aOne_ok (he : kf = .encoded) {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) {σ s : State} (h : KA p kf STK p.ℓ true r c σ s) :
    WP isa (aOne P r c) s (KA p kf STK p.ℓ true r (c + 1) σ) := by
  obtain ⟨A', cc, hh, R, h⟩ := h
  obtain hk := hF.k; have hl := hF.l
  have hs := h.vc.site
  have hL := hs.ok
  unfold aOne sampled
  -- `s` and `r` to the seed
  refine WP.seq (WP.block_append (WP.mono (setB_ok hs (q := sc (oSB + 32)) ⟨rfl, by vsep hF⟩ (by decide)
    (by decide) c) fun s₁ ⟨k₁, b₁⟩ => WP.mono (setB_ok (hs.kept k₁) (q := sc (oSB + 33)) ⟨rfl, by vsep hF⟩
      (by decide) (by decide) r) fun s₂ ⟨k₂, b₂⟩ => ?_))
  have kv := (h.toKM.keep hF k₁ (by k5chks hF (Nat.le_of_lt hr) (Nat.le_of_lt hc))).keep hF k₂
    (by k5chks hF (Nat.le_of_lt hr) (Nat.le_of_lt hc))
  obtain hseed : bytesAt s₂.mem ((vlay p kf STK σ).A 0 oSB) 34 = Proof.MlDsa.Verify.aSeed (pkOf p σ) r c := by
    have b₁' := bytes_keepW hL k₂.frame (i := 0) (o := oSB + 32) (l := 1) (by vsep hF) (by decide) (by decide)
    rw [show (34 : Nat) = 32 + 1 + 1 from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, kv.rho,
      add_ofNat_add, add_ofNat_add,
      show Proof.MlDsa.Verify.aSeed (pkOf p σ) r c = _ from Proof.MlDsa.KeyGen.seedA_eq (vRho (pkOf p σ)) r c,
      List.append_assoc]
    refine congrArg _ ?_
    have e1 : bytesAt s₂.mem ((vlay p kf STK σ).A 0 (oSB + 32)) 1 = [BitVec.ofNat 8 c] := b₁'.trans b₁
    have e2 : bytesAt s₂.mem ((vlay p kf STK σ).A 0 (oSB + 32 + 1)) 1 = [BitVec.ofNat 8 r] := b₂
    rw [e1, e2]; rfl
  -- the call
  refine WP.seq (rn_ok hP.rejNtt kv.vc.site (by omega_using [hS]) (rn_m hF he hc) fun s₃ k₃ hred hout => ?_)
  have hseed' : bytesAt s₂.mem (lpa (vlay p kf STK σ) (sc oSB)) 34 = _ := hseed
  rw [hseed'] at hout
  have hr01 := Proof.MlDsa.KeyGen.outcome_01 hout
  have kv₃ := kv.keep hF k₃ (by k5chks hF (Nat.le_of_lt hr) (Nat.le_of_lt hc))
  have h11₃ : s₃.gpr .r11 = R := by
    rw [k₃.cs .r11 (by decide) (by decide), k₂.cs .r11 (by decide) (by decide), k₁.cs .r11 (by decide) (by decide)]
    exact h.r11
  -- the result and the mask
  refine WP.mono (andMask_ok kv₃.vc.site (a := pA c) ⟨rfl, by vsep hF⟩
    (show ix Reg.r7 ∈ vWb by decide) hr01) fun s₄ ⟨k₄, r₄, co⟩ => ?_
  obtain ⟨pi, p1, _⟩ := masked_poly hred co
  have kv₄ := (kv₃.r11 (s₃.gpr .r11 &&& s₃.gpr .r0)).keep hF k₄ (by k5chks hF (Nat.le_of_lt hr) (Nat.le_of_lt hc))
  refine ⟨setE A' r c (polyAt s₄.mem (aA p kf STK σ c)), cc, hh, R &&& s₃.gpr .r0,
    kv₄.entries (nb := c + 1) (fun r' hr' s' => setE_ne (by omega_arith)) (fun _ s' hs' => ?_),
    by rw [r₄, h11₃], Gd.step hr01 hc h.gd (fun r' s' hd => setE_ne (by omega))
      (fun h1 => ?_) fun h1 => ?_⟩
  · rcases (by omega_arith : s' < c ∨ s' = c) with hs' | rfl
    · rw [setE_ne (by omega_arith)]; exact kv₄.a he s' hs'
    · rw [setE_eq]; exact pi
  · rw [setE_eq]
    refine hout.elim (fun ⟨_, b, hb⟩ => ⟨b.rejNTT, ?_⟩) fun ⟨h0, _⟩ => absurd (h0.symm.trans h1) (by decide)
    exact hb.trans (congrArg some (p1 h1).symm)
  · exact hout.elim (fun ⟨h, _⟩ => absurd h h1) fun ⟨_, hn⟩ => hn

theorem aOne_piece (he : kf = .encoded) {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) :
    VPiece p kf STK (KA p kf STK p.ℓ true r c) (KA p kf STK p.ℓ true r (c + 1)) (aOne P r c) :=
  ⟨fun _ _ _ h => aOne_ok hP hF hS he hr hc h,
    rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p kf STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p kf STK σ).A 0 oSB) 32)
      (RelCT.exists_ fun σ => aOne_two hP hF hS he hr hc σ) fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ =>
        ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, by rw [h₁.rho, vlay_pub pub, h₂.rho, pub.2.2.2.2.2.1]⟩⟩

end

end VG.Proof.MlDsa.Arm.Verify
