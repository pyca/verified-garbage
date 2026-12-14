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
open VG.Proof.MlDsa.Arm.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv Callee BuOk bu_okS
  bu_tr nl_ok nl_tr polyIs_keepW keepD)
open VG.Impl.MlDsa.Arm.Verify
open VG.Impl.MlDsa.Arm.KeyGen (and11)
open VG.Spec.MlDsa (Params toRq normRq)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ)
open VG.Spec.Sha3 (bytesAt)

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
structure V2 (p : Params) (STK : Nat) (j : Nat) (σ s : State) : Prop where
  vc : VC p STK σ s
  hint : ∃ h, hintOf p σ = some h ∧ HintIs s.mem ((vlay p STK σ).A 0 (oP 0)) p.k h
  z : ∀ i < j, PolyIs s.mem ((vlay p STK σ).A 0 (oP (8 + i))) (toRq (vZ p (sgOf p σ) i))
  r11 : s.gpr .r11 = flag (zOk p σ j)

theorem V2.keep {p : Params} (hF : VFacts p) {STK j : Nat} {σ s s' : State} (h : V2 p STK j σ s)
    {W : List (Nat × Nat × Nat)} (hk : Kept ((vlay p STK σ).RL W) s s') (hc : vcChk p STK W = true)
    (hh : sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true)
    (hz : ∀ i < j, sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true)
    (h11 : s'.gpr .r11 = s.gpr .r11) : V2 p STK j σ s' := by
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
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p) {STK : Nat} (hS : S + 8 ≤ STK)
include hP hF hS

omit hP hS in
theorem bu_m {σ : State} {j : Nat} (hj : j < p.ℓ) :
    BuOk (vlay p STK σ) vWb (.r6, p.ctildeLen + lenZ p * j) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ j) := by
  have hl := hF.l
  obtain ⟨hb, hlz, hg⟩ := hF.bu
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, ?_, hb, hlz, ?_⟩
  · rcases hF.lz with e | e <;> vsep hF [hF.sig, hF.hint, e]
  · rcases hF.lz with e | e <;> vsep hF [hF.sig, hF.hint, e]
  · rcases hF.lz with e | e <;> rw [e] <;> omega_arith

/-- After `z[j]` is unpacked. -/
abbrev Z1 (p : Params) (STK j : Nat) (σ s : State) : Prop :=
  V2 p STK j σ s ∧ PolyIs s.mem ((vlay p STK σ).A 0 (oP (8 + j))) (toRq (vZ p (sgOf p σ) j))

theorem bu_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p STK (V2 p STK j) (Z1 p STK j)
      (bitUnpackAt P (.r6, p.ctildeLen + lenZ p * j) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ j)) := by
  have hl := hF.l
  refine ⟨fun σ s _ h => ?_, ?_⟩
  · unfold bitUnpackAt
    refine bu_okS hP.bitUnpack h.vc.site (by omega_arith) (bu_m hF hj) fun s' k' hz => ⟨h.keep hF k' ?_ ?_ ?_
      (k'.cs .r11 (by decide) (by decide)), ?_⟩
    · rcases hF.lz with e | e <;> vsep hF [vcChk, hF.sig, hF.hint, e]
    · vsep hF
    · intro i hi; vsep hF
    · have e : bytesAt s.mem (lpa (vlay p STK σ) (.r6, p.ctildeLen + lenZ p * j)) (lenZ p) =
          ((sgOf p σ).drop (p.ctildeLen + lenZ p * j)).take (lenZ p) :=
        sig_slice h.vc (by rw [hF.sig, hF.hint]; rcases hF.lz with e | e <;> rw [e] <;> omega_arith)
      rw [e] at hz
      exact hz
  · unfold bitUnpackAt
    exact rel_of (RelCT.exists_ fun σ => bu_tr hP.bitUnpack (by omega_arith) (bu_m hF hj) fun x y h => h)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩

/-- After the norm of `z[j]`. -/
abbrev Z2 (p : Params) (STK j : Nat) (σ s : State) : Prop :=
  Z1 p STK j σ s ∧ s.gpr .r0 = flag (decide (normRq [toRq (vZ p (sgOf p σ) j)] < p.γ₁ - p.β))

theorem nl_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p STK (Z1 p STK j) (Z2 p STK j) (normLtAt P (pZ j) (p.γ₁ - p.β)) := by
  have hl := hF.l
  refine ⟨fun σ s _ h => ?_, ?_⟩
  · unfold normLtAt
    have hr0 : Reduced s.mem (lpa (vlay p STK σ) (pZ j)) := h.2.1
    have pf : PtrIn (vlay p STK σ) (pZ j) 1024 := ⟨rfl, by vsep hF⟩
    have hb : p.γ₁ - p.β < 2 ^ 32 := hF.nb.1
    refine nl_ok hP.normLt h.1.vc.site (by omega_arith) (bd := p.γ₁ - p.β) pf hb hr0 fun s' k' hr => ⟨⟨h.1.keep hF k'
      (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF) (k'.cs .r11 (by decide) (by decide)),
      polyIs_keepW h.1.vc.site.ok k'.frame (by vsep hF) (by decide) rfl h.2⟩, ?_⟩
    rw [hr, show polyAt s.mem (lpa (vlay p STK σ) (pZ j)) = _ from h.2.2, flag]
    simp only [decide_eq_true_eq]
  · unfold normLtAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p STK σ) (pZ j)) ∧ Reduced y.mem (lpa (vlay p STK σ) (pZ j)))
      (RelCT.exists_ fun σ => nl_tr hP.normLt (by omega_arith) (bd := p.γ₁ - p.β)
        (⟨rfl, by vsep hF⟩ : PtrIn (vlay p STK σ) (pZ j) 1024) fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ?_
    have r₂ : Reduced _ (lpa (vlay p STK _) (pZ j)) := h₂.2.1
    rw [← vlay_pub pub] at r₂
    exact ⟨σ₁, vc_twoL pub h₁.1.vc h₂.1.vc, h₁.2.1, r₂⟩

omit hP hF hS in
theorem and11_piece {j : Nat} : VPiece p STK (Z2 p STK j) (V2 p STK (j + 1)) (.block and11) := by
  refine ⟨fun σ s _ h => ?_, vrel7 (fun _ _ h => h.1.1.vc) (by native_taint_decide)⟩
  apply WP.of_runBlock
  simp only [and11, runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some,
    Option.some.injEq, exists_eq_left']
  refine ⟨h.1.1.vc.r11 _, h.1.1.hint, fun i hi => ?_, ?_⟩
  · rcases (by omega_arith : i < j ∨ i = j) with hi | rfl
    exacts [h.1.1.z i hi, h.1.2]
  · rw [gpr_setReg_self, h.1.1.r11, h.2, flag_and, zOk_succ]

theorem zOne_piece {j : Nat} (hj : j < p.ℓ) : VPiece p STK (V2 p STK j) (V2 p STK (j + 1)) (zOne P p j) :=
  (bu_piece hP hF hS hj).seq ((nl_piece hP hF hS hj).seq and11_piece)

end

end VG.Proof.MlDsa.Arm.Verify

end

end

/-!
# ML-DSA verification on 32-bit ARM: the entries of `Â`

Once the hint is well formed and `z` small (`VB`): `ρ` to the seed, and each
entry `Â[r, s]`, `RejNTTPoly(ρ ‖ s ‖ r)`, masked by its result (`aOne_piece`):
after the entries before `(r, c)` in row order (`VS`), each is reduced, and
`r11` is 1 if every sampler succeeded, with the entries those of the standard
for some bound, and 0 if one of them fails within the least bound.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Verify

open VG VG.Arm VG.Arm.RegUpd VG.Proof.MlKem.Arm
open VG.Proof.MlDsa.Arm.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv Callee RnOk rn_ok
  rn_tr polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD setB_ok copyS andZ_ok masked_poly seedA_eq
  taint7 argVal arg_ok setBR_ok rnK_ok rnK_tr rnArgsK)
open VG.Impl.MlDsa.Arm.Verify
open VG.Impl.MlDsa.Arm.KeyGen (and11 mask setB seqR sampledZ)
open VG.Impl.MlKem.Arm (copy)
open VG.Spec.MlDsa (Params toRq normRq rejNTTPoly minBounds Outcome)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ vRho aSeed)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

/-! ## After the checks of the signature -/

/-- The hint well formed and `z` small, in memory. -/
structure VB (p : Params) (STK : Nat) (σ s : State) : Prop where
  vc : VC p STK σ s
  hint : ∃ h, hintOf p σ = some h ∧ HintIs s.mem ((vlay p STK σ).A 0 (oP 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs s.mem ((vlay p STK σ).A 0 (oP (8 + i))) (toRq (vZ p (sgOf p σ) i))
  zok : zOk p σ p.ℓ = true

theorem VB.keep {p : Params} (hF : VFacts p) {STK : Nat} {σ s s' : State} (h : VB p STK σ s)
    {W : List (Nat × Nat × Nat)} (hk : Kept ((vlay p STK σ).RL W) s s') (hc : vcChk p STK W = true)
    (hh : sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true)
    (hz : ∀ i < p.ℓ, sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true) :
    VB p STK σ s' := by
  have hL := h.vc.site.ok
  obtain ⟨hh', e, hi⟩ := h.hint
  exact ⟨h.vc.keep hk hc, ⟨hh', e, hintIs_keepW hL hk.frame hh (by decide) (by have := hF.k; omega_arith) hi⟩,
    fun i hi' => polyIs_keepW hL hk.frame (hz i hi') (by decide) rfl (h.z i hi'), h.zok⟩

theorem VB.r11 {p : Params} {STK : Nat} {σ s : State} (h : VB p STK σ s) (v : BitVec 32) :
    VB p STK σ (s.setReg .r11 v) :=
  ⟨h.vc.r11 v, h.hint, h.z, h.zok⟩

/-- The entry `(r', s')` comes before `(r, c)`. -/
abbrev Dn (r c r' s' : Nat) : Prop := r' < r ∨ (r' = r ∧ s' < c)

/-- The address of `Â[r, s]`. -/
abbrev aA (p : Params) (STK : Nat) (σ : State) (r s : Nat) : Addr := (vlay p STK σ).A 0 (oP (20 + 8 * r + s))

/-- After the entries of `Â` before `(r, c)`. -/
structure VS (p : Params) (STK : Nat) (r c : Nat) (σ s : State) : Prop where
  vb : VB p STK σ s
  rho : bytesAt s.mem ((vlay p STK σ).A 0 oSB) 32 = vRho (pkOf p σ)
  red : ∀ r' s', s' < p.ℓ → Dn r c r' s' → Reduced s.mem (aA p STK σ r' s')
  ok : ∃ q : Bool, s.gpr .r11 = flag q ∧
    (q = true → ∀ r' s', s' < p.ℓ → Dn r c r' s' →
      ∃ b : Nat, rejNTTPoly b (aSeed (pkOf p σ) r' s') = some (polyAt s.mem (aA p STK σ r' s'))) ∧
    (q = false → ∃ r' s', s' < p.ℓ ∧ Dn r c r' s' ∧ rejNTTPoly minBounds.rejNTT (aSeed (pkOf p σ) r' s') = none)

theorem Dn.lt {r c r' s' : Nat} (hd : Dn r c r' s') (hs : s' < 8) (hc : c ≤ 8) : 8 * r' + s' < 8 * r + c ∧ r' ≤ r := by
  rcases hd with h | ⟨rfl, h⟩ <;> omega_arith

theorem flag_and01 (q : Bool) {r : BitVec 32} (hr : r = 0 ∨ r = 1) : flag q &&& r = flag (q && decide (r = 1)) := by
  rcases hr with rfl | rfl <;> cases q <;> decide

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p) {STK : Nat} (hS : S + 8 ≤ STK)
include hP hF hS

/-! ## `ρ` to the seed -/

omit hP hS in
theorem rho_ok {σ s : State} (h : VB p STK σ s) (h11 : s.gpr .r11 = 1) :
    WP isa (copy .r4 0 .r7 oSB 32) s (VS p STK 0 0 σ) := by
  obtain hk := hF.k; have hl := hF.l
  refine WP.mono (copyS h.vc.site (sb := .r4) (so := 0) (db := .r7) (dO := oSB) (len := 32) ⟨rfl, by vsep hF⟩
    ⟨rfl, by vsep hF⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by vsep hF))
    fun s' ⟨k', b'⟩ => ⟨h.keep hF k' (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF), ?_,
      fun _ _ _ hd => absurd hd (by omega_arith), ⟨true, by rw [k'.cs .r11 (by decide) (by decide), h11]; rfl,
        fun _ _ _ _ hd => absurd hd (by omega_arith), fun h => absurd h (by decide)⟩⟩
  show bytesAt s'.mem (lpa (vlay p STK σ) (.r7, oSB)) 32 = _
  rw [b', show lpa (vlay p STK σ) (.r4, 0) = (vlay p STK σ).A 2 0 from rfl, pk_slice h.vc (by rw [hF.pk]; omega_arith),
    List.drop_zero]
  rfl

/-! ## One entry -/

omit hP hS in
theorem rn_m {σ : State} {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) :
    RnOk (vlay p STK σ) vWb (sc oSB) (pS (20 + (8 * r + c))) (sc oSS) := by
  obtain hk := hF.k; have hl := hF.l
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide,
    show ix Reg.r7 ∈ vWb by decide, by vsep hF, by vsep hF, by vsep hF⟩

omit hP hF hS in
/-- The address `aPtr` computes, for `s` in `r9` and `r` in `r10`. -/
theorem aPtr_val (b : BitVec 32) (r c : Nat) :
    b + BitVec.ofNat 32 (oP 20) + BitVec.ofNat 32 r <<< 13 + BitVec.ofNat 32 c <<< 10 =
      b + BitVec.ofNat 32 (oP (20 + (8 * r + c))) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  refine congrArg (b + ·) ?_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, oP]
  omega_arith

omit hP hF hS in
theorem aPtr_ok (s : State) :
    WP isa (.block aPtr) s fun s' =>
      s'.gpr .r1 = argVal s (.ptr (pS 20)) + s.gpr .r10 <<< 13 + s.gpr .r9 <<< 10 ∧
      (∀ r, r ≠ .r1 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  unfold aPtr
  refine WP.block_append (WP.mono (arg_ok .r1 (.ptr (pS 20)) (fun _ e => by cases e; decide) s) fun s₁ e₁ => ?_)
  subst e₁
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some,
    show (1 ≤ 13 ∧ 13 ≤ 31) = True from by decide, show (1 ≤ 10 ∧ 10 ≤ 31) = True from by decide, ite_true,
    Option.some.injEq, exists_eq_left', gpr_setReg_self]
  refine ⟨by simp only [gpr_setReg_of_ne _ _ (show Reg.r10 ≠ .r1 by decide),
    gpr_setReg_of_ne _ _ (show Reg.r9 ≠ .r1 by decide)], fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [gpr_setReg_of_ne _ _ hr]

omit hP hF hS in
/-- `Kept` by a write of `r1`. -/
theorem kept_r1 {rs : List Region} {s s' : State} (hr : ∀ r, r ≠ .r1 → s'.gpr r = s.gpr r) (hm : s'.mem = s.mem)
    (hsp : s'.sp = s.sp) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : Kept rs s s' :=
  ⟨fun r hr' _ => hr r (by rintro rfl; exact absurd hr' (by decide)), hsp, hrd, hwr, by rw [hm]; exact Frame.refl _ _⟩

omit hP hS in
/-- `c` and `r` (in `r9` and `r10`) to the seed, and the address of `Â[r, c]`
to `r1`. -/
theorem aSeedG_ok {r c : Nat} {σ s : State} (hs : Site (vlay p STK σ) vWb STK s)
    (h9 : s.gpr .r9 = BitVec.ofNat 32 c) (h10 : s.gpr .r10 = BitVec.ofNat 32 r) :
    WP isa (.block (([.strb .r9 .r7 (oSB + 32), .strb .r10 .r7 (oSB + 33)] : List Instr) ++ aPtr)) s fun s₂ =>
      Kept ((vlay p STK σ).RL [tri (sc (oSB + 32)) 1, tri (sc (oSB + 33)) 1]) s s₂ ∧
      bytesAt s₂.mem ((vlay p STK σ).A 0 oSB) 34 = bytesAt s.mem ((vlay p STK σ).A 0 oSB) 32 ++
        [BitVec.ofNat 8 c, BitVec.ofNat 8 r] ∧
      s₂.gpr .r1 = (vlay p STK σ).ptr (ix (pS (20 + (8 * r + c))).1) + BitVec.ofNat 32 (pS (20 + (8 * r + c))).2 ∧
      s₂.gpr .r9 = BitVec.ofNat 32 c ∧ s₂.gpr .r10 = BitVec.ofNat 32 r := by
  obtain hk := hF.k; have hl := hF.l
  have hL := hs.ok
  rw [show (([.strb .r9 .r7 (oSB + 32), .strb .r10 .r7 (oSB + 33)] : List Instr) ++ aPtr) =
    [.strb .r9 .r7 (oSB + 32)] ++ ([.strb .r10 .r7 (oSB + 33)] ++ aPtr) from rfl]
  refine WP.block_append (WP.mono (setBR_ok hs (q := sc (oSB + 32)) (v := c) ⟨rfl, by vsep hF⟩ (by decide) (by decide) h9)
    fun s₁ ⟨k₁, b₁⟩ => WP.block_append (WP.mono (setBR_ok (hs.kept k₁) (q := sc (oSB + 33)) (v := r) ⟨rfl, by vsep hF⟩
      (by decide) (by decide) (by rw [k₁.cs .r10 (by decide) (by decide)]; exact h10)) fun s₂ ⟨k₂, b₂⟩ =>
        WP.mono (aPtr_ok s₂) fun s₃ ⟨g1, gr, gm, gsp, grd, gwr⟩ => ?_))
  have k₃ : Kept ((vlay p STK σ).RL [tri (sc (oSB + 32)) 1, tri (sc (oSB + 33)) 1]) s₂ s₃ :=
    kept_r1 gr gm gsp grd gwr
  obtain h9₂ : s₂.gpr .r9 = BitVec.ofNat 32 c := by
    rw [k₂.cs .r9 (by decide) (by decide), k₁.cs .r9 (by decide) (by decide), h9]
  obtain h10₂ : s₂.gpr .r10 = BitVec.ofNat 32 r := by
    rw [k₂.cs .r10 (by decide) (by decide), k₁.cs .r10 (by decide) (by decide), h10]
  refine ⟨(k₁.monoL (W' := [tri (sc (oSB + 32)) 1, tri (sc (oSB + 33)) 1]) (by simp)).trans
    ((k₂.monoL (by simp)).trans k₃), ?_, ?_, by rw [gr _ (by decide)]; exact h9₂, by rw [gr _ (by decide)]; exact h10₂⟩
  · obtain b₀ := (bytes_keepW hL k₂.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide)).trans
      (bytes_keepW hL k₁.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide))
    obtain b₁' := bytes_keepW hL k₂.frame (i := 0) (o := oSB + 32) (l := 1) (by vsep hF) (by decide) (by decide)
    rw [gm, show (34 : Nat) = 32 + 1 + 1 from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, b₀,
      add_ofNat_add, add_ofNat_add, List.append_assoc]
    refine congrArg _ ?_
    obtain e1 : bytesAt s₂.mem ((vlay p STK σ).A 0 (oSB + 32)) 1 = [BitVec.ofNat 8 c] := b₁'.trans b₁
    have e2 : bytesAt s₂.mem ((vlay p STK σ).A 0 (oSB + 32 + 1)) 1 = [BitVec.ofNat 8 r] := b₂
    rw [e1, e2]; rfl
  · rw [g1, (hs.kept k₁ |>.kept k₂).val (q := pS 20) rfl, h9₂, h10₂]
    exact aPtr_val _ r c

omit hP hS in
theorem aSeed_ok {r c : Nat} {σ s : State} (h : VS p STK r c σ s)
    (h9 : s.gpr .r9 = BitVec.ofNat 32 c) (h10 : s.gpr .r10 = BitVec.ofNat 32 r) :
    WP isa (.block (([.strb .r9 .r7 (oSB + 32), .strb .r10 .r7 (oSB + 33)] : List Instr) ++ aPtr)) s fun s₂ =>
      Kept ((vlay p STK σ).RL [tri (sc (oSB + 32)) 1, tri (sc (oSB + 33)) 1]) s s₂ ∧
      bytesAt s₂.mem ((vlay p STK σ).A 0 oSB) 34 = aSeed (pkOf p σ) r c ∧
      s₂.gpr .r1 = (vlay p STK σ).ptr (ix (pS (20 + (8 * r + c))).1) + BitVec.ofNat 32 (pS (20 + (8 * r + c))).2 ∧
      s₂.gpr .r9 = BitVec.ofNat 32 c ∧ s₂.gpr .r10 = BitVec.ofNat 32 r :=
  WP.mono (aSeedG_ok hF h.vb.vc.site h9 h10) fun s₂ ⟨k, b, g1, g9, g10⟩ =>
    ⟨k, by rw [b, h.rho, show aSeed (pkOf p σ) r c = _ from seedA_eq (vRho (pkOf p σ)) r c],
      g1, g9, g10⟩

theorem aEntry_ok {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) {σ s : State} (h : VS p STK r c σ s)
    (h9 : s.gpr .r9 = BitVec.ofNat 32 c) (h10 : s.gpr .r10 = BitVec.ofNat 32 r) :
    WP isa (aEntry P) s fun s' => VS p STK r (c + 1) σ s' ∧ s'.gpr .r9 = BitVec.ofNat 32 c ∧
      s'.gpr .r10 = BitVec.ofNat 32 r := by
  obtain hk := hF.k; have hl := hF.l
  have hs := h.vb.vc.site
  have hL := hs.ok
  unfold aEntry sampledZ
  refine WP.seq (WP.mono (aSeed_ok hF h h9 h10) fun s₂ ⟨k₂, hseed, h1, h9₂, h10₂⟩ => ?_)
  obtain kv := h.vb.keep hF k₂ (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF)
  obtain kept12 : ∀ r' s', s' < p.ℓ → Dn r c r' s' → polyAt s₂.mem (aA p STK σ r' s') = polyAt s.mem (aA p STK σ r' s') ∧
      (Reduced s.mem (aA p STK σ r' s') → Reduced s₂.mem (aA p STK σ r' s')) := fun r' s' hs' hd => by
    have := hd.lt (by omega_arith) (by omega_arith)
    exact ⟨polyAt_keepW hL k₂.frame (by vsep hF) (by decide) rfl,
      fun hr' => reduced_keepW hL k₂.frame (by vsep hF) (by decide) rfl hr'⟩
  obtain h11₂ : s₂.gpr .r11 = s.gpr .r11 := k₂.cs .r11 (by decide) (by decide)
  -- the call
  refine WP.seq (rnK_ok hP.rejNtt kv.vc.site (by omega_arith) (rn_m hF hr hc) h1 fun s₃ k₃ hred hout hz => ?_)
  have hseed' : bytesAt s₂.mem (lpa (vlay p STK σ) (sc oSB)) 34 = _ := hseed
  rw [hseed'] at hout
  obtain hr01 := Proof.MlDsa.KeyGen.outcome_01 hout
  obtain kv₃ := kv.keep hF k₃ (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF)
  obtain kept3 : ∀ r' s', s' < p.ℓ → Dn r c r' s' → polyAt s₃.mem (aA p STK σ r' s') = polyAt s₂.mem (aA p STK σ r' s') ∧
      (Reduced s₂.mem (aA p STK σ r' s') → Reduced s₃.mem (aA p STK σ r' s')) := fun r' s' hs' hd => by
    have := hd.lt (by omega_arith) (by omega_arith)
    exact
    ⟨polyAt_keepW hL k₃.frame (by vsep hF) (by decide) rfl,
      fun hr' => reduced_keepW hL k₃.frame (by vsep hF) (by decide) rfl hr'⟩
  obtain rho₃ : bytesAt s₃.mem ((vlay p STK σ).A 0 oSB) 32 = vRho (pkOf p σ) :=
    (bytes_keepW hL k₃.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide)).trans
      ((bytes_keepW hL k₂.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide)).trans h.rho)
  obtain h11₃ : s₃.gpr .r11 = s.gpr .r11 := by rw [k₃.cs .r11 (by decide) (by decide), h11₂]
  -- the result, and the output zeroed if it is 0
  refine WP.mono (andZ_ok (L := vlay p STK σ) (a := pS (20 + (8 * r + c))) hr01 hz) fun s₄ ⟨k₄, r₄, co⟩ => ?_
  obtain ⟨pi, p1, _⟩ := masked_poly hred co
  obtain kv₄ := (kv₃.r11 (s₃.gpr .r11 &&& s₃.gpr .r0)).keep hF k₄ (by vsep hF [vcChk]) (by vsep hF)
    (fun i hi => by vsep hF)
  obtain kept4 : ∀ r' s', s' < p.ℓ → Dn r c r' s' → polyAt s₄.mem (aA p STK σ r' s') = polyAt s₃.mem (aA p STK σ r' s') ∧
      (Reduced s₃.mem (aA p STK σ r' s') → Reduced s₄.mem (aA p STK σ r' s')) := fun r' s' hs' hd => by
    have := hd.lt (by omega_arith) (by omega_arith)
    exact
    ⟨polyAt_keepW hL k₄.frame (by vsep hF) (by decide) rfl,
      fun hr' => reduced_keepW hL k₄.frame (by vsep hF) (by decide) rfl hr'⟩
  obtain ea : lpa (vlay p STK σ) (pS (20 + (8 * r + c))) = aA p STK σ r c := by
    show (vlay p STK σ).A 0 (oP (20 + (8 * r + c))) = _
    rw [← Nat.add_assoc]
  rw [ea] at pi p1 hout
  obtain ⟨q, hq, hok, hbad⟩ := h.ok
  obtain g9 : s₄.gpr .r9 = BitVec.ofNat 32 c := by
    rw [k₄.cs .r9 (by decide) (by decide), gpr_setReg_of_ne _ _ (by decide), k₃.cs .r9 (by decide) (by decide), h9₂]
  obtain g10 : s₄.gpr .r10 = BitVec.ofNat 32 r := by
    rw [k₄.cs .r10 (by decide) (by decide), gpr_setReg_of_ne _ _ (by decide), k₃.cs .r10 (by decide) (by decide), h10₂]
  refine ⟨⟨kv₄, (bytes_keepW hL k₄.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide)).trans rho₃,
    fun r' s' hs' hd => ?_, ⟨q && decide (s₃.gpr .r0 = 1), ?_, fun hq' r' s' hs' hd => ?_, fun hq' => ?_⟩⟩, g9, g10⟩
  · have := hd.lt (by omega_arith) (by omega_arith)
    rcases (by omega_arith : Dn r c r' s' ∨ (r' = r ∧ s' = c)) with hd | ⟨rfl, rfl⟩
    · exact (kept4 r' s' hs' hd).2 ((kept3 r' s' hs' hd).2 ((kept12 r' s' hs' hd).2 (h.red r' s' hs' hd)))
    · exact pi.1
  · rw [r₄, h11₃, hq, flag_and01 q hr01]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
    rcases (by omega : Dn r c r' s' ∨ (r' = r ∧ s' = c)) with hd | ⟨rfl, rfl⟩
    · obtain ⟨b, hb⟩ := hok hq'.1 r' s' hs' hd
      refine ⟨b, ?_⟩
      rw [(kept4 r' s' hs' hd).1, (kept3 r' s' hs' hd).1, (kept12 r' s' hs' hd).1]
      exact hb
    · rw [p1 hq'.2]
      rcases hout with ⟨_, b, hb⟩ | ⟨h0, _⟩
      · exact ⟨b.rejNTT, hb⟩
      · rw [h0] at hq'; exact absurd hq'.2 (by decide)
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hq'
    rcases hq' with hq' | hq'
    · obtain ⟨r', s', hs', hd, hn⟩ := hbad hq'
      exact ⟨r', s', hs', by omega, hn⟩
    · rcases hout with ⟨h1, _⟩ | ⟨_, hn⟩
      · exact absurd h1 hq'
      · exact ⟨r, c, hc, by omega_arith, hn⟩

/-! ## The step to the next entry -/

omit hP hF hS in
theorem VB.congr {σ s s' : State} (h : VB p STK σ s) (h4 : s'.gpr .r4 = s.gpr .r4) (h5 : s'.gpr .r5 = s.gpr .r5)
    (h6 : s'.gpr .r6 = s.gpr .r6) (h7 : s'.gpr .r7 = s.gpr .r7) (h8 : s'.gpr .r8 = s.gpr .r8)
    (hm : s'.mem = s.mem) (hsp : s'.sp = s.sp) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : VB p STK σ s' := by
  obtain ⟨hh, e, hi⟩ := h.hint
  refine ⟨h.vc.congr (fun x hx => ?_) hm hsp hrd hwr, ⟨hh, e, by rw [hm]; exact hi⟩,
    fun i hi' => by rw [hm]; exact h.z i hi', h.zok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

omit hP hF hS in
/-- `VS` after code that writes no memory and none of `r4`–`r8` and `r11`. -/
theorem VS.congr {r c : Nat} {σ s s' : State} (h : VS p STK r c σ s) (h4 : s'.gpr .r4 = s.gpr .r4)
    (h5 : s'.gpr .r5 = s.gpr .r5) (h6 : s'.gpr .r6 = s.gpr .r6) (h7 : s'.gpr .r7 = s.gpr .r7)
    (h8 : s'.gpr .r8 = s.gpr .r8) (h11 : s'.gpr .r11 = s.gpr .r11) (hm : s'.mem = s.mem) (hsp : s'.sp = s.sp)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : VS p STK r c σ s' := by
  obtain ⟨q, hq, hok, hbad⟩ := h.ok
  exact ⟨h.vb.congr h4 h5 h6 h7 h8 hm hsp hrd hwr, by rw [hm]; exact h.rho, fun r' s' hs hd => by
    rw [hm]; exact h.red r' s' hs hd, ⟨q, by rw [h11]; exact hq, fun hq' r' s' hs hd => by
      rw [hm]; exact hok hq' r' s' hs hd, hbad⟩⟩

/-- Before entry `i` (`(i / ℓ, i % ℓ)`, row by row) of `Â`, with `i % ℓ` in
`r9` and `i / ℓ` in `r10`. -/
abbrev VSi (p : Params) (STK : Nat) (i : Nat) (σ s : State) : Prop :=
  VS p STK (i / p.ℓ) (i % p.ℓ) σ s ∧ s.gpr .r9 = BitVec.ofNat 32 (i % p.ℓ) ∧
    s.gpr .r10 = BitVec.ofNat 32 (i / p.ℓ)

omit hP hF hS in
theorem divMod_lt {l q m : Nat} (hm : m < l) : (q * l + m) / l = q ∧ (q * l + m) % l = m :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega_arith), Nat.div_eq_of_lt hm, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]⟩

omit hP hF hS in
theorem VS.next {r : Nat} {σ s : State} (h : VS p STK r p.ℓ σ s) : VS p STK (r + 1) 0 σ s := by
  obtain e : ∀ r' s', s' < p.ℓ → (Dn (r + 1) 0 r' s' ↔ Dn r p.ℓ r' s') := fun r' s' hs => by
    simp only [Dn]; omega_arith
  obtain ⟨q, hq, hok, hbad⟩ := h.ok
  exact ⟨h.vb, h.rho, fun r' s' hs hd => h.red r' s' hs ((e r' s' hs).mp hd),
    ⟨q, hq, fun hq' r' s' hs hd => hok hq' r' s' hs ((e r' s' hs).mp hd),
      fun hq' => let ⟨r', s', hs, hd, hn⟩ := hbad hq'; ⟨r', s', hs, (e r' s' hs).mpr hd, hn⟩⟩⟩

omit hP hF hS in
theorem gpr_subFlags (s : State) (x y : BitVec 32) (r : Reg) : (subFlags s x y).gpr r = s.gpr r := rfl

omit hP hF hS in
theorem enc8 : ∀ v < 9, encodable (BitVec.ofNat 32 v) = true := by decide

omit hP hS in
theorem aStep_ok {i : Nat} (hi : i < p.k * p.ℓ) {σ s : State} (h : VS p STK (i / p.ℓ) (i % p.ℓ + 1) σ s)
    (h9 : s.gpr .r9 = BitVec.ofNat 32 (i % p.ℓ)) (h10 : s.gpr .r10 = BitVec.ofNat 32 (i / p.ℓ)) :
    WP isa (aStep p) s fun s' => VSi p STK (i + 1) σ s' ∧ s'.z = decide (i + 1 = p.k * p.ℓ) := by
  obtain hk := hF.k; have hl := hF.l
  obtain ⟨q, m, hm, rfl⟩ : ∃ q m, m < p.ℓ ∧ i = q * p.ℓ + m :=
    ⟨i / p.ℓ, i % p.ℓ, Nat.mod_lt _ (by omega_arith), (Nat.div_add_mod' i p.ℓ).symm⟩
  obtain ⟨eq, em⟩ := divMod_lt (q := q) hm
  rw [eq, em] at h
  rw [em] at h9
  rw [eq] at h10
  obtain hq : q < p.k := by
    rcases Nat.lt_or_ge q p.k with h' | h'
    · exact h'
    · exact absurd (Nat.le_trans (Nat.mul_le_mul_right p.ℓ h') (Nat.le_add_right _ m)) (by omega_arith)
  obtain el : encodable (BitVec.ofNat 32 p.ℓ) = true := enc8 _ (by omega_arith)
  obtain ek : encodable (BitVec.ofNat 32 p.k) = true := enc8 _ (by omega_arith)
  unfold aStep
  refine WP.seq (WP.mono (Q := fun s₁ => s₁ = subFlags (s.setReg .r9 (BitVec.ofNat 32 m + 1))
      (BitVec.ofNat 32 m + 1) (BitVec.ofNat 32 p.ℓ)) ?_ fun s₁ e₁ => ?_)
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some, h9,
      show encodable (1 : BitVec 32) = true from rfl, el, ite_true, gpr_setReg_self, Option.some.injEq,
      exists_eq_left']
  subst e₁
  obtain e1 : BitVec.ofNat 32 m + 1 = BitVec.ofNat 32 (m + 1) := by rw [BitVec.ofNat_add]; rfl
  obtain hz : isa.eval .eq (subFlags (s.setReg .r9 (BitVec.ofNat 32 m + 1)) (BitVec.ofNat 32 m + 1)
      (BitVec.ofNat 32 p.ℓ)) = some (decide (m + 1 = p.ℓ)) := by
    show some (BitVec.ofNat 32 m + 1 - BitVec.ofNat 32 p.ℓ == 0) = _
    rw [e1, cmp_z _ _ (by omega_arith), toNat_ofNat32 (by omega_arith)]
  obtain g10 : (subFlags (s.setReg .r9 (BitVec.ofNat 32 m + 1)) (BitVec.ofNat 32 m + 1) (BitVec.ofNat 32 p.ℓ)).gpr .r10 =
      BitVec.ofNat 32 q := by
    show (s.setReg .r9 (BitVec.ofNat 32 m + 1)).gpr .r10 = BitVec.ofNat 32 q
    rw [gpr_setReg_of_ne _ _ (by decide), h10]
  refine WP.seq (WP.ite _ hz (fun e => ?_) (fun e => ?_))
  · -- the end of the row: `s ← 0`, `r ← r + 1`
    have hw : m + 1 = p.ℓ := of_decide_eq_true e
    refine WP.mono (Q := fun s₂ => s₂ = ((subFlags (s.setReg .r9 (BitVec.ofNat 32 m + 1))
        (BitVec.ofNat 32 m + 1) (BitVec.ofNat 32 p.ℓ)).setReg .r9 0).setReg .r10 (BitVec.ofNat 32 q + 1)) ?_
        fun s₂ e₂ => ?_
    · apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some,
        show encodable (1 : BitVec 32) = true from rfl, show encodable (0 : BitVec 32) = true from rfl, ite_true,
        Option.some.injEq, exists_eq_left', gpr_setReg_of_ne _ _ (show Reg.r10 ≠ .r9 by decide), g10]
    obtain g2 : s₂.gpr .r10 = BitVec.ofNat 32 q + 1 := by rw [e₂, gpr_setReg_self]
    obtain ⟨eq', em'⟩ := divMod_lt (l := p.ℓ) (q := q + 1) (m := 0) (by omega_arith)
    obtain ei : q * p.ℓ + m + 1 = (q + 1) * p.ℓ + 0 := by rw [Nat.add_mul, Nat.one_mul, ← hw]; omega_arith
    refine WP.mono (Q := fun s₃ => s₃ = subFlags s₂ (BitVec.ofNat 32 q + 1) (BitVec.ofNat 32 p.k)) (by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some, ek, ite_true,
        g2, Option.some.injEq, exists_eq_left']) fun s₃ e₃ => ?_
    subst e₃
    obtain e2 : BitVec.ofNat 32 q + 1 = BitVec.ofNat 32 (q + 1) := by rw [BitVec.ofNat_add]; rfl
    dsimp only [VSi]
    rw [ei, eq', em']
    have hv : VS p STK q p.ℓ σ s := hw ▸ h
    subst e₂
    refine ⟨⟨VS.next (hv.congr (by rw [gpr_subFlags, gpr_setReg_of_ne _ _ (by decide), gpr_setReg_of_ne _ _ (by decide), gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)])
      (by rw [gpr_subFlags, gpr_setReg_of_ne _ _ (by decide), gpr_setReg_of_ne _ _ (by decide), gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)]) (by rw [gpr_subFlags, gpr_setReg_of_ne _ _ (by decide), gpr_setReg_of_ne _ _ (by decide), gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)])
      (by rw [gpr_subFlags, gpr_setReg_of_ne _ _ (by decide), gpr_setReg_of_ne _ _ (by decide), gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)]) (by rw [gpr_subFlags, gpr_setReg_of_ne _ _ (by decide), gpr_setReg_of_ne _ _ (by decide), gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)])
      (by rw [gpr_subFlags, gpr_setReg_of_ne _ _ (by decide), gpr_setReg_of_ne _ _ (by decide), gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)]) rfl rfl rfl rfl),
      by rw [gpr_subFlags, gpr_setReg_of_ne _ _ (by decide), gpr_setReg_self]; rfl,
      by rw [gpr_subFlags, gpr_setReg_self]; exact e2⟩, ?_⟩
    show (BitVec.ofNat 32 q + 1 - BitVec.ofNat 32 p.k == 0) = _
    rw [e2, cmp_z _ _ (by omega_arith), toNat_ofNat32 (by omega_arith)]
    by_cases e' : q + 1 = p.k
    · rw [decide_eq_true e', decide_eq_true (by rw [e', Nat.add_zero])]
    · rw [decide_eq_false e', decide_eq_false fun h' => e' ?_]
      rw [Nat.add_zero] at h'
      exact Nat.eq_of_mul_eq_mul_right (by omega_arith) h'
  · -- within the row
    have hw : m + 1 ≠ p.ℓ := of_decide_eq_false e
    refine WP.block_nil ?_
    obtain ⟨eq', em'⟩ := divMod_lt (l := p.ℓ) (q := q) (m := m + 1) (by omega_arith)
    refine WP.mono (Q := fun s₃ => s₃ = subFlags (subFlags (s.setReg .r9 (BitVec.ofNat 32 m + 1))
        (BitVec.ofNat 32 m + 1) (BitVec.ofNat 32 p.ℓ)) (BitVec.ofNat 32 q) (BitVec.ofNat 32 p.k)) (by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some, ek, ite_true,
        Option.some.injEq, exists_eq_left', g10]) fun s₃ e₃ => ?_
    subst e₃
    dsimp only [VSi]
    rw [show q * p.ℓ + m + 1 = q * p.ℓ + (m + 1) by omega_arith, eq', em']
    refine ⟨⟨h.congr (by rw [gpr_subFlags, gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)]) (by rw [gpr_subFlags, gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)])
      (by rw [gpr_subFlags, gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)]) (by rw [gpr_subFlags, gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)]) (by rw [gpr_subFlags, gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)])
      (by rw [gpr_subFlags, gpr_subFlags, gpr_setReg_of_ne _ _ (by decide)]) rfl rfl rfl rfl,
      by rw [gpr_subFlags, gpr_subFlags, gpr_setReg_self]; exact e1, g10⟩, ?_⟩
    show (BitVec.ofNat 32 q - BitVec.ofNat 32 p.k == 0) = _
    rw [cmp_z _ _ (by omega_arith), toNat_ofNat32 (by omega_arith), decide_eq_false (by omega_arith),
      decide_eq_false fun h' => ?_]
    have : q * p.ℓ + (m + 1) ≤ q * p.ℓ + p.ℓ := by omega_arith
    have h2 : (q + 1) * p.ℓ ≤ p.k * p.ℓ := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega_arith

/-! ## Constant time -/

omit hP hF hS in
/-- The check is the same for every offset: its hint is computed once. -/
theorem vAndMask_taint : ∀ j < 128, (VG.Arm.taint.check (Taint.ofRegs [.r7]) (.seq (.block and11) (mask (sc (oP j))))
    (VG.Taint.hintOf VG.Arm.taint (Taint.ofRegs [.r7]) (.seq (.block and11) (mask (sc 0))))).isSome = true := by
  decide +kernel

theorem aEntry_two {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) (σ : State) :
    RelCT isa (fun x y => Two (vlay p STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p STK σ).A 0 oSB) 32 ∧
      x.gpr .r9 = BitVec.ofNat 32 c ∧ y.gpr .r9 = BitVec.ofNat 32 c ∧
      x.gpr .r10 = BitVec.ofNat 32 r ∧ y.gpr .r10 = BitVec.ofNat 32 r) (aEntry P) fun _ _ => True := by
  obtain hk := hF.k; have hl := hF.l
  unfold aEntry sampledZ
  let ad := (vlay p STK σ).ptr (ix (pS (20 + (8 * r + c))).1) + BitVec.ofNat 32 (pS (20 + (8 * r + c))).2
  let F := fun (x x' : State) => (∃ rs, Kept rs x x') ∧
    bytesAt x'.mem ((vlay p STK σ).A 0 oSB) 34 = bytesAt x.mem ((vlay p STK σ).A 0 oSB) 32 ++
      [BitVec.ofNat 8 c, BitVec.ofNat 8 r] ∧ x'.gpr .r1 = ad
  refine RelCT.seq ((RelCT.wpDep (M := isa) (P := fun x y => Two (vlay p STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p STK σ).A 0 oSB) 32 ∧
      x.gpr .r9 = BitVec.ofNat 32 c ∧ y.gpr .r9 = BitVec.ofNat 32 c ∧
      x.gpr .r10 = BitVec.ofNat 32 r ∧ y.gpr .r10 = BitVec.ofNat 32 r)
    (taint_prog [.r7, .r9, .r10] (fun x y h q hq => ?_) (by native_taint_decide)) (F := F)
    fun x y h => ⟨WP.mono (aSeedG_ok hF h.1.1 h.2.2.1 h.2.2.2.2.1) fun x' ⟨k, b, a, _, _⟩ => ⟨⟨_, k⟩, b, a⟩,
      WP.mono (aSeedG_ok hF h.1.2.1 h.2.2.2.1 h.2.2.2.2.2) fun y' ⟨k, b, a, _, _⟩ => ⟨⟨_, k⟩, b, a⟩⟩).mono
      (fun _ _ h => h)
      (Q' := fun (x y : State) => Two (vlay p STK σ) vWb STK x y ∧
        bytesAt x.mem ((vlay p STK σ).A 0 oSB) 34 = bytesAt y.mem ((vlay p STK σ).A 0 oSB) 34 ∧
        x.gpr .r1 = ad ∧ y.gpr .r1 = ad)
      fun x' y' ⟨_, x, y, ⟨T, e32, _⟩, ⟨⟨_, kx⟩, bx, ax⟩, ⟨⟨_, ky⟩, by', ay⟩⟩ =>
        ⟨⟨T.1.kept kx, T.2.1.kept ky, by rw [kx.sp, ky.sp]; exact T.2.2⟩, by rw [bx, by', e32], ax, ay⟩) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h.1.r7 _ (List.mem_singleton_self _)
    · rw [h.2.2.1, h.2.2.2.1]
    · rw [h.2.2.2.2.1, h.2.2.2.2.2]
  refine RelCT.seq ((RelCT.wpDep (rnK_tr hP.rejNtt (by omega_arith) (name := "vg_mldsa_rej_ntt_poly") (rn_m hF hr hc)
      fun x y h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.2.1, h.2.2.2, h.2.1⟩) (F := fun x x' => ∃ rs, Kept rs x x')
      fun x y h => ⟨rnK_ok hP.rejNtt h.1.1 (by omega_arith) (name := "vg_mldsa_rej_ntt_poly") (rn_m hF hr hc) h.2.2.1
        (Q := fun x' => ∃ rs, Kept rs x x') fun _ k _ _ _ => ⟨_, k⟩,
        rnK_ok hP.rejNtt h.1.2.1 (by omega_arith) (name := "vg_mldsa_rej_ntt_poly") (rn_m hF hr hc) h.2.2.2
        (Q := fun y' => ∃ rs, Kept rs y y') fun _ k _ _ _ => ⟨_, k⟩⟩).mono (fun _ _ h => h)
      (Q' := Two (vlay p STK σ) vWb STK)
      fun _ _ ⟨_, x, y, hp, ⟨_, hx⟩, ⟨_, hy⟩⟩ => ⟨hp.1.1.kept hx, hp.1.2.1.kept hy, by
        rw [hx.sp, hy.sp]; exact hp.1.2.2⟩) ?_
  exact taint7 (fun _ _ h => h) (c := .block and11) (by native_taint_decide)

omit hP hS in
theorem aStep_two {c : Nat} (hc : c < p.ℓ) :
    RelCT isa (fun x y => x.gpr .r9 = BitVec.ofNat 32 c ∧ y.gpr .r9 = BitVec.ofNat 32 c) (aStep p)
      fun _ _ => True := by
  have hl := hF.l
  obtain el : encodable (BitVec.ofNat 32 p.ℓ) = true := enc8 _ (by omega_arith)
  obtain inc : ∀ x : State, x.gpr .r9 = BitVec.ofNat 32 c →
      WP isa (.block [.dp .add .r9 .r9 (.imm 1), .cmp .r9 (.imm (BitVec.ofNat 32 p.ℓ))]) x
        fun x' => x'.z = decide (c + 1 = p.ℓ) := fun x h9 => by
    refine WP.mono (Q := fun x₁ => x₁ = subFlags (x.setReg .r9 (BitVec.ofNat 32 c + 1))
      (BitVec.ofNat 32 c + 1) (BitVec.ofNat 32 p.ℓ)) ?_ fun x₁ e₁ => ?_
    · apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some, h9,
        show encodable (1 : BitVec 32) = true from rfl, el, ite_true, gpr_setReg_self, Option.some.injEq,
        exists_eq_left']
    subst e₁
    show (BitVec.ofNat 32 c + 1 - BitVec.ofNat 32 p.ℓ == 0) = _
    rw [show BitVec.ofNat 32 c + 1 = BitVec.ofNat 32 (c + 1) by rw [BitVec.ofNat_add]; rfl,
      cmp_z _ _ (by omega_arith), toNat_ofNat32 (by omega_arith)]
  unfold aStep
  refine RelCT.seq (R := fun (x y : State) => x.z = y.z) (RelCT.mono (RelCT.wpDep (M := isa) (relct_noMem rfl)
    (P := fun (x y : State) => x.gpr .r9 = BitVec.ofNat 32 c ∧ y.gpr .r9 = BitVec.ofNat 32 c)
    (F := fun (_ x' : State) => x'.z = decide (c + 1 = p.ℓ)) fun x y h => ⟨inc x h.1, inc y h.2⟩)
    (fun _ _ h => h) fun _ _ ⟨_, _, _, _, hx, hy⟩ => by rw [hx, hy]) ?_
  exact RelCT.seq (RelCT.ite (fun x y h => by show some x.z = some y.z; rw [h]) (relct_noMem rfl) (relct_noMem rfl))
    (relct_noMem rfl)

theorem aEntry_piece {i : Nat} (hi : i < p.k * p.ℓ) :
    VPiece p STK (VSi p STK i) (fun σ s => VS p STK (i / p.ℓ) (i % p.ℓ + 1) σ s ∧
      s.gpr .r9 = BitVec.ofNat 32 (i % p.ℓ) ∧ s.gpr .r10 = BitVec.ofNat 32 (i / p.ℓ)) (aEntry P) := by
  have hl := hF.l
  obtain hr : i / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  obtain hc : i % p.ℓ < p.ℓ := Nat.mod_lt _ (by omega_arith)
  exact ⟨fun _ _ _ h => aEntry_ok hP hF hS hr hc h.1 h.2.1 h.2.2,
    rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p STK σ).A 0 oSB) 32 ∧
      x.gpr .r9 = BitVec.ofNat 32 (i % p.ℓ) ∧ y.gpr .r9 = BitVec.ofNat 32 (i % p.ℓ) ∧
      x.gpr .r10 = BitVec.ofNat 32 (i / p.ℓ) ∧ y.gpr .r10 = BitVec.ofNat 32 (i / p.ℓ))
      (RelCT.exists_ fun σ => aEntry_two hP hF hS hr hc σ) fun σ₁ _ _ _ _ _ pub h₁ h₂ =>
        ⟨σ₁, vc_twoL pub h₁.1.vb.vc h₂.1.vb.vc, by rw [h₁.1.rho, vlay_pub pub, h₂.1.rho, pub.2.2.2.2.2.1],
          h₁.2.1, h₂.2.1, h₁.2.2, h₂.2.2⟩⟩

omit hP hS in
theorem aStep_piece {i : Nat} (hi : i < p.k * p.ℓ) :
    VPiece p STK (fun σ s => VS p STK (i / p.ℓ) (i % p.ℓ + 1) σ s ∧
      s.gpr .r9 = BitVec.ofNat 32 (i % p.ℓ) ∧ s.gpr .r10 = BitVec.ofNat 32 (i / p.ℓ))
      (fun σ s => VSi p STK (i + 1) σ s ∧ s.z = decide (i + 1 = p.k * p.ℓ)) (aStep p) :=
  ⟨fun _ _ _ h => aStep_ok hF hi h.1 h.2.1 h.2.2,
    rel_of (Q := fun x y => x.gpr .r9 = BitVec.ofNat 32 (i % p.ℓ) ∧ y.gpr .r9 = BitVec.ofNat 32 (i % p.ℓ))
      (aStep_two hF (Nat.mod_lt _ (by have := hF.l; omega_arith))) fun _ _ _ _ _ _ _ h₁ h₂ => ⟨h₁.2.1, h₂.2.1⟩⟩

/-- The entries of `Â`, by the loop. -/
theorem rows_piece : VPiece p STK (VS p STK 0 0) (VS p STK p.k 0) (aLoop P p) := by
  have hl := hF.l; have hk := hF.k
  unfold aLoop
  refine Piece.seq (J := VSi p STK 0) ⟨fun σ s _ h => ?_, rel_of (relct_noMem rfl) fun _ _ _ _ _ _ _ _ _ => trivial⟩ ?_
  · refine WP.mono (Q := fun s' => s' = (s.setReg .r9 0).setReg .r10 0) (by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some,
        show encodable (0 : BitVec 32) = true from rfl, ite_true, Option.some.injEq, exists_eq_left']) fun s' e => ?_
    subst e
    dsimp only [VSi]
    rw [Nat.zero_div, Nat.zero_mod]
    exact ⟨h.congr (by simp [gpr_setReg]) (by simp [gpr_setReg]) (by simp [gpr_setReg]) (by simp [gpr_setReg])
      (by simp [gpr_setReg]) (by simp [gpr_setReg]) rfl rfl rfl rfl, by simp [gpr_setReg], by simp [gpr_setReg]⟩
  refine Piece.mono (Piece.loopN (I := VSi p STK) (p.k * p.ℓ) (Nat.mul_pos (by omega_arith) (by omega_arith))
    fun i hi => (aEntry_piece hP hF hS hi).seq (aStep_piece hF hi)) (fun _ _ _ h => h) fun σ s _ h => ?_
  have h1 := h.1
  rwa [Nat.mul_div_cancel _ (show 0 < p.ℓ by omega_arith), Nat.mul_mod_left] at h1

end

end VG.Proof.MlDsa.Arm.Verify

end

/-!
# ML-DSA verification on 32-bit ARM: after the samplers

Once the samplers are done, with `Â` and `c` in memory as `A'` and `cc` and
`r11` as `R`, the rest of the function computes `w′₁` from them, whatever they
are (`KC5`): the first `nz` of `z` in the NTT domain, `c` in it or not, and
the first `nr` rows of `w′₁` packed to `B`. Here: `ẑ[j] = NTT(z[j])` and `ĉ =
NTT(c)` (`nttZ_piece`, `nttC_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Verify

open VG VG.Arm VG.Arm.RegUpd VG.Proof.MlKem.Arm
open VG.Proof.MlDsa.Arm.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv Callee ip_ok ip_tr
  polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD)
open VG.Impl.MlDsa.Arm.Verify
open VG.Spec.MlDsa (Params toRq ntt simpleBitPack)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ zHat w1Row)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

/-- What the samplers give, with `R` their result: `A'` and `cc` those of the
standard for some bounds if `R` is 1, and a sampler failing within the least
bounds if 0. -/
def Gd (p : Params) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly) (R : BitVec 32) : Prop :=
  ∃ q : Bool, R = flag q ∧
    (q = true → (∀ r < p.k, ∀ s' < p.ℓ, ∃ b : Nat,
      Spec.MlDsa.rejNTTPoly b (Proof.MlDsa.Verify.aSeed (pkOf p σ) r s') = some (A' r s')) ∧
      ∃ b : Nat, (Spec.MlDsa.sampleInBall p.τ b (Proof.MlDsa.Verify.vCt p (sgOf p σ))).map toRq = some cc) ∧
    (q = false → (∃ r < p.k, ∃ s' < p.ℓ, Spec.MlDsa.rejNTTPoly Spec.MlDsa.minBounds.rejNTT
      (Proof.MlDsa.Verify.aSeed (pkOf p σ) r s') = none) ∨
      Spec.MlDsa.sampleInBall p.τ Spec.MlDsa.minBounds.ball (Proof.MlDsa.Verify.vCt p (sgOf p σ)) = none)

/-- After the samplers: `w′₁` from `A'` and `cc`, so far. -/
structure KC5 (p : Params) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool Spec.MlDsa.n)) (R : BitVec 32) (nz : Nat) (nc : Bool) (nr : Nat) (s : State) : Prop where
  vc : VC p STK σ s
  hh : hintOf p σ = some h
  hint : HintIs s.mem ((vlay p STK σ).A 0 (oP 0)) p.k h
  a : ∀ r < p.k, ∀ s' < p.ℓ, PolyIs s.mem (aA p STK σ r s') (A' r s')
  z : ∀ i < p.ℓ, PolyIs s.mem ((vlay p STK σ).A 0 (oP (8 + i)))
    (if i < nz then zHat p (sgOf p σ) i else toRq (vZ p (sgOf p σ) i))
  c : PolyIs s.mem ((vlay p STK σ).A 0 (oP 15)) (if nc then ntt cc else cc)
  rows : ∀ r < nr, bytesAt s.mem ((vlay p STK σ).A 0 (oB + w1Len p * r)) (w1Len p) =
    simpleBitPack (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r) (w1Max p)
  r11 : s.gpr .r11 = R
  gd : Gd p σ A' cc R

/-- A part that writes `W` keeps what `KC5` says of the polynomials it does not write. -/
structure K5Chk (p : Params) (STK : Nat) (nr : Nat) (W : List (Nat × Nat × Nat)) : Prop where
  vc : vcChk p STK W = true
  hint : sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true
  a : ∀ r < p.k, ∀ s' < p.ℓ, sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP (20 + 8 * r + s'), 1024) W = true
  z : ∀ i < p.ℓ, sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true
  c : sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP 15, 1024) W = true
  rows : ∀ r < nr, sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oB + w1Len p * r, w1Len p) W = true

/-- Proves a `K5Chk`, in each case of `w1Len`. -/
tactic_template "k5chk " hF:term:max : tactic => `(tactic| (
      rcases ($hF).w1l with hw1 | ⟨hw1, _⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> vsep $hF [vcChk, hw1]))

theorem sepAll_append {sz : List Nat} {a : Nat × Nat × Nat} {W₁ W₂ : List (Nat × Nat × Nat)}
    (h₁ : sepAll sz a W₁ = true) (h₂ : sepAll sz a W₂ = true) : sepAll sz a (W₁ ++ W₂) = true := by
  simp only [sepAll, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁, h₂⟩

theorem vcChk_append {p : Params} {STK : Nat} {W₁ W₂ : List (Nat × Nat × Nat)} (h₁ : vcChk p STK W₁ = true)
    (h₂ : vcChk p STK W₂ = true) : vcChk p STK (W₁ ++ W₂) = true := by
  simp only [vcChk, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨sepAll_append h₁.1.1.1.1 h₂.1.1.1.1, h₁.1.1.1.2, h₂.1.1.1.2⟩, sepAll_append h₁.1.1.2 h₂.1.1.2⟩,
    sepAll_append h₁.1.2 h₂.1.2⟩, sepAll_append h₁.2 h₂.2⟩

/-- The checks of two parts of writes, for both. -/
theorem K5Chk.append {p : Params} {STK nr : Nat} {W₁ W₂ : List (Nat × Nat × Nat)} (h₁ : K5Chk p STK nr W₁)
    (h₂ : K5Chk p STK nr W₂) : K5Chk p STK nr (W₁ ++ W₂) :=
  ⟨vcChk_append h₁.vc h₂.vc, sepAll_append h₁.hint h₂.hint,
    fun r hr s hs => sepAll_append (h₁.a r hr s hs) (h₂.a r hr s hs), fun i hi => sepAll_append (h₁.z i hi) (h₂.z i hi),
    sepAll_append h₁.c h₂.c, fun r hr => sepAll_append (h₁.rows r hr) (h₂.rows r hr)⟩

/-! `K5Chk` of the writes of a part, from those of each region, each proved once for
any region (`k5chk` on a literal list of writes costs seconds). -/

theorem K5Chk.nil {p : Params} (_ : VFacts p) {STK nr : Nat} (_ : nr ≤ p.k) : K5Chk p STK nr [] :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem K5Chk.stk {p : Params} (hF : VFacts p) {STK nr : Nat} (hnr : nr ≤ p.k) : K5Chk p STK nr [(1, 0, STK)] := by
  k5chk hF

/-- A write to `scratch` apart from what `KC5` holds. -/
theorem K5Chk.c0 {p : Params} (hF : VFacts p) {STK nr : Nat} (hnr : nr ≤ p.k) {o n : Nat}
    (h1 : o + n ≤ 840 ∨ 876 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o) (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o)
    (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 20) : K5Chk p STK nr [(0, o, n)] := by
  simp only [oB, oP] at h2 h3 h4 h5
  rcases hF.w1l with hw1 | ⟨hw1, _⟩ <;> rw [hw1] at h2 <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> vsep hF [vcChk, hw1]

theorem K5Chk.cons_c0 {p : Params} (hF : VFacts p) {STK nr : Nat} (hnr : nr ≤ p.k) {o n : Nat}
    {W : List (Nat × Nat × Nat)}
    (h1 : o + n ≤ 840 ∨ 876 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 20) (h : K5Chk p STK nr W) :
    K5Chk p STK nr ((0, o, n) :: W) := by
  have : w1Len p * nr ≤ 1024 := by
    have := Nat.mul_le_mul_left (w1Len p) hnr; rw [Nat.mul_comm (w1Len p) p.k] at this; have := hF.w1; omega
  exact (K5Chk.c0 hF hnr h1 (by omega_using [h2, this]) h3 h4 h5).append (W₁ := [_]) h

theorem K5Chk.cons_stk {p : Params} (hF : VFacts p) {STK nr : Nat} (hnr : nr ≤ p.k) {W : List (Nat × Nat × Nat)}
    (h : K5Chk p STK nr W) : K5Chk p STK nr ((1, 0, STK) :: W) :=
  (K5Chk.stk hF hnr).append (W₁ := [_]) h

/-- Proves a `K5Chk` of writes to `scratch` and the stack, with `hnr : nr ≤ p.k`. -/
tactic_template "k5chks " hF:term:max hnr:term:max : tactic => `(tactic| (
                   repeat' (first
                     | with_reducible exact VG.Proof.MlDsa.Arm.Verify.K5Chk.nil $hF $hnr
                     | apply VG.Proof.MlDsa.Arm.Verify.K5Chk.cons_stk $hF $hnr
                     | apply VG.Proof.MlDsa.Arm.Verify.K5Chk.cons_c0 $hF $hnr)
                   all_goals (
                     have := ($hF).w1.1; have := ($hF).k; have := ($hF).l
                     try simp only [VG.Impl.MlDsa.Arm.Verify.oP, VG.Impl.MlDsa.Arm.Verify.oB, VG.Impl.MlDsa.Arm.Verify.oSS,
                       VG.Impl.MlDsa.Arm.Verify.oCT]
                     omega_arith)))

theorem KC5.keep {p : Params} (hF : VFacts p) {STK : Nat} {σ : State} {A' : Nat → Nat → Spec.MlDsa.Poly}
    {cc : Spec.MlDsa.Poly} {h : List (Vector Bool Spec.MlDsa.n)} {R : BitVec 32} {nz : Nat} {nc : Bool} {nr : Nat}
    {s s' : State} (hk5 : KC5 p STK σ A' cc h R nz nc nr s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((vlay p STK σ).RL W) s s') (hc : K5Chk p STK nr W) : KC5 p STK σ A' cc h R nz nc nr s' := by
  have hL := hk5.vc.site.ok
  have hle : w1Len p ≤ 2 ^ 64 := by rcases hF.w1l with e | ⟨e, _⟩ <;> omega_using [e]
  exact ⟨hk5.vc.keep hk hc.vc, hk5.hh, hintIs_keepW hL hk.frame hc.hint (by decide) (by have := hF.k; omega_using [this]) hk5.hint,
    fun r hr s' hs' => polyIs_keepW hL hk.frame (hc.a r hr s' hs') (by decide) rfl (hk5.a r hr s' hs'),
    fun i hi => polyIs_keepW hL hk.frame (hc.z i hi) (by decide) rfl (hk5.z i hi),
    polyIs_keepW hL hk.frame hc.c (by decide) rfl hk5.c,
    fun r hr => by rw [bytes_keepW hL hk.frame (hc.rows r hr) (by decide) hle]; exact hk5.rows r hr,
    (hk.cs .r11 (by decide) (by decide)).trans hk5.r11, hk5.gd⟩

/-- The states of `compute` with `nz`, `nc` and `nr`, for some `A'`, `cc`, `h` and `R`. -/
abbrev KX (p : Params) (STK : Nat) (nz : Nat) (nc : Bool) (nr : Nat) (σ s : State) : Prop :=
  ∃ A' cc h R, KC5 p STK σ A' cc h R nz nc nr s

/-! ## The NTTs of `z` and `c` -/

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p) {STK : Nat} (hS : S + 8 ≤ STK)
include hP hF hS

theorem nttZ_ok {j : Nat} (hj : j < p.ℓ) {σ : State} {A' cc h R} {s : State}
    (hk5 : KC5 p STK σ A' cc h R j false 0 s) : WP isa (nttAt P (pZ j)) s (KC5 p STK σ A' cc h R (j + 1) false 0) := by
  have hk := hF.k; have hl := hF.l
  have hs := hk5.vc.site
  have hL := hs.ok
  have hz := hk5.z j hj
  rw [ifn (Nat.lt_irrefl j)] at hz
  unfold nttAt
  refine ip_ok (t := ntt) hP.ntt hs (by omega_using [hS]) (f := pZ j) (w := sc oSS) ⟨rfl, by vsep hF⟩ ⟨rfl, by vsep hF⟩
    (show ix Reg.r7 ∈ vWb by decide) (show ix Reg.r7 ∈ vWb by decide) (by vsep hF) hz.1 fun s' k' hb => ?_
  refine ⟨hk5.vc.keep k' (by vsep hF [vcChk]), hk5.hh,
    hintIs_keepW hL k'.frame (by vsep hF) (by decide) (by omega_using [hk]) hk5.hint,
    fun r hr s' hs' => polyIs_keepW hL k'.frame (by vsep hF) (by decide) rfl (hk5.a r hr s' hs'),
    fun i hi => ?_, polyIs_keepW hL k'.frame (by vsep hF) (by decide) rfl hk5.c,
    fun _ h => absurd h (Nat.not_lt_zero _), (k'.cs .r11 (by decide) (by decide)).trans hk5.r11, hk5.gd⟩
  by_cases e : i = j
  · subst e
    rw [ifp (Nat.lt_succ_self _)]
    show PolyIs s'.mem (lpa (vlay p STK σ) (pZ i)) _
    have e2 : polyAt s.mem (lpa (vlay p STK σ) (pZ i)) = _ := hz.2
    rw [e2] at hb
    exact hb
  · have := polyIs_keepW hL k'.frame (i := 0) (o := oP (8 + i)) (by vsep hF) (by decide) rfl (hk5.z i hi)
    by_cases hlt : i < j
    · rwa [ifp hlt, ← ifp (show i < j + 1 by omega_using [hlt]) (zHat p (sgOf p σ) i) (toRq (vZ p (sgOf p σ) i))] at this
    · rwa [ifn hlt, ← ifn (show ¬ i < j + 1 by omega_using [e, hlt]) (zHat p (sgOf p σ) i) (toRq (vZ p (sgOf p σ) i))] at this

theorem nttZ_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p STK (KX p STK j false 0) (KX p STK (j + 1) false 0) (nttAt P (pZ j)) := by
  have hl := hF.l
  refine ⟨fun _ _ _ ⟨A', cc, h, R, hk5⟩ => WP.mono (nttZ_ok hP hF hS hj hk5) fun _ h' => ⟨A', cc, h, R, h'⟩, ?_⟩
  unfold nttAt
  refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
    Reduced x.mem (lpa (vlay p STK σ) (pZ j)) ∧ Reduced y.mem (lpa (vlay p STK σ) (pZ j)))
    (RelCT.exists_ fun σ => ip_tr (t := ntt) hP.ntt (by omega_using [hS]) (f := pZ j) (w := sc oSS)
      (⟨rfl, by vsep hF⟩ : PtrIn (vlay p STK σ) (pZ j) 1024) ⟨rfl, by vsep hF⟩ (show ix Reg.r7 ∈ vWb by decide)
      (show ix Reg.r7 ∈ vWb by decide) (by vsep hF) fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
    fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ?_
  have r₂ : Reduced _ (lpa (vlay p STK _) (pZ j)) := (h₂.z j hj).1
  rw [← vlay_pub pub] at r₂
  exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, (h₁.z j hj).1, r₂⟩

theorem nttC_ok {σ : State} {A' cc h R} {s : State} (hk5 : KC5 p STK σ A' cc h R p.ℓ false 0 s) :
    WP isa (nttAt P pC) s (KC5 p STK σ A' cc h R p.ℓ true 0) := by
  have hk := hF.k; have hl := hF.l
  have hs := hk5.vc.site
  have hL := hs.ok
  unfold nttAt
  refine ip_ok (t := ntt) hP.ntt hs (by omega_using [hS]) (f := pC) (w := sc oSS) ⟨rfl, by vsep hF⟩ ⟨rfl, by vsep hF⟩
    (show ix Reg.r7 ∈ vWb by decide) (show ix Reg.r7 ∈ vWb by decide) (by vsep hF) hk5.c.1 fun s' k' hb => ?_
  refine ⟨hk5.vc.keep k' (by vsep hF [vcChk]), hk5.hh,
    hintIs_keepW hL k'.frame (by vsep hF) (by decide) (by omega_using [hk]) hk5.hint,
    fun r hr s' hs' => polyIs_keepW hL k'.frame (by vsep hF) (by decide) rfl (hk5.a r hr s' hs'),
    fun i hi => polyIs_keepW hL k'.frame (by vsep hF) (by decide) rfl (hk5.z i hi), ?_,
    fun _ h => absurd h (Nat.not_lt_zero _), (k'.cs .r11 (by decide) (by decide)).trans hk5.r11, hk5.gd⟩
  show PolyIs s'.mem (lpa (vlay p STK σ) pC) _
  have e2 : polyAt s.mem (lpa (vlay p STK σ) pC) = cc := hk5.c.2
  rw [e2] at hb
  exact hb

theorem nttC_piece : VPiece p STK (KX p STK p.ℓ false 0) (KX p STK p.ℓ true 0) (nttAt P pC) := by
  refine ⟨fun _ _ _ ⟨A', cc, h, R, hk5⟩ => WP.mono (nttC_ok hP hF hS hk5) fun _ h' => ⟨A', cc, h, R, h'⟩, ?_⟩
  unfold nttAt
  refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
    Reduced x.mem (lpa (vlay p STK σ) pC) ∧ Reduced y.mem (lpa (vlay p STK σ) pC))
    (RelCT.exists_ fun σ => ip_tr (t := ntt) hP.ntt (by omega_using [hS]) (f := pC) (w := sc oSS)
      (⟨rfl, by vsep hF⟩ : PtrIn (vlay p STK σ) pC 1024) ⟨rfl, by vsep hF⟩ (show ix Reg.r7 ∈ vWb by decide)
      (show ix Reg.r7 ∈ vWb by decide) (by vsep hF) fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
    fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ?_
  have r₂ : Reduced _ (lpa (vlay p STK _) pC) := h₂.c.1
  rw [← vlay_pub pub] at r₂
  exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, h₁.c.1, r₂⟩

end

end VG.Proof.MlDsa.Arm.Verify
