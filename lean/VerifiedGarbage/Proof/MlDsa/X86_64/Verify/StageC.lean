module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify
public import VerifiedGarbage.Proof.MlDsa.Verify.Spec
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Control
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CallPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.PrimsOk
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Top
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.X86_64.Round
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Blocks
public import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.Arith.DotSum
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Flag

/-! ### `MlDsa.X86_64.Verify.StageA`, which this module and modules that import it used -/

section

/-! ### `MlDsa.X86_64.Verify.StageZ`, which this module and modules that import it used -/

section

/-!
# ML-DSA verification on x86-64: the hint and `z`

`HintIs` the hint of the signature, and `r15` whether it is well formed
(`hint_ok`); then, if it is, `z[i]` (polynomial `9 + i`) and `r15` whether
each norm so far is small (`zOne_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt)

/-- The `len` bytes at offset `off` of the signature. -/
theorem T.sigSlice {p : Params} {σ s : State} (h : T p σ s) {off len : Nat} (hl : off + len ≤ p.sigLen) :
    bytesAt s.mem (pa s (.r13, off)) len = ((vSig p σ).drop off).take len := by
  rw [← h.sig, pa, pa, BitVec.add_zero, Proof.MlKem.bytesAt_slice _ _ hl]

theorem T.pkSlice {p : Params} {σ s : State} (h : T p σ s) {off len : Nat} (hl : off + len ≤ p.pkLen) :
    bytesAt s.mem (pa s (.r14, off)) len = ((vPk p σ).drop off).take len := by
  rw [← h.pk, pa, pa, BitVec.add_zero, Proof.MlKem.bytesAt_slice _ _ hl]

/-! ## The hint -/

/-- After the hint: `r15` whether it is well formed, and the hint. -/
def S1 (p : Params) (σ s : State) : Prop :=
  T p σ s ∧ match vHint p (vSig p σ) with
    | some h => s.gpr .r15 = flag True ∧ HintIs s.mem (pa s (pH 0)) p.k h
    | none => s.gpr .r15 = flag False

/-- The facts about the parameters the hint needs. -/
def hintChk (p : Params) : Bool :=
  huChk (vB p) (vW p) (.r13, oHint p) (p.ω + p.k) (pH 0) (256 * p.k) &&
    tChk p [(pH 0, 256 * p.k * 4)] && decide (HuPar (p.ω + p.k) p.ω (256 * p.k)) &&
    decide (oHint p + (p.ω + p.k) ≤ p.sigLen)

theorem hintChk_all : ∀ p ∈ params, hintChk p = true := by decide +kernel

theorem hint_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ s : State} (hv : VPre p σ)
    (h : T p σ s) : WP isa (hint P p) s (S1 p σ) := by
  have hc := hintChk_all p hp
  simp only [hintChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have L := h.lay hp hv
  unfold hint
  refine WP.seq (WP.mono (hintUnpackAt_ok C.hintUnpack L c3 c1) fun s₁ ⟨hP₁, _, hq₁⟩ => ?_)
  have h₁ := h.step hp hv hP₁ c2
  refine WP.mono (mov15_ok s₁) fun s₂ ⟨⟨h15, hm₂⟩, k₂⟩ => ?_
  have hP₂ : PPostB s₁ s₂ [] := postB_of_keep k₂ (by decide) (by rw [hm₂]; exact Frame.refl _ _)
  refine ⟨h₁.step hp hv hP₂ (tChk_nil p hp), ?_⟩
  rw [h.sigSlice c4, show p.ω + p.k - p.ω = p.k by omega_using []] at hq₁
  have e : pa s₂ (pH 0) = pa s (pH 0) := by rw [hP₂.pa (by decide), hP₁.pa (by decide)]
  have hv' : vHint p (vSig p σ) = hintBitUnpack p.ω p.k (((vSig p σ).drop (oHint p)).take (p.ω + p.k)) := rfl
  rw [hv']
  revert hq₁
  generalize hintBitUnpack p.ω p.k (((vSig p σ).drop (oHint p)).take (p.ω + p.k)) = H
  cases H with
  | some hh =>
    intro ⟨hr, hH⟩
    simp only [res] at hr
    refine ⟨by rw [h15, hr]; rfl, ?_⟩
    rw [e, hm₂]; exact hH
  | none =>
    intro hr
    simp only [res] at hr
    show s₂.gpr .r15 = flag False
    rw [h15, hr]; rfl


/-! ## `z` -/

/-- After `z[0], …, z[j - 1]`, with the hint `h`. -/
structure S2 (p : Params) (h : List (Vector Bool n)) (j : Nat) (σ s : State) : Prop where
  t : T p σ s
  hint : HintIs s.mem (pa s (pH 0)) p.k h
  z : ∀ i < j, PolyIs s.mem (pa s (pZ i)) (toRq (vZ p (vSig p σ) i))
  r15 : s.gpr .r15 = flag (∀ i < j, normRq [toRq (vZ p (vSig p σ) i)] < p.γ₁ - p.β)

/-- The facts about the parameters `z[i]` needs. -/
def zChk (p : Params) (i : Nat) : Bool :=
  buChk (vB p) (vW p) (.r13, p.ctildeLen + lenZ p * i) (lenZ p) (pZ i) &&
    decide ((p.γ₁ - 1, p.γ₁) ∈ bitPackParams) && decide (lenZ p = 32 * bitlen (p.γ₁ - 1 + p.γ₁)) &&
    decide (p.ctildeLen + lenZ p * i + lenZ p ≤ p.sigLen) && tChk p [(pZ i, 1024)] &&
    keepB (vB p) [(pZ i, 1024)] (pH 0) (1024 * p.k) &&
    (List.range i).all (fun i' => keepB (vB p) [(pZ i, 1024)] (pZ i') 1024) && nlChk (vB p) (pZ i) &&
    decide (p.γ₁ - p.β < 2 ^ 31)

theorem zChk_all : ∀ p ∈ params, ∀ i < p.ℓ, zChk p i = true := by decide +kernel

theorem zOne_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {i : Nat} (hi : i < p.ℓ) {s : State} (hs : S2 p h i σ s) :
    WP isa (zOne P p i) s (S2 p h (i + 1) σ) := by
  have hc := zChk_all p hp i hi
  simp only [zChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hc
  have L := hs.t.lay hp hv
  unfold zOne
  refine WP.seq (WP.mono (bitUnpackAt_ok C.bitUnpack L c2 c3 c1) fun s₁ ⟨hP₁, h15₁, hq₁⟩ => ?_)
  have t₁ := hs.t.step hp hv hP₁ c5
  have L₁ := t₁.lay hp hv
  rw [hs.t.sigSlice c4] at hq₁
  have e₁ : pa s₁ (pZ i) = pa s (pZ i) := hP₁.pa (show Reg.rbx ∈ bases by decide)
  rw [← e₁] at hq₁
  refine WP.seq (WP.mono (normLtAt_ok C.normLt L₁ c9 c8 hq₁.1) fun s₂ ⟨hP₂, h15₂, hr₂⟩ => ?_)
  have t₂ := t₁.step hp hv hP₂ (tChk_nil p hp)
  refine WP.mono (and15_ok s₂) fun s₃ ⟨⟨h15₃, hm₃⟩, k₃⟩ => ?_
  have hP₃ : PPostB s₂ s₃ [] := postB_of_keep k₃ (by decide) (by rw [hm₃]; exact Frame.refl _ _)
  have hP₂₃ : PPostB s₁ s₃ [] := PPostB.trans hP₂ hP₃ (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
  refine ⟨t₂.step hp hv hP₃ (tChk_nil p hp), ?_, fun i' hi' => ?_, ?_⟩
  · exact L₁.keepHint hP₂₃ (keepB_nil c6) (L.keepHint hP₁ c6 hs.hint)
  · rcases (by omega_using [hi'] : i' < i ∨ i' = i) with hi' | rfl
    · exact L₁.keepPoly hP₂₃ (keepB_nil (c7 i' hi')) (L.keepPoly hP₁ (c7 i' hi') (hs.z i' hi'))
    · exact L₁.keepPoly hP₂₃ (keepB_nil_of (show Reg.rbx ∈ bases by decide) c8) hq₁
  · rw [h15₃, h15₂, h15₁, hs.r15]
    have hr : res s₂ = 1 ∨ res s₂ = 0 := by
      rw [hr₂]
      by_cases hh : normRq [polyAt s₁.mem (pa s₁ (pZ i))] < p.γ₁ - p.β
      · left; rw [ifp hh]
      · right; rw [ifn hh]
    rw [and_flag hr]
    have hq2 : polyAt s₁.mem (pa s₁ (pZ i)) = toRq (vZ p (vSig p σ) i) := hq₁.2
    refine flag_congr ⟨fun ⟨h1, h2⟩ i' hi' => ?_, fun h1 => ⟨fun i' hi' => h1 i' (by omega_using [hi']), ?_⟩⟩
    · rcases (by omega_using [hi'] : i' < i ∨ i' = i) with hi' | rfl
      · exact h1 i' hi'
      · rw [hr₂, hq2] at h2
        by_contra hn; rw [ifn hn] at h2; cases h2
    · rw [hr₂, hq2, ifp (h1 i (by omega_using []))]

end VG.Proof.MlDsa.X86_64.Verify

end

end

/-!
# ML-DSA verification on x86-64: the samplers

`ρ` to `SB` and `SB8`; each entry `Â[r, s]` (number `ℓr + s`) sampled from
`ρ ‖ s ‖ r`, eight at a time (`aGrp_ok`), of those that are sampled before the
rows (`matrixStart_ok`), and `c` (`ballStage_ok`), each reduced, and `r15` 1
only if every sampler succeeded, with their outputs (`S3`, `S4`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt vRho aSeed)

/-! ## The seed -/

theorem seed_bytes (m : Mem) (A : Addr) (b1 b2 : Byte) :
    bytesAt ((m.writeW (A + BitVec.ofNat 64 32) b1).writeW (A + BitVec.ofNat 64 33) b2) A 34 =
      bytesAt m A 32 ++ [b1] ++ [b2] := by
  refine Proof.MlKem.bytesAt_eq (by simp [Proof.MlKem.bytesAt_length]) fun i hi => ?_
  rw [VG.WriteBytes.writeW8_apply, VG.WriteBytes.writeW8_apply]
  rcases (by omega_arith : i < 32 ∨ i = 32 ∨ i = 33) with h | rfl | rfl
  · have n1 : A + BitVec.ofNat 64 i ≠ A + BitVec.ofNat 64 33 := by intro e; bv_omega
    have n2 : A + BitVec.ofNat 64 i ≠ A + BitVec.ofNat 64 32 := by intro e; bv_omega
    rw [ifn n1, ifn n2]
    simp [List.getElem_append_left, Proof.MlKem.bytesAt_getElem, h, Proof.MlKem.bytesAt_length]
  · have n1 : A + BitVec.ofNat 64 32 ≠ A + BitVec.ofNat 64 33 := by intro e; bv_omega
    rw [ifn n1, ifp rfl]
    simp [Proof.MlKem.bytesAt_length]
  · rw [ifp rfl]
    simp [Proof.MlKem.bytesAt_length]

theorem integerToBytes_one (x : Nat) : integerToBytes x 1 = [BitVec.ofNat 8 x] := by
  simp [integerToBytes]


/-! ## `Â` -/

/-- Entry `(r', c')` of `Â`, number `l r' + c'` in rows of `l` entries, is sampled before entry `e`. -/
def Done (l e r' c' : Nat) : Prop := l * r' + c' < e

theorem rc_eq {l r c e : Nat} (hc : c < l) (h : l * r + c = e) : r = e / l ∧ c = e % l := by
  have hl : 0 < l := by omega_arith
  subst h
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem pA_eq (l r c : Nat) : pA l r c = pS (20 + (l * r + c)) := by
  show pS (20 + l * r + c) = _
  rw [Nat.add_assoc]

theorem l_pos : ∀ p ∈ params, 0 < p.ℓ := by decide

/-- Entry `e < kℓ` is `Â[e / ℓ, e mod ℓ]`. -/
theorem entry_lt {p : Params} (hp : p ∈ params) {e : Nat} (he : e < p.k * p.ℓ) : e / p.ℓ < p.k ∧ e % p.ℓ < p.ℓ :=
  ⟨(Nat.div_lt_iff_lt_mul (l_pos p hp)).mpr he, Nat.mod_lt _ (l_pos p hp)⟩

theorem done_all {p : Params} {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) : Done p.ℓ (p.k * p.ℓ) r c := by
  unfold Done
  have := Nat.mul_le_mul_left p.ℓ (show r + 1 ≤ p.k by omega_arith)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p.ℓ p.k] at this
  omega_arith

/-- After the first `e` entries of `Â`, with the hint `h`. -/
structure S3 (p : Params) (h : List (Vector Bool n)) (e : Nat) (σ st : State) : Prop where
  t : T p σ st
  hint : HintIs st.mem (pa st (pH 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs st.mem (pa st (pZ i)) (toRq (vZ p (vSig p σ) i))
  rho4 : ∀ k < 8, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  red : ∀ r' < p.k, ∀ c' < p.ℓ, Done p.ℓ e r' c' → Reduced st.mem (pa st (pA p.ℓ r' c'))
  ok : ∃ q : Bool, st.gpr .r15 = flag (q = true) ∧
    (q = true → ∀ r' < p.k, ∀ c' < p.ℓ, Done p.ℓ e r' c' →
      ∃ b : Bounds, rejNTTPoly b.rejNTT (aSeed (vPk p σ) r' c') = some (polyAt st.mem (pa st (pA p.ℓ r' c')))) ∧
    (q = false → ∃ r' < p.k, ∃ c' < p.ℓ, Done p.ℓ e r' c' ∧ rejNTTPoly minBounds.rejNTT (aSeed (vPk p σ) r' c') = none)

/-- The two bytes of seed `j` of `SB8`. -/
abbrev wsS (j : Nat) : List (Ptr × Nat) := [(sc (oSB8 + 34 * j + 32), 1), (sc (oSB8 + 34 * j + 33), 1)]

/-- A state keeps what `S3` says across a piece that writes `ws`. -/
def keepChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  tChk p ws && keepB (vB p) ws (pH 0) (1024 * p.k) && (List.range p.ℓ).all (fun i => keepB (vB p) ws (pZ i) 1024)

/-- The slot of entry `e` lies apart from what the entries after it write but their own slots. -/
def slotKeep (p : Params) (e : Nat) : Bool :=
  inB (vB p) (pS (20 + e)) 1024 && keepB (vB p) [(sc (oR8 p), 9216)] (pS (20 + e)) 1024 &&
    (List.range 8).all (fun j => keepB (vB p) (wsS j) (pS (20 + e)) 1024)

theorem slotKeep_all : ∀ p ∈ params, ∀ e < p.k * p.ℓ, slotKeep p e = true := by decide +kernel

/-- The entries done before `e` are kept by the writes of seed `j`'s bytes. -/
theorem keep_slot_done {p : Params} (hp : p ∈ params) {e j r' c' : Nat} (hj : j < 8) (he : e ≤ p.k * p.ℓ)
    (hd : Done p.ℓ e r' c') : keepB (vB p) (wsS j) (pA p.ℓ r' c') 1024 = true := by
  unfold Done at hd
  have hk := slotKeep_all p hp _ (show p.ℓ * r' + c' < p.k * p.ℓ by omega_arith)
  simp only [slotKeep, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
  rw [pA_eq]
  exact hk.2 j hj

/-- The entries done before the eight from `e` are kept by their sampling. -/
theorem keep_grp_done {p : Params} (hp : p ∈ params) {e r' c' : Nat} (he : e ≤ p.k * p.ℓ)
    (hin : inB (vB p) (pS (20 + e)) 8192 = true) (hd : Done p.ℓ e r' c') :
    keepB (vB p) [(pS (20 + e), 8192), (sc (oR8 p), 9216)] (pA p.ℓ r' c') 1024 = true := by
  unfold Done at hd
  have hk := slotKeep_all p hp _ (show p.ℓ * r' + c' < p.k * p.ℓ by omega_arith)
  simp only [slotKeep, Bool.and_eq_true] at hk
  have h3 := hk.1.2
  rw [pA_eq]
  simp only [keepB, sepB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h3 ⊢
  simp only [h3, hin, true_and, and_true]
  simp only [oP, bne_self_eq_false, Bool.false_and, beq_self_eq_true, Bool.true_and, Bool.false_or,
    Bool.or_eq_true]
  exact .inl (decide_eq_true (by omega_arith))


theorem keepChk_spec {p : Params} {ws : List (Ptr × Nat)} (h : keepChk p ws = true) :
    tChk p ws = true ∧ keepB (vB p) ws (pH 0) (1024 * p.k) = true ∧ ∀ i < p.ℓ, keepB (vB p) ws (pZ i) 1024 = true := by
  simp only [keepChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem setB2At_ok {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) (B : Nat)
    (h32 : inB wbs (sc (B + 32)) 1 = true)
    (h33 : inB wbs (sc (B + 33)) 1 = true) (x y : Nat) (hx : x < 256) (hy : y < 256) :
    WP isa (.block (setB (sc (B + 32)) x ++ setB (sc (B + 33)) y)) s fun s' =>
      PPostB s s' [(sc (B + 32), 1), (sc (B + 33), 1)] ∧
      s'.gpr .r15 = s.gpr .r15 ∧
      s'.mem = (s.mem.writeW (pa s (sc B) + BitVec.ofNat 64 32) (BitVec.ofNat 8 x)).writeW
        (pa s (sc B) + BitVec.ofNat 64 33) (BitVec.ofNat 8 y) := by
  have e32 : pa s (sc (B + 32)) = pa s (sc B) + BitVec.ofNat 64 32 := by
    simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e33 : pa s (sc (B + 33)) = pa s (sc B) + BitVec.ofNat 64 33 := by
    simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [WP.block_append_iff]
  refine WP.mono (setB_ok _ x (show Reg.rbx ≠ .rax by decide) hx s (L.inW h32)) fun s₁ ⟨hm₁, k₁⟩ => ?_
  have e₁ : pa s₁ (sc (B + 33)) = pa s (sc (B + 33)) := by simp only [pa]; rw [k₁.gpr (by decide)]
  refine WP.mono (setB_ok _ y (show Reg.rbx ≠ .rax by decide) hy s₁ (by rw [k₁.2.2, e₁]; exact L.inW h33)) fun s₂ ⟨hm₂, k₂⟩ =>
    ⟨postB_of_keep (k₁.trans k₂) (by decide) ?_, by rw [k₂.gpr (by decide), k₁.gpr (by decide)], ?_⟩
  · rw [hm₂, hm₁, e₁]
    have hc : ∀ q : Ptr, (Region.mk (pa s q) 1).Contains (pa s q) 1 := fun q => Region.contains_self _ _
    exact ((Frame.refl _ _).writeW (List.mem_cons_self ..) _ (hc _)).writeW
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (hc _)
  · rw [hm₂, hm₁, e₁, e32, e33]

theorem kl_le : ∀ p ∈ params, p.ℓ ≤ 7 ∧ p.k ≤ 8 := by decide

/-! ## Eight entries at a time -/

/-- A piece writing `ws` keeps the entries done before `e` but those `ex` says, and `S3`'s other facts. -/
def s3Chk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  keepChk p ws && (List.range 8).all (fun k => keepB (vB p) ws (sc (oSB8 + 34 * k)) 32)

theorem s3Chk_spec {p : Params} {e : Nat} {ex : Nat → Nat → Bool} {ws : List (Ptr × Nat)}
    (h : s3Chk p ws = true)
    (kE : ∀ r' < p.k, ∀ c' < p.ℓ, Done p.ℓ e r' c' → keepB (vB p) ws (pA p.ℓ r' c') 1024 = true) :
    keepChk p ws = true ∧
      (∀ k < 8, keepB (vB p) ws (sc (oSB8 + 34 * k)) 32 = true) ∧
      ∀ r' < p.k, ∀ c' < p.ℓ, Done p.ℓ e r' c' → ex r' c' = false → keepB (vB p) ws (pA p.ℓ r' c') 1024 = true := by
  simp only [s3Chk, Bool.and_eq_true] at h
  obtain ⟨h1, h3⟩ := h
  exact ⟨h1, fun k hk => List.all_eq_true.mp h3 k (List.mem_range.mpr hk),
    fun r' hr' c' hc' hd _ => kE r' hr' c' hc' hd⟩

/-- `S3` across a piece that writes `ws`, which `s3Chk` says keeps it. -/
theorem S3.keep {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ) {h : List (Vector Bool n)} {e : Nat}
    {s s' : State} (hs : S3 p h e σ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : s3Chk p ws = true)
    (hE : ∀ r' < p.k, ∀ c' < p.ℓ, Done p.ℓ e r' c' → keepB (vB p) ws (pA p.ℓ r' c') 1024 = true) :
    S3 p h e σ s' := by
  obtain ⟨hk, k4, kE⟩ := s3Chk_spec (ex := fun _ _ => false) hc hE
  obtain ⟨tk, hh, zk⟩ := keepChk_spec hk
  have L := hs.t.lay hp hv
  obtain ⟨q, hq, hok, hbad⟩ := hs.ok
  refine ⟨hs.t.step hp hv hP tk, L.keepHint hP hh hs.hint, fun i hi => L.keepPoly hP (zk i hi) (hs.z i hi),
    fun k hk => by rw [L.keepBytes hP (k4 k hk), hs.rho4 k hk],
    fun r' hr' c' hc' hd => L.keepRed hP (kE r' hr' c' hc' hd rfl) (hs.red r' hr' c' hc' hd),
    q, by rw [h15, hq], fun hq' r' hr' c' hc' hd => ?_, hbad⟩
  obtain ⟨b, hb⟩ := hok hq' r' hr' c' hc' hd
  exact ⟨b, by rw [hb, L.keepPolyAt hP (kE r' hr' c' hc' hd rfl)]⟩

/-- What setting the bytes of seed `j` needs, after `e` entries. -/
def slotChk (p : Params) (j : Nat) : Bool :=
  inB (vW p) (sc (oSB8 + 34 * j + 32)) 1 && inB (vW p) (sc (oSB8 + 34 * j + 33)) 1 &&
    s3Chk p (wsS j) &&
    (List.range j).all (fun k => keepB (vB p) (wsS j) (sc (oSB8 + 34 * k)) 34)

/-- After the first `d` entries, and the bytes of the first `j` seeds of `SB8`, for the entries `e + k`. -/
structure GS (p : Params) (h : List (Vector Bool n)) (e d j : Nat) (σ st : State) : Prop where
  s3 : S3 p h d σ st
  done : ∀ k < j, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 34 = aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)

theorem slot_ok {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ) {h : List (Vector Bool n)}
    {e d j : Nat} (hj : j < 8) (he : e + j < p.k * p.ℓ) (hd : d ≤ p.k * p.ℓ) (hck : slotChk p j = true) {s : State}
    (hs : GS p h e d j σ s) : WP isa (.block (setSR p e j)) s (GS p h e d (j + 1) σ) := by
  have hkl := kl_le p hp
  obtain ⟨hr, hc⟩ := entry_lt hp he
  simp only [slotChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hck
  obtain ⟨⟨⟨h32, h33⟩, h3⟩, hk⟩ := hck
  have L := hs.s3.t.lay hp hv
  unfold setSR
  refine WP.mono (setB2At_ok L (oSB8 + 34 * j) h32 h33 ((e + j) % p.ℓ) ((e + j) / p.ℓ) (by omega_arith) (by omega_arith))
    fun s₁ ⟨hP₁, h15₁, hm₁⟩ => ⟨hs.s3.keep hp hv hP₁ h15₁ h3 fun _ _ _ _ hd' => keep_slot_done hp hj hd hd', fun k hk' => ?_⟩
  rcases (by omega_arith : k < j ∨ k = j) with hk' | rfl
  · rw [L.keepBytes hP₁ (hk k hk'), hs.done k hk']
  · rw [hP₁.pa (show Reg.rbx ∈ bases by decide), hm₁, seed_bytes, hs.s3.rho4 k hj, aSeed, integerToBytes_one,
      integerToBytes_one]

/-- Whether entry `(r', c')` is one of the eight from `e`. -/
abbrev inGrp (l e r' c' : Nat) : Bool := decide (e ≤ l * r' + c') && decide (l * r' + c' < e + 8)

/-- The facts about the parameters the entries `e, …, e + 7` need. -/
def gChk (p : Params) (e : Nat) : Bool :=
  (List.range 8).all (fun j => slotChk p j) && rej8Chk (vB p) (vW p) (pS (20 + e)) (sc (oR8 p)) &&
    inB (vB p) (pS (20 + e)) 8192 && inB (vW p) (pS (20 + e)) 8192 &&
    s3Chk p [(pS (20 + e), 8192), (sc (oR8 p), 9216)] && decide (e + 8 ≤ p.k * p.ℓ)

theorem gChk_all : ∀ p ∈ params, ∀ g < p.k * p.ℓ / 8, gChk p (8 * g) = true := by decide +kernel

theorem pa_poly4 (s : State) (e k : Nat) : poly4 (pa s (pS (20 + e))) k = pa s (pS (20 + (e + k))) := by
  unfold poly4
  simp only [pa]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show oP (20 + e) + 1024 * k = oP (20 + (e + k)) by
    simp only [oP]; omega_arith]

/-- The eight entries from `e`, after the first `d`, from `e` to `e + 8`: those of them already
done are sampled again. -/
theorem aOct_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {e d : Nat} (hed : e ≤ d) (hde : d ≤ e + 8) (hck : gChk p e = true) {s : State}
    (hs : S3 p h d σ s) : WP isa (aOct P p e) s (S3 p h (e + 8) σ) := by
  have hkl := kl_le p hp
  simp only [gChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨hsl, hrej⟩, hin⟩, hwa⟩, hG⟩, hl⟩ := hck
  obtain ⟨hk, k4, kE⟩ := s3Chk_spec (ex := inGrp p.ℓ (e)) hG fun _ _ _ _ hd => keep_grp_done hp (by omega_arith) hin hd
  obtain ⟨tk, hh, zk⟩ := keepChk_spec hk
  unfold aOct
  refine WP.seq (WP.mono (seqR_ok (I := fun j s => GS p h e d j σ s) 8 0
    (fun j _ hj s hs => slot_ok hp hv (by omega_arith) (by omega_arith) (by omega_arith) (hsl j (by omega_arith)) hs) s
    ⟨hs, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₄ g => ?_)
  have L₄ := g.s3.t.lay hp hv
  obtain ⟨q, h15, hok, hbad⟩ := g.s3.ok
  have hseed : ∀ k < 8, seed4 s₄.mem (pa s₄ (sc oSB8)) k =
      aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := fun k hk => by
    unfold seed4
    rw [show pa s₄ (sc oSB8) + BitVec.ofNat 64 (34 * k) = pa s₄ (sc (oSB8 + 34 * k)) by
      simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact g.done k hk
  refine WP.mono (sampled8_ok L₄ hin hwa h15 (List.mem_cons_self ..)
    (F := fun k b => rejNTTPoly b.rejNTT (aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)))
    (WP.mono (rej8At_ok C.rej8 L₄ hrej) fun s' ⟨hP, h15', hred, ho⟩ => ⟨hP, h15', hred, ?_⟩))
    fun s₅ ⟨hP₅, hred₅, rr, hrr, h15₅, hs1, hs0⟩ => ?_
  · rcases ho with ⟨h1, hb⟩ | ⟨h0, k, hk, hn⟩
    · exact .inl ⟨h1, fun k hk => by rw [← hseed k hk]; exact hb k hk⟩
    · exact .inr ⟨h0, k, hk, by rw [← hseed k hk]; exact hn⟩
  have e₅ : ∀ k, poly4 (pa s₄ (pS (20 + e))) k = pa s₅ (pS (20 + (e + k))) := fun k => by
    rw [pa_poly4, hP₅.pa (show Reg.rbx ∈ bases by decide)]
  have hgrp : ∀ r' c', inGrp p.ℓ (e) r' c' = true → e ≤ p.ℓ * r' + c' ∧ p.ℓ * r' + c' < e + 8 :=
    fun r' c' hg => by simp only [inGrp, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg
  have hdw : ∀ r' c', Done p.ℓ e r' c' → Done p.ℓ d r' c' := fun r' c' h => by unfold Done at h ⊢; omega_arith
  have hout : ∀ r' c', Done p.ℓ (e + 8) r' c' → inGrp p.ℓ (e) r' c' = false → Done p.ℓ e r' c' :=
    fun r' c' hd hx => by
      simp only [inGrp, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx
      unfold Done at hd ⊢
      omega_arith
  refine ⟨g.s3.t.step hp hv hP₅ tk, L₄.keepHint hP₅ hh g.s3.hint,
    fun i hi => L₄.keepPoly hP₅ (zk i hi) (g.s3.z i hi),
    fun k hk => by rw [L₄.keepBytes hP₅ (k4 k hk), g.s3.rho4 k hk], fun r' hr' c' hc' hd => ?_,
    q && (rr == 1), ?_, fun hq r' hr' c' hc' hd => ?_, fun hq => ?_⟩
  · cases hx : inGrp p.ℓ (e) r' c'
    · exact L₄.keepRed hP₅ (kE r' hr' c' hc' (hout r' c' hd hx) hx) (g.s3.red r' hr' c' hc' (hdw r' c' (hout r' c' hd hx)))
    · obtain ⟨g1, g2⟩ := hgrp r' c' hx
      have := hred₅ (p.ℓ * r' + c' - e) (by omega_arith)
      rwa [e₅, show e + (p.ℓ * r' + c' - e) = p.ℓ * r' + c' by omega_arith, ← pA_eq] at this
  · rw [h15₅]
    exact flag_congr (by cases q <;> simp)
  · simp only [Bool.and_eq_true, beq_iff_eq] at hq
    cases hx : inGrp p.ℓ (e) r' c'
    · obtain ⟨b, hb⟩ := hok hq.1 r' hr' c' hc' (hdw r' c' (hout r' c' hd hx))
      exact ⟨b, by rw [hb, L₄.keepPolyAt hP₅ (kE r' hr' c' hc' (hout r' c' hd hx) hx)]⟩
    · obtain ⟨g1, g2⟩ := hgrp r' c' hx
      obtain ⟨b, hb⟩ := hs1 hq.2 (p.ℓ * r' + c' - e) (by omega_arith)
      obtain ⟨er, ec⟩ := rc_eq hc' (show p.ℓ * r' + c' = e + (p.ℓ * r' + c' - e) by omega_arith)
      rw [← er, ← ec, e₅, show e + (p.ℓ * r' + c' - e) = p.ℓ * r' + c' by omega_arith, ← pA_eq] at hb
      exact ⟨b, hb⟩
  · cases hq' : q
    · obtain ⟨r', hr', c', hc', hd, hn⟩ := hbad hq'
      exact ⟨r', hr', c', hc', by unfold Done at hd ⊢; omega_arith, hn⟩
    · rw [hq'] at hq
      have h0 : rr = 0 := by
        rcases hrr with h1 | h0
        · rw [h1] at hq; cases hq
        · exact h0
      obtain ⟨k, hk, hn⟩ := hs0 h0
      obtain ⟨hr, hc⟩ := entry_lt hp (show e + k < p.k * p.ℓ by omega_arith)
      exact ⟨_, hr, _, hc, by unfold Done; have := Nat.div_add_mod (e + k) p.ℓ; omega_arith, hn⟩

theorem aGrp_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {g : Nat} (hck : gChk p (8 * g) = true) {s : State}
    (hs : S3 p h (8 * g) σ s) : WP isa (aGrp P p g) s (S3 p h (8 * (g + 1)) σ) :=
  aOct_ok C hp hv (Nat.le_refl _) (by omega_arith) hck hs

/-! ## The matrix, sampled or in the key -/

/-- Where polynomial `i` of row `r` of the key is. -/
abbrev kAddr (p : Params) (σ : State) (r i : Nat) : Addr :=
  σ.gpr .rdi + BitVec.ofNat 64 (matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r + i))

/-- `Â[r, c]` at `st`: in the key if it has its rows, and otherwise in `scratch`. -/
def entryA (p : Params) (σ st : State) (r c : Nat) : Poly :=
  if σ.gpr .r8 = 0 then polyAt st.mem (pa st (pA p.ℓ r c)) else polyAt σ.mem (kAddr p σ r (c + 1))

/-- What the key's rows hold. -/
theorem VPre.key {p : Params} {σ : State} (hv : VPre p σ) (h8 : σ.gpr .r8 ≠ 0) :
    (∀ r < p.k, PolyIs σ.mem (kAddr p σ r 0) (Proof.MlDsa.Verify.t1Hat (vPk p σ) r)) ∧
    (∀ r < p.k, ∀ c < p.ℓ, Reduced σ.mem (kAddr p σ r (c + 1))) ∧
    ∃ b : Bounds, ∀ r < p.k, ∀ c < p.ℓ,
      rejNTTPoly b.rejNTT (aSeed (vPk p σ) r c) = some (polyAt σ.mem (kAddr p σ r (c + 1))) := by
  obtain ⟨A, hA, hR⟩ := MatrixKey.rows_of (hv.rows h8)
  have e : ∀ r i, kAddr p σ r i = σ.gpr .rdi + BitVec.ofNat 64 (matrixKeyRows p.pkLen) +
      BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + i)) := fun r i => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hs : ∀ r < p.k, ∀ c < p.ℓ, PolyIs σ.mem (kAddr p σ r (c + 1)) (A r c) := fun r hr c hc => by
    rw [e, show (p.ℓ + 1) * r + (c + 1) = (p.ℓ + 1) * r + 1 + c by omega_using []]
    exact (hR r hr).2 c hc
  refine ⟨fun r hr => ?_, fun r hr c hc => (hs r hr c hc).1, maxBounds, fun r hr c hc => ?_⟩
  · rw [e, ← MatrixKey.public_poly p _ hr]
    exact (hR r hr).1
  · rw [(hs r hr c hc).2, ← hA r hr c hc, MatrixKey.rho_public]
    rfl

/-- What the result `q` of the samplers says of the entries `A'` of `Â` before entry `e` (of all of them, if
the key has them) and of `c`, which is `cH`. -/
structure Samp (p : Params) (σ : State) (cH : Poly) (e : Nat) (A' : Nat → Nat → Poly) (q : Bool) : Prop where
  ok : q = true → ∀ r < p.k, ∀ c < p.ℓ, (σ.gpr .r8 = 0 → Done p.ℓ e r c) →
    ∃ b : Bounds, rejNTTPoly b.rejNTT (aSeed (vPk p σ) r c) = some (A' r c)
  okC : q = true → ∃ b : Bounds, (sampleInBall p.τ b.ball (vCt p (vSig p σ))).map toRq = some cH
  bad : q = false → (∃ r < p.k, ∃ c < p.ℓ, rejNTTPoly minBounds.rejNTT (aSeed (vPk p σ) r c) = none) ∨
    (sampleInBall p.τ minBounds.ball (vCt p (vSig p σ))).map toRq = none

/-- With the first `e` entries of `Â`, or all of them in the key, before `c`, with the hint `h`. -/
structure SA (p : Params) (h : List (Vector Bool n)) (e : Nat) (σ st : State) : Prop where
  t : T p σ st
  hint : HintIs st.mem (pa st (pH 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs st.mem (pa st (pZ i)) (toRq (vZ p (vSig p σ) i))
  rho : σ.gpr .r8 = 0 → ∀ k < 8, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  red : σ.gpr .r8 = 0 → ∀ r < p.k, ∀ c < p.ℓ, Done p.ℓ e r c → Reduced st.mem (pa st (pA p.ℓ r c))
  ok : ∃ q : Bool, st.gpr .r15 = flag (q = true) ∧
    (q = true → ∀ r < p.k, ∀ c < p.ℓ, (σ.gpr .r8 = 0 → Done p.ℓ e r c) →
      ∃ b : Bounds, rejNTTPoly b.rejNTT (aSeed (vPk p σ) r c) = some (entryA p σ st r c)) ∧
    (q = false → ∃ r < p.k, ∃ c < p.ℓ, rejNTTPoly minBounds.rejNTT (aSeed (vPk p σ) r c) = none)

theorem S3.sa {p : Params} {h : List (Vector Bool n)} {e : Nat} {σ s : State} (h8 : σ.gpr .r8 = 0)
    (hs : S3 p h e σ s) : SA p h e σ s := by
  obtain ⟨q, h15, hok, hbad⟩ := hs.ok
  refine ⟨hs.t, hs.hint, hs.z, fun _ => hs.rho4, fun _ => hs.red, q, h15, fun hq r hr c hc hd => ?_, fun hq => ?_⟩
  · rw [entryA, ifp h8]
    exact hok hq r hr c hc (hd h8)
  · obtain ⟨r, hr, c, hc, _, hn⟩ := hbad hq
    exact ⟨r, hr, c, hc, hn⟩

theorem S2.sa {p : Params} {h : List (Vector Bool n)} {σ s : State} (hv : VPre p σ) (h8 : σ.gpr .r8 ≠ 0)
    (hs : S2 p h p.ℓ σ s) (h15 : s.gpr .r15 = flag True) (e : Nat) : SA p h e σ s := by
  obtain ⟨_, _, b, hb⟩ := hv.key h8
  refine ⟨hs.t, hs.hint, hs.z, fun h0 => absurd h0 h8, fun h0 => absurd h0 h8, true,
    by rw [h15]; exact flag_congr (by simp), fun _ r hr c hc _ => ⟨b, ?_⟩, fun hq => absurd hq (by simp)⟩
  rw [entryA, ifn h8]
  exact hb r hr c hc

/-- After the samplers, with the hint `h` and the first `e` entries of `Â`, or all of them in the key. -/
structure S4 (p : Params) (h : List (Vector Bool n)) (e : Nat) (σ st : State) : Prop where
  t : T p σ st
  hint : HintIs st.mem (pa st (pH 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs st.mem (pa st (pZ i)) (toRq (vZ p (vSig p σ) i))
  rho : σ.gpr .r8 = 0 → ∀ k < 8, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  red : σ.gpr .r8 = 0 → ∀ r < p.k, ∀ c < p.ℓ, Done p.ℓ e r c → Reduced st.mem (pa st (pA p.ℓ r c))
  redC : Reduced st.mem (pa st pC)
  ok : ∃ q : Bool, st.gpr .r15 = flag (q = true) ∧ Samp p σ (polyAt st.mem (pa st pC)) e (entryA p σ st) q

abbrev wsC : List (Ptr × Nat) := [(pC, 1024), (sc oSS, 2048)]

/-- The facts about the parameters `c` needs. -/
def sChk (p : Params) : Bool :=
  decide (32 ≤ p.pkLen) && ballChk (vB p) (vW p) (.r13, 0) p.ctildeLen pC &&
    decide ((p.ctildeLen, p.τ) ∈ ballParams) && decide (p.ctildeLen ≤ p.sigLen) && keepChk p wsC &&
    inB (vB p) pC 1024 && inB (vW p) pC 1024 &&
    (List.range p.k).all (fun r => (List.range p.ℓ).all fun c => keepB (vB p) wsC (pA p.ℓ r c) 1024) &&
    (List.range 8).all (fun k => keepB (vB p) wsC (sc (oSB8 + 34 * k)) 32)

theorem sChk_all : ∀ p ∈ params, sChk p = true := by decide +kernel

/-- After `ρ` is copied to the first `j` seeds of `SB8`. -/
structure RhoS (p : Params) (h : List (Vector Bool n)) (j : Nat) (σ st : State) : Prop where
  t : T p σ st
  hint : HintIs st.mem (pa st (pH 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs st.mem (pa st (pZ i)) (toRq (vZ p (vSig p σ) i))
  rho4 : ∀ k < j, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  f15 : st.gpr .r15 = flag True

/-- What copying `ρ` to seed `j` of `SB8` needs. -/
def rChk (p : Params) (j : Nat) : Bool :=
  sepB (vB p) (.r14, 0) 32 (sc (oSB8 + 34 * j)) 32 && inB (vW p) (sc (oSB8 + 34 * j)) 32 &&
    keepChk p [(sc (oSB8 + 34 * j), 32)] &&
    (List.range j).all (fun k => keepB (vB p) [(sc (oSB8 + 34 * j), 32)] (sc (oSB8 + 34 * k)) 32)

theorem rChk_all : ∀ p ∈ params, ∀ j < 8, rChk p j = true := by decide +kernel

theorem copyK_ok {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ) {h : List (Vector Bool n)} {j : Nat}
    (hj : j < 8) {s : State} (hs : RhoS p h j σ s) :
    WP isa (Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * j)) (.r14, 0) 32) s (RhoS p h (j + 1) σ) := by
  have hc := rChk_all p hp j hj
  simp only [rChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c5⟩ := hc
  have hpk : 32 ≤ p.pkLen := by
    have := sChk_all p hp
    simp only [sChk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1.1.1.1
  obtain ⟨t3, h3, z3⟩ := keepChk_spec c3
  have L := hs.t.lay hp hv
  refine WP.mono (Sign.copy_ok (sc (oSB8 + 34 * j)) (.r14, 0) 32 (by decide) (by decide)
    (by show oSB8 + 34 * j < 2 ^ 31; unfold oSB8; omega_using [hj]) (by decide) (by decide) s (L.inR (sepB_spec c1).1) (L.inW c2) (L.disj c1))
    fun s₁ ⟨hcp, hfr, k⟩ => ?_
  have hP₁ : PPostB s s₁ [(sc (oSB8 + 34 * j), 32)] := postB_of_keep k (by decide) (by simpa using hfr)
  have h15₁ := k.gpr (show Reg.r15 ∉ [Reg.rcx, .rsi, .rdi] by decide)
  refine ⟨hs.t.step hp hv hP₁ t3, L.keepHint hP₁ h3 hs.hint, fun i hi => L.keepPoly hP₁ (z3 i hi) (hs.z i hi),
    fun k hk => ?_, by rw [h15₁, hs.f15]⟩
  rcases (by omega_arith : k < j ∨ k = j) with hk | rfl
  · rw [L.keepBytes hP₁ (c5 k hk), hs.rho4 k hk]
  · rw [hP₁.pa (show Reg.rbx ∈ bases by decide)]
    refine Eq.trans hcp ?_
    show bytesAt s.mem (pa s (.r14, 0)) 32 = _
    rw [hs.t.pkSlice hpk, List.drop_zero]
    rfl

theorem RhoS.s3 {p : Params} {h : List (Vector Bool n)} {σ s : State} (r : RhoS p h 8 σ s) : S3 p h 0 σ s :=
  ⟨r.t, r.hint, r.z, r.rho4, fun r' _ c' _ hd => absurd hd (by unfold Done; omega_arith),
    true, by rw [r.f15]; exact flag_congr (by simp), fun _ r' _ c' _ hd => absurd hd (by unfold Done; omega_arith),
    fun hq => absurd hq (by simp)⟩

theorem rhos_ok {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {s : State} (hs : S2 p h p.ℓ σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa rhos s (S3 p h 0 σ) := by
  exact WP.mono (seqR_ok (I := fun j s => RhoS p h j σ s) 8 0 (fun j _ hj s r => copyK_ok hp hv (by omega_arith) r) s
    ⟨hs.t, hs.hint, hs.z, fun _ h => absurd h (Nat.not_lt_zero _), h15⟩) fun _ r => r.s3

theorem ballStage_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {e : Nat} {s₂ : State} (hs₂ : SA p h e σ s₂) :
    WP isa (sampled (ballAt P (.r13, 0) p.ctildeLen p.τ pC) pC) s₂ (S4 p h e σ) := by
  have hc := sChk_all p hp
  simp only [sChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩ := hc
  obtain ⟨t8, h8, z8⟩ := keepChk_spec c8
  have L₂ := hs₂.t.lay hp hv
  obtain ⟨q, h15₂, hok, hbad⟩ := hs₂.ok
  refine WP.mono (sampled_ok L₂ c9 c10 h15₂ (List.mem_cons_self ..)
    (WP.mono (ballAt_ok C.ball L₂ c6 c5) fun s' ⟨hP, h15', hr', ho⟩ => ⟨hP, h15', hr', ho⟩))
    fun s₃ ⟨hP₃, hred, rr, hrr, h15₃, hs1, hs0⟩ => ?_
  have hct : bytesAt s₂.mem (pa s₂ (.r13, 0)) p.ctildeLen = vCt p (vSig p σ) := by
    rw [hs₂.t.sigSlice (by omega_arith), List.drop_zero]; rfl
  rw [hct] at hs1 hs0
  have eA : ∀ r < p.k, ∀ c < p.ℓ, entryA p σ s₃ r c = entryA p σ s₂ r c := fun r hr c hc => by
    unfold entryA
    split
    · exact L₂.keepPolyAt hP₃ (c11 r hr c hc)
    · rfl
  have ec : pa s₃ pC = pa s₂ pC := hP₃.pa (show Reg.rbx ∈ bases by decide)
  refine ⟨hs₂.t.step hp hv hP₃ t8, L₂.keepHint hP₃ h8 hs₂.hint, fun i hi => L₂.keepPoly hP₃ (z8 i hi) (hs₂.z i hi),
    fun h8 k hk => by rw [L₂.keepBytes hP₃ (c12 k hk), hs₂.rho h8 k hk],
    fun h8 r hr c hc hd => L₂.keepRed hP₃ (c11 r hr c hc) (hs₂.red h8 r hr c hc hd), by rw [ec]; exact hred,
    q && (rr == 1), by rw [h15₃]; exact flag_congr (by cases q <;> simp), fun hq r hr c hc hd => ?_, fun hq => ?_,
    fun hq => ?_⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨b, hb⟩ := hok hq.1 r hr c hc hd
    exact ⟨b, by rw [hb, eA r hr c hc]⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨b, hb⟩ := hs1 hq.2
    exact ⟨b, by rw [hb, ec]⟩
  · cases hq' : q
    · exact .inl (hbad hq')
    · rw [hq'] at hq
      have h0 : rr = 0 := by
        rcases hrr with h1 | h0
        · rw [h1] at hq; cases hq
        · exact h0
      exact .inr (hs0 h0)

theorem kl_ge : ∀ p ∈ params, 8 ≤ p.k * p.ℓ := by decide

/-- The entries sampled before `c` are groups of eight. -/
theorem full_le : ∀ p ∈ params, (plan p).full ≤ p.k * p.ℓ / 8 := by decide

theorem matrixStart_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {s : State} (hs : S2 p h p.ℓ σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa (matrixStart P p) s (S3 p h (8 * (plan p).full) σ) := by
  unfold matrixStart
  refine WP.seq (WP.mono (rhos_ok hp hv hs h15) fun s₁ s₁3 => ?_)
  refine WP.mono (seqR_ok (I := fun g => S3 p h (8 * g) σ) (plan p).full 0
    (fun g _ hg st hst => aGrp_ok C hp hv (gChk_all p hp g (by have := full_le p hp; omega_using [this, hg])) hst)
    s₁ s₁3) fun s₂ hs₂ => ?_
  rwa [Nat.zero_add] at hs₂

/-- The flag at `FL` is the entry's `r8`. -/
theorem testFlag_ok {p : Params} {σ s : State} (ht : T p σ s) (hin : InRegions (s.rd ++ s.wr) (pa s (sc oFL)) 8) :
    WP isa (.block testFlag) s fun s' => PPostB s s' [] ∧ s'.gpr .r15 = s.gpr .r15 ∧
      s'.mem = s.mem ∧ s'.zf = some (σ.gpr .r8 == 0) := by
  have e := ht.flag
  simp only [pa] at hin e
  unfold testFlag
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax] (Q := fun s' => s'.mem = s.mem ∧
      s'.zf = some (s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 oFL) 64 &&&
        s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 oFL) 64 == 0)) (by xrun [hin]) (by decide))
    fun s' ⟨⟨hm, hz⟩, k⟩ => ⟨postB_of_keep k (by decide) (by rw [hm]; exact Frame.refl _ _), k.gpr (by decide),
      hm, by rw [hz, e, BitVec.and_self]⟩

/-- What the test of the flag before the samplers needs of the layout. -/
theorem flagChk : ∀ p ∈ params, inB (vB p) (sc oFL) 8 = true ∧ keepChk p [] = true := by decide +kernel

theorem S2.test {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ) {h : List (Vector Bool n)} {s : State}
    (hs : S2 p h p.ℓ σ s) :
    WP isa (.block testFlag) s fun s' => S2 p h p.ℓ σ s' ∧ s'.gpr .r15 = s.gpr .r15 ∧ s'.zf = some (σ.gpr .r8 == 0) := by
  obtain ⟨cF, cK⟩ := flagChk p hp
  obtain ⟨tk, hh, zk⟩ := keepChk_spec cK
  have L := hs.t.lay hp hv
  exact WP.mono (testFlag_ok hs.t (L.inR cF)) fun s' ⟨hP, h15, _, hz⟩ => ⟨⟨hs.t.step hp hv hP tk,
    L.keepHint hP hh hs.hint, fun i hi => L.keepPoly hP (zk i hi) (hs.z i hi), by rw [h15]; exact hs.r15⟩, h15, hz⟩

theorem samples_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {s : State} (hs : S2 p h p.ℓ σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa (samples P p) s (S4 p h (8 * (plan p).full) σ) := by
  unfold samples
  refine WP.seq (WP.mono (WP.seq (WP.mono (S2.test hp hv hs) fun s₁ ⟨hs₁, e₁, hz⟩ => ?_))
    fun s₃ hs₃ => ballStage_ok C hp hv hs₃)
  refine WP.ite (M := isa) (!(σ.gpr .r8 == 0)) (show s₁.zf.map (!·) = _ by rw [hz]; rfl)
    (fun hb => WP.block_nil (hs₁.sa hv (by simpa using hb) (e₁.trans h15) _))
    fun hb => WP.mono (matrixStart_ok C hp hv hs₁ (e₁.trans h15)) fun _ h3 => h3.sa (by simpa using hb)

end VG.Proof.MlDsa.X86_64.Verify

end

end

/-!
# ML-DSA verification on x86-64: `w′₁`, row by row

With the entries `A'` of `Â` and `ĉ = cH` as the samplers left them: `ẑ[i] =
NTT(z[i])` (`nttZ_ok`), `-ĉ` (`nttN_ok`), and each row `r` of `w′₁`, packed to
`B + r · 32 bitlen b` (`row_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.Arith.Representation hiding row

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt vRho aSeed zHat dotAcc t1Hat wRow w1Row vT1 add_zero_left hintAt_row coeffAt_row)

/-- While computing, with the hint `h`, `Â = A'`, the result so far `Q`:
`ẑ[i]` for `i < j` (`z[i]` after), `c` at `C` (`cH`), the entries before `e` in the rows of
`Â` from `r`, or all of them in the key, and those of `w′₁` before `r` packed. -/
structure SC (mont : Bool) (p : Params) (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (Q : Prop) [Decidable Q]
    (j : Nat) (cH : Poly) (r e : Nat) (σ st : State) : Prop where
  t : T p σ st
  hint : HintIs st.mem (pa st (pH 0)) p.k h
  a : σ.gpr .r8 = 0 → ∀ r' < p.k, r ≤ r' → ∀ c < p.ℓ, Done p.ℓ e r' c → PolyIs st.mem (pa st (pA p.ℓ r' c)) (A' r' c)
  ak : σ.gpr .r8 ≠ 0 → ∀ r' < p.k, ∀ c < p.ℓ, PolyIs σ.mem (kAddr p σ r' (c + 1)) (A' r' c)
  rho : σ.gpr .r8 = 0 → ∀ k < 8, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  z : ∀ i < p.ℓ, if i < j then (hat mont).Is st.mem (pa st (pZ i)) (zHat p (vSig p σ) i)
    else PolyIs st.mem (pa st (pZ i)) (toRq (vZ p (vSig p σ) i))
  c : PolyIs st.mem (pa st pC) cH
  rows : ∀ r' < r, bytesAt st.mem (pa st (sc (oB + w1Len p * r'))) (w1Len p) =
    simpleBitPack (w1Row p (vPk p σ) (vSig p σ) A' (ntt cH) h r') (w1Max p)
  r15 : st.gpr .r15 = flag Q

/-- What a piece writing `ws` keeps of `SC`: `T`, the hint, `ρ` in `SB8`, `Â` from row `lo` and `z[i]`
but `z[ex]`, but for `C` and the rows. -/
def keepC (p : Params) (ws : List (Ptr × Nat)) (ex : Nat) (lo : Nat := 0) : Bool :=
  tChk p ws && keepB (vB p) ws (pH 0) (1024 * p.k) &&
    (List.range p.ℓ).all (fun i => i == ex || keepB (vB p) ws (pZ i) 1024) &&
    (List.range p.k).all (fun r => Nat.blt r lo || (List.range p.ℓ).all fun c => keepB (vB p) ws (pA p.ℓ r c) 1024) &&
    (List.range 8).all (fun k => keepB (vB p) ws (sc (oSB8 + 34 * k)) 32)

theorem keepC_spec {p : Params} {ws : List (Ptr × Nat)} {ex lo : Nat} (h : keepC p ws ex lo = true) :
    tChk p ws = true ∧ keepB (vB p) ws (pH 0) (1024 * p.k) = true ∧
      (∀ i < p.ℓ, i ≠ ex → keepB (vB p) ws (pZ i) 1024 = true) ∧
      (∀ r < p.k, lo ≤ r → ∀ c < p.ℓ, keepB (vB p) ws (pA p.ℓ r c) 1024 = true) ∧
      ∀ k < 8, keepB (vB p) ws (sc (oSB8 + 34 * k)) 32 = true := by
  simp only [keepC, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Nat.blt_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, fun i hi hne => (h.1.1.2 i hi).resolve_left hne,
    fun r hr hl => (h.1.2 r hr).resolve_left (Nat.not_lt.mpr hl), h.2⟩

/-- The facts about the parameters the NTTs need. -/
def nttChk (p : Params) : Bool :=
  (List.range p.ℓ).all (fun i => ipChk (vB p) (vW p) (pZ i) && keepC p [(pZ i, 1024), (sc oSS, 1024)] i &&
    keepB (vB p) [(pZ i, 1024), (sc oSS, 1024)] pC 1024) &&
  ipChk (vB p) (vW p) pN && keepC p [(pN, 1024), (sc oSS, 1024)] 100 &&
  keepB (vB p) [(pN, 1024), (sc oSS, 1024)] pC 1024

theorem nttChk_all : ∀ p ∈ params, nttChk p = true := by decide +kernel

theorem nttZ_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {cH : Poly}
    {i e : Nat} (hi : i < p.ℓ) {s : State} (hs : SC P.montgomery p h A' Q i cH 0 e σ s) :
    WP isa (nttAt P (pZ i)) s (SC P.montgomery p h A' Q (i + 1) cH 0 e σ) := by
  have hc := nttChk_all p hp
  simp only [nttChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc.1.1.1 i hi
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec c2
  have L := hs.t.lay hp hv
  refine WP.mono (ipAt_ok C.ntt L c1 (by have := hs.z i hi; rw [ifn (Nat.lt_irrefl _)] at this; exact this.1))
    fun s' ⟨hP, h15, hq⟩ => ?_
  refine ⟨hs.t.step hp hv hP tk, L.keepHint hP hH hs.hint, fun h8 r' hr' hl c hc' hd => L.keepPoly hP (hA r' hr' hl c hc')
    (hs.a h8 r' hr' hl c hc' hd), hs.ak,
    fun h8 k hk => by rw [L.keepBytes hP (hO k hk), hs.rho h8 k hk], fun i' hi' => ?_, L.keepPoly hP c3 hs.c, fun _ h => absurd h (Nat.not_lt_zero _),
    by rw [h15]; exact hs.r15⟩
  rcases (by omega_using [] : i' < i ∨ i' = i ∨ i < i') with hlt | rfl | hgt
  · rw [ifp (by omega_using [hlt] : i' < i + 1)]
    have := hs.z i' hi'
    rw [ifp hlt] at this
    exact L.keepForm hP (hZ i' hi' (by omega_using [hlt])) this
  · rw [ifp (Nat.lt_succ_self _), hP.pa (show Reg.rbx ∈ bases by decide)]
    have := hs.z i' hi'
    rw [ifn (Nat.lt_irrefl _)] at this
    replace this := this.2
    simp only [Form.val] at hq
    rw [this] at hq
    exact hq
  · rw [ifn (by omega_using [hgt] : ¬ i' < i + 1)]
    have := hs.z i' hi'
    rw [ifn (by omega_using [hgt] : ¬ i' < i)] at this
    exact L.keepPoly hP (hZ i' hi' (by omega_using [hgt])) this

theorem SC.zHat {mont : Bool} {p : Params} {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q]
    {cH : Poly} {r e : Nat} {σ s : State} (hs : SC mont p h A' Q p.ℓ cH r e σ s) {c : Nat} (hc : c < p.ℓ) :
    (hat mont).Is s.mem (pa s (pZ c)) (zHat p (vSig p σ) c) := by
  have := hs.z c hc; rwa [ifp hc] at this

/-- `ẑ` after a piece that keeps `z`. -/
theorem SC.zKeep {mont : Bool} {p : Params} (hp : p ∈ params) {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {Q : Prop}
    [Decidable Q] {cH : Poly} {r e : Nat} {σ s s' : State} (hs : SC mont p h A' Q p.ℓ cH r e σ s) (L : Lay (vR p) (vW p) s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hZ : ∀ i < p.ℓ, i ≠ 100 → keepB (vB p) ws (pZ i) 1024 = true) :
    ∀ i < p.ℓ, if i < p.ℓ then (hat mont).Is s'.mem (pa s' (pZ i)) (VG.Proof.MlDsa.Verify.zHat p (vSig p σ) i)
      else PolyIs s'.mem (pa s' (pZ i)) (toRq (vZ p (vSig p σ) i)) := fun i hi => by
  rw [ifp hi]
  exact L.keepForm hP (hZ i hi (by have := kl_le p hp; omega_using [hi, this])) (hs.zHat hi)

/-! ## `-ĉ` -/

/-- While computing, `ẑ` done, `SC` and `-ĉ`. -/
structure SR (mont : Bool) (p : Params) (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (Q : Prop) [Decidable Q]
    (cH : Poly) (r e : Nat) (σ st : State) : Prop extends SC mont p h A' Q p.ℓ cH r e σ st where
  nc : (hat mont).Is st.mem (pa st pN) (sub zero (ntt cH))

/-- The facts about the parameters `-ĉ` needs. -/
def negChk (p : Params) : Bool :=
  inB (vB p) pN 1024 && inB (vW p) pN 1024 && subChk (vB p) (vW p) pN pC && keepC p [(pN, 1024)] 100 &&
    keepB (vB p) [(pN, 1024)] pC 1024

theorem negChk_all : ∀ p ∈ params, negChk p = true := by decide +kernel

theorem pa_rbx {s s' : State} {W : List Region} (hP : PostB s s' W) (o : Nat) : pa s' (.rbx, o) = pa s (.rbx, o) :=
  hP.pa (show Reg.rbx ∈ bases by decide)

section Neg
variable {mont : Bool} {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ) {h : List (Vector Bool n)}
  {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {cH : Poly} {e : Nat} {s : State}
include hp hv

theorem SC.stepN (hs : SC mont p h A' Q p.ℓ cH 0 e σ s) {s' : State} (hP : PPostB s s' [(pN, 1024)])
    (h15 : s'.gpr .r15 = s.gpr .r15) : SC mont p h A' Q p.ℓ cH 0 e σ s' := by
  have hc := negChk_all p hp
  simp only [negChk, Bool.and_eq_true] at hc
  obtain ⟨⟨_, c4⟩, c5⟩ := hc
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec c4
  have L := hs.t.lay hp hv
  exact ⟨hs.t.step hp hv hP tk, L.keepHint hP hH hs.hint, fun h8 r' hr' hl c hc' hd => L.keepPoly hP (hA r' hr' hl c hc')
    (hs.a h8 r' hr' hl c hc' hd), hs.ak,
    fun h8 k hk => by rw [L.keepBytes hP (hO k hk), hs.rho h8 k hk], hs.zKeep hp L hP hZ,
    L.keepPoly hP c5 hs.c, fun _ h => absurd h (Nat.not_lt_zero _), by rw [h15]; exact hs.r15⟩

theorem zeroN_ok (hs : SC mont p h A' Q p.ℓ cH 0 e σ s) :
    WP isa zeroN s fun s' => SC mont p h A' Q p.ℓ cH 0 e σ s' ∧ PolyIs s'.mem (pa s' pN) zero := by
  have hc := negChk_all p hp
  simp only [negChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, _⟩, _⟩, _⟩ := hc
  unfold zeroN
  refine WP.seq (WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rax = 0)
    (by xrun) (by decide)) fun s₁ ⟨⟨hm₁, ha₁⟩, k₁⟩ => ?_)
  have hP₁ : PPostB s s₁ [] := postB_of_keep k₁ (by decide) (by rw [hm₁]; exact Frame.refl _ _)
  refine WP.mono (mask_ok ((hs.t.lay hp hv).post hP₁) c1 c2) fun s₂ ⟨hP₂, h15₂, hc₂⟩ => ?_
  have hb : ∀ w ∈ [(pN, 1024)], w.1.1 ∈ bases := by simp only [List.mem_singleton, forall_eq]; decide
  have hP : PPostB s s₂ [(pN, 1024)] := hP₁.trans hP₂ hb (fun _ h => absurd h List.not_mem_nil) (fun _ h => h)
  refine ⟨hs.stepN hp hv hP (by rw [h15₂, k₁.gpr (by decide)]), ?_⟩
  rw [pa_rbx hP₂]
  exact Proof.MlDsa.Verify.polyIs_zero fun i hi => by rw [hc₂ i hi, mask_zero _ (by rw [ha₁]; rfl) i hi]

theorem negSub_ok {P : Prims} (C : PrimsOk P) (hs : SC mont p h A' Q p.ℓ cH 0 e σ s) (hz : PolyIs s.mem (pa s pN) zero) :
    WP isa (subAt P pN pC) s fun s' => SC mont p h A' Q p.ℓ cH 0 e σ s' ∧ PolyIs s'.mem (pa s' pN) (sub zero cH) := by
  have hc := negChk_all p hp
  simp only [negChk, Bool.and_eq_true] at hc
  refine WP.mono (subAt_ok C.sub (hs.t.lay hp hv) hc.1.1.2 hz.1 hs.c.1) fun s' ⟨hP, e, hq⟩ =>
    ⟨hs.stepN hp hv hP e, ?_⟩
  rw [pa_rbx hP, ← hs.c.2, ← hz.2]
  exact hq

theorem nttN_ok {P : Prims} (C : PrimsOk P) (hs : SC P.montgomery p h A' Q p.ℓ cH 0 e σ s)
    (hN : PolyIs s.mem (pa s pN) (sub zero cH)) : WP isa (nttAt P pN) s (SR P.montgomery p h A' Q cH 0 e σ) := by
  have hc := nttChk_all p hp
  simp only [nttChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨_, c1⟩, c2⟩, c3⟩ := hc
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec c2
  have L := hs.t.lay hp hv
  refine WP.mono (ipAt_ok C.ntt L c1 hN.1) fun s' ⟨hP, h15, hq⟩ => ?_
  refine ⟨⟨hs.t.step hp hv hP tk, L.keepHint hP hH hs.hint, fun h8 r' hr' hl c hc' hd => L.keepPoly hP (hA r' hr' hl c hc')
    (hs.a h8 r' hr' hl c hc' hd), hs.ak,
    fun h8 k hk => by rw [L.keepBytes hP (hO k hk), hs.rho h8 k hk], hs.zKeep hp L hP hZ, L.keepPoly hP c3 hs.c,
    fun _ h => absurd h (Nat.not_lt_zero _), by rw [h15]; exact hs.r15⟩, ?_⟩
  rw [pa_rbx hP, ← Montgomery.ntt_neg, ← hN.2]
  exact hq

end Neg

/-! ## A row -/

/-- What row `r` writes. -/
abbrev wsR (p : Params) (r : Nat) : List (Ptr × Nat) :=
  [(pW, 1024), (pT p.ℓ r, 1024), (sc oSS, 1024), (sc (oB + w1Len p * r), w1Len p)]

/-- The facts about the parameters row `r` needs. -/
def rowChk (p : Params) (r : Nat) : Bool :=
  dotChk (vB p) (vW p) (p.ℓ + 1) pW (pT p.ℓ r) pN &&
    t1Chk (vB p) (vW p) (.r14, 32 + 320 * r) (pT p.ℓ r) && decide (32 + 320 * r + 320 ≤ p.pkLen) &&
    ipChk (vB p) (vW p) (pT p.ℓ r) && ipChk (vB p) (vW p) pW && uhChk (vB p) (vW p) (pH r) pW (sc (oB + w1Len p * r)) (w1Len p) &&
    decide (p.γ₂ ∈ gamma2s) &&
    decide (w1Len p = 32 * bitlen (highMax p.γ₂)) && keepC p (wsR p r) 100 r && keepB (vB p) (wsR p r) pC 1024 &&
    keepB (vB p) (wsR p r) pN 1024 &&
    (List.range r).all (fun r' => keepB (vB p) (wsR p r) (sc (oB + w1Len p * r')) (w1Len p)) &&
    decide (p.ℓ + 1 = 5 ∨ p.ℓ + 1 = 6 ∨ p.ℓ + 1 = 8)

theorem rowChk_all : ∀ p ∈ params, ∀ r < p.k, rowChk p r = true := by decide +kernel

theorem hintRow_pa (s : State) (r : Nat) : pa s (pH r) = pa s (pH 0) + BitVec.ofNat 64 (1024 * r) := by
  simp only [pa, oP]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]

theorem wsR_bases (p : Params) (r : Nat) : ∀ w ∈ wsR p r, w.1.1 ∈ bases := by
  intro w hw
  simp only [wsR, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact (show Reg.rbx ∈ bases by decide)

/-- `rowChk`, piece by piece. -/
structure RowC (p : Params) (r : Nat) : Prop where
  dot : dotChk (vB p) (vW p) (p.ℓ + 1) pW (pT p.ℓ r) pN = true
  t1 : t1Chk (vB p) (vW p) (.r14, 32 + 320 * r) (pT p.ℓ r) = true
  pk : 32 + 320 * r + 320 ≤ p.pkLen
  ipT : ipChk (vB p) (vW p) (pT p.ℓ r) = true
  ipW : ipChk (vB p) (vW p) pW = true
  uh : uhChk (vB p) (vW p) (pH r) pW (sc (oB + w1Len p * r)) (w1Len p) = true
  g2 : p.γ₂ ∈ gamma2s
  len : w1Len p = 32 * bitlen (highMax p.γ₂)
  keep : keepC p (wsR p r) 100 r = true
  keepC' : keepB (vB p) (wsR p r) pC 1024 = true
  keepN : keepB (vB p) (wsR p r) pN 1024 = true
  rows : ∀ r' < r, keepB (vB p) (wsR p r) (sc (oB + w1Len p * r')) (w1Len p) = true
  l : p.ℓ + 1 = 5 ∨ p.ℓ + 1 = 6 ∨ p.ℓ + 1 = 8

theorem rowC {p : Params} (hp : p ∈ params) {r : Nat} (hr : r < p.k) : RowC p r := by
  have hc := rowChk_all p hp r hr
  simp only [rowChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩ := hc
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩

theorem wsR_mem (p : Params) (r : Nat) :
    (pW, 1024) ∈ wsR p r ∧ (pT p.ℓ r, 1024) ∈ wsR p r ∧ (sc oSS, 1024) ∈ wsR p r ∧
      (sc (oB + w1Len p * r), w1Len p) ∈ wsR p r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wsR, List.mem_cons, true_or, or_true]

theorem sub1 {α : Type} {x : α} {l : List α} (h : x ∈ l) : ∀ w ∈ [x], w ∈ l := fun _ hw => by
  rw [List.mem_singleton.mp hw]; exact h

theorem sub2 {α : Type} {x y : α} {l : List α} (h : x ∈ l) (h' : y ∈ l) : ∀ w ∈ [x, y], w ∈ l := fun _ hw => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  exacts [h, h']

theorem PPostB.accR {p : Params} {r : Nat} {s s₁ s₂ : State} {ws : List (Ptr × Nat)} (h₁ : PPostB s s₁ (wsR p r))
    (h₂ : PPostB s₁ s₂ ws) (hw : ∀ w ∈ ws, w ∈ wsR p r) : PPostB s s₂ (wsR p r) :=
  h₁.trans h₂ (fun w hw' => wsR_bases p r w (hw w hw')) (fun _ h => h) hw

theorem famP_pT (l r j : Nat) : famP (pT l r) (j + 1) = pA l r j := by
  simp only [famP, pA, pS, sc, oP, Prod.mk.injEq, true_and]; omega_using []

theorem famP_pN (j : Nat) : famP pN (j + 1) = pZ j := by
  simp only [famP, pZ, pS, sc, oP, Prod.mk.injEq, true_and]; omega_using []

section Row
variable {p : Params} {σ : State} {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {cH : Poly} {r e : Nat}

/-- `Σₛ Â[r, s] ẑ[s]`. -/
abbrev rDot (p : Params) (σ : State) (A' : Nat → Nat → Poly) (r : Nat) : Poly := dotAcc p (vSig p σ) A' r p.ℓ
/-- `t₁[r] · 2ᵈ`. -/
abbrev rU (p : Params) (σ : State) (r : Nat) : Poly := (vT1 (vPk p σ) r).map fun c => ofInt (c * 2 ^ d : Nat)
/-- `ĉ t̂₁[r]`, for `c`. -/
abbrev rCT (p : Params) (σ : State) (cH : Poly) (r : Nat) : Poly := multiplyNTT (ntt cH) (t1Hat (vPk p σ) r)

/-- Row `r` from `s₀`, what every step keeps: the writes and `r15`. -/
abbrev RB (p : Params) (r : Nat) (s₀ s : State) : Prop := PPostB s₀ s (wsR p r) ∧ s.gpr .r15 = s₀.gpr .r15

/-- After `t₁[r] · 2ᵈ`, and its NTT. -/
def RF2 (p : Params) (σ : State) (r : Nat) (s₀ s : State) : Prop :=
  RB p r s₀ s ∧ PolyIs s.mem (pa s (pT p.ℓ r)) (rU p σ r)
def RF3 (mont : Bool) (p : Params) (σ : State) (r : Nat) (s₀ s : State) : Prop :=
  RB p r s₀ s ∧ (hat mont).Is s.mem (pa s (pT p.ℓ r)) (ntt (rU p σ r))
/-- After `Σₛ Â[r, s] ẑ[s] - ĉ t̂₁[r]`, `w′`, and `w′₁`. -/
def RF5 (mont : Bool) (p : Params) (σ : State) (A' : Nat → Nat → Poly) (cH : Poly) (r : Nat) (s₀ s : State) : Prop :=
  RB p r s₀ s ∧ (sum mont).Is s.mem (pa s pW) (encode mont (sub (rDot p σ A' r) (rCT p σ cH r)))
def RF6 (p : Params) (σ : State) (A' : Nat → Nat → Poly) (cH : Poly) (r : Nat) (s₀ s : State) : Prop :=
  RB p r s₀ s ∧ PolyIs s.mem (pa s pW) (wRow p (vPk p σ) (vSig p σ) A' (ntt cH) r)

theorem RB.acc {s₀ s s' : State} (hb : RB p r s₀ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (e : s'.gpr .r15 = s.gpr .r15) (hw : ∀ w ∈ ws, w ∈ wsR p r) : RB p r s₀ s' :=
  ⟨hb.1.accR hP hw, e.trans hb.2⟩

variable {P : Prims} (C : PrimsOk P) (hp : p ∈ params) (hv : VPre p σ) {Q : Prop} [Decidable Q] (hr : r < p.k)
  {s₀ : State} (hs : SR P.montgomery p h A' Q cH r e σ s₀)
include C hp hv hr hs

theorem row1_ok {s : State} (hf : RB p r s₀ s) :
    WP isa (unpackT1At P (.r14, 32 + 320 * r) (pT p.ℓ r)) s (RF2 p σ r s₀) := by
  have R := rowC hp hr
  have L := (hs.t.lay hp hv).post hf.1
  refine WP.mono (unpackT1At_ok C.unpackT1 L R.t1) fun s' ⟨hP, e, hq⟩ => ⟨hf.acc hP e (sub1 (wsR_mem p r).2.1), ?_⟩
  rw [(hs.t.step hp hv hf.1 (keepC_spec R.keep).1).pkSlice R.pk] at hq
  rw [pa_rbx hP]
  exact hq

theorem row2_ok {s : State} (hf : RF2 p σ r s₀ s) : WP isa (nttAt P (pT p.ℓ r)) s (RF3 P.montgomery p σ r s₀) := by
  have R := rowC hp hr
  have L := (hs.t.lay hp hv).post hf.1.1
  refine WP.mono (ipAt_ok C.ntt L R.ipT hf.2.1) fun s' ⟨hP, e, hq⟩ => ⟨hf.1.acc hP e
    (sub2 (wsR_mem p r).2.1 (wsR_mem p r).2.2.1), ?_⟩
  rw [pa_rbx hP, ← hf.2.2]
  exact hq

omit C in
/-- The factors of the sum of products. -/
theorem RF3.fac (he : p.ℓ * (r + 1) ≤ e) {s : State} (hf : RF3 P.montgomery p σ r s₀ s)
    (h8 : σ.gpr .r8 = 0) :
    ((hat P.montgomery).Is s.mem (pa s (famP (pT p.ℓ r) 0)) (t1Hat (vPk p σ) r) ∧ (hat P.montgomery).Is s.mem (pa s (famP pN 0)) (sub zero (ntt cH))) ∧
      ∀ j < p.ℓ, (Representation.row P.montgomery (j + 1)).Is s.mem (pa s (famP (pT p.ℓ r) (j + 1))) (A' r j) ∧
        (hat P.montgomery).Is s.mem (pa s (famP pN (j + 1))) (zHat p (vSig p σ) j) := by
  have R := rowC hp hr
  have L := hs.t.lay hp hv
  obtain ⟨_, _, hZ, hA, _⟩ := keepC_spec R.keep
  refine ⟨⟨hf.2, L.keepForm hf.1.1 R.keepN hs.nc⟩, fun j hj => ?_⟩
  rw [famP_pT, famP_pN]
  exact ⟨row_of _ (L.keepPoly hf.1.1 (hA r hr (Nat.le_refl _) j hj) (hs.a h8 r hr (Nat.le_refl _) j hj
    (by unfold Done; rw [Nat.mul_add] at he; omega_using [he, hj]))),
    L.keepForm hf.1.1 (hZ j hj (by have := kl_le p hp; omega_using [hj, this])) (hs.zHat hj)⟩

omit C in
theorem RF3.red (he : p.ℓ * (r + 1) ≤ e) {s : State} (hf : RF3 P.montgomery p σ r s₀ s)
    (h8 : σ.gpr .r8 = 0) : (∀ j < p.ℓ + 1, (Representation.row P.montgomery j).Ok s.mem (pa s (famP (pT p.ℓ r) j))) ∧
    ∀ j < p.ℓ + 1, (hat P.montgomery).Ok s.mem (pa s (famP pN j)) := by
  obtain ⟨h0, hj⟩ := RF3.fac hp hv hr hs he hf h8
  exact ⟨fun j => match j with | 0 => fun _ => h0.1.1 | j + 1 => fun h => (hj j (Nat.lt_of_succ_lt_succ h)).1.1,
    fun j => match j with | 0 => fun _ => h0.2.1 | j + 1 => fun h => (hj j (Nat.lt_of_succ_lt_succ h)).2.1⟩

theorem row3_ok (he : p.ℓ * (r + 1) ≤ e) {s : State} (hf : RF3 P.montgomery p σ r s₀ s) (h8 : σ.gpr .r8 = 0) :
    WP isa (dot P p r) s (RF5 P.montgomery p σ A' cH r s₀) := by
  have R := rowC hp hr
  have hd := RF3.red hp hv hr hs he hf h8
  obtain ⟨h0, hj⟩ := RF3.fac hp hv hr hs he hf h8
  refine WP.mono (dotAt_ok (C.dot _ R.l) ((hs.t.lay hp hv).post hf.1.1) R.dot hd.1 hd.2) fun s' ⟨hP, e, hq⟩ =>
    ⟨hf.1.acc hP e (sub1 (wsR_mem p r).1), ?_⟩
  rw [VG.Proof.MlDsa.Arith.dotNTT_head,
    show Representation.row P.montgomery 0 = hat P.montgomery from rfl, h0.1.2, h0.2.2,
    VG.Proof.MlDsa.Arith.dotNTT_congr (fun j h => (hj j h).1.2) (fun j h => (hj j h).2.2), dotNTT,
    VG.Proof.MlDsa.Verify.foldl_dot, VG.Proof.MlDsa.Arith.add_mul_neg] at hq
  rw [pa_rbx hP]
  exact hq

theorem row5_ok {s : State} (hf : RF5 P.montgomery p σ A' cH r s₀ s) : WP isa (invNttAt P pW) s (RF6 p σ A' cH r s₀) := by
  have R := rowC hp hr
  have L := (hs.t.lay hp hv).post hf.1.1
  refine WP.mono (ipAt_ok C.invNtt L R.ipW hf.2.1) fun s' ⟨hP, e, hq⟩ => ⟨hf.1.acc hP e
    (sub2 (wsR_mem p r).1 (wsR_mem p r).2.2.1), ?_⟩
  rw [pa_rbx hP]
  rw [hf.2.2] at hq
  rw [inverse_encode] at hq
  exact hq

omit C in
/-- Each coefficient of the hint is 0 or 1. -/
theorem RB.hint {s : State} (hf : RB p r s₀ s) : ∀ i < n, (coeffAt s.mem (pa s (pH r)) i).toNat ≤ 1 := fun i hi => by
  have hh := (hs.t.lay hp hv).keepHint hf.1 (keepC_spec (rowC hp hr).keep).2.1 hs.hint
  rw [hintRow_pa s r, coeffAt_row, hh.2 r hr i hi]
  cases (h.getD r (Vector.replicate n false))[i]! <;> decide

theorem row6_ok {s : State} (hf : RF6 p σ A' cH r s₀ s) :
    WP isa (useHintPackAt P (pH r) pW p.γ₂ (sc (oB + w1Len p * r)) (w1Len p)) s fun s' =>
      SR P.montgomery p h A' Q cH (r + 1) e σ s' ∧ PPostB s₀ s' (wsR p r) := by
  have R := rowC hp hr
  have L₀ := hs.t.lay hp hv
  have L := L₀.post hf.1.1
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec R.keep
  have hh := L₀.keepHint hf.1.1 hH hs.hint
  refine WP.mono (useHintPackAt_ok C.useHintPack L R.g2 R.len R.uh hf.2.1 (RB.hint hp hv hr hs hf.1)) fun s' ⟨hP, e', hq⟩ => ?_
  rw [hintRow_pa s r, hintAt_row hh hr, hf.2.2] at hq
  have H := hf.1.1.accR hP (sub1 (wsR_mem p r).2.2.2)
  refine ⟨⟨⟨hs.t.step hp hv H tk, L₀.keepHint H hH hs.hint,
    fun h8 r' hr' hl c hc hd => L₀.keepPoly H (hA r' hr' (Nat.le_of_succ_le hl) c hc)
      (hs.a h8 r' hr' (Nat.le_of_succ_le hl) c hc hd), hs.ak,
    fun h8 k hk => by rw [L₀.keepBytes H (hO k hk), hs.rho h8 k hk],
    hs.zKeep hp L₀ H hZ, L₀.keepPoly H R.keepC' hs.c,
    fun r' hr' => ?_, by rw [e', hf.1.2]; exact hs.r15⟩, L₀.keepForm H R.keepN hs.nc⟩, H⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
  · rw [L₀.keepBytes H (R.rows r' hlt)]; exact hs.rows r' hlt
  · rw [pa_rbx hP]
    exact hq

omit C hp hv [Decidable Q] hr hs in
/-- What the products with a row of the key need of the layout. -/
theorem keyRow_chk : ∀ p ∈ params, inB (vB p) (sc oFL) 8 = true ∧
    (∀ r < p.k, dotChk ([(.r14, matrixPublicKeyBytes p), (.r12, 64), (.r13, p.sigLen)] ++ vW p) (vW p) (p.ℓ + 1) pW
      (pKey p r) pN = true) ∧
    ∀ b ∈ [(Reg.r14, matrixPublicKeyBytes p), (.r12, 64), (.r13, p.sigLen)] ++ vW p, b.2 < 2 ^ 31 := by decide +kernel

omit C in
theorem keyFlag_ok {s : State} (hf : RB p r s₀ s) :
    WP isa (.block testFlag) s fun s1 => RB p r s₀ s1 ∧ s1.zf = some (σ.gpr .r8 == 0) := by
  have R := rowC hp hr
  obtain ⟨cF, _⟩ := keyRow_chk p hp
  have t := hs.t.step hp hv hf.1 (keepC_spec R.keep).1
  refine WP.mono (testFlag_ok t ((t.lay hp hv).inR cF)) fun s1 ⟨hP1, e1, _, hz⟩ =>
    ⟨hf.acc hP1 e1 (fun _ h => absurd h (List.not_mem_nil)), hz⟩

/-- The layout with the whole key. -/
abbrev vRk (p : Params) : List (Reg × Nat) := [(.r14, matrixPublicKeyBytes p), (.r12, 64), (.r13, p.sigLen)]

omit C in
theorem RB.layK {s : State} (hf : RB p r s₀ s) (h8 : σ.gpr .r8 ≠ 0) : Lay (vRk p) (vW p) s := by
  have t := hs.t.step hp hv hf.1 (keepC_spec (rowC hp hr).keep).1
  exact t.layL (by unfold pkL; rw [ifn h8]) (keyRow_chk p hp).2.2 hv

omit C hp hs in
/-- A polynomial of the key's rows, unchanged since entry. -/
theorem T.keyPoly {s : State} (t : T p σ s) (h8 : σ.gpr .r8 ≠ 0) {i : Nat} (hi : i < p.ℓ + 1) {f : Poly}
    (h : PolyIs σ.mem (kAddr p σ r i) f) : PolyIs s.mem (pa s (famP (pKey p r) i)) f := by
  have hL : pkL p σ = matrixPublicKeyBytes p := by unfold pkL; rw [ifn h8]
  have d1 := hv.d1; have k1 := hv.k1
  rw [hL] at d1 k1
  have hle := MatrixKey.poly_le p p.pkLen hr hi
  have hsub : Region.Sub ⟨kAddr p σ r i, 1024⟩ ⟨σ.gpr .rdi, matrixPublicKeyBytes p⟩ := Offset.sub_base _ hle
  have e : pa s (famP (pKey p r) i) = kAddr p σ r i := by
    simp only [pKey, pa, t.r14, kAddr, Nat.mul_add, Nat.add_assoc]
  rw [e]
  refine Proof.MlDsa.Verify.polyIs_frame t.fr (fun R' hR' => ?_) h
  rw [hv.wr] at hR'
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hR'
  rcases hR' with rfl | rfl
  exacts [d1.sub_left hsub, (k1.sub_right hsub).symm]

omit C in
/-- The factors of the sum of products with a row of the key. -/
theorem RB.kfac {s : State} (hf : RB p r s₀ s) (h8 : σ.gpr .r8 ≠ 0) :
    ((hat P.montgomery).Is s.mem (pa s (famP (pKey p r) 0)) (t1Hat (vPk p σ) r) ∧ (hat P.montgomery).Is s.mem (pa s (famP pN 0)) (sub zero (ntt cH))) ∧
      ∀ j < p.ℓ, (Representation.row P.montgomery (j + 1)).Is s.mem (pa s (famP (pKey p r) (j + 1))) (A' r j) ∧
        (hat P.montgomery).Is s.mem (pa s (famP pN (j + 1))) (zHat p (vSig p σ) j) := by
  have R := rowC hp hr
  have L := hs.t.lay hp hv
  obtain ⟨tk, _, hZ, _⟩ := keepC_spec R.keep
  have t := hs.t.step hp hv hf.1 tk
  refine ⟨⟨hat_of (t.keyPoly hv hr h8 (by omega_using []) ((hv.key h8).1 r hr)), L.keepForm hf.1 R.keepN hs.nc⟩, fun j hj => ?_⟩
  rw [famP_pN]
  exact ⟨row_of _ (t.keyPoly hv hr h8 (by omega_using [hj]) (hs.ak h8 r hr j hj)),
    L.keepForm hf.1 (hZ j hj (by have := kl_le p hp; omega_using [hj, this])) (hs.zHat hj)⟩

omit C in
theorem RB.kred {s : State} (hf : RB p r s₀ s) (h8 : σ.gpr .r8 ≠ 0) :
    (∀ j < p.ℓ + 1, (Representation.row P.montgomery j).Ok s.mem (pa s (famP (pKey p r) j))) ∧ ∀ j < p.ℓ + 1, (hat P.montgomery).Ok s.mem (pa s (famP pN j)) := by
  obtain ⟨h0, hj⟩ := RB.kfac hp hv hr hs hf h8
  exact ⟨fun j => match j with | 0 => fun _ => h0.1.1 | j + 1 => fun h => (hj j (Nat.lt_of_succ_lt_succ h)).1.1,
    fun j => match j with | 0 => fun _ => h0.2.1 | j + 1 => fun h => (hj j (Nat.lt_of_succ_lt_succ h)).2.1⟩

theorem keyDot_ok {s : State} (hf : RB p r s₀ s) (h8 : σ.gpr .r8 ≠ 0) :
    WP isa (dotAt P (p.ℓ + 1) pW (pKey p r) pN) s (RF5 P.montgomery p σ A' cH r s₀) := by
  have R := rowC hp hr
  have hd := RB.kred hp hv hr hs hf h8
  obtain ⟨h0, hj⟩ := RB.kfac hp hv hr hs hf h8
  refine WP.mono (dotAt_ok (C.dot _ R.l) (RB.layK hp hv hr hs hf h8) ((keyRow_chk p hp).2.1 r hr) hd.1 hd.2)
    fun s' ⟨hP, e, hq⟩ => ⟨hf.acc hP e (sub1 (wsR_mem p r).1), ?_⟩
  rw [VG.Proof.MlDsa.Arith.dotNTT_head,
    show Representation.row P.montgomery 0 = hat P.montgomery from rfl, h0.1.2, h0.2.2,
    VG.Proof.MlDsa.Arith.dotNTT_congr (fun j h => (hj j h).1.2) (fun j h => (hj j h).2.2), dotNTT,
    VG.Proof.MlDsa.Verify.foldl_dot, VG.Proof.MlDsa.Arith.add_mul_neg] at hq
  rw [pa_rbx hP]
  exact hq

theorem keyRow_ok (he : p.ℓ * (r + 1) ≤ e) {s : State} (hf : RB p r s₀ s) :
    WP isa (keyRow P p r) s (RF5 P.montgomery p σ A' cH r s₀) := by
  unfold keyRow
  refine WP.seq (WP.mono (keyFlag_ok hp hv hr hs hf) fun s1 ⟨hf1, hz⟩ => ?_)
  refine WP.ite (M := isa) (!(σ.gpr .r8 == 0)) (show s1.zf.map (!·) = _ by rw [hz]; rfl)
    (fun hb => keyDot_ok C hp hv hr hs hf1 (by simpa using hb))
    fun hb => WP.seq (WP.mono (WP.seq (WP.mono (row1_ok C hp hv hr hs hf1) fun _ h2 => row2_ok C hp hv hr hs h2))
      fun _ h3 => row3_ok C hp hv hr hs he h3 (by simpa using hb))

omit C hp hv hr hs in
theorem RB.refl (s : State) : RB p r s s := ⟨PostB.refl _ _, rfl⟩

theorem row_ok (he : p.ℓ * (r + 1) ≤ e) : WP isa (row P p r) s₀ fun s' =>
    SR P.montgomery p h A' Q cH (r + 1) e σ s' ∧ PPostB s₀ s' (wsR p r) := by
  unfold row
  exact WP.seq (WP.mono (keyRow_ok C hp hv hr hs he (RB.refl s₀)) fun _ h5 =>
    WP.seq (WP.mono (row5_ok C hp hv hr hs h5) fun _ h6 => row6_ok C hp hv hr hs h6))

end Row

/-! ## The rows, the hash and the comparison -/

theorem bytesAt_rows {m : Mem} {a : Addr} {L : Nat} {f : Nat → List Byte} :
    ∀ k, (∀ r < k, bytesAt m (a + BitVec.ofNat 64 (L * r)) L = f r) → bytesAt m a (k * L) = (List.range k).flatMap f
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | k + 1, h => by
    rw [Nat.succ_mul, Proof.MlKem.bytesAt_add, bytesAt_rows k (fun r hr => h r (by omega_using [hr])), Nat.mul_comm k L,
      h k (by omega_using []), List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem row_pa (s : State) (L r : Nat) : pa s (sc (oB + L * r)) = pa s (sc oB) + BitVec.ofNat 64 (L * r) := by
  simp only [pa]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `w′₁` of the signature, encoded. -/
abbrev w1Enc (p : Params) (σ : State) (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (cH : Poly) :
    List Byte :=
  (List.range p.k).flatMap fun r => simpleBitPack (w1Row p (vPk p σ) (vSig p σ) A' (ntt cH) h r) (w1Max p)

/-- The row of `w′₁` depends only on the row of `Â`. -/
theorem w1Row_congr {p : Params} {pk sig : List Byte} {A A' : Nat → Nat → Poly} {ch : Poly} {h : List (Vector Bool n)}
    {r : Nat} (he : ∀ c < p.ℓ, A r c = A' r c) : w1Row p pk sig A ch h r = w1Row p pk sig A' ch h r := by
  have hd : ∀ j ≤ p.ℓ, dotAcc p sig A r j = dotAcc p sig A' r j := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun hj => by rw [dotAcc, dotAcc, ih (Nat.le_of_succ_le hj), he j hj]
  unfold w1Row wRow
  rw [hd _ (Nat.le_refl _)]

/-! ## The message of the hash -/

/-- `μ` before the rows of `w′₁`, and the first `d` blocks of them absorbed, but nothing if the key has `Â`. -/
structure Sp (p : Params) (d : Nat) (σ st : State) : Prop where
  mu : bytesAt st.mem (pa st (sc oMu)) 64 = vMu σ
  rep : Spec.Sha3.Repr st.mem (pa st (sc 0)) 136
    (if σ.gpr .r8 = 0 then bytesAt st.mem (pa st (sc oMu)) (136 * d) else [])

/-- A piece that writes `ws` keeps `Sp`. -/
def spKeep (p : Params) (ws : List (Ptr × Nat)) (d : Nat) : Bool :=
  keepB (vB p) ws (sc oMu) 64 && keepB (vB p) ws (sc oMu) (136 * d) && keepB (vB p) ws (sc 0) 200

theorem Sp.keep {p : Params} {d : Nat} {σ s s' : State} (h : Sp p d σ s) (L : Lay (vR p) (vW p) s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hc : spKeep p ws d = true) : Sp p d σ s' := by
  simp only [spKeep, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have e := L.keepBytes hP c3
  rw [pa_rbx hP] at e
  exact ⟨by rw [L.keepBytes hP c1, h.mu], by rw [L.keepBytes hP c2, pa_rbx hP]; exact repr_congr e h.rep⟩

/-- What a piece writing `ws` before row `r` keeps of `SR`. -/
def srChk (p : Params) (ws : List (Ptr × Nat)) (r : Nat) : Bool :=
  keepC p ws 100 r && keepB (vB p) ws pC 1024 && keepB (vB p) ws pN 1024 &&
    (List.range r).all (fun r' => keepB (vB p) ws (sc (oB + w1Len p * r')) (w1Len p))

section
variable {mont : Bool} {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ) {h : List (Vector Bool n)}
  {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {cH : Poly} {r e : Nat} {s : State}

include hp hv in
theorem SR.keep (hs : SR mont p h A' Q cH r e σ s) {s' : State} {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : srChk p ws r = true) : SR mont p h A' Q cH r e σ s' := by
  simp only [srChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec c1
  have L := hs.t.lay hp hv
  exact ⟨⟨hs.t.step hp hv hP tk, L.keepHint hP hH hs.hint,
    fun h8 r' hr' hl c hc' hd => L.keepPoly hP (hA r' hr' hl c hc') (hs.a h8 r' hr' hl c hc' hd), hs.ak,
    fun h8 k hk => by rw [L.keepBytes hP (hO k hk), hs.rho h8 k hk], hs.zKeep hp L hP hZ, L.keepPoly hP c2 hs.c,
    fun r' hr' => by rw [L.keepBytes hP (c4 r' hr')]; exact hs.rows r' hr', by rw [h15]; exact hs.r15⟩,
    L.keepForm hP c3 hs.nc⟩

/-- With `Â` in the key, no entry is sampled. -/
theorem SR.ofKey (hs : SR mont p h A' Q cH r e σ s) (h8 : σ.gpr .r8 ≠ 0) (e' : Nat) : SR mont p h A' Q cH r e' σ s :=
  ⟨⟨hs.t, hs.hint, fun h0 => absurd h0 h8, hs.ak, hs.rho, hs.z, hs.c, hs.rows, hs.r15⟩, hs.nc⟩

theorem Samp.ofKey {q : Bool} (hs : Samp p σ cH e A' q) (h8 : σ.gpr .r8 ≠ 0) (e' : Nat) : Samp p σ cH e' A' q :=
  ⟨fun hq r hr c hc _ => hs.ok hq r hr c hc fun h0 => absurd h0 h8, hs.okC, hs.bad⟩

end

/-- The facts about the parameters that zeroing the Keccak state and copying `μ` need. -/
def openC (p : Params) : Bool :=
  inB (vW p) (sc 0) 200 && sepB (vB p) (.r12, 0) 64 (sc oMu) 64 && inB (vW p) (sc oMu) 64 &&
    srChk p [(sc 0, 200), (sc oMu, 64)] 0 && keepB (vB p) [(sc oMu, 64)] (sc 0) 200 &&
    keepB (vB p) [(sc 0, 200)] (.r12, 0) 64

theorem openChk : ∀ p ∈ params, openC p = true := by decide +kernel

theorem openMsg_ok {mont : Bool} {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ) {h : List (Vector Bool n)}
    {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {cH : Poly} {e : Nat} {s : State}
    (hs : SR mont p h A' Q cH 0 e σ s) :
    WP isa openMsg s fun s' => SR mont p h A' Q cH 0 e σ s' ∧ Sp p 0 σ s' := by
  have cc := openChk p hp
  simp only [openC, Bool.and_eq_true] at cc
  obtain ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := cc
  have L := hs.t.lay hp hv
  unfold openMsg
  refine WP.seq (WP.mono (kzero_ok s (L.cW c0)) fun s₁ ⟨hP₁, f₁, hz⟩ => ?_)
  have L₁ := L.post hP₁
  refine WP.mono (Sign.copy_ok (sc oMu) (.r12, 0) 64 (by decide) (by decide) (by decide) (by decide) (by decide) s₁
    (L₁.inR (sepB_spec c1).1) (L₁.inW c2) (L₁.disj c1)) fun s₂ ⟨hcp, hfr, k⟩ => ?_
  have hP₂ : PPostB s₁ s₂ [(sc oMu, 64)] := postB_of_keep k (by decide) (by simpa using hfr)
  have hP : PPostB s s₂ [(sc 0, 200), (sc oMu, 64)] := hP₁.trans hP₂ (by decide) (by simp) (by simp)
  have h₂ := hs.keep hp hv hP ((k.gpr (by decide)).trans f₁) c3
  refine ⟨h₂, ?_, ?_⟩
  · rw [pa_rbx hP₂, hcp, L.keepBytes hP₁ c5]
    exact hs.t.mu
  · have e := L₁.keepBytes hP₂ c4
    rw [pa_rbx hP₂] at e ⊢
    rw [Nat.mul_zero, show bytesAt s₂.mem (pa s₂ (sc oMu)) 0 = [] from rfl, ite_self]
    exact repr_congr e (repr_nil (by rw [pa_rbx hP₁]; exact hz))

/-! ## Seven entries, with blocks absorbed -/

/-- The bytes of the eight seeds of `SB8` after `ρ`. -/
abbrev wsSB : List (Ptr × Nat) := (List.range 8).flatMap wsS

def seedsChk (p : Params) : Bool :=
  (List.range 8).all fun j => inB (vW p) (sc (oSB8 + 34 * j + 32)) 1 && inB (vW p) (sc (oSB8 + 34 * j + 33)) 1 &&
    (List.range j).all (fun k => keepB (vB p) (wsS j) (sc (oSB8 + 34 * k)) 34) &&
    (List.range 8).all (fun k => keepB (vB p) (wsS j) (sc (oSB8 + 34 * k)) 32)

theorem seedsChk_all : ∀ p ∈ params, seedsChk p = true := by decide +kernel

/-- After the bytes of the first `j` seeds of `SB8`, for the entries `e + k`, from `s₀`. -/
structure SeedI (p : Params) (σ : State) (e : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  b : PPostB s₀ s wsSB
  r15 : s.gpr .r15 = s₀.gpr .r15
  rho : ∀ k < 8, bytesAt s.mem (pa s (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  done : ∀ k < j, bytesAt s.mem (pa s (sc (oSB8 + 34 * k))) 34 = aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)

theorem seed_ok {p : Params} (hp : p ∈ params) {σ s : State} (L : Lay (vR p) (vW p) s) {e : Nat}
    (he : e + 8 ≤ p.k * p.ℓ) {j : Nat} (hj : j < 8) {st : State} (g : SeedI p σ e s j st) :
    WP isa (.block (setSR p e j)) st (SeedI p σ e s (j + 1)) := by
  have hkl := kl_le p hp
  have hck := List.all_eq_true.mp (seedsChk_all p hp) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hck
  obtain ⟨⟨⟨h32, h33⟩, hk⟩, hrk⟩ := hck
  obtain ⟨hr, hc⟩ := entry_lt hp (show e + j < p.k * p.ℓ by omega_using [he, hj])
  have L := L.post g.b
  unfold setSR
  refine WP.mono (setB2At_ok L (oSB8 + 34 * j) h32 h33 ((e + j) % p.ℓ) ((e + j) / p.ℓ)
    (by omega_using [hc, hkl]) (by omega_using [hr, hkl])) fun s₁ ⟨hP₁, h15₁, hm₁⟩ =>
    ⟨g.b.trans hP₁ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide)
      (fun _ h => h) (fun w hw => List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hw⟩), h15₁.trans g.r15,
      fun k hk' => by rw [L.keepBytes hP₁ (hrk k hk'), g.rho k hk'], fun k hk' => ?_⟩
  rcases (by omega_using [hk'] : k < j ∨ k = j) with hk' | rfl
  · rw [L.keepBytes hP₁ (hk k hk'), g.done k hk']
  · rw [pa_rbx hP₁, hm₁, seed_bytes, g.rho k hj, aSeed, integerToBytes_one, integerToBytes_one]

theorem SeedI.zero {p : Params} {σ s : State} (e : Nat)
    (hr : ∀ k < 8, bytesAt s.mem (pa s (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)) : SeedI p σ e s 0 s :=
  ⟨PostB.refl _ _, rfl, hr, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem seeds_ok {p : Params} (hp : p ∈ params) {σ s : State} (L : Lay (vR p) (vW p) s)
    (hr : ∀ k < 8, bytesAt s.mem (pa s (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)) {e : Nat} (he : e + 8 ≤ p.k * p.ℓ) :
    WP isa (seqR (fun k => .block (setSR p e k)) 0 8) s (SeedI p σ e s 8) :=
  seqR_ok (I := fun j => SeedI p σ e s j) 8 0 (fun j _ hj _ g => seed_ok hp L he (by omega_using [hj]) g) s (.zero e hr)

theorem SeedI.seed {p : Params} {σ : State} {e : Nat} {s₀ s : State} (g : SeedI p σ e s₀ 8 s) {k : Nat} (hk : k < 8) :
    seed4 s.mem (pa s (sc oSB8)) k = aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := by
  unfold seed4
  rw [show pa s (sc oSB8) + BitVec.ofNat 64 (34 * k) = pa s (sc (oSB8 + 34 * k)) by
    simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact g.done k hk

/-- What the call for entries `e + 1, …, e + 7` writes, and all that the seven entries do. -/
abbrev wsK (p : Params) (e : Nat) : List (Ptr × Nat) := [(pS (20 + (e + 1)), 7168), (sc (oR8 p), 9216), (sc 0, 200)]
abbrev wsH (p : Params) (e : Nat) : List (Ptr × Nat) := wsSB ++ wsK p e

/-- The facts about the parameters the entries `e + 1, …, e + 7` before row `r` need, with the blocks
`d, …, d + m - 1` of the message. -/
def batchChk (p : Params) (e d m r : Nat) : Bool :=
  rej7Chk (vB p) (vW p) (pS (20 + e)) (sc (oR8 p)) (sc (oMu + 136 * d)) m &&
    inB (vB p) (pS (20 + (e + 1))) 7168 && inB (vW p) (pS (20 + (e + 1))) 7168 &&
    decide (e + 8 ≤ p.k * p.ℓ) && decide (p.ℓ * r ≤ e + 1) &&
    keepChk p (wsH p e) && (List.range 8).all (fun k => keepB (vB p) (wsH p e) (sc (oSB8 + 34 * k)) 32) &&
    keepB (vB p) (wsH p e) pC 1024 && keepB (vB p) (wsH p e) pN 1024 &&
    (List.range r).all (fun r' => keepB (vB p) (wsH p e) (sc (oB + w1Len p * r')) (w1Len p)) &&
    (List.range (e + 1)).all (fun i => keepB (vB p) (wsH p e) (pS (20 + i)) 1024) &&
    keepB (vB p) (wsH p e) (sc oMu) 64 && keepB (vB p) (wsH p e) (sc oMu) (136 * d + 136 * m) &&
    keepB (vB p) wsSB (sc 0) 200 && keepB (vB p) wsSB (sc (oMu + 136 * d)) (136 * m) &&
    keepB (vB p) [(pS (20 + (e + 1)), 7168)] (sc 0) 200

structure BatchC (p : Params) (e d m r : Nat) : Prop where
  rej : Rej7L (vB p) (vW p) (pS (20 + e)) (sc (oR8 p)) (sc (oMu + 136 * d)) m
  ia : inB (vB p) (pS (20 + (e + 1))) 7168 = true
  wa : inB (vW p) (pS (20 + (e + 1))) 7168 = true
  le : e + 8 ≤ p.k * p.ℓ
  lr : p.ℓ * r ≤ e + 1
  keep : keepChk p (wsH p e) = true
  rho : ∀ k < 8, keepB (vB p) (wsH p e) (sc (oSB8 + 34 * k)) 32 = true
  c : keepB (vB p) (wsH p e) pC 1024 = true
  nc : keepB (vB p) (wsH p e) pN 1024 = true
  rows : ∀ r' < r, keepB (vB p) (wsH p e) (sc (oB + w1Len p * r')) (w1Len p) = true
  a : ∀ i < e + 1, keepB (vB p) (wsH p e) (pS (20 + i)) 1024 = true
  mu : keepB (vB p) (wsH p e) (sc oMu) 64 = true
  msg : keepB (vB p) (wsH p e) (sc oMu) (136 * d + 136 * m) = true
  st : keepB (vB p) wsSB (sc 0) 200 = true
  dat : keepB (vB p) wsSB (sc (oMu + 136 * d)) (136 * m) = true
  st' : keepB (vB p) [(pS (20 + (e + 1)), 7168)] (sc 0) 200 = true

theorem batchC {p : Params} {e d m r : Nat} (h : batchChk p e d m r = true) : BatchC p e d m r := by
  simp only [batchChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩ := h
  exact ⟨rej7Chk_spec c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩

theorem pS_succ (e : Nat) : ((pS (20 + e)).1, (pS (20 + e)).2 + 1024) = pS (20 + (e + 1)) := by
  simp only [oP, Prod.mk.injEq, true_and]; omega_using []

theorem wsH_bases (p : Params) (e : Nat) : ∀ w ∈ wsK p e, w.1.1 ∈ bases := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by decide, by decide, by decide⟩

section Hept
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
  {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {q : Bool} {cH : Poly} {e d m r : Nat} (R : BatchC p e d m r)
include C hp hv R

/-- The seven entries as the call leaves them, and the state of the sponge. -/
theorem heptCall_ok {s : State} (hs : SR P.montgomery p h A' (q = true) cH r (e + 1) σ s) (h8 : σ.gpr .r8 = 0) :
    WP isa (aHept P p e d m) s fun s' => PPostB s s' (wsH p e) ∧
      (∀ k < 7, Reduced s'.mem (pa s' (pS (20 + (e + 1 + k))))) ∧
      (∃ rr : BitVec 32, (rr = 1 ∨ rr = 0) ∧ s'.gpr .r15 = flag (q = true ∧ rr = 1) ∧
        (rr = 1 → ∀ k < 7, ∃ b : Bounds, rejNTTPoly b.rejNTT (aSeed (vPk p σ) ((e + (k + 1)) / p.ℓ) ((e + (k + 1)) % p.ℓ)) =
          some (polyAt s'.mem (pa s' (pS (20 + (e + 1 + k)))))) ∧
        (rr = 0 → ∃ k < 7, rejNTTPoly minBounds.rejNTT (aSeed (vPk p σ) ((e + (k + 1)) / p.ℓ) ((e + (k + 1)) % p.ℓ)) = none)) ∧
      ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 msg → msg.length % 136 = 0 →
        Spec.Sha3.Repr s'.mem (pa s' (sc 0)) 136 (msg ++ bytesAt s.mem (pa s (sc (oMu + 136 * d))) (136 * m)) := by
  have L := hs.t.lay hp hv
  unfold aHept
  refine WP.seq (WP.mono (seeds_ok hp L (hs.rho h8) R.le) fun s₁ g => ?_)
  have L₁ := L.post g.b
  have hrej := R.rej
  refine WP.mono (sampledK_ok (K := 7) (ws := wsK p e)
    (F := fun k b => rejNTTPoly b.rejNTT (aSeed (vPk p σ) ((e + (k + 1)) / p.ℓ) ((e + (k + 1)) % p.ℓ)))
    (R := fun x => pa x (sc 0) = pa s₁ (sc 0) ∧ ∀ msg, Spec.Sha3.Repr s₁.mem (pa s₁ (sc 0)) 136 msg → msg.length % 136 = 0 →
      Spec.Sha3.Repr x.mem (pa s₁ (sc 0)) 136 (msg ++ bytesAt s₁.mem (pa s₁ (sc (oMu + 136 * d))) (136 * m)))
    L₁ (by decide) (by decide) R.ia R.wa (g.r15.trans hs.r15) (List.mem_cons_self ..)
    (fun x y Lx hxy ⟨ex, hx⟩ => ⟨(pa_rbx hxy _).trans ex, fun msg hm hl => ?_⟩)
    (WP.mono (rej7At_ok C.rej7 L₁ hrej) fun s₂ ⟨hP, h15, hred, ho, hsp⟩ => ?_)) fun s₂ ⟨hP, hred, hrr, e₀, hsp⟩ => ?_
  · have := Lx.keepBytes hxy R.st'
    rw [pa_rbx hxy, ex] at this
    exact repr_congr this (hx msg hm hl)
  · rw [pS_succ] at hP hred ho
    refine ⟨hP, h15, hred, ?_, pa_rbx hP _, hsp⟩
    rcases ho with ⟨h1, hb⟩ | ⟨h0, k, hk, hn⟩
    · exact .inl ⟨h1, fun k hk => by rw [← g.seed (by omega_using [hk])]; exact hb k hk⟩
    · exact .inr ⟨h0, k, hk, by rw [← g.seed (by omega_using [hk])]; exact hn⟩
  have e₂ : ∀ k, poly4 (pa s₁ (pS (20 + (e + 1)))) k = pa s₂ (pS (20 + (e + 1 + k))) := fun k => by
    rw [pa_poly4, pa_rbx hP]
  simp only [e₂] at hred hrr
  refine ⟨g.b.trans hP (wsH_bases p e) (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    hred, hrr, fun msg hm hl => ?_⟩
  have e₃ := L.keepBytes g.b R.st
  rw [pa_rbx g.b] at e₃
  rw [e₀, ← L.keepBytes g.b R.dat]
  exact hsp msg (by rw [pa_rbx g.b]; exact repr_congr e₃ hm) hl

theorem hept_ok {s : State} (hs : SR P.montgomery p h A' (q = true) cH r (e + 1) σ s) (h8 : σ.gpr .r8 = 0) :
    WP isa (aHept P p e d m) s fun s' =>
      (∃ A'' q', SR P.montgomery p h A'' (q' = true) cH r (e + 8) σ s' ∧
        (Samp p σ cH (e + 1) A' q → Samp p σ cH (e + 8) A'' q')) ∧ (Sp p d σ s → Sp p (d + m) σ s') := by
  have L := hs.t.lay hp hv
  have hkl := kl_le p hp
  obtain ⟨tk, hH, hZ⟩ := keepChk_spec R.keep
  refine WP.mono (heptCall_ok C hp hv R hs h8) fun s' ⟨hP, hred, ⟨rr, hrr, h15, hs1, hs0⟩, hsp⟩ => ⟨⟨fun r' c' =>
    if p.ℓ * r' + c' < e + 1 then A' r' c' else polyAt s'.mem (pa s' (pA p.ℓ r' c')), q && (rr == 1), ⟨⟨hs.t.step hp hv hP tk,
    L.keepHint hP hH hs.hint, fun h8 r' hr' hl c hc hd => ?_, fun h0 => absurd h8 h0,
    fun h8 k hk => by rw [L.keepBytes hP (R.rho k hk), hs.rho h8 k hk], hs.zKeep hp L hP fun i hi _ => hZ i hi,
    L.keepPoly hP R.c hs.c, fun r' hr' => ?_, by rw [h15]; exact flag_congr (by cases q <;> simp)⟩,
    L.keepForm hP R.nc hs.nc⟩, fun hS => ⟨fun hq r' hr' c hc hd => ?_, fun hq => ?_, fun hq => ?_⟩⟩, fun hS => ?_⟩
  · unfold Done at hd
    by_cases hx : p.ℓ * r' + c < e + 1
    · have := L.keepPoly hP (by rw [pA_eq]; exact R.a _ hx) (hs.a h8 r' hr' hl c hc hx)
      simpa only [ifp hx] using this
    · have := hred (p.ℓ * r' + c - (e + 1)) (by omega_using [hx, hd])
      rw [show e + 1 + (p.ℓ * r' + c - (e + 1)) = p.ℓ * r' + c by omega_using [hx], ← pA_eq] at this
      simp only [ifn hx]
      exact ⟨this, rfl⟩
  · rw [L.keepBytes hP (R.rows r' hr'), hs.rows r' hr']
    refine congrArg (simpleBitPack · _) (w1Row_congr fun c hc => ?_)
    have h1 := Nat.mul_le_mul_left p.ℓ hr'
    have h2 := R.lr
    rw [Nat.mul_succ] at h1
    simp only [ifp (show p.ℓ * r' + c < e + 1 by omega_using [h1, h2, hc])]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hq
    have hd := hd h8
    unfold Done at hd
    by_cases hx : p.ℓ * r' + c < e + 1
    · simpa only [ifp hx] using hS.ok hq.1 r' hr' c hc fun _ => hx
    · obtain ⟨b, hb⟩ := hs1 hq.2 (p.ℓ * r' + c - (e + 1)) (by omega_using [hx, hd])
      obtain ⟨er, ec⟩ := rc_eq hc (show p.ℓ * r' + c = e + (p.ℓ * r' + c - (e + 1) + 1) by omega_using [hx])
      rw [← er, ← ec, show e + 1 + (p.ℓ * r' + c - (e + 1)) = p.ℓ * r' + c by omega_using [hx], ← pA_eq] at hb
      exact ⟨b, by simpa only [ifn hx] using hb⟩
  · simp only [Bool.and_eq_true] at hq
    exact hS.okC hq.1
  · cases hq' : q
    · exact hS.bad hq'
    · rw [hq'] at hq
      have h0 : rr = 0 := by
        rcases hrr with h1 | h0
        · rw [h1] at hq; cases hq
        · exact h0
      obtain ⟨k, hk, hn⟩ := hs0 h0
      obtain ⟨hr, hc⟩ := entry_lt hp (show e + (k + 1) < p.k * p.ℓ by have := R.le; omega_using [hk, this])
      exact .inl ⟨_, hr, _, hc, hn⟩
  · refine ⟨by rw [L.keepBytes hP R.mu, hS.mu], ?_⟩
    have := hsp _ hS.rep (by rw [ifp h8, Proof.MlKem.bytesAt_length]; omega_using [])
    rw [ifp h8] at this ⊢
    rw [Nat.mul_add, L.keepBytes hP R.msg, Proof.MlKem.bytesAt_add]
    rwa [show pa s (sc (oMu + 136 * d)) = pa s (sc oMu) + BitVec.ofNat 64 (136 * d) by
      simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this

end Hept

/-- What a test of the flag needs before row `r`. -/
theorem nilChk : ∀ p ∈ params, inB (vB p) (sc oFL) 8 = true ∧ ∀ r < p.k + 1, srChk p [] r = true := by decide +kernel

theorem Sp.nil {p : Params} {d : Nat} {σ s s' : State} (h : Sp p d σ s) (hP : PPostB s s' []) (hm : s'.mem = s.mem) :
    Sp p d σ s' :=
  ⟨by rw [hm, pa_rbx hP]; exact h.mu, by rw [hm, pa_rbx hP, pa_rbx hP]; exact h.rep⟩

theorem batch_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
    {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {q : Bool} {cH : Poly} {e d m r : Nat} (R : BatchC p e d m r)
    (hr : r ≤ p.k) {s : State} (hs : SR P.montgomery p h A' (q = true) cH r (e + 1) σ s) :
    WP isa (batch P p e d m) s fun s' =>
      (∃ A'' q', SR P.montgomery p h A'' (q' = true) cH r (e + 8) σ s' ∧
        (Samp p σ cH (e + 1) A' q → Samp p σ cH (e + 8) A'' q')) ∧ (Sp p d σ s → Sp p (d + m) σ s') := by
  obtain ⟨cF, cN⟩ := nilChk p hp
  unfold batch
  refine WP.seq (WP.mono (testFlag_ok hs.t ((hs.t.lay hp hv).inR cF)) fun s₁ ⟨hP, h15, hm, hz⟩ => ?_)
  have h₁ := hs.keep hp hv hP h15 (cN r (Nat.lt_succ_of_le hr))
  refine WP.ite (M := isa) (!(σ.gpr .r8 == 0)) (show s₁.zf.map (!·) = _ by rw [hz]; rfl) (fun hb => WP.block_nil ?_)
    fun hb => WP.mono (hept_ok C hp hv R h₁ (by simpa using hb)) fun s' ⟨h1, h2⟩ => ⟨h1, fun hS => h2 (hS.nil hP hm)⟩
  have h8 : σ.gpr .r8 ≠ 0 := by simpa using hb
  refine ⟨⟨A', q, h₁.ofKey h8 _, fun hS => hS.ofKey h8 _⟩, fun hS => ?_⟩
  have := hS.nil hP hm
  exact ⟨this.mu, by have := this.rep; rw [ifn h8] at this ⊢; exact this⟩

/-! ## The end of the hash, and the comparison -/

abbrev wsAb : List (Ptr × Nat) := [(sc 0, 200), (sc 200, 640)]

/-- The facts about the parameters the end of the hash after `d` blocks needs. -/
def finChk (p : Params) (d : Nat) : Bool :=
  kChk (vB p) (vW p) && pieceChk (vB p) (sc oMu) (msgLen p) && pieceChk (vB p) (sc (oMu + 136 * d)) (msgLen p - 136 * d) &&
    decide (136 * d ≤ msgLen p) && outChk (vB p) (vW p) (sc oCT) p.ctildeLen && tChk p wsAb &&
    tChk p [(sc 0, 200), (sc oCT, p.ctildeLen), (sc 200, 640)] && inB (vB p) (sc oCT) p.ctildeLen &&
    inB (vB p) (.r13, 0) p.ctildeLen && decide (0 < p.ctildeLen) && decide (p.ctildeLen ≤ p.sigLen) &&
    inB (vB p) (sc oFL) 8 && tChk p []

structure FinC (p : Params) (d : Nat) : Prop where
  k : kChk (vB p) (vW p) = true
  m0 : pieceChk (vB p) (sc oMu) (msgLen p) = true
  m : pieceChk (vB p) (sc (oMu + 136 * d)) (msgLen p - 136 * d) = true
  le : 136 * d ≤ msgLen p
  out : outChk (vB p) (vW p) (sc oCT) p.ctildeLen = true
  t : tChk p wsAb = true
  t' : tChk p [(sc 0, 200), (sc oCT, p.ctildeLen), (sc 200, 640)] = true
  ct : inB (vB p) (sc oCT) p.ctildeLen = true
  sig : inB (vB p) (.r13, 0) p.ctildeLen = true
  c0 : 0 < p.ctildeLen
  cl : p.ctildeLen ≤ p.sigLen
  fl : inB (vB p) (sc oFL) 8 = true
  nil : tChk p [] = true

theorem finC {p : Params} {d : Nat} (h : finChk p d = true) : FinC p d := by
  simp only [finChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩

section Fin
variable {P : Prims} (hK : KeccakOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ) {d : Nat}
  (R : FinC p d)
include hK hp hv R

theorem absorbFrom_ok {s : State} (ht : T p σ s) {d' : Nat} (hd : d' = 0 ∨ d' = d) :
    WP isa (absorbFrom P p d') s fun s' => PPostB s s' wsAb ∧ s'.gpr .r15 = s.gpr .r15 ∧
      (Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (sc oMu)) (136 * d')) →
        Spec.Sha3.Repr s'.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (sc oMu)) (msgLen p))) := by
  have hc : pieceChk (vB p) (sc (oMu + 136 * d')) (msgLen p - 136 * d') = true ∧ 136 * d' ≤ msgLen p := by
    rcases hd with rfl | rfl
    exacts [⟨R.m0, Nat.zero_le _⟩, ⟨R.m, R.le⟩]
  refine WP.mono (kabs_ok hK.absorb (ht.lay hp hv) R.k hc.1 (by decide)) fun s' ⟨hP, h15, hR⟩ => ⟨hP, h15, fun h => ?_⟩
  have := hR _ h (by rw [Proof.MlKem.bytesAt_length]; omega_using [])
  rwa [show pa s (sc (oMu + 136 * d')) = pa s (sc oMu) + BitVec.ofNat 64 (136 * d') by
      simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add], ← Proof.MlKem.bytesAt_add,
    Nat.add_sub_cancel' hc.2] at this

theorem absorbRest_ok {s : State} (ht : T p σ s) :
    WP isa (absorbRest P p d) s fun s' => PPostB s s' wsAb ∧ s'.gpr .r15 = s.gpr .r15 ∧
      (Sp p d σ s → Spec.Sha3.Repr s'.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (sc oMu)) (msgLen p))) := by
  unfold absorbRest
  by_cases h0 : d = 0
  · subst h0
    rw [ifp rfl]
    refine WP.mono (absorbFrom_ok hK hp hv R ht (.inl rfl)) fun s' ⟨hP, h15, hR⟩ => ⟨hP, h15, fun hS => hR ?_⟩
    have := hS.rep
    split at this <;> exact this
  rw [ifn h0]
  refine WP.seq (WP.mono (testFlag_ok ht ((ht.lay hp hv).inR R.fl)) fun s₁ ⟨hP, h15, hm, hz⟩ => ?_)
  have t₁ := ht.step hp hv hP R.nil
  have H : ∀ {d'}, (d' = 0 ∨ d' = d) → (Sp p d σ s → Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (sc oMu)) (136 * d'))) →
      WP isa (absorbFrom P p d') s₁ fun s' => PPostB s s' wsAb ∧ s'.gpr .r15 = s.gpr .r15 ∧
        (Sp p d σ s → Spec.Sha3.Repr s'.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (sc oMu)) (msgLen p))) := fun hd hS =>
    WP.mono (absorbFrom_ok hK hp hv R t₁ hd) fun s' ⟨hP', h15', hR⟩ => by
      rw [hm, pa_rbx hP, pa_rbx hP] at hR
      exact ⟨hP.trans hP' (by decide) (fun _ h => absurd h List.not_mem_nil) (fun _ h => h), h15'.trans h15, fun h => hR (hS h)⟩
  refine WP.ite (M := isa) (!(σ.gpr .r8 == 0)) (show s₁.zf.map (!·) = _ by rw [hz]; rfl)
    (fun hb => H (.inl rfl) fun hS => ?_) fun hb => H (.inr rfl) fun hS => ?_
  · have := hS.rep
    rwa [ifn (by simpa using hb : ¬ σ.gpr .r8 = 0)] at this
  · have := hS.rep
    rwa [ifp (by simpa using hb : σ.gpr .r8 = 0)] at this

theorem finish_ok {s : State} (ht : T p σ s) {Q : Prop} [Decidable Q] (hQ : s.gpr .r15 = flag Q) :
    WP isa (finish P p d) s fun s' => T p σ s' ∧ (Sp p d σ s →
      s'.gpr .r15 = flag (Q ∧ H (bytesAt s.mem (pa s (sc oMu)) (msgLen p)) p.ctildeLen = vCt p (vSig p σ))) := by
  have L := ht.lay hp hv
  unfold finish
  refine WP.seq (WP.mono (absorbRest_ok hK hp hv R ht) fun s₁ ⟨hP₁, f₁, hR₁⟩ => ?_)
  have L₁ := L.post hP₁
  refine WP.seq (WP.mono (kpad_ok hK.pad L₁ R.k (pos := msgLen p % 136) (Nat.mod_lt _ (by decide))) fun s₂ ⟨hP₂, f₂, hS₂⟩ => ?_)
  have L₂ := L₁.post hP₂
  have t₂ := (ht.step hp hv hP₁ R.t).step hp hv hP₂ R.t
  refine WP.seq (WP.mono (ksqz_ok hK.squeeze L₂ R.k R.out) fun s₃ ⟨hP₃, f₃, h₃⟩ => ?_)
  have t₃ := t₂.step hp hv hP₃ R.t'
  have L₃ := t₃.lay hp hv
  have f : s₃.gpr .r15 = s.gpr .r15 := by rw [f₃, f₂, f₁]
  refine WP.mono (cmpAnd_ok L₃ R.c0 R.ct R.sig (f.trans hQ)) fun s₄ ⟨hP₄, f₄⟩ => ⟨t₃.step hp hv hP₄ (tChk_nil p hp), fun hS => ?_⟩
  have hR := hS₂ _ (by rw [pa_rbx hP₁]; exact hR₁ hS) (by rw [Proof.MlKem.bytesAt_length])
  rw [f₄, pa_rbx hP₃, h₃, pa_rbx hP₂, hR, squeezeFrom_zero,
    t₃.sigSlice (by have := R.cl; omega_using [this] : 0 + p.ctildeLen ≤ p.sigLen), List.drop_zero]
  exact flag_congr (and_congr_right fun _ => Iff.rfl)

end Fin

/-! ## The rows and the batches -/

/-- What `n` rows from row `r` need after `e` entries, with `d` blocks absorbed. -/
def rowsChk (p : Params) (r n d e : Nat) : Bool :=
  decide (r + n ≤ p.k) && (List.range n).all fun i => spKeep p (wsR p (r + i)) d && decide (p.ℓ * (r + i + 1) ≤ e)

/-- What the batches `bs`, from row `r`, with `d` blocks absorbed and `e` entries sampled, and the end need. -/
def restChk (p : Params) : List Batch → (r d e : Nat) → Bool
  | [], r, d, e => decide (r = p.k) && decide (e = p.k * p.ℓ) && finChk p d
  | b :: bs, r, d, e => decide (e = b.e + 1) && batchChk p b.e d b.m r && rowsChk p r b.n (d + b.m) (b.e + 8) &&
      restChk p bs (r + b.n) (d + b.m) (b.e + 8)

theorem planChk : ∀ p ∈ params, rowsChk p 0 (plan p).rows 0 (8 * (plan p).full) = true ∧
    restChk p (plan p).batches (plan p).rows 0 (8 * (plan p).full) = true := by decide +kernel

section Rest
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p σ)
  {h : List (Vector Bool n)} {cH : Poly}
include C hp hv

theorem rows_ok {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {r n d e : Nat} (hc : rowsChk p r n d e = true) {s : State}
    (hs : SR P.montgomery p h A' Q cH r e σ s) (hS : Sp p d σ s) :
    WP isa (seqR (row P p) r n) s fun s' => SR P.montgomery p h A' Q cH (r + n) e σ s' ∧ Sp p d σ s' := by
  simp only [rowsChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨c1, c2⟩ := hc
  refine seqR_ok (I := fun r' s => SR P.montgomery p h A' Q cH r' e σ s ∧ Sp p d σ s) n r (fun r' h1 h2 st ⟨hs, hS⟩ => ?_)
    s ⟨hs, hS⟩
  obtain ⟨k1, k2⟩ := c2 (r' - r) (by omega_using [h1, h2])
  rw [show r + (r' - r) = r' by omega_using [h1]] at k1 k2
  exact WP.mono (row_ok C hp hv (by omega_using [c1, h2]) hs k2) fun s' ⟨h', hP⟩ => ⟨h', hS.keep (hs.t.lay hp hv) hP k1⟩

/-- At the end: the comparison, with `Â` and `c` as sampled. -/
def FinR (p : Params) (h : List (Vector Bool n)) (cH : Poly) (σ s' : State) : Prop :=
  T p σ s' ∧ ∃ A' q, Samp p σ cH (p.k * p.ℓ) A' q ∧
    s'.gpr .r15 = flag (q = true ∧ H (vMu σ ++ w1Enc p σ h A' cH) p.ctildeLen = vCt p (vSig p σ))

theorem rest_ok : ∀ (bs : List Batch) (r d e : Nat), restChk p bs r d e = true → ∀ {A' : Nat → Nat → Poly} {q : Bool}
    {s : State}, SR P.montgomery p h A' (q = true) cH r e σ s → Samp p σ cH e A' q → Sp p d σ s →
    WP isa (rest P p direct bs r d) s (FinR p h cH σ)
  | [], r, d, e, hc, A', q, s, hs, hq, hS => by
    simp only [restChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, c⟩ := hc
    have hB : bytesAt s.mem (pa s (sc oB)) (p.k * w1Len p) = w1Enc p σ h A' cH :=
      bytesAt_rows p.k fun r hr => by rw [← row_pa]; exact hs.rows r hr
    have eB : pa s (sc oMu) + BitVec.ofNat 64 64 = pa s (sc oB) := by
      simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    refine WP.mono (finish_ok C.keccak hp hv (finC c) hs.t hs.r15) fun s' ⟨t', h'⟩ => ⟨t', A', q, hq, ?_⟩
    rw [h' hS, msgLen, Proof.MlKem.bytesAt_add, hS.mu, eB, hB]
  | b :: bs, r, d, e, hc, A', q, s, hs, hq, hS => by
    simp only [restChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, c1⟩, c2⟩, c3⟩ := hc
    have hr : r ≤ p.k := by
      simp only [rowsChk, Bool.and_eq_true, decide_eq_true_eq] at c2
      exact Nat.le_trans (Nat.le_add_right _ _) c2.1
    exact WP.seq (WP.mono (batch_ok C hp hv (batchC c1) hr hs) fun s₁ ⟨⟨A₁, q₁, h₁, hq₁⟩, hS₁⟩ =>
      WP.seq (WP.mono (rows_ok C hp hv c2 h₁ (hS₁ hS)) fun s₂ ⟨h₂, hS₂⟩ => rest_ok bs _ _ _ c3 h₂ (hq₁ hq) hS₂))

theorem compute_ok {A' : Nat → Nat → Poly} {q : Bool} {s : State}
    (hs : SC P.montgomery p h A' (q = true) 0 cH 0 (8 * (plan p).full) σ s) (hq : Samp p σ cH (8 * (plan p).full) A' q) :
    WP isa (compute P p) s (FinR p h cH σ) := by
  obtain ⟨c1, c2⟩ := planChk p hp
  unfold compute
  refine WP.seq (WP.mono (seqR_ok (I := fun i => SC P.montgomery p h A' (q = true) i cH 0 _ σ) p.ℓ 0
    (fun i _ hi st hst => nttZ_ok C hp hv (by omega_using [hi]) hst) s hs) fun s₁ hs₁ => ?_)
  rw [Nat.zero_add] at hs₁
  refine WP.seq (WP.mono (WP.seq (WP.mono (zeroN_ok hp hv hs₁) fun _ h =>
    WP.seq (WP.mono (negSub_ok hp hv C h.1 h.2) fun _ h => nttN_ok hp hv C h.1 h.2))) fun s₂ hs₂ => ?_)
  refine WP.seq (WP.mono (openMsg_ok hp hv hs₂) fun s₃ ⟨hs₃, hS₃⟩ => ?_)
  refine WP.seq (WP.mono (rows_ok C hp hv c1 hs₃ hS₃) fun s₄ ⟨hs₄, hS₄⟩ => ?_)
  rw [Nat.zero_add] at hs₄
  exact rest_ok C hp hv _ _ _ _ c2 hs₄ hq hS₄

end Rest

end VG.Proof.MlDsa.X86_64.Verify
