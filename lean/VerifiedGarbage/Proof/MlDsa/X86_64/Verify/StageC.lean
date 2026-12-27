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
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values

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

variable {mk : Bool}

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
def hintChk (p : Params) (mk : Bool) : Bool :=
  huChk (vB p mk) (vW p mk) (.r13, oHint p) (p.ω + p.k) (pH 0) (256 * p.k) &&
    tChk p mk [(pH 0, 256 * p.k * 4)] && decide (HuPar (p.ω + p.k) p.ω (256 * p.k)) &&
    decide (oHint p + (p.ω + p.k) ≤ p.sigLen)

theorem hintChk_all : ∀ p ∈ params, ∀ mk : Bool, hintChk p mk = true := by decide +kernel

theorem hint_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ s : State} (hv : VPre p mk σ)
    (h : T p σ s) : WP isa (hint P p) s (S1 p σ) := by
  have hc := hintChk_all p hp mk
  simp only [hintChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have L := h.lay hp hv
  unfold hint
  refine WP.seq (WP.mono (hintUnpackAt_ok C.hintUnpack L c3 c1) fun s₁ ⟨hP₁, _, hq₁⟩ => ?_)
  have h₁ := h.step hp hv hP₁ c2
  refine WP.mono (mov15_ok s₁) fun s₂ ⟨⟨h15, hm₂⟩, k₂⟩ => ?_
  have hP₂ : PPostB s₁ s₂ [] := postB_of_keep k₂ (by decide) (by rw [hm₂]; exact Frame.refl _ _)
  refine ⟨h₁.step hp hv hP₂ (tChk_nil p hp mk), ?_⟩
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
def zChk (p : Params) (mk : Bool) (i : Nat) : Bool :=
  buChk (vB p mk) (vW p mk) (.r13, p.ctildeLen + lenZ p * i) (lenZ p) (pZ i) &&
    decide ((p.γ₁ - 1, p.γ₁) ∈ bitPackParams) && decide (lenZ p = 32 * bitlen (p.γ₁ - 1 + p.γ₁)) &&
    decide (p.ctildeLen + lenZ p * i + lenZ p ≤ p.sigLen) && tChk p mk [(pZ i, 1024)] &&
    keepB (vB p mk) [(pZ i, 1024)] (pH 0) (1024 * p.k) &&
    (List.range i).all (fun i' => keepB (vB p mk) [(pZ i, 1024)] (pZ i') 1024) && nlChk (vB p mk) (pZ i) &&
    decide (p.γ₁ - p.β < 2 ^ 31)

theorem zChk_all : ∀ p ∈ params, ∀ mk : Bool, ∀ i < p.ℓ, zChk p mk i = true := by decide +kernel

theorem zOne_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
    {h : List (Vector Bool n)} {i : Nat} (hi : i < p.ℓ) {s : State} (hs : S2 p h i σ s) :
    WP isa (zOne P p i) s (S2 p h (i + 1) σ) := by
  have hc := zChk_all p hp mk i hi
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
  have t₂ := t₁.step hp hv hP₂ (tChk_nil p hp mk)
  refine WP.mono (and15_ok s₂) fun s₃ ⟨⟨h15₃, hm₃⟩, k₃⟩ => ?_
  have hP₃ : PPostB s₂ s₃ [] := postB_of_keep k₃ (by decide) (by rw [hm₃]; exact Frame.refl _ _)
  have hP₂₃ : PPostB s₁ s₃ [] := PPostB.trans hP₂ hP₃ (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
  refine ⟨t₂.step hp hv hP₃ (tChk_nil p hp mk), ?_, fun i' hi' => ?_, ?_⟩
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

`ρ` to `SB8` (`rhos_ok`), and `c` (`ballStage_ok`), reduced, and `r15` 1 only if
its sampler succeeded, with its output (`S4`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt vRho aSeed)

variable {mk : Bool}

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

/-- The two bytes of seed `j` of `SB8`. -/
abbrev wsS (j : Nat) : List (Ptr × Nat) := [(sc (oSB8 + 34 * j + 32), 1), (sc (oSB8 + 34 * j + 33), 1)]

/-- A state keeps what `S3` says across a piece that writes `ws`. -/
def keepChk (p : Params) (mk : Bool) (ws : List (Ptr × Nat)) : Bool :=
  tChk p mk ws && keepB (vB p mk) ws (pH 0) (1024 * p.k) && (List.range p.ℓ).all (fun i => keepB (vB p mk) ws (pZ i) 1024)

theorem keepChk_spec {p : Params} {ws : List (Ptr × Nat)} (h : keepChk p mk ws = true) :
    tChk p mk ws = true ∧ keepB (vB p mk) ws (pH 0) (1024 * p.k) = true ∧ ∀ i < p.ℓ, keepB (vB p mk) ws (pZ i) 1024 = true := by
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

theorem pa_poly4 (s : State) (e k : Nat) : poly4 (pa s (pS (20 + e))) k = pa s (pS (20 + (e + k))) := by
  unfold poly4
  simp only [pa]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show oP (20 + e) + 1024 * k = oP (20 + (e + k)) by
    simp only [oP]; omega_arith]

/-! ## The matrix in the key -/

/-- Where polynomial `i` of row `r` of the key is. -/
abbrev kAddr (p : Params) (σ : State) (r i : Nat) : Addr :=
  σ.gpr .rdi + BitVec.ofNat 64 (matrixKeyRows p.pkLen + 1024 * ((p.ℓ + 1) * r + i))

/-- `Â[r, c]` in the key, if it has its rows. -/
def keyA (p : Params) (σ : State) (r c : Nat) : Poly := polyAt σ.mem (kAddr p σ r (c + 1))

/-- What the key's rows hold. -/
theorem VPre.key {p : Params} {σ : State} (hv : VPre p mk σ) (h8 : σ.gpr .r8 ≠ 0) :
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

/-- After `ρ` and `c`, with the hint `h` and no entry of `Â`, or all of them in the key. -/
structure S4 (p : Params) (h : List (Vector Bool n)) (σ st : State) : Prop where
  t : T p σ st
  hint : HintIs st.mem (pa st (pH 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs st.mem (pa st (pZ i)) (toRq (vZ p (vSig p σ) i))
  rho : ∀ k < 8, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  redC : Reduced st.mem (pa st pC)
  ok : ∃ q : Bool, st.gpr .r15 = flag (q = true) ∧ Samp p σ (polyAt st.mem (pa st pC)) 0 (keyA p σ) q

abbrev wsC : List (Ptr × Nat) := [(pC, 1024), (sc oSS, 2048)]

/-- The facts about the parameters `c` needs. -/
def sChk (p : Params) (mk : Bool) : Bool :=
  decide (32 ≤ p.pkLen) && ballChk (vB p mk) (vW p mk) (.r13, 0) p.ctildeLen pC &&
    decide ((p.ctildeLen, p.τ) ∈ ballParams) && decide (p.ctildeLen ≤ p.sigLen) && keepChk p mk wsC &&
    inB (vB p mk) pC 1024 && inB (vW p mk) pC 1024 &&
    (List.range 8).all (fun k => keepB (vB p mk) wsC (sc (oSB8 + 34 * k)) 32)

theorem sChk_all : ∀ p ∈ params, ∀ mk : Bool, sChk p mk = true := by decide +kernel

/-- After `ρ` is copied to the first `j` seeds of `SB8`. -/
structure RhoS (p : Params) (h : List (Vector Bool n)) (j : Nat) (σ st : State) : Prop where
  t : T p σ st
  hint : HintIs st.mem (pa st (pH 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs st.mem (pa st (pZ i)) (toRq (vZ p (vSig p σ) i))
  rho4 : ∀ k < j, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  f15 : st.gpr .r15 = flag True

/-- What copying `ρ` to seed `j` of `SB8` needs. -/
def rChk (p : Params) (mk : Bool) (j : Nat) : Bool :=
  sepB (vB p mk) (.r14, 0) 32 (sc (oSB8 + 34 * j)) 32 && inB (vW p mk) (sc (oSB8 + 34 * j)) 32 &&
    keepChk p mk [(sc (oSB8 + 34 * j), 32)] &&
    (List.range j).all (fun k => keepB (vB p mk) [(sc (oSB8 + 34 * j), 32)] (sc (oSB8 + 34 * k)) 32)

theorem rChk_all : ∀ p ∈ params, ∀ mk : Bool, ∀ j < 8, rChk p mk j = true := by decide +kernel

theorem copyK_ok {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ) {h : List (Vector Bool n)} {j : Nat}
    (hj : j < 8) {s : State} (hs : RhoS p h j σ s) :
    WP isa (Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * j)) (.r14, 0) 32) s (RhoS p h (j + 1) σ) := by
  have hc := rChk_all p hp mk j hj
  simp only [rChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c5⟩ := hc
  have hpk : 32 ≤ p.pkLen := by
    have := sChk_all p hp mk
    simp only [sChk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1.1.1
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

theorem rhos_ok {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
    {h : List (Vector Bool n)} {s : State} (hs : S2 p h p.ℓ σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa rhos s (RhoS p h 8 σ) :=
  seqR_ok (I := fun j s => RhoS p h j σ s) 8 0 (fun j _ hj s r => copyK_ok hp hv (by omega_arith) r) s
    ⟨hs.t, hs.hint, hs.z, fun _ h => absurd h (Nat.not_lt_zero _), h15⟩

theorem ballStage_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
    {h : List (Vector Bool n)} {s₂ : State} (hs₂ : RhoS p h 8 σ s₂) :
    WP isa (sampled (ballAt P (.r13, 0) p.ctildeLen p.τ pC) pC) s₂ (S4 p h σ) := by
  have hc := sChk_all p hp mk
  simp only [sChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c12⟩ := hc
  obtain ⟨t8, h8, z8⟩ := keepChk_spec c8
  have L₂ := hs₂.t.lay hp hv
  refine WP.mono (sampled_ok L₂ c9 c10 hs₂.f15 (List.mem_cons_self ..)
    (WP.mono (ballAt_ok C.ball L₂ c6 c5) fun s' ⟨hP, h15', hr', ho⟩ => ⟨hP, h15', hr', ho⟩))
    fun s₃ ⟨hP₃, hred, rr, hrr, h15₃, hs1, hs0⟩ => ?_
  have hct : bytesAt s₂.mem (pa s₂ (.r13, 0)) p.ctildeLen = vCt p (vSig p σ) := by
    rw [hs₂.t.sigSlice (by omega_arith), List.drop_zero]; rfl
  rw [hct] at hs1 hs0
  have ec : pa s₃ pC = pa s₂ pC := hP₃.pa (show Reg.rbx ∈ bases by decide)
  refine ⟨hs₂.t.step hp hv hP₃ t8, L₂.keepHint hP₃ h8 hs₂.hint, fun i hi => L₂.keepPoly hP₃ (z8 i hi) (hs₂.z i hi),
    fun k hk => by rw [L₂.keepBytes hP₃ (c12 k hk), hs₂.rho4 k hk], by rw [ec]; exact hred,
    rr == 1, by rw [h15₃]; exact flag_congr (by simp), fun _ r hr c hc hd => ?_, fun hq => ?_, fun hq => ?_⟩
  · by_cases h0 : σ.gpr .r8 = 0
    · exact absurd (hd h0) (Nat.not_lt_zero _)
    · obtain ⟨_, _, b, hb⟩ := hv.key h0
      exact ⟨b, hb r hr c hc⟩
  · obtain ⟨b, hb⟩ := hs1 (beq_iff_eq.mp hq)
    exact ⟨b, by rw [hb, ec]⟩
  · rcases hrr with h1 | h0
    · rw [h1] at hq; cases hq
    · exact .inr (hs0 h0)

theorem kl_ge : ∀ p ∈ params, 8 ≤ p.k * p.ℓ := by decide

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

theorem samples_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
    {h : List (Vector Bool n)} {s : State} (hs : S2 p h p.ℓ σ s) (h15 : s.gpr .r15 = flag True) :
    WP isa (samples P p) s (S4 p h σ) :=
  WP.seq (WP.mono (rhos_ok hp hv hs h15) fun _ hr => ballStage_ok C hp hv hr)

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

variable {mk : Bool}

/-- An entry before entry `e` in a row not before row `b` has room, if the first `R` entries from row `b` have. -/
theorem slot_lt {l b r c e R : Nat} (hb : b ≤ r) (hd : Done l e r c) (he : e ≤ l * b + R) : l * (r - b) + c < R := by
  unfold Done at hd
  have := Nat.mul_le_mul_left l hb
  rw [Nat.mul_sub]; omega_using [hd, he, this]

theorem slot_ge {l b r r' c : Nat} (hr : r ≤ r') : l * (r - b) ≤ l * (r' - b) + c :=
  Nat.le_trans (Nat.mul_le_mul_left l (Nat.sub_le_sub_right hr b)) (Nat.le_add_right _ _)

/-- While computing, with the hint `h`, `Â = A'`, the result so far `Q`:
`ẑ[i]` for `i < j` (`z[i]` after), `c` at `C` (`cH`), the entries before `e` in the rows of
`Â` from `r`, in `scratch` from row `b` on, or all of them in the key, and those of `w′₁` before `r` packed. -/
structure SC (mont : Bool) (p : Params) (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (Q : Prop) [Decidable Q]
    (j : Nat) (cH : Poly) (b r e : Nat) (σ st : State) : Prop where
  t : T p σ st
  hint : HintIs st.mem (pa st (pH 0)) p.k h
  hb : b ≤ r
  he : e ≤ p.ℓ * b + ring p
  a : σ.gpr .r8 = 0 → ∀ r' < p.k, r ≤ r' → ∀ c < p.ℓ, Done p.ℓ e r' c →
    PolyIs st.mem (pa st (pA p.ℓ (r' - b) c)) (A' r' c)
  ak : σ.gpr .r8 ≠ 0 → ∀ r' < p.k, ∀ c < p.ℓ, PolyIs σ.mem (kAddr p σ r' (c + 1)) (A' r' c)
  rho : ∀ k < 8, bytesAt st.mem (pa st (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  z : ∀ i < p.ℓ, if i < j then (hat mont).Is st.mem (pa st (pZ i)) (zHat p (vSig p σ) i)
    else PolyIs st.mem (pa st (pZ i)) (toRq (vZ p (vSig p σ) i))
  c : PolyIs st.mem (pa st pC) cH
  rows : ∀ r' < r, bytesAt st.mem (pa st (sc (oB + w1Len p * r'))) (w1Len p) =
    simpleBitPack (w1Row p (vPk p σ) (vSig p σ) A' (ntt cH) h r') (w1Max p)
  r15 : st.gpr .r15 = flag Q

/-- The entries of `Â` in `scratch`: none with a matrix key. -/
abbrev ringF (p : Params) (mk : Bool) : Nat := if mk then 0 else ring p

/-- What a piece writing `ws` keeps of `SC`: `T`, the hint, `ρ` in `SB8`, the entries of `Â` in `scratch`
from the `lo`-th to the `hi`-th, and `z[i]` but `z[ex]`, but for `C` and the rows. -/
def keepC (p : Params) (mk : Bool) (ws : List (Ptr × Nat)) (ex : Nat) (lo : Nat := 0) (hi : Nat := ringF p mk) : Bool :=
  tChk p mk ws && keepB (vB p mk) ws (pH 0) (1024 * p.k) &&
    (List.range p.ℓ).all (fun i => i == ex || keepB (vB p mk) ws (pZ i) 1024) &&
    (List.range hi).all (fun i => Nat.blt i lo || keepB (vB p mk) ws (pS (20 + i)) 1024) &&
    (List.range 8).all (fun k => keepB (vB p mk) ws (sc (oSB8 + 34 * k)) 32)

theorem keepC_spec {p : Params} {ws : List (Ptr × Nat)} {ex lo hi : Nat} (h : keepC p mk ws ex lo hi = true) :
    tChk p mk ws = true ∧ keepB (vB p mk) ws (pH 0) (1024 * p.k) = true ∧
      (∀ i < p.ℓ, i ≠ ex → keepB (vB p mk) ws (pZ i) 1024 = true) ∧
      (∀ i < hi, lo ≤ i → keepB (vB p mk) ws (pS (20 + i)) 1024 = true) ∧
      ∀ k < 8, keepB (vB p mk) ws (sc (oSB8 + 34 * k)) 32 = true := by
  simp only [keepC, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Nat.blt_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, fun i hi hne => (h.1.1.2 i hi).resolve_left hne,
    fun i hi hl => (h.1.2 i hi).resolve_left (Nat.not_lt.mpr hl), h.2⟩

/-- The entries of `Â` after a piece that keeps them. -/
theorem SC.aKeep {mont : Bool} {p : Params} {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {Q : Prop}
    [Decidable Q] {cH : Poly} {j b r e : Nat} {σ s s' : State} (hs : SC mont p h A' Q j cH b r e σ s)
    (L : Lay (vR p) (vW p mk) s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) {lo : Nat} (hl : lo ≤ p.ℓ * (r - b))
    (hv : VPre p mk σ) (hA : ∀ i < ringF p mk, lo ≤ i → keepB (vB p mk) ws (pS (20 + i)) 1024 = true) :
    σ.gpr .r8 = 0 → ∀ r' < p.k, r ≤ r' → ∀ c < p.ℓ, Done p.ℓ e r' c →
      PolyIs s'.mem (pa s' (pA p.ℓ (r' - b) c)) (A' r' c) := fun h8 r' hr' hr c hc hd =>
  L.keepPoly hP (by
    obtain rfl := hv.mk0 h8
    rw [pA_eq]
    exact hA _ (slot_lt (Nat.le_trans hs.hb hr) hd hs.he) (Nat.le_trans hl (slot_ge hr)))
    (hs.a h8 r' hr' hr c hc hd)

/-- The facts about the parameters the NTTs need. -/
def nttChk (p : Params) (mk : Bool) : Bool :=
  (List.range p.ℓ).all (fun i => ipChk (vB p mk) (vW p mk) (pZ i) && keepC p mk [(pZ i, 1024), (sc oSS, 1024)] i &&
    keepB (vB p mk) [(pZ i, 1024), (sc oSS, 1024)] pC 1024) &&
  ipChk (vB p mk) (vW p mk) pN && keepC p mk [(pN, 1024), (sc oSS, 1024)] 100 &&
  keepB (vB p mk) [(pN, 1024), (sc oSS, 1024)] pC 1024

theorem nttChk_all : ∀ p ∈ params, ∀ mk : Bool, nttChk p mk = true := by decide +kernel

theorem nttZ_ok {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
    {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {cH : Poly}
    {i e : Nat} (hi : i < p.ℓ) {s : State} (hs : SC P.montgomery p h A' Q i cH 0 0 e σ s) :
    WP isa (nttAt P (pZ i)) s (SC P.montgomery p h A' Q (i + 1) cH 0 0 e σ) := by
  have hc := nttChk_all p hp mk
  simp only [nttChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc.1.1.1 i hi
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec c2
  have L := hs.t.lay hp hv
  refine WP.mono (ipAt_ok C.ntt L c1 (by have := hs.z i hi; rw [ifn (Nat.lt_irrefl _)] at this; exact this.1))
    fun s' ⟨hP, h15, hq⟩ => ?_
  refine ⟨hs.t.step hp hv hP tk, L.keepHint hP hH hs.hint, hs.hb, hs.he, hs.aKeep L hP (Nat.zero_le _) hv hA, hs.ak,
    fun k hk => by rw [L.keepBytes hP (hO k hk), hs.rho k hk], fun i' hi' => ?_, L.keepPoly hP c3 hs.c, fun _ h => absurd h (Nat.not_lt_zero _),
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
    {cH : Poly} {b r e : Nat} {σ s : State} (hs : SC mont p h A' Q p.ℓ cH b r e σ s) {c : Nat} (hc : c < p.ℓ) :
    (hat mont).Is s.mem (pa s (pZ c)) (zHat p (vSig p σ) c) := by
  have := hs.z c hc; rwa [ifp hc] at this

/-- `ẑ` after a piece that keeps `z`. -/
theorem SC.zKeep {mont : Bool} {p : Params} (hp : p ∈ params) {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {Q : Prop}
    [Decidable Q] {cH : Poly} {b r e : Nat} {σ s s' : State} (hs : SC mont p h A' Q p.ℓ cH b r e σ s) (L : Lay (vR p) (vW p mk) s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hZ : ∀ i < p.ℓ, i ≠ 100 → keepB (vB p mk) ws (pZ i) 1024 = true) :
    ∀ i < p.ℓ, if i < p.ℓ then (hat mont).Is s'.mem (pa s' (pZ i)) (VG.Proof.MlDsa.Verify.zHat p (vSig p σ) i)
      else PolyIs s'.mem (pa s' (pZ i)) (toRq (vZ p (vSig p σ) i)) := fun i hi => by
  rw [ifp hi]
  exact L.keepForm hP (hZ i hi (by have := kl_le p hp; omega_using [hi, this])) (hs.zHat hi)

/-! ## `-ĉ` -/

/-- While computing, `ẑ` done, `SC` and `-ĉ`. -/
structure SR (mont : Bool) (p : Params) (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (Q : Prop) [Decidable Q]
    (cH : Poly) (b r e : Nat) (σ st : State) : Prop extends SC mont p h A' Q p.ℓ cH b r e σ st where
  nc : (hat mont).Is st.mem (pa st pN) (sub zero (ntt cH))

/-- The facts about the parameters `-ĉ` needs. -/
def negChk (p : Params) (mk : Bool) : Bool :=
  inB (vB p mk) pN 1024 && inB (vW p mk) pN 1024 && subChk (vB p mk) (vW p mk) pN pC && keepC p mk [(pN, 1024)] 100 &&
    keepB (vB p mk) [(pN, 1024)] pC 1024

theorem negChk_all : ∀ p ∈ params, ∀ mk : Bool, negChk p mk = true := by decide +kernel

theorem pa_rbx {s s' : State} {W : List Region} (hP : PostB s s' W) (o : Nat) : pa s' (.rbx, o) = pa s (.rbx, o) :=
  hP.pa (show Reg.rbx ∈ bases by decide)

section Neg
variable {mont : Bool} {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ) {h : List (Vector Bool n)}
  {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {cH : Poly} {e : Nat} {s : State}
include hp hv

theorem SC.stepN (hs : SC mont p h A' Q p.ℓ cH 0 0 e σ s) {s' : State} (hP : PPostB s s' [(pN, 1024)])
    (h15 : s'.gpr .r15 = s.gpr .r15) : SC mont p h A' Q p.ℓ cH 0 0 e σ s' := by
  have hc := negChk_all p hp mk
  simp only [negChk, Bool.and_eq_true] at hc
  obtain ⟨⟨_, c4⟩, c5⟩ := hc
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec c4
  have L := hs.t.lay hp hv
  exact ⟨hs.t.step hp hv hP tk, L.keepHint hP hH hs.hint, hs.hb, hs.he, hs.aKeep L hP (Nat.zero_le _) hv hA, hs.ak,
    fun k hk => by rw [L.keepBytes hP (hO k hk), hs.rho k hk], hs.zKeep hp L hP hZ,
    L.keepPoly hP c5 hs.c, fun _ h => absurd h (Nat.not_lt_zero _), by rw [h15]; exact hs.r15⟩

theorem zeroN_ok (hs : SC mont p h A' Q p.ℓ cH 0 0 e σ s) :
    WP isa zeroN s fun s' => SC mont p h A' Q p.ℓ cH 0 0 e σ s' ∧ PolyIs s'.mem (pa s' pN) zero := by
  have hc := negChk_all p hp mk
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

theorem negSub_ok {P : Prims} (C : PrimsOk P) (hs : SC mont p h A' Q p.ℓ cH 0 0 e σ s) (hz : PolyIs s.mem (pa s pN) zero) :
    WP isa (subAt P pN pC) s fun s' => SC mont p h A' Q p.ℓ cH 0 0 e σ s' ∧ PolyIs s'.mem (pa s' pN) (sub zero cH) := by
  have hc := negChk_all p hp mk
  simp only [negChk, Bool.and_eq_true] at hc
  refine WP.mono (subAt_ok C.sub (hs.t.lay hp hv) hc.1.1.2 hz.1 hs.c.1) fun s' ⟨hP, e, hq⟩ =>
    ⟨hs.stepN hp hv hP e, ?_⟩
  rw [pa_rbx hP, ← hs.c.2, ← hz.2]
  exact hq

theorem nttN_ok {P : Prims} (C : PrimsOk P) (hs : SC P.montgomery p h A' Q p.ℓ cH 0 0 e σ s)
    (hN : PolyIs s.mem (pa s pN) (sub zero cH)) : WP isa (nttAt P pN) s (SR P.montgomery p h A' Q cH 0 0 e σ) := by
  have hc := nttChk_all p hp mk
  simp only [nttChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨_, c1⟩, c2⟩, c3⟩ := hc
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec c2
  have L := hs.t.lay hp hv
  refine WP.mono (ipAt_ok C.ntt L c1 hN.1) fun s' ⟨hP, h15, hq⟩ => ?_
  refine ⟨⟨hs.t.step hp hv hP tk, L.keepHint hP hH hs.hint, hs.hb, hs.he, hs.aKeep L hP (Nat.zero_le _) hv hA, hs.ak,
    fun k hk => by rw [L.keepBytes hP (hO k hk), hs.rho k hk], hs.zKeep hp L hP hZ, L.keepPoly hP c3 hs.c,
    fun _ h => absurd h (Nat.not_lt_zero _), by rw [h15]; exact hs.r15⟩, ?_⟩
  rw [pa_rbx hP, ← Montgomery.ntt_neg, ← hN.2]
  exact hq

end Neg

/-! ## A row -/

/-- What row `r`, the `i`-th in `scratch`, writes. -/
abbrev wsR (p : Params) (mk : Bool) (i r : Nat) : List (Ptr × Nat) :=
  [(pW, 1024), (sc oSS, 1024), (sc (oB + w1Len p * r), w1Len p)] ++ bif mk then [] else [(pT p.ℓ i, 1024)]

/-- The facts about the parameters row `r` needs. -/
def rowChk (p : Params) (mk : Bool) (i r : Nat) : Bool :=
  (mk || dotChk (vB p mk) (vW p mk) (p.ℓ + 1) pW (pT p.ℓ i) pN) &&
    (mk || t1Chk (vB p mk) (vW p mk) (.r14, 32 + 320 * r) (pT p.ℓ i)) && decide (32 + 320 * r + 320 ≤ p.pkLen) &&
    (mk || ipChk (vB p mk) (vW p mk) (pT p.ℓ i)) && ipChk (vB p mk) (vW p mk) pW && uhChk (vB p mk) (vW p mk) (pH r) pW (sc (oB + w1Len p * r)) (w1Len p) &&
    decide (p.γ₂ ∈ gamma2s) &&
    decide (w1Len p = 32 * bitlen (highMax p.γ₂)) && keepC p mk (wsR p mk i r) 100 (p.ℓ * i) && keepB (vB p mk) (wsR p mk i r) pC 1024 &&
    keepB (vB p mk) (wsR p mk i r) pN 1024 &&
    (List.range r).all (fun r' => keepB (vB p mk) (wsR p mk i r) (sc (oB + w1Len p * r')) (w1Len p)) &&
    decide (p.ℓ + 1 = 5 ∨ p.ℓ + 1 = 6 ∨ p.ℓ + 1 = 8)

theorem rowChk_all : ∀ p ∈ params, ∀ mk : Bool, ring p < p.ℓ * 3 ∧ ∀ i < 2, ∀ r < p.k, p.ℓ * (i + 1) ≤ ring p → rowChk p mk i r = true := by
  decide +kernel

theorem hintRow_pa (s : State) (r : Nat) : pa s (pH r) = pa s (pH 0) + BitVec.ofNat 64 (1024 * r) := by
  simp only [pa, oP]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]

theorem wsR_bases (p : Params) (mk : Bool) (i r : Nat) : ∀ w ∈ wsR p mk i r, w.1.1 ∈ bases := by
  intro w hw
  cases mk <;> simp only [wsR, Bool.cond_true, Bool.cond_false, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  on_goal 1 => rcases hw with rfl | rfl | rfl | rfl
  on_goal 5 => rcases hw with rfl | rfl | rfl
  all_goals exact (show Reg.rbx ∈ bases by decide)

/-- `rowChk`, piece by piece. -/
structure RowC (p : Params) (mk : Bool) (i r : Nat) : Prop where
  dot : mk = false → dotChk (vB p mk) (vW p mk) (p.ℓ + 1) pW (pT p.ℓ i) pN = true
  t1 : mk = false → t1Chk (vB p mk) (vW p mk) (.r14, 32 + 320 * r) (pT p.ℓ i) = true
  pk : 32 + 320 * r + 320 ≤ p.pkLen
  ipT : mk = false → ipChk (vB p mk) (vW p mk) (pT p.ℓ i) = true
  ipW : ipChk (vB p mk) (vW p mk) pW = true
  uh : uhChk (vB p mk) (vW p mk) (pH r) pW (sc (oB + w1Len p * r)) (w1Len p) = true
  g2 : p.γ₂ ∈ gamma2s
  len : w1Len p = 32 * bitlen (highMax p.γ₂)
  keep : keepC p mk (wsR p mk i r) 100 (p.ℓ * i) = true
  keepC' : keepB (vB p mk) (wsR p mk i r) pC 1024 = true
  keepN : keepB (vB p mk) (wsR p mk i r) pN 1024 = true
  rows : ∀ r' < r, keepB (vB p mk) (wsR p mk i r) (sc (oB + w1Len p * r')) (w1Len p) = true
  l : p.ℓ + 1 = 5 ∨ p.ℓ + 1 = 6 ∨ p.ℓ + 1 = 8

theorem rowC {p : Params} (hp : p ∈ params) {i r : Nat} (hr : r < p.k) (hi : p.ℓ * (i + 1) ≤ ring p) :
    RowC p mk i r := by
  obtain ⟨h3, hc⟩ := rowChk_all p hp mk
  replace hc := hc i (Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hi h3))) r hr hi
  simp only [rowChk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩ := hc
  exact ⟨fun h => c1.resolve_left (h ▸ Bool.false_ne_true), fun h => c2.resolve_left (h ▸ Bool.false_ne_true), c3,
    fun h => c4.resolve_left (h ▸ Bool.false_ne_true),
    c5, c6, c7, c8, c9, c10, c11, c12, c13⟩

theorem wsR_mem (p : Params) (mk : Bool) (i r : Nat) :
    (pW, 1024) ∈ wsR p mk i r ∧ (mk = false → (pT p.ℓ i, 1024) ∈ wsR p mk i r) ∧ (sc oSS, 1024) ∈ wsR p mk i r ∧
      (sc (oB + w1Len p * r), w1Len p) ∈ wsR p mk i r := by
  refine ⟨?_, fun h => ?_, ?_, ?_⟩
  · simp only [wsR, List.cons_append, List.mem_cons, true_or]
  · subst h; simp only [wsR, Bool.cond_false, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]
  · simp only [wsR, List.cons_append, List.mem_cons, true_or, or_true]
  · simp only [wsR, List.cons_append, List.mem_cons, true_or, or_true]

theorem sub1 {α : Type} {x : α} {l : List α} (h : x ∈ l) : ∀ w ∈ [x], w ∈ l := fun _ hw => by
  rw [List.mem_singleton.mp hw]; exact h

theorem sub2 {α : Type} {x y : α} {l : List α} (h : x ∈ l) (h' : y ∈ l) : ∀ w ∈ [x, y], w ∈ l := fun _ hw => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  exacts [h, h']

theorem PPostB.accR {p : Params} {i r : Nat} {s s₁ s₂ : State} {ws : List (Ptr × Nat)} (h₁ : PPostB s s₁ (wsR p mk i r))
    (h₂ : PPostB s₁ s₂ ws) (hw : ∀ w ∈ ws, w ∈ wsR p mk i r) : PPostB s s₂ (wsR p mk i r) :=
  h₁.trans h₂ (fun w hw' => wsR_bases p mk i r w (hw w hw')) (fun _ h => h) hw

theorem famP_pT (l r j : Nat) : famP (pT l r) (j + 1) = pA l r j := by
  simp only [famP, pA, pS, sc, oP, Prod.mk.injEq, true_and]; omega_using []

theorem famP_pN (j : Nat) : famP pN (j + 1) = pZ j := by
  simp only [famP, pZ, pS, sc, oP, Prod.mk.injEq, true_and]; omega_using []

section Row
variable {p : Params} {σ : State} {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {cH : Poly} {b r e : Nat}

/-- `Σₛ Â[r, s] ẑ[s]`. -/
abbrev rDot (p : Params) (σ : State) (A' : Nat → Nat → Poly) (r : Nat) : Poly := dotAcc p (vSig p σ) A' r p.ℓ
/-- `t₁[r] · 2ᵈ`. -/
abbrev rU (p : Params) (σ : State) (r : Nat) : Poly := (vT1 (vPk p σ) r).map fun c => ofInt (c * 2 ^ d : Nat)
/-- `ĉ t̂₁[r]`, for `c`. -/
abbrev rCT (p : Params) (σ : State) (cH : Poly) (r : Nat) : Poly := multiplyNTT (ntt cH) (t1Hat (vPk p σ) r)

/-- Row `r` from `s₀`, what every step keeps: the writes and `r15`. -/
abbrev RB (p : Params) (mk : Bool) (b r : Nat) (s₀ s : State) : Prop := PPostB s₀ s (wsR p mk (r - b) r) ∧ s.gpr .r15 = s₀.gpr .r15

/-- After `t₁[r] · 2ᵈ`, and its NTT. -/
def RF2 (p : Params) (mk : Bool) (σ : State) (b r : Nat) (s₀ s : State) : Prop :=
  RB p mk b r s₀ s ∧ PolyIs s.mem (pa s (pT p.ℓ (r - b))) (rU p σ r)
def RF3 (mont : Bool) (p : Params) (mk : Bool) (σ : State) (b r : Nat) (s₀ s : State) : Prop :=
  RB p mk b r s₀ s ∧ (hat mont).Is s.mem (pa s (pT p.ℓ (r - b))) (ntt (rU p σ r))
/-- After `Σₛ Â[r, s] ẑ[s] - ĉ t̂₁[r]`, `w′`, and `w′₁`. -/
def RF5 (mont : Bool) (p : Params) (mk : Bool) (σ : State) (A' : Nat → Nat → Poly) (cH : Poly) (b r : Nat) (s₀ s : State) : Prop :=
  RB p mk b r s₀ s ∧ (sum mont).Is s.mem (pa s pW) (encode mont (sub (rDot p σ A' r) (rCT p σ cH r)))
def RF6 (p : Params) (mk : Bool) (σ : State) (A' : Nat → Nat → Poly) (cH : Poly) (b r : Nat) (s₀ s : State) : Prop :=
  RB p mk b r s₀ s ∧ PolyIs s.mem (pa s pW) (wRow p (vPk p σ) (vSig p σ) A' (ntt cH) r)

theorem RB.acc {s₀ s s' : State} (hb : RB p mk b r s₀ s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (e : s'.gpr .r15 = s.gpr .r15) (hw : ∀ w ∈ ws, w ∈ wsR p mk (r - b) r) : RB p mk b r s₀ s' :=
  ⟨hb.1.accR hP hw, e.trans hb.2⟩

variable {P : Prims} (C : PrimsOk P) (hp : p ∈ params) (hv : VPre p mk σ) {Q : Prop} [Decidable Q] (hr : r < p.k)
  (hi : p.ℓ * (r - b + 1) ≤ ring p) {s₀ : State} (hs : SR P.montgomery p h A' Q cH b r e σ s₀)
include C hp hv hr hi hs

theorem row1_ok {s : State} (hf : RB p mk b r s₀ s) (h8 : σ.gpr .r8 = 0) :
    WP isa (unpackT1At P (.r14, 32 + 320 * r) (pT p.ℓ (r - b))) s (RF2 p mk σ b r s₀) := by
  have R := rowC (mk := mk) hp hr hi
  have L := (hs.t.lay hp hv).post hf.1
  refine WP.mono (unpackT1At_ok C.unpackT1 L (R.t1 (hv.mk0 h8))) fun s' ⟨hP, e, hq⟩ => ⟨hf.acc hP e (sub1 ((wsR_mem p mk _ r).2.1 (hv.mk0 h8))), ?_⟩
  rw [(hs.t.step hp hv hf.1 (keepC_spec R.keep).1).pkSlice R.pk] at hq
  rw [pa_rbx hP]
  exact hq

theorem row2_ok {s : State} (hf : RF2 p mk σ b r s₀ s) (h8 : σ.gpr .r8 = 0) : WP isa (nttAt P (pT p.ℓ (r - b))) s (RF3 P.montgomery p mk σ b r s₀) := by
  have R := rowC (mk := mk) hp hr hi
  have L := (hs.t.lay hp hv).post hf.1.1
  refine WP.mono (ipAt_ok C.ntt L (R.ipT (hv.mk0 h8)) hf.2.1) fun s' ⟨hP, e, hq⟩ => ⟨hf.1.acc hP e
    (sub2 ((wsR_mem p mk _ r).2.1 (hv.mk0 h8)) (wsR_mem p mk _ r).2.2.1), ?_⟩
  rw [pa_rbx hP, ← hf.2.2]
  exact hq

omit C in
/-- The factors of the sum of products. -/
theorem RF3.fac (he : p.ℓ * (r + 1) ≤ e) {s : State} (hf : RF3 P.montgomery p mk σ b r s₀ s)
    (h8 : σ.gpr .r8 = 0) :
    ((hat P.montgomery).Is s.mem (pa s (famP (pT p.ℓ (r - b)) 0)) (t1Hat (vPk p σ) r) ∧ (hat P.montgomery).Is s.mem (pa s (famP pN 0)) (sub zero (ntt cH))) ∧
      ∀ j < p.ℓ, (Representation.row P.montgomery (j + 1)).Is s.mem (pa s (famP (pT p.ℓ (r - b)) (j + 1))) (A' r j) ∧
        (hat P.montgomery).Is s.mem (pa s (famP pN (j + 1))) (zHat p (vSig p σ) j) := by
  have R := rowC (mk := mk) hp hr hi
  have L := hs.t.lay hp hv
  obtain ⟨_, _, hZ, hA, _⟩ := keepC_spec R.keep
  obtain rfl := hv.mk0 h8
  refine ⟨⟨hf.2, L.keepForm hf.1.1 R.keepN hs.nc⟩, fun j hj => ?_⟩
  rw [famP_pT, famP_pN]
  exact ⟨row_of _ (L.keepPoly hf.1.1 (by
    rw [pA_eq]
    exact hA _ (slot_lt hs.hb (show Done p.ℓ e r j by unfold Done; rw [Nat.mul_add] at he; omega_using [he, hj]) hs.he)
      (Nat.le_add_right _ _)) (hs.a h8 r hr (Nat.le_refl _) j hj
    (by unfold Done; rw [Nat.mul_add] at he; omega_using [he, hj]))),
    L.keepForm hf.1.1 (hZ j hj (by have := kl_le p hp; omega_using [hj, this])) (hs.zHat hj)⟩

omit C in
theorem RF3.red (he : p.ℓ * (r + 1) ≤ e) {s : State} (hf : RF3 P.montgomery p mk σ b r s₀ s)
    (h8 : σ.gpr .r8 = 0) : (∀ j < p.ℓ + 1, (Representation.row P.montgomery j).Ok s.mem (pa s (famP (pT p.ℓ (r - b)) j))) ∧
    ∀ j < p.ℓ + 1, (hat P.montgomery).Ok s.mem (pa s (famP pN j)) := by
  obtain ⟨h0, hj⟩ := RF3.fac hp hv hr hi hs he hf h8
  exact ⟨fun j => match j with | 0 => fun _ => h0.1.1 | j + 1 => fun h => (hj j (Nat.lt_of_succ_lt_succ h)).1.1,
    fun j => match j with | 0 => fun _ => h0.2.1 | j + 1 => fun h => (hj j (Nat.lt_of_succ_lt_succ h)).2.1⟩

theorem row3_ok (he : p.ℓ * (r + 1) ≤ e) {s : State} (hf : RF3 P.montgomery p mk σ b r s₀ s) (h8 : σ.gpr .r8 = 0) :
    WP isa (dot P p (r - b)) s (RF5 P.montgomery p mk σ A' cH b r s₀) := by
  have R := rowC (mk := mk) hp hr hi
  have hd := RF3.red hp hv hr hi hs he hf h8
  obtain ⟨h0, hj⟩ := RF3.fac hp hv hr hi hs he hf h8
  refine WP.mono (dotAt_ok (C.dot _ R.l) ((hs.t.lay hp hv).post hf.1.1) (R.dot (hv.mk0 h8)) hd.1 hd.2) fun s' ⟨hP, e, hq⟩ =>
    ⟨hf.1.acc hP e (sub1 (wsR_mem p mk _ r).1), ?_⟩
  rw [VG.Proof.MlDsa.Arith.dotNTT_head,
    show Representation.row P.montgomery 0 = hat P.montgomery from rfl, h0.1.2, h0.2.2,
    VG.Proof.MlDsa.Arith.dotNTT_congr (fun j h => (hj j h).1.2) (fun j h => (hj j h).2.2), dotNTT,
    VG.Proof.MlDsa.Verify.foldl_dot, VG.Proof.MlDsa.Arith.add_mul_neg] at hq
  rw [pa_rbx hP]
  exact hq

theorem row5_ok {s : State} (hf : RF5 P.montgomery p mk σ A' cH b r s₀ s) : WP isa (invNttAt P pW) s (RF6 p mk σ A' cH b r s₀) := by
  have R := rowC (mk := mk) hp hr hi
  have L := (hs.t.lay hp hv).post hf.1.1
  refine WP.mono (ipAt_ok C.invNtt L R.ipW hf.2.1) fun s' ⟨hP, e, hq⟩ => ⟨hf.1.acc hP e
    (sub2 (wsR_mem p mk _ r).1 (wsR_mem p mk _ r).2.2.1), ?_⟩
  rw [pa_rbx hP]
  rw [hf.2.2] at hq
  rw [inverse_encode] at hq
  exact hq

omit C in
/-- Each coefficient of the hint is 0 or 1. -/
theorem RB.hint {s : State} (hf : RB p mk b r s₀ s) : ∀ i < n, (coeffAt s.mem (pa s (pH r)) i).toNat ≤ 1 := fun i hn => by
  have hh := (hs.t.lay hp hv).keepHint hf.1 (keepC_spec (rowC hp hr hi).keep).2.1 hs.hint
  rw [hintRow_pa s r, coeffAt_row, hh.2 r hr i hn]
  cases (h.getD r (Vector.replicate n false))[i]! <;> decide

theorem row6_ok {s : State} (hf : RF6 p mk σ A' cH b r s₀ s) :
    WP isa (useHintPackAt P (pH r) pW p.γ₂ (sc (oB + w1Len p * r)) (w1Len p)) s fun s' =>
      SR P.montgomery p h A' Q cH b (r + 1) e σ s' ∧ PPostB s₀ s' (wsR p mk (r - b) r) := by
  have R := rowC (mk := mk) hp hr hi
  have L₀ := hs.t.lay hp hv
  have L := L₀.post hf.1.1
  obtain ⟨tk, hH, hZ, hA, hO⟩ := keepC_spec R.keep
  have hh := L₀.keepHint hf.1.1 hH hs.hint
  refine WP.mono (useHintPackAt_ok C.useHintPack L R.g2 R.len R.uh hf.2.1 (RB.hint hp hv hr hi hs hf.1)) fun s' ⟨hP, e', hq⟩ => ?_
  rw [hintRow_pa s r, hintAt_row hh hr, hf.2.2] at hq
  have H := hf.1.1.accR hP (sub1 (wsR_mem p mk _ r).2.2.2)
  refine ⟨⟨⟨hs.t.step hp hv H tk, L₀.keepHint H hH hs.hint,
    Nat.le_succ_of_le hs.hb, hs.he,
    fun h8 r' hr' hl => hs.aKeep L₀ H (Nat.le_refl _) hv hA h8 r' hr' (Nat.le_of_succ_le hl), hs.ak,
    fun k hk => by rw [L₀.keepBytes H (hO k hk), hs.rho k hk],
    hs.zKeep hp L₀ H hZ, L₀.keepPoly H R.keepC' hs.c,
    fun r' hr' => ?_, by rw [e', hf.1.2]; exact hs.r15⟩, L₀.keepForm H R.keepN hs.nc⟩, H⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
  · rw [L₀.keepBytes H (R.rows r' hlt)]; exact hs.rows r' hlt
  · rw [pa_rbx hP]
    exact hq

omit C hp hv [Decidable Q] hr hi hs in
/-- What the products with a row of the key need of the layout. -/
theorem keyRow_chk : ∀ p ∈ params, ∀ mk : Bool, inB (vB p mk) (sc oFL) 8 = true ∧
    (∀ r < p.k, dotChk ([(.r14, matrixPublicKeyBytes p), (.r12, 64), (.r13, p.sigLen)] ++ vW p mk) (vW p mk) (p.ℓ + 1) pW
      (pKey p r) pN = true) ∧
    ∀ b ∈ [(Reg.r14, matrixPublicKeyBytes p), (.r12, 64), (.r13, p.sigLen)] ++ vW p mk, b.2 < 2 ^ 31 := by decide +kernel

omit C in
theorem keyFlag_ok {s : State} (hf : RB p mk b r s₀ s) :
    WP isa (.block testFlag) s fun s1 => RB p mk b r s₀ s1 ∧ s1.zf = some (σ.gpr .r8 == 0) := by
  have R := rowC (mk := mk) hp hr hi
  obtain ⟨cF, _⟩ := keyRow_chk p hp mk
  have t := hs.t.step hp hv hf.1 (keepC_spec R.keep).1
  refine WP.mono (testFlag_ok t ((t.lay hp hv).inR cF)) fun s1 ⟨hP1, e1, _, hz⟩ =>
    ⟨hf.acc hP1 e1 (fun _ h => absurd h (List.not_mem_nil)), hz⟩

/-- The layout with the whole key. -/
abbrev vRk (p : Params) : List (Reg × Nat) := [(.r14, matrixPublicKeyBytes p), (.r12, 64), (.r13, p.sigLen)]

omit C in
theorem RB.layK {s : State} (hf : RB p mk b r s₀ s) (h8 : σ.gpr .r8 ≠ 0) : Lay (vRk p) (vW p mk) s := by
  have t := hs.t.step hp hv hf.1 (keepC_spec (rowC hp hr hi).keep).1
  exact t.layL (by unfold pkL; rw [ifn h8]) (keyRow_chk p hp mk).2.2 hv

omit C hp hi hs in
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
theorem RB.kfac {s : State} (hf : RB p mk b r s₀ s) (h8 : σ.gpr .r8 ≠ 0) :
    ((hat P.montgomery).Is s.mem (pa s (famP (pKey p r) 0)) (t1Hat (vPk p σ) r) ∧ (hat P.montgomery).Is s.mem (pa s (famP pN 0)) (sub zero (ntt cH))) ∧
      ∀ j < p.ℓ, (Representation.row P.montgomery (j + 1)).Is s.mem (pa s (famP (pKey p r) (j + 1))) (A' r j) ∧
        (hat P.montgomery).Is s.mem (pa s (famP pN (j + 1))) (zHat p (vSig p σ) j) := by
  have R := rowC (mk := mk) hp hr hi
  have L := hs.t.lay hp hv
  obtain ⟨tk, _, hZ, _⟩ := keepC_spec R.keep
  have t := hs.t.step hp hv hf.1 tk
  refine ⟨⟨hat_of (t.keyPoly hv hr h8 (by omega_using []) ((hv.key h8).1 r hr)), L.keepForm hf.1 R.keepN hs.nc⟩, fun j hj => ?_⟩
  rw [famP_pN]
  exact ⟨row_of _ (t.keyPoly hv hr h8 (by omega_using [hj]) (hs.ak h8 r hr j hj)),
    L.keepForm hf.1 (hZ j hj (by have := kl_le p hp; omega_using [hj, this])) (hs.zHat hj)⟩

omit C in
theorem RB.kred {s : State} (hf : RB p mk b r s₀ s) (h8 : σ.gpr .r8 ≠ 0) :
    (∀ j < p.ℓ + 1, (Representation.row P.montgomery j).Ok s.mem (pa s (famP (pKey p r) j))) ∧ ∀ j < p.ℓ + 1, (hat P.montgomery).Ok s.mem (pa s (famP pN j)) := by
  obtain ⟨h0, hj⟩ := RB.kfac hp hv hr hi hs hf h8
  exact ⟨fun j => match j with | 0 => fun _ => h0.1.1 | j + 1 => fun h => (hj j (Nat.lt_of_succ_lt_succ h)).1.1,
    fun j => match j with | 0 => fun _ => h0.2.1 | j + 1 => fun h => (hj j (Nat.lt_of_succ_lt_succ h)).2.1⟩

theorem keyDot_ok {s : State} (hf : RB p mk b r s₀ s) (h8 : σ.gpr .r8 ≠ 0) :
    WP isa (dotAt P (p.ℓ + 1) pW (pKey p r) pN) s (RF5 P.montgomery p mk σ A' cH b r s₀) := by
  have R := rowC (mk := mk) hp hr hi
  have hd := RB.kred hp hv hr hi hs hf h8
  obtain ⟨h0, hj⟩ := RB.kfac hp hv hr hi hs hf h8
  refine WP.mono (dotAt_ok (C.dot _ R.l) (RB.layK hp hv hr hi hs hf h8) ((keyRow_chk p hp mk).2.1 r hr) hd.1 hd.2)
    fun s' ⟨hP, e, hq⟩ => ⟨hf.acc hP e (sub1 (wsR_mem p mk _ r).1), ?_⟩
  rw [VG.Proof.MlDsa.Arith.dotNTT_head,
    show Representation.row P.montgomery 0 = hat P.montgomery from rfl, h0.1.2, h0.2.2,
    VG.Proof.MlDsa.Arith.dotNTT_congr (fun j h => (hj j h).1.2) (fun j h => (hj j h).2.2), dotNTT,
    VG.Proof.MlDsa.Verify.foldl_dot, VG.Proof.MlDsa.Arith.add_mul_neg] at hq
  rw [pa_rbx hP]
  exact hq

theorem keyRow_ok (he : p.ℓ * (r + 1) ≤ e) {s : State} (hf : RB p mk b r s₀ s) :
    WP isa (keyRow P p (r - b) r) s (RF5 P.montgomery p mk σ A' cH b r s₀) := by
  unfold keyRow
  refine WP.seq (WP.mono (keyFlag_ok hp hv hr hi hs hf) fun s1 ⟨hf1, hz⟩ => ?_)
  refine WP.ite (M := isa) (!(σ.gpr .r8 == 0)) (show s1.zf.map (!·) = _ by rw [hz]; rfl)
    (fun hb => keyDot_ok C hp hv hr hi hs hf1 (by simpa using hb))
    fun hb => WP.seq (WP.mono (WP.seq (WP.mono (row1_ok C hp hv hr hi hs hf1 (by simpa using hb)) fun _ h2 =>
      row2_ok C hp hv hr hi hs h2 (by simpa using hb)))
      fun _ h3 => row3_ok C hp hv hr hi hs he h3 (by simpa using hb))

omit C hp hv hr hi hs in
theorem RB.refl (s : State) : RB p mk b r s s := ⟨PostB.refl _ _, rfl⟩

theorem row_ok (he : p.ℓ * (r + 1) ≤ e) : WP isa (row P p (r - b) r) s₀ fun s' =>
    SR P.montgomery p h A' Q cH b (r + 1) e σ s' ∧ PPostB s₀ s' (wsR p mk (r - b) r) := by
  unfold row
  exact WP.seq (WP.mono (keyRow_ok C hp hv hr hi hs he (RB.refl s₀)) fun _ h5 =>
    WP.seq (WP.mono (row5_ok C hp hv hr hi hs h5) fun _ h6 => row6_ok C hp hv hr hi hs h6))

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
def spKeep (p : Params) (mk : Bool) (ws : List (Ptr × Nat)) (d : Nat) : Bool :=
  keepB (vB p mk) ws (sc oMu) 64 && keepB (vB p mk) ws (sc oMu) (136 * d) && keepB (vB p mk) ws (sc 0) 200

theorem Sp.keep {p : Params} {d : Nat} {σ s s' : State} (h : Sp p d σ s) (L : Lay (vR p) (vW p mk) s)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hc : spKeep p mk ws d = true) : Sp p d σ s' := by
  simp only [spKeep, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have e := L.keepBytes hP c3
  rw [pa_rbx hP] at e
  exact ⟨by rw [L.keepBytes hP c1, h.mu], by rw [L.keepBytes hP c2, pa_rbx hP]; exact repr_congr e h.rep⟩

/-- What a piece writing `ws` before row `r` keeps of `SR`: the first `hi` entries of `Â` in `scratch`. -/
def srChk (p : Params) (mk : Bool) (ws : List (Ptr × Nat)) (r : Nat) (hi : Nat := ringF p mk) : Bool :=
  keepC p mk ws 100 0 hi && keepB (vB p mk) ws pC 1024 && keepB (vB p mk) ws pN 1024 &&
    (List.range r).all (fun r' => keepB (vB p mk) ws (sc (oB + w1Len p * r')) (w1Len p))

section
variable {mont : Bool} {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ) {h : List (Vector Bool n)}
  {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {cH : Poly} {b r e : Nat} {s : State}

include hp hv in
/-- After a piece that changes the entries of `Â` in `scratch`, or where they are. -/
theorem SR.upd (hs : SR mont p h A' Q cH b r e σ s) {s' : State} {ws : List (Ptr × Nat)} {hi : Nat} (hP : PPostB s s' ws)
    (hc : srChk p mk ws r hi = true) {A₂ : Nat → Nat → Poly} {Q' : Prop} [Decidable Q'] {b' e' : Nat} (hb : b' ≤ r)
    (he : e' ≤ p.ℓ * b' + ring p) (h15 : s'.gpr .r15 = flag Q')
    (ha : σ.gpr .r8 = 0 → ∀ r' < p.k, r ≤ r' → ∀ c < p.ℓ, Done p.ℓ e' r' c →
      PolyIs s'.mem (pa s' (pA p.ℓ (r' - b') c)) (A₂ r' c))
    (hak : σ.gpr .r8 ≠ 0 → ∀ r' < p.k, ∀ c < p.ℓ, PolyIs σ.mem (kAddr p σ r' (c + 1)) (A₂ r' c))
    (hA : ∀ r' < r, ∀ c < p.ℓ, A₂ r' c = A' r' c) : SR mont p h A₂ Q' cH b' r e' σ s' := by
  simp only [srChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  obtain ⟨tk, hH, hZ, _, hO⟩ := keepC_spec c1
  have L := hs.t.lay hp hv
  exact ⟨⟨hs.t.step hp hv hP tk, L.keepHint hP hH hs.hint, hb, he, ha, hak,
    fun k hk => by rw [L.keepBytes hP (hO k hk), hs.rho k hk], hs.zKeep hp L hP hZ, L.keepPoly hP c2 hs.c,
    fun r' hr' => by
      rw [L.keepBytes hP (c4 r' hr'), hs.rows r' hr']
      exact congrArg (simpleBitPack · _) (w1Row_congr fun c hc => (hA r' hr' c hc).symm), h15⟩,
    L.keepForm hP c3 hs.nc⟩

include hp hv in
theorem SR.keep (hs : SR mont p h A' Q cH b r e σ s) {s' : State} {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : srChk p mk ws r = true) : SR mont p h A' Q cH b r e σ s' :=
  hs.upd hp hv hP hc hs.hb hs.he (h15.trans hs.r15) (hs.aKeep (hs.t.lay hp hv) hP (Nat.zero_le _) hv (by
    simp only [srChk, Bool.and_eq_true] at hc
    exact (keepC_spec hc.1.1.1).2.2.2.1)) hs.ak fun _ _ _ _ => rfl

/-- With `Â` in the key, no entry is sampled. -/
theorem SR.ofKey (hs : SR mont p h A' Q cH b r e σ s) (h8 : σ.gpr .r8 ≠ 0) {b' e' : Nat} (hb : b' ≤ r)
    (he : e' ≤ p.ℓ * b' + ring p) : SR mont p h A' Q cH b' r e' σ s :=
  ⟨⟨hs.t, hs.hint, hb, he, fun h0 => absurd h0 h8, hs.ak, hs.rho, hs.z, hs.c, hs.rows, hs.r15⟩, hs.nc⟩

theorem Samp.ofKey {q : Bool} (hs : Samp p σ cH e A' q) (h8 : σ.gpr .r8 ≠ 0) (e' : Nat) : Samp p σ cH e' A' q :=
  ⟨fun hq r hr c hc _ => hs.ok hq r hr c hc fun h0 => absurd h0 h8, hs.okC, hs.bad⟩

end

/-- The facts about the parameters that zeroing the Keccak state and copying `μ` need. -/
def openC (p : Params) (mk : Bool) : Bool :=
  inB (vW p mk) (sc 0) 200 && sepB (vB p mk) (.r12, 0) 64 (sc oMu) 64 && inB (vW p mk) (sc oMu) 64 &&
    srChk p mk [(sc 0, 200), (sc oMu, 64)] 0 && keepB (vB p mk) [(sc oMu, 64)] (sc 0) 200 &&
    keepB (vB p mk) [(sc 0, 200)] (.r12, 0) 64

theorem openChk : ∀ p ∈ params, ∀ mk : Bool, openC p mk = true := by decide +kernel

theorem openMsg_ok {mont : Bool} {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ) {h : List (Vector Bool n)}
    {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {cH : Poly} {e : Nat} {s : State}
    (hs : SR mont p h A' Q cH 0 0 e σ s) :
    WP isa openMsg s fun s' => SR mont p h A' Q cH 0 0 e σ s' ∧ Sp p 0 σ s' := by
  have cc := openChk p hp mk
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

/-! ## The entries of a batch -/

/-- The bytes of the eight seeds of `SB8` after `ρ`. -/
abbrev wsSB : List (Ptr × Nat) := (List.range 8).flatMap wsS

def seedsChk (p : Params) (mk : Bool) : Bool :=
  (List.range 8).all fun j => inB (vW p mk) (sc (oSB8 + 34 * j + 32)) 1 && inB (vW p mk) (sc (oSB8 + 34 * j + 33)) 1 &&
    (List.range j).all (fun k => keepB (vB p mk) (wsS j) (sc (oSB8 + 34 * k)) 34) &&
    (List.range 8).all (fun k => keepB (vB p mk) (wsS j) (sc (oSB8 + 34 * k)) 32)

theorem seedsChk_all : ∀ p ∈ params, ∀ mk : Bool, seedsChk p mk = true := by decide +kernel

/-- After the bytes of the first `j` seeds of `SB8`, for the entries `e + k`, from `s₀`. -/
structure SeedI (p : Params) (σ : State) (e : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  b : PPostB s₀ s wsSB
  r15 : s.gpr .r15 = s₀.gpr .r15
  rho : ∀ k < 8, bytesAt s.mem (pa s (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)
  done : ∀ k < j, bytesAt s.mem (pa s (sc (oSB8 + 34 * k))) 34 = aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)

theorem seed_ok {p : Params} (hp : p ∈ params) {σ s : State} (L : Lay (vR p) (vW p mk) s) {e : Nat}
    (he : e + 8 ≤ p.k * p.ℓ) {j : Nat} (hj : j < 8) {st : State} (g : SeedI p σ e s j st) :
    WP isa (.block (setSR p e j)) st (SeedI p σ e s (j + 1)) := by
  have hkl := kl_le p hp
  have hck := List.all_eq_true.mp (seedsChk_all p hp mk) j (List.mem_range.mpr hj)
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

theorem seeds_ok {p : Params} (hp : p ∈ params) {σ s : State} (L : Lay (vR p) (vW p mk) s)
    (hr : ∀ k < 8, bytesAt s.mem (pa s (sc (oSB8 + 34 * k))) 32 = vRho (vPk p σ)) {e : Nat} (he : e + 8 ≤ p.k * p.ℓ) :
    WP isa (seqR (fun k => .block (setSR p e k)) 0 8) s (SeedI p σ e s 8) :=
  seqR_ok (I := fun j => SeedI p σ e s j) 8 0 (fun j _ hj _ g => seed_ok hp L he (by omega_using [hj]) g) s (.zero e hr)

theorem SeedI.seed {p : Params} {σ : State} {e : Nat} {s₀ s : State} (g : SeedI p σ e s₀ 8 s) {k : Nat} (hk : k < 8) :
    seed4 s.mem (pa s (sc oSB8)) k = aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := by
  unfold seed4
  rw [show pa s (sc oSB8) + BitVec.ofNat 64 (34 * k) = pa s (sc (oSB8 + 34 * k)) by
    simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact g.done k hk

/-- What sampling the eight entries from the `x`-th in `scratch` writes; what sampling the seven after the
`x`-th does with blocks absorbed, and its call alone. -/
abbrev wsO (p : Params) (x : Nat) : List (Ptr × Nat) := wsSB ++ [(pS (20 + x), 8192), (sc (oRW p), 9216)]
abbrev wsK (p : Params) (x : Nat) : List (Ptr × Nat) := [(pS (20 + (x + 1)), 7168), (sc (oRW p), 9216), (sc 0, 200)]
abbrev wsH (p : Params) (x : Nat) : List (Ptr × Nat) := wsSB ++ wsK p x

/-- The facts about the parameters that eight entries from the `x`-th in `scratch`, entry `e` of `Â`, need
before row `r`, with `d` blocks absorbed. -/
def octChk (p : Params) (mk : Bool) (x e d r : Nat) : Bool :=
  rej8Chk (vB p mk) (vW p mk) (pS (20 + x)) (sc (oRW p)) && inB (vB p mk) (pS (20 + x)) 8192 && inB (vW p mk) (pS (20 + x)) 8192 &&
    decide (e + 8 ≤ p.k * p.ℓ) && srChk p mk (wsO p x) r x && spKeep p mk (wsO p x) d

structure OctC (p : Params) (mk : Bool) (x e d r : Nat) : Prop where
  rej : rej8Chk (vB p mk) (vW p mk) (pS (20 + x)) (sc (oRW p)) = true
  ia : inB (vB p mk) (pS (20 + x)) 8192 = true
  wa : inB (vW p mk) (pS (20 + x)) 8192 = true
  le : e + 8 ≤ p.k * p.ℓ
  sr : srChk p mk (wsO p x) r x = true
  sp : spKeep p mk (wsO p x) d = true

theorem octC {p : Params} {x e d r : Nat} (h : octChk p mk x e d r = true) : OctC p mk x e d r := by
  simp only [octChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6⟩

/-- The facts about the parameters that the seven entries after the `x`-th in `scratch`, entry `e` of `Â`, need
before row `r`, with the blocks `d, …, d + m - 1` of the message. -/
def heptChk (p : Params) (mk : Bool) (x e d m r : Nat) : Bool :=
  rej7Chk (vB p mk) (vW p mk) (pS (20 + x)) (sc (oRW p)) (sc (oMu + 136 * d)) m &&
    inB (vB p mk) (pS (20 + (x + 1))) 7168 && inB (vW p mk) (pS (20 + (x + 1))) 7168 &&
    decide (e + 8 ≤ p.k * p.ℓ) && srChk p mk (wsH p x) r (x + 1) &&
    keepB (vB p mk) (wsH p x) (sc oMu) 64 && keepB (vB p mk) (wsH p x) (sc oMu) (136 * d + 136 * m) &&
    keepB (vB p mk) wsSB (sc 0) 200 && keepB (vB p mk) wsSB (sc (oMu + 136 * d)) (136 * m) &&
    keepB (vB p mk) [(pS (20 + (x + 1)), 7168)] (sc 0) 200

structure HeptC (p : Params) (mk : Bool) (x e d m r : Nat) : Prop where
  rej : Rej7L (vB p mk) (vW p mk) (pS (20 + x)) (sc (oRW p)) (sc (oMu + 136 * d)) m
  ia : inB (vB p mk) (pS (20 + (x + 1))) 7168 = true
  wa : inB (vW p mk) (pS (20 + (x + 1))) 7168 = true
  le : e + 8 ≤ p.k * p.ℓ
  sr : srChk p mk (wsH p x) r (x + 1) = true
  mu : keepB (vB p mk) (wsH p x) (sc oMu) 64 = true
  msg : keepB (vB p mk) (wsH p x) (sc oMu) (136 * d + 136 * m) = true
  st : keepB (vB p mk) wsSB (sc 0) 200 = true
  dat : keepB (vB p mk) wsSB (sc (oMu + 136 * d)) (136 * m) = true
  st' : keepB (vB p mk) [(pS (20 + (x + 1)), 7168)] (sc 0) 200 = true

theorem heptC {p : Params} {x e d m r : Nat} (h : heptChk p mk x e d m r = true) : HeptC p mk x e d m r := by
  simp only [heptChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := h
  exact ⟨rej7Chk_spec c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩

theorem pS_succ (e : Nat) : ((pS (20 + e)).1, (pS (20 + e)).2 + 1024) = pS (20 + (e + 1)) := by
  simp only [oP, Prod.mk.injEq, true_and]; omega_using []

theorem wsO_bases (p : Params) (x : Nat) : ∀ w ∈ [(pS (20 + x), 8192), (sc (oRW p), 9216)], w.1.1 ∈ bases := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by decide, by decide⟩

theorem wsH_bases (p : Params) (x : Nat) : ∀ w ∈ wsK p x, w.1.1 ∈ bases := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by decide, by decide, by decide⟩

/-- What a sampler that was to leave the entries `e, …, e + K - 1` of `Â` from the `x`-th in `scratch` on says
with its result: `r15` is `q` and it. -/
def Filled (p : Params) (σ : State) (q : Bool) (x e K : Nat) (s : State) : Prop :=
  (∀ k < K, Reduced s.mem (pa s (pS (20 + (x + k))))) ∧
    ∃ rr : BitVec 32, (rr = 1 ∨ rr = 0) ∧ s.gpr .r15 = flag (q = true ∧ rr = 1) ∧
      (rr = 1 → ∀ k < K, ∃ b : Bounds, rejNTTPoly b.rejNTT (aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)) =
        some (polyAt s.mem (pa s (pS (20 + (x + k)))))) ∧
      (rr = 0 → ∃ k < K, rejNTTPoly minBounds.rejNTT (aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)) = none)

section Fill
variable {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
  {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {q : Bool} {cH : Poly} {e r : Nat}
include hp hv

/-- `Â` with `K` more entries. -/
theorem Filled.sr {mont : Bool} {s s' : State} (hs : SR mont p h A' (q = true) cH r r e σ s) (h8 : σ.gpr .r8 = 0)
    {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) {x K : Nat} (hx : p.ℓ * r + x = e) (hR : x + K ≤ ring p)
    (hK : e + K ≤ p.k * p.ℓ) (hc : srChk p mk ws r x = true) (hF : Filled p σ q x e K s') :
    ∃ A₂ q', SR mont p h A₂ (q' = true) cH r r (e + K) σ s' ∧ (Samp p σ cH e A' q → Samp p σ cH (e + K) A₂ q') := by
  have L := hs.t.lay hp hv
  obtain ⟨hred, rr, hrr, h15, hs1, hs0⟩ := hF
  have hA : ∀ i < x, 0 ≤ i → keepB (vB p mk) ws (pS (20 + i)) 1024 = true := by
    simp only [srChk, Bool.and_eq_true] at hc
    exact (keepC_spec hc.1.1.1).2.2.2.1
  -- where entry `(r', c)` is
  have hE : ∀ {r' c}, r ≤ r' → p.ℓ * r + (p.ℓ * (r' - r) + c) = p.ℓ * r' + c := fun {r' c} hr => by
    rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hr]
  refine ⟨fun r' c' => if p.ℓ * r' + c' < e then A' r' c' else polyAt s'.mem (pa s' (pA p.ℓ (r' - r) c')), q && (rr == 1),
    hs.upd hp hv hP hc (Nat.le_refl _) (by omega_using [hx, hR]) (by rw [h15]; exact flag_congr (by cases q <;> simp))
      (fun _ r' hr' hl c hc hd => ?_) (fun h0 => absurd h8 h0) (fun r' hr' c hc => ?_),
    fun hS => ⟨fun hq r' hr' c hc hd => ?_, fun hq => ?_, fun hq => ?_⟩⟩
  · unfold Done at hd
    have hE := hE (c := c) hl
    by_cases hy : p.ℓ * r' + c < e
    · have := L.keepPoly hP (by rw [pA_eq]; exact hA _ (by omega_using [hE, hx, hy]) (Nat.zero_le _)) (hs.a h8 r' hr' hl c hc hy)
      simpa only [ifp hy] using this
    · have := hred (p.ℓ * r' + c - e) (by omega_using [hy, hd])
      rw [show x + (p.ℓ * r' + c - e) = p.ℓ * (r' - r) + c by omega_using [hE, hx, hy], ← pA_eq] at this
      simp only [ifn hy]
      exact ⟨this, rfl⟩
  · have h1 := Nat.mul_le_mul_left p.ℓ hr'
    rw [Nat.mul_succ] at h1
    simp only [ifp (show p.ℓ * r' + c < e by omega_using [h1, hx, hc])]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hq
    have hd := hd h8
    unfold Done at hd
    by_cases hy : p.ℓ * r' + c < e
    · simpa only [ifp hy] using hS.ok hq.1 r' hr' c hc fun _ => hy
    · have hl : r ≤ r' := by
        rcases Nat.lt_or_ge r' r with hlt | hge
        · have h1 := Nat.mul_le_mul_left p.ℓ hlt
          rw [Nat.mul_succ] at h1
          exact absurd (show p.ℓ * r' + c < e by omega_using [h1, hx, hc]) hy
        · exact hge
      have hE := hE (c := c) hl
      obtain ⟨b, hb⟩ := hs1 hq.2 (p.ℓ * r' + c - e) (by omega_using [hy, hd])
      obtain ⟨er, ec⟩ := rc_eq hc (show p.ℓ * r' + c = e + (p.ℓ * r' + c - e) by omega_using [hy])
      rw [← er, ← ec, show x + (p.ℓ * r' + c - e) = p.ℓ * (r' - r) + c by omega_using [hE, hx, hy], ← pA_eq] at hb
      exact ⟨b, by simpa only [ifn hy] using hb⟩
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
      obtain ⟨hr, hc⟩ := entry_lt hp (show e + k < p.k * p.ℓ by omega_using [hk, hK])
      exact .inl ⟨_, hr, _, hc, hn⟩

end Fill

section Samplers
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
  {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {q : Bool} {cH : Poly} {x e e' d m r : Nat}
include C hp hv

/-- The eight entries as the call leaves them. -/
theorem oct_ok (R : OctC p mk x e d r) {s : State} (hs : SR P.montgomery p h A' (q = true) cH r r e' σ s) :
    WP isa (aOct8 P p x e) s fun s' => PPostB s s' (wsO p x) ∧ Filled p σ q x e 8 s' := by
  have L := hs.t.lay hp hv
  unfold aOct8
  refine WP.seq (WP.mono (seeds_ok hp L hs.rho R.le) fun s₁ g => ?_)
  have L₁ := L.post g.b
  refine WP.mono (sampled8_ok L₁ R.ia R.wa (g.r15.trans hs.r15) (List.mem_cons_self ..)
    (F := fun k b => rejNTTPoly b.rejNTT (aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)))
    (WP.mono (rej8At_ok C.rej8 L₁ R.rej) fun s₂ ⟨hP, h15, hred, ho⟩ => ⟨hP, h15, hred, ?_⟩))
    fun s₂ ⟨hP, hred, hrr⟩ => ?_
  · rcases ho with ⟨h1, hb⟩ | ⟨h0, k, hk, hn⟩
    · exact .inl ⟨h1, fun k hk => by rw [← g.seed hk]; exact hb k hk⟩
    · exact .inr ⟨h0, k, hk, by rw [← g.seed hk]; exact hn⟩
  have e₂ : ∀ k, poly4 (pa s₁ (pS (20 + x))) k = pa s₂ (pS (20 + (x + k))) := fun k => by
    rw [pa_poly4, pa_rbx hP]
  simp only [e₂] at hred hrr
  exact ⟨g.b.trans hP (wsO_bases p x) (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    hred, hrr⟩

/-- The seven entries as the call leaves them, and the state of the sponge. -/
theorem hept_ok (R : HeptC p mk x e d m r) {s : State} (hs : SR P.montgomery p h A' (q = true) cH r r e' σ s) :
    WP isa (aHept P p x e d m) s fun s' => PPostB s s' (wsH p x) ∧ Filled p σ q (x + 1) (e + 1) 7 s' ∧
      ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 msg → msg.length % 136 = 0 →
        Spec.Sha3.Repr s'.mem (pa s' (sc 0)) 136 (msg ++ bytesAt s.mem (pa s (sc (oMu + 136 * d))) (136 * m)) := by
  have L := hs.t.lay hp hv
  unfold aHept
  refine WP.seq (WP.mono (seeds_ok hp L hs.rho R.le) fun s₁ g => ?_)
  have L₁ := L.post g.b
  have hrej := R.rej
  refine WP.mono (sampledK_ok (K := 7) (ws := wsK p x)
    (F := fun k b => rejNTTPoly b.rejNTT (aSeed (vPk p σ) ((e + 1 + k) / p.ℓ) ((e + 1 + k) % p.ℓ)))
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
    · exact .inl ⟨h1, fun k hk => by
        rw [Nat.add_right_comm e 1 k, Nat.add_assoc e k 1, ← g.seed (by omega_using [hk])]; exact hb k hk⟩
    · exact .inr ⟨h0, k, hk, by
        rw [Nat.add_right_comm e 1 k, Nat.add_assoc e k 1, ← g.seed (by omega_using [hk])]; exact hn⟩
  have e₂ : ∀ k, poly4 (pa s₁ (pS (20 + (x + 1)))) k = pa s₂ (pS (20 + (x + 1 + k))) := fun k => by
    rw [pa_poly4, pa_rbx hP]
  simp only [e₂] at hred hrr
  refine ⟨g.b.trans hP (wsH_bases p x) (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    ⟨hred, hrr⟩, fun msg hm hl => ?_⟩
  have e₃ := L.keepBytes g.b R.st
  rw [pa_rbx g.b] at e₃
  rw [e₀, ← L.keepBytes g.b R.dat]
  exact hsp msg (by rw [pa_rbx g.b]; exact repr_congr e₃ hm) hl

omit C hp hv in
/-- The hash after the seven entries' call. -/
theorem Sp.hept (R : HeptC p mk x e d m r) {s s' : State} (L : Lay (vR p) (vW p mk) s) (h8 : σ.gpr .r8 = 0)
    (hP : PPostB s s' (wsH p x)) (hsp : ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 msg → msg.length % 136 = 0 →
        Spec.Sha3.Repr s'.mem (pa s' (sc 0)) 136 (msg ++ bytesAt s.mem (pa s (sc (oMu + 136 * d))) (136 * m)))
    (hS : Sp p d σ s) : Sp p (d + m) σ s' := by
  refine ⟨by rw [L.keepBytes hP R.mu, hS.mu], ?_⟩
  have := hsp _ hS.rep (by rw [ifp h8, Proof.MlKem.bytesAt_length]; omega_using [])
  rw [ifp h8] at this ⊢
  rw [Nat.mul_add, L.keepBytes hP R.msg, Proof.MlKem.bytesAt_add]
  rwa [show pa s (sc (oMu + 136 * d)) = pa s (sc oMu) + BitVec.ofNat 64 (136 * d) by
    simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this

end Samplers

/-! ## A batch -/

/-- What a test of the flag needs before row `r`. -/
theorem nilChk : ∀ p ∈ params, ∀ mk : Bool, inB (vB p mk) (sc oFL) 8 = true ∧ ∀ r < p.k + 1, srChk p mk [] r = true := by decide +kernel

theorem Sp.nil {p : Params} {d : Nat} {σ s s' : State} (h : Sp p d σ s) (hP : PPostB s s' []) (hm : s'.mem = s.mem) :
    Sp p d σ s' :=
  ⟨by rw [hm, pa_rbx hP]; exact h.mu, by rw [hm, pa_rbx hP, pa_rbx hP]; exact h.rep⟩

/-- With the message absorbed only at the end, the blocks absorbed so far are none. -/
theorem Sp.ofKey {p : Params} {d : Nat} {σ s : State} (h : Sp p d σ s) (h8 : σ.gpr .r8 ≠ 0) (d' : Nat) : Sp p d' σ s :=
  ⟨h.mu, by have := h.rep; rw [ifn h8] at this ⊢; exact this⟩

section Batch
variable {mont : Bool} {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
  {h : List (Vector Bool n)} {A' : Nat → Nat → Poly} {cH : Poly} {b r e d : Nat}
include hp hv

/-- A piece that runs only if the key has no `Â`. -/
theorem unlessKey_ok {Q : Prop} [Decidable Q] (hr : r ≤ p.k) {c : Prog isa} {s : State}
    (hs : SR mont p h A' Q cH b r e σ s) {R : State → Prop}
    (hk : σ.gpr .r8 ≠ 0 → ∀ s₁, SR mont p h A' Q cH b r e σ s₁ → (Sp p d σ s → Sp p d σ s₁) → R s₁)
    (hc : σ.gpr .r8 = 0 → ∀ s₁, SR mont p h A' Q cH b r e σ s₁ → (Sp p d σ s → Sp p d σ s₁) → WP isa c s₁ R) :
    WP isa (unlessKey c) s R := by
  obtain ⟨cF, cN⟩ := nilChk p hp mk
  unfold unlessKey
  refine WP.seq (WP.mono (testFlag_ok hs.t ((hs.t.lay hp hv).inR cF)) fun s₁ ⟨hP, h15, hm, hz⟩ => ?_)
  have h₁ := hs.keep hp hv hP h15 (cN r (Nat.lt_succ_of_le hr))
  exact WP.ite (M := isa) (!(σ.gpr .r8 == 0)) (show s₁.zf.map (!·) = _ by rw [hz]; rfl)
    (fun hb => WP.block_nil (hk (by simpa using hb) s₁ h₁ (·.nil hP hm)))
    fun hb => hc (by simpa using hb) s₁ h₁ (·.nil hP hm)

/-- The entry that a batch's first new one is, and what the batch needs before row `r`, after `d` blocks. -/
def newE (e : Nat) : Option Nat → Nat
  | none => e
  | some _ => e + 1

def batchChk (p : Params) (mk : Bool) (r e d : Nat) (m : Option Nat) : Bool :=
  decide (p.ℓ * r ≤ e) && decide (e + 8 ≤ p.ℓ * r + ring p) && decide (r ≤ p.k) &&
    (mk || match m with
    | none => octChk p mk (e - p.ℓ * r) e d r
    | some m => heptChk p mk (e - p.ℓ * r) e d m r)

theorem batch_ok {P : Prims} (C : PrimsOk P) {m : Option Nat} (hc : batchChk p mk r e d m = true)
    {q : Bool} {s : State} (hs : SR P.montgomery p h A' (q = true) cH r r (newE e m) σ s) :
    WP isa (batch P p r e d m) s fun s' =>
      (∃ A₂ q', SR P.montgomery p h A₂ (q' = true) cH r r (e + 8) σ s' ∧
        (Samp p σ cH (newE e m) A' q → Samp p σ cH (e + 8) A₂ q')) ∧ (Sp p d σ s → Sp p (d + m.getD 0) σ s') := by
  simp only [batchChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl, hR⟩, hr⟩, hc⟩ := hc
  refine unlessKey_ok hp hv hr hs (fun h8 s₁ h₁ hS₁ => ⟨⟨A', q, h₁.ofKey h8 (Nat.le_refl _) hR,
    fun hS => hS.ofKey h8 _⟩, fun hS => (hS₁ hS).ofKey h8 _⟩) fun h8 s₁ h₁ hS₁ => ?_
  obtain rfl := hv.mk0 h8
  rw [Bool.false_or] at hc
  cases m with
  | none =>
    simp only [newE] at h₁ ⊢
    have R := octC hc
    exact WP.mono (oct_ok C hp hv R h₁) fun s' ⟨hP, hF⟩ =>
      ⟨hF.sr hp hv h₁ h8 hP (Nat.add_sub_cancel' hl) (by omega_using [hl, hR]) R.le R.sr,
        fun hS => (hS₁ hS).keep (h₁.t.lay hp hv) hP R.sp⟩
  | some m =>
    simp only [newE] at h₁ ⊢
    have R := heptC hc
    exact WP.mono (hept_ok C hp hv R h₁) fun s' ⟨hP, hF, hsp⟩ =>
      ⟨hF.sr hp hv h₁ h8 hP (K := 7) (show p.ℓ * r + (e - p.ℓ * r + 1) = e + 1 by omega_using [hl])
        (by omega_using [hl, hR]) (by have := R.le; omega_using [this]) R.sr,
        fun hS => (hS₁ hS).hept R (h₁.t.lay hp hv) h8 hP hsp⟩

/-- What moving the entries before `e` from row `r` on, after `n` rows, needs. -/
def shiftChk (p : Params) (mk : Bool) (r n e d : Nat) : Bool :=
  decide (e = p.ℓ * r) || (decide (p.ℓ * r < e) && decide (e ≤ p.ℓ * r + ring p) && decide (r ≤ p.k) && decide (n ≤ r) && (mk ||
    sepB (vB p mk) (pS (20 + p.ℓ * n)) (1024 * (e - p.ℓ * r)) (pS 20) (1024 * (e - p.ℓ * r)) &&
    inB (vW p mk) (pS 20) (1024 * (e - p.ℓ * r)) && srChk p mk [(pS 20, 1024 * (e - p.ℓ * r))] r 0 &&
    spKeep p mk [(pS 20, 1024 * (e - p.ℓ * r))] d && decide (1024 * (e - p.ℓ * r) < 2 ^ 31) &&
    decide (oP (20 + p.ℓ * n) < 2 ^ 31)))

theorem shift_ok {Q : Prop} [Decidable Q] {n : Nat} (hc : shiftChk p mk r n e d = true) {s : State}
    (hs : SR mont p h A' Q cH (r - n) r e σ s) (hn : n ≤ r) :
    WP isa (shift p r n e) s fun s' => SR mont p h A' Q cH r r e σ s' ∧ (Sp p d σ s → Sp p d σ s') := by
  unfold shift
  simp only [shiftChk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  by_cases h0 : e = p.ℓ * r
  · rw [ifp h0]
    refine WP.block_nil ⟨⟨⟨hs.t, hs.hint, Nat.le_refl _, by omega_using [h0], fun _ r' _ hr c _ hd => ?_, hs.ak, hs.rho,
      hs.z, hs.c, hs.rows, hs.r15⟩, hs.nc⟩, fun hS => hS⟩
    unfold Done at hd
    have := Nat.mul_le_mul_left p.ℓ hr
    omega_using [this, hd, h0]
  rw [ifn h0]
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, _⟩, hc⟩ := hc.resolve_left h0
  refine unlessKey_ok hp hv c3 hs (fun h8 s₁ h₁ hS₁ => ⟨h₁.ofKey h8 (Nat.le_refl _) c2, hS₁⟩) fun h8 s₁ h₁ hS₁ => ?_
  obtain ⟨⟨⟨⟨⟨c5, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := hc.resolve_left (by rw [hv.mk0 h8]; decide)
  have L := h₁.t.lay hp hv
  refine WP.mono (Sign.copy_ok (pS 20) (pS (20 + p.ℓ * n)) (1024 * (e - p.ℓ * r)) ⟨by omega_using [c1], by omega_using []⟩
    c9 (by decide) c10 (show Reg.rbx ≠ .rdi by decide) s₁ (L.inR (sepB_spec c5).1) (L.inW c6) (L.disj c5)) fun s₂ ⟨hcp, hfr, k⟩ => ?_
  have hP : PPostB s₁ s₂ [(pS 20, 1024 * (e - p.ℓ * r))] := postB_of_keep k (by decide) (by simpa using hfr)
  refine ⟨h₁.upd hp hv hP c7 (Nat.le_refl _) c2 ((k.gpr (by decide)).trans h₁.r15) (fun _ r' hr' hl c hc hd => ?_) h₁.ak
    fun _ _ _ _ => rfl, fun hS => (hS₁ hS).keep L hP c8⟩
  have ho := h₁.a h8 r' hr' hl c hc hd
  have hE : p.ℓ * r + (p.ℓ * (r' - r) + c) = p.ℓ * r' + c := by
    rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hl]
  have hE' : p.ℓ * (r' - (r - n)) = p.ℓ * n + p.ℓ * (r' - r) := by
    rw [← Nat.mul_add]; exact congrArg (p.ℓ * ·) (by omega_using [hn, hl])
  have ea : ∀ (s : State) j i, pa s (pS (20 + j + i)) = pa s (pS (20 + j)) + BitVec.ofNat 64 (1024 * i) := fun s j i => by
    simp only [pa]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show oP (20 + j + i) = oP (20 + j) + 1024 * i by simp only [oP]; omega_using []]
  rw [pA_eq, hE', Nat.add_assoc, ← Nat.add_assoc 20, ea] at ho
  rw [pA_eq, pa_rbx hP, show 20 + (p.ℓ * (r' - r) + c) = 20 + 0 + (p.ℓ * (r' - r) + c) from rfl, ea]
  unfold Done at hd
  have hj : 1024 * (p.ℓ * (r' - r) + c) + 1024 ≤ 1024 * (e - p.ℓ * r) := by omega_using [hE, hd]
  exact PreparedKey.polyIs_of_copy (by
    rw [← Proof.MlKem.bytesAt_slice _ _ hj, ← Proof.MlKem.bytesAt_slice _ _ hj]
    exact congrArg (fun l : List Byte => List.take 1024 (List.drop (1024 * (p.ℓ * (r' - r) + c)) l)) hcp) ho

end Batch

/-! ## The end of the hash, and the comparison -/

abbrev wsAb : List (Ptr × Nat) := [(sc 0, 200), (sc 200, 640)]

/-- The facts about the parameters the end of the hash after `d` blocks needs. -/
def finChk (p : Params) (mk : Bool) (d : Nat) : Bool :=
  kChk (vB p mk) (vW p mk) && pieceChk (vB p mk) (sc oMu) (msgLen p) && pieceChk (vB p mk) (sc (oMu + 136 * d)) (msgLen p - 136 * d) &&
    decide (136 * d ≤ msgLen p) && outChk (vB p mk) (vW p mk) (sc oCT) p.ctildeLen && tChk p mk wsAb &&
    tChk p mk [(sc 0, 200), (sc oCT, p.ctildeLen), (sc 200, 640)] && inB (vB p mk) (sc oCT) p.ctildeLen &&
    inB (vB p mk) (.r13, 0) p.ctildeLen && decide (0 < p.ctildeLen) && decide (p.ctildeLen ≤ p.sigLen) &&
    inB (vB p mk) (sc oFL) 8 && tChk p mk []

structure FinC (p : Params) (mk : Bool) (d : Nat) : Prop where
  k : kChk (vB p mk) (vW p mk) = true
  m0 : pieceChk (vB p mk) (sc oMu) (msgLen p) = true
  m : pieceChk (vB p mk) (sc (oMu + 136 * d)) (msgLen p - 136 * d) = true
  le : 136 * d ≤ msgLen p
  out : outChk (vB p mk) (vW p mk) (sc oCT) p.ctildeLen = true
  t : tChk p mk wsAb = true
  t' : tChk p mk [(sc 0, 200), (sc oCT, p.ctildeLen), (sc 200, 640)] = true
  ct : inB (vB p mk) (sc oCT) p.ctildeLen = true
  sig : inB (vB p mk) (.r13, 0) p.ctildeLen = true
  c0 : 0 < p.ctildeLen
  cl : p.ctildeLen ≤ p.sigLen
  fl : inB (vB p mk) (sc oFL) 8 = true
  nil : tChk p mk [] = true

theorem finC {p : Params} {d : Nat} (h : finChk p mk d = true) : FinC p mk d := by
  simp only [finChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩

section Fin
variable {P : Prims} (hK : KeccakOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ) {d : Nat}
  (R : FinC p mk d)
include hK hp hv R

theorem absorbFrom_ok {s : State} (ht : T p σ s) {d' : Nat} (hd : d' = 0 ∨ d' = d) :
    WP isa (absorbFrom P p d') s fun s' => PPostB s s' wsAb ∧ s'.gpr .r15 = s.gpr .r15 ∧
      (Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (sc oMu)) (136 * d')) →
        Spec.Sha3.Repr s'.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (sc oMu)) (msgLen p))) := by
  have hc : pieceChk (vB p mk) (sc (oMu + 136 * d')) (msgLen p - 136 * d') = true ∧ 136 * d' ≤ msgLen p := by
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
  refine WP.mono (cmpAnd_ok L₃ R.c0 R.ct R.sig (f.trans hQ)) fun s₄ ⟨hP₄, f₄⟩ => ⟨t₃.step hp hv hP₄ (tChk_nil p hp mk), fun hS => ?_⟩
  have hR := hS₂ _ (by rw [pa_rbx hP₁]; exact hR₁ hS) (by rw [Proof.MlKem.bytesAt_length])
  rw [f₄, pa_rbx hP₃, h₃, pa_rbx hP₂, hR, squeezeFrom_zero,
    t₃.sigSlice (by have := R.cl; omega_using [this] : 0 + p.ctildeLen ≤ p.sigLen), List.drop_zero]
  exact flag_congr (and_congr_right fun _ => Iff.rfl)

end Fin

/-! ## The rows and the batches -/

/-- What `n` rows from row `r`, the first in `scratch`, need after `e` entries, with `d` blocks absorbed. -/
def rowsChk (p : Params) (mk : Bool) (r n d e : Nat) : Bool :=
  decide (r + n ≤ p.k) && (List.range n).all fun i => spKeep p mk (wsR p mk i (r + i)) d && decide (p.ℓ * (r + i + 1) ≤ e) &&
    decide (p.ℓ * (i + 1) ≤ ring p)

/-- What the batches `bs`, from row `r`, with `d` blocks absorbed and `e` entries sampled, and the end need. -/
def restChk (p : Params) (mk : Bool) : List Batch → (r d e : Nat) → Bool
  | [], r, d, e => decide (r = p.k) && decide (e = p.k * p.ℓ) && finChk p mk d
  | b :: bs, r, d, e => decide (e = newE b.e b.m) && batchChk p mk r b.e d b.m && rowsChk p mk r b.n (d + b.m.getD 0) (b.e + 8) &&
      shiftChk p mk (r + b.n) b.n (b.e + 8) (d + b.m.getD 0) && restChk p mk bs (r + b.n) (d + b.m.getD 0) (b.e + 8)

theorem batchesChk : ∀ p ∈ params, ∀ mk : Bool, restChk p mk (batches p) 0 0 0 = true := by decide +kernel

section Rest
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {σ : State} (hv : VPre p mk σ)
  {h : List (Vector Bool n)} {cH : Poly}
include C hp hv

theorem rows_ok {A' : Nat → Nat → Poly} {Q : Prop} [Decidable Q] {r n d e : Nat} (hc : rowsChk p mk r n d e = true) {s : State}
    (hs : SR P.montgomery p h A' Q cH r r e σ s) (hS : Sp p d σ s) :
    WP isa (seqR (fun r' => row P p (r' - r) r') r n) s fun s' =>
      SR P.montgomery p h A' Q cH r (r + n) e σ s' ∧ Sp p d σ s' := by
  simp only [rowsChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨c1, c2⟩ := hc
  refine seqR_ok (I := fun r' s => SR P.montgomery p h A' Q cH r r' e σ s ∧ Sp p d σ s) n r
    (fun r' h1 h2 st ⟨hs, hS⟩ => ?_) s ⟨hs, hS⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := c2 (r' - r) (by omega_using [h1, h2])
  rw [show r + (r' - r) = r' by omega_using [h1]] at k1 k2
  exact WP.mono (row_ok C hp hv (by omega_using [c1, h2]) k3 hs k2) fun s' ⟨h', hP⟩ => ⟨h', hS.keep (hs.t.lay hp hv) hP k1⟩

/-- At the end: the comparison, with `Â` and `c` as sampled. -/
def FinR (p : Params) (h : List (Vector Bool n)) (cH : Poly) (σ s' : State) : Prop :=
  T p σ s' ∧ ∃ A' q, Samp p σ cH (p.k * p.ℓ) A' q ∧
    s'.gpr .r15 = flag (q = true ∧ H (vMu σ ++ w1Enc p σ h A' cH) p.ctildeLen = vCt p (vSig p σ))

theorem rest_ok : ∀ (bs : List Batch) (r d e : Nat), restChk p mk bs r d e = true → ∀ {A' : Nat → Nat → Poly} {q : Bool}
    {s : State}, SR P.montgomery p h A' (q = true) cH r r e σ s → Samp p σ cH e A' q → Sp p d σ s →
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
    obtain ⟨⟨⟨⟨rfl, c1⟩, c2⟩, c3⟩, c4⟩ := hc
    exact WP.seq (WP.mono (batch_ok hp hv C c1 hs) fun s₁ ⟨⟨A₁, q₁, h₁, hq₁⟩, hS₁⟩ =>
      WP.seq (WP.mono (rows_ok C hp hv c2 h₁ (hS₁ hS)) fun s₂ ⟨h₂, hS₂⟩ =>
        WP.seq (WP.mono (shift_ok hp hv c3 (by rw [Nat.add_sub_cancel]; exact h₂) (Nat.le_add_left _ _))
          fun s₃ ⟨h₃, hS₃⟩ => rest_ok bs _ _ _ c4 h₃ (hq₁ hq) (hS₃ hS₂))))

theorem compute_ok {A' : Nat → Nat → Poly} {q : Bool} {s : State}
    (hs : SC P.montgomery p h A' (q = true) 0 cH 0 0 0 σ s) (hq : Samp p σ cH 0 A' q) :
    WP isa (compute P p) s (FinR p h cH σ) := by
  unfold compute
  refine WP.seq (WP.mono (seqR_ok (I := fun i => SC P.montgomery p h A' (q = true) i cH 0 0 0 σ) p.ℓ 0
    (fun i _ hi st hst => nttZ_ok C hp hv (by omega_using [hi]) hst) s hs) fun s₁ hs₁ => ?_)
  rw [Nat.zero_add] at hs₁
  refine WP.seq (WP.mono (WP.seq (WP.mono (zeroN_ok hp hv hs₁) fun _ h =>
    WP.seq (WP.mono (negSub_ok hp hv C h.1 h.2) fun _ h => nttN_ok hp hv C h.1 h.2))) fun s₂ hs₂ => ?_)
  exact WP.seq (WP.mono (openMsg_ok hp hv hs₂) fun s₃ ⟨hs₃, hS₃⟩ => rest_ok C hp hv _ _ _ _ (batchesChk p hp mk) hs₃ hq hS₃)

end Rest

end VG.Proof.MlDsa.X86_64.Verify
