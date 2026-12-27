module

public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Arith
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlKem.Arith

/-!
# ML-DSA verification on AArch64: what computing `w′₁` keeps

With the entries `A'` of `Â` and `c = c0` as the samplers left them, and `x24`
their result `q` (`SC`): what a write to `scratch` keeps of it (`SCChk`,
`scchks`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Verify

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Verify
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt nttInv multiplyNTT Bounds minBounds rejNTTPoly sampleInBall simpleBitPack d ofInt)
open VG.Proof.MlDsa (polyAt natPolyAt coeffAt Reduced PolyIs NatPolyIs HintIs)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Proof.MlDsa.Verify (zHat dotAcc t1Hat wRow w1Row vT1 aSeed)

/-- Where row `r` of `w1Encode(w′₁)` goes. -/
abbrev rowP (p : Params) (r : Nat) : Ptr := sc (oP 0 + w1Len p * r)

/-- What the samplers of the first `e` entries of `Â` (or of none, with a key's matrix) and of `c` gave: `q` whether
they succeeded, `Â = A'` and `c = c0` if so. -/
def Gd (p : Params) (e : Nat) (σ : State) (A' : Nat → Nat → Poly) (c0 : Poly) (q : Bool) : Prop :=
  (q = true → (∀ r < p.k, ∀ c < p.ℓ, (σ.gpr .x22 = 0 → p.ℓ * r + c < e) → ∃ b : Bounds, rejNTTPoly b.rejNTT (aSeed (vPk p σ) r c) = some (A' r c)) ∧
      ∃ b : Bounds, (sampleInBall p.τ b.ball (ctOf p σ)).map toRq = some c0) ∧
    (q = false → (∃ r < p.k, ∃ c < p.ℓ, rejNTTPoly minBounds.rejNTT (aSeed (vPk p σ) r c) = none) ∨
      (sampleInBall p.τ minBounds.ball (ctOf p σ)).map toRq = none)

/-- A piece that writes `ws`, in the first `N` bytes of `scratch`, keeps `SC` from row `r` on, whose entries are where
those of row `i` (of 3) go, but for `c` and `NTT(-c)`. -/
structure SCChk₀ (p : Params) (N i r : Nat) (ws : List (Ptr × Nat)) : Prop where
  vc : vcChk p N ws = true
  hint : keepB (vR p) (vN N) ws (hP p 0) (1024 * p.k) = true
  a : ∀ i' < 3, i ≤ i' → ∀ c < p.ℓ, keepB (vR p) (vF p) ws (gP p (p.ℓ * i' + c)) 1024 = true
  z : ∀ i < p.ℓ, keepB (vR p) (vN N) ws (zP p i) 1024 = true
  rows : ∀ r' < r, keepB (vR p) (vN N) ws (rowP p r') (w1Len p) = true
  pre : keepB (vR p) (vN N) ws (bP p) (w1Len p * r) = true

/-- The sizes of `scratch` that the pieces use. -/
inductive Sz (p : Params) : Nat → Prop
  | small : Sz p (scrLen p)
  | full : Sz p (fullLen p)

theorem Sz.le {p : Params} {N : Nat} (h : Sz p N) : scrLen p ≤ N ∧ N ≤ fullLen p := by
  cases h
  exacts [⟨Nat.le_refl _, scrLen_le p⟩, ⟨scrLen_le p, Nat.le_refl _⟩]

/-- A piece that writes `ws` keeps `SC` from row `r` on, once `NTT(-c)` is there, and `c` not needed. -/
structure SCChk (p : Params) (N i r : Nat) (ws : List (Ptr × Nat)) : Prop extends SCChk₀ p N i r ws where
  nc : keepB (vR p) (vN N) ws (nP p) 1024 = true

theorem ar_lt {p : Params} {r c : Nat} (hr : r < p.k) (hc : c < p.ℓ) : p.ℓ * r + c < p.k * p.ℓ := by
  have := Nat.mul_le_mul_left p.ℓ (show r + 1 ≤ p.k by omega_arith)
  rw [Nat.mul_succ, Nat.mul_comm p.ℓ p.k] at this
  omega_arith

theorem ar3 {p : Params} {i c : Nat} (hi : i < 3) (hc : c < p.ℓ) : p.ℓ * i + c < 3 * p.ℓ := by
  have := Nat.mul_le_mul_left p.ℓ (show i + 1 ≤ 3 from hi)
  rw [Nat.mul_succ, Nat.mul_comm p.ℓ 3] at this
  omega_arith

theorem keepB_append {rbs wbs : List (Reg × Nat)} {ws₁ ws₂ : List (Ptr × Nat)} {q : Ptr} {l : Nat}
    (h₁ : keepB rbs wbs ws₁ q l = true) (h₂ : keepB rbs wbs ws₂ q l = true) :
    keepB rbs wbs (ws₁ ++ ws₂) q l = true := by
  simp only [keepB, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem vcChk_append {p : Params} {N : Nat} {ws₁ ws₂ : List (Ptr × Nat)} (h₁ : vcChk p N ws₁ = true)
    (h₂ : vcChk p N ws₂ = true) : vcChk p N (ws₁ ++ ws₂) = true := by
  simp only [vcChk, Bool.and_eq_true] at *
  exact ⟨⟨⟨keepB_append h₁.1.1.1 h₂.1.1.1, keepB_append h₁.1.1.2 h₂.1.1.2⟩, keepB_append h₁.1.2 h₂.1.2⟩,
    keepB_append h₁.2 h₂.2⟩

/-- The checks of two pieces of writes, for both. -/
theorem SCChk.append {p : Params} {N i r : Nat} {ws₁ ws₂ : List (Ptr × Nat)} (h₁ : SCChk p N i r ws₁)
    (h₂ : SCChk p N i r ws₂) : SCChk p N i r (ws₁ ++ ws₂) :=
  ⟨⟨vcChk_append h₁.vc h₂.vc, keepB_append h₁.hint h₂.hint,
    fun r' hr' hl c hc => keepB_append (h₁.a r' hr' hl c hc) (h₂.a r' hr' hl c hc),
    fun i hi => keepB_append (h₁.z i hi) (h₂.z i hi),
    fun r' hr' => keepB_append (h₁.rows r' hr') (h₂.rows r' hr'),
    keepB_append h₁.pre h₂.pre⟩, keepB_append h₁.nc h₂.nc⟩

/-- A write to `scratch` keeps a region of another buffer, both in the layout. -/
theorem vkeepB_one_diff {p : Params} {r' : Reg} {N o n o' l : Nat} (hne : r' ≠ .x26)
    (hq : inB (vR p ++ vN N) (r', o') l = true) (hi : inB (vR p ++ vN N) (.x26, o) n = true) :
    keepB (vR p) (vN N) [((.x26, o), n)] (r', o') l = true := by
  simp only [keepB, List.all_cons, List.all_nil, sepB_v hne (.inr rfl), hq, hi, Bool.and_self]

/-- A write to `scratch` keeps a region of `scratch` apart from it, both in the layout. -/
theorem vkeepB_one_same {p : Params} {N o n o' l : Nat} (hq : o' + l ≤ N) (hi : o + n ≤ N)
    (h : o' + l ≤ o ∨ o + n ≤ o') : keepB (vR p) (vN N) [((.x26, o), n)] (.x26, o') l = true := by
  have hq' : inB (vR p ++ vN N) (.x26, o') l = true := (vinB_x26 p o' l).trans (decide_eq_true hq)
  have hi' : inB (vR p ++ vN N) (.x26, o) n = true := (vinB_x26 p o n).trans (decide_eq_true hi)
  simp only [keepB, List.all_cons, List.all_nil, sepB_same, hq', hi', Bool.and_true, Bool.true_and,
    Bool.or_eq_true, decide_eq_true_eq]
  exact h

/-- No writes. -/
theorem SCChk.nil {p : Params} (hF : VFacts p) {N i r : Nat} (hN : Sz p N) (hr : r ≤ p.k) : SCChk p N i r [] := by
  cases hN <;> exact
  ⟨⟨by vlayd, by vlayd, fun _ _ _ _ _ => by vlayd, fun _ _ => by vlayd, fun _ _ => by vlayd, by vlayd⟩, by vlayd⟩

/-- A write to `NTT(-c)`, before the rows. -/
theorem SCChk₀.n {p : Params} (hF : VFacts p) : SCChk₀ p (scrLen p) 0 0 [(nP p, 1024)] :=
  ⟨by vlayd, by vlayd, fun _ _ _ _ _ => by vlayd, fun _ _ => by vlayd, fun _ h => absurd h (Nat.not_lt_zero _), by vlayd⟩

/-- A write to `scratch` apart from what `SC` holds, proved once for any region: each check is about
the write and one region. -/
theorem SCChk.x26 {p : Params} (hF : VFacts p) {N i r : Nat} (hN : Sz p N) (hr : r ≤ p.k) {o n : Nat}
    (h1 : o + n ≤ SV ∨ SV + 120 ≤ o) (h2 : o + n ≤ oP (4 + p.k + p.ℓ + p.ℓ * i) ∨ oP (4 + p.k + p.ℓ + 3 * p.ℓ) ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 0 + w1Len p * r ≤ o)
    (h4 : o + n ≤ oP 1 ∨ oP (2 + p.k + p.ℓ) ≤ o)
    (h5 : o + n ≤ N) :
    SCChk p N i r [((.x26, o), n)] := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hs := scr_eq p
  have hf := full_eq p
  have hN' := hN.le
  have hi : inB (vR p ++ vN N) (.x26, o) n = true := (vinB_x26 p o n).trans (decide_eq_true h5)
  have bx : ∀ {o' l : Nat}, o' + l ≤ scrLen p → (o' + l ≤ o ∨ o + n ≤ o') →
      keepB (vR p) (vN N) [((.x26, o), n)] (.x26, o') l = true :=
    fun h => vkeepB_one_same (Nat.le_trans h hN'.1) h5
  have hw : w1Len p * r ≤ 1024 := by
    have := Nat.mul_le_mul_left (w1Len p) hr; rw [Nat.mul_comm (w1Len p) p.k] at this; have := hF.w1; omega_arith
  simp only [SV, oP] at h1 h2 h3 h4
  refine ⟨⟨?_, bx ?_ ?_, fun i' hi' hl c hc => vkeepB_one_same ?_ (Nat.le_trans h5 hN'.2) ?_, fun j hj => bx ?_ ?_, fun r' hr' => bx ?_ ?_, bx ?_ ?_⟩,
    bx ?_ ?_⟩
  · have hpk := hF.pk; have hsg := hF.sig
    simp only [vcChk, Bool.and_eq_true]
    exact ⟨⟨⟨bx (by rw [hs]; simp only [SV]; omega_arith) (by simp only [SV]; omega_arith),
      vkeepB_one_diff (by decide) ((vinB_x25 p 0 _).trans (decide_eq_true (Nat.le_of_eq (Nat.zero_add _)))) hi⟩,
      bx (by rw [hs]; simp only [oMV]; omega_arith) (by simp only [oMV]; omega_arith)⟩,
      vkeepB_one_diff (by decide) ((vinB_x27 p 0 _).trans (decide_eq_true (Nat.le_of_eq (Nat.zero_add _)))) hi⟩
  all_goals simp only [oP]
  · rw [hs]; omega_arith
  · omega_arith
  · have := ar3 hi' hc; rw [hf]; omega_arith
  · have := ar3 hi' hc; have := Nat.mul_le_mul_left p.ℓ hl; omega_arith
  · rw [hs]; omega_arith
  · omega_arith
  · rcases hF.wl with e | e <;> rw [e] at h3 hw ⊢ <;> rw [hs] <;> omega_arith
  · rcases hF.wl with e | e <;> rw [e] at h3 hw ⊢ <;> omega_arith
  · rw [hs]; omega_arith
  · omega_arith
  · rw [hs]; omega_arith
  · omega_arith

theorem SCChk.cons_x26 {p : Params} (hF : VFacts p) {N i r : Nat} (hN : Sz p N) (hr : r ≤ p.k) {o n : Nat} {ws : List (Ptr × Nat)}
    (h1 : o + n ≤ SV ∨ SV + 120 ≤ o) (h2 : o + n ≤ oP (4 + p.k + p.ℓ + p.ℓ * i) ∨ oP (4 + p.k + p.ℓ + 3 * p.ℓ) ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 0 + w1Len p * r ≤ o ∨ oP 0 + 1024 ≤ o)
    (h4 : o + n ≤ oP 1 ∨ oP (2 + p.k + p.ℓ) ≤ o)
    (h5 : o + n ≤ N)
    (h : SCChk p N i r ws) : SCChk p N i r (((.x26, o), n) :: ws) := by
  have : w1Len p * r ≤ 1024 := by
    have := Nat.mul_le_mul_left (w1Len p) hr; rw [Nat.mul_comm (w1Len p) p.k] at this; have := hF.w1; omega_arith
  exact (SCChk.x26 hF hN hr h1 h2 (by omega_arith) h4 h5).append (ws₁ := [_]) h

/-- Proves an `SCChk` of writes to `scratch` by `SCChk.cons_x26`, with `hr : r ≤ p.k`. -/
tactic_template "scchks " hF:term:max hr:term:max : tactic => `(tactic| (
                   repeat' (first
                     | with_reducible exact VG.Proof.MlDsa.AArch64.Verify.SCChk.nil $hF (by first | with_reducible exact VG.Proof.MlDsa.AArch64.Verify.Sz.small | with_reducible exact VG.Proof.MlDsa.AArch64.Verify.Sz.full) $hr
                     | apply VG.Proof.MlDsa.AArch64.Verify.SCChk.cons_x26 $hF (hr := $hr))
                   all_goals first | with_reducible exact VG.Proof.MlDsa.AArch64.Verify.Sz.small | with_reducible exact VG.Proof.MlDsa.AArch64.Verify.Sz.full | (
                     have := ($hF).w1; have := ($hF).k; have := ($hF).l; have := ($hF).kl; have := ($hF).ct.2
                     try rw [VG.Proof.MlDsa.AArch64.Verify.scr_eq]
                     try rw [VG.Proof.MlDsa.AArch64.Verify.full_eq]
                     try simp only [VG.Impl.MlDsa.AArch64.KeyGen.oP, VG.Impl.MlDsa.AArch64.KeyGen.SV,
                       VG.Impl.MlDsa.AArch64.KeyGen.oSS, VG.Impl.MlDsa.AArch64.Verify.oCT]
                     omega_arith)))

/-! ## From the samplers -/

theorem seedOf_ar (p : Params) (σ : State) {r c : Nat} (hc : c < p.ℓ) :
    seedOf p σ (p.ℓ * r + c) = aSeed (vPk p σ) r c := by
  have hl : 0 < p.ℓ := by omega_arith
  rw [seedOf, Nat.mul_add_div hl, Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-! ## A row -/

/-- `Σₛ Â[r, s] ẑ[s]`. -/
abbrev rDot (p : Params) (σ : State) (A' : Nat → Nat → Poly) (r : Nat) : Poly := dotAcc p (vSig p σ) A' r p.ℓ
/-- `t₁[r] · 2ᵈ`. -/
abbrev rU (p : Params) (σ : State) (r : Nat) : Poly := (vT1 (vPk p σ) r).map fun c => ofInt (c * 2 ^ d : Nat)

theorem hintRow_pa (p : Params) (s : State) (r : Nat) :
    pa s (hP p r) = pa s (hP p 0) + BitVec.ofNat 64 (1024 * r) := by
  have e : oP (1 + r) = oP (1 + 0) + 1024 * r := by simp only [oP]; omega_arith
  rw [show pa s (hP p r) = s.gpr .x26 + BitVec.ofNat 64 (oP (1 + r)) from rfl,
    show pa s (hP p 0) = s.gpr .x26 + BitVec.ofNat 64 (oP (1 + 0)) from rfl, e, BitVec.ofNat_add,
    BitVec.add_assoc]

end VG.Proof.MlDsa.AArch64.Verify
