module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Arith
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Pack
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RowPack
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.LazyInv
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Instances
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlKem.Mem

/-!
# ML-DSA key generation on AArch64: after the secrets

Once the secrets are sampled, the rest of the function has `s₁ ‖ s₂` in memory
as `S`, a part of `Â` as `A`, and `x24` as `R` (`Good`), and computes the keys
from them, whatever they are (`KR`): after the copies of `ρ` and `K`
(`copies_piece`), the first `nj` entries of `s₁` in the NTT domain, the first
`e` entries of `Â`, the first `nr` rows of `t` packed to `pk` and `sk`, and,
once the hash of `pk` has started, the state that has absorbed its first blocks.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack simpleBitPack)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs LazyPolyIs)
open VG.Proof.MlDsa.KeyGen (t1K t0K Small ifp ifn)
open VG.Spec.Sha3 (bytesAt stateAt absorb)

/-- The first `n` copies of `ρ` in the seeds. -/
def MatrixPrefixes (p : Params) (σ : State) (n : Nat) (s : State) : Prop :=
  ∀ k < n, bytesAt s.mem (pa s (sc (oSA4 + 34 * k))) 32 = rhoOf p σ

/-- What the rest of the function has done beside the rows: `e` is the number of entries of `Â` sampled, `r` the row
whose entries are the first of those in `scratch`, and `h` the number of blocks of `pk` absorbed, once the hash has started. -/
structure Cur where
  e : Nat
  r : Nat
  h : Option Nat

variable {c : Cur}

/-- After the secrets: the keys from `A`, `S` and `R`, so far. The transforms of `s₁` are any signed
representatives. -/
structure KR (p : Params) (c : Cur) (σ : State) (A : Nat → Poly) (S : Nat → IPoly) (R : BitVec 64) (nj nr : Nat)
    (s : State) : Prop where
  kc : KC p σ s
  x24 : s.gpr .x24 = R
  he : c.e ≤ p.k * p.ℓ
  hw : p.ℓ * c.r ≤ c.e ∧ c.e ≤ p.ℓ * c.r + 14
  good : Good p σ c.e (p.ℓ + p.k) A S R
  small : ∀ r < p.ℓ + p.k, Small p.η (S r)
  aS : ∀ e, p.ℓ * c.r ≤ e → e < c.e → PolyIs s.mem (pa s (wP p c.r e)) (A e)
  s2 : ∀ i < p.k, PolyIs s.mem (pa s (sP (p.ℓ + i))) (toRq (S (p.ℓ + i)))
  s1 : ∀ j < p.ℓ, if j < nj then LazyPolyIs s.mem (pa s (sP j)) (ntt (toRq (S j)))
    else PolyIs s.mem (pa s (sP j)) (toRq (S j))
  pk0 : bytesAt s.mem (pa s (.x25, 0)) 32 = rhoOf p σ
  sk0 : bytesAt s.mem (pa s (.x27, 0)) 32 = rhoOf p σ
  sk1 : bytesAt s.mem (pa s (.x27, 32)) 32 = kOf p σ
  packs : ∀ r < p.ℓ + p.k, bytesAt s.mem (pa s (.x27, 128 + lenS p * r)) (lenS p) = bitPack (S r) p.η p.η
  rows : ∀ i < nr, bytesAt s.mem (pa s (.x25, 32 + 320 * i)) 320 = simpleBitPack (t1K p A S i) 1023 ∧
    bytesAt s.mem (pa s (.x27, oT0 p + 416 * i)) 416 = bitPack (t0K p A S i) 4095 4096
  sa : MatrixPrefixes p σ 3 s
  hs : ∀ d, c.h = some d → 136 * d ≤ 32 + 320 * nr ∧
    stateAt s.mem (pa s (sc (oTr p))) = absorb 136 (bytesAt s.mem (pa s (.x25, 0)) (136 * d))

/-- Where an entry of `Â` in `scratch` is. -/
theorem wP_at {p : Params} {r e e' : Nat} (hw : e ≤ p.ℓ * r + 14) (h1 : p.ℓ * r ≤ e') (h2 : e' < e) :
    ∃ q, q < e - p.ℓ * r ∧ q < 14 ∧ wP p r e' = sc (oP (p.ℓ + p.k + 1 + q)) :=
  ⟨e' - p.ℓ * r, by omega_using [h1, h2], by omega_using [hw, h1, h2], rfl⟩

/-- A piece that writes `ws` keeps what `KR` says. -/
structure KRChk (p : Params) (c : Cur) (nr : Nat) (ws : List (Ptr × Nat)) : Prop where
  kc : kcChk p ws = true
  aS : ∀ e, p.ℓ * c.r ≤ e → e < c.e → keepB kgR (kgW p) ws (wP p c.r e) 1024 = true
  s2 : ∀ i < p.k, keepB kgR (kgW p) ws (sP (p.ℓ + i)) 1024 = true
  s1 : ∀ j < p.ℓ, keepB kgR (kgW p) ws (sP j) 1024 = true
  pk0 : keepB kgR (kgW p) ws (.x25, 0) 32 = true
  sk0 : keepB kgR (kgW p) ws (.x27, 0) 32 = true
  sk1 : keepB kgR (kgW p) ws (.x27, 32) 32 = true
  packs : ∀ r < p.ℓ + p.k, keepB kgR (kgW p) ws (.x27, 128 + lenS p * r) (lenS p) = true
  rows : ∀ i < nr, keepB kgR (kgW p) ws (.x25, 32 + 320 * i) 320 = true ∧
    keepB kgR (kgW p) ws (.x27, oT0 p + 416 * i) 416 = true
  sa : ∀ k < 3, keepB kgR (kgW p) ws (sc (oSA4 + 34 * k)) 32 = true
  pks : keepB kgR (kgW p) ws (.x25, 0) (32 + 320 * nr) = true
  st : c.h ≠ none → keepB kgR (kgW p) ws (sc (oTr p)) 200 = true

theorem keepB_append {rbs wbs : List (Reg × Nat)} {ws₁ ws₂ : List (Ptr × Nat)} {q : Ptr} {l : Nat}
    (h₁ : keepB rbs wbs ws₁ q l = true) (h₂ : keepB rbs wbs ws₂ q l = true) :
    keepB rbs wbs (ws₁ ++ ws₂) q l = true := by
  simp only [keepB, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem kcChk_append {p : Params} {ws₁ ws₂ : List (Ptr × Nat)} (h₁ : kcChk p ws₁ = true)
    (h₂ : kcChk p ws₂ = true) : kcChk p (ws₁ ++ ws₂) = true := by
  simp only [kcChk] at *
  exact keepB_append h₁ h₂

/-- The checks of two pieces of writes, for both. -/
theorem KRChk.append {p : Params} {nr : Nat} {ws₁ ws₂ : List (Ptr × Nat)} (h₁ : KRChk p c nr ws₁)
    (h₂ : KRChk p c nr ws₂) : KRChk p c nr (ws₁ ++ ws₂) :=
  ⟨kcChk_append h₁.kc h₂.kc, fun e h he => keepB_append (h₁.aS e h he) (h₂.aS e h he),
    fun i hi => keepB_append (h₁.s2 i hi) (h₂.s2 i hi), fun j hj => keepB_append (h₁.s1 j hj) (h₂.s1 j hj),
    keepB_append h₁.pk0 h₂.pk0, keepB_append h₁.sk0 h₂.sk0, keepB_append h₁.sk1 h₂.sk1,
    fun r hr => keepB_append (h₁.packs r hr) (h₂.packs r hr),
    fun i hi => ⟨keepB_append (h₁.rows i hi).1 (h₂.rows i hi).1, keepB_append (h₁.rows i hi).2 (h₂.rows i hi).2⟩,
    fun k hk => keepB_append (h₁.sa k hk) (h₂.sa k hk), keepB_append h₁.pks h₂.pks,
    fun h => keepB_append (h₁.st h) (h₂.st h)⟩

/-! The checks of a write to one region, proved once for any region: each check
is about the write and one region, apart from it or in another buffer. -/

/-- A write keeps a region of another buffer, both in the layout. -/
theorem keepB_one_diff {p : Params} {r r' : Reg} {o n o' l : Nat} (hne : r' ≠ r)
    (hr : r ∈ [Reg.x25, .x26, .x27]) (hr' : r' ∈ [Reg.x25, .x26, .x27])
    (hq : inB (kgR ++ kgW p) (r', o') l = true) (hi : inB (kgR ++ kgW p) (r, o) n = true) :
    keepB kgR (kgW p) [((r, o), n)] (r', o') l = true := by
  simp only [keepB, List.all_cons, List.all_nil, sepB_kg hne hr' hr, hq, hi, Bool.and_self]

/-- A write keeps a region of its buffer apart from it, both in the layout. -/
theorem keepB_one_same {p : Params} {r : Reg} {o n o' l : Nat}
    (hq : inB (kgR ++ kgW p) (r, o') l = true) (hi : inB (kgR ++ kgW p) (r, o) n = true)
    (h : o' + l ≤ o ∨ o + n ≤ o') : keepB kgR (kgW p) [((r, o), n)] (r, o') l = true := by
  simp only [keepB, List.all_cons, List.all_nil, sepB_same, hq, hi, Bool.and_true, Bool.true_and,
    Bool.or_eq_true, decide_eq_true_eq]
  exact h

theorem inB_of_x26 {p : Params} {o l : Nat} (h : o + l ≤ kgLen p) : inB (kgR ++ kgW p) (.x26, o) l = true :=
  (inB_x26 p o l).trans (decide_eq_true h)
theorem inB_of_x25 {p : Params} {o l : Nat} (h : o + l ≤ p.pkLen) : inB (kgR ++ kgW p) (.x25, o) l = true :=
  (inB_x25 p o l).trans (decide_eq_true h)
theorem inB_of_x27 {p : Params} {o l : Nat} (h : o + l ≤ p.skLen) : inB (kgR ++ kgW p) (.x27, o) l = true :=
  (inB_x27 p o l).trans (decide_eq_true h)

/-- A write to `pk` or `sk` keeps what `KC` says. -/
theorem kcChk_one {p : Params} (hF : PFacts p) {r : Reg} {o n : Nat} (hr : r = .x25 ∨ r = .x27)
    (hi : inB (kgR ++ kgW p) (r, o) n = true) : kcChk p [((r, o), n)] = true := by
  have hs := hF.scr
  have hm : r ∈ [Reg.x25, .x26, .x27] := by rcases hr with rfl | rfl <;> decide
  exact keepB_one_diff (by rcases hr with rfl | rfl <;> decide) hm (by decide)
      (inB_of_x26 (by simp only [SV]; omega_using [hs])) hi

/-- A write to `scratch` outside the saved registers, the copies of `ρ`, the polynomials so far and, once the hash
has started, its state. -/
theorem KRChk.x26 {p : Params} (hF : PFacts p) (he : c.e ≤ p.ℓ * c.r + 14) {nr : Nat} (hnr : nr ≤ p.k) {o n : Nat}
    (h1 : o + n ≤ SV ∨ SV + 48 ≤ o)
    (h2 : o + n ≤ oP 0 ∨ oP (p.ℓ + p.k) ≤ o ∧ o + n ≤ oP (p.ℓ + p.k + 1) ∨ oP (p.ℓ + p.k + 1 + (c.e - p.ℓ * c.r)) ≤ o) (h3 : o + n ≤ kgLen p)
    (h4 : ∀ k < 3, oSA4 + 34 * k + 32 ≤ o ∨ o + n ≤ oSA4 + 34 * k)
    (h5 : c.h = none ∨ oTr p + 200 ≤ o ∨ o + n ≤ oTr p) :
    KRChk p c nr [((.x26, o), n)] := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hi := inB_of_x26 h3
  have hs := hF.scr
  have hsk := hF.sk
  have hpk := hF.pk
  simp only [SV] at h1
  simp only [oP] at h2
  simp only [oT0] at hsk
  have bx : ∀ {o' l : Nat}, o' + l ≤ kgLen p → (o' + l ≤ o ∨ o + n ≤ o') →
      keepB kgR (kgW p) [((.x26, o), n)] (.x26, o') l = true :=
    fun h => keepB_one_same (inB_of_x26 h) hi
  have b26 : ∀ {o' l : Nat}, o' + l ≤ p.pkLen → keepB kgR (kgW p) [((.x26, o), n)] (.x25, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (inB_of_x25 h) hi
  have b27 : ∀ {o' l : Nat}, o' + l ≤ p.skLen → keepB kgR (kgW p) [((.x26, o), n)] (.x27, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (inB_of_x27 h) hi
  have kc : kcChk p [((.x26, o), n)] = true := by
    exact bx (by rw [hs]; simp only [SV]; omega_using []) (by simp only [SV]; omega_using [h1])
  refine ⟨kc, fun e h1' he' => by
      obtain ⟨q, hq1, hq2, e⟩ := wP_at he h1' he'
      rw [e]
      exact bx (by rw [hs]; simp only [oP]; omega_using [hq2, hkl]) (by simp only [oP]; omega_using [h2, hq1]), fun i hi' => bx ?_ ?_, fun j hj => bx ?_ ?_, b26 ?_, b27 ?_, b27 ?_,
    fun r hr' => b27 ?_, fun i hi' => ⟨b26 ?_, b27 ?_⟩, fun k hk' => bx ?_ (h4 k hk'), b26 ?_, fun h => bx ?_ (h5.resolve_left h)⟩
  all_goals try simp only [oP, oT0, oSA4, oTr, oR4]
  · rw [hs]; omega_using [hi']
  · omega_using [h2, hi']
  · rw [hs]; omega_using [hj]
  · omega_using [h2, hj]
  · omega_using [hpk]
  · omega_using [hsk]
  · omega_using [hsk]
  · rcases hF.eta with ⟨_, hlen⟩ | ⟨_, hlen⟩ <;> simp only [hlen] at hsk ⊢ <;> omega_using [hr', hsk]
  · omega_using [hnr, hpk, hi']
  · omega_using [hnr, hsk, hi']
  · rw [hs]; omega_using [hk']
  · omega_using [hnr, hpk]
  · rw [hs]; omega_using [hkl]

/-- A write to `pk` after the rows so far. -/
theorem KRChk.x25 {p : Params} (hF : PFacts p) (he : c.e ≤ p.ℓ * c.r + 14) {nr : Nat} (hnr : nr ≤ p.k) {o n : Nat}
    (h1 : 32 + 320 * nr ≤ o) (h2 : o + n ≤ p.pkLen) : KRChk p c nr [((.x25, o), n)] := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hi := inB_of_x25 h2
  have hs := hF.scr
  have hsk := hF.sk
  have hpk := hF.pk
  simp only [oT0] at hsk
  have bx : ∀ {o' l : Nat}, o' + l ≤ kgLen p → keepB kgR (kgW p) [((.x25, o), n)] (.x26, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (inB_of_x26 h) hi
  have b26 : ∀ {o' l : Nat}, o' + l ≤ p.pkLen → (o' + l ≤ o ∨ o + n ≤ o') →
      keepB kgR (kgW p) [((.x25, o), n)] (.x25, o') l = true :=
    fun h => keepB_one_same (inB_of_x25 h) hi
  have b27 : ∀ {o' l : Nat}, o' + l ≤ p.skLen → keepB kgR (kgW p) [((.x25, o), n)] (.x27, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (inB_of_x27 h) hi
  refine ⟨kcChk_one hF (.inl rfl) hi, fun e h1' he' => by
      obtain ⟨q, _, hq2, e⟩ := wP_at he h1' he'
      rw [e]
      exact bx (by rw [hs]; simp only [oP]; omega_using [hq2, hkl]), fun i hi' => bx ?_, fun j hj => bx ?_, b26 ?_ ?_,
    b27 ?_, b27 ?_, fun r hr' => b27 ?_, fun i hi' => ⟨b26 ?_ ?_, b27 ?_⟩, fun k hk' => bx ?_, b26 ?_ (.inl ?_), fun _ => bx ?_⟩
  all_goals try simp only [oP, oT0, oSA4, oTr, oR4]
  · rw [hs]; omega_using [hi']
  · rw [hs]; omega_using [hj]
  · omega_using [hpk]
  · omega_using [h1]
  · omega_using [hsk]
  · omega_using [hsk]
  · rcases hF.eta with ⟨_, hlen⟩ | ⟨_, hlen⟩ <;> simp only [hlen] at hsk ⊢ <;> omega_using [hr', hsk]
  · omega_using [h1, h2, hi']
  · omega_using [h1, hi']
  · omega_using [h1, h2, hsk, hpk, hi']
  · rw [hs]; omega_using [hk']
  · omega_using [hnr, hpk]
  · omega_using [h1]
  · rw [hs]; omega_using [hkl]

/-- A write to `sk` after `ρ` and `K`, outside the secrets and the rows so far. -/
theorem KRChk.x27 {p : Params} (hF : PFacts p) (he : c.e ≤ p.ℓ * c.r + 14) {nr : Nat} (hnr : nr ≤ p.k) {o n : Nat}
    (h0 : 64 ≤ o) (hp : o + n ≤ 128 ∨ 128 + lenS p * (p.ℓ + p.k) ≤ o) (hr : o + n ≤ oT0 p ∨ oT0 p + 416 * nr ≤ o)
    (h2 : o + n ≤ p.skLen) : KRChk p c nr [((.x27, o), n)] := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hi := inB_of_x27 h2
  have hs := hF.scr
  have hsk := hF.sk
  have hpk := hF.pk
  have bx : ∀ {o' l : Nat}, o' + l ≤ kgLen p → keepB kgR (kgW p) [((.x27, o), n)] (.x26, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (inB_of_x26 h) hi
  have b26 : ∀ {o' l : Nat}, o' + l ≤ p.pkLen → keepB kgR (kgW p) [((.x27, o), n)] (.x25, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (inB_of_x25 h) hi
  have b27 : ∀ {o' l : Nat}, o' + l ≤ p.skLen → (o' + l ≤ o ∨ o + n ≤ o') →
      keepB kgR (kgW p) [((.x27, o), n)] (.x27, o') l = true :=
    fun h => keepB_one_same (inB_of_x27 h) hi
  refine ⟨kcChk_one hF (.inr rfl) hi, fun e h1' he' => by
      obtain ⟨q, _, hq2, e⟩ := wP_at he h1' he'
      rw [e]
      exact bx (by rw [hs]; simp only [oP]; omega_using [hq2, hkl]), fun i hi' => bx ?_, fun j hj => bx ?_, b26 ?_,
    b27 ?_ ?_, b27 ?_ ?_, fun r hr' => b27 ?_ ?_, fun i hi' => ⟨b26 ?_, b27 ?_ ?_⟩, fun k hk' => bx ?_, b26 ?_, fun _ => bx ?_⟩
  all_goals try simp only [oP, oSA4, oTr, oR4]
  · rw [hs]; omega_using [hi']
  · rw [hs]; omega_using [hj]
  · omega_using [hpk]
  · omega_using [hk, hsk]
  · omega_using [h0]
  · omega_using [hk, hsk]
  · omega_using [h0]
  · rcases hF.eta with ⟨_, hlen⟩ | ⟨_, hlen⟩ <;> simp only [oT0, hlen] at hsk ⊢ <;> omega_using [hr', hsk]
  · rcases hF.eta with ⟨_, hlen⟩ | ⟨_, hlen⟩ <;> simp only [hlen] at hp ⊢ <;> omega_using [hr', hp]
  · omega_using [hnr, hpk, hi']
  · simp only [oT0] at hsk hr ⊢; omega_using [hnr, hsk, hi']
  · simp only [oT0] at hr ⊢; omega_using [hr, hi']
  · rw [hs]; omega_using [hk']
  · omega_using [hnr, hpk]
  · rw [hs]; omega_using [hkl]

theorem MatrixPrefixes.keep {p : Params} {S : Nat} {σ s t : State} {n : Nat}
    (L : Lay S kgR (kgW p) s) (h : MatrixPrefixes p σ n s)
    {ws : List (Ptr × Nat)} (hp : PPostB S s t ws)
    (hc : ∀ k < n, keepB kgR (kgW p) ws (sc (oSA4 + 34 * k)) 32 = true) : MatrixPrefixes p σ n t := by
  intro k hk
  rw [L.keepBytes hp (hc k hk)]
  exact h k hk

theorem KR.keepR {p : Params} (hF : PFacts p) {S' : Nat} {σ : State} (hp : kgPre p S' σ) {A : Nat → Poly}
    {S : Nat → IPoly} {R : BitVec 64} {nj nr : Nat} {s s' : State} (h : KR p c σ A S R nj nr s)
    {ws : List (Ptr × Nat)} (hP : PPostB S' s s' ws) {R' : BitVec 64} (h24 : s'.gpr .x24 = R')
    (hG : Good p σ c.e (p.ℓ + p.k) A S R') (hc : KRChk p c nr ws) :
    KR p c σ A S R' nj nr s' := by
  have L := h.kc.lay hF hp
  refine ⟨h.kc.step hF hp hP hc.kc, h24, h.he, h.hw, hG, h.small,
    fun e h1 he => L.keepPoly hP (hc.aS e h1 he) (h.aS e h1 he), fun i hi => L.keepPoly hP (hc.s2 i hi) (h.s2 i hi),
    fun j hj => ?_, by rw [L.keepBytes hP hc.pk0]; exact h.pk0,
    by rw [L.keepBytes hP hc.sk0]; exact h.sk0, by rw [L.keepBytes hP hc.sk1]; exact h.sk1,
    fun r hr => by rw [L.keepBytes hP (hc.packs r hr)]; exact h.packs r hr,
    fun i hi => ⟨by rw [L.keepBytes hP (hc.rows i hi).1]; exact (h.rows i hi).1,
      by rw [L.keepBytes hP (hc.rows i hi).2]; exact (h.rows i hi).2⟩, h.sa.keep L hP hc.sa, fun d hd => ?_⟩
  · have hv := h.s1 j hj
    by_cases hjn : j < nj
    · simp only [ite_eq_left hjn] at hv ⊢
      exact Sign.keepLazyPoly L hP (hc.s1 j hj) hv
    · simp only [ite_eq_right hjn] at hv ⊢
      exact L.keepPoly hP (hc.s1 j hj) hv
  · obtain ⟨hl, hR⟩ := h.hs d hd
    refine ⟨hl, ?_⟩
    rw [← Proof.MlKem.bytesAt_take _ _ hl, L.keepBytes hP hc.pks, Proof.MlKem.bytesAt_take _ _ hl, ← hR]
    have hz := hc.st (by rw [hd]; exact Option.some_ne_none _)
    rw [hP.pa (L.keepBs hz)]
    exact Proof.Sha3.AArch64.Instances.stateAt_frame hP.frame (L.fdisj hz)

theorem KR.keep {p : Params} (hF : PFacts p) {S' : Nat} {σ : State} (hp : kgPre p S' σ) {A : Nat → Poly}
    {S : Nat → IPoly} {R : BitVec 64} {nj nr : Nat} {s s' : State} (h : KR p c σ A S R nj nr s)
    {ws : List (Ptr × Nat)} (hP : PPostB S' s s' ws) (h24 : s'.gpr .x24 = s.gpr .x24) (hc : KRChk p c nr ws) :
    KR p c σ A S R nj nr s' :=
  h.keepR hF hp hP (h24.trans h.x24) h.good hc

/-- `KR` without the state of the hash. -/
theorem KR.drop {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {nj nr : Nat} {s : State}
    (h : KR p c σ A S R nj nr s) : KR p ⟨c.e, c.r, none⟩ σ A S R nj nr s :=
  ⟨h.kc, h.x24, h.he, h.hw, h.good, h.small, h.aS, h.s2, h.s1, h.pk0, h.sk0, h.sk1, h.packs, h.rows, h.sa, fun _ h => nomatch h⟩

/-- `KR` with the state of the hash. -/
theorem KR.withH {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {nj nr : Nat} {s : State}
    {e r : Nat} (h : KR p ⟨e, r, none⟩ σ A S R nj nr s) {d : Nat} (hd : 136 * d ≤ 32 + 320 * nr)
    (hR : stateAt s.mem (pa s (sc (oTr p))) = absorb 136 (bytesAt s.mem (pa s (.x25, 0)) (136 * d))) :
    KR p ⟨e, r, some d⟩ σ A S R nj nr s :=
  ⟨h.kc, h.x24, h.he, h.hw, h.good, h.small, h.aS, h.s2, h.s1, h.pk0, h.sk0, h.sk1, h.packs, h.rows, h.sa,
    fun _ hd' => by cases hd'; exact ⟨hd, hR⟩⟩

/-! ## `ρ` and `K` to the keys -/

/-- What holds so far, for some `A`, `S` and `R`. -/
abbrev KRx (p : Params) (c : Cur) (nj nr : Nat) (σ s : State) : Prop := ∃ A S R, KR p c σ A S R nj nr s

theorem b27 (o n : Nat) : ∀ w ∈ [(((.x27, o) : Ptr), n)], w.1.1 ∈ keptRegs := fun w hw => by
  rw [List.mem_singleton] at hw; subst hw; show Reg.x27 ∈ keptRegs; decide

theorem copies_ok {p : Params} (hF : PFacts p) {S' : Nat} {σ : State} (hp : kgPre p S' σ) {s : State}
    (h : KSamp p σ (p.ℓ + p.k) s) (hr : MatrixPrefixes p σ 3 s) :
    WP isa (.block copies) s (KRx p ⟨0, 0, none⟩ 0 0 σ) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  have L := h.k1.kc.lay hF hp
  unfold copies
  rw [WP.block_append_iff, WP.block_append_iff]
  have hlen : lenS p = 96 ∨ lenS p = 128 := hF.eta.imp And.right And.right
  refine WP.mono (copyP_ok L (dst := (.x25, 0)) (src := sc oHX) (by unfold copyPChk; layd))
    fun s₁ ⟨hP₁, k₁, hb₁⟩ => ?_
  have L₁ := L.post hP₁
  refine WP.mono (copyP_ok L₁ (dst := (.x27, 0)) (src := sc oHX) (by unfold copyPChk; layd))
    fun s₂ ⟨hP₂, k₂, hb₂⟩ => ?_
  have L₂ := L₁.post hP₂
  refine WP.mono (copyP_ok L₂ (dst := (.x27, 32)) (src := sc (oHX + 96))
    (by unfold copyPChk; layd)) fun s₃ ⟨hP₃, k₃, hb₃⟩ => ?_
  have hP := PPostB.app (PPostB.app hP₁ hP₂ (b27 _ _)) hP₃ (b27 _ _)
  have h24 : s₃.gpr .x24 = s.gpr .x24 := by rw [k₃.get .x24, k₂.get .x24, k₁.get .x24]
  obtain ⟨A, S, hS, hG⟩ := h.ex
  have hc : kcChk p ([((.x25, 0), 32)] ++ [((.x27, 0), 32)] ++ [((.x27, 32), 32)]) = true ∧
      (∀ k < 3, keepB kgR (kgW p) ([((.x25, 0), 32)] ++ [((.x27, 0), 32)] ++ [((.x27, 32), 32)])
        (sc (oSA4 + 34 * k)) 32 = true) ∧
      (∀ r < p.ℓ + p.k, keepB kgR (kgW p) ([((.x25, 0), 32)] ++ [((.x27, 0), 32)] ++ [((.x27, 32), 32)])
        (sP r) 1024 = true) ∧
      (∀ r < p.ℓ + p.k, keepB kgR (kgW p) ([((.x25, 0), 32)] ++ [((.x27, 0), 32)] ++ [((.x27, 32), 32)])
        (.x27, 128 + lenS p * r) (lenS p) = true) :=
    ⟨by unfold kcChk; layd, fun _ _ => by layd,
      fun _ _ => by layd, fun _ _ => by layd⟩
  have hHX₁ : bytesAt s₁.mem (pa s₁ (sc oHX)) 128 = hxOf p σ := by
    rw [L.keepBytes hP₁ (by layd)]; exact h.k1.hx
  have hHX₂ : bytesAt s₂.mem (pa s₂ (sc oHX)) 128 = hxOf p σ := by
    rw [L₁.keepBytes hP₂ (by layd)]; exact hHX₁
  have e1 : bytesAt s.mem (pa s (sc oHX)) 32 = rhoOf p σ := by
    rw [rho_eq, ← h.k1.hx, Proof.MlKem.bytesAt_take _ _ (show 32 ≤ 128 by decide)]
  have e1' : bytesAt s₁.mem (pa s₁ (sc oHX)) 32 = rhoOf p σ := by
    rw [rho_eq, ← hHX₁, Proof.MlKem.bytesAt_take _ _ (show 32 ≤ 128 by decide)]
  have e2 : bytesAt s₂.mem (pa s₂ (sc (oHX + 96))) 32 = kOf p σ := by
    rw [kOf_eq, ← hHX₂, Proof.MlKem.bytesAt_slice _ _ (show 96 + 32 ≤ 128 by decide), sc_add]
  refine ⟨A, S, s.gpr .x24, ⟨h.k1.kc.step hF hp hP hc.1, h24, Nat.zero_le _, ⟨Nat.le_refl _, Nat.zero_le _⟩, hG, fun r hr => (hS r hr).2.1,
    fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun i hi => L.keepPoly hP (hc.2.2.1 _ (by omega_using [hi])) (hS (p.ℓ + i) (by omega_using [hi])).1,
    fun j hj => by rw [ifn (Nat.not_lt_zero j)]; exact L.keepPoly hP (hc.2.2.1 j (by omega_using [hj])) (hS j (by omega_using [hj])).1,
    ?_, ?_, ?_, fun r hr => (L.keepBytes hP (hc.2.2.2 r hr)).trans (hS r hr).2.2, fun _ h => absurd h (Nat.not_lt_zero _),
    hr.keep L hP hc.2.1, fun _ h => nomatch h⟩⟩
  · rw [L₂.keepBytes hP₃ (by layd), L₁.keepBytes hP₂ (by layd),
      hP₁.pa (show Reg.x25 ∈ keptRegs by decide), hb₁, e1]
  · rw [L₂.keepBytes hP₃ (by layd), hP₂.pa (show Reg.x27 ∈ keptRegs by decide), hb₂, e1']
  · rw [hP₃.pa (show Reg.x27 ∈ keptRegs by decide), hb₃, e2]

theorem copies_piece {p : Params} (hF : PFacts p) {S : Nat} :
    Piece p S (fun σ s => KSamp p σ (p.ℓ + p.k) s ∧ MatrixPrefixes p σ 3 s) (KRx p ⟨0, 0, none⟩ 0 0) (.block copies) :=
  ⟨fun _ _ hp h => copies_ok hF hp h.1 h.2,
    rel_of (Q := Two p S) (taintRel [.x25, .x26, .x27] (fun x y h => h.bases) (by taint_decide))
      fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.1.k1.kc h₂.1.k1.kc⟩

end VG.Proof.MlDsa.AArch64.KeyGen

end

/-!
# ML-DSA key generation on AArch64: the rows of `t`

Row `i` of `t`: the layout checks of the call that adds `s₂[i]` to it and
writes its encodings to `pk` and `sk` (`pack_chk`, `chk_pack`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt nttInv add multiplyNTT bitPack simpleBitPack power2Round ofInt)
open VG.Proof.MlDsa (polyAt natPolyAt coeffAt Reduced PolyIs NatPolyIs)
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K ifp ifn)
open VG.Spec.Sha3 (bytesAt)

theorem idx_e {p : Params} {e i j : Nat} (hi : p.ℓ * (i + 1) ≤ e) (hj : j < p.ℓ) : p.ℓ * i + j < e := by
  rw [Nat.mul_succ] at hi; omega_using [hi, hj]

theorem idx_lt {p : Params} {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) : p.ℓ * i + j < p.k * p.ℓ :=
  idx_e (Nat.mul_comm p.k p.ℓ ▸ Nat.mul_le_mul_left p.ℓ hi) hj

/-- The entries of a row are all there are to it. -/
theorem tK_congr {p : Params} {A A' : Nat → Poly} {S : Nat → IPoly} {i : Nat} (h : ∀ j < p.ℓ, A (p.ℓ * i + j) = A' (p.ℓ * i + j)) :
    tK p A S i = tK p A' S i := by
  have e : dotK p A S i p.ℓ = dotK p A' S i p.ℓ := by
    unfold dotK
    refine congrArg (List.foldl add Spec.MlDsa.zero) (List.map_congr_left fun j hj => ?_)
    rw [h j (List.mem_range.mp hj)]
  unfold tK
  rw [e]

/-- The `t` so far. -/
abbrev tIs (p : Params) (g : (Nat → Poly) → (Nat → IPoly) → Poly) (A : Nat → Poly) (S : Nat → IPoly) (s : State) :
    Prop := PolyIs s.mem (pa s (tP p)) (g A S)

/-! ## The check of the call -/

section
variable {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k)
include hF hi

theorem pack_chk : Optimized.RowPack.callChk kgR (kgW p) (tP p) (sP (p.ℓ + i)) (.x25, 32 + 320 * i)
    (.x27, oT0 p + 416 * i) = true := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  have hlen : lenS p = 96 ∨ lenS p = 128 := hF.eta.imp And.right And.right
  unfold Optimized.RowPack.callChk; layd

end

/-! ## The checks of the writes of a row -/

theorem chk_pack {p : Params} (hF : PFacts p) {c : Cur} (he : c.e ≤ p.ℓ * c.r + 14) {i : Nat} (hi : i < p.k) :
    KRChk p c i [((.x25, 32 + 320 * i), 320), ((.x27, oT0 p + 416 * i), 416)] := by
  have := hF.k; have := hF.l
  exact (KRChk.x25 hF he (Nat.le_of_lt hi) (Nat.le_refl _) (by rw [hF.pk]; omega_using [hi])).append (ws₁ := [_])
    (KRChk.x27 hF he (Nat.le_of_lt hi) (by simp only [oT0]; omega_using []) (.inr (by simp only [oT0]; omega_using []))
      (.inr (Nat.le_refl _)) (by rw [hF.sk]; omega_using [hi]))

end VG.Proof.MlDsa.AArch64.KeyGen
