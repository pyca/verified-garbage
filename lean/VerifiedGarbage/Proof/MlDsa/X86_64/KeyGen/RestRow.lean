module

import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.Arith.Representation
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Mask
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Samp8
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Samp
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlKem.X86_64.Lit
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragC
meta import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
meta import VerifiedGarbage.Proof.MlKem.Kpke16Contract
meta import VerifiedGarbage.Proof.MlKem.KpkeMulContract

/-! ### `MlDsa.X86_64.KeyGen.RestPack`, which this module and modules that import it used -/

section

/-! ### `MlDsa.X86_64.KeyGen.RestBase`, which only this module used -/

section

/-!
# ML-DSA key generation on x86-64: after the samplers

Once the samplers are done, with `Â` and `s₁ ‖ s₂` in memory as `A` and `S`
and `r15` as `R` (`Good`), the rest of the function computes the keys from
them, whatever they are (`KR`): after the copies of `ρ` and `K`
(`copies_piece`), the first `np` entries of `s₁ ‖ s₂` packed to `sk`, the
first `nj` of `s₁` in the NTT domain, and the first `nr` rows of `t` packed to
`pk` and `sk`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc copy seqR)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack simpleBitPack)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (t1K t0K)
open VG.Spec.Sha3 (bytesAt)

/-- What the rest of the function has yet to do beside the rows: `e` is the number of entries of `Â` sampled, and
`h` the number of blocks of `pk` absorbed, once the hash has started. -/
structure Cur where
  e : Nat
  h : Option Nat

variable {c : Cur} {mont : Bool}

/-- The form of `s₁[j]` once the first `nj` are transformed. -/
def s1Form (mont : Bool) (nj j : Nat) : Proof.MlDsa.Arith.Representation.Form :=
  if j < nj then Proof.MlDsa.Arith.Representation.hat mont else .canonical

theorem s1Form_lt {mont : Bool} {nj j : Nat} (h : j < nj) : s1Form mont nj j = Proof.MlDsa.Arith.Representation.hat mont :=
  ite_eq_left h

theorem s1Form_ge {mont : Bool} {nj j : Nat} (h : ¬ j < nj) : s1Form mont nj j = .canonical := ite_eq_right h

/-- After the samplers: the keys from `A`, `S` and `R`, so far. -/
structure KR (mont : Bool) (p : Params) (c : Cur) (σ : State) (A : Nat → Poly) (S : Nat → IPoly) (R : BitVec 64) (np nj nr : Nat)
    (s : State) : Prop where
  kc : KC p σ s
  r15 : s.gpr .r15 = R
  he : c.e ≤ p.k * p.ℓ
  good : Good p σ c.e (p.ℓ + p.k) A S R
  small : ∀ r < p.ℓ + p.k, Small p.η (S r)
  aS : ∀ e < c.e, PolyIs s.mem (pa s (aP e)) (A e)
  s2 : ∀ i < p.k, PolyIs s.mem (pa s (sP p (p.ℓ + i))) (toRq (S (p.ℓ + i)))
  s1 : ∀ j < p.ℓ, (s1Form mont nj j).Is s.mem (pa s (sP p j)) (if j < nj then ntt (toRq (S j)) else toRq (S j))
  pk0 : bytesAt s.mem (pa s (.r12, 0)) 32 = rhoOf p σ
  sk0 : bytesAt s.mem (pa s (.r13, 0)) 32 = rhoOf p σ
  sk1 : bytesAt s.mem (pa s (.r13, 32)) 32 = kOf p σ
  packs : ∀ r < np, bytesAt s.mem (pa s (.r13, 128 + lenS p * r)) (lenS p) = bitPack (S r) p.η p.η
  rows : ∀ i < nr, bytesAt s.mem (pa s (.r12, 32 + 320 * i)) 320 = simpleBitPack (t1K p A S i) 1023 ∧
    bytesAt s.mem (pa s (.r13, oT0 p + 416 * i)) 416 = bitPack (t0K p A S i) 4095 4096
  sa : ∀ k < 8, bytesAt s.mem (pa s (sc (oSA8 + 34 * k))) 32 = rhoOf p σ
  hs : ∀ d, c.h = some d → 136 * d ≤ 32 + 320 * nr ∧
    Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (.r12, 0)) (136 * d))

/-- A piece that writes `ws` keeps what `KR` says. -/
structure KRChk (p : Params) (c : Cur) (np nj nr : Nat) (ws : List (Ptr × Nat)) : Prop where
  kc : kcChk p ws = true
  aS : ∀ e < c.e, keepB (kgB p) ws (aP e) 1024 = true
  s2 : ∀ i < p.k, keepB (kgB p) ws (sP p (p.ℓ + i)) 1024 = true
  s1 : ∀ j < p.ℓ, keepB (kgB p) ws (sP p j) 1024 = true
  pk0 : keepB (kgB p) ws (.r12, 0) 32 = true
  sk0 : keepB (kgB p) ws (.r13, 0) 32 = true
  sk1 : keepB (kgB p) ws (.r13, 32) 32 = true
  packs : ∀ r < np, keepB (kgB p) ws (.r13, 128 + lenS p * r) (lenS p) = true
  rows : ∀ i < nr, keepB (kgB p) ws (.r12, 32 + 320 * i) 320 = true ∧ keepB (kgB p) ws (.r13, oT0 p + 416 * i) 416 = true
  sa : ∀ k < 8, keepB (kgB p) ws (sc (oSA8 + 34 * k)) 32 = true
  pks : keepB (kgB p) ws (.r12, 0) (32 + 320 * nr) = true
  st : c.h ≠ none → keepB (kgB p) ws (sc 0) 200 = true

/-- The checks of two pieces of writes, for both. -/
theorem KRChk.append {p : Params} {np nj nr : Nat} {ws₁ ws₂ : List (Ptr × Nat)} (h₁ : KRChk p c np nj nr ws₁)
    (h₂ : KRChk p c np nj nr ws₂) : KRChk p c np nj nr (ws₁ ++ ws₂) :=
  ⟨kcChk_append h₁.kc h₂.kc, fun e he => keepB_append (h₁.aS e he) (h₂.aS e he),
    fun i hi => keepB_append (h₁.s2 i hi) (h₂.s2 i hi), fun j hj => keepB_append (h₁.s1 j hj) (h₂.s1 j hj),
    keepB_append h₁.pk0 h₂.pk0, keepB_append h₁.sk0 h₂.sk0, keepB_append h₁.sk1 h₂.sk1,
    fun r hr => keepB_append (h₁.packs r hr) (h₂.packs r hr),
    fun i hi => ⟨keepB_append (h₁.rows i hi).1 (h₂.rows i hi).1, keepB_append (h₁.rows i hi).2 (h₂.rows i hi).2⟩,
    fun k hk => keepB_append (h₁.sa k hk) (h₂.sa k hk), keepB_append h₁.pks h₂.pks,
    fun hc => keepB_append (h₁.st hc) (h₂.st hc)⟩

/-! The checks of a write to one region, proved once for any region: each check
is about the write and one region, apart from it or in another buffer. -/

/-- A write keeps a region of another register, both in the layout, the write's register written. -/
theorem keepB_one_diff {bs : List (Reg × Nat)} {r r' : Reg} {o n o' l : Nat} (hb : r' ∈ bases) (hne : r' ≠ r)
    (hw : r ∈ wRegs) (hq : inB bs (r', o') l = true) (hi : inB bs (r, o) n = true) :
    keepB bs [((r, o), n)] (r', o') l = true := by
  simp only [keepB, List.all_cons, List.all_nil, sepB_diff bs hne (Or.inr hw), hq, hi, decide_eq_true hb,
    Bool.and_self]

/-- A write keeps a region of its register apart from it, both in the layout. -/
theorem keepB_one_same {bs : List (Reg × Nat)} {r : Reg} {o n o' l : Nat} (hb : r ∈ bases)
    (hq : inB bs (r, o') l = true) (hi : inB bs (r, o) n = true) (h : o' + l ≤ o ∨ o + n ≤ o') :
    keepB bs [((r, o), n)] (r, o') l = true := by
  simp only [keepB, List.all_cons, List.all_nil, sepB_same, hq, hi, decide_eq_true hb, Bool.and_true,
    Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  exact h

/-- A write to `pk` or `sk` keeps what `KC` says. -/
theorem kcChk_one {p : Params} {r : Reg} {o n : Nat} (hr : r = .r12 ∨ r = .r13)
    (hi : inB (kgB p) (r, o) n = true) : kcChk p [((r, o), n)] = true := by
  have hw : r ∈ wRegs := by rcases hr with rfl | rfl <;> decide
  have hs : 840 + 48 ≤ scrLen p := by simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_using []
  simp only [kcChk, topChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.all_cons, List.all_nil,
    Bool.and_true]
  exact ⟨fun k hk => keepB_one_diff (by decide) (by rcases hr with rfl | rfl <;> decide) hw
    (by rw [inB_rbx]; exact decide_eq_true (by simp only [VG.Impl.MlKem.X86_64.oSV]; omega_using [hs, hk])) hi, hi⟩

/-- A write to `scratch` outside the saved registers, the seeds, the polynomials so far and, once the hash has
started, its state. -/
theorem KRChk.rbxS {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k) {o n : Nat}
    (h1 : o + n ≤ VG.Impl.MlKem.X86_64.oSV ∨ VG.Impl.MlKem.X86_64.oSV + 48 ≤ o)
    (h2 : o + n ≤ oP 0 ∨ oP (p.k * p.ℓ + p.ℓ + p.k) ≤ o ∨ oP c.e ≤ o ∧ o + n ≤ oP (p.k * p.ℓ)) (h3 : o + n ≤ scrLen p)
    (h4 : ∀ k < 8, oSA8 + 34 * k + 32 ≤ o ∨ o + n ≤ oSA8 + 34 * k) (h5 : c.h = none ∨ 200 ≤ o) :
    KRChk p c np nj nr [((.rbx, o), n)] := by
  have hk := hF.k; have hl := hF.l
  have hi : inB (kgB p) (.rbx, o) n = true := by rw [inB_rbx]; exact decide_eq_true h3
  have hs : scrLen p = 1024 * (p.k * p.ℓ + p.k + p.ℓ + 18) := by
    simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_using []
  have hsk := hF.sk
  have hpk := hF.pk
  simp only [VG.Impl.MlKem.X86_64.oSV] at h1
  simp only [oP] at h2
  simp only [oT0] at hsk
  have bx : ∀ {o' l : Nat}, o' + l ≤ scrLen p → (o' + l ≤ o ∨ o + n ≤ o') →
      keepB (kgB p) [((.rbx, o), n)] (.rbx, o') l = true :=
    fun h => keepB_one_same (by decide) (by rw [inB_rbx]; exact decide_eq_true h) hi
  have b12 : ∀ {o' l : Nat}, o' + l ≤ p.pkLen → keepB (kgB p) [((.rbx, o), n)] (.r12, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (by rw [inB_r12]; exact decide_eq_true h) hi
  have b13 : ∀ {o' l : Nat}, o' + l ≤ p.skLen → keepB (kgB p) [((.rbx, o), n)] (.r13, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (by rw [inB_r13]; exact decide_eq_true h) hi
  have kc : kcChk p [((.rbx, o), n)] = true := by
    simp only [kcChk, topChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.all_cons, List.all_nil,
      Bool.and_true]
    exact ⟨fun k hk' => bx (by rw [hs]; simp only [VG.Impl.MlKem.X86_64.oSV]; omega_using [hk'])
      (by simp only [VG.Impl.MlKem.X86_64.oSV]; omega_using [h1, hk']), hi⟩
  simp only [oSA8] at h4
  refine ⟨kc, fun e he' => bx ?_ ?_, fun i hi' => bx ?_ ?_, fun j hj => bx ?_ ?_, b12 ?_, b13 ?_, b13 ?_,
    fun r hr' => b13 ?_, fun i hi' => ⟨b12 ?_, b13 ?_⟩, fun k hk' => bx ?_ ?_, b12 ?_,
    fun hc => bx ?_ (.inl (by have := h5.resolve_left hc; omega_using [this]))⟩
  all_goals try simp only [oP, oT0, oSA8]
  · rw [hs]; omega_using [he, he']
  · omega_using [h2, he, he']
  · rw [hs]; omega_using [hi']
  · omega_using [h2, hi']
  · rw [hs]; omega_using [hj]
  · omega_using [h2, hj]
  · omega_using [hpk]
  · omega_using [hsk]
  · omega_using [hsk]
  · rcases hF.eta with ⟨_, hlen⟩ | ⟨_, hlen⟩ <;> simp only [hlen] at hsk ⊢ <;> omega_using [hnp, hr', hsk]
  · omega_using [hnr, hpk, hi']
  · omega_using [hnr, hsk, hi']
  · rw [hs]; omega_using [hk']
  · exact h4 _ hk'
  · omega_using [hnr, hpk]
  · rw [hs]; omega_using []

/-- `KRChk.rbxS`, outside the seeds and their indices. -/
theorem KRChk.rbx {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k) {o n : Nat}
    (h1 : o + n ≤ VG.Impl.MlKem.X86_64.oSV ∨ VG.Impl.MlKem.X86_64.oSV + 48 ≤ o)
    (h2 : o + n ≤ oP 0 ∨ oP (p.k * p.ℓ + p.ℓ + p.k) ≤ o ∨ oP c.e ≤ o ∧ o + n ≤ oP (p.k * p.ℓ)) (h3 : o + n ≤ scrLen p)
    (h4 : o + n ≤ oSA8 ∨ oSA8 + 272 ≤ o) (h5 : c.h = none ∨ 200 ≤ o) :
    KRChk p c np nj nr [((.rbx, o), n)] :=
  KRChk.rbxS hF he hnp hnr h1 h2 h3 (fun k hk => by omega_using [h4, hk]) h5

/-- A write to `pk` after the rows so far. -/
theorem KRChk.r12 {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k) {o n : Nat}
    (h1 : 32 + 320 * nr ≤ o) (h2 : o + n ≤ p.pkLen) : KRChk p c np nj nr [((.r12, o), n)] := by
  have hk := hF.k; have hl := hF.l
  have hi : inB (kgB p) (.r12, o) n = true := by rw [inB_r12]; exact decide_eq_true h2
  have hs : scrLen p = 1024 * (p.k * p.ℓ + p.k + p.ℓ + 18) := by
    simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_using []
  have hsk := hF.sk
  have hpk := hF.pk
  simp only [oT0] at hsk
  have bx : ∀ {o' l : Nat}, o' + l ≤ scrLen p → keepB (kgB p) [((.r12, o), n)] (.rbx, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (by rw [inB_rbx]; exact decide_eq_true h) hi
  have b12 : ∀ {o' l : Nat}, o' + l ≤ p.pkLen → (o' + l ≤ o ∨ o + n ≤ o') →
      keepB (kgB p) [((.r12, o), n)] (.r12, o') l = true :=
    fun h => keepB_one_same (by decide) (by rw [inB_r12]; exact decide_eq_true h) hi
  have b13 : ∀ {o' l : Nat}, o' + l ≤ p.skLen → keepB (kgB p) [((.r12, o), n)] (.r13, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (by rw [inB_r13]; exact decide_eq_true h) hi
  refine ⟨kcChk_one (.inl rfl) hi, fun e he' => bx ?_, fun i hi' => bx ?_, fun j hj => bx ?_, b12 ?_ ?_, b13 ?_,
    b13 ?_, fun r hr' => b13 ?_, fun i hi' => ⟨b12 ?_ ?_, b13 ?_⟩, fun k hk' => bx ?_, b12 ?_ (.inl ?_), fun _ => bx ?_⟩
  all_goals try simp only [oP, oT0, oSA8]
  · rw [hs]; omega_using [he, he']
  · rw [hs]; omega_using [hi']
  · rw [hs]; omega_using [hj]
  · omega_using [hpk]
  · omega_using [h1]
  · omega_using [hsk]
  · omega_using [hsk]
  · rcases hF.eta with ⟨_, hlen⟩ | ⟨_, hlen⟩ <;> simp only [hlen] at hsk ⊢ <;> omega_using [hnp, hr', hsk]
  · omega_using [h1, h2, hi']
  · omega_using [h1, hi']
  · omega_using [h1, h2, hsk, hpk, hi']
  · rw [hs]; omega_using [hk']
  · omega_using [hnr, hpk]
  · omega_using [h1]
  · rw [hs]; omega_using []

/-- A write to `sk` after `ρ` and `K`, outside the entries packed and the rows so far. -/
theorem KRChk.r13 {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k) {o n : Nat}
    (h0 : 64 ≤ o) (hp : o + n ≤ 128 ∨ 128 + lenS p * np ≤ o) (hr : o + n ≤ oT0 p ∨ oT0 p + 416 * nr ≤ o)
    (h2 : o + n ≤ p.skLen) : KRChk p c np nj nr [((.r13, o), n)] := by
  have hk := hF.k; have hl := hF.l
  have hi : inB (kgB p) (.r13, o) n = true := by rw [inB_r13]; exact decide_eq_true h2
  have hs : scrLen p = 1024 * (p.k * p.ℓ + p.k + p.ℓ + 18) := by
    simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_using []
  have hsk := hF.sk
  have hpk := hF.pk
  have bx : ∀ {o' l : Nat}, o' + l ≤ scrLen p → keepB (kgB p) [((.r13, o), n)] (.rbx, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (by rw [inB_rbx]; exact decide_eq_true h) hi
  have b12 : ∀ {o' l : Nat}, o' + l ≤ p.pkLen → keepB (kgB p) [((.r13, o), n)] (.r12, o') l = true :=
    fun h => keepB_one_diff (by decide) (by decide) (by decide) (by rw [inB_r12]; exact decide_eq_true h) hi
  have b13 : ∀ {o' l : Nat}, o' + l ≤ p.skLen → (o' + l ≤ o ∨ o + n ≤ o') →
      keepB (kgB p) [((.r13, o), n)] (.r13, o') l = true :=
    fun h => keepB_one_same (by decide) (by rw [inB_r13]; exact decide_eq_true h) hi
  refine ⟨kcChk_one (.inr rfl) hi, fun e he' => bx ?_, fun i hi' => bx ?_, fun j hj => bx ?_, b12 ?_,
    b13 ?_ ?_, b13 ?_ ?_, fun r hr' => b13 ?_ ?_, fun i hi' => ⟨b12 ?_, b13 ?_ ?_⟩, fun k hk' => bx ?_, b12 ?_, fun _ => bx ?_⟩
  all_goals try simp only [oP, oSA8]
  · rw [hs]; omega_using [he, he']
  · rw [hs]; omega_using [hi']
  · rw [hs]; omega_using [hj]
  · omega_using [hpk]
  · omega_using [hk, hsk]
  · omega_using [h0]
  · omega_using [hk, hsk]
  · omega_using [h0]
  · rcases hF.eta with ⟨_, hlen⟩ | ⟨_, hlen⟩ <;> simp only [oT0, hlen] at hsk ⊢ <;> omega_using [hnp, hr', hsk]
  · rcases hF.eta with ⟨_, hlen⟩ | ⟨_, hlen⟩ <;> simp only [hlen] at hp ⊢ <;> omega_using [hr', hp]
  · omega_using [hnr, hpk, hi']
  · simp only [oT0] at hsk hr ⊢; omega_using [hnr, hsk, hi']
  · simp only [oT0] at hr ⊢; omega_using [hr, hi']
  · rw [hs]; omega_using [hk']
  · omega_using [hnr, hpk]
  · rw [hs]; omega_using []

/-- A piece that keeps the state of the hash and the rows so far keeps what `KR` says of the hash. -/
theorem hs_keep {p : Params} {nr : Nat} {s s' : State} (L : Lay kgR (kgW p) s)
    (h : ∀ d, c.h = some d → 136 * d ≤ 32 + 320 * nr ∧
      Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (.r12, 0)) (136 * d))) {ws : List (Ptr × Nat)}
    (hP : PPostB s s' ws) (h1 : keepB (kgB p) ws (.r12, 0) (32 + 320 * nr) = true)
    (h2 : c.h ≠ none → keepB (kgB p) ws (sc 0) 200 = true) :
    ∀ d, c.h = some d → 136 * d ≤ 32 + 320 * nr ∧
      Spec.Sha3.Repr s'.mem (pa s' (sc 0)) 136 (bytesAt s'.mem (pa s' (.r12, 0)) (136 * d)) := by
  intro d hd
  obtain ⟨hl, hR⟩ := h d hd
  have hz := L.keepBytes hP (h2 (by rw [hd]; exact Option.some_ne_none _))
  have hb := L.keepBytes hP h1
  refine ⟨hl, ?_⟩
  rw [← Proof.MlKem.bytesAt_take _ _ hl, hb, Proof.MlKem.bytesAt_take _ _ hl]
  rw [hP.pa rbx_bases] at hz ⊢
  exact repr_congr hz hR

theorem KR.keepR {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {A : Nat → Poly} {S : Nat → IPoly}
    {R : BitVec 64} {np nj nr : Nat} {s s' : State} (h : KR mont p c σ A S R np nj nr s) {ws : List (Ptr × Nat)}
    (hP : PPostB s s' ws) (hx : MX s' = MX s) {R' : BitVec 64} (h15 : s'.gpr .r15 = R')
    (hG : Good p σ c.e (p.ℓ + p.k) A S R') (hc : KRChk p c np nj nr ws) :
    KR mont p c σ A S R' np nj nr s' := by
  have L := h.kc.lay hF hp
  exact ⟨h.kc.step hF hp hP hx hc.kc, h15, h.he, hG, h.small,
    fun e he => polyIs_frame' L hP (hc.aS e he) (h.aS e he), fun i hi => polyIs_frame' L hP (hc.s2 i hi) (h.s2 i hi),
    fun j hj => formIs_frame' L hP (hc.s1 j hj) (h.s1 j hj), by rw [L.keepBytes hP hc.pk0]; exact h.pk0,
    by rw [L.keepBytes hP hc.sk0]; exact h.sk0, by rw [L.keepBytes hP hc.sk1]; exact h.sk1,
    fun r hr => by rw [L.keepBytes hP (hc.packs r hr)]; exact h.packs r hr,
    fun i hi => ⟨by rw [L.keepBytes hP (hc.rows i hi).1]; exact (h.rows i hi).1,
      by rw [L.keepBytes hP (hc.rows i hi).2]; exact (h.rows i hi).2⟩,
    fun k hk => by rw [L.keepBytes hP (hc.sa k hk)]; exact h.sa k hk, hs_keep L h.hs hP hc.pks hc.st⟩

theorem KR.keep {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {A : Nat → Poly} {S : Nat → IPoly}
    {R : BitVec 64} {np nj nr : Nat} {s s' : State} (h : KR mont p c σ A S R np nj nr s) {ws : List (Ptr × Nat)}
    (hP : PPostB s s' ws) (hx : MX s' = MX s) (h15 : s'.gpr .r15 = s.gpr .r15) (hc : KRChk p c np nj nr ws) :
    KR mont p c σ A S R np nj nr s' :=
  h.keepR hF hp hP hx (h15.trans h.r15) h.good hc

/-! ## `ρ` and `K` to the keys -/

theorem r13_bases (o n : Nat) : ∀ w ∈ [(((.r13, o) : Ptr), n)], w.1.1 ∈ bases := fun w hw => by
  rw [List.mem_singleton] at hw; subst hw; show Reg.r13 ∈ bases; decide

/-- After the copies, for some `A`, `S` and `R`. -/
abbrev KR0 (mont : Bool) (p : Params) (e : Nat) (σ s : State) : Prop := ∃ A S R, KR mont p ⟨e, none⟩ σ A S R 0 0 0 s

theorem copies_ok {p : Params} (hF : PFacts p) {e : Nat} (he : e ≤ p.k * p.ℓ) {σ : State} (hp : (kgK p).pre σ) {s : State}
    (h : KSamp p σ e (p.ℓ + p.k) s) : WP isa copies s (KR0 mont p e σ) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  have L := h.k1.kc.lay hF hp
  unfold copies
  refine WP.seq (WP.mono (copy_okM L (dst := (.r12, 0)) (src := sc oHX) (n := 32) (by decide)
    (by layd)) fun s₁ ⟨⟨hP₁, hb₁⟩, hx₁⟩ => ?_)
  have L₁ := L.post hP₁.b (kgB_bases p)
  refine WP.seq (WP.mono (copy_okM L₁ (dst := (.r13, 0)) (src := sc oHX) (n := 32) (by decide)
    (by layd)) fun s₂ ⟨⟨hP₂, hb₂⟩, hx₂⟩ => ?_)
  have L₂ := L₁.post hP₂.b (kgB_bases p)
  refine WP.mono (copy_okM L₂ (dst := (.r13, 32)) (src := sc (oHX + 96)) (n := 32) (by decide)
    (by layd)) fun s₃ ⟨⟨hP₃, hb₃⟩, hx₃⟩ => ?_
  have hP := PPostB.app (PPostB.app hP₁.b hP₂.b (r13_bases _ _)) hP₃.b (r13_bases _ _)
  have hx : MX s₃ = MX s := hx₃.trans (hx₂.trans hx₁)
  have h15 : s₃.gpr .r15 = s.gpr .r15 := by
    rw [hP₃.cs .r15 (by decide), hP₂.cs .r15 (by decide), hP₁.cs .r15 (by decide)]
  obtain ⟨A, S, hA, hS, hG⟩ := h.ex
  have hc : kcChk p ([((.r12, 0), 32)] ++ [((.r13, 0), 32)] ++ [((.r13, 32), 32)]) = true ∧
      (∀ e < p.k * p.ℓ, keepB (kgB p) ([((.r12, 0), 32)] ++ [((.r13, 0), 32)] ++ [((.r13, 32), 32)]) (aP e) 1024 = true) ∧
      (∀ r < p.ℓ + p.k, keepB (kgB p) ([((.r12, 0), 32)] ++ [((.r13, 0), 32)] ++ [((.r13, 32), 32)]) (sP p r) 1024
        = true) ∧
      ∀ k < 8, keepB (kgB p) ([((.r12, 0), 32)] ++ [((.r13, 0), 32)] ++ [((.r13, 32), 32)]) (sc (oSA8 + 34 * k)) 32 = true := by
    exact ⟨by layd, fun _ _ => by layd, fun _ _ => by layd, fun _ _ => by layd⟩
  -- The bytes of `HX`, and `ρ`, `K`.
  have hHX₁ : bytesAt s₁.mem (pa s₁ (sc oHX)) 128 = hxOf p σ := by rw [L.keepBytes hP₁.b (by layd)]; exact h.k1.hx
  have hHX₂ : bytesAt s₂.mem (pa s₂ (sc oHX)) 128 = hxOf p σ := by
    rw [L₁.keepBytes hP₂.b (by layd)]; exact hHX₁
  have e1 : bytesAt s.mem (pa s (sc oHX)) 32 = rhoOf p σ := by
    rw [rho_eq, ← h.k1.hx, Proof.MlKem.bytesAt_take _ _ (show 32 ≤ 128 by decide)]
  have e1' : bytesAt s₁.mem (pa s₁ (sc oHX)) 32 = rhoOf p σ := by
    rw [rho_eq, ← hHX₁, Proof.MlKem.bytesAt_take _ _ (show 32 ≤ 128 by decide)]
  have e2 : bytesAt s₂.mem (pa s₂ (sc (oHX + 96))) 32 = kOf p σ := by
    rw [kOf_eq, ← hHX₂, Proof.MlKem.bytesAt_slice _ _ (show 96 + 32 ≤ 128 by decide), pa, pa, off_add]
  refine ⟨A, S, s.gpr .r15, ⟨h.k1.kc.step hF hp hP hx hc.1, h15, he, hG, fun r hr => (hS r hr).2,
    fun e' he' => polyIs_frame' L hP (hc.2.1 e' (Nat.lt_of_lt_of_le he' he)) (hA e' he'),
    fun i hi => polyIs_frame' L hP (hc.2.2.1 _ (by omega_using [hi])) (hS (p.ℓ + i) (by omega_using [hi])).1,
    fun j hj => by rw [s1Form_ge (Nat.not_lt_zero j), ifn (Nat.not_lt_zero j)]; exact polyIs_frame' L hP (hc.2.2.1 j (by omega_using [hj])) (hS j (by omega_using [hj])).1,
    ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun k hk => by rw [L.keepBytes hP (hc.2.2.2 k hk)]; exact h.k1.sa k hk, fun _ h => nomatch h⟩⟩
  · rw [L₂.keepBytes hP₃.b (by layd),
      L₁.keepBytes hP₂.b (by layd),
      hP₁.pa (by decide), hb₁, e1]
  · rw [L₂.keepBytes hP₃.b (by layd),
      hP₂.pa (by decide), hb₂, e1']
  · rw [hP₃.pa (by decide), hb₃, e2]

theorem copies_piece {p : Params} (hF : PFacts p) {e : Nat} (he : e ≤ p.k * p.ℓ) :
    Piece p (fun σ s => KSamp p σ e (p.ℓ + p.k) s) (KR0 mont p e) copies :=
  ⟨fun _ _ hp h => copies_ok hF he hp h,
    rel_of (Q := Two p) (taintRel [.rbx, .r12, .r13] (fun x y h r hr => h.regs r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide)) (by taint_decide))
      fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.k1.kc h₂.k1.kc⟩

end VG.Proof.MlDsa.X86_64.KeyGen

end

end

/-!
# ML-DSA key generation on x86-64: `s₁ ‖ s₂` to `sk`, and `ŝ₁`

Each entry of `s₁ ‖ s₂`, `BitPack`ed to `sk` (`packS_piece`), then `ŝ₁[j] =
NTT(s₁[j])` in place (`nttS_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs)
open VG.Spec.Sha3 (bytesAt)

variable {c : Cur} {mont : Bool}

/-! ## The coefficients of a small polynomial -/

theorem coeff_val {m : Mem} {q : Addr} {f : Poly} (h : PolyIs m q f) {i : Nat} (hi : i < 256) :
    (coeffAt m q i).toNat = (f[i]'hi).val := by
  have e := congrArg (fun g : Poly => (g[i]'hi).val) h.2
  simp only [polyAt, Vector.getElem_ofFn, Fin.val_ofNat] at e
  rw [← e, Nat.mod_eq_of_lt (h.1 i hi)]

theorem small_mem {η : Nat} {x : IPoly} (h : Small η x) {i : Nat} (hi : i < 256) :
    -(η : Int) ≤ x[i] ∧ x[i] ≤ η := h _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hi))

theorem packIn_of {m : Mem} {q : Addr} {η : Nat} (hη : η ≤ 4) {x : IPoly} (h : PolyIs m q (toRq x))
    (hs : Small η x) : PackIn m q η η := by
  refine ⟨h.1, fun i hi => ?_⟩
  have hx := small_mem hs hi
  rw [coeff_val h hi]
  simp only [toRq, Vector.getElem_map]
  rw [Proof.MlDsa.KeyGen.modPm_ofInt (by omega) (by omega)]
  exact hx

theorem small_big {η : Nat} (hη : η ≤ 4) {x : IPoly} (hs : Small η x) :
    ∀ c ∈ x.toList, -4190208 ≤ c ∧ c ≤ 4190208 := fun c hc => by
  have := hs c hc; omega_arith

theorem eta_le {p : Params} (hF : PFacts p) : p.η ≤ 4 := by rcases hF.eta with ⟨h, _⟩ | ⟨h, _⟩ <;> omega_using [h]

theorem eta_params {p : Params} (hF : PFacts p) : (p.η, p.η) ∈ Proof.MlDsa.bitPackParams := by
  rcases hF.eta with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide

theorem lenS_eq (p : Params) : lenS p = 32 * Spec.MlDsa.bitlen (p.η + p.η) := by
  rw [lenS, Nat.two_mul]

/-- The entry `r` of `s₁ ‖ s₂`, before `NTT`. -/
theorem KR.sPoly {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {np nr : Nat} {s : State}
    (h : KR mont p c σ A S R np 0 nr s) {r : Nat} (hr : r < p.ℓ + p.k) : PolyIs s.mem (pa s (sP p r)) (toRq (S r)) := by
  by_cases hl : r < p.ℓ
  · have := h.s1 r hl; rw [s1Form_ge (Nat.not_lt_zero r), ifn (Nat.not_lt_zero r)] at this; exact this
  · have := h.s2 (r - p.ℓ) (by omega_using [hr, hl]); rwa [show p.ℓ + (r - p.ℓ) = r by omega_using [hl]] at this

/-! ## `BitPack` of `s₁ ‖ s₂` -/

theorem chk_packS {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {r : Nat} (hr : r < p.ℓ + p.k) :
    KRChk p c r 0 0 [((.r13, 128 + lenS p * r), lenS p)] := by
  have hle : 128 + lenS p * r + lenS p ≤ oT0 p := by
    simp only [oT0]; rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
  exact KRChk.r13 hF he (Nat.le_of_lt hr) (Nat.zero_le _) (by omega_using []) (.inr (Nat.le_refl _)) (.inl hle)
    (by rw [hF.sk]; omega_using [hle])

theorem packS_ok {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ)
    {r : Nat} (hr : r < p.ℓ + p.k) {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {s : State}
    (h : KR P.montgomery p c σ A S R r 0 0 s) : WP isa (packS P p r) s (KR P.montgomery p c σ A S R (r + 1) 0 0) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  have S₀ := h.kc.site hF hp
  have hS := h.sPoly hr
  unfold packS
  rcases hF.eta with ⟨he, hlen⟩ | ⟨he, hlen⟩ <;>
  refine WP.mono (bpAt_ok (eta_params hF) (lenS_eq p) (sc_ok _ (by simp only [oP]; omega_using [hr, hkl, hl, hk]))
    ⟨by rw [hlen]; omega, show Reg.r13 ∉ MlKem.X86_64.argRegs by decide⟩ (by layd)
    (by layd) hP.bitPack S₀ (packIn_of (eta_le hF) hS (h.small r hr)))
    fun s' ⟨hP', hx, hb⟩ => ?_ <;>
  · have hP'' : PPostB s s' [((.r13, 128 + lenS p * r), lenS p)] := hP'.b
    have hk' := h.keep hF hp hP'' hx (hP'.cs .r15 (by decide)) (chk_packS hF h.he hr)
    refine ⟨hk'.kc, hk'.r15, hk'.he, hk'.good, hk'.small, hk'.aS, hk'.s2, hk'.s1, hk'.pk0, hk'.sk0, hk'.sk1,
      fun r' hr' => ?_, hk'.rows, hk'.sa, hk'.hs⟩
    rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
    · exact hk'.packs r' hr'
    · rw [hP'.pa (show Reg.r13 ∈ calleeSaved by decide), hb, hS.2, Proof.MlDsa.KeyGen.modPm_toRq (small_big (eta_le hF) (h.small r' hr))]

/-- The states after the copies, and the first `np` entries packed, `nj` in the NTT domain and `nr` rows. -/
abbrev KRx (mont : Bool) (p : Params) (c : Cur) (np nj nr : Nat) (σ s : State) : Prop := ∃ A S R, KR mont p c σ A S R np nj nr s

theorem packS_tr {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {r : Nat} (hr : r < p.ℓ + p.k) :
    RelCT isa (R p (KRx P.montgomery p c r 0 0)) (packS P p r) fun _ _ => True := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  refine rel_of (Q := fun x y => Two p x y ∧ PackIn x.mem (pa x (sP p r)) p.η p.η ∧
    PackIn y.mem (pa y (sP p r)) p.η p.η) ?_ fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ =>
      ⟨kc_two hF p₁ p₂ pub h₁.kc h₂.kc, packIn_of (eta_le hF) (h₁.sPoly hr) (h₁.small r hr),
        packIn_of (eta_le hF) (h₂.sPoly hr) (h₂.small r hr)⟩
  unfold packS
  rcases hF.eta with ⟨he, hlen⟩ | ⟨he, hlen⟩ <;>
  exact bpAt_tr (eta_params hF) (lenS_eq p) (sc_ok _ (by simp only [oP]; omega_using [hr, hkl, hl, hk]))
    ⟨by rw [hlen]; omega, show Reg.r13 ∉ MlKem.X86_64.argRegs by decide⟩ (by layd)
    (by layd) hP.bitPack (show Reg.rbx ∈ kgRegs by decide) (show Reg.r13 ∈ kgRegs by decide)

theorem packS_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {r : Nat} (hr : r < p.ℓ + p.k) :
    Piece p (KRx P.montgomery p c r 0 0) (KRx P.montgomery p c (r + 1) 0 0) (packS P p r) :=
  ⟨fun _ _ hp ⟨A, S, R, h⟩ => WP.mono (packS_ok hP hF hp hr h) fun _ h => ⟨A, S, R, h⟩, packS_tr hP hF hr⟩

/-! ## `NTT` of `s₁` -/

theorem nttS_ok {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ)
    {j : Nat} (hj : j < p.ℓ) {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {s : State}
    (h : KR P.montgomery p c σ A S R (p.ℓ + p.k) j 0 s) : WP isa (nttS P p j) s (KR P.montgomery p c σ A S R (p.ℓ + p.k) (j + 1) 0) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  have S₀ := h.kc.site hF hp
  have hS := h.s1 j hj
  rw [s1Form_ge (Nat.lt_irrefl j), ifn (Nat.lt_irrefl j)] at hS
  unfold nttS nttAt
  refine WP.mono (ipAt_ok (f := sP p j) (sc_ok _ (by simp only [oP]; omega_using [hj, hkl, hl])) (by layd) (by layd) (by layd)
    hP.ntt S₀ hS.1) fun s' ⟨hP', hx, hb⟩ => ?_
  have hP'' : PPostB s s' [(sP p j, 1024), (sc VG.Impl.MlKem.X86_64.oSS, 1024)] := hP'.b
  have L := S₀.lay
  have hlen : lenS p = 96 ∨ lenS p = 128 := hF.eta.imp And.right And.right
  exact ⟨h.kc.step hF hp hP'' hx (by layd), (hP'.cs .r15 (by decide)).trans h.r15, h.he, h.good,
    h.small, fun e he => polyIs_frame' L hP'' (by have he' := Nat.lt_of_lt_of_le he h.he; clear he; layd) (h.aS e he),
    fun i hi => polyIs_frame' L hP'' (by layd) (h.s2 i hi),
    fun j' hj' => if e : j' = j then by
        subst e; rw [s1Form_lt (Nat.lt_succ_self j'), ifp (Nat.lt_succ_self j'), hP''.pa (p := sP p j') rbx_bases, ← hS.2]; exact hb
      else by
        have := formIs_frame' L hP'' (by layd) (h.s1 j' hj')
        by_cases hlt : j' < j
        · rw [s1Form_lt hlt, ifp hlt] at this
          rw [s1Form_lt (show j' < j + 1 by omega_using [hlt]), ifp (show j' < j + 1 by omega_using [hlt])]; exact this
        · rw [s1Form_ge hlt, ifn hlt] at this
          rw [s1Form_ge (show ¬ j' < j + 1 by omega_using [e, hlt]), ifn (show ¬ j' < j + 1 by omega_using [e, hlt])]; exact this,
    by rw [L.keepBytes hP'' (by layd)]; exact h.pk0,
    by rw [L.keepBytes hP'' (by layd)]; exact h.sk0,
    by rw [L.keepBytes hP'' (by layd)]; exact h.sk1,
    fun r hr => by
      rw [L.keepBytes hP'' (by rcases hlen with hlen | hlen <;> layk [hF.pk, hF.sk, hlen])]; exact h.packs r hr,
    fun _ h => absurd h (Nat.not_lt_zero _),
    fun k hk => by rw [L.keepBytes hP'' (by layd)]; exact h.sa k hk,
    hs_keep L h.hs hP'' (by layd) fun _ => by layd⟩

theorem nttS_tr {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {j : Nat} (hj : j < p.ℓ) :
    RelCT isa (R p (KRx P.montgomery p c (p.ℓ + p.k) j 0)) (nttS P p j) fun _ _ => True := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  refine rel_of (Q := fun x y => Two p x y ∧ Reduced x.mem (pa x (sP p j)) ∧ Reduced y.mem (pa y (sP p j))) ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ => ⟨kc_two hF p₁ p₂ pub h₁.kc h₂.kc, 
      by have := (h₁.s1 j hj).1; rw [s1Form_ge (Nat.lt_irrefl j)] at this; exact this,
      by have := (h₂.s1 j hj).1; rw [s1Form_ge (Nat.lt_irrefl j)] at this; exact this⟩
  unfold nttS nttAt
  exact ipAt_tr (F := .canonical) (f := sP p j) (sc_ok _ (by simp only [oP]; omega_using [hj, hkl, hl])) (by layd) (by layd) (by layd) hP.ntt
    (show Reg.rbx ∈ kgRegs by decide)

theorem nttS_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {j : Nat} (hj : j < p.ℓ) :
    Piece p (KRx P.montgomery p c (p.ℓ + p.k) j 0) (KRx P.montgomery p c (p.ℓ + p.k) (j + 1) 0) (nttS P p j) :=
  ⟨fun _ _ hp ⟨A, S, R, h⟩ => WP.mono (nttS_ok hP hF hp hj h) fun _ h => ⟨A, S, R, h⟩, nttS_tr hP hF hj⟩

end VG.Proof.MlDsa.X86_64.KeyGen

end

end

/-!
# ML-DSA key generation on x86-64: the rows of `t`

Row `i` of `t`: `NTT⁻¹` of the sum of the products `Â[i, j] ŝ₁[j]` in `t`, in
one call (`dot_ok`), then in another `s₂[i]` added, `Power2Round`, and
`t₁[i]` packed to `pk` and `t₀[i]` to `sk` (`rp_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.Arith.Representation hiding row

open VG.Impl.MlDsa.X86_64.Sample.Rej8 (Count)
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc seqR)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt nttInv add multiplyNTT bitPack simpleBitPack power2Round ofInt)
open VG.Proof.MlDsa (polyAt natPolyAt coeffAt Reduced PolyIs NatPolyIs)
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K)
open VG.Spec.Sha3 (bytesAt)

theorem idx_lt {p : Params} {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) : p.ℓ * i + j < p.k * p.ℓ := by
  have := Nat.mul_le_mul_left p.ℓ (show i + 1 ≤ p.k by omega_arith)
  rw [Nat.mul_succ, Nat.mul_comm p.ℓ p.k] at this
  omega_arith

theorem idx_e {p : Params} {e i j : Nat} (hi : p.ℓ * (i + 1) ≤ e) (hj : j < p.ℓ) : p.ℓ * i + j < e := by
  rw [Nat.mul_succ] at hi; omega_using [hi, hj]

variable {c : Cur} {mont : Bool}

/-- The `t` so far. -/
abbrev tIs (F : Form) (p : Params) (g : (Nat → Poly) → (Nat → IPoly) → Poly) (A : Nat → Poly) (S : Nat → IPoly) (s : State) :
    Prop := F.Is s.mem (pa s (tP p)) (g A S)

theorem KR.polyA {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {np nj nr : Nat}
    {s : State} (h : KR mont p c σ A S R np nj nr s) {i j : Nat} (hi : p.ℓ * (i + 1) ≤ c.e) (hj : j < p.ℓ) :
    PolyIs s.mem (pa s (aP (p.ℓ * i + j))) (A (p.ℓ * i + j)) := h.aS _ (idx_e hi hj)

theorem KR.polyS {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {np nr : Nat}
    {s : State} (h : KR mont p c σ A S R np p.ℓ nr s) {j : Nat} (hj : j < p.ℓ) :
    (hat mont).Is s.mem (pa s (sP p j)) (ntt (toRq (S j))) := by
  have := h.s1 j hj; rwa [s1Form_lt hj, ifp hj] at this

theorem famP_sc (b j : Nat) : famP (sc (oP b)) j = sc (oP (b + j)) := by
  simp only [famP, sc, oP, Nat.mul_add, Nat.add_assoc]

/-- Entry `j` of row `i` of `Â`, as polynomial `j` of the row. -/
theorem KR.famA {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {np nj nr : Nat}
    {s : State} (h : KR mont p c σ A S R np nj nr s) {i j : Nat} (hi : p.ℓ * (i + 1) ≤ c.e) (hj : j < p.ℓ) :
    PolyIs s.mem (pa s (famP (aP (p.ℓ * i)) j)) (A (p.ℓ * i + j)) := by
  rw [famP_sc]; exact h.aS _ (idx_e hi hj)

/-- `ŝ₁[j]`, as polynomial `j` of `ŝ₁`. -/
theorem KR.famS {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {np nr : Nat}
    {s : State} (h : KR mont p c σ A S R np p.ℓ nr s) {j : Nat} (hj : j < p.ℓ) :
    (hat mont).Is s.mem (pa s (famP (sP p 0) j)) (ntt (toRq (S j))) := by
  rw [famP_sc, Nat.add_zero]; exact h.polyS hj

theorem l457 {p : Params} (hF : PFacts p) : p.ℓ = 4 ∨ p.ℓ = 5 ∨ p.ℓ = 7 := by
  rcases hF.mem with rfl | rfl | rfl <;> decide

theorem tP_ok {p : Params} (hF : PFacts p) : PtrOk (tP p) :=
  sc_ok _ (by have := hF.kl; have := hF.l; have := hF.k; simp only [oP]; omega_arith)

/-! ## The checks of the writes of a row, once each -/

/-- Polynomial `j` of `scratch` after `s₁ ‖ s₂`. -/
theorem chk_poly {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {i : Nat} (hi : i < p.k) {j : Nat} (hj : j < 3) :
    KRChk p c (p.ℓ + p.k) p.ℓ i [(sc (oP (p.k * p.ℓ + p.ℓ + p.k + j)), 1024)] := by
  have := hF.k; have := hF.l; have := hF.kl
  exact KRChk.rbx hF he (by omega_arith) (by omega_arith) (.inr (by simp only [VG.Impl.MlKem.X86_64.oSV, oP]; omega_arith))
    (.inr (.inl (by simp only [oP]; omega_arith))) (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords, oP]; omega_arith)
    (.inr (by simp only [oSA8, oP]; omega_arith)) (.inr (by simp only [oP]; omega_arith))

theorem chk_t {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {i : Nat} (hi : i < p.k) : KRChk p c (p.ℓ + p.k) p.ℓ i [(tP p, 1024)] := by
  have := chk_poly hF he hi (j := 0) (by decide); rwa [Nat.add_zero] at this

theorem chk_inv {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {i : Nat} (hi : i < p.k) :
    KRChk p c (p.ℓ + p.k) p.ℓ i [(tP p, 1024), (sc VG.Impl.MlKem.X86_64.oSS, 1024)] := by
  have := hF.k; have := hF.l; have := hF.kl
  exact (chk_t hF he hi).append (ws₁ := [_]) (KRChk.rbx (o := VG.Impl.MlKem.X86_64.oSS) (n := 1024) hF he (by omega_arith)
    (by omega_arith) (.inr (by decide)) (.inl (by decide))
    (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords, VG.Impl.MlKem.X86_64.oSS]; omega_arith) (.inr (by decide)) (.inr (by decide)))

theorem chk_sbp {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {i : Nat} (hi : i < p.k) :
    KRChk p c (p.ℓ + p.k) p.ℓ i [((.r12, 32 + 320 * i), 320)] :=
  KRChk.r12 hF he (Nat.le_refl _) (Nat.le_of_lt hi) (Nat.le_refl _) (by rw [hF.pk]; omega_arith)

theorem chk_bp {p : Params} (hF : PFacts p) (he : c.e ≤ p.k * p.ℓ) {i : Nat} (hi : i < p.k) :
    KRChk p c (p.ℓ + p.k) p.ℓ i [((.r13, oT0 p + 416 * i), 416)] := by
  have := hF.k; have := hF.l
  refine KRChk.r13 hF he (Nat.le_refl _) (Nat.le_of_lt hi) (by simp only [oT0]; omega_arith) (.inr (by simp only [oT0]; omega_arith))
    (.inr (Nat.le_refl _)) (by rw [hF.sk]; omega_arith)

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {i : Nat}
  (hi : i < p.k)
include hP hF hp hi


/-- `t = Σⱼ Â[i, j] ŝ₁[j]`. -/
theorem dot_ok (hie : p.ℓ * (i + 1) ≤ c.e) {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {s : State} (h : KR P.montgomery p c σ A S R (p.ℓ + p.k) p.ℓ i s) :
    WP isa (dotAt P.nsfx (P.dot p.ℓ) p.ℓ (tP p) (aP (p.ℓ * i)) (sP p 0)) s fun s' =>
      KR P.montgomery p c σ A S R (p.ℓ + p.k) p.ℓ i s' ∧ tIs (sum P.montgomery) p (fun A S => encode P.montgomery (dotK p A S i p.ℓ)) A S s' := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  have hx0 := idx_lt (j := 0) hi (by omega_arith)
  rw [Nat.add_zero] at hx0
  have S₀ := h.kc.site hF hp
  refine WP.mono (dotAt_ok (tP_ok hF) (sc_ok _ (by simp only [oP]; omega_arith))
    (sc_ok _ (by simp only [oP]; omega_arith)) (by clear hie; layd) (hP.dot p.ℓ (l457 hF)) S₀
    (fun j hj => (row_of j (h.famA hie hj)).1) (fun j hj => (h.famS hj).1)) fun s' ⟨hP', hx, hb⟩ => ?_
  have hP'' : PPostB s s' [(tP p, 1024)] := hP'.b
  refine ⟨h.keep hF hp hP'' hx (hP'.cs .r15 (by decide)) (chk_t hF h.he hi), ?_⟩
  rw [tIs, hP''.pa (p := tP p) rbx_bases]
  have he : Proof.MlDsa.dotNTT (fun j => (Representation.row P.montgomery j).val s.mem (pa s (famP (aP (p.ℓ * i)) j)))
      (fun j => (hat P.montgomery).val s.mem (pa s (famP (sP p 0) j))) p.ℓ = dotK p A S i p.ℓ := by
    unfold Proof.MlDsa.dotNTT dotK
    refine congrArg (List.foldl Spec.MlDsa.add Spec.MlDsa.zero) (List.map_congr_left fun j hj => ?_)
    rw [List.mem_range] at hj
    dsimp only
    rw [(row_of j (h.famA hie hj)).2, (h.famS hj).2]
  rwa [he] at hb

/-- `t = NTT⁻¹(t)`. -/
theorem inv_ok {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {s : State}
    (h : KR P.montgomery p c σ A S R (p.ℓ + p.k) p.ℓ i s) (ht : tIs (sum P.montgomery) p (fun A S => encode P.montgomery (dotK p A S i p.ℓ)) A S s) :
    WP isa (invNttAt P.invNttName P.invNtt (tP p)) s fun s' =>
      KR P.montgomery p c σ A S R (p.ℓ + p.k) p.ℓ i s' ∧ tIs .canonical p (fun A S => nttInv (dotK p A S i p.ℓ)) A S s' := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  dsimp only [tIs] at ht
  have S₀ := h.kc.site hF hp
  unfold invNttAt
  refine WP.mono (ipAt_ok (f := tP p) (tP_ok hF) (by layd) (by layd) (by layd) hP.invNtt S₀ ht.1)
    fun s' ⟨hP', hx, hb⟩ => ?_
  have hP'' : PPostB s s' [(tP p, 1024), (sc VG.Impl.MlKem.X86_64.oSS, 1024)] := hP'.b
  refine ⟨h.keep hF hp hP'' hx (hP'.cs .r15 (by decide)) (chk_inv hF h.he hi), ?_⟩
  rw [tIs, hP''.pa (p := tP p) rbx_bases, ← inverse_encode P.montgomery, ← ht.2]
  exact hb

/-- `t = t + s₂[i]`, `Power2Round`, and `t₁[i]` to `pk` and `t₀[i]` to `sk`. -/
theorem rp_ok {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {s : State}
    (h : KR P.montgomery p c σ A S R (p.ℓ + p.k) p.ℓ i s) (ht : tIs .canonical p (fun A S => nttInv (dotK p A S i p.ℓ)) A S s) :
    WP isa (rowPackAt P.asfx P.rowPack (tP p) (sP p (p.ℓ + i)) (.r12, 32 + 320 * i) (.r13, oT0 p + 416 * i)) s
      (KR P.montgomery p c σ A S R (p.ℓ + p.k) p.ℓ (i + 1)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  dsimp only [tIs] at ht
  have S₀ := h.kc.site hF hp
  have L := S₀.lay
  have hS := h.s2 i hi
  have hlen : lenS p = 96 ∨ lenS p = 128 := hF.eta.imp And.right And.right
  refine WP.mono (rpAt_ok (tP_ok hF) (sc_ok _ (by simp only [oP]; omega_arith))
    ⟨by omega_arith, show Reg.r12 ∉ MlKem.X86_64.argRegs by decide⟩
    ⟨by rcases hlen with hl | hl <;> simp only [oT0, hl] <;> omega_arith, show Reg.r13 ∉ MlKem.X86_64.argRegs by decide⟩
    (by layd) (by layd) (by layd) (by layd) (by layd) (by layd) (by layd) hP.rowPack S₀ ht.1 hS.1)
    fun s' ⟨hP', hx, h1, h0⟩ => ?_
  have hP'' : PPostB s s' [((.r12, 32 + 320 * i), 320), ((.r13, oT0 p + 416 * i), 416)] := hP'.b
  have hk' := h.keep hF hp hP'' hx (hP'.cs .r15 (by decide))
    ((chk_sbp hF h.he hi).append (ws₁ := [_]) (chk_bp hF h.he hi))
  have e : add (polyAt s.mem (pa s (tP p))) (polyAt s.mem (pa s (sP p (p.ℓ + i)))) = tK p A S i := by
    rw [Proof.MlDsa.KeyGen.tK, ← hS.2, ← ht.2]; rfl
  refine ⟨hk'.kc, hk'.r15, hk'.he, hk'.good, hk'.small, hk'.aS, hk'.s2, hk'.s1, hk'.pk0, hk'.sk0, hk'.sk1, hk'.packs,
    fun i' hi' => ?_, hk'.sa, fun d hd => ⟨by have := (hk'.hs d hd).1; omega_using [this], (hk'.hs d hd).2⟩⟩
  rcases (by omega_arith : i' < i ∨ i' = i) with hi' | rfl
  · exact hk'.rows i' hi'
  · refine ⟨?_, ?_⟩
    · rw [hP''.pa (p := (.r12, 32 + 320 * i')) (show Reg.r12 ∈ bases by decide), h1, e]; rfl
    · rw [hP''.pa (p := (.r13, oT0 p + 416 * i')) (show Reg.r13 ∈ bases by decide), h0, e]; rfl

end

/-! ## The pieces of a row -/

/-- In row `i`, with `f` holding of the memory. -/
abbrev RowI (mont : Bool) (p : Params) (c : Cur) (i : Nat) (f : (Nat → Poly) → (Nat → IPoly) → State → Prop) (σ s : State) : Prop :=
  ∃ A S R, KR mont p c σ A S R (p.ℓ + p.k) p.ℓ i s ∧ f A S s

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k)
include hP hF hi

theorem dot_piece (hie : p.ℓ * (i + 1) ≤ c.e) : Piece p (KRx P.montgomery p c (p.ℓ + p.k) p.ℓ i) (RowI P.montgomery p c i (tIs (sum P.montgomery) p fun A S => encode P.montgomery (dotK p A S i p.ℓ)))
    (dotAt P.nsfx (P.dot p.ℓ) p.ℓ (tP p) (aP (p.ℓ * i)) (sP p 0)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  have hx0 := idx_lt (j := 0) hi (by omega_arith)
  rw [Nat.add_zero] at hx0
  refine ⟨fun _ _ hp ⟨A, S, R, h⟩ => WP.mono (dot_ok hP hF hp hi hie h) fun _ h => ⟨A, S, R, h⟩, ?_⟩
  refine rel_of (Q := fun x y => Two p x y ∧
    ((∀ j < p.ℓ, (Representation.row P.montgomery j).Ok x.mem (pa x (famP (aP (p.ℓ * i)) j))) ∧ ∀ j < p.ℓ, (hat P.montgomery).Ok x.mem (pa x (famP (sP p 0) j))) ∧
    ((∀ j < p.ℓ, (Representation.row P.montgomery j).Ok y.mem (pa y (famP (aP (p.ℓ * i)) j))) ∧ ∀ j < p.ℓ, (hat P.montgomery).Ok y.mem (pa y (famP (sP p 0) j))))
    ?_ fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ =>
      ⟨kc_two hF p₁ p₂ pub h₁.kc h₂.kc, ⟨fun j hj => (row_of j (h₁.famA hie hj)).1, fun j hj => (h₁.famS hj).1⟩,
        ⟨fun j hj => (row_of j (h₂.famA hie hj)).1, fun j hj => (h₂.famS hj).1⟩⟩
  exact dotAt_tr (tP_ok hF) (sc_ok _ (by simp only [oP]; omega_arith)) (sc_ok _ (by simp only [oP]; omega_arith))
    (by clear hie; layd) (hP.dot p.ℓ (l457 hF)) (show Reg.rbx ∈ kgRegs by decide) (show Reg.rbx ∈ kgRegs by decide)
    (show Reg.rbx ∈ kgRegs by decide)

theorem inv_piece : Piece p (RowI P.montgomery p c i (tIs (sum P.montgomery) p fun A S => encode P.montgomery (dotK p A S i p.ℓ)))
    (RowI P.montgomery p c i (tIs .canonical p fun A S => nttInv (dotK p A S i p.ℓ))) (invNttAt P.invNttName P.invNtt (tP p)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  refine ⟨fun _ _ hp ⟨A, S, R, h, ht⟩ => WP.mono (inv_ok hP hF hp hi h ht) fun _ h => ⟨A, S, R, h⟩, ?_⟩
  refine rel_of (Q := fun x y => Two p x y ∧ (sum P.montgomery).Ok x.mem (pa x (tP p)) ∧ (sum P.montgomery).Ok y.mem (pa y (tP p))) ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁, t₁⟩ ⟨_, _, _, h₂, t₂⟩ => ⟨kc_two hF p₁ p₂ pub h₁.kc h₂.kc, t₁.1, t₂.1⟩
  unfold invNttAt
  exact ipAt_tr (f := tP p) (tP_ok hF) (by layd) (by layd) (by layd) hP.invNtt
    (show Reg.rbx ∈ kgRegs by decide)

theorem rp_piece : Piece p (RowI P.montgomery p c i (tIs .canonical p fun A S => nttInv (dotK p A S i p.ℓ))) (KRx P.montgomery p c (p.ℓ + p.k) p.ℓ (i + 1))
    (rowPackAt P.asfx P.rowPack (tP p) (sP p (p.ℓ + i)) (.r12, 32 + 320 * i) (.r13, oT0 p + 416 * i)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  refine ⟨fun _ _ hp ⟨A, S, R, h, ht⟩ => WP.mono (rp_ok hP hF hp hi h ht) fun _ h => ⟨A, S, R, h⟩, ?_⟩
  refine rel_of (Q := fun x y => Two p x y ∧ (Reduced x.mem (pa x (tP p)) ∧ Reduced x.mem (pa x (sP p (p.ℓ + i)))) ∧
    (Reduced y.mem (pa y (tP p)) ∧ Reduced y.mem (pa y (sP p (p.ℓ + i))))) ?_
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁, t₁⟩ ⟨_, _, _, h₂, t₂⟩ =>
      ⟨kc_two hF p₁ p₂ pub h₁.kc h₂.kc, ⟨t₁.1, (h₁.s2 i hi).1⟩, ⟨t₂.1, (h₂.s2 i hi).1⟩⟩
  have hlen : lenS p = 96 ∨ lenS p = 128 := hF.eta.imp And.right And.right
  exact rpAt_tr (tP_ok hF) (sc_ok _ (by simp only [oP]; omega_arith))
    ⟨by omega_arith, show Reg.r12 ∉ MlKem.X86_64.argRegs by decide⟩
    ⟨by rcases hlen with hl | hl <;> simp only [oT0, hl] <;> omega_arith, show Reg.r13 ∉ MlKem.X86_64.argRegs by decide⟩
    (by layd) (by layd) (by layd) (by layd) (by layd) (by layd) (by layd) hP.rowPack
    (show Reg.rbx ∈ kgRegs by decide) (show Reg.rbx ∈ kgRegs by decide) (show Reg.r12 ∈ kgRegs by decide)
    (show Reg.r13 ∈ kgRegs by decide)

end

/-! ## The hash of `pk`, and entries of `Â` sampled between the rows -/

/-- Row `i` of `t` depends on row `i` of `Â` alone. -/
theorem tK_congr {p : Params} {A A' : Nat → Poly} {S : Nat → IPoly} {i : Nat} (h : ∀ j < p.ℓ, A (p.ℓ * i + j) = A' (p.ℓ * i + j)) :
    tK p A S i = tK p A' S i := by
  have e : dotK p A S i p.ℓ = dotK p A' S i p.ℓ := by
    unfold dotK
    refine congrArg (List.foldl add Spec.MlDsa.zero) (List.map_congr_left fun j hj => ?_)
    rw [h j (List.mem_range.mp hj)]
  unfold tK
  rw [e]

theorem Good.lower {p : Params} {σ : State} {e e' r : Nat} (he : e' ≤ e) {A : Nat → Poly} {S : Nat → IPoly} {v : BitVec 64}
    (h : Good p σ e r A S v) : Good p σ e' r A S v :=
  h.imp_left fun ⟨h1, b, hA, hS⟩ => ⟨h1, b, fun x hx => hA x (Nat.lt_of_lt_of_le hx he), hS⟩

/-- What holds of more entries holds of fewer. -/
theorem KR.lower {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {np nj nr : Nat} {s : State}
    (h : KR mont p c σ A S R np nj nr s) {e : Nat} (he : e ≤ c.e) : KR mont p ⟨e, c.h⟩ σ A S R np nj nr s :=
  ⟨h.kc, h.r15, Nat.le_trans he h.he, h.good.lower he, h.small, fun x hx => h.aS x (Nat.lt_of_lt_of_le hx he), h.s2, h.s1,
    h.pk0, h.sk0, h.sk1, h.packs, h.rows, h.sa, h.hs⟩

/-- `KR` without the state of the hash. -/
theorem KR.drop {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {np nj nr : Nat} {s : State}
    (h : KR mont p c σ A S R np nj nr s) : KR mont p ⟨c.e, none⟩ σ A S R np nj nr s :=
  ⟨h.kc, h.r15, h.he, h.good, h.small, h.aS, h.s2, h.s1, h.pk0, h.sk0, h.sk1, h.packs, h.rows, h.sa, fun _ h => nomatch h⟩

/-- `KR` with the state of the hash. -/
theorem KR.withH {p : Params} {σ : State} {A : Nat → Poly} {S : Nat → IPoly} {R : BitVec 64} {np nj nr : Nat} {s : State}
    {e : Nat} (h : KR mont p ⟨e, none⟩ σ A S R np nj nr s) {d : Nat} (hd : 136 * d ≤ 32 + 320 * nr)
    (hR : Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (.r12, 0)) (136 * d))) :
    KR mont p ⟨e, some d⟩ σ A S R np nj nr s :=
  ⟨h.kc, h.r15, h.he, h.good, h.small, h.aS, h.s2, h.s1, h.pk0, h.sk0, h.sk1, h.packs, h.rows, h.sa,
    fun _ hd' => by cases hd'; exact ⟨hd, hR⟩⟩

/-- The state of the hash, all zeros: no blocks absorbed. -/
theorem kzero_piece {p : Params} (hF : PFacts p) {e np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k) :
    Piece p (KRx mont p ⟨e, none⟩ np nj nr) (KRx mont p ⟨e, some 0⟩ np nj nr) (.block VG.Impl.MlKem.X86_64.kzero) := by
  refine ⟨fun σ s hp ⟨A, S, R, h⟩ => ?_, rel_of (Q := Two p) (kzero_tr fun _ _ h => two_rbx h _ (List.mem_singleton_self _))
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ => kc_two hF p₁ p₂ pub h₁.kc h₂.kc⟩
  have L := h.kc.lay hF hp
  refine WP.mono (WP.mx (noLd_spec (by rfl)) (kzero_okP s (Covers.cons (L.cW (p := sc 0) (l := 200) (by layd)) Covers.nil)))
    fun s' ⟨⟨hP, hz⟩, hx⟩ => ⟨A, S, R, ?_⟩
  refine (h.keep hF hp hP.b hx (hP.cs .r15 (by decide)) (KRChk.rbx hF h.he hnp hnr (.inl (by decide)) (.inl (by decide))
    (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_arith) (.inl (by decide)) (.inl rfl))).withH (Nat.zero_le _) ?_
  rw [hP.pa (by decide)]
  exact Proof.MlKem.repr_nil hz

/-- Setting the seeds' indices keeps the keys so far. -/
theorem KRx.seedInv {p : Params} (hF : PFacts p) {np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k) :
    SeedInv p (KRx mont p c np nj nr) := by
  refine ⟨fun ⟨_, _, _, h⟩ => h.kc, fun ⟨_, _, _, h⟩ => h.sa, fun {σ s s'} hp ⟨A, S, R, h⟩ j hj hP hx => ⟨A, S, R, ?_⟩⟩
  have hs : 8192 ≤ scrLen p := by simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_using []
  have one : ∀ t < 2, KRChk p c np nj nr [((.rbx, oSA8 + 34 * j + 32 + t), 1)] := fun t ht =>
    KRChk.rbxS hF h.he hnp hnr (by simp only [oSA8, VG.Impl.MlKem.X86_64.oSV]; omega_using [hj, ht])
      (.inl (by simp only [oSA8, oP]; omega_using [hj, ht])) (by simp only [oSA8]; omega_using [hj, ht, hs])
      (fun k hk => by omega_using [hj, ht, hk]) (.inr (by simp only [oSA8]; omega_using []))
  exact h.keep hF hp hP.b hx (hP.cs .r15 (by decide)) ((one 0 (by decide)).append (ws₁ := [_]) (one 1 (by decide)))

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {N : Count} {e d m i : Nat} (hg : e + N.num ≤ p.k * p.ℓ)
  (hi : i ≤ p.k) (hℓ : p.ℓ * i ≤ e + 1) (hm0 : m ≠ 0) (hm5 : m ≤ 5) (hd : 136 * (d + m) ≤ 32 + 320 * i)
include hP hF hg hi hℓ hm0 hm5 hd

theorem callh_ok {σ : State} (hp : (kgK p).pre σ) {s : State}
    (h : GS (KRx P.montgomery p ⟨e + 1, some d⟩ (p.ℓ + p.k) p.ℓ i) p σ e 8 s) :
    WP isa (.seq (rejhAt N (P.rejh N) P.sfx (aP e) (sc (oR8 p)) (.r12, 136 * d) m) (maskPub (aP (e + 1)) (256 * (N.num - 1)))) s
      (KRx P.montgomery p ⟨e + N.num, some (d + m)⟩ (p.ℓ + p.k) p.ℓ i σ) := by
  have h8 := N.num_le; have h4 := N.le_num; have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hpk := hF.pk
  obtain ⟨A, S', R, hR⟩ := h.ks
  have S := hR.kc.site hF hp
  have L := S.lay
  refine WP.seq (WP.mono (rejhAt_ok (p := p) (a := aP e) (w := sc (oR8 p)) (d := (.r12, 136 * d)) (m := m) hm0 hm5
    (sc_ok _ (by simp only [oP]; omega_using [hg, hkl]))
    (sc_ok _ (by simp only [oR8, oP]; omega_using [hkl, hl, hk])) ⟨by omega_using [hd, hi, hk], show Reg.r12 ∉ MlKem.X86_64.argRegs by decide⟩
    (by cases N <;> layd) (by layd) (by cases N <;> layd) (by layd) (by cases N <;> layd) (by layd)
    (by layk [hpk]) (by layk [hpk]) (by layk [hpk]) (by cases N <;> layd) (by layd) (by layd) (hP.rejh N) S)
    fun s₂ ⟨hP₂, hx₂, hred, hout, hsp⟩ => ?_)
  have ea : (((aP e).1, (aP e).2 + 1024) : Ptr) = aP (e + 1) := by
    show sc (oP e + 1024) = sc (oP (e + 1))
    rw [show oP e + 1024 = oP (e + 1) by simp only [oP]; omega_using []]
  have hP₂' : PPostB s s₂ [(aP (e + 1), 1024 * (N.num - 1)), (sc (oR8 p), 9216), (sc 0, 200)] := by
    have h := hP₂.b
    dsimp only [wrh] at h
    rw [ea] at h
    exact h
  have L₂ := L.post hP₂' (kgB_bases p)
  have hr01 : (s₂.gpr .rax).setWidth 32 = 0 ∨ (s₂.gpr .rax).setWidth 32 = 1 := by
    rcases hout with ⟨h1, _⟩ | ⟨h0, _⟩
    exacts [.inr h1, .inl h0]
  have hG := hR.good
  have h15₂ : s₂.gpr .r15 = R := (hP₂.cs .r15 (by decide)).trans hR.r15
  refine WP.mono (maskPub_ok L₂ (a := aP (e + 1)) (N := 256 * (N.num - 1)) (sc_ok _ (by simp only [oP]; omega_using [hg, hkl]))
    (show Reg.rbx ≠ .r15 by decide) rbx_bases (by omega_using [h4]) (by omega_using [])
    (by omega_using [h8]) (by cases N <;> layd) hr01 (by rw [h15₂]; exact good_01 hG)) fun s₃ ⟨hP₃, hx₃, h15, hco⟩ => ?_
  have hP₃' : PPostB s₂ s₃ [(aP (e + 1), 1024 * (N.num - 1))] := by
    have h := hP₃
    rw [show 4 * (256 * (N.num - 1)) = 1024 * (N.num - 1) by omega_using []] at h
    exact h
  have hP₁₃ := PPostB.app hP₂' hP₃' (sc1_bases _ _)
  have e₂ : pa s₂ (aP (e + 1)) = pa s (aP (e + 1)) := hP₂'.pa rbx_bases
  rw [e₂] at hco
  have hco7 : ∀ k < N.num - 1, ∀ i < 256, coeffAt s₃.mem (poly4 (pa s (aP (e + 1))) k) i =
      if (s₂.gpr .rax).setWidth 32 = 1 then coeffAt s₂.mem (poly4 (pa s (aP (e + 1))) k) i else 0 :=
    fun k hk i hi => by rw [coeffAt_poly4, coeffAt_poly4]; exact hco _ (by omega_using [hk, hi])
  -- Polynomial `k + 1` from entry `e` is polynomial `k` from entry `e + 1`.
  have e₇ : ∀ k, poly4 (pa s (aP e)) (k + 1) = poly4 (pa s (aP (e + 1))) k := fun k => by
    rw [pa_poly4, pa_poly4, show e + (k + 1) = e + 1 + k by omega_using []]
  have e₃ : ∀ k, pa s₃ (aP (e + 1 + k)) = poly4 (pa s (aP (e + 1))) k := fun k => by
    rw [pa_poly4]; exact hP₁₃.pa rbx_bases
  rw [h15₂, r15_and (good_01 hG) hr01] at h15
  have R₁ := hR.drop
  have ka : KRChk p ⟨e + 1, none⟩ (p.ℓ + p.k) p.ℓ i [(aP (e + 1), 1024 * (N.num - 1))] := KRChk.rbx hF R₁.he (Nat.le_refl _) hi
    (.inr (by simp only [oP, VG.Impl.MlKem.X86_64.oSV]; omega_using [])) (.inr (.inr ⟨Nat.le_refl _, by simp only [oP]; omega_using [hg, h4]⟩))
    (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords, oP]; omega_using [hg, h4]) (.inr (by simp only [oP, oSA8]; omega_using [])) (.inl rfl)
  have kr : KRChk p ⟨e + 1, none⟩ (p.ℓ + p.k) p.ℓ i [(sc (oR8 p), 9216)] := KRChk.rbx hF R₁.he (Nat.le_refl _) hi
    (.inr (by simp only [oR8, oP, VG.Impl.MlKem.X86_64.oSV]; omega_using [])) (.inr (.inl (by simp only [oR8, oP]; omega_using [])))
    (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords, oR8, oP]; omega_using []) (.inr (by simp only [oR8, oP, oSA8]; omega_using [])) (.inl rfl)
  have kz : KRChk p ⟨e + 1, none⟩ (p.ℓ + p.k) p.ℓ i [(sc 0, 200)] := KRChk.rbx hF R₁.he (Nat.le_refl _) hi
    (.inl (by decide)) (.inl (by decide)) (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords]; omega_using []) (.inl (by decide)) (.inl rfl)
  obtain ⟨A', hA'⟩ : ∃ A' : Nat → Poly, A' = fun e' => if e' < e + 1 then A e' else polyAt s₃.mem (pa s₃ (aP e')) := ⟨_, rfl⟩
  have old : ∀ x < e + 1, A' x = A x := fun x hx => by rw [hA']; exact ifp hx _ _
  have new : ∀ k, A' (e + 1 + k) = polyAt s₃.mem (poly4 (pa s (aP (e + 1))) k) := fun k => by
    rw [hA', ← e₃]; exact ifn (by omega_using []) _ _
  have G : Good p σ (e + N.num) (p.ℓ + p.k) A' S' (s₃.gpr .r15) := by
    rw [h15]
    rcases hG with ⟨h1, b, hb, hbS⟩ | ⟨h0, hn⟩
    · rcases hout with ⟨ho, hb7⟩ | ⟨ho, k, hk, hk1, hn⟩
      · refine .inl ⟨by rw [ifp ⟨h1, ho⟩], { b with rejNTT := max b.rejNTT 1008 }, fun x hx => ?_, hbS⟩
        dsimp only
        by_cases hlt : x < e + 1
        · rw [old x hlt]
          exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_left _ _) (hb x hlt)
        · obtain ⟨k, rfl⟩ : ∃ k, x = e + 1 + k := ⟨x - (e + 1), by omega_using [hlt]⟩
          have hk : k < N.num - 1 := by omega_using [hx, h4]
          have hs := hb7 (k + 1) (by omega_using [hk, h8, h4]) (by omega_using [])
          rw [new, (masked_one ho (hco7 k hk)).1, show e + 1 + k = e + (k + 1) by omega_using [],
            ← seed_eq h (by omega_using [hk, h8, h4]), ← e₇]
          exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_right _ _) hs
      · rw [ifn (fun h => by rw [h.2] at ho; exact absurd ho (by decide))]
        rw [seed_eq h (Nat.lt_of_lt_of_le hk h8)] at hn
        have hq : (e + k) / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p.ℓ p.k]; omega_using [hg, hk])
        exact .inr ⟨rfl, Proof.MlDsa.KeyGen.keyGenInternal_none_A hq (Nat.mod_lt _ (by omega_using [hl])) hn⟩
    · rw [ifn (fun h => by rw [h.1] at h0; exact absurd h0 (by decide))]
      exact .inr ⟨rfl, hn⟩
  have kn : KR P.montgomery p ⟨e + 1, none⟩ σ A S' (s₃.gpr .r15) (p.ℓ + p.k) p.ℓ i s₃ :=
    R₁.keepR hF hp hP₁₃ (hx₃.trans hx₂) rfl
      (G.imp_left fun ⟨h1, b, hb, hbS⟩ => ⟨h1, b, fun x hx => by
        rw [← old x hx]; exact hb x (by omega_using [show x < e + 1 from hx, h4]), hbS⟩)
      ((ka.append (ws₁ := [_]) (kr.append (ws₁ := [_]) kz)).append (ws₁ := [_, _, _]) ka)
  have pk₃ : ∀ l ≤ 32 + 320 * i, bytesAt s₃.mem (pa s₃ (.r12, 0)) l = bytesAt s.mem (pa s (.r12, 0)) l := fun l hl => by
    have := L.keepBytes hP₁₃ ((ka.append (ws₁ := [_]) (kr.append (ws₁ := [_]) kz)).append (ws₁ := [_, _, _]) ka).pks
    rw [← Proof.MlKem.bytesAt_take _ _ hl, this, Proof.MlKem.bytesAt_take _ _ hl]
  have t : ∀ r < i, tK p A' S' r = tK p A S' r := fun r hr => tK_congr fun j hj => old _ (idx_e
    (Nat.le_trans (Nat.mul_le_mul_left _ (show r + 1 ≤ i by omega_using [hr])) hℓ) hj)
  refine ⟨A', S', s₃.gpr .r15, KR.withH ⟨kn.kc, rfl, hg, G, kn.small, fun x hx => ?_, kn.s2, kn.s1, kn.pk0, kn.sk0, kn.sk1,
    kn.packs, fun r hr => ?_, kn.sa, fun _ h => nomatch h⟩ hd ?_⟩
  · by_cases hlt : x < e + 1
    · rw [old x hlt]; exact kn.aS x hlt
    · obtain ⟨k, rfl⟩ : ∃ k, x = e + 1 + k := ⟨x - (e + 1), by omega_using [hlt]⟩
      have hk : k < N.num - 1 := by omega_using [show e + 1 + k < e + N.num from hx, h4]
      rw [new, e₃]
      refine ⟨?_, rfl⟩
      by_cases h1 : (s₂.gpr .rax).setWidth 32 = 1
      · refine (masked_one h1 (hco7 k hk)).2 ?_
        rw [← e₇]; exact hred h1 (k + 1) (by omega_using [hk, h8, h4]) (by omega_using [])
      · exact (masked_zero h1 (hco7 k hk)).1
  · have := kn.rows r hr
    unfold t1K t0K at this ⊢
    rw [t r hr]; exact this
  · obtain ⟨_, hr⟩ := hR.hs d rfl
    have h₂ := hsp _ hr (by rw [Proof.MlKem.bytesAt_length]; exact Nat.mul_mod_right _ _)
    have h₃ := L₂.keepBytes hP₃' (p := sc 0) (l := 200) (by cases N <;> layd)
    rw [hP₃'.pa (p := sc 0) rbx_bases, hP₂'.pa (p := sc 0) rbx_bases] at h₃
    rw [pk₃ _ hd, hP₁₃.pa (p := sc 0) rbx_bases, Nat.mul_add, Proof.MlKem.bytesAt_add,
      show pa s (.r12, 0) + BitVec.ofNat 64 (136 * d) = pa s (.r12, 136 * d) by simp only [pa, add_ofNat_zero]]
    exact repr_congr h₃ h₂

theorem callh_piece : Piece p (fun σ s => GS (KRx P.montgomery p ⟨e + 1, some d⟩ (p.ℓ + p.k) p.ℓ i) p σ e 8 s)
    (KRx P.montgomery p ⟨e + N.num, some (d + m)⟩ (p.ℓ + p.k) p.ℓ i)
    (.seq (rejhAt N (P.rejh N) P.sfx (aP e) (sc (oR8 p)) (.r12, 136 * d) m) (maskPub (aP (e + 1)) (256 * (N.num - 1)))) := by
  have h8 := N.num_le; have h4 := N.le_num; have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hpk := hF.pk
  have kc : ∀ {σ s}, GS (KRx P.montgomery p ⟨e + 1, some d⟩ (p.ℓ + p.k) p.ℓ i) p σ e 8 s → KC p σ s := fun h => by
    obtain ⟨_, _, _, h⟩ := h.ks; exact h.kc
  refine ⟨fun _ _ hp h => callh_ok hP hF hg hi hℓ hm0 hm5 hd hp h, rel_of (Q := fun x y => Two p x y ∧
      bytesAt x.mem (pa x (sc oSA8)) 272 = bytesAt y.mem (pa y (sc oSA8)) 272) ?_
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ⟨kc_two hF p₁ p₂ pub (kc h₁) (kc h₂), h₁.seeds h₂ (rho_pub pub)⟩⟩
  have ha : PtrOk (aP e) := sc_ok _ (by simp only [oP]; omega_using [hg, hkl])
  have hw : PtrOk (sc (oR8 p)) := sc_ok _ (by simp only [oR8, oP]; omega_using [hkl, hl, hk])
  have hb : PtrOk ((.r12, 136 * d) : Ptr) := ⟨by omega_using [hd, hi, hk], show Reg.r12 ∉ MlKem.X86_64.argRegs by decide⟩
  have h1 : sepB (kgB p) (sc oSA8) 272 ((aP e).1, (aP e).2 + 1024) (1024 * (N.num - 1)) = true := by cases N <;> layd
  have h2 : sepB (kgB p) (sc oSA8) 272 (sc (oR8 p)) 9216 = true := by layd
  have h3 : sepB (kgB p) ((aP e).1, (aP e).2 + 1024) (1024 * (N.num - 1)) (sc (oR8 p)) 9216 = true := by cases N <;> layd
  have z1 : sepB (kgB p) (sc oSA8) 272 (sc 0) 200 = true := by layd
  have z2 : sepB (kgB p) ((aP e).1, (aP e).2 + 1024) (1024 * (N.num - 1)) (sc 0) 200 = true := by cases N <;> layd
  have z3 : sepB (kgB p) (sc (oR8 p)) 9216 (sc 0) 200 = true := by layd
  have z4 : sepB (kgB p) (.r12, 136 * d) (136 * m) (sc 0) 200 = true := by layk [hpk]
  have d1 : sepB (kgB p) (.r12, 136 * d) (136 * m) ((aP e).1, (aP e).2 + 1024) (1024 * (N.num - 1)) = true := by layk [hpk]
  have d2 : sepB (kgB p) (.r12, 136 * d) (136 * m) (sc (oR8 p)) 9216 = true := by layk [hpk]
  have w1 : inB (kgW p) ((aP e).1, (aP e).2 + 1024) (1024 * (N.num - 1)) = true := by cases N <;> layd
  have w2 : inB (kgW p) (sc (oR8 p)) 9216 = true := by layd
  have w3 : inB (kgW p) (sc 0) 200 = true := by layd
  have ok := fun x (S : Site p x) => WP.mono (rejhAt_ok (sfx := P.sfx) hm0 hm5 ha hw hb h1 h2 h3 z1 z2 z3 z4 d1 d2 w1 w2 w3
    (hP.rejh N) S) fun _ h => (⟨_, h.1.b⟩ : ∃ W, PostB x _ W)
  exact RelCT.seq (RelCT.twoAnd (fun _ _ h => h.1) (rejhAt_tr (sfx := P.sfx) hm0 hm5 ha hw hb h1 h2 h3 z1 z2 z3 z4 d1 d2 w1 w2 w3
      (hP.rejh N) (show Reg.rbx ∈ kgRegs by decide) (show Reg.rbx ∈ kgRegs by decide) (show Reg.r12 ∈ kgRegs by decide))
      fun x y h => ⟨ok x h.1.sx, ok y h.1.sy⟩)
    (maskPub_tr (a := aP (e + 1)) (N := 256 * (N.num - 1)) (sc_ok _ (by simp only [oP]; omega_using [hg, hkl]))
      (show Reg.rbx ≠ .r15 by decide) (show Reg.rbx ≠ .rax by decide) (by omega_using [h8])
      fun x y h => ⟨h.1.pa (show Reg.rbx ∈ kgRegs by decide), h.1.rsp, h.2⟩)

/-- Entries `e + 1, …, e + N - 1` of `Â`, where there were at least `e + 1`, and `m` blocks of `pk`, already written. -/
theorem expAh_piece {e₀ : Nat} (he : e + 1 ≤ e₀) :
    Piece p (KRx P.montgomery p ⟨e₀, some d⟩ (p.ℓ + p.k) p.ℓ i) (KRx P.montgomery p ⟨e + N.num, some (d + m)⟩ (p.ℓ + p.k) p.ℓ i) (expAh P p N e d m) := by
  unfold expAh
  exact Piece.mono ((Piece.seqR (I := fun j σ s => GS (KRx P.montgomery p ⟨e + 1, some d⟩ (p.ℓ + p.k) p.ℓ i) p σ e j s) 8 0
      fun j _ hj => slot_piece hF (KRx.seedInv hF (Nat.le_refl _) hi) (by have := N.le_num; omega_using [hg, this]) (by omega_using [hj])).seq
        (callh_piece hP hF hg hi hℓ hm0 hm5 hd))
    (fun _ _ _ ⟨A, S, R, h⟩ => ⟨⟨A, S, R, h.lower he⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun _ _ _ h => h

end

end VG.Proof.MlDsa.X86_64.KeyGen
