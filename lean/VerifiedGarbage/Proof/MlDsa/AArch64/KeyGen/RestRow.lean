module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Arith
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Pack
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RowPack
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
meta import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlKem.Mem

/-!
# ML-DSA key generation on AArch64: after the samplers

Once the samplers are done, with `Â` and `s₁ ‖ s₂` in memory as `A` and `S`
and `x24` as `R` (`Good`), the rest of the function computes the keys from
them, whatever they are (`KR`): after the copies of `ρ` and `K`
(`copies_piece`), the first `np` entries of `s₁ ‖ s₂` packed to `sk`, the
first `nj` of `s₁` in the NTT domain, and the first `nr` rows of `t` packed to
`pk` and `sk`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack simpleBitPack)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (t1K t0K Small ifp ifn)
open VG.Spec.Sha3 (bytesAt)

/-- After the samplers: the keys from `A`, `S` and `R`, so far. -/
structure KR (p : Params) (σ : State) (A : Nat → Poly) (S : Nat → IPoly) (R : BitVec 64) (np nj nr : Nat)
    (s : State) : Prop where
  kc : KC p σ s
  x24 : s.gpr .x24 = R
  good : Good p σ (p.k * p.ℓ) (p.ℓ + p.k) A S R
  small : ∀ r < p.ℓ + p.k, Small p.η (S r)
  aS : ∀ e < p.k * p.ℓ, PolyIs s.mem (pa s (aP e)) (A e)
  s2 : ∀ i < p.k, PolyIs s.mem (pa s (sP p (p.ℓ + i))) (toRq (S (p.ℓ + i)))
  s1 : ∀ j < p.ℓ, PolyIs s.mem (pa s (sP p j)) (if j < nj then ntt (toRq (S j)) else toRq (S j))
  pk0 : bytesAt s.mem (pa s (.x25, 0)) 32 = rhoOf p σ
  sk0 : bytesAt s.mem (pa s (.x27, 0)) 32 = rhoOf p σ
  sk1 : bytesAt s.mem (pa s (.x27, 32)) 32 = kOf p σ
  packs : ∀ r < np, bytesAt s.mem (pa s (.x27, 128 + lenS p * r)) (lenS p) = bitPack (S r) p.η p.η
  rows : ∀ i < nr, bytesAt s.mem (pa s (.x25, 32 + 320 * i)) 320 = simpleBitPack (t1K p A S i) 1023 ∧
    bytesAt s.mem (pa s (.x27, oT0 p + 416 * i)) 416 = bitPack (t0K p A S i) 4095 4096

/-- A piece that writes `ws` keeps what `KR` says. -/
structure KRChk (p : Params) (np nj nr : Nat) (ws : List (Ptr × Nat)) : Prop where
  kc : kcChk p ws = true
  aS : ∀ e < p.k * p.ℓ, keepB kgR (kgW p) ws (aP e) 1024 = true
  s2 : ∀ i < p.k, keepB kgR (kgW p) ws (sP p (p.ℓ + i)) 1024 = true
  s1 : ∀ j < p.ℓ, keepB kgR (kgW p) ws (sP p j) 1024 = true
  pk0 : keepB kgR (kgW p) ws (.x25, 0) 32 = true
  sk0 : keepB kgR (kgW p) ws (.x27, 0) 32 = true
  sk1 : keepB kgR (kgW p) ws (.x27, 32) 32 = true
  packs : ∀ r < np, keepB kgR (kgW p) ws (.x27, 128 + lenS p * r) (lenS p) = true
  rows : ∀ i < nr, keepB kgR (kgW p) ws (.x25, 32 + 320 * i) 320 = true ∧
    keepB kgR (kgW p) ws (.x27, oT0 p + 416 * i) 416 = true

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
theorem KRChk.append {p : Params} {np nj nr : Nat} {ws₁ ws₂ : List (Ptr × Nat)} (h₁ : KRChk p np nj nr ws₁)
    (h₂ : KRChk p np nj nr ws₂) : KRChk p np nj nr (ws₁ ++ ws₂) :=
  ⟨kcChk_append h₁.kc h₂.kc, fun e he => keepB_append (h₁.aS e he) (h₂.aS e he),
    fun i hi => keepB_append (h₁.s2 i hi) (h₂.s2 i hi), fun j hj => keepB_append (h₁.s1 j hj) (h₂.s1 j hj),
    keepB_append h₁.pk0 h₂.pk0, keepB_append h₁.sk0 h₂.sk0, keepB_append h₁.sk1 h₂.sk1,
    fun r hr => keepB_append (h₁.packs r hr) (h₂.packs r hr),
    fun i hi => ⟨keepB_append (h₁.rows i hi).1 (h₂.rows i hi).1, keepB_append (h₁.rows i hi).2 (h₂.rows i hi).2⟩⟩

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

/-- A write to `scratch` outside the saved registers and the polynomials. -/
theorem KRChk.x26 {p : Params} (hF : PFacts p) {np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k) {o n : Nat}
    (h1 : o + n ≤ SV ∨ SV + 48 ≤ o) (h2 : o + n ≤ oP 0 ∨ oP (p.k * p.ℓ + p.ℓ + p.k) ≤ o) (h3 : o + n ≤ kgLen p) :
    KRChk p np nj nr [((.x26, o), n)] := by
  have hk := hF.k; have hl := hF.l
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
  refine ⟨kc, fun e he => bx ?_ ?_, fun i hi' => bx ?_ ?_, fun j hj => bx ?_ ?_, b26 ?_, b27 ?_, b27 ?_,
    fun r hr' => b27 ?_, fun i hi' => ⟨b26 ?_, b27 ?_⟩⟩
  all_goals try simp only [oP, oT0]
  · rw [hs]; omega_using [he]
  · omega_using [h2, he]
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

/-- A write to `pk` after the rows so far. -/
theorem KRChk.x25 {p : Params} (hF : PFacts p) {np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (_hnr : nr ≤ p.k) {o n : Nat}
    (h1 : 32 + 320 * nr ≤ o) (h2 : o + n ≤ p.pkLen) : KRChk p np nj nr [((.x25, o), n)] := by
  have hk := hF.k; have hl := hF.l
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
  refine ⟨kcChk_one hF (.inl rfl) hi, fun e he => bx ?_, fun i hi' => bx ?_, fun j hj => bx ?_, b26 ?_ ?_,
    b27 ?_, b27 ?_, fun r hr' => b27 ?_, fun i hi' => ⟨b26 ?_ ?_, b27 ?_⟩⟩
  all_goals try simp only [oP, oT0]
  · rw [hs]; omega_using [he]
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

/-- A write to `sk` after `ρ` and `K`, outside the entries packed and the rows so far. -/
theorem KRChk.x27 {p : Params} (hF : PFacts p) {np nj nr : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k) {o n : Nat}
    (h0 : 64 ≤ o) (hp : o + n ≤ 128 ∨ 128 + lenS p * np ≤ o) (hr : o + n ≤ oT0 p ∨ oT0 p + 416 * nr ≤ o)
    (h2 : o + n ≤ p.skLen) : KRChk p np nj nr [((.x27, o), n)] := by
  have hk := hF.k; have hl := hF.l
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
  refine ⟨kcChk_one hF (.inr rfl) hi, fun e he => bx ?_, fun i hi' => bx ?_, fun j hj => bx ?_, b26 ?_,
    b27 ?_ ?_, b27 ?_ ?_, fun r hr' => b27 ?_ ?_, fun i hi' => ⟨b26 ?_, b27 ?_ ?_⟩⟩
  all_goals try simp only [oP]
  · rw [hs]; omega_using [he]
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

/-! ## `ρ` and `K` to the keys -/

/-- After the copies, with `s₁ ‖ s₂` in `sk` since it was sampled, for some `A`, `S` and `R`. -/
abbrev KR0 (p : Params) (σ s : State) : Prop := ∃ A S R, KR p σ A S R (p.ℓ + p.k) 0 0 s

theorem b27 (o n : Nat) : ∀ w ∈ [(((.x27, o) : Ptr), n)], w.1.1 ∈ keptRegs := fun w hw => by
  rw [List.mem_singleton] at hw; subst hw; show Reg.x27 ∈ keptRegs; decide

theorem copies_ok {p : Params} (hF : PFacts p) {S' : Nat} {σ : State} (hp : kgPre p S' σ) {s : State}
    (h : KSamp p σ (p.k * p.ℓ) (p.ℓ + p.k) s) : WP isa (.block copies) s (KR0 p σ) := by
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
  obtain ⟨A, S, hA, hS, hG⟩ := h.ex
  have hc : kcChk p ([((.x25, 0), 32)] ++ [((.x27, 0), 32)] ++ [((.x27, 32), 32)]) = true ∧
      (∀ e < p.k * p.ℓ, keepB kgR (kgW p) ([((.x25, 0), 32)] ++ [((.x27, 0), 32)] ++ [((.x27, 32), 32)])
        (aP e) 1024 = true) ∧
      (∀ r < p.ℓ + p.k, keepB kgR (kgW p) ([((.x25, 0), 32)] ++ [((.x27, 0), 32)] ++ [((.x27, 32), 32)])
        (sP p r) 1024 = true) ∧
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
  refine ⟨A, S, s.gpr .x24, ⟨h.k1.kc.step hF hp hP hc.1, h24, hG, fun r hr => (hS r hr).2.1,
    fun e he => L.keepPoly hP (hc.2.1 e he) (hA e he),
    fun i hi => L.keepPoly hP (hc.2.2.1 _ (by omega_using [hi])) (hS (p.ℓ + i) (by omega_using [hi])).1,
    fun j hj => by rw [ifn (Nat.not_lt_zero j)]; exact L.keepPoly hP (hc.2.2.1 j (by omega_using [hj])) (hS j (by omega_using [hj])).1,
    ?_, ?_, ?_, fun r hr => (L.keepBytes hP (hc.2.2.2 r hr)).trans (hS r hr).2.2, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  · rw [L₂.keepBytes hP₃ (by layd), L₁.keepBytes hP₂ (by layd),
      hP₁.pa (show Reg.x25 ∈ keptRegs by decide), hb₁, e1]
  · rw [L₂.keepBytes hP₃ (by layd), hP₂.pa (show Reg.x27 ∈ keptRegs by decide), hb₂, e1']
  · rw [hP₃.pa (show Reg.x27 ∈ keptRegs by decide), hb₃, e2]

theorem copies_piece {p : Params} (hF : PFacts p) {S : Nat} :
    Piece p S (fun σ s => KSamp p σ (p.k * p.ℓ) (p.ℓ + p.k) s) (KR0 p) (.block copies) :=
  ⟨fun _ _ hp h => copies_ok hF hp h,
    rel_of (Q := Two p S) (taintRel [.x25, .x26, .x27] (fun x y h => h.bases) (by taint_decide))
      fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.k1.kc h₂.k1.kc⟩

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

theorem idx_lt {p : Params} {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) : p.ℓ * i + j < p.k * p.ℓ := by
  have := Nat.mul_le_mul_left p.ℓ (show i + 1 ≤ p.k by omega_using [hi])
  rw [Nat.mul_succ, Nat.mul_comm p.ℓ p.k] at this
  omega_using [hj, this]

/-- The `t` so far. -/
abbrev tIs (p : Params) (g : (Nat → Poly) → (Nat → IPoly) → Poly) (A : Nat → Poly) (S : Nat → IPoly) (s : State) :
    Prop := PolyIs s.mem (pa s (tP p)) (g A S)

/-! ## The check of the call -/

section
variable {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k)
include hF hi

theorem pack_chk : Optimized.RowPack.callChk kgR (kgW p) (tP p) (sP p (p.ℓ + i)) (.x25, 32 + 320 * i)
    (.x27, oT0 p + 416 * i) = true := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  have hlen : lenS p = 96 ∨ lenS p = 128 := hF.eta.imp And.right And.right
  unfold Optimized.RowPack.callChk; layd

end

/-! ## The checks of the writes of a row -/

theorem chk_sbp {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) :
    KRChk p (p.ℓ + p.k) p.ℓ i [((.x25, 32 + 320 * i), 320)] :=
  KRChk.x25 hF (Nat.le_refl _) (Nat.le_of_lt hi) (Nat.le_refl _) (by rw [hF.pk]; omega_using [hi])

theorem chk_bp {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) :
    KRChk p (p.ℓ + p.k) p.ℓ i [((.x27, oT0 p + 416 * i), 416)] := by
  have := hF.k; have := hF.l
  exact KRChk.x27 hF (Nat.le_refl _) (Nat.le_of_lt hi) (by simp only [oT0]; omega_using []) (.inr (by simp only [oT0]; omega_using []))
    (.inr (Nat.le_refl _)) (by rw [hF.sk]; omega_using [hi])

theorem chk_pack {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) :
    KRChk p (p.ℓ + p.k) p.ℓ i [((.x25, 32 + 320 * i), 320), ((.x27, oT0 p + 416 * i), 416)] :=
  (chk_sbp hF hi).append (ws₁ := [_]) (chk_bp hF hi)

end VG.Proof.MlDsa.AArch64.KeyGen
