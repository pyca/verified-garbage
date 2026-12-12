module

public import VerifiedGarbage.Proof.Rsa.Arm.CvLoad
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Front3
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Taint3
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Bignum.Arm.WideMul
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Rsa.Arm.CvDivN
import VerifiedGarbage.Proof.Rsa.Arm.DivCT
import VerifiedGarbage.Proof.Rsa.Arm.KcStart
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Ctx
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Div
import VerifiedGarbage.Proof.Rsa.Arm.Stage.KS
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Stores
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Rsa.BoolNat
import VerifiedGarbage.Proof.Rsa.Sub32
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Half
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Mul
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Taint2


/-! # An RSA key on ARMv7: divisions

`divBy q d`: `[q] := [q] / [d]` and `[aDr] := [q] mod [d]` for a nonzero
`[d]`, through the division's divisor `aDv` and temporary `aDt`; the
division leaves `r7` and `r9` changed, which `ctxW` restores.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)

section
variable {P : KP} {σ s t : State} {A : Nat → Nat} {live : List Nat} {V : Nat → Nat} {ls : List Nat}

/-- A step that writes array `o` but not its number. -/
theorem KS.same1 {o : Nat} (h : KS P σ A live V ls s) (k : Keep P.B P.W [o] [] s.mem t.mem)
    (ho : o < nArr) (e : num t.mem P.B P.W o = num s.mem P.B P.W o)
    (sp : t.sp = s.sp) (rd : t.rd = s.rd) (wr : t.wr = s.wr) : KS P σ A live V ls t := by
  refine h.core k (by simpa using ho) (by simp) sp rd wr (fun j hj => ?_) (h.sl_keep k (by simp) (by simp))
    h.live_lt h.ls_ok
  by_cases ej : j = o
  · subst ej; rw [e]; exact h.arrs _ hj
  · rw [k.num (fun i hi ei => ej (by simp only [List.mem_singleton] at hi; rw [← ei, hi])) (by simp)
      (h.pre.fit (h.live_lt j hj))]
    exact h.arrs j hj

/-- `ctxW`: `W` and the stride. -/
theorem KS.ctxW_ok (h : KS P σ A live V ls s) (r8 : s.gpr .r8 = P.B) :
    WP isa (.block ctxW) s fun t => KS P σ A live V ls t ∧ Ws t P.B P.Z P.W nArr := by
  have pre := h.pre
  have hz := pre.hdr_Z
  have hf := pre.fS
  unfold ctxW
  refine wp_ldr (by decide) (by rw [r8]; exact addr_add (by simp only [hdr] at hz; omega_using [hz, hf]))
    ⟨P.rS, List.mem_append_right _ (by rw [h.wr]; exact pre.rS_mem), Offset.contains_base _
      (by simp only [hdr] at hz; omega_using [hz]) (by omega_using [])⟩ fun s1 u1 => ?_
  have e9 : s1.gpr .r9 = BitVec.ofNat 32 P.W := by
    rw [u1.gpr, ← h.cnt]; simp only [slot, w32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← List.append_nil stride]
  refine VG.Proof.Rsa.Arm.KeyCheck.stride_ok (by have := pre.wle; omega_using [this]) e9 fun t h7 r m => WP.block_nil ?_
  have rt : Rest [.r9, .r7] s t := (u1.rest (by simp)).trans (r.mono (by simp))
  have ht : KS P σ A live V ls t := h.of_rest rt (m.trans u1.mem)
  exact ⟨ht, ht.ws h7 (by rw [rt.gpr _ (by decide), r8]) (by rw [r.gpr _ (by decide), e9])⟩

end

section
variable {P : KP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `ctxW` after the division. -/
theorem St.pctxW :
    VP (fun σ s => E σ ∧ KS P σ (A σ) L (V σ) LS s ∧ s.gpr .r8 = P.B) (.block ctxW) (St P E A L V LS) :=
  VP.taint [.r8] ctxW_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [h₁.2.2, h₂.2.2])
    fun _ _ ⟨e, h, r8⟩ => WP.mono (h.ctxW_ok r8) fun _ ⟨ht, hw⟩ => ⟨e, ht, hw⟩

/-- The divisor's top word cleared and the division's header. -/
theorem St.pdivHdr {q : Nat} (cert : Cert (.block (VG.Impl.Rsa.Arm.Recover.clrW aDv ++
      VG.Impl.Rsa.Arm.CrtValues.divHdr q aDr aDv aDt))) (hq : q < nArr) :
    VP (St P E A L V LS) (.block (VG.Impl.Rsa.Arm.Recover.clrW aDv ++ VG.Impl.Rsa.Arm.CrtValues.divHdr q aDr aDv aDt))
      (fun σ s => St P E A L V LS σ s ∧ DivHdr s.mem P.B P.W q aDr aDv aDt ∧
        w32 s.mem (State.addr P.B) (arr P.W aDv + 4 * P.W) = 0) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    refine VG.Proof.Rsa.Arm.Recover.clrW_ok hw (j := aDv) (by decide) (by decide) fun s1 hw1 k1 n1 z1 r1 => ?_
    have h1 := h.same1 k1 (by decide) n1 r1.sp r1.rd r1.wr
    have c1 : s1.mem.readW (off (State.addr P.B) 16) 32 = BitVec.ofNat 32 P.W := by
      rw [← h1.cnt]; simp only [slot, w32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← List.append_nil (VG.Impl.Rsa.Arm.CrtValues.divHdr _ _ _ _)]
    refine VG.Proof.Rsa.Arm.CrtValues.divHdr_ok hw1 (by simp only [nArr] at hq; omega_using [hq]) (by decide) (by decide)
      (by decide) c1 fun t hwt k2 d2 r2 => WP.block_nil ⟨⟨e, ?_, hwt⟩, d2, ?_⟩
    · have hds : ∀ d ∈ ([0, 4, 8, 12] : List Nat), SlotOk d := by decide
      exact h1.core k2 (by simp) hds r2.sp r2.rd r2.wr (h1.arrs_keep k2 (by simp) hds)
        (h1.sl_keep k2 hds fun d hd x => by
          have := (h1.ls_ok d hd).2.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at x; omega_using [this, x]) h1.live_lt h1.ls_ok
    · have fD := h.pre.fit (show aDv < nArr by decide)
      have hS : S P.W = 4 * (P.W + 2) := rfl
      rw [k2.word (by omega_using [hS]) (by simp) (by decide) fD, z1]

/-- The division, of `[q]` by the nonzero `[aDv]`. -/
theorem St.pdiv {q : Nat} (hqN : q < nArr) (hq : q ∈ L) (hD : aDv ∈ L) (hqD : q ≠ aDv) (hqr : q ≠ aDr) (hqt : q ≠ aDt)
    (hr : aDr ∉ L) (ht : aDt ∉ L) (hpos : ∀ σ, E σ → 0 < A σ aDv) :
    VP (fun σ s => St P E A L V LS σ s ∧ DivHdr s.mem P.B P.W q aDr aDv aDt ∧
        w32 s.mem (State.addr P.B) (arr P.W aDv + 4 * P.W) = 0) VG.Impl.Rsa.Arm.Div.code
      (fun σ s => E σ ∧ KS P σ (upd (upd (A σ) q (A σ q / A σ aDv)) aDr (A σ q % A σ aDv)) (aDr :: q :: L) (V σ) LS s ∧
        s.gpr .r8 = P.B) := by
  refine VP.of_ct (fun σ₁ σ₂ => (VG.Proof.Rsa.Arm.Div.code_ct (g := divGeom P.B P.Z P.W q aDr aDv aDt)).mono
    (fun s t h => ⟨divGeom_ctx h.1.1.2.2 hqN (by decide) (by decide) (by decide) hqr hqD hqt (by decide)
      (by decide) (by decide) h.1.2.1,
      divGeom_ctx h.2.1.2.2 hqN (by decide) (by decide) (by decide) hqr hqD hqt (by decide)
      (by decide) (by decide) h.2.2.1⟩) fun _ _ _ => trivial) fun σ s ⟨⟨e, h, hw⟩, hh, top⟩ => ?_
  refine WP.mono (div_ok hw (q := q) (r := aDr) (d := aDv) (t := aDt) hqN (by decide) (by decide)
    (by decide) hqr hqD hqt (by decide) (by decide) (by decide) hh top) fun t ⟨k, r, v⟩ => ⟨e, ?_, ?_⟩
  · have g : ∀ j ∈ L, num s.mem P.B P.W j = A σ j := fun j hj => h.arrs j hj
    obtain ⟨vr, vq⟩ := v (by rw [g aDv hD]; exact hpos σ e)
    rw [g q hq, g aDv hD] at vr vq
    refine h.core k (fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl
        · exact hqN
        · decide
        · decide) (by simp) r.sp r.rd r.wr (fun j hj => ?_) (h.sl_keep k (by simp) (by simp))
      (fun j hj => ?_) h.ls_ok
    · simp only [List.mem_cons] at hj
      rcases hj with rfl | rfl | hj
      · rw [upd_self]; exact vr
      · rw [upd_ne _ _ hqr, upd_self]; exact vq
      · have j1 : j ≠ aDr := fun x => hr (x ▸ hj)
        by_cases jq : j = q
        · subst jq; rw [upd_ne _ _ j1, upd_self]; exact vq
        · rw [upd_ne _ _ j1, upd_ne _ _ jq, k.num (fun i hi ei => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl
            · exact jq ei.symm
            · exact j1 ei.symm
            · exact ht (ei ▸ hj)) (by simp) (h.pre.fit (h.live_lt j hj))]
          exact g j hj
    · simp only [List.mem_cons] at hj
      rcases hj with rfl | rfl | hj
      · decide
      · exact hqN
      · exact h.live_lt j hj
  · rw [r.gpr _ (by decide), hw.r8]

/-- `divBy q d`: `[q] := [q] / [d]` and `[aDr] := [q] mod [d]`, for `[d] > 0`. -/
theorem St.pdivBy {q d : Nat} (cd : Cert (copy aDv d)) (ch : Cert (.block (VG.Impl.Rsa.Arm.Recover.clrW aDv ++
      VG.Impl.Rsa.Arm.CrtValues.divHdr q aDr aDv aDt))) (hqN : q < nArr) (hq : q ∈ L) (hd : d ∈ L)
    (hL : ∀ j ∈ L, j ∉ [aDv, aDr, aDt]) (hpos : ∀ σ, E σ → 0 < A σ d) :
    VP (St P E A L V LS) (divBy q d)
      (St P E (fun σ => upd (upd (A σ) q (A σ q / A σ d)) aDr (A σ q % A σ d)) (aDr :: q :: L) V LS) := by
  have nq := hL q hq
  have nd := hL d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nq nd
  have nr : aDr ∉ L := fun x => by have := hL aDr x; simp at this
  have nt : aDt ∉ L := fun x => by have := hL aDt x; simp at this
  simp only [divBy, seqs]
  refine VP.seq (St.pcopy cd (by decide) hd (Ne.symm nd.1)) ?_
  refine VP.seq (St.pdivHdr ch hqN) ?_
  refine VP.seq (St.pdiv hqN (List.mem_cons_of_mem _ hq) (by simp) nq.1 nq.2.1 nq.2.2
    (by simp only [List.mem_cons, not_or]; exact ⟨by decide, nr⟩)
    (by simp only [List.mem_cons, not_or]; exact ⟨by decide, nt⟩) fun σ e => by
      rw [upd_self]; exact hpos σ e) ?_
  refine St.pctxW.mono (fun _ _ h => h) fun σ s h => h.mono (fun j hj => ⟨?_, ?_⟩) (fun x hx => ⟨hx, rfl⟩)
  · simp only [List.mem_cons] at hj ⊢
    rcases hj with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · have qD : q ≠ aDv := nq.1
    have e1 : upd (A σ) aDv (A σ d) q = A σ q := upd_ne _ _ qD
    have e2 : upd (A σ) aDv (A σ d) aDv = A σ d := upd_self _ _ _
    rw [e1, e2]
    simp only [List.mem_cons] at hj
    rcases hj with rfl | rfl | hj
    · rw [upd_self, upd_self]
    · rw [upd_ne _ _ nq.2.1, upd_self, upd_ne _ _ nq.2.1, upd_self]
    · have j1 : j ≠ aDr := fun x => nr (x ▸ hj)
      have j2 : j ≠ aDv := fun x => by have := hL j hj; rw [x] at this; simp at this
      rw [upd_ne _ _ j1, upd_ne _ _ j1]
      by_cases jq : j = q
      · subst jq; rw [upd_self, upd_self]
      · rw [upd_ne _ _ jq, upd_ne _ _ jq, upd_ne _ _ j2]

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `L = lcm(p − 1, q − 1)` (`lcm_vp`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

/-- The modulus of the gcd's inverse: `v`, or 3 for `v < 2`. -/
def mG (P : KP) (σ : State) : Nat := if v2 P σ < 2 then 3 else v2 P σ

/-- The arrays before the gcd's inverse. -/
def AG (P : KP) (σ : State) : Nat → Nat :=
  upd (upd (upd (AH P σ (8 * P.K)) aU2 (u2 P σ)) aV2 (v2 P σ)) aTmp2 (mG P σ)

theorem ite_b2n_not {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if b2n (!decide p) = 0 then a else b) = if p then a else b := by
  by_cases h : p <;> simp [h, b2n]

theorem v2_eq (P : KP) (σ : State) : (if (hk P σ (8 * P.K)).2.1 % 2 = 1 then (hk P σ (8 * P.K)).2.1
    else (hk P σ (8 * P.K)).1) = v2 P σ := by
  show _ = if (hk P σ (8 * P.K)).2.1 % 2 = 0 then (hk P σ (8 * P.K)).1 else (hk P σ (8 * P.K)).2.1
  generalize hk P σ (8 * P.K) = st
  by_cases h : st.2.1 % 2 = 0
  · rw [ite_eq_right (by omega_using [h]), ite_eq_left h]
  · rw [ite_eq_left (by omega_using [h]), ite_eq_right h]

theorem u2_eq (P : KP) (σ : State) : (if (hk P σ (8 * P.K)).2.1 % 2 = 1 then (hk P σ (8 * P.K)).1
    else (hk P σ (8 * P.K)).2.1) = u2 P σ := by
  show _ = if (hk P σ (8 * P.K)).2.1 % 2 = 0 then (hk P σ (8 * P.K)).2.1 else (hk P σ (8 * P.K)).1
  generalize hk P σ (8 * P.K) = st
  by_cases h : st.2.1 % 2 = 0
  · rw [ite_eq_right (by omega_using [h]), ite_eq_left h]
  · rw [ite_eq_left (by omega_using [h]), ite_eq_right h]

theorem A1_two (P : KP) (σ : State) : A1 P σ aTwo = 2 := by
  simp (config := {decide := true}) only [A1, A0, upd, ↓reduceIte]

theorem A1_three (P : KP) (σ : State) : A1 P σ aThree = 3 := by
  simp (config := {decide := true}) only [A1, A0, upd, ↓reduceIte]

theorem A1_one (P : KP) (σ : State) : A1 P σ aOne = 1 := by
  simp (config := {decide := true}) only [A1, A0, upd, ↓reduceIte]

theorem A1_zero (P : KP) (σ : State) : A1 P σ aZero = 0 := by
  simp (config := {decide := true}) only [A1, A0, Aload, upd, ↓reduceIte]

theorem v2_odd (P : KP) (σ : State) (h : 2 ≤ v2 P σ) : v2 P σ % 2 = 1 :=
  (VG.Proof.RsaKeyGen.lcm_eq (K := 8 * P.K) (pm_lt P σ) (qm_lt P σ)).1 h

theorem mG_odd (P : KP) (σ : State) : mG P σ % 2 = 1 ∧ 1 < mG P σ := by
  unfold mG; split
  · exact ⟨rfl, by decide⟩
  · rename_i h; exact ⟨v2_odd P σ (by omega_using [h]), by omega_using [h]⟩

/-- After `lcm(p − 1, q − 1)`. -/
abbrev S3 (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (fun σ => upd (AH P σ (8 * P.K)) aL (lv P σ)) (aL :: LH) (fun _ _ => 0) []

section
variable {P : KP}

theorem gcdUV_vp [VG.Proof.Rsa.Arm.Keys.InvLaw] {E : State → Prop} : VP (S2 P E) gcdUV
    (St P E (fun σ => upd (AH P σ (8 * P.K)) aG (gv P σ)) (aG :: LH) (fun _ _ => 0) []) := by
  simp only [gcdUV, List.cons_append, List.nil_append]
  refine VP.seq (VP.block_append (St.pbitOf bitVe_taint (by simp) (by decide))
    (St.pnotS (X := fun σ => decide (AH P σ (8 * P.K) aV % 2 = 1)) notVe_taint (by simp) (by decide)
      fun _ _ => by rw [upd_self])) ?_
  refine VP.seq (St.psel selU2_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _) ?_
  refine VP.seq (St.psel selV2_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _) ?_
  refine VP.assoc (VP.seq (St.pltS ltV2_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine VP.seq (G := St P E (AG P) (aTmp2 :: aV2 :: aU2 :: LH)
    (fun σ => upd (fun _ => 0) sV2 (b2n (decide (v2 P σ < 2)))) [sV2])
    ((St.psel selT2_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _).mono (fun _ _ h => h) fun σ s h => ?_) ?_
  · refine h.mono (fun j hj => ⟨by mem_sub, ?_⟩)
      (fun d hd => ⟨by simp only [List.mem_singleton] at hd; simp [hd], ?_⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) only [AG, AH, upd, ↓reduceIte, ite_b2n_not, ite_b2n, v2_eq, u2_eq,
          A1_two, A1_three]
      unfold mG; split <;> simp_all
    · simp only [List.mem_singleton] at hd; subst hd
      simp (config := {decide := true}) only [upd, ↓reduceIte, ite_b2n_not, v2_eq, AH, A1_two]
  refine VP.seq (St.pinv mT2_taint u2Copy_taint (by simp) (by simp) (by simp) (by simp) ?_ (by decide)
    fun σ _ => ?_) ?_
  · intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp (config := {decide := true}) only [AG, AH, upd, ↓reduceIte, A1_zero, A1_one]
    exact ⟨trivial, trivial, (mG_odd P σ).1, (mG_odd P σ).2⟩
  refine (St.psel selG_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _).mono (fun _ _ h => h) fun σ s h =>
      h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun d hd => absurd hd (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [AG, AH, upd, ↓reduceIte, ite_b2n, A1_one]
  unfold gv mG
  by_cases h2 : v2 P σ < 2
  · rw [ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]

theorem gv_pos [VG.Proof.Rsa.Arm.Keys.InvLaw] (P : KP) (σ : State) : 0 < gv P σ := by
  unfold gv
  split
  · decide
  · rename_i h
    have lt := hv_lt P σ
    have u : u2 P σ < 2 ^ (32 * P.W) := by unfold u2; split <;> omega_using [lt]
    have v : v2 P σ < 2 ^ (32 * P.W) := by unfold v2; split <;> omega_using [lt]
    rw [(ivr_spec (v2_odd P σ (by omega_using [h])) (by omega_using [h]) u v).1]
    exact Nat.gcd_pos_of_pos_right _ (by omega_using [h])

/-- `L = lcm(p − 1, q − 1)`. -/
theorem lcm_vp [VG.Proof.Rsa.Arm.Keys.InvLaw] {E : State → Prop} : VP (S1 P E) lcmPart (S3 P E) := by
  simp only [lcmPart, seqs]
  refine VP.seq halving_vp (VP.seq gcdUV_vp (VP.seq (St.pcopy lF_taint (by decide) (by simp) (by decide)) ?_))
  refine (St.pdivBy dvG_taint hdrL_taint (by decide) (by simp) (by simp) (by decide) fun σ _ => ?_).mono
    (fun _ _ h => h) fun σ s h => h.mono (fun j hj => ⟨by mem_sub, ?_⟩)
      (fun d hd => ⟨hd, rfl⟩)
  · simp (config := {decide := true}) only [upd, ↓reduceIte]; exact gv_pos P σ
  · mem_cases <;> simp (config := {decide := true}) only [AH, upd, ↓reduceIte]
    rfl

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `e`'s flags, and `d` for `e = 0` and `e = 1`

`SE`: the stage after `e`'s flags (`eFlags_vp`); `G4`: after `d` and its
flag `sOk` (`dv`, `okv`), which every case of `e` ends at.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

/-- The arrays after `lcm(p − 1, q − 1)`. -/
abbrev AS3 (P : KP) (σ : State) : Nat → Nat := upd (AH P σ (8 * P.K)) aL (lv P σ)
abbrev L3 : List Nat := aL :: LH

/-- `e`'s flags. -/
def VE (P : KP) : Nat → Nat :=
  upd (upd (upd (fun _ => 0) sE0 (b2n (decide (P.e = 0)))) sE1 (b2n (decide (P.e = 1)))) sEo
    (b2n (decide (P.e % 2 = 1)))

abbrev SE (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (AS3 P) L3 (fun _ => VE P) [sEo, sE1, sE0]

/-- After `d`. -/
abbrev G4 (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (fun σ => upd (AS3 P σ) aD (dv P σ)) (aD :: L3) (fun σ => upd (VE P) sOk (b2n (okv P σ)))
    [sOk, sEo, sE1, sE0]

section
variable {P : KP} {σ : State}

theorem AH_e {k : Nat} : AH P σ k aE = P.e := by simp (config := {decide := true}) only [AH, A1, A0, Aload, upd, ↓reduceIte]
theorem AH_zero {k : Nat} : AH P σ k aZero = 0 := by
  simp (config := {decide := true}) only [AH, A1, A0, Aload, upd, ↓reduceIte]
theorem AH_one {k : Nat} : AH P σ k aOne = 1 := by simp (config := {decide := true}) only [AH, A1, A0, upd, ↓reduceIte]
theorem AH_two {k : Nat} : AH P σ k aTwo = 2 := by simp (config := {decide := true}) only [AH, A1, A0, upd, ↓reduceIte]
theorem AH_three {k : Nat} : AH P σ k aThree = 3 := by
  simp (config := {decide := true}) only [AH, A1, A0, upd, ↓reduceIte]
theorem AH_mod {k : Nat} : AH P σ k aMod = 2 ^ (32 * P.W - 1) := by
  simp (config := {decide := true}) only [AH, A1, A0, upd, ↓reduceIte]
theorem AH_D {k : Nat} : AH P σ k aD = 0 := by
  simp (config := {decide := true}) only [AH, A1, A0, Aload, upd, ↓reduceIte]
theorem AH_top {k : Nat} : AH P σ k aTop = 2 ^ (16 * P.K - 1) := by
  simp (config := {decide := true}) only [AH, A1, A0, upd, ↓reduceIte]
theorem AH_c33 {k : Nat} : AH P σ k aC33 = 2 ^ 33 := by
  simp (config := {decide := true}) only [AH, A1, A0, upd, ↓reduceIte]
theorem AH_P {k : Nat} : AH P σ k aP = pv P σ := by simp (config := {decide := true}) only [AH, A1, upd, ↓reduceIte]
theorem AH_Q {k : Nat} : AH P σ k aQ = qv P σ := by simp (config := {decide := true}) only [AH, A1, upd, ↓reduceIte]
theorem AH_Pm {k : Nat} : AH P σ k aPm = pm P σ := by simp (config := {decide := true}) only [AH, A1, upd, ↓reduceIte]
theorem AH_Qm {k : Nat} : AH P σ k aQm = qm P σ := by simp (config := {decide := true}) only [AH, A1, upd, ↓reduceIte]

theorem AS3_e : AS3 P σ aE = P.e := by simp (config := {decide := true}) only [AH, A1, A0, Aload, upd, ↓reduceIte]
theorem AS3_zero : AS3 P σ aZero = 0 := by
  simp (config := {decide := true}) only [AH, A1, A0, Aload, upd, ↓reduceIte]
theorem AS3_one : AS3 P σ aOne = 1 := by simp (config := {decide := true}) only [AH, A1, A0, upd, ↓reduceIte]
theorem AS3_L : AS3 P σ aL = lv P σ := by simp (config := {decide := true}) only [upd, ↓reduceIte]
theorem VE_0 : VE P sE0 = b2n (decide (P.e = 0)) := by simp (config := {decide := true}) only [VE, upd, ↓reduceIte]
theorem VE_1 : VE P sE1 = b2n (decide (P.e = 1)) := by simp (config := {decide := true}) only [VE, upd, ↓reduceIte]
theorem VE_o : VE P sEo = b2n (decide (P.e % 2 = 1)) := by
  simp (config := {decide := true}) only [VE, upd, ↓reduceIte]

/-- `e`'s flags. -/
theorem eFlags_vp {E : State → Prop} : VP (S3 P E) eFlags (SE P E) := by
  simp only [eFlags, seqs]
  refine VP.seq (St.peqS eqE0_taint (by simp) (by simp) (by decide) (by decide) (by simp) (by decide)) ?_
  refine VP.seq (St.peqS eqE1_taint (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)) ?_
  refine (St.pbitOf bitEo_taint (by simp) (by decide)).mono (fun _ _ h => h) fun σ s h =>
    h.mono (fun j hj => ⟨hj, rfl⟩) fun d hj => ⟨hj, ?_⟩
  mem_cases <;> simp (config := {decide := true}) only [VE, upd, ↓reduceIte, AH_e, AH_zero, AH_one]

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `d` for `e = 0` and `e = 1` -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

section
variable {P : KP}

theorem dZero_vp {E : State → Prop} :
    VP (SE P (fun σ => E σ ∧ P.e = 0)) (.block dZero) (G4 P (fun σ => E σ ∧ P.e = 0)) := by
  refine St.pdZero.mono (fun _ _ h => h) fun σ s h => h.mono
    (fun j hj => ⟨by mem_sub, ?_⟩) (fun d hd => ⟨hd, ?_⟩)
  · have e0 := h.1.2
    have : dv P σ = 0 := by unfold dv; rw [ite_eq_left e0]
    rw [this]
    mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte, AH_D]
  · have e0 := h.1.2
    have : okv P σ = false := by unfold okv; rw [ite_eq_left e0]
    rw [this]

theorem dOne_vp {E : State → Prop} :
    VP (SE P (fun σ => E σ ∧ P.e = 1)) dOne (G4 P (fun σ => E σ ∧ P.e = 1)) := by
  simp only [dOne, seqs]
  refine VP.seq (St.peqS eqG1_taint (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)) ?_
  refine VP.seq (St.pnotS (X := fun σ => decide (lv P σ = 1)) notOk_taint (by simp) (by decide) fun σ _ => by
    simp only [upd_self, AS3_one]) ?_
  refine (St.pcopy dOne_taint (by decide) (by simp) (by decide)).mono (fun _ _ h => h) fun σ s h => h.mono
    (fun j hj => ⟨by mem_sub, ?_⟩) (fun j hj => ⟨by mem_sub, ?_⟩)
  · have e1 := h.1.2
    have : dv P σ = 1 := by unfold dv; rw [ite_eq_right (by omega_using [e1]), ite_eq_left e1]
    rw [this]
    mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte, AH_one]
  · have e1 := h.1.2
    have : okv P σ = !decide (lv P σ = 1) := by unfold okv; rw [ite_eq_right (by omega_using [e1]), ite_eq_left e1]
    rw [this]
    mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte]

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `d` for an odd `e ≥ 3` (`dOdd_vp`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

section
variable {P : KP}

/-- `e` odd, at least 3. -/
abbrev EOdd (P : KP) (E : State → Prop) (σ : State) : Prop := E σ ∧ P.e ≠ 0 ∧ P.e ≠ 1 ∧ P.e % 2 = 1

theorem dOdd_vp [VG.Proof.Rsa.Arm.Keys.InvLaw] {E : State → Prop} : VP (SE P (EOdd P E)) dOdd (G4 P (EOdd P E)) := by
  simp only [dOdd, seqs, List.cons_append, List.nil_append]
  refine VP.seq (St.pinv mE_taint l0_taint (by simp) (by simp) (by simp) (by simp) (by intro j hj; mem_cases <;> decide)
    (by decide) fun σ ⟨_, e0, e1, eo⟩ => ⟨AS3_zero, AS3_one, by rw [AS3_e]; exact eo, by rw [AS3_e]; omega_using [e0, e1]⟩) ?_
  refine VP.seq (St.peqS eqG_taint (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)) ?_
  refine VP.assoc (VP.seq (St.pltS ltL2_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine VP.seq (St.pandNotS (X := fun σ => decide (lv P σ < 2))
    (Y := fun σ => decide ((ivr P.W (lv P σ) P.e).2.1 = 1)) okOdd_taint (by simp) (by simp) (by decide)
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte, AH_two, AS3_L])
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte, AH_one, AH_e])) ?_
  refine VP.seq (St.psub3 tt_taint (by decide) (by simp) (by simp) (by decide) (by decide)) ?_
  refine VP.seq (St.pmulFrom myT_taint mxL_taint maOne_taint qdMa_taint St.pmov64 (n := 64)
    (fun _ _ => ⟨by decide, by decide⟩) (by simp) (by simp) (by simp) (by simp) (by simp) (by decide) (by decide)
    (by intro j hj; mem_cases <;> decide) (by intro d hj; mem_cases <;> decide) fun σ _ => ?_) ?_
  · have wge : 4 ≤ P.W := by simp only [KP.W]; omega_using []
    simp (config := {decide := true}) only [upd, ↓reduceIte, AH_zero, AH_one, AH_mod, AS3_L]
    refine ⟨trivial, Nat.one_lt_two_pow (by omega_using [wge]), ?_, ?_⟩
    · have := lv_lt P σ
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by simp only [KP.W]; omega_using []))
    · rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega_using [wge])
  refine VP.seq (St.pdivBy dvE_taint hdrQd_taint (by decide) (by simp) (by simp) (by intro j hj; mem_cases <;> decide)
    fun σ ⟨_, e0, _, _⟩ => by simp (config := {decide := true}) only [upd, ↓reduceIte, AH_e]; omega_using [e0]) ?_
  refine (St.pcopy dQd_taint (by decide) (by simp) (by decide)).mono (fun _ _ h => h) fun σ s h => h.mono
    (fun j hj => ⟨by mem_sub, ?_⟩) (fun j hj => ⟨by mem_sub, ?_⟩)
  · obtain ⟨_, e0, e1, eo⟩ := h.1
    have : dv P σ = ((1 + sub32 P.W P.e (ivr P.W (lv P σ) P.e).2.2.2 % 2 ^ 64 * lv P σ) % 2 ^ (32 * P.W - 1)) / P.e := by
      unfold dv; rw [ite_eq_right e0, ite_eq_right e1, ite_eq_left eo]
    rw [this]
    mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte, AH_e, AH_one, AH_mod, AS3_L]
  · obtain ⟨_, e0, e1, eo⟩ := h.1
    have : okv P σ = (!decide (lv P σ < 2) && decide ((ivr P.W (lv P σ) P.e).2.1 = 1)) := by
      unfold okv; rw [ite_eq_right e0, ite_eq_right e1, ite_eq_left eo]
    rw [this]
    mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte]

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `d` for an even `e` (`dEven_vp`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

section
variable {P : KP}

/-- `e` even and not 0. -/
abbrev EEven (P : KP) (E : State → Prop) (σ : State) : Prop := E σ ∧ P.e ≠ 0 ∧ P.e ≠ 1 ∧ ¬ P.e % 2 = 1

theorem mE_odd (P : KP) (σ : State) : mE P σ % 2 = 1 ∧ 1 < mE P σ := by
  unfold mE; split
  · rename_i h; exact ⟨h.1, by omega_using [h]⟩
  · exact ⟨rfl, by decide⟩

theorem mE_eq (P : KP) (σ : State) :
    (if b2n (!decide (lv P σ < 3) && decide (lv P σ % 2 = 1)) = 0 then 3 else lv P σ) = mE P σ := by
  unfold mE
  by_cases h3 : lv P σ < 3 <;> by_cases ho : lv P σ % 2 = 1 <;> simp [h3, ho, b2n]

theorem dEven_vp [VG.Proof.Rsa.Arm.Keys.InvLaw] {E : State → Prop} : VP (SE P (EEven P E)) dEven (G4 P (EEven P E)) := by
  simp only [dEven, List.cons_append, List.nil_append]
  refine VP.seq (St.pbitOf bitLo_taint (by simp) (by decide)) ?_
  refine VP.assoc (VP.seq (St.pltS ltL3_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine VP.seq (St.pandNotS (X := fun σ => decide (lv P σ < 3)) (Y := fun σ => decide (lv P σ % 2 = 1))
    good_taint (by simp) (by simp) (by decide)
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte, AH_three])
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte])) ?_
  refine VP.seq (St.psel selME_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _) ?_
  refine VP.seq (G := St P (EEven P E) _ (1 :: 3 :: aTmp2 :: L3) _ _) ((St.pinv mT2_taint e0_taint (by simp) (by simp) (by simp) (by simp)
    (by intro j hj; mem_cases <;> decide) (by decide) fun σ _ => ?_).mono (fun _ _ h => h)
      fun σ s h => h.sub (L' := 1 :: 3 :: aTmp2 :: L3) (by intro j hj; mem_sub)
        (fun d hd => hd)) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_zero, AH_one, AH_three, mE_eq]
    exact ⟨trivial, trivial, (mE_odd P σ).1, (mE_odd P σ).2⟩
  refine VP.seq (St.peqS (d := sG) (a := 1) (b := aOne) eqG_taint (by simp) (by simp) (by decide) (by decide)
    (by decide) (by decide)) ?_
  refine VP.seq (St.pandS (d := sOk) (a := sGood) (b := sG) (X := fun σ => !decide (lv P σ < 3) && decide (lv P σ % 2 = 1))
    (Y := fun σ => decide ((ivr P.W P.e (mE P σ)).2.1 = 1)) okEven_taint (by simp) (by simp) (by decide)
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte])
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte, AH_one, AH_e, AH_three, mE_eq])) ?_
  refine (St.pcopy d3_taint (by decide) (by simp) (by decide)).mono (fun _ _ h => h) fun σ s h => h.mono
    (fun j hj => ⟨by mem_sub, ?_⟩) (fun j hj => ⟨by mem_sub, ?_⟩)
  · obtain ⟨_, e0, e1, eo⟩ := h.1
    have : dv P σ = (ivr P.W P.e (mE P σ)).2.2.2 := by
      unfold dv; rw [ite_eq_right e0, ite_eq_right e1, ite_eq_right eo]
    rw [this]
    mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte, AH_e, AH_three, mE_eq]
  · obtain ⟨_, e0, e1, eo⟩ := h.1
    have : okv P σ = ((!decide (lv P σ < 3) && decide (lv P σ % 2 = 1)) &&
        decide ((ivr P.W P.e (mE P σ)).2.1 = 1)) := by
      unfold okv; rw [ite_eq_right e0, ite_eq_right e1, ite_eq_right eo]
    rw [this]
    mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte]

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `d` by `e`'s case (`dPart_vp`), and whether it is too small (`small_vp`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

section
variable {P : KP}

theorem St.weaken {E E' : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
    {LS : List Nat} {σ s : State} (h : St P E A L V LS σ s) (he : E σ → E' σ) : St P E' A L V LS σ s :=
  ⟨he h.1, h.2⟩

theorem isa_eq (s : State) : isa.eval .eq s = some s.z := rfl

/-- The branch on a flag of `e`, `d := 1` if it holds. -/
theorem b2n_one {p : Prop} [Decidable p] {z : Bool} (hz : z = decide (b2n (decide p) = 1)) (ht : some z = some true) :
    p := by
  cases z <;> simp_all [b2n]

theorem b2n_zero {p : Prop} [Decidable p] {z : Bool} (hz : z = decide (b2n (decide p) = 1)) (ht : some z = some false) :
    ¬ p := by
  cases z <;> simp_all [b2n]

/-- `d` and its flag, by `e`'s case. -/
theorem dPart_vp [VG.Proof.Rsa.Arm.Keys.InvLaw] {E : State → Prop} : VP (SE P E) dPart (G4 P E) := by
  unfold dPart
  refine VP.seq (St.pisOne isE0_taint (by simp) fun _ _ => by rw [VE_0]; exact b2n_le' _) ?_
  refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by rw [isa_eq, isa_eq, h₁.2, h₂.2]) ?_ ?_
  · refine (dZero_vp (E := E)).mono (fun σ s ⟨⟨h, z⟩, t⟩ => h.weaken fun e => ⟨e, ?_⟩) fun σ s h => h.weaken (·.1)
    rw [VE_0, isa_eq] at *; exact b2n_one z t
  refine VP.mono (F := SE P (fun σ => E σ ∧ P.e ≠ 0)) ?_
    (fun σ s ⟨⟨h, z⟩, t⟩ => h.weaken fun e => ⟨e, by rw [VE_0, isa_eq] at *; exact b2n_zero z t⟩)
    (fun _ _ h => h)
  refine VP.seq (St.pisOne isE1_taint (by simp) fun _ _ => by rw [VE_1]; exact b2n_le' _) ?_
  refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by rw [isa_eq, isa_eq, h₁.2, h₂.2]) ?_ ?_
  · refine (dOne_vp (E := fun σ => E σ ∧ P.e ≠ 0)).mono (fun σ s ⟨⟨h, z⟩, t⟩ => h.weaken fun e => ⟨e, ?_⟩)
      fun σ s h => h.weaken (·.1.1)
    rw [VE_1, isa_eq] at *; exact b2n_one z t
  refine VP.mono (F := SE P (fun σ => (E σ ∧ P.e ≠ 0) ∧ P.e ≠ 1)) ?_
    (fun σ s ⟨⟨h, z⟩, t⟩ => h.weaken fun e => ⟨e, by rw [VE_1, isa_eq] at *; exact b2n_zero z t⟩)
    (fun _ _ h => h)
  refine VP.seq (St.pisOne isEo_taint (by simp) fun _ _ => by rw [VE_o]; exact b2n_le' _) ?_
  refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by rw [isa_eq, isa_eq, h₁.2, h₂.2]) ?_ ?_
  · refine (dOdd_vp (E := E)).mono (fun σ s ⟨⟨h, z⟩, t⟩ => h.weaken fun e => ⟨e.1.1, e.1.2, e.2, ?_⟩)
      fun σ s h => h.weaken (·.1)
    rw [VE_o, isa_eq] at *; exact b2n_one z t
  · refine (dEven_vp (E := E)).mono (fun σ s ⟨⟨h, z⟩, t⟩ => h.weaken fun e => ⟨e.1.1, e.1.2, e.2, ?_⟩)
      fun σ s h => h.weaken (·.1)
    rw [VE_o, isa_eq] at *; exact b2n_zero z t

/-- Whether `d` exists and is too small. -/
def smv (P : KP) (σ : State) : Bool := okv P σ && decide (dv P σ ≤ 2 ^ (8 * P.K))

/-- The flags after `d`. -/
def V5 (P : KP) (σ : State) : Nat → Nat := upd (upd (VE P) sOk (b2n (okv P σ))) sFl (b2n (smv P σ))

/-- After the check of `d`. -/
abbrev G5 (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (fun σ => upd (upd (AS3 P σ) aD (dv P σ)) aC (1 + 2 ^ (8 * P.K))) (aC :: aD :: L3) (V5 P)
    [sFl, sOk, sEo, sE1, sE0]

/-- Whether `d` is too small: Z iff it exists and `d ≤ 2^(8 p_len)`. -/
theorem small_vp {E : State → Prop} (hE : ∀ σ, E σ → In P σ) :
    VP (G4 P E) smallPart (fun σ s => G5 P E σ s ∧ s.z = decide (b2n (smv P σ) = 1)) := by
  simp only [smallPart, seqs, List.cons_append, List.nil_append]
  refine VP.seq (St.pcopy cOne_taint (by decide) (by simp) (by decide)) ?_
  refine VP.seq (St.psetHi (i := fun P => P.K / 4) cHi_taint (by simp) (by decide) (by decide) (by decide)
    (fun σ _ pre => by have := pre.k8; have := pre.k1; simp only [KP.W]; omega_arith)
    fun σ _ pre => ?_) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_one]
    exact Nat.one_lt_two_pow (by have := pre.k1; omega_using [this])
  refine VP.assoc (VP.seq (St.pltS ltSm_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine (VP.block_append (St.pandS (d := sFl) (a := sSm) (b := sOk)
    (X := fun σ => decide (dv P σ < 1 + 2 ^ (8 * P.K))) (Y := fun σ => okv P σ) fl_taint (by simp) (by simp)
    (by decide) (fun σ _ => ?_) (fun σ _ => ?_)) (St.pisOne isFl_taint (by simp) fun σ _ => by
      rw [upd_self]; exact b2n_le' _)).mono (fun _ _ h => h) fun σ s ⟨h, z⟩ => ⟨?_, ?_⟩
  · have k := (hE σ ‹_›).k8
    have e8 : 32 * (P.K / 4) = 8 * P.K := by omega_using [k]
    have o1 : (1 : Nat) % 2 ^ 32 = 1 := by decide
    simp (config := {decide := true}) only [upd, ↓reduceIte, AH_one, e8, o1, Nat.mul_one]
  · simp (config := {decide := true}) only [upd, ↓reduceIte]
  · have k := h.2.1.pre.k8
    have e8 : 32 * (P.K / 4) = 8 * P.K := by omega_using [k]
    refine h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun j hj => ⟨by mem_sub, ?_⟩)
    · have o1 : (1 : Nat) % 2 ^ 32 = 1 := by decide
      mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte, AH_one, e8, o1, Nat.mul_one]
    · have : (decide (dv P σ < 1 + 2 ^ (8 * P.K)) && okv P σ) = smv P σ := by
        unfold smv; rw [Bool.and_comm]; congr 2; exact propext ⟨fun h => by omega_using [h], fun h => by omega_using [h]⟩
      mem_cases <;> simp (config := {decide := true}) only [V5, upd, ↓reduceIte, this]
  · have : (decide (dv P σ < 1 + 2 ^ (8 * P.K)) && okv P σ) = smv P σ := by
      unfold smv; rw [Bool.and_comm]; congr 2; exact propext ⟨fun h => by omega_using [h], fun h => by omega_using [h]⟩
    rw [z]; simp only [upd_self, this]

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `qInv` (`qinv_vp`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

/-- The arrays after the check of `d`. -/
abbrev A5 (P : KP) (σ : State) : Nat → Nat := upd (upd (AS3 P σ) aD (dv P σ)) aC (1 + 2 ^ (8 * P.K))
abbrev L5 : List Nat := aC :: aD :: L3

/-- The flags after `qInv`. -/
def VQ (P : KP) (σ : State) : Nat → Nat :=
  upd (upd (V5 P σ) sPo (b2n (decide (pv P σ % 2 = 1)))) sGq (b2n (decide (qg P σ = 1)))

abbrev KQ (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (fun σ => upd (A5 P σ) aQi (qx P σ)) (aQi :: L5) (VQ P) [sGq, sPo, sFl, sOk, sEo, sE1, sE0]

section
variable {P : KP}

theorem qM_eq (P : KP) (σ : State) :
    (if b2n (!decide (pv P σ < 3) && decide (pv P σ % 2 = 1)) = 0 then 3 else pv P σ) = qM P σ := by
  unfold qM VG.Proof.RsaKeyGen.qModP
  by_cases h3 : pv P σ < 3 <;> by_cases ho : pv P σ % 2 = 1 <;> simp [h3, ho, b2n]

theorem qinv_vp [VG.Proof.Rsa.Arm.Keys.InvLaw] {E : State → Prop} : VP (G5 P E) qinvPart (KQ P E) := by
  simp only [qinvPart, List.cons_append, List.nil_append]
  refine VP.seq (St.pbitOf bitPo_taint (by simp) (by decide)) ?_
  refine VP.assoc (VP.seq (St.pltS ltP3_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine VP.seq (St.pandNotS (X := fun σ => decide (pv P σ < 3)) (Y := fun σ => decide (pv P σ % 2 = 1))
    qg_taint (by simp) (by simp) (by decide)
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte, AH_three, AH_P])
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte, AH_P])) ?_
  refine VP.seq (St.psel selQM_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _) ?_
  refine VP.seq (G := St P E _ (1 :: 3 :: aTmp2 :: L5) _ _) ((St.pinv mT2_taint q0_taint (by simp) (by simp)
    (by simp) (by simp) (by intro j hj; mem_cases <;> decide) (by decide) fun σ _ => ?_).mono (fun _ _ h => h)
      fun σ s h => h.sub (by intro j hj; mem_sub) (fun d hd => hd)) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_zero, AH_one, AH_three, AH_P, qM_eq]
    exact ⟨trivial, trivial, (qM_odd P σ).1, (qM_odd P σ).2.1⟩
  refine VP.seq (St.peqS (d := sGq) (a := 1) (b := aOne) eqGq_taint (by simp) (by simp) (by decide) (by decide)
    (by decide) (by decide)) ?_
  refine (St.pcopy qi_taint (by decide) (by simp) (by decide)).mono (fun _ _ h => h) fun σ s h => h.mono
    (fun j hj => ⟨by mem_sub, ?_⟩) (fun j hj => ⟨by mem_sub, ?_⟩)
  · mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte, AH_Q, AH_three, AH_P, qM_eq]
    rfl
  · mem_cases <;> simp (config := {decide := true}) only [VQ, V5, upd, ↓reduceIte, AH_Q, AH_P, AH_three, AH_one, qM_eq]
    all_goals rfl

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `dP`, `dQ` (`crt_vp`), `n` and the mask (`final_vp`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

section
variable {P : KP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `divisorOf j`: `[aTmp2] := [j]`, or 1 for 0. -/
theorem St.pdivisorOf {j : Nat} (c1 : Cert (eqS sZ j aZero aTmp)) (c2 : Cert (sel aTmp2 j aOne sZ)) (hj : j ∈ L)
    (hZ : aZero ∈ L) (hO : aOne ∈ L) (hT : aTmp ∉ L) (hT2 : j ≠ aTmp2) (hls : sT ∉ LS)
    (hv : ∀ σ, E σ → A σ aZero = 0 ∧ A σ aOne = 1) :
    VP (St P E A L V LS) (divisorOf j)
      (St P E (fun σ => upd (A σ) aTmp2 (if A σ j = 0 then 1 else A σ j)) (aTmp2 :: L)
        (fun σ => upd (V σ) sZ (b2n (decide (A σ j = A σ aZero)))) (sZ :: LS)) := by
  simp only [divisorOf, seqs]
  refine VP.seq (St.peqS c1 hj hZ (by decide) hT hls (by decide)) ?_
  refine (St.psel c2 (by decide) hj hO (Ne.symm hT2) (by decide) (by simp) fun _ _ => by
    rw [upd_self]; exact b2n_le' _).mono (fun _ _ h => h) fun σ s h => h.mono (fun i hi => ⟨hi, ?_⟩)
      (fun d hd => ⟨hd, rfl⟩)
  obtain ⟨z, o⟩ := hv σ h.1
  have e : (if b2n (decide (A σ j = A σ aZero)) = 0 then A σ j else A σ aOne) = (if A σ j = 0 then 1 else A σ j) := by
    rw [z, o]; by_cases h0 : A σ j = 0 <;> simp [h0, b2n]
  rw [upd_self, e]

end

abbrev LQ : List Nat := aQi :: L5

/-- After `dP` and `dQ`. -/
abbrev KC (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (fun σ => upd (upd (upd (A5 P σ) aQi (qx P σ)) aDP (dPv P σ)) aDQ (dQv P σ)) (aDQ :: aDP :: LQ) (VQ P)
    [sGq, sPo, sFl, sOk, sEo, sE1, sE0]

section
variable {P : KP}

theorem crt_vp {E : State → Prop} : VP (KQ P E) crtPart (KC P E) := by
  simp only [crtPart, seqs]
  refine VP.seq (St.pdivisorOf zPm_taint selPm1_taint (by simp) (by simp) (by simp) (by decide) (by decide)
    (by decide) fun σ _ => ?_) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_zero, AH_one]
  refine VP.seq (St.pcopy qdD_taint (by decide) (by simp) (by decide)) ?_
  refine VP.seq (St.pdivBy dvT2_taint hdrQd_taint (by decide) (by simp) (by simp)
    (by intro j hj; mem_cases <;> decide) fun σ _ => ?_) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte]; split <;> omega_arith
  refine VP.seq (G := St P E _ (aDP :: aQd :: aTmp2 :: LQ) _ _) ((St.pcopy dpDr_taint (by decide) (by simp)
    (by decide)).mono (fun _ _ h => h) fun σ s h => h.sub (by intro j hj; mem_sub) (fun d hd => hd)) ?_
  refine VP.seq (St.pdivisorOf zQm_taint selQm1_taint (by simp) (by simp) (by simp) (by decide) (by decide)
    (by decide) fun σ _ => ?_) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_zero, AH_one]
  refine VP.seq (St.pcopy qdD_taint (by decide) (by simp) (by decide)) ?_
  refine VP.seq (St.pdivBy dvT2_taint hdrQd_taint (by decide) (by simp) (by simp)
    (by intro j hj; mem_cases <;> decide) fun σ _ => ?_) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte]; split <;> omega_arith
  refine (St.pcopy dqDr_taint (by decide) (by simp) (by decide)).mono (fun _ _ h => h) fun σ s h => h.mono
    (fun j hj => ⟨by mem_sub, ?_⟩) (fun j hj => ⟨by mem_sub, ?_⟩)
  · mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte, AH_zero, AH_Pm, AH_Qm]
    all_goals rfl
  · mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte]

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `n = p q` (`n_vp`) and the mask of the checks (`mask_vp`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)

/-- The arrays of the key. -/
abbrev AK (P : KP) (σ : State) : Nat → Nat :=
  upd (upd (upd (upd (A5 P σ) aQi (qx P σ)) aDP (dPv P σ)) aDQ (dQv P σ)) aN (nv P σ)
abbrev LK : List Nat := aN :: aDQ :: aDP :: LQ

/-- After `n`. -/
abbrev KN (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (AK P) LK (VQ P) [sGq, sPo, sFl, sOk, sEo, sE1, sE0]

/-- After the mask. -/
abbrev KF (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (AK P) LK (fun σ => upd (fun _ => 0) sMask (b2n (maskv P σ))) [sMask]

section
variable {P : KP}

theorem nv_lt (P : KP) (σ : State) : nv P σ < 2 ^ (16 * P.K) := by
  unfold nv
  rw [show 16 * P.K = 8 * P.K + 8 * P.K by omega_using [], Nat.pow_add]
  exact Nat.mul_lt_mul'' (pv_lt P σ) (qv_lt P σ)

theorem n_vp {E : State → Prop} : VP (KC P E) nPart (KN P E) := by
  have b : ∀ σ, pv P σ < 2 ^ (32 * P.W - 1) := fun σ =>
    Nat.lt_of_lt_of_le (pv_lt P σ) (Nat.pow_le_pow_right (by decide) (by simp only [KP.W]; omega_using []))
  refine (St.pmulFrom myQ_taint mxP_taint maZero_taint nMa_taint St.pcnt8 (n := 8 * P.K)
    (fun σ pre => by have := pre.k1; have := pre.k2; omega_arith)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by decide) (by decide)
    (by intro j hj; mem_cases <;> decide) (by intro j hj; mem_cases <;> decide) fun σ _ => ?_).mono
    (fun _ _ h => h) fun σ s h => h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun d hd => ⟨hd, rfl⟩)
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_zero, AH_mod, AH_P]
    refine ⟨trivial, Nat.two_pow_pos _, b σ, ?_⟩
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by simp only [KP.W]; omega_using [])
  · have phi : (0 + qv P σ % 2 ^ (8 * P.K) * pv P σ) % 2 ^ (32 * P.W - 1) = nv P σ := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (qv_lt P σ), Nat.mul_comm]
      refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (nv_lt P σ) (Nat.pow_le_pow_right (by decide) ?_))
      simp only [KP.W]; omega_using []
    mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte, AH_zero, AH_mod, AH_P, AH_Q, phi]

/-- The mask of the checks. -/
theorem mask_vp {E : State → Prop} : VP (KN P E) maskPart (KF P E) := by
  simp only [maskPart]
  refine VP.assoc (VP.seq (St.pltS ltTop_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine VP.seq (St.pbitOf bitQo_taint (by simp) (by decide)) ?_
  refine VP.assoc (VP.seq (St.pltS ltE3_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine VP.assoc (VP.seq (St.pltS ltEv_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  let T := fun σ : State => decide (nv P σ < 2 ^ (16 * P.K - 1))
  let M1 := fun σ => !T σ && okv P σ
  let M2 := fun σ => M1 σ && decide (qg P σ = 1)
  let M3 := fun σ => M2 σ && decide (pv P σ % 2 = 1)
  let M4 := fun σ => M3 σ && decide (qv P σ % 2 = 1)
  let M5 := fun σ : State => M4 σ && decide (P.e % 2 = 1)
  let E3 := fun _ : State => !decide (P.e < 3) && decide (P.e < 2 ^ 33)
  refine VP.block_append (l₁ := andNotS sMask sTop sOk) (St.pandNotS (X := T) (Y := fun σ => okv P σ) m1_taint
    (by simp) (by simp) (by decide) (fun σ _ => ?_) (fun σ _ => ?_)) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_top]; rfl
  · simp (config := {decide := true}) only [V5, VQ, upd, ↓reduceIte]
  refine VP.block_append (l₁ := andS sMask sMask sGq) (St.pandS (X := M1) (Y := fun σ => decide (qg P σ = 1)) m2_taint
    (by simp) (by simp) (by decide) (fun σ _ => by rw [upd_self]) (fun σ _ => ?_)) ?_
  · simp (config := {decide := true}) only [VQ, upd, ↓reduceIte]
  refine VP.block_append (l₁ := andS sMask sMask sPo) (St.pandS (X := M2) (Y := fun σ => decide (pv P σ % 2 = 1))
    m3_taint (by simp) (by simp) (by decide) (fun σ _ => by rw [upd_self]) (fun σ _ => ?_)) ?_
  · simp (config := {decide := true}) only [VQ, upd, ↓reduceIte]
  refine VP.block_append (l₁ := andS sMask sMask sQo) (St.pandS (X := M3) (Y := fun σ => decide (qv P σ % 2 = 1))
    m4_taint (by simp) (by simp) (by decide) (fun σ _ => by rw [upd_self]) (fun σ _ => ?_)) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_Q]
  refine VP.block_append (l₁ := andS sMask sMask sEo) (St.pandS (X := M4) (Y := fun σ => decide (P.e % 2 = 1))
    m5_taint (by simp) (by simp) (by decide) (fun σ _ => by rw [upd_self]) (fun σ _ => ?_)) ?_
  · simp (config := {decide := true}) only [V5, VQ, VE, upd, ↓reduceIte]
  refine VP.block_append (l₁ := andNotS sE3 sE3 sEv) (St.pandNotS (X := fun _ => decide (P.e < 3))
    (Y := fun _ => decide (P.e < 2 ^ 33)) m6_taint (by simp) (by simp) (by decide) (fun σ _ => ?_) (fun σ _ => ?_)) ?_
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_e, AH_three]
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH_e, AH_c33]
  refine (St.pandS (X := M5) (Y := E3) m7_taint (by simp) (by simp) (by decide)
    (fun σ _ => by simp (config := {decide := true}) only [upd, ↓reduceIte] <;> rfl) (fun σ _ => by rw [upd_self])).mono
    (fun _ _ h => h) fun σ s h => h.mono (fun j hj => ⟨by mem_sub, ?_⟩)
      (fun d hd => ⟨by simp only [List.mem_singleton] at hd; simp [hd], ?_⟩)
  · mem_cases <;> simp (config := {decide := true}) only [upd, ↓reduceIte]
  · simp only [List.mem_singleton] at hd; subst hd
    rw [upd_self, upd_self]
    rfl

end

end VG.Proof.RsaKeyGen.Arm.Key
