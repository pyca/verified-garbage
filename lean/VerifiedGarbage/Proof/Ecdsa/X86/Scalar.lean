module
public import VerifiedGarbage.Proof.Ecdsa.X86.Fixed

import VerifiedGarbage.Proof.Ecdsa.X86.Middle
import VerifiedGarbage.Proof.Ecdsa.X86.SlotOps
import VerifiedGarbage.Proof.Ecdsa.X86.CallWs
public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.Weierstrass.X86.CallOps
import VerifiedGarbage.Proof.Framework.X86.RegUpd

/-!
# ECDSA on x86 (32-bit): the checks, and `s = k⁻¹ (e + r d) mod n`

`checks_ok`: the masks of `d, k ∈ [1, n-1]` and `r ≠ 0` anded into the flag,
the first two by calls of `vg_ec<n>_check_d` and `vg_ec<n>_check_k`
(`rangeCall_ok`).
`scalarOps_ok`: `r`, `d` and `e` enter Montgomery's form modulo `n`, then
`s = k⁻¹ (e + r d)`, with `k⁻¹ R` in `ACC`, and `s` leaves it.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86

open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

/-- A slot apart from the flag word keeps its number. -/
theorem sv_flag {base : Addr} {m m' : Mem} (h : Outside base (c.sl FLAG) 4 m m') (h0 : 0 < c.n)
    (h7 : c.n < 10) (hn : base.toNat + size ≤ 2 ^ 32) {i : Nat} (hi : i < 45) (hif : i ≠ FLAG) :
    wordsVal m' base (c.sl i) c.n = wordsVal m base (c.sl i) c.n := by
  have := sl_apart c hif
  have := sl_le c h7 hi
  exact h.wordsVal (by omega_arith) (by omega_using [hn, this])

/-- `checkRange a` leaves `esp` alone. -/
theorem checkRange_noSp (c : Cfg) (a : Nat) : NoSp (.block (c.checkRange a)) := by
  simp only [NoSp, instrs, Cfg.checkRange, Cfg.ltN, Cfg.nonzero, Cfg.andFlag, List.append_assoc,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range, List.not_mem_nil, or_false]
  rintro i (⟨j, -, rfl | rfl⟩ | rfl | rfl | rfl | ⟨j, -, rfl⟩ | (rfl | rfl | rfl) | rfl | (rfl | rfl | rfl)) <;> rfl

/-- `rangeCall tag a` leaves `esp` alone but for its call, which uses 4 bytes of stack. -/
theorem rangeCall_spOk (c : Cfg) (tag : String) (a : Nat) : SpOk (c.rangeCall tag a) 4 :=
  ⟨checkRange_noSp c a, Nat.le_refl _⟩

/-- `rangeCall tag (c.sl i)`: the flag `&=` the mask of `0 < [i] < [MN]`, by
a call, whose return address is below `esp`, past the working space. -/
theorem rangeCall_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep) {tag : String}
    {i : Nat} (hi : i < 45)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + c.dep)) r)
    (hsp24 : 24 + c.dep ≤ (s.gpr .esp).toNat) :
    WP isa (c.rangeCall tag (c.sl i)) s fun s' =>
      flagW c base s' = flagW c base s &&& mask32 (0 < sv c base s i ∧ sv c base s i < sv c base s MN) ∧
      Keeps [.eax, .ebx, .ecx, .edx] s s' ∧ Unch base ([(c.sl FLAG, 4)] ++ wkW c) s.mem s'.mem := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hf : c.sl FLAG + 4 ≤ size := by have := sl_le c h7 (i := FLAG) (by decide); omega_using [h0, this]
  obtain ⟨hsE, -, -, U₀, -, -⟩ := callEntry_ws hs hst hsp24
  obtain sv0 : ∀ {j}, j < 45 → wordsVal s.callEntry.mem base (c.sl j) c.n = sv c base s j := fun hj =>
    U₀.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; exact Or.inl (by have := sl_le c h7 hj; omega_arith))
      (by have := sl_le c h7 hj; omega_arith)
  obtain flE : flagW c base s.callEntry = flagW c base s := by
    simp only [flagW]
    exact Unch.readW32 U₀ (fun w hw => by
      rw [List.mem_singleton.mp hw]
      exact Or.inl (show c.sl FLAG + 4 ≤ 8192 by have := sl_le c h7 (i := FLAG) (by decide); omega_arith))
      (by have := sl_le c h7 (i := FLAG) (by decide); omega_arith)
  refine WP.mono (WP.callWs hs hst hsp24 ⟨checkRange_noSp c _, Nat.zero_le _⟩ ?_) fun s' ⟨_, q⟩ => q
  refine WP.mono (checkRange_ok c hsE h0 (sl_le c h7 hi) (sl_le c h7 (i := MN) (by decide)) hf)
    fun u ⟨f₁, k₁, O₁⟩ => ?_
  obtain gE : ∀ r, r ∉ [Reg.eax, .ebx, .ecx, .edx] → r ≠ .esp → u.gpr r = s.gpr r := fun r hr he => by
    rw [k₁.1 r hr, State.callEntry_gpr _ he]
  refine ⟨k₁.mono (by decide), ?_, ⟨fun r hr => ?_, by rw [RegUpd.rd_setReg, k₁.2.1, State.callEntry_rd],
      by rw [RegUpd.wr_setReg, k₁.2.2, State.callEntry_wr]⟩, ?_⟩
  · change flagW c base u = _
    rw [f₁, flE, sv0 hi, sv0 (by decide)]
  · by_cases he : r = .esp
    · rw [he, RegUpd.gpr_setReg_self]
    · rw [RegUpd.gpr_setReg_of_ne _ _ he, gE r hr he]
  · refine (U₀.trans O₁.unch).mono fun w hw => ?_
    rcases List.mem_append.mp hw with h | h
    · rw [List.mem_singleton.mp h]; simp [wkW]
    · exact List.mem_append_left _ h

/-- The checks of `d`, `k` and `r`. -/
theorem checks_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hMN : sv c base s MN = c.C.n)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + c.dep)) r)
    (hsp24 : 24 + c.dep ≤ (s.gpr .esp).toNat) :
    WP isa (.seq (c.rangeCall "d" (c.sl D)) (.seq (c.rangeCall "k" (c.sl K)) (.block (c.checkNonzero (c.sl RR))))) s
      fun s' => flagW c base s' = flagW c base s &&&
          mask32 (0 < sv c base s D ∧ sv c base s D < c.C.n) &&&
          mask32 (0 < sv c base s K ∧ sv c base s K < c.C.n) &&& mask32 (sv c base s RR ≠ 0) ∧
        Keeps [.eax, .ebx, .ecx, .edx] s s' ∧ Unch base ([(c.sl FLAG, 4)] ++ wkW c) s.mem s'.mem := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hf : c.sl FLAG + 4 ≤ size := by have := sl_le c h7 (i := FLAG) (by decide); omega_using [h0, this]
  refine WP.seq (WP.mono (rangeCall_ok hc hs (i := D) (by decide) hst hsp24) fun s₁ ⟨f₁, k₁, U₁⟩ => ?_)
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  obtain esp₁ : s₁.gpr .esp = s.gpr .esp := k₁.1 _ (by decide)
  refine WP.seq (WP.mono (rangeCall_ok hc hs₁ (i := K) (by decide)
    (by rw [esp₁, k₁.2.2]; exact hst) (by rw [esp₁]; exact hsp24)) fun s₂ ⟨f₂, k₂, U₂⟩ => ?_)
  obtain hs₂ := hs₁.of_keeps k₂ (by decide)
  refine WP.mono (checkNonzero_ok c hs₂ h0 (sl_le c h7 (i := RR) (by decide)) hf)
    fun s₃ ⟨f₃, k₃, O₃⟩ => ⟨?_, (k₁.trans k₂).trans (k₃.mono (by decide)),
      (U₁.trans (U₂.trans O₃.unch)).mono fun w hw => ?_⟩
  obtain e₁ : ∀ i, i < 45 → i ≠ FLAG → sv c base s₁ i = sv c base s i :=
    fun i hi hif => sv_unch U₁ h7 hn hi (apart_append (apart_flag h0 hif) (apart_wk hi h7))
  obtain e₂ : ∀ i, i < 45 → i ≠ FLAG → wordsVal s₂.mem base (c.sl i) c.n = sv c base s i :=
    fun i hi hif => (sv_unch U₂ h7 hn hi (apart_append (apart_flag h0 hif) (apart_wk hi h7))).trans (e₁ i hi hif)
  rw [f₃, f₂, f₁, e₂ RR (by decide) (by decide), e₁ K (by decide) (by decide),
    e₁ MN (by decide) (by decide), hMN]
  rcases List.mem_append.mp hw with h | h
  · exact h
  rcases List.mem_append.mp h with h | h
  · exact h
  · exact List.mem_append_left _ h

/-- The first three multiplications by `R² mod n`. -/
theorem scalarIn_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hMN : ModOkW c.MN' size c.C.n s.mem base)
    (hr2 : sv c base s R2N = 2 ^ (64 * c.n) * 2 ^ (64 * c.n) % c.C.n) {rest : Prog isa}
    {Q : State → Prop}
    (h : ∀ s', Scr s' base size c.dep → ModOkW c.MN' size c.C.n s'.mem base →
      (∀ r, r ∉ clob → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr →
      Unch base (slW c [RM, DM, EM, TT, SM, SS, TMP] ++ wkW c) s.mem s'.mem →
      sv c base s' RM < c.C.n → sv c base s' DM < c.C.n → sv c base s' EM < c.C.n →
      toM c.C.n (2 ^ (64 * c.n)) (sv c base s' RM) = Fin.ofNat c.C.n (sv c base s RR) →
      toM c.C.n (2 ^ (64 * c.n)) (sv c base s' DM) = Fin.ofNat c.C.n (sv c base s D) →
      toM c.C.n (2 ^ (64 * c.n)) (sv c base s' EM) = Fin.ofNat c.C.n (sv c base s E) →
      WP isa rest s' Q) :
    WP isa (.seq ((Mont.mulCall c.SN (c.sl RM) (c.sl RR) (c.sl R2N)))
      (.seq ((Mont.mulCall c.SN (c.sl DM) (c.sl D) (c.sl R2N)))
      (.seq ((Mont.mulCall c.SN (c.sl EM) (c.sl E) (c.sl R2N))) rest))) s Q := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have hn3 := hc.n_ge
  obtain hr2lt : sv c base s R2N < c.C.n := by rw [hr2]; exact Nat.mod_lt _ (by omega_using [hn3])
  refine WP.seq (WP.mono (slMul_ok (MN'_n c) hc.fn h7 hs (o := RM) (a := RR) (b := R2N) (by decide) (by decide) (by decide) hr2lt) fun s₁ ⟨k₁, lt₁, e₁⟩ => ?_)
  obtain hs₁ := k₁.scr hs
  obtain kN₁ := hMN.keepX86 (j := MN) (by decide) rfl rfl rfl rfl h7 hn k₁ (by decide) (by decide)
  obtain r₁ : sv c base s₁ R2N = sv c base s R2N := sv_keep (MN'_n c) rfl h7 hn k₁ (by decide) (by decide) (by decide)
  obtain d₁ : sv c base s₁ D = sv c base s D := sv_keep (MN'_n c) rfl h7 hn k₁ (by decide) (by decide) (by decide)
  obtain E₁ : sv c base s₁ E = sv c base s E := sv_keep (MN'_n c) rfl h7 hn k₁ (by decide) (by decide) (by decide)
  refine WP.seq (WP.mono (slMul_ok (MN'_n c) hc.fn h7 hs₁ (o := DM) (a := D) (b := R2N) (by decide) (by decide) (by decide) (by rw [r₁]; exact hr2lt)) fun s₂ ⟨k₂, lt₂, e₂⟩ => ?_)
  obtain hs₂ := k₂.scr hs₁
  obtain kN₂ := kN₁.keepX86 (j := MN) (by decide) rfl rfl rfl rfl h7 hn k₂ (by decide) (by decide)
  obtain r₂ : sv c base s₂ R2N = sv c base s R2N :=
    (sv_keep (MN'_n c) rfl h7 hn k₂ (by decide) (by decide) (by decide)).trans r₁
  obtain E₂ : sv c base s₂ E = sv c base s E :=
    (sv_keep (MN'_n c) rfl h7 hn k₂ (by decide) (by decide) (by decide)).trans E₁
  obtain rm₂ : sv c base s₂ RM = sv c base s₁ RM := sv_keep (MN'_n c) rfl h7 hn k₂ (by decide) (by decide) (by decide)
  refine WP.seq (WP.mono (slMul_ok (MN'_n c) hc.fn h7 hs₂ (o := EM) (a := E) (b := R2N) (by decide) (by decide) (by decide) (by rw [r₂]; exact hr2lt)) fun s₃ ⟨k₃, lt₃, e₃⟩ => ?_)
  obtain rm₃ : sv c base s₃ RM = sv c base s₁ RM :=
    (sv_keep (MN'_n c) rfl h7 hn k₃ (by decide) (by decide) (by decide)).trans rm₂
  obtain dm₃ : sv c base s₃ DM = sv c base s₂ DM := sv_keep (MN'_n c) rfl h7 hn k₃ (by decide) (by decide) (by decide)
  refine h s₃ (k₃.scr hs₂) (kN₂.keepX86 (j := MN) (by decide) rfl rfl rfl rfl h7 hn k₃ (by decide) (by decide))
    (fun r hr => by rw [k₃.gpr r hr, k₂.gpr r hr, k₁.gpr r hr]) (by rw [k₃.rd, k₂.rd, k₁.rd])
    (by rw [k₃.wr, k₂.wr, k₁.wr]) ?_ (by rw [rm₃]; exact lt₁) (by rw [dm₃]; exact lt₂) lt₃
    (by rw [rm₃, toM_r2 hnR (by rw [e₁, hr2])])
    (by rw [dm₃, toM_r2 hnR (by rw [e₂, r₁, hr2]), d₁])
    (by rw [toM_r2 hnR (by rw [e₃, r₂, hr2]), E₂])
  exact ((unch_slots (MN'_n c) rfl k₁.unch (l := [RM, DM, EM, TT, SM, SS, TMP]) (by simp) (by simp)).trans
    ((unch_slots (MN'_n c) rfl k₂.unch (l := [RM, DM, EM, TT, SM, SS, TMP]) (by simp) (by simp)).trans
    (unch_slots (MN'_n c) rfl k₃.unch (l := [RM, DM, EM, TT, SM, SS, TMP]) (by simp) (by simp)))).mono fun w hw => by
      simpa only [List.mem_append, or_self] using hw

/-- The rest of the field operations: `s`, left Montgomery's form. -/
theorem scalarOut_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hMN : ModOkW c.MN' size c.C.n s.mem base) (hone : sv c base s ONE = 1)
    (hdm : sv c base s DM < c.C.n) (hem : sv c base s EM < c.C.n)
    {rest : Prog isa} {Q : State → Prop}
    (h : ∀ s', Scr s' base size c.dep → (∀ r, r ∉ clob → s'.gpr r = s.gpr r) → s'.rd = s.rd →
      s'.wr = s.wr →
      Unch base (slW c [RM, DM, EM, TT, SM, SS, TMP] ++ wkW c) s.mem s'.mem →
      sv c base s' SS < c.C.n →
      Fin.ofNat c.C.n (sv c base s' SS) = toM c.C.n (2 ^ (64 * c.n)) (sv c base s ACC) *
        (toM c.C.n (2 ^ (64 * c.n)) (sv c base s RM) * toM c.C.n (2 ^ (64 * c.n)) (sv c base s DM) +
          toM c.C.n (2 ^ (64 * c.n)) (sv c base s EM)) →
      WP isa rest s' Q) :
    WP isa (.seq ((Mont.mulCall c.SN (c.sl TT) (c.sl RM) (c.sl DM)))
      (.seq (Mont.addCall c.SN (c.sl TT) (c.sl TT) (c.sl EM))
      (.seq ((Mont.mulCall c.SN (c.sl SM) (c.sl ACC) (c.sl TT)))
      (.seq ((Mont.mulCall c.SN (c.sl SS) (c.sl SM) (c.sl ONE))) rest)))) s Q := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have hn3 := hc.n_ge
  refine WP.seq (WP.mono (slMul_ok (MN'_n c) hc.fn h7 hs (o := TT) (a := RM) (b := DM) (by decide) (by decide) (by decide) hdm) fun s₁ ⟨k₁, lt₁, e₁⟩ => ?_)
  have hs₁ := k₁.scr hs
  have kN₁ := hMN.keepX86 (j := MN) (by decide) rfl rfl rfl rfl h7 hn k₁ (by decide) (by decide)
  have em₁ : sv c base s₁ EM = sv c base s EM := sv_keep (MN'_n c) rfl h7 hn k₁ (by decide) (by decide) (by decide)
  refine WP.seq (WP.mono (slAdd_ok (MN'_n c) hc.fn h7 hs₁ (o := TT) (a := TT) (b := EM) (by decide) (by decide) (by decide) (by rw [em₁]; omega_using [hem, lt₁])) fun s₂ ⟨k₂, e₂⟩ => ?_)
  have hs₂ := k₂.scr hs₁
  have kN₂ := kN₁.keepX86 (j := MN) (by decide) rfl rfl rfl rfl h7 hn k₂ (by decide) (by decide)
  have acc₂ : sv c base s₂ ACC = sv c base s ACC := by
    rw [sv_keep (MN'_n c) rfl h7 hn k₂ (by decide) (by decide) (by decide),
      sv_keep (MN'_n c) rfl h7 hn k₁ (by decide) (by decide) (by decide)]
  have one₂ : sv c base s₂ ONE = 1 := by
    rw [sv_keep (MN'_n c) rfl h7 hn k₂ (by decide) (by decide) (by decide),
      sv_keep (MN'_n c) rfl h7 hn k₁ (by decide) (by decide) (by decide), hone]
  have tt₂ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₂ TT) =
      toM c.C.n (2 ^ (64 * c.n)) (sv c base s RM) * toM c.C.n (2 ^ (64 * c.n)) (sv c base s DM) +
        toM c.C.n (2 ^ (64 * c.n)) (sv c base s EM) := by
    rw [e₂, toM_add, toM_mul hnR e₁, em₁]
  have ttlt : sv c base s₂ TT < c.C.n := by rw [e₂]; exact Nat.mod_lt _ (by omega_using [hdm])
  refine WP.seq (WP.mono (slMul_ok (MN'_n c) hc.fn h7 hs₂ (o := SM) (a := ACC) (b := TT) (by decide) (by decide) (by decide) ttlt) fun s₃ ⟨k₃, _, e₃⟩ => ?_)
  have hs₃ := k₃.scr hs₂
  have kN₃ := kN₂.keepX86 (j := MN) (by decide) rfl rfl rfl rfl h7 hn k₃ (by decide) (by decide)
  have one₃ : sv c base s₃ ONE = 1 :=
    (sv_keep (MN'_n c) rfl h7 hn k₃ (by decide) (by decide) (by decide)).trans one₂
  refine WP.seq (WP.mono (slMul_ok (MN'_n c) hc.fn h7 hs₃ (o := SS) (a := SM) (b := ONE) (by decide) (by decide) (by decide) (by omega_using [hn3, one₃])) fun s₄ ⟨k₄, lt₄, e₄⟩ => ?_)
  refine h s₄ (k₄.scr hs₃) (fun r hr => by rw [k₄.gpr r hr, k₃.gpr r hr, k₂.gpr r hr, k₁.gpr r hr])
    (by rw [k₄.rd, k₃.rd, k₂.rd, k₁.rd]) (by rw [k₄.wr, k₃.wr, k₂.wr, k₁.wr]) ?_ lt₄ ?_
  · exact (((unch_slots (MN'_n c) rfl k₁.unch (l := [RM, DM, EM, TT, SM, SS, TMP]) (by simp) (by simp)).trans
      (unch_slots (MN'_n c) rfl k₂.unch (l := [RM, DM, EM, TT, SM, SS, TMP]) (by simp) (by simp))).trans
      ((unch_slots (MN'_n c) rfl k₃.unch (l := [RM, DM, EM, TT, SM, SS, TMP]) (by simp) (by simp)).trans
      (unch_slots (MN'_n c) rfl k₄.unch (l := [RM, DM, EM, TT, SM, SS, TMP]) (by simp) (by simp)))).mono fun w hw => by
        simpa only [List.mem_append, or_self] using hw
  · rw [toM_one_mul hnR (by rw [e₄, one₃]), toM_mul hnR e₃, acc₂, tt₂]

end VG.Proof.Ecdsa.X86
