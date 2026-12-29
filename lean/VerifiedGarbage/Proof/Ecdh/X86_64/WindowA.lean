module

public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WindowGeneral
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinLoop
import VerifiedGarbage.Proof.Weierstrass.JacMadd

/-!
# ECDH on x86-64 by the window method for any `a`

`Cfg.mulQA` (`Impl/Ecdh/X86_64.lean`) computes `[d]P` by the window method for
any `a` (`WinCfg.windowA`: signed 4-bit windows, the Jacobian doubling for any
`a` and the complete addition), the curves whose `a` is not `-3` (the
Brainpool curves'), whose verification computes `[v]Q` the same way. As
emitted, the windows are one function, `vg_<curve>_window`, that both call
(`Cfg.winACall`); the proofs run the configuration without `fns`, where they
are inline.

* `winMulA_ok`: `k + offset J`, its bits, then the windows, from a slot `ks`;
* `mulPowA_ok`, `mulQA_ok`: `[d]P` by `mulQA` (after `maskK`), then `Z^(p-2)`,
  as `mulPow_ok`'s window method;
* `exchangeA_ok`: `vg_ecdh_<curve>` by `mulQA` (`exchangeWith_ok`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64
open VG.Impl.Ecdh.X86_64 (PX PY BP)

variable {c : Cfg}

/-- ECDH's window configuration (`winQ`), but with `3 b R mod p` (`B3P`) in its
addition's `b3`, as the complete addition for any `a` reads it. -/
abbrev winQA (c : Cfg) : WinCfg := c.winCfg PX PY B3P

/-- The indices of the slots it reads only. -/
def roIA : List Nat := [AP, B3P, ZERO, PX, PY, ONEP]

theorem winSlotsA_eq (c : Cfg) : winSlots (winQA c) = (roIA ++ otherI ++ tblI).map c.sl := by
  rw [winSlots, show winTblSlots (winQA c) = winTblSlots (winQ c) from rfl, winTblSlots_eq,
    List.map_append, List.map_append]; rfl

/-- It writes what `winQ` writes. -/
theorem winWA_eq (c : Cfg) : winW (winQA c) = slW c (otherI ++ tblI ++ [TMP]) := winW_eq c

theorem winIdxA_lt : ∀ i ∈ roIA ++ otherI ++ tblI, i < 108 ∧ i ≠ MP ∧ i ≠ TMP := by decide

theorem winLayQA (hc : BaseCfgOk c) (h9 : c.n ≤ 9) : WinLay (winQA c) wide := by
  have hn := hc.n0
  have hJ : (winQA c).J = c.winJ := rfl
  obtain hJle : c.winJ ≤ 16 * c.n + 1 := by
    unfold Cfg.winJ; have := hc.len_hi; have := hc.nbits_le; omega_arith
  obtain hJ1 : 1 ≤ c.winJ := by unfold Cfg.winJ; omega_arith
  have hb : (winQA c).bits = c.sl WB := rfl
  have hK : (winQA c).tbl = c.sl WT := rfl
  have hMn : (winQA c).M.n = c.n := rfl
  refine ⟨?_, ?_, ?_, ?_, hn, ⟨by omega_arith, by omega_arith⟩, ?_, ?_⟩
  · rw [winSlotsA_eq]; exact lay_win (winN_wide h9) rfl rfl rfl winIdxA_lt
  · exact map_sl_disj hn (l₁ := roIA) (l₂ := otherI) (by decide)
  · exact map_sl_nodup hn (l := otherI) (by decide)
  · intro x hx
    obtain hx' : x ∈ (roIA ++ otherI).map c.sl := by rw [List.map_append]; exact hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
    obtain key : ∀ i ∈ roIA ++ otherI, i < WT := by decide
    have := key i hi
    rw [hK, hMn]; exact Or.inl (sl_lt c this)
  · rw [hb, hJ]; simp (disch := sl_ne) only [sl_eq]; show 64 + 8 * c.n * 73 + _ ≤ 8192
    have : 8 * c.n * 73 ≤ 8 * 9 * 73 := Nat.mul_le_mul_right _ (by omega_arith)
    omega_arith
  · intro w hw
    rw [winWA_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [hb, hJ]
    obtain key : ∀ i ∈ otherI ++ tblI ++ [TMP], i < WB ∨ WT ≤ i := by decide
    rcases key i hi with h | h
    · by_cases h6 : i = TMP ∧ c.n = 6
      · obtain ⟨rfl, h6⟩ := h6
        refine Or.inl ?_
        dsimp only
        rw [sl_eq' c TMP, ix_tmp6 c h6]
        simp (disch := sl_ne) only [sl_eq]
        show 64 + 8 * c.n * 73 + 4 * c.winJ ≤ 64 + 8 * c.n * 83
        have : 8 * c.n * 83 = 8 * c.n * 73 + 80 * c.n := by omega_arith
        omega_arith
      · exact Or.inr (sl_lt c h (by
          by_cases ht : i = TMP
          · exact .inr (.inr ⟨fun e => h6 ⟨ht, e⟩, by decide⟩)
          · exact .inl ht))
    · refine Or.inl ?_
      have := Nat.mul_le_mul_left (8 * c.n) h
      dsimp only
      simp (disch := sl_ne) only [sl_eq]
      show 64 + 8 * c.n * 73 + 4 * c.winJ ≤ 64 + 8 * c.n * i
      have : 8 * c.n * 84 ≤ 8 * c.n * i := this
      have : 8 * c.n * 84 = 8 * c.n * 73 + 88 * c.n := by omega_arith
      omega_arith

theorem winXQA (hc : BaseCfgOk c) (h9 : c.n ≤ 9) : WinX (winQA c) wide where
  n := by show 1 ≤ c.n ∧ c.n ≤ 9; exact ⟨hc.n0, h9⟩
  tbl := by
    show c.sl WT < 2 ^ 31
    simp (disch := sl_ne) only [sl_eq]; unfold WT; have : 8 * c.n * 84 ≤ 8 * 9 * 84 := Nat.mul_le_mul_right _ (by omega_arith); omega_arith
  exy := by show c.sl TY = c.sl TX + 8 * c.n; simp (disch := sl_ne) only [sl_eq]; unfold TX TY; omega_arith
  exz := by show c.sl TZ = c.sl TX + 16 * c.n; simp (disch := sl_ne) only [sl_eq]; unfold TX TZ; omega_arith
  etbl := by show c.sl TX + 24 * c.n ≤ c.sl WT; simp (disch := sl_ne) only [sl_eq]; unfold TX WT; omega_arith

theorem winMulA_ok (hc : BaseCfgOk c) (h9 : c.n ≤ 9) (hC : Law c.C) {base : Addr} {s : State}
    (hs : Scr s base wide) {g : Reg → BitVec 64} (F : Fixed c base g s.mem)
    {P : Point c.C} (hP : onCurve c.C P = true) (hpx : sv c base s PX < c.C.p) (hpy : sv c base s PY < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
      (tmv c.C c.n base s (c.sl ONEP)) P) {ks : Nat} (hks : ks < 45)
    (hk8 : sv c base s ks < 2 ^ c.nbits) {rest : Prog isa} {R : State → Prop}
    (h : ∀ s', WinMulPost c base P (sv c base s ks) s s' → WP isa rest s' R) (hnc : Mont.callOf c.MH = none)
    (hkT : ks ≠ TMP := by decide) :
    WP isa (.seq (.seq (c.winPrep (c.sl ks))
      (WinCfg.windowA (winQA c) (c.mont (3 * c.C.b)) c.addCompleteFn).inline) rest) s R := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain hrec : wordsVal s.mem base (c.sl ks) c.n + 8 * geom c.winJ < 16 ^ c.winJ := recode_lt_bits hk8
  obtain hJle : c.winJ ≤ 16 * c.n + 1 := by
    unfold Cfg.winJ; have := hc.len_hi; have := hc.nbits_le; omega_arith
  obtain hWK : c.sl WK + 16 * c.n ≤ wide := by
    have := sl_le_win c h9 (i := WK + 1) (by decide)
    simp (disch := sl_ne) only [sl_eq] at this ⊢; rw [Nat.mul_add] at this; omega_arith
  obtain hKW := sl_lt c (show ks < WK by unfold WK; omega_arith) (.inl hkT)
  obtain h16 : (16 : Nat) ^ c.winJ ≤ 2 ^ (64 * (c.n + 1)) := by
    rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  have hJ : (winQA c).J = c.winJ := rfl
  have hK : c.winK = c.sl WK := rfl
  have hB : c.winBits = c.sl WB := rfl
  obtain e82 : c.sl WK + 16 * c.n = c.sl WB := by simp (disch := sl_ne) only [sl_eq]; unfold WK WB; omega_arith
  obtain h4 := (hc.inv (by omega_arith)).1
  obtain hB8 : c.sl WB + 64 * (c.n + 1) ≤ c.sl WB + 80 * c.n := by omega_arith
  obtain hBs : c.sl WB + 80 * c.n ≤ wide := by
    have := sl_le_win c h9 (i := WB + 9) (by decide)
    simp (disch := sl_ne) only [sl_eq] at this ⊢; rw [Nat.mul_add] at this; omega_arith
  rw [Cfg.winPrep]
  refine WP.seq (WP.seq (WP.seq ?_))
  rw [hK, offset_eq]
  refine WP.mono (addConst_ok hs (n := c.n) (src := c.sl ks) (dst := c.sl WK)
    (c := 8 * geom c.winJ) h0 (sl_leW c h7 hks) (by omega_arith)
    (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hB]
  refine WP.mono (bits_ok hs₁ (n := c.n + 1) (src := c.sl WK) (dst := c.sl WB) (by omega_arith) (by omega_arith)
    (by omega_arith) (by omega_arith) (Or.inl (by omega_arith))) fun s₂ ⟨b₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [e₁] at b₂
  obtain U₂ : Unch base (winX c) s.mem s₂.mem :=
    ((O₁.mono (o' := c.sl WK) (n' := 16 * c.n) (Nat.le_refl _) (by omega_arith)).unch.trans
      ((O₂.mono (o' := c.sl WB) (n' := 80 * c.n) (Nat.le_refl _) (by omega_arith)).unch)).mono
      (by intro w hw; simpa [winX, hK, hB] using hw)
  obtain F₂ := F.unch h7 hn fixedOk_winX U₂
  obtain e₂ : ∀ {i}, i < 45 → sv c base s₂ i = sv c base s i := fun hi =>
    sv_unch U₂ h7 hn hi (apart_winX hi)
  obtain hM₂ := modPW_of hc F₂.mp
  obtain tv : ∀ {i}, i < 45 → tmv c.C c.n base s₂ (c.sl i) = tmv c.C c.n base s (c.sl i) := fun hi => by
    show toM _ _ (sv c base s₂ _) = toM _ _ (sv c base s _); rw [e₂ hi]
  obtain hF : WinFixedA (winQA c) c.C base s₂ P (wordsVal s.mem base (c.sl ks) c.n + 8 * geom c.winJ) := by
    refine ⟨?_, ?_, fun x hx => ?_, F₂.zero, ?_, fun t ht => ?_⟩
    · show toM _ _ (wordsVal s₂.mem _ (c.sl AP) c.n) = _; rw [F₂.ap]; exact toM_cmont hc _
    · show toM _ _ (wordsVal s₂.mem _ (c.sl B3P) c.n) = _; rw [F₂.b3p]; exact toM_cmont hc _
    · simp only [winRo, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lt_of_eq_of_lt F₂.ap (hmont _)
      · exact lt_of_eq_of_lt F₂.b3p (hmont _)
      · exact lt_of_eq_of_lt F₂.zero (by omega_arith)
      · exact lt_of_eq_of_lt (e₂ (i := PX) (by decide)) hpx
      · exact lt_of_eq_of_lt (e₂ (i := PY) (by decide)) hpy
      · exact lt_of_eq_of_lt F₂.onep (Nat.mod_lt _ (by omega_arith))
    · show Rep _ (tmv c.C c.n base s₂ (c.sl PX)) (tmv c.C c.n base s₂ (c.sl PY))
        (tmv c.C c.n base s₂ (c.sl ONEP)) P
      rw [tv (by decide), tv (by decide), tv (by decide)]; exact hrep
    · rw [hJ] at ht
      exact b₂ t (by omega_arith)
  refine WP.mono (windowA_ok (winLayQA hc h9) (winXQA hc h9) hpR hC hP hc.p_lt (hmont 1)
    (show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 by rw [toM_cmont hc]; rfl) hs₂ (hM₂.inl c.hot) hF
    (by rw [hJ]; exact hrec) (Nat.le_add_left _ _) (hmont _) (toM_cmont hc _) (fprogB_noCalls hc.mh_fn hnc _)) fun s₃ ⟨K₃, U₃, M₃, L₃, R₃⟩ => h s₃ ?_
  rw [winWA_eq] at U₃
  rw [hJ, Nat.add_sub_cancel] at R₃
  obtain c₁ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [powClob, clob]
    · exact mem_powClob_of_clob (r8_mem_clob _)
  obtain c₂ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
  exact ⟨hs₂.of_keepRegs K₃ (rdi_not_powClob _), ((k₁.mono c₁).trans (k₂.mono c₂)).trans K₃,
    U₂.trans U₃, M₃.of_inl, L₃, R₃⟩

/-- `winACall` is `winABody` in a configuration without `fns`. -/
theorem winACall_eq (hf : c.fns = none) : Impl.Ecdh.X86_64.Cfg.winACall c = Impl.Ecdh.X86_64.Cfg.winABody c := by
  simp only [Impl.Ecdh.X86_64.Cfg.winACall, hf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- `[k]P`, for `k` at `K`, by the window method for any `a` (`mulQA`), then
`Z^(p-2)`: `mulPow_ok`'s window method, with `winMulA_ok`. -/
theorem mulPowA_ok (hc : BaseCfgOk c) (hC : Law c.C) (h9 : c.n ≤ 9) (hnc : Mont.callOf c.MH = none)
    (hf : c.fns = none) {base : Addr} {s : State} (hs : Scr s base wide)
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem)
    {P : Point c.C} (hP : onCurve c.C P = true) (hpx : sv c base s PX < c.C.p) (hpy : sv c base s PY < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
      (tmv c.C c.n base s (c.sl ONEP)) P)
    {k : Nat} (hk : sv c base s K = k) (hk8 : k < 2 ^ (8 * c.C.len))
    {rest : Prog isa} {R : State → Prop} (h : ∀ s', MulPost c base P k s s' → WP isa rest s' R) :
    WP isa (.seq (Impl.Ecdh.X86_64.Cfg.mulQA c).inline (.seq c.pPow.inline rest)) s R := by
  have h7 := hc.n10
  have hn := hs.nowrap
  unfold Impl.Ecdh.X86_64.Cfg.mulQA
  rw [winACall_eq hf]
  refine WP.seq (WP.seq (WP.mono (maskK_ok hc hs (hk ▸ hk8)) fun s₁ ⟨hs₁, k₁, e₁, U₁⟩ => ?_))
  obtain F₁ := F.unch h7 hn (fixedOk_slW (l := [K]) (by decide)) U₁
  obtain v₁ : ∀ {i}, i < 45 → i ≠ K → sv c base s₁ i = sv c base s i := fun hi hne =>
    sv_unch U₁ h7 hn hi (apart_slW (by simpa using hne))
  obtain tv₁ : ∀ {i}, i < 45 → i ≠ K → tmv c.C c.n base s₁ (c.sl i) = tmv c.C c.n base s (c.sl i) :=
    fun hi hne => by show toM _ _ (sv c base s₁ _) = toM _ _ (sv c base s _); rw [v₁ hi hne]
  refine WP.seq_iff.mp (winMulA_ok hc h9 hC hs₁ F₁ hP
    (by rw [v₁ (by decide) (by decide)]; exact hpx) (by rw [v₁ (by decide) (by decide)]; exact hpy)
    (by rw [tv₁ (by decide) (by decide), tv₁ (by decide) (by decide), tv₁ (by decide) (by decide)]; exact hrep)
    (ks := K) (by decide) (by rw [e₁]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))) (fun s₃ W => ?_) hnc)
  obtain rz₃ : wordsVal s₃.mem base (c.sl RZ) c.n < c.C.p := W.lt _ (by simp)
  refine WP.seq (WP.mono (pPow_ok hc (W.scr : Scr s₃ base wide) (modP_of hc W.mod.val) rz₃) fun s₄ ⟨K₄, U₄, lt₄, v₄⟩ => h s₄ ?_)
  obtain r₄ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → sv c base s₄ i = sv c base s₃ i := fun hi h₁ =>
    sv_unch U₄ h7 hn hi (apart_pwW hi h₁)
  refine ⟨W.scr.of_keepRegs K₄ (rdi_not_invClob _), fun r hr => ?_, by rw [K₄.rd, W.keep.rd, k₁.rd],
    by rw [K₄.wr, W.keep.wr, k₁.wr], ((U₁.trans W.unch).trans U₄).mono ?_, fun hlt => ?_, lt₄, ?_, ?_⟩
  · rw [K₄.gpr r hr, W.keep.gpr r (fun h => hr (mem_invClob_of_powClob h)),
      k₁.gpr r (fun h => hr (by
        rw [List.mem_singleton.mp h]
        exact mem_invClob_of_powClob (mem_powClob_of_clob (r8_mem_clob _))))]
  · intro w hw
    refine List.mem_append_left _ ?_
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (List.mem_append_right _ (slW_mono (by decide) hw))
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (List.mem_append_left _ hw)
        · exact List.mem_append_left _ (List.mem_append_right _ (slW_mono (by decide) hw))
    · exact List.mem_append_right _ hw
  · show Rep _ (toM _ _ (sv c base s₄ RX)) (toM _ _ (sv c base s₄ RY)) (toM _ _ (sv c base s₄ RZ)) _
    rw [r₄ (i := RX) (by decide) (by decide), r₄ (i := RY) (by decide) (by decide),
      r₄ (i := RZ) (by decide) (by decide)]
    have hq := W.q
    rw [e₁, hk, Nat.mod_eq_of_lt hlt] at hq
    exact hq
  · show _ = toM _ _ (sv c base s₄ RZ) ^ _
    rw [r₄ (i := RZ) (by decide) (by decide)]
    exact v₄
  · rw [r₄ (i := RZ) (by decide) (by decide)]; exact rz₃

theorem mulQA_ok (hc : BaseCfgOk c) (hC : Law c.C) (h9 : c.n ≤ 9) (hnc : Mont.callOf c.MH = none)
    (hf : c.fns = none) : MulOk c (Impl.Ecdh.X86_64.Cfg.mulQA c) (mulQW c) :=
  fun hs _ F _ _ hP hpx hpy hrep _ _ _ _ hk hk8 _ _ _ h =>
    mulPowA_ok hc hC h9 hnc hf hs F hP hpx hpy hrep hk hk8 fun s' L =>
      h s' ⟨L.scr, L.rd, L.wr, L.unch,
        fun _ hn => L.q (Nat.lt_of_lt_of_le hn hc.n_bits), L.acc_lt, L.acc, L.rz_lt⟩

/-- `vg_ecdh_<curve>` by the window method for any `a` (`mulQA_ok`). -/
theorem exchangeA_ok (hc : BaseCfgOk c) (hC : Law c.C) (h9 : c.n ≤ 9) (hnc : Mont.callOf c.MH = none)
    (hf : c.fns = none) {s₀ : State} (hp : EPre c s₀)
    (hx : exchangeTailX (Impl.Ecdh.X86_64.Cfg.exchangeA c).inline = true)
    (hci : CheckInl c false := by first | rfl | decide | (cases ‹Bool› <;> decide)) :
    WP isa (Impl.Ecdh.X86_64.Cfg.exchangeA c).inline s₀ fun s' =>
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s₀.gpr r) ∧ EPost c s₀ s' :=
  exchangeWith_ok hc hC (mulQA_ok hc hC h9 hnc hf) (mulQ_w hc) hp false hx hci

end VG.Proof.Ecdh.X86_64
