module

-- separate module: `vg_<curve>_mul` by windows for `a = 0` or `-3` (secp256k1's, P-192's), which only those curves' proofs use
public import VerifiedGarbage.Proof.Ecdh.X86_64.Window
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Window0
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Window3
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Proof.Ecdh.X86_64.MulOk
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinLoop
import VerifiedGarbage.Proof.Framework.X86_64.Spill
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.BytesLen

/-!
# `vg_<curve>_mul` by windows for `a = 0` on x86-64

`Cfg.mulBodyW` (`Impl/Ecdsa/X86_64.lean`) copies `Q` (in `R`'s first two
slots) to `ACC` and `EM`, recodes `k` (`winPrep`) and runs `WinCfg.window0`
on `Q` (`winM`: ECDH's window configuration but for the point). Its proof
(`mulBodyW_ok`) is the brainpool verifier's window method's (`winMulA_ok`,
`Proof/Ecdsa/Verify/X86_64/CombGeneral.lean`) with `window0_ok` in place of
`windowA_ok`; `Cfg.mulFnWP` keeps the callee-saved registers in the table of
`k`'s bits, which the window method does not use (`mulFnW_ok`, as
`mulBaseFn_ok` keeps them in its slots).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdh.X86_64
open VG.Impl.Ecdh.X86_64 (PX PY BP)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

variable {c : Cfg}

/-! ## The window configuration -/

/-- `vg_<curve>_mul`'s window configuration: `Q` at `ACC`, `EM`, `ONEP`. -/
abbrev winM (c : Cfg) : WinCfg := c.mulWinCfg

/-- The indices of the slots it reads only. -/
def roIM : List Nat := [AP, B3P, ZERO, ACC, EM, ONEP]

theorem winSlotsM_eq (c : Cfg) : winSlots (winM c) = (roIM ++ otherI ++ tblI).map c.sl := by
  rw [winSlots, show winTblSlots (winM c) = winTblSlots (winQ c) from rfl, winTblSlots_eq,
    List.map_append, List.map_append]; rfl

/-- It writes what `winQ` writes. -/
theorem winWM_eq (c : Cfg) : winW (winM c) = slW c (otherI ++ tblI ++ [TMP]) := winW_eq c

theorem winIdxM_lt : ∀ i ∈ roIM ++ otherI ++ tblI, i < 108 ∧ i ≠ MP ∧ i ≠ TMP := by decide

theorem winLayM (hc : BaseCfgOk c) (h4 : c.n = 4) : WinLay (winM c) size := by
  have hn := hc.n0
  have h9 : c.n ≤ 9 := by omega_arith
  have hJ : (winM c).J = c.winJ := rfl
  obtain hJle : c.winJ ≤ 16 * c.n + 1 := by
    unfold Cfg.winJ; have := hc.len_hi; have := hc.nbits_le; omega_arith
  obtain hJ1 : 1 ≤ c.winJ := by unfold Cfg.winJ; omega_arith
  have hb : (winM c).bits = c.sl WB := rfl
  have hK : (winM c).tbl = c.sl WT := rfl
  have hMn : (winM c).M.n = c.n := rfl
  refine ⟨?_, ?_, ?_, ?_, hn, ⟨by omega_arith, by omega_arith⟩, ?_, ?_⟩
  · rw [winSlotsM_eq]; exact lay_win (by show _ ≤ 6784; omega_arith) rfl rfl rfl winIdxM_lt
  · exact map_sl_disj hn (l₁ := roIM) (l₂ := otherI) (by decide)
  · exact map_sl_nodup hn (l := otherI) (by decide)
  · intro x hx
    obtain hx' : x ∈ (roIM ++ otherI).map c.sl := by rw [List.map_append]; exact hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
    obtain key : ∀ i ∈ roIM ++ otherI, i < WT := by decide
    have := key i hi
    rw [hK, hMn]; exact Or.inl (sl_lt c this)
  · rw [hb, hJ]; simp (disch := sl_ne) only [sl_eq]; unfold WB; show _ ≤ 6784
    rw [h4]; omega_arith
  · exact (winLayQ hc h9).bits_w

theorem winXM (hc : BaseCfgOk c) (h4 : c.n = 4) : WinX (winM c) size where
  n := by show 1 ≤ c.n ∧ c.n ≤ 9; exact ⟨hc.n0, by omega_arith⟩
  tbl := by
    show c.sl WT < 2 ^ 31
    simp (disch := sl_ne) only [sl_eq]; unfold WT; have : 8 * c.n * 84 ≤ 8 * 9 * 84 := Nat.mul_le_mul_right _ (by omega_arith); omega_arith
  exy := by show c.sl TY = c.sl TX + 8 * c.n; simp (disch := sl_ne) only [sl_eq]; unfold TX TY; omega_arith
  exz := by show c.sl TZ = c.sl TX + 16 * c.n; simp (disch := sl_ne) only [sl_eq]; unfold TX TZ; omega_arith
  etbl := by show c.sl TX + 24 * c.n ≤ c.sl WT; simp (disch := sl_ne) only [sl_eq]; unfold TX WT; omega_arith

/-! ## The window method on `Q` -/

/-- `k + 8 Σ_{j<J} 16^j` and its bits, from `K`'s slot, then `window0` on the
point at `ACC`, `EM`, `ONEP`: `[k]P`. -/
theorem winMul0_ok (hc : BaseCfgOk c) (h4 : c.n = 4) (hC : Law c.C) (ha03 : (c.C.a = 0 ∧ A0 c.C) ∨ (c.C.a ≠ 0 ∧ AM3 c.C))
    {base : Addr} {s : State} (hs : Scr s base size)
    (hmp : sv c base s MP = c.C.p) (hz : sv c base s ZERO = 0)
    (hone : sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hb3 : sv c base s B3P = c.mont (3 * c.C.b))
    {P : Point c.C} (hP : onCurve c.C P = true) (hpx : sv c base s ACC < c.C.p) (hpy : sv c base s EM < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl ACC)) (tmv c.C c.n base s (c.sl EM))
      (tmv c.C c.n base s (c.sl ONEP)) P) (hk8 : sv c base s K < 2 ^ c.nbits) :
    WP isa (.seq (c.winPrep (c.sl K)) c.mulWindow.inline) s
      fun s' => WinMulPost c base P (sv c base s K) s s' size := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 6784 := rfl
  have h9 : c.n ≤ 9 := by omega_arith
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain hrec : wordsVal s.mem base (c.sl K) c.n + 8 * geom c.winJ < 16 ^ c.winJ := recode_lt_bits hk8
  obtain hJle : c.winJ ≤ 16 * c.n + 1 := by
    unfold Cfg.winJ; have := hc.len_hi; have := hc.nbits_le; omega_arith
  obtain hKW := sl_lt c (show K < WK by unfold K WK; omega_arith) (.inl (by decide))
  obtain h16 : (16 : Nat) ^ c.winJ ≤ 2 ^ (64 * (c.n + 1)) := by
    rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  have hJ : (winM c).J = c.winJ := rfl
  have hK : c.winK = c.sl WK := rfl
  have hB : c.winBits = c.sl WB := rfl
  obtain e82 : c.sl WK + 16 * c.n = c.sl WB := by simp (disch := sl_ne) only [sl_eq]; unfold WK WB; omega_arith
  obtain hn4 := (hc.inv (by omega_arith)).1
  obtain hB8 : c.sl WB + 64 * (c.n + 1) ≤ c.sl WB + 80 * c.n := by omega_arith
  obtain hBs : c.sl WB + 80 * c.n ≤ size := by
    have := sl_le_winN c (N := size) (by omega_arith) (i := WB + 9) (by decide)
    simp (disch := sl_ne) only [sl_eq] at this ⊢; rw [Nat.mul_add] at this; omega_arith
  rw [Cfg.winPrep]
  refine WP.seq (WP.seq ?_)
  rw [hK, offset_eq]
  refine WP.mono (addConst_ok hs (n := c.n) (src := c.sl K) (dst := c.sl WK)
    (c := 8 * geom c.winJ) h0 (sl_le c h7 (by decide)) (by omega_arith)
    (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hB]
  refine WP.mono (bits_ok hs₁ (n := c.n + 1) (src := c.sl WK) (dst := c.sl WB) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (Or.inl (by omega_arith))) fun s₂ ⟨b₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [e₁] at b₂
  obtain U₂ : Unch base (winX c) s.mem s₂.mem :=
    ((O₁.mono (o' := c.sl WK) (n' := 16 * c.n) (Nat.le_refl _) (by omega_arith)).unch.trans
      ((O₂.mono (o' := c.sl WB) (n' := 80 * c.n) (Nat.le_refl _) (by omega_arith)).unch)).mono
      (by intro w hw; simpa [winX, hK, hB] using hw)
  obtain e₂ : ∀ {i}, i < 45 → sv c base s₂ i = sv c base s i := fun hi =>
    sv_unch U₂ h7 hn hi (apart_winX hi)
  obtain hM₂ := modP_of (size := size) hc ((e₂ (i := MP) (by decide)).trans hmp)
  obtain tv : ∀ {i}, i < 45 → tmv c.C c.n base s₂ (c.sl i) = tmv c.C c.n base s (c.sl i) := fun hi => by
    show toM _ _ (sv c base s₂ _) = toM _ _ (sv c base s _); rw [e₂ hi]
  obtain hF : WinFixedA (winM c) c.C base s₂ P (wordsVal s.mem base (c.sl K) c.n + 8 * geom c.winJ) := by
    refine ⟨?_, ?_, fun x hx => ?_, (e₂ (i := ZERO) (by decide)).trans hz, ?_, fun t ht => ?_⟩
    · show toM _ _ (sv c base s₂ AP) = _; rw [e₂ (by decide), hap]; exact toM_cmont hc _
    · show toM _ _ (sv c base s₂ B3P) = _; rw [e₂ (by decide), hb3]; exact toM_cmont hc _
    · simp only [winRo, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lt_of_eq_of_lt ((e₂ (i := AP) (by decide)).trans hap) (hmont _)
      · exact lt_of_eq_of_lt ((e₂ (i := B3P) (by decide)).trans hb3) (hmont _)
      · exact lt_of_eq_of_lt ((e₂ (i := ZERO) (by decide)).trans hz) (by omega_arith)
      · exact lt_of_eq_of_lt (e₂ (i := ACC) (by decide)) hpx
      · exact lt_of_eq_of_lt (e₂ (i := EM) (by decide)) hpy
      · exact lt_of_eq_of_lt ((e₂ (i := ONEP) (by decide)).trans hone) (Nat.mod_lt _ (by omega_arith))
    · show Rep _ (tmv c.C c.n base s₂ (c.sl ACC)) (tmv c.C c.n base s₂ (c.sl EM))
        (tmv c.C c.n base s₂ (c.sl ONEP)) P
      rw [tv (by decide), tv (by decide), tv (by decide)]; exact hrep
    · rw [hJ] at ht
      exact b₂ t (by omega_arith)
  obtain W : WP isa c.mulWindow.inline s₂ fun s' => KeepRegs (powClob (winM c).M.n) s₂ s' ∧
      Unch base (winW (winM c)) s₂.mem s'.mem ∧ ModOkW (winM c).M size c.C.p s'.mem base ∧
      (∀ x ∈ [(winM c).R.x, (winM c).R.y, (winM c).R.z], wordsVal s'.mem base x (winM c).M.n < c.C.p) ∧
      Rep c.C (tmv c.C (winM c).M.n base s' (winM c).R.x) (tmv c.C (winM c).M.n base s' (winM c).R.y)
        (tmv c.C (winM c).M.n base s' (winM c).R.z)
        (mul (wordsVal s.mem base (c.sl K) c.n + 8 * geom c.winJ - 8 * geom (winM c).J) P) := by
    unfold Cfg.mulWindow
    by_cases ha : (c.C.a == 0) = true
    · rw [ite_eq_left ha]
      exact window0_ok (winLayM hc h4) (winXM hc h4) hpR hC hP hc.p_lt (hmont 1)
        (show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 by rw [toM_cmont hc]; rfl) hs₂ (hM₂.inl c.hot) hF
        (by rw [hJ]; exact hrec) (Nat.le_add_left _ _) (hmont _) (toM_cmont hc _) (ha03.resolve_right
          fun h => h.1 (beq_iff_eq.mp ha)).2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
      exact window3_ok (winLayM hc h4) (winXM hc h4) hpR hC hP hc.p_lt (hmont 1)
        (show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 by rw [toM_cmont hc]; rfl) hs₂ (hM₂.inl c.hot) hF
        (by rw [hJ]; exact hrec) (Nat.le_add_left _ _) (hmont _) (toM_cmont hc _) (ha03.resolve_left
          fun h => ha (beq_iff_eq.mpr h.1)).2
  refine WP.mono W fun s₃ ⟨K₃, U₃, M₃, L₃, R₃⟩ => ?_
  rw [winWM_eq] at U₃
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

/-! ## `vg_<curve>_mul`'s body -/

/-- What `vg_<curve>_mul`'s body by windows writes: `ACC` and `EM` (its copy
of `Q`), and the window method's areas and slots. -/
abbrev mulWW (c : Cfg) : List (Nat × Nat) := slW c [ACC, EM] ++ (winX c ++ slW c (otherI ++ tblI ++ [TMP]))

/-- `vg_<curve>_mul`'s body by windows: `Q` (in `R`'s first two slots) copied
to `ACC` and `EM`, then `[k]Q` by `winMul0_ok`, for `k` at `K` (any number of
`n` words, whose bits the window method's scalars have: `hnb`). -/
theorem mulBodyW_ok (hc : BaseCfgOk c) (h4 : c.n = 4) (hC : Law c.C) (ha03 : (c.C.a = 0 ∧ A0 c.C) ∨ (c.C.a ≠ 0 ∧ AM3 c.C))
    {base : Addr} {s : State} (hkb : sv c base s K < 2 ^ c.nbits)
    (hs : Scr s base size)
    (hmp : sv c base s MP = c.C.p) (hz : sv c base s ZERO = 0)
    (hone : sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hb3 : sv c base s B3P = c.mont (3 * c.C.b))
    (hqx : sv c base s RX < c.C.p) (hqy : sv c base s RY < c.C.p)
    (hQ : onCurve c.C (ptQ c base s) = true) :
    WP isa c.mulBodyW.inline s fun s' => KeepRegs (powClob c.n) s s' ∧ Unch base (mulWW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s K) (ptQ c base s)) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size := fun hi => sl_le c h7 hi
  show WP isa (.seq (.block (copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl EM) (c.sl RY)))
    (.seq (c.winPrep (c.sl K)) c.mulWindow.inline)) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok (size := size) c.n hs (o := c.sl ACC) (a := c.sl RX)
    (sz (by decide)) (sz (by decide)) (by rcases sl_apart c (i := ACC) (j := RX) (by decide) with h | h <;> omega_arith))
    fun s₁ ⟨v₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  refine WP.mono (copy_ok (size := size) c.n hs₁ (o := c.sl EM) (a := c.sl RY)
    (sz (by decide)) (sz (by decide)) (by rcases sl_apart c (i := EM) (j := RY) (by decide) with h | h <;> omega_arith))
    fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  have O₁' : Unch base (slW c [ACC]) s.mem s₁.mem := O₁.unch
  have O₂' : Unch base (slW c [EM]) s₁.mem s₂.mem := O₂.unch
  obtain U₂ : Unch base (slW c [ACC, EM]) s.mem s₂.mem := O₁.unch.trans O₂.unch
  obtain e₂ := fun {i} (hi : i < 45) (hl : i ∉ [ACC, EM]) => sv_unch U₂ h7 hn hi (apart_slW hl)
  obtain acc₂ : sv c base s₂ ACC = sv c base s RX :=
    (sv_unch O₂' h7 hn (i := ACC) (by decide) (apart_slW (by decide))).trans v₁
  obtain em₂ : sv c base s₂ EM = sv c base s RY :=
    v₂.trans (sv_unch O₁' h7 hn (i := RY) (by decide) (apart_slW (by decide)))
  obtain one₂ : sv c base s₂ ONEP = 2 ^ (64 * c.n) % c.C.p := (e₂ (by decide) (by decide)).trans hone
  obtain hG : Rep c.C (tmv c.C c.n base s₂ (c.sl ACC)) (tmv c.C c.n base s₂ (c.sl EM))
      (tmv c.C c.n base s₂ (c.sl ONEP)) (ptQ c base s) := by
    show Rep c.C (toM _ _ (sv c base s₂ ACC)) (toM _ _ (sv c base s₂ EM)) (toM _ _ (sv c base s₂ ONEP))
      (Point.affine (toM _ _ (sv c base s RX)) (toM _ _ (sv c base s RY)))
    rw [acc₂, em₂, one₂, toM_one hpR]
    exact rep_affine' hC _ _
  obtain k₂' : sv c base s₂ K = sv c base s K := e₂ (by decide) (by decide)
  obtain hk : sv c base s₂ K < 2 ^ c.nbits := by rw [k₂']; exact hkb
  refine WP.mono (winMul0_ok hc h4 hC ha03 hs₂ ((e₂ (by decide) (by decide)).trans hmp)
    ((e₂ (by decide) (by decide)).trans hz) one₂ ((e₂ (by decide) (by decide)).trans hap)
    ((e₂ (by decide) (by decide)).trans hb3) hQ (by rw [acc₂]; exact hqx) (by rw [em₂]; exact hqy) hG hk)
    fun s₃ V => ⟨?_, U₂.trans V.unch, V.mod, V.lt, by rw [← k₂']; exact V.q⟩
  obtain hk1 : ∀ r ∈ [Reg.rax], r ∈ powClob c.n := fun r hr => by
    simp only [List.mem_singleton] at hr; simp [hr, powClob, clob]
  exact ((k₁.mono hk1).trans (k₂.mono hk1)).trans V.keep

/-! ## `vg_<curve>_mul` by windows -/

/-- Where `mulFnW` keeps the callee-saved registers: the first 48 bytes of the
table of `k`'s bits. -/
abbrev mulSaveW (c : Cfg) : List (Nat × Nat) := [(bitsAt c.n 0, 48)]

/-- For four words, what `mulBodyW` writes is apart from where `mulFnW` keeps
the callee-saved registers. -/
theorem mulWW_apart (h4 : c.n = 4) :
    ∀ w ∈ mulWW c, bitsAt c.n 0 + 48 ≤ w.1 ∨ w.1 + w.2 ≤ bitsAt c.n 0 := by
  simp only [mulWW, slW, winX, Cfg.winK, Cfg.winBits, Cfg.sl, h4, otherI, tblI, List.map_cons,
    List.cons_append, List.nil_append, List.range, List.range.loop,
    List.map]
  decide

/-- `vg_<curve>_mul` by windows, for four words: the callee-saved registers
kept (saved in the table of `k`'s bits, `mulWinSaved`, and restored), and what
its body gives (`mulBodyW_ok`), having written also those bytes. -/
theorem mulFnW_ok (hc : BaseCfgOk c) (h4 : c.n = 4) (hC : Law c.C) (ha03 : (c.C.a = 0 ∧ A0 c.C) ∨ (c.C.a ≠ 0 ∧ AM3 c.C))
    {base : Addr} {s : State} (hkb : sv c base s K < 2 ^ c.nbits)
    (hs : Scr s base size)
    (hmp : sv c base s MP = c.C.p) (hz : sv c base s ZERO = 0)
    (hone : sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hb3 : sv c base s B3P = c.mont (3 * c.C.b))
    (hqx : sv c base s RX < c.C.p) (hqy : sv c base s RY < c.C.p)
    (hQ : onCurve c.C (ptQ c base s) = true) :
    WP isa c.mulFnWP.inline s fun s' => (∀ r, r ∉ powClob c.n → s'.gpr r = s.gpr r) ∧
      (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Unch base (mulSaveW c ++ mulWW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s K) (ptQ c base s)) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 6784 := rfl
  have h9 : c.n ≤ 9 := by omega_arith
  obtain hsl : ∀ p ∈ c.mulWinSaved, bitsAt c.n 0 ≤ p.2 ∧ p.2 + 8 ≤ bitsAt c.n 0 + 48 := by
    simp only [Cfg.mulWinSaved, Cfg.saved, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;> omega_arith
  obtain hle : bitsAt c.n 0 + 48 ≤ size := by rw [bitsAt_eq, h4]; decide
  obtain hspill : Spill.Slots c.mulWinSaved := by
    simp only [Cfg.mulWinSaved, Cfg.saved, h4]; decide
  obtain ap0 : ∀ {i}, i < 45 → i ≠ TMP → ∀ w ∈ mulSaveW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
    fun hi hT w hw => by
      rw [List.mem_singleton.mp hw]; exact Or.inl (Nat.le_trans (sl_below_bits c hi 0 0 (.inl hT)) (by simp))
  show WP isa (.seq (.block (Spill.saveCode .rdi c.mulWinSaved)) (.seq c.mulBodyW.inline
    (.block (Spill.restoreCode .rdi c.mulWinSaved)))) s _
  -- Save.
  refine WP.seq (WP.mono (Spill.save_ok .rdi c.mulWinSaved s fun p hp => ?_)
    fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ => ?_)
  · rw [hs.rdi]
    obtain ⟨h₁, h₂⟩ := hsl p hp
    exact hs.wr.inRegions (Offset.contains_base base (by omega_using [h₂, hle]) (by omega_using [hn, h₂, hle]))
  rw [hs.rdi] at m₁
  have U₁ : Unch base (mulSaveW c) s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun p hp => by
    obtain ⟨h₁, h₂⟩ := hsl p hp
    exact ⟨_, List.mem_singleton_self _, h₁, h₂, by dsimp only; omega_using [hsz, hle]⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr c.mulWinSaved := m₁ ▸ Spill.saveMem_saved _ _ _ _ hspill
  have hs₁ : Scr s₁ base size := ⟨by rw [g₁]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  obtain e₁ : ∀ {i}, i < 45 → i ≠ TMP → sv c base s₁ i = sv c base s i := fun hi hT =>
    sv_unch U₁ h7 hn hi (ap0 hi hT)
  obtain eQ : ptQ c base s₁ = ptQ c base s := by
    show Point.affine (toM _ _ (sv c base s₁ RX)) (toM _ _ (sv c base s₁ RY)) = _
    rw [e₁ (by decide) (by decide), e₁ (by decide) (by decide)]
  -- The body.
  refine WP.seq (WP.mono (mulBodyW_ok hc h4 hC ha03 (by rw [e₁ (by decide) (by decide)]; exact hkb) hs₁ ((e₁ (by decide) (by decide)).trans hmp)
    ((e₁ (by decide) (by decide)).trans hz) ((e₁ (by decide) (by decide)).trans hone)
    ((e₁ (by decide) (by decide)).trans hap) ((e₁ (by decide) (by decide)).trans hb3)
    (by rw [e₁ (by decide) (by decide)]; exact hqx) (by rw [e₁ (by decide) (by decide)]; exact hqy)
    (by rw [eQ]; exact hQ)) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ => ?_)
  rw [e₁ (by decide) (by decide), eQ] at R₂
  have sv₂ : Spill.Saved s₂.mem base s.gpr c.mulWinSaved := fun p hp => by
    obtain ⟨h₁, h₂⟩ := hsl p hp
    refine (U₂.word (d := p.2) (fun w hw => ?_) (by omega_using [hn, h₂, hle])).trans (sv₁ p hp)
    rcases mulWW_apart h4 w hw with h | h <;> [left; right] <;> omega_arith
  have rdi₂ : s₂.gpr .rdi = base := by rw [K₂.gpr _ (rdi_not_powClob _), g₁, hs.rdi]
  -- Restore.
  refine WP.mono (Spill.restore_ok .rdi c.mulWinSaved s.gpr s₂ (by
      simp [Cfg.mulWinSaved, Cfg.saved]) (fun p hp => ?_) (by rw [rdi₂]; exact sv₂))
    fun s' ⟨gs, go, ms, rds, wrs⟩ => ?_
  · rw [rdi₂, K₂.wr, wr₁]
    obtain ⟨h₁, h₂⟩ := hsl p hp
    exact (hs.wr.append _).inRegions (Offset.contains_base base (by omega_using [h₂, hle]) (by omega_using [hn, h₂, hle]))
  have hsv : c.mulWinSaved.map Prod.fst = Cfg.saved.map Prod.fst := by
    simp [Cfg.mulWinSaved, Cfg.saved]
  rw [hsv] at gs go
  refine ⟨fun r hr => ?_, gs, by rw [rds, K₂.rd, rd₁], by rw [wrs, K₂.wr, wr₁],
    by rw [ms]; exact U₁.trans U₂, by rw [ms]; exact M₂, by rw [ms]; exact L₂, ?_⟩
  · by_cases h : r ∈ Cfg.saved.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂.gpr r hr, g₁]
  · have e : ∀ x, tmv c.C c.n base s' x = tmv c.C c.n base s₂ x := fun x => by
      show toM _ _ _ = toM _ _ _; rw [ms]
    rw [e, e, e]; exact R₂

/-! ## `[k]G` for the signature and the public key, and `[k]P` for ECDH -/

/-- `R = [k]G` by `vg_<curve>_mul` with windows, as the proofs run it (the
callers' `gMulKC` inlined at every depth): `G` copied to `R`'s first two
slots, then the function's code with its calls inlined. -/
def gMulW (c : Cfg) : Prog isa :=
  .seq (.block (copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY))) c.mulFnWP.inline

/-- What `gMulW` writes. -/
abbrev gMulWW (c : Cfg) : List (Nat × Nat) := slW c [RX, RY] ++ (mulSaveW c ++ mulWW c)

theorem fixedOk_gMulWW : FixedOk c (gMulWW c) := by
  refine (fixedOk_slW (by decide)).append (FixedOk.append (fun w hw => ?_)
    ((fixedOk_slW (by decide)).append (fixedOk_winX.append (fixedOk_slW (by decide)))))
  rw [List.mem_singleton.mp hw]
  exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (i := 12) (by decide) 0 0))

theorem apart_gMulWW : ∀ i ∈ [K, D, E, FLAG], ∀ w ∈ gMulWW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  intro i hi
  obtain ⟨hi45, hT, h₁, h₂, h₃⟩ : i < 45 ∧ i ≠ TMP ∧ i ∉ [RX, RY] ∧ i ∉ [ACC, EM] ∧ i ∉ otherI ++ tblI ++ [TMP] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  refine apart_append (apart_slW h₁) (apart_append (fun w hw => ?_)
    (apart_append (apart_slW h₂) (apart_append (apart_winX hi45) (apart_slW h₃))))
  rw [List.mem_singleton.mp hw]
  exact Or.inl (Nat.le_trans (sl_below_bits c hi45 0 0 (.inl hT)) (by simp))

/-- `gMulW_ok`, as a `GMul`: `[k]G` by `vg_<curve>_mul` with windows, for four
words and `a = 0`. -/
theorem gMulW_gMul (hc : BaseCfgOk c) (h4 : c.n = 4) (hC : Law c.C) (ha03 : (c.C.a = 0 ∧ A0 c.C) ∨ (c.C.a ≠ 0 ∧ AM3 c.C))
    (hnb : 8 * c.C.len ≤ c.nbits) :
    GMul c c.callsMul (gMulW c) (gMulWW c) := by
  refine ⟨by decide, fixedOk_gMulWW, apart_gMulWW, fun {hs s₀} hp {s} hS => ?_⟩
  have F := hS.fixed
  have hs := hS.scr
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size := fun hi => sl_le c h7 hi
  show WP isa (.seq (.block (copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY)))
    c.mulFnWP.inline) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok (size := size) c.n hs (o := c.sl RX) (a := c.sl GX)
    (sz (by decide)) (sz (by decide)) (by rcases sl_apart c (i := RX) (j := GX) (by decide) with h | h <;> omega_arith))
    fun s₁ ⟨v₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  refine WP.mono (copy_ok (size := size) c.n hs₁ (o := c.sl RY) (a := c.sl GY)
    (sz (by decide)) (sz (by decide)) (by rcases sl_apart c (i := RY) (j := GY) (by decide) with h | h <;> omega_arith))
    fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain U₂ : Unch (s₀.gpr .r8) (slW c [RX, RY]) s.mem s₂.mem := O₁.unch.trans O₂.unch
  obtain e₂ := fun {i} (hi : i < 45) (hl : i ∉ [RX, RY]) => sv_unch U₂ h7 hn hi (apart_slW hl)
  have O₁' : Unch (s₀.gpr .r8) (slW c [RX]) s.mem s₁.mem := O₁.unch
  have O₂' : Unch (s₀.gpr .r8) (slW c [RY]) s₁.mem s₂.mem := O₂.unch
  obtain rx₂ : sv c (s₀.gpr .r8) s₂ RX = c.mont c.C.gx :=
    (sv_unch O₂' h7 hn (i := RX) (by decide) (apart_slW (by decide))).trans (v₁.trans F.gx)
  obtain ry₂ : sv c (s₀.gpr .r8) s₂ RY = c.mont c.C.gy :=
    v₂.trans ((sv_unch O₁' h7 hn (i := GY) (by decide) (apart_slW (by decide))).trans F.gy)
  obtain eG : ptQ c (s₀.gpr .r8) s₂ = G c.C := by
    show Point.affine (toM _ _ (sv c _ s₂ RX)) (toM _ _ (sv c _ s₂ RY)) = Point.affine _ _
    rw [rx₂, ry₂, toM_cmont hc, toM_cmont hc]
  have hk : ∀ r ∈ [Reg.rax], r ∈ powClob c.n := fun r hr => by
    simp only [List.mem_singleton] at hr; simp [hr, powClob, clob]
  have k₂' : sv c (s₀.gpr .r8) s₂ K = sv c (s₀.gpr .r8) s K := e₂ (by decide) (by decide)
  obtain hkb : sv c (s₀.gpr .r8) s₂ K < 2 ^ c.nbits := by
    rw [k₂', hS.k]
    exact Nat.lt_of_lt_of_le (ofBytes_bytesAt_lt _ _ _) (Nat.pow_le_pow_right (by decide) hnb)
  refine WP.mono (mulFnW_ok hc h4 hC ha03 hkb hs₂ ((e₂ (by decide) (by decide)).trans F.mp)
    ((e₂ (by decide) (by decide)).trans F.zero) ((e₂ (by decide) (by decide)).trans F.onep)
    ((e₂ (by decide) (by decide)).trans F.ap) ((e₂ (by decide) (by decide)).trans F.b3p)
    (lt_of_eq_of_lt rx₂ (hmont _)) (lt_of_eq_of_lt ry₂ (hmont _)) (by rw [eG]; exact hc.onG))
    fun s' ⟨g', _, rd', wr', U', M', L', R'⟩ => ⟨((k₁.mono hk).trans (k₂.mono hk)).trans ⟨g', rd', wr'⟩,
      U₂.trans U', M', L', fun _ _ => by rw [eG, k₂', hS.k] at R'; exact R'⟩

/-- ECDH's `[k]P` by `vg_<curve>_mul` with windows, as the proofs run it
(`mulQ` inlined at every depth): `P` copied to `R`'s first two slots, then the
function's code with its calls inlined (as a call, so that `MulOk`'s single
inlining gives that code). -/
def mulQW0 (c : Cfg) : Prog isa :=
  .seq (.block (copy c.n (c.sl RX) (c.sl PX) ++ copy c.n (c.sl RY) (c.sl PY))) (.call "" c.mulFnWP.inline)

/-- `[k]P` by `vg_<curve>_mul` with windows, then `Z^(p-2)`, for four words and
`a = 0`. -/
theorem mulQW0_ok (hc : BaseCfgOk c) (h4 : c.n = 4) (hC : Law c.C) (ha03 : (c.C.a = 0 ∧ A0 c.C) ∨ (c.C.a ≠ 0 ∧ AM3 c.C))
    (hnb : 8 * c.C.len ≤ c.nbits) :
    MulOk c (mulQW0 c) (mulQW c) := by
  intro base s hs g F _ P hP hpx hpy hrep _ _ _ k hk hkl _ rest R hpost
  have h : ∀ s', MulPost c base P k s s' → WP isa rest s' R := fun s' L =>
    hpost s' ⟨L.scr, L.rd, L.wr, L.unch,
      fun _ hn => L.q (Nat.lt_of_lt_of_le hn hc.n_bits), L.acc_lt, L.acc, L.rz_lt⟩
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size := fun hi => sl_le c h7 hi
  show WP isa (.seq (.seq (.block (copy c.n (c.sl RX) (c.sl PX) ++ copy c.n (c.sl RY) (c.sl PY)))
    c.mulFnWP.inline) (.seq c.pPow.inline rest)) s R
  refine WP.seq (WP.seq ?_)
  rw [WP.block_append_iff]
  have hsW := hs
  have hs : Scr s base size := hsW
  refine WP.mono (copy_ok (size := size) c.n hs (o := c.sl RX) (a := c.sl PX)
    (sz (by decide)) (sz (by decide)) (by rcases sl_apart c (i := RX) (j := PX) (by decide) with h | h <;> omega_arith))
    fun s₁ ⟨v₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  refine WP.mono (copy_ok (size := size) c.n hs₁ (o := c.sl RY) (a := c.sl PY)
    (sz (by decide)) (sz (by decide)) (by rcases sl_apart c (i := RY) (j := PY) (by decide) with h | h <;> omega_arith))
    fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain U₂ : Unch base (slW c [RX, RY]) s.mem s₂.mem := O₁.unch.trans O₂.unch
  obtain e₂ := fun {i} (hi : i < 45) (hl : i ∉ [RX, RY]) => sv_unch U₂ h7 hn hi (apart_slW hl)
  have O₁' : Unch base (slW c [RX]) s.mem s₁.mem := O₁.unch
  have O₂' : Unch base (slW c [RY]) s₁.mem s₂.mem := O₂.unch
  obtain rx₂ : sv c base s₂ RX = sv c base s PX :=
    (sv_unch O₂' h7 hn (i := RX) (by decide) (apart_slW (by decide))).trans v₁
  obtain ry₂ : sv c base s₂ RY = sv c base s PY :=
    v₂.trans (sv_unch O₁' h7 hn (i := PY) (by decide) (apart_slW (by decide)))
  obtain hz : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    change toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]
    exact toM_one (unitMod_pow_two hc.p_odd _)
  obtain eP : ptQ c base s₂ = P := by
    show Point.affine (toM _ _ (sv c base s₂ RX)) (toM _ _ (sv c base s₂ RY)) = _
    obtain hrep₁ : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P := by
      rw [← hz]; exact hrep
    rw [rx₂, ry₂]; exact (Rep.eq_affine hC hrep₁).symm
  obtain kk₂ : sv c base s₂ K = sv c base s K := e₂ (by decide) (by decide)
  obtain inI : ∀ {w}, w ∈ slW c mulI → w ∈ mulQW' c := fun h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right (winX c) h))
  obtain inP : ∀ {w}, w ∈ pwW c → w ∈ mulQW' c := fun h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  -- After `[k]P`, whatever it wrote within `mulQW'`: the power.
  have cont : ∀ {W : List (Nat × Nat)} {s₃ : State},
      (∀ w ∈ slW c [RX, RY] ++ W, ∃ w' ∈ mulQW' c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) →
      KeepRegs (powClob c.n) s₂ s₃ → Unch base W s₂.mem s₃.mem → ModOkW c.MP' size c.C.p s₃.mem base →
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s₃.mem base x c.n < c.C.p) →
      Rep c.C (tmv c.C c.n base s₃ (c.sl RX)) (tmv c.C c.n base s₃ (c.sl RY))
        (tmv c.C c.n base s₃ (c.sl RZ)) (mul k P) →
      WP isa (.seq c.pPow.inline rest) s₃ R := by
    intro W s₃ hW K₃ U₃ M₃ L₃ R₃
    obtain U₃' := U₂.trans U₃
    obtain one₃ : wordsVal s₃.mem base (c.sl ONEP) c.n = 2 ^ (64 * c.n) % c.C.p :=
      (sv_unch U₃' h7 hn (i := ONEP) (by decide) fun w hw => by
        obtain ⟨w', hw', h1, h2⟩ := hW w hw
        rcases apart_mulW (c := c) (i := ONEP) (by decide) (by decide) (by decide) w' hw' with h | h
        · exact Or.inl (by omega_using [h, h1])
        · exact Or.inr (by omega_using [h, h2])).trans F.onep
    obtain rz₃ : wordsVal s₃.mem base (c.sl RZ) c.n < c.C.p := L₃ _ (by simp)
    refine WP.seq (WP.mono (pPow_ok hc (hs₂.of_keepRegs K₃ (rdi_not_powClob _)) M₃ rz₃) fun s₄ ⟨K₄, U₄, lt₄, v₄⟩ => h s₄ ?_)
    obtain r₄ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → sv c base s₄ i = sv c base s₃ i := fun hi h₁ =>
      sv_unch U₄ h7 hn hi (apart_pwW hi h₁)
    obtain hk₁ : ∀ r ∈ [Reg.rax], r ∈ powClob c.n := fun r hr => by
      simp only [List.mem_singleton] at hr; simp [hr, powClob, clob]
    obtain K₃' := ((k₁.mono hk₁).trans (k₂.mono hk₁)).trans K₃
    refine ⟨(hsW.of_keepRegs K₃' (rdi_not_powClob _)).of_keepRegs K₄ (rdi_not_invClob _),
      fun r hr => ?_, by rw [K₄.rd, K₃'.rd], by rw [K₄.wr, K₃'.wr],
      (U₃'.trans U₄).cover (W' := mulQW' c) ?_, fun _ => ?_, lt₄, ?_, ?_⟩
    · rw [K₄.gpr r hr, K₃'.gpr r (fun h => hr (mem_invClob_of_powClob h))]
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hW w hw
      · exact ⟨w, inP hw, Nat.le_refl _, Nat.le_refl _⟩
    · show Rep _ (toM _ _ (sv c base s₄ RX)) (toM _ _ (sv c base s₄ RY)) (toM _ _ (sv c base s₄ RZ)) _
      rw [r₄ (i := RX) (by decide) (by decide), r₄ (i := RY) (by decide) (by decide),
        r₄ (i := RZ) (by decide) (by decide)]
      exact R₃
    · show _ = toM _ _ (sv c base s₄ RZ) ^ _
      rw [r₄ (i := RZ) (by decide) (by decide)]
      exact v₄
    · rw [r₄ (i := RZ) (by decide) (by decide)]; exact rz₃
  -- What `[k]P` writes is in `mulQW'`.
  obtain sub : ∀ w ∈ slW c [RX, RY] ++ (mulSaveW c ++ mulWW c), ∃ w' ∈ mulQW' c,
      w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, inI (slW_mono (by decide) hw), Nat.le_refl _, Nat.le_refl _⟩
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_refl _, by dsimp only; omega_using [h4]⟩
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      obtain key : ∀ i ∈ [ACC, EM], i = ACC ∨ i ∈ mulI := by decide
      rcases key i hi with rfl | h'
      · exact ⟨_, inP (List.mem_append_left _ (List.mem_map_of_mem (by decide))), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, inI (List.mem_map_of_mem h'), Nat.le_refl _, Nat.le_refl _⟩
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw)), Nat.le_refl _,
        Nat.le_refl _⟩
    · exact ⟨w, inI (slW_mono (fun i hi => List.mem_append_left _ hi) hw), Nat.le_refl _, Nat.le_refl _⟩
  obtain hkb₂ : sv c base s₂ K < 2 ^ c.nbits := by
    rw [kk₂, hk]; exact Nat.lt_of_lt_of_le hkl (Nat.pow_le_pow_right (by decide) hnb)
  refine WP.mono (mulFnW_ok hc h4 hC ha03 hkb₂ hs₂ ((e₂ (by decide) (by decide)).trans F.mp)
    ((e₂ (by decide) (by decide)).trans F.zero) ((e₂ (by decide) (by decide)).trans F.onep)
    ((e₂ (by decide) (by decide)).trans F.ap) ((e₂ (by decide) (by decide)).trans F.b3p)
    (by rw [rx₂]; exact hpx) (by rw [ry₂]; exact hpy) (by rw [eP]; exact hP))
    fun s₃ ⟨g₃, _, rd₃, wr₃, U₃, M₃, L₃, R₃⟩ => cont sub ⟨g₃, rd₃, wr₃⟩ U₃ M₃ L₃ (by rw [eP, kk₂, hk] at R₃; exact R₃)

end VG.Proof.Ecdsa.X86_64
