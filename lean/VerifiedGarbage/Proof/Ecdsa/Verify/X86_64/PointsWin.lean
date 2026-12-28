module

-- separate module: verification by `vg_<curve>_mul`'s windows for `a = -3`, which only P-192's proofs use
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulWin
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinLoop
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Ecdh.X86_64.Peer
import VerifiedGarbage.Proof.Weierstrass.JacMadd

/-!
# ECDSA verification on x86-64 by `vg_<curve>_mul`'s windows for `a = -3`

`[u]G` and `[v]Q` are `vg_<curve>_mul`'s windows (`mulFnW_ok`), and their sum
is the windows' addition (`WinCfg.add3`, a call of `vg_<curve>_add3`,
`sumWP_ok`): `pointsWP_ok`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Impl.Ecdsa.Verify.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64
open VG.Impl.Ecdh.X86_64 (PX PY BP)

variable {c : Cfg}

/-- `sumW` as the proofs run it: the call's body inline. -/
def sumWP (c : Cfg) : Prog isa :=
  .seq (.block (copy c.n (c.sl TX) (c.sl UX) ++ copy c.n (c.sl TY) (c.sl UY) ++
      copy c.n (c.sl TZ) (c.sl UZ) ++ setConst c.n (c.sl PT) (c.mont c.C.b))) <|
  .seq (.call "" (WinCfg.add3 c.mulWinCfg (some c.mulPFn)).inline)
    (.block (copy c.n (c.sl RX) (c.sl DX) ++ copy c.n (c.sl RY) (c.sl DY) ++ copy c.n (c.sl RZ) (c.sl DZ)))

/-- `points` by `vg_<curve>_mul`'s windows as the proofs run it: its calls' code inline. -/
def pointsWP (c : Cfg) : Prog isa :=
    .seq (.block (copy c.n (c.sl D) (c.sl K) ++ copy c.n (c.sl K) (c.sl U) ++
      copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY))) <|
    .seq (.call "" c.mulFnWP.inline) <| .seq (.block (Impl.Ecdsa.Verify.X86_64.Cfg.save c)) <|
    .seq (.block (copy c.n (c.sl K) (c.sl V) ++ copy c.n (c.sl RX) (c.sl PX) ++
      copy c.n (c.sl RY) (c.sl PY))) <|
    .seq (.call "" c.mulFnWP.inline) <| .seq (sumWP c) (.block (copy c.n (c.sl K) (c.sl D)))

/-- What `pointsWP` writes. -/
abbrev ptsWr (c : Cfg) : List (Nat × Nat) := ptsMWr c ++ (mulSaveW c ++ mulWW c)

/-- `R = U + R` by the windows' addition for `a = -3` (`D = R + E`, `E = U`,
`b R mod p` in `PT`), whose sum is that of `U` and `R`. -/
theorem sumWP_ok (h4 : c.n = 4) (hc : BaseCfgOk c) (ha3 : AM3 c.C) {s : State} {base : Addr}
    {g : Reg → BitVec 64} (hs : Scr s base wide) (F : Fixed c base g s.mem)
    (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (sumWP c).inline s fun s' =>
      Scr s' base wide ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumCW) s.mem s'.mem ∧
      True ∧
      sv c base s' RX < c.C.p ∧ sv c base s' RZ < c.C.p ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd (tmv c.C c.n base s (c.sl AP)) (tmv c.C c.n base s (c.sl B3P))
          (tmv c.C c.n base s (c.sl UX)) (tmv c.C c.n base s (c.sl UY)) (tmv c.C c.n base s (c.sl UZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have h9 : c.n ≤ 9 := by omega_arith
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      sv c base s' i = sv c base s i := fun O hi hij => sv_out O h7 hn hi hij
  simp only [sumWP, Code.inline, List.append_assoc]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs (o := TX) (a := UX) (by decide) (by decide) (by decide))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₁ (o := TY) (a := UY) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₂ (o := TZ) (a := UZ) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (setSl_ok hc hs₃ (o := PT) (x := c.mont c.C.b) (by decide)
    (by have := hc.p_lt; have := hmont c.C.b; omega_arith)) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain U₄ : Unch base (slW c [TX, TY, TZ, PT]) s.mem s₄.mem := by
    have := O₁.unch.trans (O₂.unch.trans (O₃.unch.trans O₄.unch))
    exact this.mono fun w hw => by simpa using hw
  obtain F₄ := F.unch h7 hn (fixedOk_slW (by decide)) U₄
  obtain w₄ : ∀ {i}, i < 45 → i ∉ [TX, TY, TZ, PT] → sv c base s₄ i = sv c base s i := fun hi hl =>
    sv_unch U₄ h7 hn hi (apart_slW hl)
  obtain tx₄ : sv c base s₄ TX = sv c base s UX := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), o O₂ (by decide) (by decide), e₁]
  obtain ty₄ : sv c base s₄ TY = sv c base s UY := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), e₂, o O₁ (by decide) (by decide)]
  obtain tz₄ : sv c base s₄ TZ = sv c base s UZ := by
    rw [o O₄ (by decide) (by decide), e₃, o O₂ (by decide) (by decide), o O₁ (by decide) (by decide)]
  obtain hlt₄ : ∀ x ∈ rcbR { (winM c).S with b3 := (winM c).neg } (winM c).R (winM c).E,
      wordsVal s₄.mem base x (winM c).M.n < c.C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt_of_eq_of_lt F₄.ap (hmont _)
    · show sv c base s₄ PT < _; rw [e₄]; exact hmont _
    · show sv c base s₄ RX < _; rw [w₄ (by decide) (by decide)]; exact hlt _ (by simp)
    · show sv c base s₄ RY < _; rw [w₄ (by decide) (by decide)]; exact hlt _ (by simp)
    · show sv c base s₄ RZ < _; rw [w₄ (by decide) (by decide)]; exact hlt _ (by simp)
    · show sv c base s₄ TX < _; rw [tx₄]; exact hlt _ (by simp)
    · show sv c base s₄ TY < _; rw [ty₄]; exact hlt _ (by simp)
    · show sv c base s₄ TZ < _; rw [tz₄]; exact hlt _ (by simp)
  obtain W := winAdd3N_ok (cold := some c.mulPFn) (winLayM hc h4) hpR hs₄
    ((modP_of hc F₄.mp).inl c.hot) hlt₄
  simp only [Code.inline, copyPt, List.append_assoc] at W
  refine WP.mono W fun s₅ S => ?_
  obtain ev : ∀ {i j}, sv c base s₄ i = sv c base s j →
      tmv c.C c.n base s₄ (c.sl i) = tmv c.C c.n base s (c.sl j) := fun e => by
    show toM _ _ (sv c base s₄ _) = toM _ _ (sv c base s _); rw [e]
  have hV := S.val
  rw [show tmv c.C (winM c).M.n base s₄ (winM c).neg = Fin.ofNat c.C.p c.C.b by
      show toM _ _ (sv c base s₄ PT) = _; rw [e₄]; exact toM_cmont hc _,
    show (winM c).M.n = c.n from rfl, show (winM c).R.x = c.sl RX from rfl, show (winM c).R.y = c.sl RY from rfl,
    show (winM c).R.z = c.sl RZ from rfl, show (winM c).E.x = c.sl TX from rfl, show (winM c).E.y = c.sl TY from rfl,
    show (winM c).E.z = c.sl TZ from rfl,
    ev (w₄ (i := RX) (by decide) (by decide)), ev (w₄ (i := RY) (by decide) (by decide)),
    ev (w₄ (i := RZ) (by decide) (by decide)), ev tx₄, ev ty₄, ev tz₄, rcbAdd3_eq] at hV
  obtain hO : (winOther (winM c)).map (·, 8 * (winM c).M.n) ++ [((winM c).M.tmp, 8 * (winM c).M.n)] =
      slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := rfl
  obtain U₅ := S.unch
  rw [hO] at U₅
  refine ⟨hs₄.of_keepRegs S.keep (rdi_not_clob _), by rw [S.keep.rd, k₄.rd, k₃.rd, k₂.rd, k₁.rd], by rw [S.keep.wr, k₄.wr, k₃.wr, k₂.wr, k₁.wr],
    (U₄.trans U₅).mono fun w hw => ?_, trivial, S.lt _ (List.mem_cons_self ..),
    S.lt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), ?_⟩
  · simp only [slW, ← List.map_append] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨i, (show ∀ j ∈ [TX, TY, TZ, PT] ++ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5,
      DX, DY, DZ, TMP], j ∈ sumCW by decide) i hi, rfl⟩
  · rw [hV, show tmv c.C c.n base s (c.sl AP) = Fin.ofNat c.C.p c.C.a by
        show toM _ _ (wordsVal s.mem base (c.sl AP) c.n) = _; rw [F.ap]; exact toM_cmont hc _,
      show tmv c.C c.n base s (c.sl B3P) = Fin.ofNat c.C.p (3 * c.C.b) by
        show toM _ _ (wordsVal s.mem base (c.sl B3P) c.n) = _; rw [F.b3p]; exact toM_cmont hc _,
      ha3, ofNat_three_mul, rcbAdd_comm]

/-- `[u]G + [v]Q` with `vg_<curve>_mul` by windows for `a = -3` (`mulFnW_ok`), its sum by the windows'
addition (`sumWP_ok`): `r` is kept in
`D` while `K` holds `u`, then `v`. -/
theorem pointsWP_ok (h4 : c.n = 4) (hc : BaseCfgOk c) (hC : Law c.C) (ha3 : c.C.a ≠ 0 ∧ AM3 c.C) {s₀ : State} {base : Addr}
    {g : Reg → BitVec 64} {s : State} (hM : Mid c s₀ base g s)
    {P : Point c.C} (hP : onCurve c.C P = true)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
      (tmv c.C c.n base s (c.sl ONEP)) P) {rest : Prog isa} {Q : State → Prop}
    (h : ∀ s', Pts c s₀ base g (sv c base s U) (sv c base s V) P s' → WP isa rest s' Q) :
    WP isa (.seq (pointsWP c).inline rest) s Q := by
  have h7 := hc.n10
  have hn := hM.scr.nowrap
  have hp3 := hc.p_ge
  have F := hM.fixed
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      sv c base s' i = sv c base s i := fun O hi hij => sv_out O h7 hn hi hij
  -- Everything written, as one list.
  obtain cl : ∀ {l : List Nat}, (∀ i ∈ l, i ∈ ptsMW) → ∀ {m m' : Mem}, Unch base (slW c l) m m' →
      Unch base (ptsWr c) m m' := fun hl _ _ U => U.cover fun w hw =>
    ⟨w, List.mem_append_left _ (List.mem_append_left _ (List.map_subset _ (fun i hi => hl i hi) hw)),
      Nat.le_refl _, Nat.le_refl _⟩
  obtain c1 : ∀ {j : Nat}, j ∈ ptsMW → ∀ {m m' : Mem}, Outside base (c.sl j) (8 * c.n) m m' →
      Unch base (ptsWr c) m m' := fun {j} hj _ _ O => cl (l := [j]) (by simpa using hj) O.unch
  obtain cm : ∀ {m m' : Mem}, Unch base (mulSaveW c ++ mulWW c) m m' → Unch base (ptsWr c) m m' := fun U =>
    U.cover fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩
  obtain tr : ∀ {m₁ m₂ m₃ : Mem}, Unch base (ptsWr c) m₁ m₂ → Unch base (ptsWr c) m₂ m₃ →
      Unch base (ptsWr c) m₁ m₃ :=
    fun U₁ U₂ => (U₁.trans U₂).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw
  obtain apMW : ∀ {i}, i < 45 → i ∉ ptsMW → i ∉ otherI ++ tblI ++ [TMP] →
      ∀ w ∈ mulSaveW c ++ mulWW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := fun {i} hi hl hl' => by
    obtain hT : i ≠ TMP := fun h => hl (by subst h; decide)
    obtain hA : i ∉ [ACC, EM] := fun h => hl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
    refine apart_append (fun w hw => ?_) (apart_append (apart_slW hA) (apart_append (apart_winX hi) (apart_slW hl')))
    rw [List.mem_singleton.mp hw]
    exact Or.inl (Nat.le_trans (sl_below_bits c hi 0 0 (.inl hT)) (by simp))
  obtain apW : ∀ {i}, i < 45 → i ∉ ptsMW → i ∉ otherI ++ tblI ++ [TMP] →
      ∀ w ∈ ptsWr c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
    fun hi hl hl' => apart_append (apart_append (apart_slW hl) fun w hw => by
      rw [List.mem_singleton.mp hw]
      exact Or.inl (sl_below_bits c hi 0 0 (.inl fun h => hl (by subst h; decide)))) (apMW hi hl hl')
  obtain fW : FixedOk c (ptsWr c) := ((fixedOk_slW (by decide)).append fun w hw => by
    rw [List.mem_singleton.mp hw]
    exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (i := 12) (by decide) 0 0))).append
    (FixedOk.append (fun w hw => by
      rw [List.mem_singleton.mp hw]
      exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (i := 12) (by decide) 0 0)))
      ((fixedOk_slW (by decide)).append (fixedOk_winX.append (fixedOk_slW (by decide)))))
  obtain vW' : ∀ {m'}, Unch base (ptsWr c) s.mem m' → ∀ {i}, i < 45 → i ∉ ptsMW → i ∉ otherI ++ tblI ++ [TMP] →
      wordsVal m' base (c.sl i) c.n = sv c base s i := fun {_} U {_} hi hl hl' => sv_unch U h7 hn hi (apW hi hl hl')
  obtain apMU : ∀ {i}, i ∈ [UX, UY, UZ, D] → ∀ w ∈ mulSaveW c ++ mulWW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
    fun {i} hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      obtain hT : i ≠ TMP := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      obtain hA : i ∉ [ACC, EM] := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      obtain hO : i ∉ otherI ++ tblI ++ [TMP] := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      obtain h45 : i < 45 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      refine apart_append (fun w hw => ?_) (apart_append (apart_slW hA) (apart_append (apart_winX h45) (apart_slW hO)))
      rw [List.mem_singleton.mp hw]
      exact Or.inl (Nat.le_trans (sl_below_bits c h45 0 0 (.inl hT)) (by simp))
  show WP isa (.seq (.seq (.block (copy c.n (c.sl D) (c.sl K) ++ copy c.n (c.sl K) (c.sl U) ++
      copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY)))
    (.seq c.mulFnWP.inline (.seq (.block (Impl.Ecdsa.Verify.X86_64.Cfg.save c))
    (.seq (.block (copy c.n (c.sl K) (c.sl V) ++ copy c.n (c.sl RX) (c.sl PX) ++
      copy c.n (c.sl RY) (c.sl PY)))
    (.seq c.mulFnWP.inline (.seq (sumWP c).inline
      (.block (copy c.n (c.sl K) (c.sl D))))))))) rest) s Q
  refine WP.seq (WP.seq ?_)
  -- `r` to `D`, `u` to `K`, `G` to `R`.
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copySl_ok hc hM.scr (o := D) (a := K) (by decide) (by decide) (by decide))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hM.scr.of_keepRegs k₁ (by decide)
  refine WP.mono (copySl_ok hc hs₁ (o := K) (a := U) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (copySl_ok hc hs₂ (o := RX) (a := GX) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (copySl_ok hc hs₃ (o := RY) (a := GY) (by decide) (by decide) (by decide))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain U₂ : Unch base (ptsWr c) s.mem s₂.mem := tr (c1 (by decide) O₁) (c1 (by decide) O₂)
  obtain U₃ := tr U₂ (c1 (by decide) O₃)
  obtain U₄ := tr U₃ (c1 (by decide) O₄)
  obtain F₄ := F.unch h7 hn fW U₄
  obtain rx₄ : sv c base s₄ RX = c.mont c.C.gx := by
    rw [o O₄ (by decide) (by decide), e₃]; exact (vW' U₂ (by decide) (by decide) (by decide)).trans F.gx
  obtain ry₄ : sv c base s₄ RY = c.mont c.C.gy := e₄.trans ((vW' U₃ (by decide) (by decide) (by decide)).trans F.gy)
  obtain ku₄ : sv c base s₄ K = sv c base s U := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), e₂, o O₁ (by decide) (by decide)]
  obtain kd₄ : sv c base s₄ D = sv c base s K := by
    rw [o O₄ (by decide) (by decide), o O₃ (by decide) (by decide), o O₂ (by decide) (by decide), e₁]
  obtain eG : ptQ c base s₄ = G c.C := by
    show Point.affine (toM _ _ (sv c base s₄ RX)) (toM _ _ (sv c base s₄ RY)) = Point.affine _ _
    rw [rx₄, ry₄, toM_cmont hc, toM_cmont hc]
  -- `[u]G`.
  refine WP.seq (WP.mono (mulFnW_ok hc h4 hC (.inr ha3)
    (by rw [ku₄]; exact Nat.lt_of_lt_of_le hM.u_lt hc.n_bits) hs₄ F₄.mp F₄.zero F₄.onep F₄.ap F₄.b3p
    (lt_of_eq_of_lt rx₄ (hmont _)) (lt_of_eq_of_lt ry₄ (hmont _)) (by rw [eG]; exact hc.onG))
    fun s₅ ⟨g₅, _, rd₅, wr₅, U₅', M₅, L₅, R₅⟩ => ?_)
  obtain K₅ : KeepRegs (powClob c.n) s₄ s₅ := ⟨g₅, rd₅, wr₅⟩
  rw [eG, ku₄] at R₅
  obtain hs₅ := hs₄.of_keepRegs K₅ (rdi_not_powClob _)
  obtain U₅ := tr U₄ (cm U₅')
  -- `U = [u]G`, `R = O`.
  refine WP.seq (WP.mono (save_ok hc hs₅) fun s₆ ⟨hs₆, k₆, U₆', ux₆, uy₆, uz₆, _⟩ => ?_)
  obtain U₆ := tr U₅ (cl (by decide) U₆')
  -- `v` to `K`, `P` to `R`.
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₆ (o := K) (a := V) (by decide) (by decide) (by decide))
    fun s₇ ⟨e₇, k₇, O₇⟩ => ?_
  obtain hs₇ := hs₆.of_keepRegs k₇ (by decide)
  refine WP.mono (copySl_ok hc hs₇ (o := RX) (a := PX) (by decide) (by decide) (by decide))
    fun s₈ ⟨e₈, k₈, O₈⟩ => ?_
  obtain hs₈ := hs₇.of_keepRegs k₈ (by decide)
  refine WP.mono (copySl_ok hc hs₈ (o := RY) (a := PY) (by decide) (by decide) (by decide))
    fun s₉ ⟨e₉, k₉, O₉⟩ => ?_
  obtain hs₉ := hs₈.of_keepRegs k₉ (by decide)
  obtain U₇ := tr U₆ (c1 (by decide) O₇)
  obtain U₈ := tr U₇ (c1 (by decide) O₈)
  obtain U₉ := tr U₈ (c1 (by decide) O₉)
  obtain F₉ := F.unch h7 hn fW U₉
  obtain rx₉ : sv c base s₉ RX = sv c base s PX := by
    rw [o O₉ (by decide) (by decide), e₈]; exact vW' U₇ (by decide) (by decide) (by decide)
  obtain ry₉ : sv c base s₉ RY = sv c base s PY := e₉.trans (vW' U₈ (by decide) (by decide) (by decide))
  obtain kv₉ : sv c base s₉ K = sv c base s V := by
    rw [o O₉ (by decide) (by decide), o O₈ (by decide) (by decide), e₇]
    exact vW' U₆ (by decide) (by decide) (by decide)
  obtain hz : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    change toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]; exact toM_one (unitMod_pow_two hc.p_odd _)
  obtain eP : ptQ c base s₉ = P := by
    obtain hrep₁ : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P := by
      rw [← hz]; exact hrep
    show Point.affine (toM _ _ (sv c base s₉ RX)) (toM _ _ (sv c base s₉ RY)) = _
    rw [rx₉, ry₉]; exact (Rep.eq_affine hC hrep₁).symm
  -- `[v]P`.
  refine WP.seq (WP.mono (mulFnW_ok hc h4 hC (.inr ha3)
    (by rw [kv₉]; exact Nat.lt_of_lt_of_le hM.v_lt hc.n_bits) hs₉ F₉.mp F₉.zero F₉.onep F₉.ap F₉.b3p
    (by rw [rx₉]; exact hM.px_lt) (by rw [ry₉]; exact hM.py_lt) (by rw [eP]; exact hP))
    fun s₁₀ ⟨g₁₀, _, rd₁₀, wr₁₀, U₁₀', M₁₀, L₁₀, R₁₀⟩ => ?_)
  obtain K₁₀ : KeepRegs (powClob c.n) s₉ s₁₀ := ⟨g₁₀, rd₁₀, wr₁₀⟩
  rw [eP, kv₉] at R₁₀
  obtain hs₁₀ := hs₉.of_keepRegs K₁₀ (rdi_not_powClob _)
  obtain U₁₀ := tr U₉ (cm U₁₀')
  obtain F₁₀ := F.unch h7 hn fW U₁₀
  obtain V₁₀ : Unch base (slW c [K, RX, RY] ++ (mulSaveW c ++ mulWW c)) s₆.mem s₁₀.mem := by
    have : Unch base (slW c [K, RX, RY]) s₆.mem s₉.mem := O₇.unch.trans (O₈.unch.trans O₉.unch)
    exact this.trans U₁₀'
  obtain u₁₀ : ∀ {i}, i ∈ [UX, UY, UZ] → sv c base s₁₀ i = sv c base s₆ i := fun {i} hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      exact sv_unch V₁₀ h7 hn (by decide) (apart_append (apart_slW (by decide)) (apMU (by decide)))
  -- The sum.
  refine WP.seq (WP.mono (sumWP_ok h4 hc ha3.2 hs₁₀ F₁₀ (fun i hi => ?_))
    fun s₁₁ ⟨hs₁₁, rd₁₁, wr₁₁, U₁₁', _, rx₁₁, rz₁₁, t₁₁⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt_of_eq_of_lt F₁₀.ap (hmont _)
    · exact lt_of_eq_of_lt F₁₀.b3p (hmont _)
    · rw [u₁₀ (by decide), ux₆]; exact L₅ _ (List.mem_cons_self ..)
    · rw [u₁₀ (by decide), uy₆]; exact L₅ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [u₁₀ (by decide), uz₆]
      exact L₅ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    · exact L₁₀ _ (List.mem_cons_self ..)
    · exact L₁₀ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact L₁₀ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  obtain kd₁₁ : sv c base s₁₁ D = sv c base s K := by
    rw [← kd₄]
    refine (sv_unch U₁₁' h7 hn (by decide) (apart_slW (by decide))).trans ?_
    refine (sv_unch V₁₀ h7 hn (by decide)
      (apart_append (apart_slW (by decide)) (apMU (by decide)))).trans ?_
    refine (sv_unch U₆' h7 hn (by decide) (apart_slW (by decide))).trans ?_
    exact sv_unch U₅' h7 hn (by decide) (apMU (by decide))
  -- `r` back to `K`.
  refine WP.mono (copySl_ok hc hs₁₁ (o := K) (a := D) (by decide) (by decide) (by decide))
    fun s₁₂ ⟨e₁₂, k₁₂, O₁₂⟩ => h s₁₂ ?_
  obtain U₁₂ : Unch base (ptsWr c) s.mem s₁₂.mem := tr (tr U₁₀ (cl (by decide) U₁₁')) (c1 (by decide) O₁₂)
  obtain tt : ∀ {i}, i < 45 → i ≠ K → tmv c.C c.n base s₁₂ (c.sl i) = tmv c.C c.n base s₁₁ (c.sl i) :=
    fun hi hik => by
      show toM _ _ (sv c base s₁₂ _) = toM _ _ (sv c base s₁₁ _)
      rw [o O₁₂ hi hik]
  obtain tu : ∀ {i j}, i ∈ [UX, UY, UZ] → sv c base s₆ i = sv c base s₅ j →
      tmv c.C c.n base s₁₀ (c.sl i) = tmv c.C c.n base s₅ (c.sl j) := fun hi e => by
    show toM _ _ (sv c base s₁₀ _) = toM _ _ (sv c base s₅ _)
    rw [u₁₀ hi, e]
  obtain ta : tmv c.C c.n base s₁₀ (c.sl AP) = Fin.ofNat c.C.p c.C.a := by
    show toM _ _ (wordsVal s₁₀.mem base (c.sl AP) c.n) = _
    rw [F₁₀.ap]; exact toM_cmont hc _
  obtain tb : tmv c.C c.n base s₁₀ (c.sl B3P) = Fin.ofNat c.C.p (3 * c.C.b) := by
    show toM _ _ (wordsVal s₁₀.mem base (c.sl B3P) c.n) = _
    rw [F₁₀.b3p]; exact toM_cmont hc _
  obtain rm₁₂ : sv c base s₁₂ RM' = sv c base s RM' := vW' U₁₂ (by decide) (by decide) (by decide)
  refine ⟨hs₁₁.of_keepRegs k₁₂ (by decide),
    by rw [k₁₂.wr, wr₁₁, K₁₀.wr, k₉.wr, k₈.wr, k₇.wr, k₆.wr, K₅.wr, k₄.wr, k₃.wr, k₂.wr, k₁.wr, hM.wr],
    by rw [k₁₂.rd, rd₁₁, K₁₀.rd, k₉.rd, k₈.rd, k₇.rd, k₆.rd, K₅.rd, k₄.rd, k₃.rd, k₂.rd, k₁.rd, hM.rd],
    F.unch h7 hn fW U₁₂, by rw [e₁₂, kd₁₁, hM.k], ?_,
    by rw [rm₁₂]; exact hM.rm_lt, by rw [rm₁₂]; exact hM.rm,
    by rw [o O₁₂ (by decide) (by decide)]; exact rx₁₁, by rw [o O₁₂ (by decide) (by decide)]; exact rz₁₁,
    ⟨_, _, _, _, _, _, R₅, R₁₀, by
      rw [tt (by decide) (by decide), tt (by decide) (by decide), tt (by decide) (by decide), t₁₁, ta, tb,
        tu (by decide) ux₆, tu (by decide) uy₆, tu (by decide) uz₆]⟩, ?_⟩
  · rw [U₁₂.word (fun w hw => ?_) (by have := sl_leW c h7 (i := FLAG) (by decide); omega_arith)]
    · exact hM.flag
    · exact (apW (i := FLAG) (by decide) (by decide) (by decide)) w hw |>.elim
        (fun h => Or.inl (by omega_arith)) (fun h => Or.inr h)
  · obtain hWW : ∀ w ∈ mulSaveW c ++ mulWW c, w.1 + w.2 ≤ wide := by
      simp only [mulWW, slW, winX, Cfg.winK, Cfg.winBits, Cfg.sl, h4, otherI, List.map_cons,
        List.cons_append, List.nil_append, List.map]
      decide
    refine unch_whole (hM.unch.trans U₁₂) fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]; exact Nat.le_of_eq (Nat.zero_add _)
    rcases List.mem_append.mp hw with hw | hw
    swap
    · exact hWW w hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact slW_le84 h7 (by decide) w hw
      · rw [List.mem_singleton.mp hw]; have := bitsAt_le_pad c h7 (j := 0) (by decide); have hsz : wide = 8192 := rfl; have hsz₁ : size = 6784 := rfl; dsimp only; omega_arith


end VG.Proof.Ecdsa.Verify.X86_64
