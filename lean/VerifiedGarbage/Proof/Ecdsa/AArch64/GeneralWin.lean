module
-- separate module: the shared window method of every curve whose verification shares a complete addition, which P-192 and the Brainpool curves will import too

public import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralWin
public import VerifiedGarbage.Proof.Ecdsa.AArch64.MulFn
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowC
public import VerifiedGarbage.Proof.Ecdh.AArch64.Window
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.SumAll
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# `vg_<curve>_mul` by windows of calls of the verification's complete addition, and `R = [k]P` by its call

`GeneralWin.mulFn`: the window method (`windowC_ok`) on `Q`'s copy, its slots
numbered slots apart as it needs (`gwLay`), its selection a loop
(`selV_ok`), every addition and doubling the verification's complete addition
(`gwAdd`: `sum_keepD_ok` and `Law.add`), between keeping `x19` and `x30` in
`EXPN`'s slot and restoring them (`gwFn_ok`). `gwAt_ok`: `R = [k]P` by a call of
the function, as `mulAt_ok`, with `3 b R` at `EXPP`'s slot.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open VG.Proof.Ecdsa.Verify.AArch64.JointKit (sumR sumW sum_keepD_ok rcbAdd_swap)
open VG.Proof.Ecdh.AArch64 (tblI winX sl_le' offset_eq apart_winX fixedOk_winX)

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

/-! ## The slots -/

/-- The indices of the slots the window method reads only. -/
def gwRo : List Nat := [AP, BM, ZERO, ACC, PT, ONEP]
/-- The indices of the other slots it writes but the table's. -/
def gwOther : List Nat := [RX, RY, RZ, TX, TY, TZ, WK, T0, T1, T2, T3, T4, T5, DX, DY, DZ]

theorem gwTbl_eq (c : Cfg) : winTblSlots (GeneralWin.winM c) = tblI.map c.sl := by
  simp only [winTblSlots, tblI, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  show c.sl WT + 8 * c.n * i = c.sl (WT + i)
  rw [sl_eq c WT, sl_eq c (WT + i) (by simp only [WT, TMP]; omega_arith), Nat.mul_add, Nat.add_assoc]

theorem gwSlots_eq (c : Cfg) : winSlots (GeneralWin.winM c) = (gwRo ++ gwOther ++ tblI).map c.sl := by
  rw [winSlots, gwTbl_eq, List.map_append, List.map_append]; rfl

theorem gwWs_eq (c : Cfg) : winWs (GeneralWin.winM c) = (gwOther ++ tblI).map c.sl := by
  rw [winWs, gwTbl_eq, List.map_append]; rfl

theorem gwW_eq (c : Cfg) : winW (GeneralWin.winM c) = slW c (gwOther ++ tblI ++ [TMP]) := by
  rw [winW, gwWs_eq]; simp only [slW, List.map_append, List.map_map]; rfl

theorem gwIdx_lt : ∀ i ∈ gwRo ++ gwOther ++ tblI, i < 112 ∧ i ≠ MP ∧ i ≠ TMP ∧ i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 := by
  decide

theorem gw_lay_map (hc : BaseCfgOk c) (h4 : c.n = 4) {M : Mod} (hmo : M.mo = c.sl MP) (htmp : M.tmp = c.sl TMP)
    (hMn : M.n = c.n) {l : List Nat} (hl : ∀ i ∈ l, i < 112 ∧ i ≠ MP ∧ i ≠ TMP ∧ i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82) :
    Lay M (size c) (· ∈ l.map c.sl) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [hMn]; exact sl_le' c hc.n10 (by have := size_ge c; omega) (hl i hi).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [hMn]; exact sl_apart c (fun h => hxy (h ▸ rfl)) (.inl (hl i hi).2.2.1) (.inl (hl j hj).2.2.1)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [hMn, hmo]; exact sl_apart c (hl i hi).2.1 (.inl (hl i hi).2.2.1) (.inl (by decide))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [hMn, htmp]; exact sl_apart c (hl i hi).2.2.1 (.inl (hl i hi).2.2.1) (.inr (hl i hi).2.2.2)

/-- What the proofs need of a curve and its function's code, besides `BaseCfgOk`. -/
structure WinKit (c : Cfg) : Prop where
  n4 : c.n = 4
  tmp : c.sl WB + 4 * (16 * c.n + 1) ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl WB
  v : (GeneralWin.mulFn c).allInstrs (fun i => (!vclobbers i .v29) && keepsV i) = true
  nf : (GeneralWin.mulFn c).noFrames = true

theorem gwLay (hc : BaseCfgOk c) (hk : WinKit c) : WinLay (GeneralWin.winM c) (size c) := by
  have hn := hc.n0
  have h7 := hc.n10
  have hJ : (GeneralWin.winM c).J = 16 * c.n + 1 := rfl
  have hb : (GeneralWin.winM c).bits = c.sl WB := rfl
  have hK : (GeneralWin.winM c).tbl = c.sl WT := rfl
  have hMn : (GeneralWin.winM c).M.n = c.n := rfl
  refine ⟨?_, ?_, ?_, ?_, hn, ⟨by omega_arith, by omega_arith⟩, ?_, ?_⟩
  · rw [gwSlots_eq]; exact gw_lay_map hc hk.n4 rfl rfl rfl gwIdx_lt
  · exact map_sl_disj hn (l₁ := gwRo) (l₂ := gwOther) (by decide)
  · exact map_sl_nodup hn (l := gwOther) (by decide)
  · intro x hx
    obtain hx' : x ∈ (gwRo ++ gwOther).map c.sl := by rw [List.map_append]; exact hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
    obtain key : ∀ i ∈ gwRo ++ gwOther, i < WT ∧ i ≠ TMP := by decide
    rw [hK, hMn]; exact Or.inl (sl_lt c (key i hi).1 (key i hi).2)
  · rw [hb, hJ]; simp (disch := decide) only [sl_eq]; show 64 + 8 * c.n * 55 + _ ≤ size c
    have := hc.size_cases
    have : 8 * c.n * 55 ≤ 8 * 9 * 55 := Nat.mul_le_mul_right _ (by omega_arith)
    omega_arith
  · intro w hw
    rw [gwW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [hb, hJ]
    obtain key : ∀ i ∈ gwOther ++ tblI ++ [TMP], i = TMP ∨ (i < WB ∧ i ≠ TMP) ∨ WT ≤ i := by decide
    rcases key i hi with h | ⟨h, hT⟩ | h
    · subst h; exact hk.tmp
    · exact Or.inr (sl_lt c h hT)
    · refine Or.inl ?_
      have := Nat.mul_le_mul_left (8 * c.n) h
      dsimp only
      rw [sl_eq c WB, sl_eq c i (by simp only [WT, TMP] at h ⊢; omega_arith)]
      show 64 + 8 * c.n * 55 + 4 * (16 * c.n + 1) ≤ 64 + 8 * c.n * i
      have : 8 * c.n * 87 ≤ 8 * c.n * i := this
      have : 8 * c.n * 87 = 8 * c.n * 55 + 256 * c.n := by omega_arith
      omega_arith

theorem gwA (hc : BaseCfgOk c) (hk : WinKit c) : WinA (GeneralWin.winM c) where
  sl x hx := by
    rw [gwSlots_eq] at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact sl_mod8 c i
  mod := MP'_A c
  call f m' h := nomatch (callOf_small (M := c.MP') (by show c.n ≤ 4; rw [hk.n4])).symm.trans h
  bits4 := by
    have h7 := hc.n10
    show c.sl WB + 3 < 4096
    simp (disch := decide) only [sl_eq]; show 64 + 8 * c.n * 55 + 3 < 4096
    have : 8 * c.n * 55 ≤ 8 * 9 * 55 := Nat.mul_le_mul_right _ (by omega_arith)
    omega_arith

/-! ## Keeping `x19` and `x30` -/

theorem stp_x0_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 16 ≤ size) (ha : d % 8 = 0) (h504 : d ≤ 504) (t1 t2 : Reg) :
    WP isa (.block [.stp t1 t2 .x0 d]) s fun s' =>
      s' = { s with mem := (s.mem.writeW (off base d) (s.gpr t1)).writeW (off base (d + 8)) (s.gpr t2) } := by
  have e8 : (8 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have h1 : InRegions s.wr (s.gpr .x0 + BitVec.ofNat 64 d) 8 := hs.st (by omega_arith)
  have h2 : InRegions s.wr (s.gpr .x0 + BitVec.ofNat 64 d + 8) 8 := by
    rw [e8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hs.st hd
  apply WP.of_runBlock
  simp only [runBlock_cons, reduceExec, ha, h504, and_self, ite_true,
    State.store, h1, Option.bind_some, read_x, BitVec.setWidth_eq]
  simp only [h2, ↓reduceIte, runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  rw [hs.x0, e8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rfl

theorem ldp_x0_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 16 ≤ size) (ha : d % 8 = 0) (h504 : d ≤ 504) {t1 t2 : Reg} (ht : t1 ≠ t2) :
    WP isa (.block [.ldp t1 t2 .x0 d]) s fun s' =>
      s'.gpr t1 = word s.mem base d ∧ s'.gpr t2 = word s.mem base (d + 8) ∧ Keeps [t1, t2] s s' := by
  have e8 : (8 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have h1 : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 d) 8 := hs.ld (by omega_arith)
  have h2 : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 d + 8) 8 := by
    rw [e8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hs.ld hd
  apply WP.of_runBlock
  simp only [runBlock_cons, runBlock_nil, runStep_some, reduceExec, ne_eq, ht, not_false_eq_true, ha,
    h504, and_self, ite_true, State.load, h1, h2, Option.bind_some, Option.map_some, BitVec.setWidth_eq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · rw [RegUpd.gpr_write_of_ne _ _ _ ht, RegUpd.gpr_write_self, hs.x0]; rfl
  · rw [RegUpd.gpr_write_self, hs.x0, e8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [RegUpd.gpr_write_of_ne _ _ _ hr.2, RegUpd.gpr_write_of_ne _ _ _ hr.1]

/-! ## The additions -/

/-- The verification's complete addition is the window method's addition, from
a state whose `a R` and `3 b R` the window method keeps. -/
theorem gwAdd (hc : BaseCfgOk c) (hC : Law c.C) {base : Addr} {s₀ : State}
    (hap : sv c base s₀ AP = c.mont c.C.a) (hb3 : sv c base s₀ EXPP = c.mont (3 * c.C.b)) :
    ∀ t, Unch base (winW (GeneralWin.winM c)) s₀.mem t.mem →
      WAddAt (GeneralWin.winM c) c.C base (size c) (GeneralSum.sum c) t := by
  intro t U P Q hs hM hlt hP hQ hR hE
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  rw [gwW_eq] at U
  obtain ap₀ : sv c base t AP = c.mont c.C.a := (sv_unch U h7 hn (i := AP) (by decide) (apart_slW (by decide))).trans hap
  obtain b3₀ : sv c base t EXPP = c.mont (3 * c.C.b) :=
    (sv_unch U h7 hn (i := EXPP) (by decide) (apart_slW (by decide))).trans hb3
  obtain tA : tmv c.C c.n base t (c.sl AP) = Fin.ofNat c.C.p c.C.a := by
    show toM _ _ (sv c base t AP) = _; rw [ap₀]; exact toM_cmont hc _
  obtain tB : tmv c.C c.n base t (c.sl EXPP) = Fin.ofNat c.C.p (3 * c.C.b) := by
    show toM _ _ (sv c base t EXPP) = _; rw [b3₀]; exact toM_cmont hc _
  obtain hl6 : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ], sv c base t i < c.C.p := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlt _ List.mem_cons_self
    · exact hlt _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  refine WP.mono (sum_keepD_ok hc hs (fun h => by rw [tA, h]; rfl) hM (fun i hi => ?_))
    fun s' ⟨⟨K', hs', _, _, V', _, ⟨lz, lx, ly⟩, v'⟩, dx, dy, dz⟩ => ?_
  · simp only [sumR, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | h | h | h | h | h | h
    · rw [ap₀]; exact hmont _
    · rw [b3₀]; exact hmont _
    all_goals exact hl6 _ (by simp [h])
  rw [tA, tB, rcbAdd_swap] at v'
  obtain rR := hC.add hP hQ hR hE v'.symm
  obtain tD : ∀ {i j}, sv c base s' i = sv c base s' j → tmv c.C c.n base s' (c.sl i) = tmv c.C c.n base s' (c.sl j) :=
    fun h => by show toM _ _ (sv c base s' _) = toM _ _ (sv c base s' _); rw [h]
  refine ⟨hs', K', V'.mono fun w hw => ?_, fun x hx => ?_, rR, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    simp only [sumW, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [GeneralWin.winM, Cfg.winCfg, Cfg.pt, rcbW, Cfg.rcbSlots, Cfg.MP']
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lx
    · exact ly
    · exact lz
    · exact lt_of_eq_of_lt dx lx
    · exact lt_of_eq_of_lt dy ly
    · exact lt_of_eq_of_lt dz lz
  · show Rep c.C (tmv c.C c.n base s' (c.sl DX)) (tmv c.C c.n base s' (c.sl DY)) (tmv c.C c.n base s' (c.sl DZ)) _
    rw [tD dx, tD dy, tD dz]; exact rR

/-! ## The function -/

/-- What the function writes: `ACC`'s and `PT`'s slots (its copy of `Q`),
`EXPN`'s (where it keeps `x19` and `x30`), the recoded scalar and its bits,
and the window method's slots. -/
abbrev gwW (c : Cfg) : List (Nat × Nat) := slW c [ACC, PT, EXPN] ++ (winX c ++ slW c (gwOther ++ tblI ++ [TMP]))

theorem combClob_four : ∀ r ∈ combClob 4, r = .x19 ∨ r ∈ clob 4 := by decide

/-- `vg_<curve>_mul`: `R = [k]Q` for the `k` in `K`'s slot and the point `Q` on
the curve in `R`'s first two slots, from `p`, zero, one, `a R`, `b R` and
`3 b R` (at `EXPP`) in their slots; it changes only `invClob`'s registers. -/
theorem gwFn_ok (hc : BaseCfgOk c) (hk : WinKit c) (hC : Law c.C) {base : Addr} {s : State}
    (hs : Scr s base (size c)) (hmp : sv c base s MP = c.C.p) (hz : sv c base s ZERO = 0)
    (hone : sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p) (hap : sv c base s AP = c.mont c.C.a)
    (hbm : sv c base s BM = c.mont c.C.b) (hb3 : sv c base s EXPP = c.mont (3 * c.C.b))
    (hqx : sv c base s RX < c.C.p) (hqy : sv c base s RY < c.C.p)
    (hQ : onCurve c.C (ptQ c base s) = true) :
    WP isa (GeneralWin.mulFn c) s fun s' => KeepRegs (invClob c) s s' ∧ Unch base (gwW c) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s K) (ptQ c base s)) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz := hc.size_cases
  have h4 := hk.n4
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size c := fun hi => sl_le c h7 hi
  obtain m8 := sl_mod8 c
  obtain ap : ∀ {i j}, i ≠ j → i ≠ TMP → j ≠ TMP → c.sl i ≤ c.sl j ∨ c.sl j + 8 * c.n ≤ c.sl i :=
    fun h hi hj => by rcases sl_apart c h (.inl hi) (.inl hj) with h | h <;> omega_arith
  obtain hEN : c.sl EXPN = 480 := by rw [sl_eq c EXPN (by decide), h4]; rfl
  rw [GeneralWin.mulFn]
  -- `x19` and `x30` into `EXPN`'s slot, and `Q` to `ACC` and `PT`.
  refine WP.seq ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (stp_x0_ok hs (d := c.sl EXPN) (by rw [hEN]; omega_using [hsz]) (by rw [hEN]; try decide)
    (by rw [hEN]; try decide) .x19 .x30) fun s₁ e₁ => ?_
  obtain hs₁ : Scr s₁ base (size c) := by rw [e₁]; exact ⟨hs.x0, hs.wr, hs.nowrap, hs.enc⟩
  obtain k₁ : KeepRegs [] s s₁ := by rw [e₁]; exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  obtain m₁ : s₁.mem = (s.mem.writeW (off base (c.sl EXPN)) (s.gpr .x19)).writeW
      (off base (c.sl EXPN + 8)) (s.gpr .x30) := by rw [e₁]
  obtain O₁ : Outside base (c.sl EXPN) (8 * c.n) s.mem s₁.mem := by
    rw [m₁]
    exact ((writeW_outside s.mem base (d := c.sl EXPN) (s.gpr .x19) (by omega_arith)).mono (Nat.le_refl _)
      (by omega_arith)).trans ((writeW_outside _ base (d := c.sl EXPN + 8) (s.gpr .x30) (by omega_arith)).mono
        (by omega_arith) (by omega_arith))
  obtain w19 : word s₁.mem base (c.sl EXPN) = s.gpr .x19 := by
    rw [m₁, (writeW_outside _ base (d := c.sl EXPN + 8) (s.gpr .x30) (by omega_arith)).word (by omega_arith)
      (by omega_arith), word_writeW_self]
  obtain w30 : word s₁.mem base (c.sl EXPN + 8) = s.gpr .x30 := by rw [m₁, word_writeW_self]
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok (size := size c) c.n hs₁ (o := c.sl ACC) (a := c.sl RX)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide))) fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (copy_ok (size := size c) c.n hs₂ (o := c.sl PT) (a := c.sl RY)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide))) fun s₃ ⟨v₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain U₃ : Unch base (slW c [EXPN, ACC, PT]) s.mem s₃.mem := O₁.unch.trans (O₂.unch.trans O₃.unch)
  obtain e₃ : ∀ {i}, i < 45 → i ∉ [EXPN, ACC, PT] → sv c base s₃ i = sv c base s i := fun hi hl =>
    sv_unch U₃ h7 hn hi (apart_slW hl)
  obtain acc₃ : sv c base s₃ ACC = sv c base s RX :=
    (sv_unch O₃.unch h7 hn (i := ACC) (by decide) (apart_slW (l := [PT]) (by decide))).trans
      (v₂.trans (sv_unch O₁.unch h7 hn (i := RX) (by decide) (apart_slW (l := [EXPN]) (by decide))))
  obtain pt₃ : sv c base s₃ PT = sv c base s RY :=
    v₃.trans ((sv_unch O₂.unch h7 hn (i := RY) (by decide) (apart_slW (l := [ACC]) (by decide))).trans
      (sv_unch O₁.unch h7 hn (i := RY) (by decide) (apart_slW (l := [EXPN]) (by decide))))
  obtain kk₃ : sv c base s₃ K = sv c base s K := e₃ (by decide) (by decide)
  -- `k + 8 Σ_{j<J} 16^j` and its bits.
  obtain hk' : wordsVal s₃.mem base (c.sl K) c.n < 2 ^ (64 * c.n) := wordsVal_lt _ _ _ _
  obtain hrec := recode_lt hk'
  obtain hWK : c.sl WK + 16 * c.n ≤ size c := by
    have := sl_le' c h7 (by have := size_ge c; have := hk.n4; omega) (i := WK + 1) (by decide)
    simp (disch := decide) only [sl_eq] at this ⊢; rw [Nat.mul_add] at this; omega_arith
  obtain hKW := sl_lt c (show K < WK by decide) (show K ≠ TMP by decide)
  obtain h16 : (16 : Nat) ^ (16 * c.n + 1) ≤ 2 ^ (64 * (c.n + 1)) := by
    rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  have hJ : (GeneralWin.winM c).J = 16 * c.n + 1 := rfl
  have hKk : c.winK = c.sl WK := rfl
  have hB : c.winBits = c.sl WB := rfl
  obtain e69 : c.sl WK + 16 * c.n = c.sl WB := by simp (disch := decide) only [sl_eq]; unfold WK WB; omega_arith
  obtain hB4 : c.sl WB + 8 ≤ 4096 := by
    simp (disch := decide) only [sl_eq]; unfold WB
    have : 8 * c.n * 55 ≤ 8 * 9 * 55 := Nat.mul_le_mul_right _ (by omega_arith)
    omega_arith
  obtain hBs : c.sl WB + 64 * (c.n + 1) ≤ c.sl WT := by
    simp (disch := decide) only [sl_eq]; unfold WB WT
    have : 8 * c.n * 87 = 8 * c.n * 55 + 256 * c.n := by omega_arith
    omega_arith
  rw [Cfg.winPrep]
  refine WP.seq (WP.seq ?_)
  rw [hKk, offset_eq]
  refine WP.mono (addConst_ok hs₃ (n := c.n) (src := c.sl K) (dst := c.sl WK)
    (c := 8 * geom (16 * c.n + 1)) h0 h7 (sl_le c h7 (i := K) (by decide)) (by omega_arith) (sl_mod8 c _)
    (sl_mod8 c _) (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith)) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (x0_not_clob _)
  rw [hB]
  refine WP.mono (bits_ok hs₄ (n := c.n + 1) (src := c.sl WK) (dst := c.sl WB) (by omega_arith) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) hB4 (Or.inl (by omega_arith))) fun s₅ ⟨b₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  rw [e₄, show wordsVal s₃.mem base (c.sl K) c.n = sv c base s K from kk₃] at b₅
  obtain U₅ : Unch base (winX c) s₃.mem s₅.mem :=
    ((O₄.mono (o' := c.sl WK) (n' := 16 * c.n) (Nat.le_refl _) (by omega_arith)).unch.trans
      ((O₅.mono (o' := c.sl WB) (n' := 64 * (c.n + 1)) (Nat.le_refl _) (by omega_arith)).unch)).mono
      (by intro w hw; simpa [winX, hKk, hB] using hw)
  obtain e₅ : ∀ {i}, i < 45 → i ≠ TMP → i ∉ [EXPN, ACC, PT] → sv c base s₅ i = sv c base s i := fun hi hT hl =>
    (sv_unch U₅ h7 hn hi (apart_winX hi hT)).trans (e₃ hi hl)
  obtain acc₅ : sv c base s₅ ACC = sv c base s RX := (sv_unch U₅ h7 hn (i := ACC) (by decide) (apart_winX (by decide))).trans acc₃
  obtain pt₅ : sv c base s₅ PT = sv c base s RY := (sv_unch U₅ h7 hn (i := PT) (by decide) (apart_winX (by decide))).trans pt₃
  obtain mp₅ : sv c base s₅ MP = c.C.p := (e₅ (by decide) (by decide) (by decide)).trans hmp
  obtain ap₅ : sv c base s₅ AP = c.mont c.C.a := (e₅ (by decide) (by decide) (by decide)).trans hap
  obtain bm₅ : sv c base s₅ BM = c.mont c.C.b := (e₅ (by decide) (by decide) (by decide)).trans hbm
  obtain b3₅ : sv c base s₅ EXPP = c.mont (3 * c.C.b) := (e₅ (by decide) (by decide) (by decide)).trans hb3
  obtain z₅ : sv c base s₅ ZERO = 0 := (e₅ (by decide) (by decide) (by decide)).trans hz
  obtain one₅ : sv c base s₅ ONEP = 2 ^ (64 * c.n) % c.C.p := (e₅ (by decide) (by decide) (by decide)).trans hone
  obtain hM₅ := modP_of hc mp₅
  obtain hF : WinFixed (GeneralWin.winM c) c.C base s₅ (ptQ c base s) (sv c base s K + 8 * geom (16 * c.n + 1)) := by
    refine ⟨?_, ?_, fun x hx => ?_, z₅, ?_, fun t ht => ?_⟩
    · show toM _ _ (sv c base s₅ AP) = _; rw [ap₅]; exact toM_cmont hc _
    · show toM _ _ (sv c base s₅ BM) = _; rw [bm₅]; exact toM_cmont hc _
    · simp only [winRo, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lt_of_eq_of_lt ap₅ (hmont _)
      · exact lt_of_eq_of_lt bm₅ (hmont _)
      · exact lt_of_eq_of_lt z₅ (by omega_arith)
      · exact lt_of_eq_of_lt acc₅ hqx
      · exact lt_of_eq_of_lt pt₅ hqy
      · exact lt_of_eq_of_lt one₅ (Nat.mod_lt _ (by omega_arith))
    · show Rep _ (toM c.C.p (2 ^ (64 * c.n)) (sv c base s₅ ACC)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base s₅ PT))
        (toM c.C.p (2 ^ (64 * c.n)) (sv c base s₅ ONEP))
        (Point.affine (toM c.C.p (2 ^ (64 * c.n)) (sv c base s RX)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base s RY)))
      rw [acc₅, pt₅, one₅, toM_one hpR]
      exact rep_affine' hC _ _
    · rw [hJ] at ht
      exact b₅ t (by omega_arith)
  -- The windows.
  obtain hxy : (GeneralWin.winM c).E.y = (GeneralWin.winM c).E.x + 32 := by
    show c.sl TY = c.sl TX + 32; rw [sl_eq c TY (by decide), sl_eq c TX (by decide), h4]; decide
  obtain hyz : (GeneralWin.winM c).E.z = (GeneralWin.winM c).E.x + 64 := by
    show c.sl TZ = c.sl TX + 64; rw [sl_eq c TZ (by decide), sl_eq c TX (by decide), h4]; decide
  obtain hE16 : (GeneralWin.winM c).E.x % 16 = 0 := by
    show c.sl TX % 16 = 0; rw [sl_eq c TX (by decide), h4]; decide
  obtain hone' : (GeneralWin.winM c).one < 2 ^ 256 := by
    have := hc.p_lt; rw [h4] at this; exact Nat.lt_trans (hmont 1) this
  obtain htb : (GeneralWin.winM c).tbl < 65536 := by
    show c.sl WT < 65536; rw [sl_eq c WT (by decide), h4]; decide
  have hsel : SelOkP (GeneralWin.winM c) (size c) (WinCfg.selV (GeneralWin.winM c)) := selV_ok (GeneralWin.winM c) (size := size c) h4 (by show 3 * c.n / 2 = 6; rw [h4]) hxy hyz hE16 hone' htb
  obtain hrec' : sv c base s K + 8 * geom (16 * c.n + 1) < 16 ^ (GeneralWin.winM c).J := by
    rw [hJ, show sv c base s K = wordsVal s₃.mem base (c.sl K) c.n from kk₃.symm]; exact hrec
  refine WP.seq (WP.mono (windowC_ok (gwLay hc hk) (gwA hc hk) hC hQ hc.p_lt (hmont 1)
    (show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 by rw [toM_cmont hc]; rfl) hs₅ hM₅ hF hrec'
    (Nat.le_add_left _ _) hsel (gwAdd hc hC ap₅ b3₅)) fun s₆ ⟨K₆, U₆, M₆, L₆, R₆⟩ => ?_)
  rw [gwW_eq] at U₆
  rw [hJ, Nat.add_sub_cancel] at R₆
  obtain hs₆ := hs₅.of_keepRegs K₆ (fun h => (List.mem_cons.mp h).elim (by decide) (x0_not_combClob h7))
  -- `x19` and `x30` back.
  obtain U₁₆ : Unch base (slW c [ACC, PT] ++ (winX c ++ slW c (gwOther ++ tblI ++ [TMP]))) s₁.mem s₆.mem :=
    (O₂.unch.trans O₃.unch).trans (U₅.trans U₆)
  obtain apE : ∀ w ∈ slW c [ACC, PT] ++ (winX c ++ slW c (gwOther ++ tblI ++ [TMP])),
      c.sl EXPN + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl EXPN :=
    apart_append (apart_slW (by decide)) (apart_append (apart_winX (i := EXPN) (by decide)) (apart_slW (by decide)))
  obtain w19₆ : word s₆.mem base (c.sl EXPN) = s.gpr .x19 := by
    rw [U₁₆.word (fun w hw => by have := apE w hw; omega_arith) (by omega_arith), w19]
  obtain w30₆ : word s₆.mem base (c.sl EXPN + 8) = s.gpr .x30 := by
    rw [U₁₆.word (fun w hw => by have := apE w hw; omega_arith) (by omega_arith), w30]
  refine WP.mono (ldp_x0_ok hs₆ (d := c.sl EXPN) (by rw [hEN]; omega_using [hsz]) (by rw [hEN]; try decide)
    (by rw [hEN]; try decide) (show Reg.x19 ≠ .x30 by decide)) fun s₇ ⟨g19, g30, k₇⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [k₇.rd, K₆.rd, k₅.rd, k₄.rd, k₃.rd, k₂.rd, k₁.rd],
    by rw [k₇.wr, K₆.wr, k₅.wr, k₄.wr, k₃.wr, k₂.wr, k₁.wr],
    by rw [k₇.sp, K₆.sp, k₅.sp, k₄.sp, k₃.sp, k₂.sp, k₁.sp]⟩, ?_, by rw [k₇.mem]; exact M₆,
    by rw [k₇.mem]; exact L₆, ?_⟩
  · by_cases h19 : r = .x19
    · subst h19; rw [g19, w19₆]
    by_cases h30 : r = .x30
    · subst h30; rw [g30, w30₆]
    obtain hkp : r ∉ c.invKept := by simp [Cfg.invKept, Cfg.invRegs, h4, h19]
    obtain hcl : r ∉ clob c.n := fun h => hr (List.mem_filter.mpr ⟨h, by simpa using hkp⟩)
    rw [h4] at hcl
    obtain hcc : r ∉ combClob c.n := fun h => by
      rw [h4] at h; rcases combClob_four r h with h | h
      · exact h19 h
      · exact hcl h
    rw [k₇.gpr r (by simp [h19, h30]), K₆.gpr r (fun h => (List.mem_cons.mp h).elim h30 hcc),
      k₅.gpr r (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact h19 rfl | exact hcl (by simp [clob])),
      k₄.gpr r (by rw [h4]; exact hcl), k₃.gpr r (fun h => hcl (by simp at h; simp [h, clob])),
      k₂.gpr r (fun h => hcl (by simp at h; simp [h, clob])), k₁.gpr r (by simp)]
  · rw [k₇.mem]
    refine (O₁.unch.trans U₁₆).mono fun w hw => ?_
    rcases List.mem_append.mp hw with h | h
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) (show EXPN ∈ [ACC, PT, EXPN] by decide))
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.map_subset _ (by decide) h)
      · exact List.mem_append_right _ h
  · obtain e : ∀ x, tmv c.C c.n base s₇ x = tmv c.C c.n base s₆ x := fun x => by
      show toM _ _ _ = toM _ _ _; rw [k₇.mem]
    rw [e, e, e]; exact R₆

/-! ## Its call -/

/-- What a multiplication by a call of the function writes. -/
abbrev gwAtW (c : Cfg) : List (Nat × Nat) := slW c [EXPP] ++ gwW c

theorem fixedOk_gwW : FixedOk c (gwW c) :=
  (fixedOk_slW (by decide)).append (fixedOk_winX.append (fixedOk_slW (by decide)))

theorem fixedOk_gwAtW : FixedOk c (gwAtW c) := (fixedOk_slW (by decide)).append fixedOk_gwW

/-- A slot apart from what the function writes. -/
theorem apart_gwW {i : Nat} (hi : i < 45) (hT : i ≠ TMP)
    (hl : i ∉ [ACC, PT, EXPN, RX, RY, RZ, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
    (hiA : i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 := by first | decide | exact ⟨by omega_arith, by omega_arith⟩) :
    ∀ w ∈ gwW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  refine apart_append (apart_slW (fun h => hl (by simp_all)) hiA)
    (apart_append (apart_winX hi hT) (apart_slW (fun h => ?_) hiA))
  simp only [gwOther, tblI, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at h
  rcases h with (h | ⟨j, -, rfl⟩) | h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hl (by decide) | (simp only [WK] at hi; omega_arith)
  · simp only [WT] at hi; omega_arith
  · exact hT h

/-- The flag's word, apart from what the function and the slots `l` write. -/
theorem flag_unch_gwW {base : Addr} {l : List Nat} {m m' : Mem} (hu : Unch base (slW c l ++ gwW c) m m')
    (h7 : c.n < 10) (h0 : 0 < c.n) (hn : base.toNat + size c ≤ 2 ^ 64) (hl : FLAG ∉ l)
    (hlA : ∀ j ∈ l, j ≠ 54 ∧ j ≠ 61 ∧ j ≠ 82 := by decide) :
    word m' base (c.sl FLAG) = word m base (c.sl FLAG) := by
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  refine hu.word (fun w hw => ?_) (by omega_arith)
  rcases apart_append (apart_slW hl (by decide) hlA) (apart_gwW (c := c) (i := FLAG) (by decide) (by decide) (by decide)) w hw with
    h | h
  · exact Or.inl (by omega_arith)
  · exact Or.inr h

/-- `R = [k]P`, for the `k` in `K`'s slot and the affine point `P` on the curve
at `px` and `py`, by a call of the function: `P` copied to `R`'s first two
slots and `3 b R` to `EXPP`'s slot; the constants are kept. -/
theorem gwAt_ok (hc : BaseCfgOk c) (hk : WinKit c) (hC : Law c.C) {name : String} {px py : Nat}
    (hpx45 : px < 45) (hpy45 : py < 45) (hpxl : px ∉ [RX, RY, EXPP, TMP]) (hpyl : py ∉ [RX, RY, EXPP, TMP])
    (hpyA : py ≠ 54 ∧ py ≠ 61 ∧ py ≠ 82)
    {base : Addr} {g : Reg → BitVec 64} {s : State} (hs : Scr s base (size c)) (F : Fixed c base g s.mem)
    (hpx : sv c base s px < c.C.p) (hpy : sv c base s py < c.C.p)
    (hP : onCurve c.C (.affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py))) = true) :
    WP isa (GeneralWin.mulAt c name px py) s fun s' => KeepRegs (powClob c.n) s s' ∧
      Unch base (gwAtW c) s.mem s'.mem ∧ Fixed c base g s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ))
        (mul (sv c base s K) (.affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py)))) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  have h4 := hk.n4
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size c := fun hi => sl_le c h7 hi
  obtain m8 := sl_mod8 c
  obtain ap : ∀ {i j}, i ≠ j → i ≠ TMP → j ≠ TMP → c.sl i ≤ c.sl j ∨ c.sl j + 8 * c.n ≤ c.sl i :=
    fun h hi hj => by rcases sl_apart c h (.inl hi) (.inl hj) with h | h <;> omega_arith
  rw [GeneralWin.mulAt]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copy_ok (size := size c) c.n hs (o := c.sl RX) (a := c.sl px)
    (sz (by decide)) (sz hpx45) (m8 _) (m8 _) (ap (by simp at hpxl; omega_arith) (by decide) (by simp at hpxl; omega_arith))) fun s₁ ⟨v₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  refine WP.mono (copy_ok (size := size c) c.n hs₁ (o := c.sl RY) (a := c.sl py)
    (sz (by decide)) (sz hpy45) (m8 _) (m8 _) (ap (by simp at hpyl; omega_arith) (by decide) (by simp at hpyl; omega_arith))) fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (setConst_ok hs₂ (n := c.n) (o := c.sl EXPP) (x := c.mont (3 * c.C.b))
    (sz (by decide)) (m8 _) (Nat.lt_trans (hmont _) hc.p_lt)) fun s₃ ⟨b₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain U₃ : Unch base (slW c [RX, RY, EXPP]) s.mem s₃.mem := O₁.unch.trans (O₂.unch.trans O₃.unch)
  have O₁' : Unch base (slW c [RX]) s.mem s₁.mem := O₁.unch
  have O₂' : Unch base (slW c [RY]) s₁.mem s₂.mem := O₂.unch
  have O₃' : Unch base (slW c [EXPP]) s₂.mem s₃.mem := O₃.unch
  obtain e₃ : ∀ {i}, i < 45 → i ∉ [RX, RY, EXPP] → sv c base s₃ i = sv c base s i := fun hi hl =>
    sv_unch U₃ h7 hn hi (apart_slW hl)
  obtain rx₃ : sv c base s₃ RX = sv c base s px :=
    (sv_unch (O₂'.trans O₃') h7 hn (i := RX) (by decide)
      (apart_append (apart_slW (by decide)) (apart_slW (by decide)))).trans v₁
  obtain px₁ : sv c base s₁ py = sv c base s py :=
    sv_unch O₁' h7 hn hpy45 (apart_slW (by simp at hpyl ⊢; omega_arith) hpyA)
  obtain ry₃ : sv c base s₃ RY = sv c base s py :=
    ((sv_unch O₃' h7 hn (i := RY) (by decide) (apart_slW (by decide))).trans v₂).trans px₁
  obtain hq₃ : ptQ c base s₃ = .affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py)) := by
    show Point.affine (toM _ _ (sv c base s₃ RX)) (toM _ _ (sv c base s₃ RY)) = _
    rw [rx₃, ry₃]
  obtain k₃' : sv c base s₃ K = sv c base s K := e₃ (by decide) (by decide)
  -- The call.
  let Rr : Mem → Mem → Prop := fun _ m' => ModOkA c.MP' (size c) c.C.p m' base ∧
    (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal m' base x c.n < c.C.p) ∧
    Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m' base (c.sl RX) c.n))
      (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m' base (c.sl RY) c.n))
      (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m' base (c.sl RZ) c.n))
      (mul (sv c base s K) (.affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py))))
  obtain hpres : ∀ r ∈ preserved, r ∉ clob c.n ∨ r ∈ c.invKept := by
    unfold Cfg.invKept Cfg.invRegs; rw [h4]; decide
  refine WP.mono (fnCall_ok (name := name) (W := gwW c) (R := Rr) hs₃ (fun t ht hm => ?_) hpres hk.v hk.nf)
    fun s₄ ⟨K₄, U₄, M₄, L₄, R₄⟩ => ?_
  · have et : ∀ i, sv c base t i = sv c base s₃ i := fun i => by
      show wordsVal t.mem _ _ _ = wordsVal s₃.mem _ _ _; rw [hm]
    obtain hqt : ptQ c base t = ptQ c base s₃ := by
      show Point.affine (toM _ _ (sv c base t RX)) (toM _ _ (sv c base t RY)) = _
      rw [et, et]
    refine WP.mono (gwFn_ok hc hk hC ht
      (by rw [et, e₃ (by decide) (by decide)]; exact F.mp)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.zero)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.onep)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.ap)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.bm)
      (by rw [et]; exact b₃)
      (by rw [et, rx₃]; exact hpx) (by rw [et, ry₃]; exact hpy)
      (by rw [hqt, hq₃]; exact hP)) fun t' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', ?_⟩
    rw [hqt, hq₃, et, k₃'] at R'
    exact R'
  obtain U : Unch base (gwAtW c) s.mem s₄.mem := (U₃.trans U₄).mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) (by decide))))
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) (by decide))))
      · exact List.mem_append_left _ (List.mem_singleton_self _)
    · exact List.mem_append_right _ hw
  obtain F₄ : Fixed c base g s₄.mem := F.unch h7 hn fixedOk_gwAtW U
  exact ⟨(((k₁.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr, powClob, clob]).trans
      (k₂.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr, powClob, clob])).trans
      (k₃.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr, powClob, clob])).trans K₄,
    U, F₄, M₄, L₄, R₄⟩

end VG.Proof.Ecdsa.AArch64
