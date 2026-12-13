module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralWin
public import VerifiedGarbage.Proof.Ecdsa.AArch64.MulFn
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowC
public import VerifiedGarbage.Proof.Ecdh.AArch64.Window
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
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

theorem gw_lay_map (hc : BaseCfgOk c) {M : Mod} (hmo : M.mo = c.sl MP) (htmp : M.tmp = c.sl TMP)
    (hMn : M.n = c.n) {l : List Nat} (hl : ∀ i ∈ l, i < 112 ∧ i ≠ MP ∧ i ≠ TMP ∧ i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82) :
    Lay M size (· ∈ l.map c.sl) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [hMn]; exact sl_le' c hc.n10 (hl i hi).1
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

theorem gwLay (hc : BaseCfgOk c) (hk : WinKit c) : WinLay (GeneralWin.winM c) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hJ : (GeneralWin.winM c).J = 16 * c.n + 1 := rfl
  have hb : (GeneralWin.winM c).bits = c.sl WB := rfl
  have hK : (GeneralWin.winM c).tbl = c.sl WT := rfl
  have hMn : (GeneralWin.winM c).M.n = c.n := rfl
  refine ⟨?_, ?_, ?_, ?_, hn, ⟨by omega_arith, by omega_arith⟩, ?_, ?_⟩
  · rw [gwSlots_eq]; exact gw_lay_map hc rfl rfl rfl gwIdx_lt
  · exact map_sl_disj hn (l₁ := gwRo) (l₂ := gwOther) (by decide)
  · exact map_sl_nodup hn (l := gwOther) (by decide)
  · intro x hx
    obtain hx' : x ∈ (gwRo ++ gwOther).map c.sl := by rw [List.map_append]; exact hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
    obtain key : ∀ i ∈ gwRo ++ gwOther, i < WT ∧ i ≠ TMP := by decide
    rw [hK, hMn]; exact Or.inl (sl_lt c (key i hi).1 (key i hi).2)
  · rw [hb, hJ]; simp (disch := decide) only [sl_eq]; show 64 + 8 * c.n * 55 + _ ≤ 8192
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
      WAddAt (GeneralWin.winM c) c.C base size (GeneralSum.sum c) t := by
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

end VG.Proof.Ecdsa.AArch64
