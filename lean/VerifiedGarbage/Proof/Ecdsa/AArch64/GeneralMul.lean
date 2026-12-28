module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralMul
public import VerifiedGarbage.Proof.Ecdsa.AArch64.MulFn
public import VerifiedGarbage.Proof.Ecdsa.AArch64.EcwHelpers
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.SumAll
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.Comb
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-!
# `vg_<curve>_mul` by a window of four bits, and `R = [k]P` by its call

`GeneralMul.mulBody`: the table `[0 … 15]P` (`buildW_ok`: entries 0 and 1 by
`vg_ecw_init`, then `R = R + P` stored as each next entry), `R = O`, then for
each nibble of `k` from the top `R = 16 R` (four doublings, each `T = R` by
`vg_ecw_dbl` and `R = R + T`) and `R = R + [d]P` for the nibble `d`, its entry
chosen in constant time by `vg_ecw_select` (`stepW_ok`). Every sum is the
verification's complete addition (`sum_keep_ok`), so `R` represents
`[k >>> 4 j]P` after nibble `j` (`SInv`).
`GeneralMul.mulFn` (`gMulFn_ok`) and `GeneralMul.mulAt` (`gMulAt_ok`) are as
`Cfg.mulFn` and `Cfg.mulAt` (`MulFn.lean`), with `3 b R` at `EXPP`'s slot.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open VG.Proof.Ecdsa.Verify.AArch64.JointKit (sumR sumW sum_keep_ok)

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

/-- The slots the function's sums and copies write. -/
abbrev gLoopW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]

/-- The bytes of the words past the table where the function keeps registers. -/
abbrev gSaveLen (c : Cfg) : Nat := 8 * (GeneralMul.kept c).length

/-- What the helpers write past the slots: `T`'s and `R`'s pieces (a word
past `TZ` and `RZ` for an odd number of words), and the table. -/
abbrev gTblW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl TX, 16 * Ecw.pcs c.n), (c.sl RX, 16 * Ecw.pcs c.n), (GeneralMul.tbl, 256 * Ecw.pcs c.n)]

/-- What the function's body writes. -/
abbrev gBodyW (c : Cfg) : List (Nat × Nat) := gLoopW c ++ gTblW c

/-- What the function writes: the slots, `T`'s and `R`'s pieces, and the table
with the words past it. -/
abbrev gMulW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
    [(c.sl TX, 16 * Ecw.pcs c.n), (c.sl RX, 16 * Ecw.pcs c.n),
      (GeneralMul.tbl, 256 * Ecw.pcs c.n + gSaveLen c)]

theorem gSaveLen_le (c : Cfg) : gSaveLen c ≤ 56 := by
  unfold gSaveLen GeneralMul.kept Cfg.invKept Cfg.invRegs; split <;> simp

theorem kept_ne_x0 (c : Cfg) : ∀ r ∈ GeneralMul.kept c, r ≠ .x0 := by
  unfold GeneralMul.kept Cfg.invKept Cfg.invRegs; split <;> decide

/-! ## Where the slots are -/

/-- The temporary area: slot 2, or for six or eight words the products'
area just below byte 4096. -/
theorem tmp_at (h7 : c.n < 10) :
    c.sl TMP = 64 + 16 * c.n ∨ (64 + 8 * c.n * 45 ≤ c.sl TMP ∧ c.sl TMP + 8 * c.n ≤ 4096) := by
  by_cases hr : c.n = 6 ∨ c.n = 8 ∨ c.n = 9
  · right; rw [sl_tmp c hr]; simp only [Mont.moAt]; omega
  · left; rw [sl_aff c hr]; simp only [TMP]; omega

/-- Slot `i` for `i ≠ TMP`, as a number. -/
theorem sl_n {i : Nat} (h : i ≠ TMP := by sl_ne) : c.sl i = 64 + 8 * c.n * i := sl_eq c i h

theorem pcs_ge (n : Nat) : 24 * n ≤ 16 * Ecw.pcs n := by simp only [Ecw.pcs]; omega
theorem pcs_le {n : Nat} (h : 1 ≤ n) : 16 * Ecw.pcs n ≤ 32 * n := by simp only [Ecw.pcs]; omega

theorem ent_le {n m : Nat} (hm : m < 16) : Ecw.ent n m + 16 * Ecw.pcs n ≤ 4096 + 256 * Ecw.pcs n := by
  have : 16 * Ecw.pcs n * m ≤ 16 * Ecw.pcs n * 15 := Nat.mul_le_mul_left _ (by omega)
  simp only [Ecw.ent, Ecw.tbN]; omega

theorem ent_apart {n m m' : Nat} (h : m ≠ m') :
    Ecw.ent n m + 16 * Ecw.pcs n ≤ Ecw.ent n m' ∨ Ecw.ent n m' + 16 * Ecw.pcs n ≤ Ecw.ent n m := by
  simp only [Ecw.ent, Ecw.tbN]
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; have := Nat.mul_le_mul_left (16 * Ecw.pcs n) (show m + 1 ≤ m' by omega); rw [Nat.mul_succ] at this; omega
  · right; have := Nat.mul_le_mul_left (16 * Ecw.pcs n) (show m' + 1 ≤ m by omega); rw [Nat.mul_succ] at this; omega

/-- The function's registers' words fit the working space. -/
theorem save_le [Full c] (h8 : c.n ≤ 8) : GeneralMul.tbl + 256 * Ecw.pcs c.n + gSaveLen c ≤ size c := by
  have := gSaveLen_le c
  simp only [GeneralMul.tbl, Ecw.pcs]; have := Full.size (c := c); omega

/-- The ranges a slot `i` of the first 45 is apart from: the helpers' pieces and
the table, for `i` not among `R`'s, `T`'s and the next four. -/
theorem apart_gTblW (h7 : c.n < 10) (h0 : 0 < c.n) {i : Nat} (hi : i < 45) (hl : i < RX ∨ RY + 9 < i ∨ i = TMP) :
    ∀ w ∈ gTblW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  have hp := pcs_le h0
  have hTX : c.sl TX = 64 + 8 * c.n * 20 := sl_n
  have hRX : c.sl RX = 64 + 8 * c.n * 14 := sl_n
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  by_cases hT : i = TMP
  · subst hT
    rcases tmp_at (c := c) (by omega) with ht | ⟨ht1, ht2⟩ <;>
      rcases hw with rfl | rfl | rfl <;> simp only [hTX, hRX, GeneralMul.tbl] <;> omega
  · rw [sl_n hT]
    simp only [TMP] at hT
    simp only [RX, RY, TMP] at hl
    have : 8 * c.n * i + 8 * c.n ≤ 8 * c.n * 45 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    rcases hw with rfl | rfl | rfl <;> simp only [hTX, hRX, GeneralMul.tbl]
    · rcases hl with hl | hl | hl
      · left; have := Nat.mul_le_mul_left (8 * c.n) (show i + 1 ≤ 20 by omega); rw [Nat.mul_succ] at this; omega
      · right; have := Nat.mul_le_mul_left (8 * c.n) (show 24 ≤ i by omega); omega
      · omega
    · rcases hl with hl | hl | hl
      · left; have := Nat.mul_le_mul_left (8 * c.n) (show i + 1 ≤ 14 by omega); rw [Nat.mul_succ] at this; omega
      · right; have := Nat.mul_le_mul_left (8 * c.n) (show 18 ≤ i by omega); omega
      · omega
    · left; omega

theorem apart_gBodyW (h8 : c.n ≤ 8) (h0 : 0 < c.n) {i : Nat} (hi : i < 45)
    (hl : i ∉ [RX, RY, RZ, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]) (hl' : i < RX ∨ RY + 9 < i)
    (hiA : i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 := by first | decide | exact ⟨by omega_arith, by omega_arith⟩) :
    ∀ w ∈ gBodyW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
  apart_append (apart_slW hl hiA) (apart_gTblW (c := c) (by omega) h0 hi (hl'.elim .inl (.inr ∘ .inl)))

/-! ## Points in memory -/

/-- A point at `o`: three coordinates below `p` that represent `P`. -/
structure PtAt (c : Cfg) (base : Addr) (m : Mem) (o : Nat) (P : Point c.C) : Prop where
  lx : wordsVal m base o c.n < c.C.p
  ly : wordsVal m base (o + 8 * c.n) c.n < c.C.p
  lz : wordsVal m base (o + 16 * c.n) c.n < c.C.p
  rep : Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m base o c.n))
    (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m base (o + 8 * c.n) c.n))
    (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m base (o + 16 * c.n) c.n)) P

theorem PtAt.of_eq {base : Addr} {m m' : Mem} {o o' : Nat} {P : Point c.C} (h : PtAt c base m o P)
    (ex : wordsVal m' base o' c.n = wordsVal m base o c.n)
    (ey : wordsVal m' base (o' + 8 * c.n) c.n = wordsVal m base (o + 8 * c.n) c.n)
    (ez : wordsVal m' base (o' + 16 * c.n) c.n = wordsVal m base (o + 16 * c.n) c.n) : PtAt c base m' o' P :=
  ⟨by rw [ex]; exact h.lx, by rw [ey]; exact h.ly, by rw [ez]; exact h.lz, by rw [ex, ey, ez]; exact h.rep⟩

/-- A point in a range apart from what changed. -/
theorem PtAt.unch {base : Addr} {W : List (Nat × Nat)} {m m' : Mem} {o : Nat} {P : Point c.C}
    (h : PtAt c base m o P) (hu : Unch base W m m') (hW : ∀ w ∈ W, o + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ o)
    (ho : o + 24 * c.n ≤ 2 ^ 64) : PtAt c base m' o P :=
  h.of_eq (hu.wordsVal (fun w hw => by have := hW w hw; omega) (by omega))
    (hu.wordsVal (fun w hw => by have := hW w hw; omega) (by omega))
    (hu.wordsVal (fun w hw => by have := hW w hw; omega) (by omega))

/-- A copied point. -/
theorem PtAt.cpd {base : Addr} {m₀ m : Mem} {d a : Nat} {P : Point c.C} (h : PtAt c base m₀ a P)
    (C : Ecw.Cpd base d a (16 * Ecw.pcs c.n) m₀ m) : PtAt c base m d P := by
  have hp := pcs_ge c.n
  refine h.of_eq ?_ ?_ ?_
  · have := C.wordsVal (k := 0) (w := c.n) (by omega)
    simpa only [Nat.mul_zero, Nat.add_zero] using this
  · exact C.wordsVal (k := c.n) (w := c.n) (by omega)
  · have := C.wordsVal (k := 2 * c.n) (w := c.n) (by omega)
    rwa [show 8 * (2 * c.n) = 16 * c.n by omega] at this

/-! ## The constants -/

/-- What the sums read and nothing writes. -/
structure WCon (c : Cfg) (base : Addr) (m : Mem) : Prop where
  mp : wordsVal m base (c.sl MP) c.n = c.C.p
  zero : wordsVal m base (c.sl ZERO) c.n = 0
  one : wordsVal m base (c.sl ONEP) c.n = c.mont 1
  ap : wordsVal m base (c.sl AP) c.n = c.mont c.C.a
  b3 : wordsVal m base (c.sl EXPP) c.n = c.mont (3 * c.C.b)

theorem WCon.unch (h8 : c.n ≤ 8) (h0 : 0 < c.n) {base : Addr} (hn : base.toNat + size c ≤ 2 ^ 64) {m m' : Mem}
    (h : WCon c base m) (hu : Unch base (gBodyW c) m m') : WCon c base m' :=
  have h7 : c.n < 10 := by omega
  ⟨(sv_unch hu h7 hn (i := MP) (by decide) (apart_gBodyW h8 h0 (by decide) (by decide) (by decide))).trans h.mp,
    (sv_unch hu h7 hn (i := ZERO) (by decide) (apart_gBodyW h8 h0 (by decide) (by decide) (by decide))).trans h.zero,
    (sv_unch hu h7 hn (i := ONEP) (by decide) (apart_gBodyW h8 h0 (by decide) (by decide) (by decide))).trans h.one,
    (sv_unch hu h7 hn (i := AP) (by decide) (apart_gBodyW h8 h0 (by decide) (by decide) (by decide))).trans h.ap,
    (sv_unch hu h7 hn (i := EXPP) (by decide) (apart_gBodyW h8 h0 (by decide) (by decide) (by decide))).trans h.b3⟩

/-! ## A sum -/

theorem slR (c : Cfg) : c.sl RY = c.sl RX + 8 * c.n ∧ c.sl RZ = c.sl RX + 16 * c.n := by
  rw [sl_n, sl_n, sl_n]; simp only [RX, RY, RZ]; omega

theorem slT (c : Cfg) : c.sl TY = c.sl TX + 8 * c.n ∧ c.sl TZ = c.sl TX + 16 * c.n := by
  rw [sl_n, sl_n, sl_n]; simp only [TX, TY, TZ]; omega

/-- `R = T + R`, for `T = [b]P` and `R = [a]P`. -/
theorem sumAdd_ok (hc : BaseCfgOk c) (ha : c.C.a ≠ 0) (hC : Law c.C) {P : Point c.C} (hP : onCurve c.C P = true)
    {base : Addr} {t : State} (hs : Scr t base (size c)) (hW : WCon c base t.mem) {a b : Nat}
    (hR : PtAt c base t.mem (c.sl RX) (mul a P)) (hT : PtAt c base t.mem (c.sl TX) (mul b P)) :
    WP isa (GeneralSum.sum c) t fun t' => KeepRegs (.x30 :: clob c.n) t t' ∧ Scr t' base (size c) ∧
      Unch base (slW c sumW) t.mem t'.mem ∧ PtAt c base t'.mem (c.sl RX) (mul (b + a) P) := by
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega)
  obtain ⟨hRY, hRZ⟩ := slR c
  obtain ⟨hTY, hTZ⟩ := slT c
  refine WP.mono (sum_keep_ok hc hs (fun h => (ha h).elim) (modP_of hc hW.mp) (fun i hi => ?_))
    fun t' ⟨K, hs', _, _, V, _, ⟨lz, lx, ly⟩, v⟩ => ⟨K, hs', V, ?_⟩
  · simp only [sumR, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show wordsVal _ _ _ _ < _; rw [hW.ap]; exact hmont _
    · show wordsVal _ _ _ _ < _; rw [hW.b3]; exact hmont _
    · exact hR.lx
    · show wordsVal _ _ _ _ < _; rw [hRY]; exact hR.ly
    · show wordsVal _ _ _ _ < _; rw [hRZ]; exact hR.lz
    · exact hT.lx
    · show wordsVal _ _ _ _ < _; rw [hTY]; exact hT.ly
    · show wordsVal _ _ _ _ < _; rw [hTZ]; exact hT.lz
  have cap : tmv c.C c.n base t (c.sl AP) = Fin.ofNat c.C.p c.C.a := by
    show toM _ _ (wordsVal _ _ _ _) = _; rw [hW.ap]; exact toM_cmont hc _
  have cb3 : tmv c.C c.n base t (c.sl EXPP) = Fin.ofNat c.C.p (3 * c.C.b) := by
    show toM _ _ (wordsVal _ _ _ _) = _; rw [hW.b3]; exact toM_cmont hc _
  rw [cap, cb3, hRY, hRZ, hTY, hTZ] at v
  refine ⟨lx, by rw [← hRY]; exact ly, by rw [← hRZ]; exact lz, ?_⟩
  rw [← hC.add_mul_mul hP b a]
  exact hC.add (hC.onCurve_mul hP b) (hC.onCurve_mul hP a) hT.rep hR.rep v.symm


/-! ## Registers -/

theorem hClob_powClob (hn : Ecw.NOk c.n) : ∀ r ∈ Reg.x30 :: Ecw.hClob, r ∈ Reg.x30 :: powClob c.n := by
  rcases hn with h | h | h | h <;> rw [h] <;> decide

theorem clob_powClob : ∀ r ∈ Reg.x30 :: clob c.n, r ∈ Reg.x30 :: powClob c.n := fun r hr => by
  rcases List.mem_cons.mp hr with h | h
  · exact h ▸ List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem x3_powClob : ∀ r ∈ [Reg.x3], r ∈ Reg.x30 :: powClob c.n := fun r hr => by
  rw [List.mem_singleton.mp hr]; simp [powClob, clob]

theorem x19_powClob : ∀ r ∈ [Reg.x19], r ∈ Reg.x30 :: powClob c.n := fun r hr => by
  rw [List.mem_singleton.mp hr]; simp [powClob]

theorem ekeep_regs {gs : List Reg} {ws : List VReg} {s t : State} (h : Ecw.EKeep gs ws s t) : KeepRegs gs s t :=
  ⟨h.gpr, h.rd, h.wr, h.sp⟩

/-- `x3 = n`. -/
theorem setN_ok (h8 : c.n ≤ 8) (s : State) :
    WP isa (.block [GeneralMul.setN c]) s fun t => t.gpr .x3 = BitVec.ofNat 64 c.n ∧ Keeps [.x3] s t := by
  apply WP.of_runBlock
  simp only [GeneralMul.setN, runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.setWidth_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · simp only [List.mem_singleton] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr

/-! ## What the body keeps -/

theorem ub_sum {base : Addr} {m₀ m m' : Mem} (U : Unch base (gBodyW c) m₀ m) (V : Unch base (slW c sumW) m m') :
    Unch base (gBodyW c) m₀ m' :=
  (U.trans V).mono fun w hw => (List.mem_append.mp hw).elim id fun h =>
    List.mem_append_left _ (List.map_subset _ (by decide) h)

theorem ub_cover {base : Addr} {m₀ m m' : Mem} {W : List (Nat × Nat)} (U : Unch base (gBodyW c) m₀ m)
    (V : Unch base W m m') (hW : ∀ w ∈ W, ∃ w' ∈ gTblW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) :
    Unch base (gBodyW c) m₀ m' :=
  (U.trans V).cover fun w hw => (List.mem_append.mp hw).elim (fun h => ⟨w, h, Nat.le_refl _, Nat.le_refl _⟩)
    fun h => by obtain ⟨w', h', h1, h2⟩ := hW w h; exact ⟨w', List.mem_append_right _ h', h1, h2⟩

theorem cov_ent {n e : Nat} (he : e < 16) (hn : n = c.n) :
    ∀ w ∈ [(Ecw.ent n e, 16 * Ecw.pcs n)], ∃ w' ∈ gTblW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := fun w hw => by
  subst hn
  rw [List.mem_singleton.mp hw]
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
    by simp only [Ecw.ent, Ecw.tbN, GeneralMul.tbl]; omega, by have := ent_le (n := c.n) he; simp only [GeneralMul.tbl]; omega⟩

theorem cov_tx {o : Nat} (ho : o = c.sl TX) :
    ∀ w ∈ [(o, 16 * Ecw.pcs c.n)], ∃ w' ∈ gTblW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := fun w hw => by
  rw [List.mem_singleton.mp hw, ho]
  exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩

theorem cov_rx {o : Nat} (ho : o = c.sl RX) :
    ∀ w ∈ [(o, 16 * Ecw.pcs c.n)], ∃ w' ∈ gTblW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := fun w hw => by
  rw [List.mem_singleton.mp hw, ho]
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _⟩

/-- A slot's offset in the helpers' form. -/
theorem so_eq {i : Nat} (h : i ≠ TMP := by sl_ne) : 64 + 8 * c.n * i = c.sl i := (sl_n h).symm

/-! ## Apart -/

/-- `T`'s coordinates apart from what the sums write. -/
theorem t_apart_sum (h8 : c.n ≤ 8) : ∀ w ∈ slW c sumW, c.sl TX + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl TX := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  simp only [sumW, List.mem_cons, List.not_mem_nil, or_false] at hi
  have hTX : c.sl TX = 64 + 8 * c.n * 20 := sl_n
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
    first
    | (rcases tmp_at (c := c) (by omega) with h | ⟨h1, h2⟩ <;> rw [hTX] <;> omega)
    | (rw [hTX, sl_n]; simp only [T0, T1, T2, T3, T4, T5, DX, DY, DZ, RX, RY, RZ]; omega)

/-- A point in the table apart from the slots. -/
theorem ent_apart_sl (h8 : c.n ≤ 8) {l : List Nat} (hl : ∀ i ∈ l, i < 45) {e : Nat} :
    ∀ w ∈ slW c l, Ecw.ent c.n e + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ Ecw.ent c.n e := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have := sl_le c (by omega) (hl i hi)
  right; dsimp only
  by_cases hT : i = TMP
  · subst hT; rcases tmp_at (c := c) (by omega) with h | ⟨h1, h2⟩ <;> simp only [Ecw.ent, Ecw.tbN] <;> omega
  · rw [sl_n hT]
    have : 8 * c.n * i + 8 * c.n ≤ 8 * c.n * 45 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (hl i hi)
    simp only [Ecw.ent, Ecw.tbN]; omega

/-- A slot's point apart from the table. -/
theorem sl_apart_ent (h8 : c.n ≤ 8) {i : Nat} (hi : i + 3 ≤ 45) (hT : i ≠ TMP) {e : Nat} :
    ∀ w ∈ [(Ecw.ent c.n e, 16 * Ecw.pcs c.n)], c.sl i + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  intro w hw
  rw [List.mem_singleton.mp hw]; left
  rw [sl_n hT]
  have : 8 * c.n * i + 24 * c.n ≤ 8 * c.n * 45 := by
    have := Nat.mul_le_mul_left (8 * c.n) hi; rw [Nat.mul_add] at this; omega
  simp only [Ecw.ent, Ecw.tbN]; omega

/-- Two entries apart. -/
theorem ent_apart_ent {e e' : Nat} (h : e ≠ e') :
    ∀ w ∈ [(Ecw.ent c.n e', 16 * Ecw.pcs c.n)], Ecw.ent c.n e + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ Ecw.ent c.n e := by
  intro w hw
  rw [List.mem_singleton.mp hw]
  have := pcs_ge c.n
  rcases ent_apart (n := c.n) h with h | h
  · left; dsimp only; omega
  · right; exact h

theorem slRX24 (h7 : c.n < 10) : c.sl RX + 24 * c.n ≤ size c := by
  have := sl_le c h7 (i := RZ) (by decide); rw [(slR c).2] at this; omega

theorem slTX24 (h7 : c.n < 10) : c.sl TX + 24 * c.n ≤ size c := by
  have := sl_le c h7 (i := TZ) (by decide); rw [(slT c).2] at this; omega

theorem off_ok {base : Addr} (hn : base.toNat + size c ≤ 2 ^ 64) {o : Nat} (ho : o ≤ size c) : o ≤ 2 ^ 64 := by omega

/-! ## The table -/

/-- The table's loop at `x19 = j`: `R = [15 - j]P`, `T = P`, entries `0 … 15 - j`. -/
structure BInv (c : Cfg) (base : Addr) (P : Point c.C) (s₀ : State) (j : Nat) (t : State) : Prop where
  scr : Scr t base (size c)
  keep : KeepRegs (.x30 :: powClob c.n) s₀ t
  unch : Unch base (gBodyW c) s₀.mem t.mem
  x19 : t.gpr .x19 = BitVec.ofNat 64 j
  r : PtAt c base t.mem (c.sl RX) (mul (15 - j) P)
  tt : PtAt c base t.mem (c.sl TX) (mul 1 P)
  tbl : ∀ m < 16 - j, PtAt c base t.mem (Ecw.ent c.n m) (mul m P)

theorem bStep_ok [Full c] (hc : BaseCfgOk c) (hn : Ecw.NOk c.n) (ha : c.C.a ≠ 0) (hC : Law c.C) {P : Point c.C}
    (hP : onCurve c.C P = true) {base : Addr} {s₀ : State} (hW : WCon c base s₀.mem) {j : Nat} {t : State}
    (hj1 : 1 ≤ j) (hj : j ≤ 14) (I : BInv c base P s₀ j t) :
    WP isa (.seq (GeneralSum.sum c) (.seq (.block [GeneralMul.setN c]) (.seq GeneralMul.hStore (.block [decCounter]))))
      t fun t' => BInv c base P s₀ (j - 1) t' ∧ t'.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
  have h8 := hn.le
  have h0 := hn.pos
  have hnw := I.scr.nowrap
  have hp := pcs_ge c.n
  have hp' := pcs_le h0
  have hsz := Full.size (c := c)
  obtain hW' := hW.unch h8 h0 hnw I.unch
  refine WP.seq (WP.mono (sumAdd_ok hc ha hC hP I.scr hW' I.r I.tt) fun t₁ ⟨K₁, hs₁, V₁, R₁⟩ => ?_)
  have T₁ := I.tt.unch V₁ (t_apart_sum h8) (by have := sl_le c (by omega) (i := TZ) (by decide); rw [(slT c).2] at this; omega)
  have E₁ : ∀ m < 16 - j, PtAt c base t₁.mem (Ecw.ent c.n m) (mul m P) := fun m hm =>
    (I.tbl m hm).unch V₁ (ent_apart_sl h8 (by decide)) (by have := ent_le (n := c.n) (show m < 16 by omega); omega)
  refine WP.seq (WP.mono (setN_ok h8 t₁) fun t₂ ⟨e3, k₂⟩ => ?_)
  have m₂ : t₂.mem = t₁.mem := k₂.mem
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  refine WP.seq (WP.mono (Ecw.hStore_ok (Full.scr hs₂) hn e3 hj1 (by omega)
    (by rw [k₂.gpr _ (by decide), K₁.gpr _ (fun h => (List.mem_cons.mp h).elim (by decide) (x19_not_clob _))]; exact I.x19)) fun t₃ ⟨C₃, U₃, K₃⟩ => ?_)
  have hs₃ := K₃.scr hs₂ (by decide)
  have b₃ : t₃.gpr .x19 = BitVec.ofNat 64 j := by
    rw [K₃.gpr _ (by decide), k₂.gpr _ (by decide), K₁.gpr _ (fun h => (List.mem_cons.mp h).elim (by decide) (x19_not_clob _))]
    exact I.x19
  refine WP.mono (decCounter_ok t₃ hj1 (by omega) b₃) fun t₄ ⟨b₄, k₄⟩ => ⟨⟨hs₃.of_keeps k₄ (by decide), ?_, ?_, b₄, ?_, ?_, ?_⟩, b₄⟩
  · exact ((((I.keep.trans (K₁.mono clob_powClob)).trans ((Keeps.regs k₂).mono x3_powClob)).trans
      ((ekeep_regs K₃).mono (hClob_powClob hn))).trans ((Keeps.regs k₄).mono x19_powClob))
  · rw [k₄.mem]; rw [m₂] at U₃; exact ub_cover (ub_sum I.unch V₁) U₃ (cov_ent (by omega) rfl)
  · rw [k₄.mem, show 15 - (j - 1) = 1 + (15 - j) by omega]
    rw [← m₂] at R₁
    exact R₁.unch U₃ (sl_apart_ent h8 (by decide) (by decide)) (by have := slRX24 (c := c) (by omega); omega)
  · rw [k₄.mem]; rw [← m₂] at T₁
    exact T₁.unch U₃ (sl_apart_ent h8 (by decide) (by decide)) (by have := slTX24 (c := c) (by omega); omega)
  · intro m hm
    rw [k₄.mem]
    by_cases he : m = 16 - j
    · subst he
      rw [m₂, so_eq] at C₃
      rw [show 16 - j = 1 + (15 - j) by omega]
      rw [show 16 - j = 1 + (15 - j) by omega] at C₃
      exact R₁.cpd C₃
    · have := E₁ m (by omega)
      rw [← m₂] at this
      exact this.unch U₃ (ent_apart_ent he) (by have := ent_le (n := c.n) (show m < 16 by omega); omega)


theorem toM_one' (hc : BaseCfgOk c) : toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 := by
  rw [toM_cmont hc]; rfl

/-- An affine point `(x : y : 1)` at `o`. -/
theorem ptAt_aff (hc : BaseCfgOk c) (hC : Law c.C) {base : Addr} {m : Mem} {o x y : Nat}
    (hx : wordsVal m base o c.n = x) (hy : wordsVal m base (o + 8 * c.n) c.n = y)
    (hz : wordsVal m base (o + 16 * c.n) c.n = c.mont 1) (hxl : x < c.C.p) (hyl : y < c.C.p) :
    PtAt c base m o (.affine (toM c.C.p (2 ^ (64 * c.n)) x) (toM c.C.p (2 ^ (64 * c.n)) y)) :=
  have hp3 := hc.p_ge
  ⟨by rw [hx]; exact hxl, by rw [hy]; exact hyl, by rw [hz]; exact Nat.mod_lt _ (by omega),
    by rw [hx, hy, hz, toM_one' hc]; exact rep_affine' hC _ _⟩

/-- The point at infinity `(0 : 1 : 0)` at `o`. -/
theorem ptAt_inf (hc : BaseCfgOk c) (hC : Law c.C) {base : Addr} {m : Mem} {o : Nat}
    (hx : wordsVal m base o c.n = 0) (hy : wordsVal m base (o + 8 * c.n) c.n = c.mont 1)
    (hz : wordsVal m base (o + 16 * c.n) c.n = 0) : PtAt c base m o .infinity :=
  have hp3 := hc.p_ge
  ⟨by rw [hx]; omega, by rw [hy]; exact Nat.mod_lt _ (by omega), by rw [hz]; omega,
    by rw [hx, hy, hz, toM_one' hc, toM_zero]; exact rep_infinity' hC⟩

/-- The table `[0 … 15]P` of the point `P` in `R`'s first two slots. -/
theorem buildW_ok [Full c] (hc : BaseCfgOk c) (hn : Ecw.NOk c.n) (ha : c.C.a ≠ 0) (hC : Law c.C) {base : Addr} {s₀ : State}
    (hs : Scr s₀ base (size c)) (hW : WCon c base s₀.mem) (hqx : sv c base s₀ RX < c.C.p) (hqy : sv c base s₀ RY < c.C.p)
    (hQ : onCurve c.C (ptQ c base s₀) = true) :
    WP isa (GeneralMul.buildW c) s₀ fun t => Scr t base (size c) ∧ KeepRegs (.x30 :: powClob c.n) s₀ t ∧
      Unch base (gBodyW c) s₀.mem t.mem ∧ ∀ m < 16, PtAt c base t.mem (Ecw.ent c.n m) (mul m (ptQ c base s₀)) := by
  have h8 := hn.le
  have h0 := hn.pos
  obtain ⟨hRY, hRZ⟩ := slR c
  obtain ⟨hTY, hTZ⟩ := slT c
  rw [GeneralMul.buildW]
  refine WP.seq (WP.mono (setN_ok h8 s₀) fun s₁ ⟨e3, k₁⟩ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s₀.mem := k₁.mem
  refine WP.seq (WP.mono (Ecw.hInit_ok (Full.scr hs₁) hn e3) fun s₂ ⟨I₂, K₂⟩ => ?_)
  have hs₂ := K₂.scr hs₁ (by decide)
  rw [m₁] at I₂
  refine WP.seq (WP.mono (setCounter_ok s₂ (j := 14) (by decide)) fun s₃ ⟨b₃, k₃⟩ => ?_)
  have m₃ : s₃.mem = s₂.mem := k₃.mem
  have eRX : Ecw.so c.n RX = c.sl RX := so_eq
  have eRY : Ecw.so c.n RY = c.sl RX + 8 * c.n := by rw [← hRY]; exact so_eq
  have eRZ : Ecw.so c.n RZ = c.sl RX + 16 * c.n := by rw [← hRZ]; exact so_eq
  have eTX : Ecw.so c.n TX = c.sl TX := so_eq
  have eTY : Ecw.so c.n TY = c.sl TX + 8 * c.n := by rw [← hTY]; exact so_eq
  have eTZ : Ecw.so c.n TZ = c.sl TX + 16 * c.n := by rw [← hTZ]; exact so_eq
  have e1 : Ecw.so c.n ONEP = c.sl ONEP := so_eq
  have e0 : Ecw.so c.n ZERO = c.sl ZERO := so_eq
  have eQX : Ecw.so c.n RX = c.sl RX := so_eq
  have eQY : Ecw.so c.n RY = c.sl RY := so_eq
  have v1 : wordsVal s₀.mem base (Ecw.so c.n ONEP) c.n = c.mont 1 := by rw [e1]; exact hW.one
  have v0 : wordsVal s₀.mem base (Ecw.so c.n ZERO) c.n = 0 := by rw [e0]; exact hW.zero
  have vx : wordsVal s₀.mem base (Ecw.so c.n RX) c.n = sv c base s₀ RX := by rw [eQX]
  have vy : wordsVal s₀.mem base (Ecw.so c.n RY) c.n = sv c base s₀ RY := by rw [eQY]
  have hP1 : mul 1 (ptQ c base s₀) = ptQ c base s₀ := mul_one_pt _
  refine countLoop_ok (Inv := fun j t => BInv c base (ptQ c base s₀) s₀ j t) (n := 14) (by decide)
    (fun j t h1 h2 hi => bStep_ok hc hn ha hC hQ hW h1 h2 hi) (fun t I => ⟨I.scr, I.keep, I.unch, I.tbl⟩) (by decide)
    ⟨hs₂.of_keeps k₃ (by decide), ?_, ?_, b₃, ?_, ?_, ?_⟩
  · exact ((Keeps.regs k₁).mono x3_powClob).trans (((ekeep_regs K₂).mono (hClob_powClob hn)).trans
      ((Keeps.regs k₃).mono x19_powClob))
  · rw [m₃]
    have U := I₂.unch
    rw [eTX, eRX] at U
    refine (U.cover fun w hw => ?_).mono fun w hw => List.mem_append_right _ hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        by simp only [Ecw.ent, Ecw.tbN, GeneralMul.tbl]; omega, by simp only [Ecw.ent, Ecw.tbN, GeneralMul.tbl]; omega⟩
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _⟩
  · rw [m₃, show 15 - 14 = 1 from rfl, hP1]
    have hx := I₂.rx; have hy := I₂.ry; have hz := I₂.rz
    rw [vx, eRX] at hx; rw [vy, eRY] at hy; rw [v1, eRZ] at hz
    exact ptAt_aff hc hC hx hy hz hqx hqy
  · rw [m₃, hP1]
    have hx := I₂.tx; have hy := I₂.ty; have hz := I₂.tz
    rw [vx, eTX] at hx; rw [vy, eTY] at hy; rw [v1, eTZ] at hz
    exact ptAt_aff hc hC hx hy hz hqx hqy
  · intro m hm
    rw [m₃]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [mul_zero_pt]
      have hx := I₂.e0x; have hy := I₂.e0y; have hz := I₂.e0z
      rw [v0] at hx hz; rw [v1] at hy
      exact ptAt_inf hc hC hx hy hz
    · rw [hP1]
      have hx := I₂.e1x; have hy := I₂.e1y; have hz := I₂.e1z
      rw [vx] at hx; rw [vy] at hy; rw [v1] at hz
      exact ptAt_aff hc hC hx hy hz hqx hqy


/-! ## Nibbles -/

/-- The digit `vg_ecw_select` takes from byte `j / 2` of `k`: nibble `j`. -/
theorem dgt_eq {m : Mem} {base : Addr} {a n j : Nat} (hj : j < 16 * n) :
    Ecw.dgt (m (off base (a + j / 2))) j = (wordsVal m base a n >>> (4 * j)) % 16 := by
  apply Nat.eq_of_testBit_eq; intro b
  have hb8 : ∀ x, 8 ≤ x → (m (off base (a + j / 2))).toNat.testBit x = false := fun x hx =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (m _).isLt (Nat.pow_le_pow_right (by decide) hx))
  have hbyte : ∀ x < 8, (m (off base (a + j / 2))).toNat.testBit x =
      (wordsVal m base a n).testBit (8 * (j / 2) + x) :=
    fun x hx => by rw [BitVec.testBit_toNat]; exact testBit_byte m base (by omega) hx
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  unfold Ecw.dgt
  split
  · rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_div_two_pow]
    by_cases hb : b < 4
    · rw [hbyte _ (by omega), show 8 * (j / 2) + (b + 4) = 4 * j + b by omega]; simp [hb]
    · rw [hb8 _ (by omega)]; simp [hb]
  · rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
    by_cases hb : b < 4
    · rw [hbyte _ (by omega), show 8 * (j / 2) + b = 4 * j + b by omega]
    · simp [hb]

theorem nib_split (k j : Nat) (hj : 1 ≤ j) : (k >>> (4 * (j - 1))) % 16 + 16 * (k >>> (4 * j)) = k >>> (4 * (j - 1)) := by
  have : k >>> (4 * j) = (k >>> (4 * (j - 1))) / 16 := by
    rw [show 4 * j = 4 * (j - 1) + 4 by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
  rw [this]; omega

/-! ## `R = 16 R` -/

theorem quadPre_ok (s : State) {jj : Nat} (_hjj : jj < 2 ^ 16) (h19 : s.gpr .x19 = BitVec.ofNat 64 jj) :
    WP isa (.block [.movz .x .x2 4 2, .add .x .x19 .x19 .x2]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (jj + 4 * 2 ^ 32) ∧ Keeps [.x2, .x19] s t := by
  have hv : (BitVec.setWidth Size.x.bits (4 : BitVec 16) <<< (16 * 2) : BitVec Size.x.bits) =
      BitVec.ofNat 64 (4 * 2 ^ 32) := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show 16 * 2 < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left', hv]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · rw [h19, BitVec.ofNat_add_ofNat]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

theorem quadTail_ok (s : State) {jj q : Nat} (hjj : jj < 2 ^ 16) (hq1 : 1 ≤ q) (hq : q ≤ 4)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 (jj + q * 2 ^ 32)) :
    WP isa (.block [.movz .x .x2 1 2, .sub .x .x19 .x19 .x2, .lsr .x .x2 .x19 32]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (jj + (q - 1) * 2 ^ 32) ∧ t.gpr .x2 = BitVec.ofNat 64 (q - 1) ∧
      Keeps [.x2, .x19] s t := by
  have hv : (BitVec.setWidth Size.x.bits (1 : BitVec 16) <<< (16 * 2) : BitVec Size.x.bits) =
      BitVec.ofNat 64 (2 ^ 32) := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show 16 * 2 < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left', hv]
  have e : BitVec.ofNat 64 (jj + q * 2 ^ 32) - BitVec.ofNat 64 (2 ^ 32) = BitVec.ofNat 64 (jj + (q - 1) * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    have : (q - 1) * 2 ^ 32 + 2 ^ 32 = q * 2 ^ 32 := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [h19, e]
  refine ⟨rfl, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    simp only [Size.bits]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- The doublings' loop at `x19 = jj + q 2³²`: `R = [2^(4 - q) a]P`. -/
structure QInv (c : Cfg) (base : Addr) (P : Point c.C) (s₀ : State) (jj a : Nat) (q : Nat) (t : State) : Prop where
  scr : Scr t base (size c)
  keep : KeepRegs (.x30 :: powClob c.n) s₀ t
  unch : Unch base (gBodyW c) s₀.mem t.mem
  x19 : t.gpr .x19 = BitVec.ofNat 64 (jj + q * 2 ^ 32)
  r : PtAt c base t.mem (c.sl RX) (mul (2 ^ (4 - q) * a) P)
  tbl : ∀ m < 16, PtAt c base t.mem (Ecw.ent c.n m) (mul m P)

/-- `R` apart from `T`'s pieces. -/
theorem r_apart_t (h0 : 0 < c.n) : ∀ w ∈ [(64 + 8 * c.n * TX, 16 * Ecw.pcs c.n)],
    c.sl RX + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl RX := by
  intro w hw; rw [List.mem_singleton.mp hw, sl_n]; left; simp only [TX, RX]; omega

theorem ent_apart_t (h8 : c.n ≤ 8) {e : Nat} : ∀ w ∈ [(64 + 8 * c.n * TX, 16 * Ecw.pcs c.n)],
    Ecw.ent c.n e + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ Ecw.ent c.n e := by
  intro w hw; rw [List.mem_singleton.mp hw]; right; have := pcs_le (n := c.n); simp only [Ecw.ent, Ecw.tbN, TX, Ecw.pcs]; omega

theorem qStep_ok [Full c] (hc : BaseCfgOk c) (hn : Ecw.NOk c.n) (ha : c.C.a ≠ 0) (hC : Law c.C) {P : Point c.C}
    (hP : onCurve c.C P = true) {base : Addr} {s₀ : State} (hW : WCon c base s₀.mem) {jj a q : Nat} (hjj : jj < 2 ^ 16)
    {t : State} (hq1 : 1 ≤ q) (hq : q ≤ 4) (I : QInv c base P s₀ jj a q t) :
    WP isa (.seq (.block [GeneralMul.setN c]) (.seq GeneralMul.hDbl (.seq (GeneralSum.sum c)
        (.block [.movz .x .x2 1 2, .sub .x .x19 .x19 .x2, .lsr .x .x2 .x19 32])))) t
      fun t' => QInv c base P s₀ jj a (q - 1) t' ∧ t'.gpr .x2 = BitVec.ofNat 64 (q - 1) := by
  have h8 := hn.le
  have h0 := hn.pos
  have hnw := I.scr.nowrap
  have hp := pcs_ge c.n
  have hp' := pcs_le h0
  have hsz := Full.size (c := c)
  refine WP.seq (WP.mono (setN_ok h8 t) fun t₁ ⟨e3, k₁⟩ => ?_)
  have hs₁ := I.scr.of_keeps k₁ (by decide)
  have m₁ : t₁.mem = t.mem := k₁.mem
  refine WP.seq (WP.mono (Ecw.hDbl_ok (Full.scr hs₁) hn e3) fun t₂ ⟨C₂, U₂, K₂⟩ => ?_)
  have hs₂ := K₂.scr hs₁ (by decide)
  rw [m₁] at C₂ U₂
  rw [so_eq, so_eq] at C₂
  have R₂ := I.r.unch U₂ (by rw [so_eq]; exact r_apart_t h0) (by have := slRX24 (c := c) (by omega); omega)
  rw [so_eq] at U₂
  have T₂ := I.r.cpd C₂
  have E₂ : ∀ m < 16, PtAt c base t₂.mem (Ecw.ent c.n m) (mul m P) := fun m hm =>
    (I.tbl m hm).unch U₂ (by rw [← so_eq]; exact ent_apart_t h8) (by have := ent_le (n := c.n) hm; omega)
  obtain hW₂ := hW.unch h8 h0 hnw (ub_cover I.unch U₂ (cov_tx rfl))
  refine WP.seq (WP.mono (sumAdd_ok hc ha hC hP hs₂ hW₂ R₂ T₂) fun t₃ ⟨K₃, hs₃, V₃, R₃⟩ => ?_)
  have E₃ : ∀ m < 16, PtAt c base t₃.mem (Ecw.ent c.n m) (mul m P) := fun m hm =>
    (E₂ m hm).unch V₃ (ent_apart_sl h8 (by decide)) (by have := ent_le (n := c.n) hm; omega)
  have b₃ : t₃.gpr .x19 = BitVec.ofNat 64 (jj + q * 2 ^ 32) := by
    rw [K₃.gpr _ (fun h => (List.mem_cons.mp h).elim (by decide) (x19_not_clob _)), K₂.gpr _ (by decide),
      k₁.gpr _ (by decide)]
    exact I.x19
  refine WP.mono (quadTail_ok t₃ hjj hq1 hq b₃) fun t₄ ⟨b₄, x₄, k₄⟩ =>
    ⟨⟨hs₃.of_keeps k₄ (by decide), ?_, ?_, b₄, ?_, ?_⟩, x₄⟩
  · exact (((I.keep.trans ((Keeps.regs k₁).mono x3_powClob)).trans ((ekeep_regs K₂).mono (hClob_powClob hn))).trans
      (K₃.mono clob_powClob)).trans ((Keeps.regs k₄).mono (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp [powClob, clob]))
  · rw [k₄.mem]; exact ub_sum (ub_cover I.unch U₂ (cov_tx rfl)) V₃
  · rw [k₄.mem, show 2 ^ (4 - (q - 1)) * a = 2 ^ (4 - q) * a + 2 ^ (4 - q) * a by
      rw [show 4 - (q - 1) = (4 - q) + 1 by omega, Nat.pow_succ]; rw [Nat.mul_comm (2 ^ (4 - q)) 2, Nat.mul_assoc]; omega]
    exact R₃
  · intro m hm; rw [k₄.mem]; exact E₃ m hm

/-- `R = 16 R` by four doublings, `x19 = jj` kept. -/
theorem quadW_ok [Full c] (hc : BaseCfgOk c) (hn : Ecw.NOk c.n) (ha : c.C.a ≠ 0) (hC : Law c.C) {P : Point c.C}
    (hP : onCurve c.C P = true) {base : Addr} {s₀ : State} (hW : WCon c base s₀.mem) {jj a : Nat} (hjj : jj < 2 ^ 16)
    {t : State} (hs : Scr t base (size c)) (hk : KeepRegs (.x30 :: powClob c.n) s₀ t)
    (hu : Unch base (gBodyW c) s₀.mem t.mem) (h19 : t.gpr .x19 = BitVec.ofNat 64 jj)
    (hR : PtAt c base t.mem (c.sl RX) (mul a P)) (hT : ∀ m < 16, PtAt c base t.mem (Ecw.ent c.n m) (mul m P)) :
    WP isa (GeneralMul.quadW c) t fun t' => QInv c base P s₀ jj a 0 t' := by
  rw [GeneralMul.quadW]
  refine WP.seq (WP.mono (quadPre_ok t hjj h19) fun t₁ ⟨b₁, k₁⟩ => ?_)
  refine countLoopR_ok (r := .x2) (n := 4) (Inv := fun q t' => QInv c base P s₀ jj a q t') (by decide)
    (fun q t' h1 h2 I => qStep_ok hc hn ha hC hP hW hjj h1 h2 I) (fun _ I => I) (by decide)
    ⟨hs.of_keeps k₁ (by decide), hk.trans ((Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp [powClob, clob]),
      by rw [k₁.mem]; exact hu, b₁, by rw [k₁.mem, show 2 ^ (4 - 4) * a = a by simp]; exact hR,
      fun m hm => by rw [k₁.mem]; exact hT m hm⟩

/-- `x3 = n` and `x2 = x19`. -/
theorem setX2_ok (h8 : c.n ≤ 8) (s : State) :
    WP isa (.block [GeneralMul.setN c, .addImm .x .x2 .x19 0]) s fun t =>
      t.gpr .x3 = BitVec.ofNat 64 c.n ∧ t.gpr .x2 = s.gpr .x19 ∧ Keeps [.x3, .x2] s t := by
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (setN_ok h8 s) fun t₁ ⟨e3, k₁⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (0 : Nat) < 4096 by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left',
    BitVec.add_zero]
  refine ⟨e3, k₁.gpr _ (by decide), fun r hr => ?_, k₁.mem, k₁.rd, k₁.wr, k₁.sp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.2, ite_false]
  exact k₁.gpr _ (by simp [hr.1])

/-- The nibbles' loop at `x19 = j`: `R = [k >>> 4 j]P`. -/
structure SInv (c : Cfg) (base : Addr) (P : Point c.C) (s₀ : State) (k : Nat) (j : Nat) (t : State) : Prop where
  scr : Scr t base (size c)
  keep : KeepRegs (.x30 :: powClob c.n) s₀ t
  unch : Unch base (gBodyW c) s₀.mem t.mem
  x19 : t.gpr .x19 = BitVec.ofNat 64 j
  r : PtAt c base t.mem (c.sl RX) (mul (k >>> (4 * j)) P)
  tbl : ∀ m < 16, PtAt c base t.mem (Ecw.ent c.n m) (mul m P)

theorem stepW_ok [Full c] (hc : BaseCfgOk c) (hn : Ecw.NOk c.n) (ha : c.C.a ≠ 0) (hC : Law c.C) {P : Point c.C}
    (hP : onCurve c.C P = true) {base : Addr} {s₀ : State} (hW : WCon c base s₀.mem) {k : Nat}
    (hk : k = wordsVal s₀.mem base (c.sl K) c.n) {j : Nat} {t : State} (hj1 : 1 ≤ j) (hj : j ≤ 16 * c.n)
    (I : SInv c base P s₀ k j t) :
    WP isa (GeneralMul.stepW c) t fun t' => SInv c base P s₀ k (j - 1) t' ∧ t'.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
  have h8 := hn.le
  have h0 := hn.pos
  have hnw := I.scr.nowrap
  have hp := pcs_ge c.n
  have hp' := pcs_le h0
  have hsz := Full.size (c := c)
  rw [GeneralMul.stepW]
  refine WP.seq (WP.mono (decCounter_ok t hj1 (by omega) I.x19) fun t₁ ⟨b₁, k₁⟩ => ?_)
  have m₁ : t₁.mem = t.mem := k₁.mem
  refine WP.seq (WP.mono (quadW_ok hc hn ha hC hP hW (jj := j - 1) (a := k >>> (4 * j)) (by omega)
    (I.scr.of_keeps k₁ (by decide)) (I.keep.trans ((Keeps.regs k₁).mono x19_powClob)) (by rw [m₁]; exact I.unch) b₁
    (by rw [m₁]; exact I.r) (fun m hm => by rw [m₁]; exact I.tbl m hm)) fun t₂ Q₂ => ?_)
  refine WP.seq (WP.mono (setX2_ok h8 t₂) fun t₃ ⟨e3, e2, k₃⟩ => ?_)
  have m₃ : t₃.mem = t₂.mem := k₃.mem
  have hs₃ := Q₂.scr.of_keeps k₃ (by decide)
  have b₂ : t₂.gpr .x19 = BitVec.ofNat 64 (j - 1) := by rw [Q₂.x19, Nat.zero_mul, Nat.add_zero]
  rw [b₂] at e2
  refine WP.seq (WP.mono (Ecw.hSelect_ok (Full.scr hs₃) hn e3 (j := j - 1) e2 (by omega)) fun t₄ ⟨C₄, U₄, K₄⟩ => ?_)
  have hs₄ := K₄.scr hs₃ (by decide)
  -- The digit.
  have hd : Ecw.dgt (t₃.mem (off base (Ecw.so c.n K + (j - 1) / 2))) (j - 1) = (k >>> (4 * (j - 1))) % 16 := by
    have hK : Ecw.so c.n K = c.sl K := so_eq
    have hKl := sl_le c (by omega) (i := K) (by decide)
    rw [hK, m₃, Q₂.unch.byte (fun w hw => by
        have := apart_gBodyW h8 h0 (i := K) (by decide) (by decide) (by decide) (by decide) w hw
        omega) (by omega), dgt_eq (n := c.n) (by omega), ← hk]
  have hTX : Ecw.so c.n TX = c.sl TX := so_eq
  rw [hd, m₃, hTX] at C₄
  rw [m₃, hTX] at U₄
  have T₄ := (Q₂.tbl _ (Nat.mod_lt _ (by decide))).cpd C₄
  have R₄ := Q₂.r.unch U₄ (by rw [← so_eq (i := TX)]; exact r_apart_t h0) (by have := slRX24 (c := c) (by omega); omega)
  have E₄ : ∀ m < 16, PtAt c base t₄.mem (Ecw.ent c.n m) (mul m P) := fun m hm =>
    (Q₂.tbl m hm).unch U₄ (by rw [← so_eq (i := TX)]; exact ent_apart_t h8) (by have := ent_le (n := c.n) hm; omega)
  have U₄' := ub_cover Q₂.unch U₄ (cov_tx rfl)
  obtain hW₄ := hW.unch h8 h0 hnw U₄'
  refine WP.mono (sumAdd_ok hc ha hC hP hs₄ hW₄ R₄ T₄) fun t₅ ⟨K₅, hs₅, V₅, R₅⟩ => ?_
  have b₅ : t₅.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
    rw [K₅.gpr _ (fun h => (List.mem_cons.mp h).elim (by decide) (x19_not_clob _)), K₄.gpr _ (by decide),
      k₃.gpr _ (by decide)]
    exact b₂
  refine ⟨⟨hs₅, ?_, ub_sum U₄' V₅, b₅, ?_, fun m hm =>
    (E₄ m hm).unch V₅ (ent_apart_sl h8 (by decide)) (by have := ent_le (n := c.n) hm; omega)⟩, b₅⟩
  · exact ((Q₂.keep.trans ((Keeps.regs k₃).mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp [powClob, clob])).trans
      ((ekeep_regs K₄).mono (hClob_powClob hn))).trans (K₅.mono clob_powClob)
  · rw [show (2 : Nat) ^ (4 - 0) = 16 from rfl] at R₅
    rw [← nib_split k j hj1]
    exact R₅


/-- What the body writes is below the words where the function keeps registers. -/
theorem gBodyW_below (h8 : c.n ≤ 8) (h0 : 0 < c.n) : ∀ w ∈ gBodyW c, w.1 + w.2 ≤ GeneralMul.wSave c := by
  have hw : GeneralMul.wSave c = GeneralMul.tbl + 256 * Ecw.pcs c.n := rfl
  intro w hw'
  rcases List.mem_append.mp hw' with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi45 : i < 45 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    dsimp only
    by_cases hT : i = TMP
    · subst hT; rcases tmp_at (c := c) (by omega) with h | ⟨_, h⟩ <;> rw [hw] <;> simp only [GeneralMul.tbl] <;> omega
    · rw [sl_n hT, hw]
      have : 8 * c.n * i + 8 * c.n ≤ 8 * c.n * 45 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi45
      simp only [GeneralMul.tbl]; omega
  · have hp := pcs_le h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> dsimp only <;> rw [hw] <;> simp only [GeneralMul.tbl]
    · rw [sl_n]; simp only [TX]; omega
    · rw [sl_n]; simp only [RX]; omega

theorem ent_apart_r (h8 : c.n ≤ 8) {e : Nat} : ∀ w ∈ [(64 + 8 * c.n * RX, 16 * Ecw.pcs c.n)],
    Ecw.ent c.n e + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ Ecw.ent c.n e := by
  intro w hw; rw [List.mem_singleton.mp hw]; right; simp only [Ecw.ent, Ecw.tbN, RX, Ecw.pcs]; omega

/-- `R = [k]Q` for the `k` in `K`'s slot and the point `Q` on the curve in
`R`'s first two slots, from `p`, zero, one, `a R` and `3 b R` in their slots. -/
theorem gMulBody_ok [Full c] (hc : BaseCfgOk c) (h4 : c.n = 4 ∨ c.n = 5 ∨ c.n = 6 ∨ c.n = 8) (ha : c.C.a ≠ 0)
    (hC : Law c.C) {base : Addr} {s : State} (hs : Scr s base (size c))
    (hmp : sv c base s MP = c.C.p) (hz : sv c base s ZERO = 0)
    (hone : sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hb3 : sv c base s EXPP = c.mont (3 * c.C.b))
    (hqx : sv c base s RX < c.C.p) (hqy : sv c base s RY < c.C.p)
    (hQ : onCurve c.C (ptQ c base s) = true) :
    WP isa (GeneralMul.mulBody c) s fun s' => KeepRegs (.x30 :: powClob c.n) s s' ∧ Unch base (gBodyW c) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s K) (ptQ c base s)) := by
  have hn : Ecw.NOk c.n := h4
  have h8 := hn.le
  have h0 := hn.pos
  have hnw := hs.nowrap
  have hp := pcs_ge c.n
  have hp' := pcs_le h0
  have hsz := Full.size (c := c)
  have hW : WCon c base s.mem :=
    ⟨hmp, hz, hone.trans (by show _ = 1 * c.R % c.C.p; rw [Nat.one_mul]; rfl), hap, hb3⟩
  rw [GeneralMul.mulBody]
  refine WP.seq (WP.mono (buildW_ok hc hn ha hC hs hW hqx hqy hQ) fun t₁ ⟨hs₁, K₁, U₁, E₁⟩ => ?_)
  refine WP.seq (WP.mono (setN_ok h8 t₁) fun t₂ ⟨e3, k₂⟩ => ?_)
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  have m₂ : t₂.mem = t₁.mem := k₂.mem
  refine WP.seq (WP.mono (Ecw.hSetO_ok (Full.scr hs₂) hn e3) fun t₃ ⟨C₃, U₃, K₃⟩ => ?_)
  have hs₃ := K₃.scr hs₂ (by decide)
  rw [m₂, so_eq] at C₃
  rw [m₂] at U₃
  have R₃ : PtAt c base t₃.mem (c.sl RX) (mul (sv c base s K >>> (4 * (16 * c.n))) (ptQ c base s)) := by
    rw [show 4 * (16 * c.n) = 64 * c.n by omega, shiftRight_eq_zero (wordsVal_lt _ _ _ _)]
    have := E₁ 0 (by decide)
    rw [show Ecw.ent c.n 0 = Ecw.tbN c.n by simp only [Ecw.ent, Nat.mul_zero, Nat.add_zero]] at this
    exact this.cpd C₃
  have E₃ : ∀ m < 16, PtAt c base t₃.mem (Ecw.ent c.n m) (mul m (ptQ c base s)) := fun m hm =>
    (E₁ m hm).unch U₃ (ent_apart_r h8) (by have := ent_le (n := c.n) hm; omega)
  rw [so_eq] at U₃
  have U₃' := ub_cover U₁ U₃ (cov_rx rfl)
  refine WP.seq (WP.mono (setCounter_ok t₃ (j := 16 * c.n) (by omega)) fun t₄ ⟨b₄, k₄⟩ => ?_)
  have m₄ : t₄.mem = t₃.mem := k₄.mem
  refine countLoop_ok (Inv := fun j t => SInv c base (ptQ c base s) s (sv c base s K) j t) (n := 16 * c.n) (by omega)
    (fun j t h1 h2 I => stepW_ok hc hn ha hC hQ hW rfl h1 h2 I) (fun t I => ?_) (by omega)
    ⟨hs₃.of_keeps k₄ (by decide), (((K₁.trans ((Keeps.regs k₂).mono x3_powClob)).trans
        ((ekeep_regs K₃).mono (hClob_powClob hn))).trans ((Keeps.regs k₄).mono x19_powClob)),
      by rw [m₄]; exact U₃', b₄, by rw [m₄]; exact R₃, fun m hm => by rw [m₄]; exact E₃ m hm⟩
  obtain ⟨hRY, hRZ⟩ := slR c
  have R := I.r
  rw [Nat.mul_zero, Nat.shiftRight_zero] at R
  refine ⟨I.keep, I.unch, modP_of hc (hW.unch h8 h0 hnw I.unch).mp, fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact R.lx
    · rw [hRY]; exact R.ly
    · rw [hRZ]; exact R.lz
  · show Rep c.C (toM _ _ (wordsVal _ _ (c.sl RX) _)) (toM _ _ (wordsVal _ _ (c.sl RY) _))
      (toM _ _ (wordsVal _ _ (c.sl RZ) _)) _
    rw [hRY, hRZ]; exact R.rep

/-- `vg_<curve>_mul`: what its body gives (`mulBody_ok`), with `kept` back
from the words past the table of bits; it changes only `invClob`'s registers. -/
theorem gMulFn_ok [Full c] (hc : BaseCfgOk c) (h4 : c.n = 4 ∨ c.n = 5 ∨ c.n = 6 ∨ c.n = 8) (ha : c.C.a ≠ 0)
    (hC : Law c.C) {base : Addr} {s : State} (hs : Scr s base (size c))
    (hmp : sv c base s MP = c.C.p) (hz : sv c base s ZERO = 0)
    (hone : sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hb3 : sv c base s EXPP = c.mont (3 * c.C.b))
    (hqx : sv c base s RX < c.C.p) (hqy : sv c base s RY < c.C.p)
    (hQ : onCurve c.C (ptQ c base s) = true) :
    WP isa (GeneralMul.mulFn c) s fun s' => KeepRegs (invClob c) s s' ∧ Unch base (gMulW c) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s K) (ptQ c base s)) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hn8 : c.n ≤ 8 := by rcases h4 with h | h | h | h <;> omega
  have h0 := hc.n0
  have hl : gSaveLen c = 8 * (GeneralMul.kept c).length := rfl
  obtain hk := gSaveLen_le c
  have hw : GeneralMul.wSave c = GeneralMul.tbl + 256 * Ecw.pcs c.n := rfl
  obtain hsz : GeneralMul.wSave c + gSaveLen c ≤ size c := by rw [hw]; exact save_le hn8
  obtain hsv8 : GeneralMul.wSave c % 8 = 0 := by rw [hw]; simp only [GeneralMul.tbl]; omega
  rw [GeneralMul.mulFn]
  refine WP.seq (WP.mono (stAll_ok hs (GeneralMul.kept c) (d := GeneralMul.wSave c) (by omega) hsv8)
    fun s₁ ⟨k₁, g₁, O₁, S₁⟩ => ?_)
  obtain hs₁ : Scr s₁ base (size c) := hs.of_keepRegs k₁ (by decide)
  obtain U₁ : Unch base [(GeneralMul.wSave c, gSaveLen c)] s.mem s₁.mem := by rw [hl]; exact O₁.unch
  obtain below : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ GeneralMul.wSave c := fun {i} hi => by
    have := apart_gTblW (c := c) (by omega) h0 (i := i) hi
    by_cases hT : i = TMP
    · subst hT; rcases tmp_at (c := c) (by omega) with h | ⟨_, h⟩ <;> rw [hw] <;> simp only [GeneralMul.tbl] <;> omega
    · rw [sl_n hT, hw]
      have : 8 * c.n * i + 8 * c.n ≤ 8 * c.n * 45 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      simp only [GeneralMul.tbl]; omega
  obtain e₁ : ∀ {i}, i < 45 → sv c base s₁ i = sv c base s i := fun hi =>
    sv_unch U₁ h7 hn hi fun w hw => by
      rw [List.mem_singleton.mp hw]; exact .inl (below hi)
  obtain q₁ : ptQ c base s₁ = ptQ c base s := by
    show Point.affine (toM _ _ (sv c base s₁ RX)) (toM _ _ (sv c base s₁ RY)) = _
    rw [e₁ (by decide), e₁ (by decide)]
  refine WP.seq (WP.mono (gMulBody_ok hc h4 ha hC hs₁ ((e₁ (by decide)).trans hmp)
    ((e₁ (by decide)).trans hz) ((e₁ (by decide)).trans hone) ((e₁ (by decide)).trans hap)
    ((e₁ (by decide)).trans hb3) (by rw [e₁ (by decide)]; exact hqx) (by rw [e₁ (by decide)]; exact hqy)
    (by rw [q₁]; exact hQ)) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ => ?_)
  rw [q₁, e₁ (by decide)] at R₂
  obtain hs₂ := hs₁.of_keepRegs K₂ (fun h => (List.mem_cons.mp h).elim (by decide) (x0_not_powClob h7))
  obtain S₂ : SavedAt s₂.mem base s.gpr (GeneralMul.wSave c) (GeneralMul.kept c) := SavedAt.congr S₁ fun e h₁ h₂ =>
    U₂.word (fun w hw => Or.inr (by have := gBodyW_below hn8 h0 w hw; omega)) (by omega)
  refine WP.mono (ldAll_ok hs₂ (GeneralMul.kept c) (d := GeneralMul.wSave c) (by omega) hsv8 (kept_ne_x0 c))
    fun s₃ ⟨K₃, m₃, V₃⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [K₃.rd, K₂.rd, k₁.rd], by rw [K₃.wr, K₂.wr, k₁.wr],
    by rw [K₃.sp, K₂.sp, k₁.sp]⟩, ?_, by rw [m₃]; exact M₂, by rw [m₃]; exact L₂, ?_⟩
  · by_cases hkp : r ∈ GeneralMul.kept c
    · exact V₃ s.gpr S₂ r hkp
    · have hk' : r ≠ .x30 ∧ r ∉ c.invKept := by simpa [GeneralMul.kept] using hkp
      have h19 : r ≠ .x19 := fun e => hk'.2 (e ▸ List.mem_cons_self)
      obtain hcl : r ∉ clob c.n := fun h => hr (List.mem_filter.mpr ⟨h, by simpa using hk'.2⟩)
      rw [K₃.gpr _ hkp, K₂.gpr _ (by simp [powClob, h19, hcl, hk'.1]), k₁.gpr _ (by simp)]
  · rw [m₃]
    have hw' : GeneralMul.wSave c = GeneralMul.tbl + 256 * Ecw.pcs c.n := rfl
    refine (U₁.trans U₂).cover fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]
      exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
        by rw [hw']; dsimp only; omega, by rw [hw']; dsimp only; omega⟩
    · rcases List.mem_append.mp hw with hw | hw
      · exact ⟨w, List.mem_append_left _ (List.map_subset _ (by decide) hw), Nat.le_refl _, Nat.le_refl _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), Nat.le_refl _,
            Nat.le_refl _⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
            Nat.le_refl _, by dsimp only; omega⟩
  · have e : ∀ x, tmv c.C c.n base s₃ x = tmv c.C c.n base s₂ x := fun x => by
      show toM _ _ _ = toM _ _ _; rw [m₃]
    rw [e, e, e]; exact R₂

/-- A slot of the first 45 is below the table. -/
theorem sl_below (h7 : c.n < 10) {i : Nat} (hi : i < 45) : c.sl i + 8 * c.n ≤ 4096 := by
  by_cases hT : i = TMP
  · subst hT; rcases tmp_at h7 with h | ⟨_, h⟩ <;> omega
  · rw [sl_n hT]
    have : 8 * c.n * i + 8 * c.n ≤ 8 * c.n * 45 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    omega

theorem apart_gMulW {i : Nat} (hi : i < 45)
    (hl : i ∉ [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP])
    (hiA : i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 := by first | decide | exact ⟨by omega_arith, by omega_arith⟩)
    (h7 : c.n < 10) (h0 : 0 < c.n) :
    ∀ w ∈ gMulW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  refine apart_append (apart_slW hl hiA) fun w hw => ?_
  have hl' : i < RX ∨ RY + 9 < i ∨ i = TMP := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    simp only [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] at hl ⊢
    omega
  have A := apart_gTblW h7 h0 hi hl'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact A _ (List.mem_cons_self ..)
  · exact A _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact .inl (by have := sl_below h7 hi; simp only [GeneralMul.tbl]; exact this)

/-- The flag word apart from what the function and the slots `l` hold. -/
theorem flag_unch_gMulW {base : Addr} {l : List Nat} {m m' : Mem} (hu : Unch base (slW c l ++ gMulW c) m m')
    (h7 : c.n < 10) (h0 : 0 < c.n) (hn : base.toNat + size c ≤ 2 ^ 64) (hl : FLAG ∉ l)
    (hlA : ∀ j ∈ l, j ≠ 54 ∧ j ≠ 61 ∧ j ≠ 82 := by decide) :
    word m' base (c.sl FLAG) = word m base (c.sl FLAG) := by
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  refine hu.word (fun w hw => ?_) (by omega_arith)
  rcases apart_append (apart_slW hl (by decide) hlA) (apart_gMulW (c := c) (i := FLAG) (by decide) (by decide) (by decide) h7 h0) w hw with
    h | h
  · exact Or.inl (by omega_arith)
  · exact Or.inr h

theorem fixedOk_gMulW (h7 : c.n < 10) : FixedOk c (gMulW c) := by
  refine (fixedOk_slW (by decide)).append fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  right
  rcases hw with rfl | rfl | rfl <;> dsimp only
  · rw [sl_n, sl_n]; simp only [TX]; omega
  · rw [sl_n, sl_n]; simp only [RX]; omega
  · have := sl_below h7 (i := 12) (by decide); simp only [GeneralMul.tbl]; omega

/-- `R = [k]P`, for the `k` in `K`'s slot and the affine point `P` on the curve
at `px` and `py`, by a call of `vg_<curve>_mul`: `P` copied to `R`'s first two
slots and `3 b R` to `EXPP`'s slot; the constants are kept. -/
theorem gMulAt_ok [Full c] (hc : BaseCfgOk c) (h4 : c.n = 4 ∨ c.n = 5 ∨ c.n = 6 ∨ c.n = 8) (ha : c.C.a ≠ 0)
    (hC : Law c.C) (hv : (GeneralMul.mulFn c).allInstrs (fun i => (!vclobbers i .v29) && keepsV i) = true)
    (hnf : (GeneralMul.mulFn c).noFrames = true) {name : String} {px py : Nat}
    (hpx45 : px < 45) (hpy45 : py < 45) (hpxl : px ∉ [RX, RY, EXPP, TMP]) (hpyl : py ∉ [RX, RY, EXPP, TMP])
    (hpyA : py ≠ 54 ∧ py ≠ 61 ∧ py ≠ 82)
    {base : Addr} {g : Reg → BitVec 64} {s : State} (hs : Scr s base (size c)) (F : Fixed c base g s.mem)
    (hpx : sv c base s px < c.C.p) (hpy : sv c base s py < c.C.p)
    (hP : onCurve c.C (.affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py))) = true) :
    WP isa (GeneralMul.mulAt c name px py) s fun s' => KeepRegs (powClob c.n) s s' ∧
      Unch base (slW c [EXPP] ++ gMulW c) s.mem s'.mem ∧ Fixed c base g s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ))
        (mul (sv c base s K) (.affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py)))) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size c := fun hi => sl_le c h7 hi
  obtain m8 := sl_mod8 c
  obtain ap : ∀ {i j}, i ≠ j → i ≠ TMP → j ≠ TMP → c.sl i ≤ c.sl j ∨ c.sl j + 8 * c.n ≤ c.sl i :=
    fun h hi hj => by rcases sl_apart c h (.inl hi) (.inl hj) with h | h <;> omega_arith
  rw [GeneralMul.mulAt]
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
  obtain U₃ : Unch base (slW c [RX, RY, EXPP]) s.mem s₃.mem :=
    ((O₁.unch.trans O₂.unch).trans O₃.unch).mono fun w hw => by simpa [or_assoc] using hw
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
    unfold Cfg.invKept Cfg.invRegs; rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] <;> decide
  refine WP.mono (fnCall_ok (name := name) (W := gMulW c) (R := Rr) hs₃ (fun t ht hm => ?_) hpres hv hnf)
    fun s₄ ⟨K₄, U₄, R₄⟩ => ?_
  · have et : ∀ i, sv c base t i = sv c base s₃ i := fun i => by
      show wordsVal t.mem _ _ _ = wordsVal s₃.mem _ _ _; rw [hm]
    obtain hqt : ptQ c base t = ptQ c base s₃ := by
      show Point.affine (toM _ _ (sv c base t RX)) (toM _ _ (sv c base t RY)) = _
      rw [et, et]
    refine WP.mono (gMulFn_ok hc h4 ha hC ht
      (by rw [et, e₃ (by decide) (by decide)]; exact F.mp)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.zero)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.onep)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.ap)
      (by rw [et]; exact b₃)
      (by rw [et, rx₃]; exact hpx) (by rw [et, ry₃]; exact hpy)
      (by rw [hqt, hq₃]; exact hP)) fun t' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', ?_⟩
    rw [hqt, hq₃, et, k₃'] at R'
    exact R'
  obtain hs₄ := hs₃.of_keepRegs K₄ (x0_not_powClob h7)
  obtain ⟨M₄, L₄, R₄⟩ := R₄
  obtain U₅ : Unch base (slW c [EXPP] ++ gMulW c) s.mem s₄.mem := (U₃.trans U₄).mono fun w hw => by
    simp only [List.mem_append] at hw ⊢
    rcases hw with hw | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact .inr (.inl (List.mem_map_of_mem (by decide)))
      · exact .inr (.inl (List.mem_map_of_mem (by decide)))
      · exact .inl (List.mem_singleton_self _)
    · exact .inr hw
  obtain hk : ∀ r ∈ [Reg.x1], r ∈ powClob c.n := fun r hr => by
    simp only [List.mem_singleton] at hr; simp [hr, powClob, clob]
  exact ⟨(((k₁.mono hk).trans (k₂.mono hk)).trans (k₃.mono hk)).trans K₄, U₅,
    F.unch h7 hn ((fixedOk_slW (by decide)).append (fixedOk_gMulW h7)) U₅, M₄, L₄, R₄⟩

end VG.Proof.Ecdsa.AArch64

