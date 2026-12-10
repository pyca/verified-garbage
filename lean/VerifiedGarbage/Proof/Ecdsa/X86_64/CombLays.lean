module

import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombH
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ECDSA on x86-64: the fixed-base comb's slots and constants

For a curve with a comb (`Cfg.comb = some d`): the comb's slots are numbered
slots, apart as `tcomb_ok` needs (`tcombLay`), its table of bits is the
first table (`bitsAt c.n 0`, and the word past it), its constants, the
curve's tables, are what `tcomb_ok` needs (`tcombVals`) if the tables are
right (`CombOk`), and the tables the calling convention gives are where the
comb reads them (`tbl_of`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

theorem combW_eq (c : Cfg) (d : CombData) : combW (c.combCfg d).toComb = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := rfl

theorem combSlots_eq (c : Cfg) (d : CombData) : combSlots (c.combCfg d).toComb = [EM, EM, ZERO, RX, RY,
    RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

/-- A comb of one window per table reads all of its tables. -/
theorem CombData.rows_of {d : CombData} (h : d.half = false) : d.rows = d.tbl := by
  simp only [CombData.rows, h, Bool.false_eq_true, ↓reduceIte]

theorem tcombW_eq (c : Cfg) (d : CombData) : tcombW (c.combCfg d) = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + c.combBits, 8 * (c.combCfg d).zw)] := rfl

/-- The comb clears at most the word past the table of `k`'s bits. -/
theorem zw_le {d : CombData} (hd : CombOk c d) : 8 * (c.combCfg d).zw ≤ 8 := by
  have := hd.cover
  show 8 * ((d.w * c.combJ d.w - c.combBits + 7) / 8) ≤ 8
  omega_using [this]

theorem combJ_bounds {d : CombData} (hd : CombOk c d) :
    1 ≤ c.combJ d.w ∧ c.combJ d.w ≤ 64 * c.n + 8 := by
  have h0 := hd.bits
  have hc' := hd.cover
  have hw := hd.w
  have : c.combJ d.w ≤ d.w * c.combJ d.w := Nat.le_mul_of_pos_left _ (by omega_using [hw])
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, by omega_using [h0, hc', this]⟩
  rw [h, Nat.mul_zero] at hc'; omega_using [h0, hc']

/-- The comb's bits end below the temporary area, or start above it. -/
theorem tmp_apart_comb {d : CombData} (hd : CombOk c d) :
    bitsAt c.n 0 + 4 * c.combJ d.w ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ bitsAt c.n 0 := by
  rw [bitsAt_eq, sl_eq']
  by_cases h9 : c.n = 9
  · left
    have hw := Nat.mul_le_mul_right (c.combJ d.w) (hd.w9 h9)
    have := hd.cover
    have hb := hd.bits
    rw [ix_tmp c h9, h9] at *
    omega_using [hw, this, hb]
  · by_cases h6 : c.n = 6
    · left
      have hw := Nat.mul_le_mul_right (c.combJ d.w) hd.w.1
      have := hd.cover
      have hb := hd.bits
      rw [ix_tmp6 c h6, h6] at *
      omega_using [hw, this, hb]
    · right; rw [ix_of_ne c (.inr fun e => e.elim h9 h6)]; simp only [TMP]; omega_using []

theorem combLay {d : CombData} (hc : BaseCfgOk c) (hd : CombOk c d) : CombLay (c.combCfg d).toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hJ : (c.combCfg d).toComb.J = c.combJ d.w := by rw [TCombCfg.toComb_J]; rfl
  have hJb := combJ_bounds hd
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [EM, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by decide), ⟨by rw [hJ]; omega_using [hJb], by rw [hJ]; omega_using [h7, hJb]⟩, ?_, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [EM, EM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [hJ]; show bitsAt c.n 0 + 4 * c.combJ d.w ≤ 8192; rw [bitsAt_eq]; omega_using [h7, hJb]
  · show bitsAt c.n 0 + 3 < 4096; rw [bitsAt_eq]; omega_using [h7]
  · intro w hw
    rw [combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT; rw [hJ]; exact tmp_apart_comb hd
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))

theorem tcombLay {d : CombData} (hc : BaseCfgOk c) (hd : CombOk c d) : TCombLay (c.combCfg d) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hb := bitsAt_le_pad c h7 (j := 0) (by decide)
  have hz := zw_le hd
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
    decide
  have hk : (c.combCfg d).kbytes = c.combBits := rfl
  have hbits : (c.combCfg d).bits = bitsAt c.n 0 := rfl
  have hw := hd.w
  have hcov := hd.cover
  have hB := hd.bits
  refine ⟨combLay hc hd, hw, hcov.1, ?_, ?_, ?_, ⟨hn, by show c.n ≤ 14; omega_using [h7]⟩, ?_, ?_, ?_⟩
  · rw [hbits, hk]; omega_using [hb, hz, hB]
  · intro w hw
    rw [combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [hbits, hk]
    by_cases hT : i = TMP
    · subst hT
      rcases tmp_apart_bits c (j := 0) (.inl (by decide)) (by decide) (c.combBits + 8 * (c.combCfg d).zw) (by omega_using [hz, hB]) with h | h
      · exact Or.inr (by dsimp only; omega_using [h])
      · exact Or.inl (by dsimp only; omega_using [h])
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))
  · intro x hx
    rw [hbits, hk]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [combSlots_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        i < 45 := by decide
      exact Or.inr (sl_below_bits c (this i hi) 0 _ (.inl fun h => by subst h; exact absurd hi (by decide)))
  · show c.sl 21 = c.sl 20 + 8 * c.n
    simp (disch := sl_ne) only [sl_eq]; rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (d.w - 1) < 2 ^ 31
    have : 2 ^ (d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_using [hw])
    have : 16 * c.n * 2 ^ (d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_using [h7]) this
    omega_using [this]
  · exact Nat.le_refl _

/-- The bits the comb reads of `k` are those of `k mod 2^combBits`. -/
theorem combBits_table {d : CombData} (hd : CombOk c d) {f : Nat → Byte} {k : Nat}
    (ht : ∀ t < 64 * c.n, f t = if k.testBit t then 1 else 0) :
    ∀ t < c.combBits, f t = if (k % 2 ^ c.combBits).testBit t then 1 else 0 := fun t h => by
  rw [ht t (Nat.lt_of_lt_of_le h hd.bits.2), Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]

theorem combBits_mod {d : CombData} (hd : CombOk c d) {k : Nat} (hk : k < c.C.n) : k % 2 ^ c.combBits = k :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk hd.n_le)

theorem mont_lt (hc : BaseCfgOk c) (x : Nat) : c.mont x < c.C.p :=
  Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])

/-- The comb's constants, from its tables' facts. -/
theorem tcombVals {d : CombData} (hc : BaseCfgOk c) (hC : Law c.C)
    (hd : CombOkW c.C d.w (c.combJ d.w) d.tbl d.start) : TCombVals (c.combCfg d) c.C d.tbl where
  len := hd.len
  lenH := hd.lenH
  unit := unitMod_pow_two hc.p_odd _
  one_lt := mont_lt hc 1
  one := by
    show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
    rw [toM_cmont hc]; rfl
  entry j hj m hm := by
    rw [combPtW, show (c.combCfg d).w = d.w from rfl, hd.entry j hj m hm]
    exact rep_affine' hC _ _
  start_lt := ⟨mont_lt hc _, mont_lt hc _⟩
  start := by
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (c.mont d.start.1))
      (toM c.C.p (2 ^ (64 * c.n)) (c.mont d.start.2)) 1 _
    rw [toM_cmont hc, toM_cmont hc, show (c.combCfg d).H = 2 ^ (d.w - 1) from rfl,
      show (c.combCfg d).w = d.w from rfl, show (c.combCfg d).J = c.combJ d.w from rfl, hd.start]
    exact rep_affine' hC _ _

theorem comb_mem_consts {d : CombData} (hcd : c.comb = some d) :
    (d.tsym, c.combWords d) ∈ c.combConsts := by
  unfold Cfg.combConsts
  rw [hcd]
  cases c.gtab <;> simp

theorem gtab_mem_consts {d : CombData} (hcd : c.gtab = some d) :
    (d.tsym, c.combWords d) ∈ c.combConsts := by
  unfold Cfg.combConsts
  rw [hcd]
  cases c.comb <;> simp

/-- A table of constants, from the facts the calling convention gives at `s₀`
(`TblsHeld`), at a state that may read their regions and whose memory changed
only in the working space at `base`, a writable region at `s₀`. -/
theorem tbl_of_held_mem {sym : String} {ws : List (BitVec 64)} (hm : (sym, ws) ∈ c.combConsts)
    {s₀ s : State} {base : Addr}
    (ht : TblsHeld c s₀ s₀.wr) (hsc : (⟨base, size⟩ : Region) ∈ s₀.wr)
    (hrd : ∀ r ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts, r ∈ s.rd)
    (hu : Unch base [(0, size)] s₀.mem s.mem) :
    TblMem s (s₀.syms sym) ws ∧ ∀ i < ws.length, ∀ b < 8,
      size ≤ ofs base (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  obtain ⟨held, fit⟩ := ht
  have hr : (⟨s₀.syms sym, 8 * ws.length⟩ : Region) ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts := by
    unfold Abi.constRegions
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  obtain ⟨hf, hdj⟩ := fit _ hr
  have hsc' : Region.Disjoint ⟨s₀.syms sym, 8 * ws.length⟩ ⟨base, size⟩ := hdj _ hsc
  dsimp only at hf
  have hout : ∀ i < ws.length, ∀ b < 8,
      size ≤ ofs base (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
    fun i hi b hb => by
      have hc : (⟨s₀.syms sym, 8 * ws.length⟩ : Region).Contains
          (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) 1 := by
        rw [Offset.add_add]; exact Offset.contains_base _ (by omega_using [hi, hb]) (by omega_using [hf, hi, hb])
      have := hsc' _ hc
      simp only [Region.Contains] at this
      unfold ofs; omega_using [this]
  refine ⟨⟨⟨⟨s₀.syms sym, 8 * ws.length⟩,
    List.mem_append_left _ (hrd _ hr),
    by simp [Region.Contains]⟩, fun i hi => ?_⟩, hout⟩
  rw [← held _ hm i hi]
  refine Mem.readW_congr fun b hb => (hu _ fun w hw => ?_)
  rw [List.mem_singleton.mp hw]
  exact Or.inr (by have := hout i hi b (by omega_using [hb]); dsimp only; omega_using [this])

/-- The comb's tables, by `tbl_of_held_mem`. -/
theorem tbl_of_held {d : CombData} (hcd : c.comb = some d) {s₀ s : State} {base : Addr}
    (ht : TblsHeld c s₀ s₀.wr) (hsc : (⟨base, size⟩ : Region) ∈ s₀.wr)
    (hrd : ∀ r ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts, r ∈ s.rd)
    (hu : Unch base [(0, size)] s₀.mem s.mem) :
    TblMem s (s₀.syms d.tsym) (c.combWords d) ∧ ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s₀.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
  tbl_of_held_mem (comb_mem_consts hcd) ht hsc hrd hu

/-- The tables, from the arguments' facts, at a state whose regions are the
arguments' and whose memory changed only in the working space. -/
theorem tbl_of {d : CombData} (hcd : c.comb = some d) {s₀ s : State} (hp : Pre c s₀) (hrd : s.rd = s₀.rd)
    (hu : Unch (s₀.gpr .r8) [(0, size)] s₀.mem s.mem) :
    TblMem s (s₀.syms d.tsym) (c.combWords d) ∧ ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs (s₀.gpr .r8) (s₀.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
  tbl_of_held hcd hp.tbls (by rw [hp.wr]; simp) (fun r hr => by rw [hrd, hp.rd]; simp [hr]) hu

/-! ### The comb of every other window (`Cfg.combCfgH`) -/

/-- The numbered slots, and past them (`45`, `46`, `47`) the words of `svPt`. -/
def slv (c : Cfg) (i : Nat) : Nat :=
  if i < 45 then c.sl i else if i = 45 then c.svPt.x else if i = 46 then c.svPt.y else c.svPt.z

theorem slv_lt (c : Cfg) {i : Nat} (h : i < 45) : slv c i = c.sl i := by
  unfold slv; simp only [h, ↓reduceIte]

theorem slv_ge (c : Cfg) {i : Nat} (hi : ¬ i < 45) :
    bitsAt c.n 2 + 8 * c.n * (i - 45) = slv c i ∨ 48 ≤ i := by
  unfold slv Cfg.svPt
  simp only [hi, ↓reduceIte]
  by_cases h5 : i = 45
  · subst h5; left; simp
  · by_cases h6 : i = 46
    · subst h6; left; simp
    · by_cases h7 : i = 47
      · subst h7; left; simp only [h5, h6, ↓reduceIte]; omega_using []
      · right; omega_using [hi, h5, h6, h7]

theorem slv_apart (c : Cfg) {i j : Nat} (hi : i < 48) (hj : j < 48) (hiT : i ≠ TMP)
    (hjT : j ≠ TMP) (h : i ≠ j) : slv c i + 8 * c.n ≤ slv c j ∨ slv c j + 8 * c.n ≤ slv c i := by
  by_cases hi5 : i < 45 <;> by_cases hj5 : j < 45
  · have e1 := slv_lt c hi5
    have e2 := slv_lt c hj5
    rw [e1, e2]; exact sl_apart c h
  · have e1 := slv_lt c hi5
    have := sl_below_bits c hi5 2 0 (.inl hiT)
    rcases slv_ge c hj5 with e | e
    · left; rw [e1, ← e]; omega_using [this]
    · omega_using [e, hj]
  · have e2 := slv_lt c hj5
    have := sl_below_bits c hj5 2 0 (.inl hjT)
    rcases slv_ge c hi5 with e | e
    · right; rw [e2, ← e]; omega_using [this]
    · omega_using [e, hi]
  · rcases slv_ge c hi5 with e | e
    · rcases slv_ge c hj5 with e' | e'
      · rw [← e, ← e']
        have : i - 45 + 1 ≤ j - 45 ∨ j - 45 + 1 ≤ i - 45 := by omega_using [h, hi5, hj5]
        rcases this with h' | h'
        · left; have := Nat.mul_le_mul_left (8 * c.n) h'; rw [Nat.mul_succ] at this; omega_using [this]
        · right; have := Nat.mul_le_mul_left (8 * c.n) h'; rw [Nat.mul_succ] at this; omega_using [this]
      · omega_using [e', hj]
    · omega_using [e, hi]

theorem slv_inj (c : Cfg) (hn : 0 < c.n) {i j : Nat} (hi : i < 48) (hj : j < 48) (hiT : i ≠ TMP)
    (hjT : j ≠ TMP) (h : slv c i = slv c j) : i = j := by
  by_contra hij
  have := slv_apart c hi hj hiT hjT hij
  omega_using [hn, h, this]

/-- `rcb`'s slots apart, as indices of `slv`. -/
theorem rcbApart_slv (hn : 0 < c.n) {S : RcbSlots} {p q o : Pt} {lw lr : List Nat}
    (hw : rcbW S o = lw.map (slv c)) (hr : rcbR S p q = lr.map (slv c))
    (hb : ∀ i ∈ lw ++ lr, i < 48 ∧ i ≠ TMP) (hnd : lw.Nodup) (hd : ∀ i ∈ lr, i ∉ lw) : RcbApart S p q o := by
  have inj : ∀ x ∈ lw ++ lr, ∀ y ∈ lw ++ lr, slv c x = slv c y → x = y := fun x hx y hy e =>
    slv_inj c hn (hb x hx).1 (hb y hy).1 (hb x hx).2 (hb y hy).2 e
  refine ⟨hw ▸ List.pairwise_map.mpr (hnd.imp_of_mem fun hx hy hne e =>
    hne (inj _ (List.mem_append_left _ hx) _ (List.mem_append_left _ hy) e)), fun x hx hx' => ?_⟩
  rw [hr] at hx; rw [hw] at hx'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, e⟩ := List.mem_map.mp hx'
  exact hd i hi (inj _ (List.mem_append_left _ hj) _ (List.mem_append_right _ hi) e ▸ hj)

theorem lay_slv (hc : BaseCfgOk c) {M : Mod} (hmo : M.mo = c.sl MP) (htmp : M.tmp = c.sl TMP)
    (hMn : M.n = c.n) {l : List Nat} (hl : ∀ i ∈ l, i < 48 ∧ i ≠ MP ∧ i ≠ TMP) :
    Lay M size (· ∈ l.map (slv c)) := by
  have hn := hc.n0
  have h7 := hc.n10
  have hp := bitsAt_le_pad c h7 (j := 2) (by decide)
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [hMn]
    by_cases h5 : i < 45
    · rw [slv_lt c h5]; exact sl_le c h7 h5
    · rcases slv_ge c h5 with e | e
      · rw [← e]
        have : 8 * c.n * (i - 45) ≤ 8 * c.n * 2 := Nat.mul_le_mul_left _ (by omega_using [(hl i hi).1])
        omega_using [this, hp]
      · omega_using [e, (hl i hi).1]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [hMn]
    exact slv_apart c (hl i hi).1 (hl j hj).1 (hl i hi).2.2 (hl j hj).2.2 fun h => hxy (h ▸ rfl)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [hMn, hmo]
    have := slv_apart c (hl i hi).1 (show MP < 48 by decide) (hl i hi).2.2 (by decide) (hl i hi).2.1
    rwa [slv_lt c (i := MP) (by decide)] at this
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [hMn, htmp]
    by_cases h5 : i < 45
    · rw [slv_lt c h5]; exact sl_apart c (hl i hi).2.2
    · rcases tmp_apart_bits c (j := 2) (.inl (by decide)) (by decide) (24 * c.n) (by omega_using []) with h | h
      · rcases slv_ge c h5 with e | e
        · right; rw [← e]; omega_using [h]
        · omega_using [e, (hl i hi).1]
      · rcases slv_ge c h5 with e | e
        · left; rw [← e]
          have : 8 * c.n * (i - 45) ≤ 8 * c.n * 2 := Nat.mul_le_mul_left _ (by omega_using [(hl i hi).1])
          omega_using [this, h]
        · omega_using [e, (hl i hi).1]

theorem combSlotsH_eq (c : Cfg) (d : CombData) :
    combSlots (c.combCfgH d).toComb ++ [c.svPt.x, c.svPt.y, c.svPt.z] = [EM, EM, ZERO, RX, RY,
      RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, 45, 46, 47].map (slv c) := rfl

theorem combWH_eq (c : Cfg) (d : CombData) : combW (c.combCfgH d).toComb = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := rfl

theorem combSlotsH_eq' (c : Cfg) (d : CombData) : combSlots (c.combCfgH d).toComb = [EM, EM, ZERO, RX, RY,
    RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

theorem combJH_bounds {d : CombData} (hd : CombOk c d) (hh : HalfNums c d) :
    3 ≤ c.combJ (2 * d.w) ∧ 6 * c.combJ (2 * d.w) ≤ 64 * c.n + 8 := by
  have := Nat.mul_le_mul_right (c.combJ (2 * d.w)) hh.w.2
  have hb := hd.bits
  have hn := hh.nb
  have hp := hh.pad
  refine ⟨hh.J3, ?_⟩
  have e : 2 * d.w * c.combJ (2 * d.w) = 2 * (d.w * c.combJ (2 * d.w)) := Nat.mul_assoc _ _ _
  omega_using [this, e, hn, hp]

/-- The half comb clears at most two words past the table of `k`'s bits. -/
theorem zwH_le {d : CombData} (hh : HalfNums c d) :
    c.combBits + 8 * (c.combCfgH d).zw ≤ 64 * c.n + 8 := by
  have hn := hh.nb
  have hp := hh.pad
  show c.combBits + 8 * ((2 * d.w * c.combJ (2 * d.w) - c.combBits + 7) / 8) ≤ 64 * c.n + 8
  omega_using [hn, hp]

theorem combLayH {d : CombData} (hc : BaseCfgOk c) (hd : CombOk c d) (hh : HalfNums c d) :
    CombLay (c.combCfgH d).toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hJ : (c.combCfgH d).toComb.J = c.combJ (2 * d.w) := by rw [TCombCfg.toComb_J]; rfl
  have hJb := combJH_bounds hd hh
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [EM, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by decide), ⟨by rw [hJ]; omega_using [hJb], by rw [hJ]; omega_using [h7, hJb]⟩, ?_, ?_, ?_⟩
  · rw [combSlotsH_eq']
    exact lay_map hc rfl rfl rfl (l := [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [EM, EM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [hJ]; show bitsAt c.n 0 + 4 * c.combJ (2 * d.w) ≤ 8192; rw [bitsAt_eq]; omega_using [h7, hJb]
  · show bitsAt c.n 0 + 3 < 4096; rw [bitsAt_eq]; omega_using [h7]
  · intro w hw
    rw [combWH_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT; rw [hJ]
      rcases tmp_apart_bits c (j := 0) (.inl (by decide)) (by decide) (4 * c.combJ (2 * d.w))
        (by omega_using [hJb]) with h | h
      · exact Or.inr h
      · exact Or.inl h
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))

theorem tcombLayH {d : CombData} (hc : BaseCfgOk c) (hd : CombOk c d) (hh : HalfNums c d) :
    TCombLay (c.combCfgH d) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hb := bitsAt_le_pad c h7 (j := 0) (by decide)
  have hz := zwH_le hh
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
    decide
  have hk : (c.combCfgH d).kbytes = c.combBits := rfl
  have hbits : (c.combCfgH d).bits = bitsAt c.n 0 := rfl
  have hw := hd.w
  have hcov := hd.cover
  have hB := hd.bits
  have hJ2 := hh.J2
  have hnb : (c.combCfgH d).nb = d.w * c.combJ d.w + d.w := by
    show 2 * d.w * c.combJ (2 * d.w) = _
    rw [Nat.mul_right_comm, hJ2, Nat.succ_mul, Nat.mul_comm (c.combJ d.w)]
  refine ⟨combLayH hc hd hh, hw, ?_, ?_, ?_, ?_, ⟨hn, by show c.n ≤ 14; omega_using [h7]⟩, ?_, ?_, ?_⟩
  · rw [hk, hnb]; omega_using [hcov]
  · rw [hbits, hk]; omega_using [hb, hz]
  · intro w hw
    rw [combWH_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [hbits, hk]
    by_cases hT : i = TMP
    · subst hT
      rcases tmp_apart_bits c (j := 0) (.inl (by decide)) (by decide) (c.combBits + 8 * (c.combCfgH d).zw) hz with h | h
      · exact Or.inr (by dsimp only; omega_using [h])
      · exact Or.inl (by dsimp only; omega_using [h])
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))
  · intro x hx
    rw [hbits, hk]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [combSlotsH_eq'] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        i < 45 := by decide
      exact Or.inr (sl_below_bits c (this i hi) 0 _ (.inl fun h => by subst h; exact absurd hi (by decide)))
  · show c.sl 21 = c.sl 20 + 8 * c.n
    simp (disch := sl_ne) only [sl_eq]; rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (d.w - 1) < 2 ^ 31
    have : 2 ^ (d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_using [hw])
    have : 16 * c.n * 2 ^ (d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_using [h7]) this
    omega_using [this]
  · show d.w * c.combJ (2 * d.w) ≤ 2 * d.w * c.combJ (2 * d.w)
    rw [Nat.mul_assoc]; omega_using []

/-- Where the comb of every other window keeps the odd windows' sum. -/
theorem hLayH {d : CombData} (hc : BaseCfgOk c) (hh : HalfNums c d) :
    HLay (c.combCfgH d) size c.svPt := by
  have hn := hc.n0
  have hz := zwH_le hh
  have hl : ∀ i ∈ [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, 45, 46, 47],
      i < 48 ∧ i ≠ TMP := by decide
  have hin : ∀ x ∈ [c.svPt.x, c.svPt.y, c.svPt.z], ∃ i, 45 ≤ i ∧ i < 48 ∧ x = slv c i := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨45, by decide, by decide, rfl⟩
    · exact ⟨46, by decide, by decide, rfl⟩
    · exact ⟨47, by decide, by decide, rfl⟩
  refine ⟨?_, fun x hx hx' => ?_, ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, fun x hx => ?_,
    rcbApart_slv hn (lw := [T0, T1, T2, T3, T4, T5, 45, 46, 47]) (lr := [EM, EM, RX, RY, RZ, RX, RY, RZ])
      rfl rfl (by decide) (by decide) (by decide),
    rcbApart_slv hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (lr := [EM, EM, 45, 46, 47, 45, 46, 47])
      rfl rfl (by decide) (by decide) (by decide),
    rcbApart_slv hn (lw := [T0, T1, T2, T3, T4, T5, RX, RY, RZ]) (lr := [EM, EM, DX, DY, DZ, DX, DY, DZ])
      rfl rfl (by decide) (by decide) (by decide),
    rcbApart_slv hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (lr := [EM, EM, RX, RY, RZ, RX, RY, RZ])
      rfl rfl (by decide) (by decide) (by decide),
    rcbApart_slv hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (lr := [EM, EM, RX, RY, RZ, 45, 46, 47])
      rfl rfl (by decide) (by decide) (by decide)⟩
  · rw [combSlotsH_eq]
    exact lay_slv hc rfl rfl rfl fun i hi => ⟨(hl i hi).1, fun e => absurd (e ▸ hi) (by decide), (hl i hi).2⟩
  · obtain ⟨i, hi1, hi2, rfl⟩ := hin x hx
    rw [combSlotsH_eq'] at hx'
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hx'
    have hj' := hl j (List.mem_append_left [45, 46, 47] hj)
    have : j = i := slv_inj c hn hj'.1 hi2 hj'.2 (fun e => absurd (e ▸ hi1) (by decide)) (by rw [← e]; exact slv_lt c (by
      omega_using [hj'.1, show j < 45 from by
        have : ∀ i ∈ [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ], i < 45 := by
          decide
        exact this j hj]))
    have : ∀ i ∈ [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ], i < 45 := by
      decide
    omega_using [this j hj, ‹j = i›, hi1]
  · have := slv_inj c hn (i := 45) (j := 46) (by decide) (by decide) (by decide) (by decide) e
    exact absurd this (by decide)
  · have := slv_inj c hn (i := 45) (j := 47) (by decide) (by decide) (by decide) (by decide) e
    exact absurd this (by decide)
  · have := slv_inj c hn (i := 46) (j := 47) (by decide) (by decide) (by decide) (by decide) e
    exact absurd this (by decide)
  · left
    obtain ⟨i, hi1, hi2, rfl⟩ := hin x hx
    rcases slv_ge c (show ¬ i < 45 by omega_using [hi1]) with e | e
    · rw [← e]
      show bitsAt c.n 0 + c.combBits + 8 * (c.combCfgH d).zw ≤ _
      rw [bitsAt_eq, bitsAt_eq]; omega_using [hz]
    · omega_using [e, hi2]

theorem getD_map_range {α : Type} (f : Nat → α) {n j : Nat} (hj : j < n) (d : α) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

/-- The half comb's constants: every other table of the comb's. -/
theorem tcombValsH {d : CombData} (hc : BaseCfgOk c) (hC : Law c.C) (hh : d.half = true) (hn : HalfNums c d) (hw9 : d.w < 9)
    (hd : CombOkW c.C d.w (c.combJ d.w) d.tbl d.start) : TCombValsJ (c.combCfgH d) c.C d.rows := by
  have hJ2 := hn.J2
  have hJ3 := hn.J3
  have hrows : d.rows = (List.range ((d.tbl.length + 1) / 2)).map fun j => d.tbl.getD (2 * j) [] := by
    simp only [CombData.rows, hh, ↓reduceIte]
  have hlen : (d.tbl.length + 1) / 2 = c.combJ (2 * d.w) := by rw [hd.len]; omega_using [hJ2]
  have hget : ∀ j < c.combJ (2 * d.w), d.rows.getD j [] = d.tbl.getD (2 * j) [] := fun j hj => by
    rw [hrows, getD_map_range _ (by omega_using [hlen, hj])]
  have h2j : ∀ j < c.combJ (2 * d.w), 2 * j < c.combJ d.w := fun j hj => by omega_using [hJ2, hj]
  exact {
    len := by rw [hrows, List.length_map, List.length_range, hlen]; rfl
    lenH := fun j hj => by rw [hget j hj]; exact hd.lenH _ (h2j j hj)
    unit := unitMod_pow_two hc.p_odd _
    one_lt := mont_lt hc 1
    one := by
      show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
      rw [toM_cmont hc]; rfl
    entry := fun j hj m hm => by
      have hj' : j < c.combJ (2 * d.w) := hj
      have e : combAt d.rows j m = combAt d.tbl (2 * j) m := by unfold combAt; rw [hget j hj']
      rw [e, combPtW, show (c.combCfgH d).w * (c.combCfgH d).st * j = d.w * (2 * j) by
        show d.w * 2 * j = _; rw [Nat.mul_assoc], hd.entry _ (h2j j hj') m hm]
      exact rep_affine' hC _ _
    J2 := by show 2 ≤ c.combJ (2 * d.w); omega_using [hJ3]
    st1 := by show 1 ≤ 2; decide
    st31 := by
      show d.w * 2 < 2 ^ 31
      exact Nat.lt_of_lt_of_le (show d.w * 2 < 18 by omega_using [hw9]) (by decide)
    nbs := fun i hi => by
      show d.w * (2 * i + 0) + d.w ≤ 2 * d.w * c.combJ (2 * d.w)
      have hi' : i + 1 ≤ c.combJ (2 * d.w) := hi
      have := Nat.mul_le_mul_left (2 * d.w) hi'
      rw [Nat.mul_succ] at this
      have e : d.w * (2 * i + 0) = 2 * d.w * i := by rw [Nat.add_zero, Nat.mul_left_comm, Nat.mul_assoc]
      omega_using [this, e] }

end VG.Proof.Ecdsa.X86_64
