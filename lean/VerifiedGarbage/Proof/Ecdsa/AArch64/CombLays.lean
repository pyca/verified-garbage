module

import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
import VerifiedGarbage.Proof.Ecdsa.AArch64.Padd
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ECDSA on AArch64: the fixed-base comb's slots and constants

The comb's slots are numbered slots, apart as `tcomb_ok` needs (`tcombLay`),
its table of bits is the first table (`bitsAt c.n 0`, and one word of the
next), and its constants, the curve's tables, are what `tcomb_ok` needs
(`tcombVals`) if the tables are right (`CombOkW`, which a curve's own facts
prove).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

theorem combW_eq (c : Cfg) : combW c.combCfg.toComb = slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
    T4, T5, DX, DY, DZ, TMP] := rfl

theorem combSlots_eq (c : Cfg) : combSlots c.combCfg.toComb = [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

theorem tcombW_eq (c : Cfg) : tcombW c.combCfg = slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
    T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + 64 * c.n, 8 * c.combCfg.zw)] := rfl

theorem zw_le {c : Cfg} (hn : 0 < c.n) : 8 * c.combCfg.zw ≤ 64 * c.n := by
  show 8 * ((7 * ((64 * c.n + 6) / 7) - 64 * c.n + 7) / 8) ≤ 64 * c.n
  omega_arith

/-- The comb's configuration with another negation scratch. -/
abbrev combNegAt (c : Cfg) (i : Nat) : TCombCfg := { c.combCfg with neg := c.sl i }

theorem combAtW_eq (c : Cfg) (i : Nat) : combW (combNegAt c i).toComb = slW c [RX, RY, RZ, TX, TY, TZ, i, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] := rfl

theorem combAtSlots_eq (c : Cfg) (i : Nat) : combSlots (combNegAt c i).toComb = [AP, BM, ZERO, RX, RY, RZ, TX, TY,
    TZ, i, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

theorem combLayAt (hc : BaseCfgOk c) {i : Nat} (hi : i = PT ∨ i = EXPP) : CombLay (combNegAt c i).toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hJ : (combNegAt c i).toComb.J = Cfg.combJ c.n := by rw [TCombCfg.toComb_J]; rfl
  have hb := bitsAt0_le c h7
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [AP, BM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, i, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by rcases hi with rfl | rfl <;> decide) (hl := by rcases hi with rfl | rfl <;> decide), ⟨by rw [hJ]; unfold Cfg.combJ; omega_arith, by rw [hJ]; unfold Cfg.combJ; omega_arith⟩, ?_, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, i, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (hl := by rcases hi with rfl | rfl <;> decide)
  · exact map_sl_disj hn (l₁ := [AP, BM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, i, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by rcases hi with rfl | rfl <;> decide) (h₂ := by rcases hi with rfl | rfl <;> decide)
  · rw [hJ]; show bitsAt c.n 0 + 4 * ((64 * c.n + 6) / 7) ≤ 8192; omega_arith
  · show bitsAt c.n 0 + 3 < 4096; omega_arith
  · intro w hw
    rw [combAtW_eq] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have hl : ∀ x ∈ [RX, RY, RZ, TX, TY, TZ, i, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], x < 45 := by
      rcases hi with rfl | rfl <;> decide
    exact sl_bits0 c (hl x hx) (by rw [hJ]; unfold Cfg.combJ; omega_arith)

theorem combLay (hc : BaseCfgOk c) : CombLay c.combCfg.toComb size := combLayAt hc (.inl rfl)

/-- The comb's additions, inline or by calls. -/
theorem combAddOk (hc : BaseCfgOk c) :
    AddOk c.combCfg.M size (· ∈ combSlots c.combCfg.toComb) c.combCfg.S c.combCfg.A c.combCfg.E
      c.combCfg.D c.padd :=
  addOk_of hc (by
    rw [combSlots_eq]
    exact lay_map_em hc rfl rfl rfl (l := [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide))

/-- The comb's entry is one area of `2 n` words. -/
theorem combCfg_exy (c : Cfg) : c.combCfg.E.y = c.combCfg.E.x + 8 * c.combCfg.M.n := by
  show 64 + 8 * c.n * 21 = 64 + 8 * c.n * 20 + 8 * c.n
  rw [Nat.mul_succ]; omega_arith

theorem tcombLayAt (hc : BaseCfgOk c) {i : Nat} (hi : i = PT ∨ i = EXPP) : TCombLay (combNegAt c i) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hb := bitsAt_le c h7 (j := 1) (by decide)
  have hb4 := bitsAt0_le c h7
  have hb0 : bitsAt c.n 1 = bitsAt c.n 0 + 64 * c.n := by rw [bitsAt_eq, bitsAt_eq]; omega_arith
  have hz : 8 * (combNegAt c i).zw ≤ 64 * c.n := zw_le hn
  have hl : ∀ x ∈ [RX, RY, RZ, TX, TY, TZ, i, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], x < 45 := by
    rcases hi with rfl | rfl <;> decide
  have hk : (combNegAt c i).kbytes = 64 * c.n := rfl
  have hbits : (combNegAt c i).bits = bitsAt c.n 0 := rfl
  have hw : (combNegAt c i).w = 7 := rfl
  have hJ : (combNegAt c i).J = (64 * c.n + 6) / 7 := rfl
  have h4 := hc.n4
  refine ⟨combLayAt hc hi, ⟨by rw [hw]; decide, by rw [hw]; decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, by show c.n ≤ 9; omega_arith,
    fun h => ⟨by have : c.n % 2 = 1 := h; show 5 ≤ c.n; omega_arith,
      by show 64 + 8 * c.n * 21 = 64 + 8 * c.n * 20 + 8 * c.n; rw [Nat.mul_succ]; omega_arith⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hk, hw, hJ]; omega_arith
  · rw [hbits, hk]; show _ ≤ 8192; omega_arith
  · intro _; rw [hbits, hk, ← hb0]; exact bitsAt_mod8 c 1
  · rw [hbits, hw, hJ]; omega_arith
  · intro w hw
    rw [combAtW_eq] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    rw [hbits, hk]
    have : 8 * (combNegAt c i).zw ≤ 8 := by
      show 8 * ((7 * ((64 * c.n + 6) / 7) - 64 * c.n + 7) / 8) ≤ 8; omega_arith
    exact (sl_bits0 c (hl x hx) (L := 64 * c.n + 8 * (combNegAt c i).zw) (by omega_arith)).imp
      (fun h => by omega_arith) id
  · intro x hx
    rw [hbits, hk]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [combAtSlots_eq] at hx
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
      have : ∀ x ∈ [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, i, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        x < 45 ∧ x ≠ TMP := by rcases hi with rfl | rfl <;> decide
      exact Or.inr (sl_below_bits c (this x hx').1 0 _ (this x hx').2)
  · show (64 + 8 * c.n * 20) % 16 = 0; omega_arith
  · intro h; have : c.n % 2 = 0 := h; show (64 + 8 * c.n * 21) % 16 = 0; omega_arith
  · show 16 * c.n * 2 ^ (7 - 1) ≤ 32768; omega_arith
  · show 16 * c.n * 2 ^ (7 - 1) < 65536; omega_arith

theorem tcombLay (hc : BaseCfgOk c) : TCombLay c.combCfg size := tcombLayAt hc (.inl rfl)

theorem combAAt (hc : BaseCfgOk c) {i : Nat} (hi : i = PT ∨ i = EXPP) : CombA (combNegAt c i).toComb where
  sl := by
    rw [combAtSlots_eq]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact sl_mod8 c y
  mod := MP'_A c
  call f m' h := by
    refine ⟨(hc.call_p f m' h).2, fun x hx => ?_⟩
    rw [combAtSlots_eq] at hx
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
    have : ∀ x ∈ [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, i, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
      x < 45 ∧ x ≠ TMP := by rcases hi with rfl | rfl <;> decide
    exact sl_own c hc.n10 (this x hx').1 (this x hx').2

theorem combA (hc : BaseCfgOk c) : CombA c.combCfg.toComb := combAAt hc (.inl rfl)

theorem mont_lt (hc : BaseCfgOk c) (x : Nat) : c.mont x < c.C.p :=
  Nat.mod_lt _ (by have := hc.p_ge; omega_arith)

/-- The comb's constants for `J` digits, from its tables' facts. -/
theorem tcombValsJ (hc : BaseCfgOk c) (hC : Law c.C) (kbytes : Nat) {J : Nat}
    (hT : CombOkW c.C Cfg.combW J c.tbl c.start) :
    TCombVals { c.combCfg with kbytes := kbytes, J := J } c.C c.tbl where
  len := hT.len
  lenH := hT.lenH
  tbl_lt := hT.lt
  unit := unitMod_pow_two hc.p_odd _
  one_lt := mont_lt hc 1
  one := by
    show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
    rw [toM_cmont hc]; rfl
  entry j hj m hm := by
    rw [combPtW, show c.combCfg.w = Cfg.combW from rfl, hT.entry j hj m hm]
    exact rep_affine' hC _ _
  start_lt := ⟨mont_lt hc _, mont_lt hc _⟩
  start := by
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (c.mont c.start.1))
      (toM c.C.p (2 ^ (64 * c.n)) (c.mont c.start.2)) 1 _
    rw [toM_cmont hc, toM_cmont hc]
    show Rep c.C _ _ 1 (mul (2 ^ (Cfg.combW - 1) * geomW Cfg.combW J) (G c.C))
    rw [hT.start]
    exact rep_affine' hC _ _

/-- The comb's constants, from its tables' facts. -/
theorem tcombVals (hc : BaseCfgOk c) (hC : Law c.C) (hT : CombOkW c.C Cfg.combW (Cfg.combJ c.n) c.tbl c.start) :
    TCombVals c.combCfg c.C c.tbl := tcombValsJ hc hC (64 * c.n) hT

/-- The tables, from the arguments' facts, at a state whose regions are the
arguments' and whose memory changed only in the working space. -/
theorem tbl_of {ws : List (BitVec 64)} {s₀ s : State} {T base : Addr} (hp : TblPreW ws s₀ T base)
    (hrd : s.rd = s₀.rd)
    (hu : Unch base [(0, size)] s₀.mem s.mem) :
    TblMem s T ws ∧ ∀ i < ws.length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  have hf := hp.fit
  have hout : ∀ i < ws.length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := fun i hi b hb => by
    have hc : (⟨T, 8 * ws.length⟩ : Region).Contains
        (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) 1 := by
      rw [Offset.add_add]; exact Offset.contains_base T (by omega_arith) (by omega_arith)
    have := hp.sc _ hc
    simp only [Region.Contains] at this
    unfold ofs; omega_arith
  refine ⟨⟨⟨_, List.mem_append_left _ (hrd ▸ hp.rd), by simp [Region.Contains]⟩, fun i hi => ?_⟩, hout⟩
  rw [← hp.held i hi]
  refine Mem.readW_congr fun b hb => (hu _ fun w hw => ?_)
  rw [List.mem_singleton.mp hw]
  exact Or.inr (by have := hout i hi b (by omega_arith); dsimp only; omega_arith)

/-- The cleared word of the table of bits is apart from the slots. -/
theorem apart_zw {i : Nat} (hi : i < 45) :
    ∀ w ∈ [(bitsAt c.n 0 + 64 * c.n, 8 * c.combCfg.zw)], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  intro w hw
  rw [List.mem_singleton.mp hw]
  have : 8 * c.combCfg.zw ≤ 8 := by
    show 8 * ((7 * ((64 * c.n + 6) / 7) - 64 * c.n + 7) / 8) ≤ 8; omega_arith
  rcases sl_bits0 c hi (L := 64 * c.n + 8 * c.combCfg.zw) (by omega_arith) with h | h
  · exact Or.inr (by dsimp only; omega_arith)
  · exact Or.inl (by dsimp only; omega_arith)

theorem fixedOk_tcombW : FixedOk c (tcombW c.combCfg) := by
  rw [tcombW_eq]
  refine FixedOk.append (fixedOk_slW (by decide)) fun w hw => ?_
  rw [List.mem_singleton.mp hw]
  exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (i := 12) (by decide) 0 _))

/-- What the signature's comb (`Cfg.combP`) writes: the comb's ranges,
`EM`'s slot, where it may copy `b`, `EXPP`'s, where it may keep `3b`, and the
table of the scalar's bits, whose top it may clear. -/
def combPW (c : Cfg) : List (Nat × Nat) :=
  tcombW c.combCfg ++ slW c [EM, EXPP] ++ [(bitsAt c.n 0, 64 * c.n)]

theorem fixedOk_combPW : FixedOk c (combPW c) :=
  (fixedOk_tcombW.append (fixedOk_slW (by decide))).append (fixedOk_tbl 0)

/-- The flag word apart from what the signature's comb writes. -/
theorem flag_unch_combP {base : Addr} {m m' : Mem} (hu : Unch base (combPW c) m m')
    (h7 : c.n < 10) (h0 : 0 < c.n) (hn : base.toNat + size ≤ 2 ^ 64) :
    word m' base (c.sl FLAG) = word m base (c.sl FLAG) := by
  have hF := sl_le c h7 (i := FLAG) (by decide)
  rw [combPW, tcombW_eq] at hu
  refine hu.word (fun w hw => ?_) (by omega_arith)
  rcases apart_append (apart_append (apart_append (apart_slW (c := c) (i := FLAG) (by decide))
    (apart_zw (c := c) (i := FLAG) (by decide))) (apart_slW (c := c) (i := FLAG) (l := [EM, EXPP]) (by decide)))
    (apart_tbl (c := c) (i := FLAG) (by decide) 0 h7) w hw with h | h
  · exact Or.inl (by omega_arith)
  · exact Or.inr h

/-- A slot apart from what the signature's comb writes. -/
theorem sv_unch_combP {base : Addr} {m m' : Mem} (hu : Unch base (combPW c) m m')
    (h7 : c.n < 10) (hn : base.toNat + size ≤ 2 ^ 64) {i : Nat} (hi : i < 45)
    (hl : i ∉ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM, EXPP]) :
    wordsVal m' base (c.sl i) c.n = wordsVal m base (c.sl i) c.n := by
  rw [combPW, tcombW_eq] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  exact sv_unch hu h7 hn hi (apart_append (apart_append (apart_append (apart_slW (by simp [hl]))
    (apart_zw hi)) (apart_slW (l := [EM, EXPP]) (by simp [hl]))) (apart_tbl hi 0 h7))

/-- The comb's facts for `J` digits of the `kbytes` low bits of `k`, after only the table of bits
changed. -/
theorem tcombFixed_bits (hc : BaseCfgOk c) {base : Addr} {s s' : State} {k k' kbytes J : Nat} {T : Addr}
    {ws : List (BitVec 64)} (hn : base.toNat + size ≤ 2 ^ 64) (hf : TCombFixed c.combCfg c.C base size s k T ws)
    (U : Unch base [(bitsAt c.n 0, 64 * c.n)] s.mem s'.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hsy : s'.syms = s.syms)
    (hb : ∀ t < kbytes, s'.mem (off base (bitsAt c.n 0 + t)) = if k'.testBit t then 1 else 0)
    (hk : k' < 2 ^ kbytes) :
    TCombFixed { c.combCfg with kbytes := kbytes, J := J } c.C base size s' k' T ws := by
  have h7 := hc.n10
  obtain svu : ∀ i, i < 45 → wordsVal s'.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n :=
    fun i hi => sv_unch U h7 hn hi (apart_tbl hi 0 h7)
  obtain tv : ∀ i, i < 45 → tmv c.C c.n base s' (c.sl i) = tmv c.C c.n base s (c.sl i) :=
    fun i hi => by show toM _ _ _ = toM _ _ _; rw [svu i hi]
  refine ⟨(tv AP (by decide)).trans hf.a, (tv BM (by decide)).trans hf.b, fun x hx => ?_,
    (svu ZERO (by decide)).trans hf.zero, hb, hk, by rw [hsy]; exact hf.tsym,
    TblMem.of_unch hf.tbl (by rw [hrd, hwr]) U (fun w hw => ?_) hf.out, hf.out⟩
  · have := hf.ro_lt x hx
    simp only [combRo, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · show wordsVal s'.mem base (c.sl AP) c.n < _; rw [svu AP (by decide)]; exact this
    · show wordsVal s'.mem base (c.sl BM) c.n < _; rw [svu BM (by decide)]; exact this
    · show wordsVal s'.mem base (c.sl ZERO) c.n < _; rw [svu ZERO (by decide)]; exact this
  · rw [List.mem_singleton.mp hw]
    have := bitsAt0_le c h7
    have hs : size = 8192 := rfl
    dsimp only; omega_arith

theorem combClob_regs : ∀ n < 10, Reg.x0 ∉ combClob n ∧ Reg.x20 ∉ combClob n := by
  unfold combClob maskRegs clob acc; decide

theorem x0_not_combClob {n : Nat} (hn : n < 10) : Reg.x0 ∉ combClob n := (combClob_regs n hn).1

theorem x20_not_combClob {n : Nat} (hn : n < 10) : Reg.x20 ∉ combClob n := (combClob_regs n hn).2

theorem tcombClob_regs : ∀ n < 10, Reg.x0 ∉ tcombClob n ∧ Reg.x20 ∉ tcombClob n := by
  unfold tcombClob entryRegs selRegs combClob maskRegs clob acc; decide

theorem x0_not_tcombClob {n : Nat} (hn : n < 10) : Reg.x0 ∉ tcombClob n := (tcombClob_regs n hn).1

theorem x20_not_tcombClob {n : Nat} (hn : n < 10) : Reg.x20 ∉ tcombClob n := (tcombClob_regs n hn).2

end VG.Proof.Ecdsa.AArch64
