module

import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Mont.AArch64.Words
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Mont.AArch64.Row
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-! ### `Weierstrass.AArch64.TCombSelect`, which this module and modules that import it used -/

section

/-!
# The comb from tables in memory on AArch64: the selection's scalar parts

The parts of the selection (`TCombSelectV`) on general registers: the
table's address into `x16`, from the static `tsym`'s plus `j` tables, with
`x7 = 0` and `x5 = 1` (`selSetup_ok`), and `Z = R` unless the magnitude is
zero, by the carry of `subs` (`selZ_carry`) and `csel` (`zWords_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

theorem entryRegs_regs : ∀ n ≤ 9, ∀ r ∈ entryRegs n,
    r ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x16, .x17, .x19] := by decide

/-- The carry after `subs _, x, 1` is set exactly if `x ≠ 0`. -/
theorem carry_sub_one (x : BitVec 64) :
    decide (2 ^ 64 ≤ x.toNat + (~~~(BitVec.ofNat 64 1)).toNat + (true).toNat) = decide (x ≠ 0) := by
  have h1 : (~~~(BitVec.ofNat 64 1)).toNat = 2 ^ 64 - 2 := by decide
  rw [h1]
  have := x.isLt
  by_cases h : x = 0
  · subst h; decide
  · have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    simp only [Bool.toNat_true, h, ne_eq, not_false_eq_true, decide_true, decide_eq_true_eq]
    omega_using [this]

/-- `x16` = table `j`'s address, `x7 = 0`, `x5 = 1` and `x1 = 0`. -/
theorem selSetup_ok (K : TCombCfg) {s : State}
    {j : Nat} {T : Addr} (hx19 : s.gpr .x19 = BitVec.ofNat 64 j) (hT : s.syms K.tsym = T)
    (htb : K.tblBytes < 65536) :
    WP isa (.block K.selSetup) s fun t =>
      t.gpr .x16 = T + BitVec.ofNat 64 (j * K.tblBytes) ∧ t.gpr .x7 = 0 ∧ t.gpr .x5 = 1 ∧
        t.gpr .x1 = 0 ∧ Keeps [.x1, .x5, .x7, .x16, .x17] s t := by
  rw [TCombCfg.selSetup, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (movz0_ok s .x7) fun s₁ ⟨z₀, k₁⟩ sy₁ => ?_
  have h19 : s₁.gpr .x19 = BitVec.ofNat 64 j := by rw [k₁.gpr _ (by decide), hx19]
  have h7 : s₁.gpr .x7 = 0 := z₀
  have e₁ : s₁.syms K.tsym = T := by rw [sy₁, hT]
  have hrest : WP isa (.block ([.adrSym .x16 K.tsym, .movz .x .x17 (BitVec.ofNat 16 K.tblBytes) 0,
      .mul .x .x17 .x19 .x17, .add .x .x16 .x16 .x17, .movz .x .x5 1 0, .movz .x .x1 0 0] : List Instr))
      s₁ fun t =>
      t.gpr .x16 = T + BitVec.ofNat 64 (j * K.tblBytes) ∧ t.gpr .x7 = 0 ∧ t.gpr .x5 = 1 ∧
        t.gpr .x1 = 0 ∧ Keeps [.x1, .x5, .x16, .x17] s₁ t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
      show 16 * 0 < Size.x.bits from by decide, ite_true, RegUpd.gpr_write, BitVec.setWidth_eq,
      ite_false, reduceCtorEq, h19, h7, e₁, Option.some.injEq, exists_eq_left']
    refine ⟨?_, ?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    · congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        Nat.shiftLeft_eq, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Size.bits,
        Nat.mod_eq_of_lt (show K.tblBytes < 2 ^ 16 by omega_using [htb]), Nat.mod_mod]
      rw [← Nat.mul_mod]
    all_goals first | rfl | trivial | skip
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]
  refine WP.mono hrest fun t ⟨e16, e7, e5, e1, kt⟩ => ⟨e16, e7, e5, e1, ?_⟩
  exact (k₁.mono (by sub_regs)).trans (kt.mono (by sub_regs))

/-- The words of `Z`: `R`'s word `i` if the carry is set, else zero. -/
theorem zWords_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hx7 : s.gpr .x7 = 0) (hz : K.E.z + 8 * K.M.n ≤ size) (hz8 : K.E.z % 8 = 0) :
    ∀ k ≤ K.M.n, WP isa (.block ((List.range k).flatMap fun i =>
        const64 .x6 (wordOf K.one i) ++ ([.csel .x .x6 .x6 .x7, st .x6 (K.E.z + 8 * i)] : List Instr))) s fun t =>
      (∀ i < k, word t.mem base (K.E.z + 8 * i) = if s.c then wordOf K.one i else 0) ∧
      t.c = s.c ∧ KeepRegs [.x6] s t ∧ Outside base K.E.z (8 * k) s.mem t.mem
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
      Outside.refl _ _ _ _⟩
  | k + 1, hk => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (zWords_ok K hs hx7 hz hz8 k (by omega_using [hk])) fun s₁ ⟨e₁, c₁, k₁, O₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (const64c_ok s₁ .x6 (wordOf K.one k)) fun s₂ ⟨e₂, k₂, c₂'⟩ => ?_
    have hs₂ := hs₁.of_keeps k₂ (by decide)
    have h7 : s₂.gpr .x7 = 0 := by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hx7]
    have c₂ : s₂.c = s.c := by rw [c₂', c₁]
    rw [← List.singleton_append, WP.block_append_iff]
    have hsel : WP isa (.block [.csel .x .x6 .x6 .x7]) s₂ fun t =>
        t.gpr .x6 = (if s.c then wordOf K.one k else 0) ∧ Keeps [.x6] s₂ t ∧ t.c = s.c := by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec_csel, State.read, e₂, h7, c₂,
        RegUpd.gpr_write_self, BitVec.setWidth_eq, RegUpd.c_write, Option.some.injEq, exists_eq_left']
      refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr),
        rfl, rfl, rfl, rfl⟩, ?_⟩
      · cases s.c <;> simp
      · first | rfl | trivial
    refine WP.mono hsel fun s₃ ⟨e₃, k₃, c₃⟩ => ?_
    have hs₃ := hs₂.of_keeps k₃ (by decide)
    refine WP.mono (st_ok hs₃ (d := K.E.z + 8 * k) (by omega_using [hz, hk]) (by omega_using [hz8]) .x6) fun t et => ?_
    have mt : t.mem = s₃.mem.writeW (off base (K.E.z + 8 * k)) (s₃.gpr .x6) := by rw [et]
    have kt : KeepRegs [] s₃ t := by subst et; exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    have ct : t.c = s₃.c := by rw [et]
    have O₂ : Outside base (K.E.z + 8 * k) 8 s₃.mem t.mem := by
      rw [mt]; exact writeW_outside _ _ _ (by omega_using [hz, hk, hn])
    have hm₃ : s₃.mem = s₁.mem := by rw [k₃.mem, k₂.mem]
    refine ⟨fun i hi => ?_, by rw [ct, c₃], k₁.trans (((Keeps.regs k₂).trans (Keeps.regs k₃)).trans
      (kt.mono fun _ h => absurd h List.not_mem_nil)), ?_⟩
    · rcases Nat.lt_or_ge i k with h | h
      · rw [O₂.word (by omega_using [h]) (by omega_using [hz, hk, hn, h]), hm₃, e₁ i h]
      · obtain rfl : i = k := by omega_using [hi, h]
        rw [mt, word_writeW_self, e₃]

    · refine (O₁.mono (Nat.le_refl _) (by omega_using [])).trans ?_
      rw [← hm₃]
      exact O₂.mono (by omega_using []) (by omega_using [])

/-- The carry after `subs _, x, 1` for `x = a`: set exactly if `1 ≤ a`. -/
theorem selZ_carry (s : State) {a : Nat} (ha : a < 2 ^ 64) (hx2 : s.gpr .x2 = BitVec.ofNat 64 a)
    (hx5 : s.gpr .x5 = 1) :
    WP isa (.block [.subs .x .x4 .x2 .x5]) s fun t => t.c = decide (1 ≤ a) ∧ Keeps [.x4] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.c_addWithCarry,
    hx2, hx5, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, carry_sub_one]
    congr 1
    apply propext
    constructor
    · intro h; by_contra h'; exact h (by rw [show a = 0 by omega_using [h']]; rfl)
    · intro h e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
      simp at this; omega_using [h, this]
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_addWithCarry, hr, ite_false]

end VG.Proof.Weierstrass.AArch64

end

end

/-!
# The comb from tables in memory on AArch64: the selection by vectors

The entry of the magnitude `a` of table `j`, selected in constant time with
AdvSIMD. Two groups of vector registers take the odd and the
even entries: each counts its entries in the two lanes of an index register
and compares them with the magnitude in the lanes of `v19`, a mask of all
ones exactly for entry `a`, under which it inserts the `c` pairs of words
of each entry it loads (`selEntryV_ok`). After every entry (`pairsV_ok`)
the groups hold entry `a`'s pairs in the group of its parity and zeros in
the other, and their `orr` holds entry `a`'s, or zeros if `a = 0`
(`passV_ok`). An entry of `n ≤ 4` pairs takes one pass, and `y` is then set
to `R` if `a = 0`, and both stored; else `x`'s
pairs are selected and stored, then `y`'s, reading the tables, which lie
outside the working space, after the first stores; and an odd
number of words, a multiple of 3, by thirds of three pairs, stored at `E.x`,
which `E.y` continues. `Z` is `R`
unless `a = 0`, as the scalar code sets it (`TCombSelect`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-! ## Single instructions -/

theorem wp_vop {s : State} {op : VOp} {d : VReg} {x : BitVec 128} {rest : List Instr}
    {Q : State → Prop} (h : op.eval s = some (d, x)) (hq : WP isa (.block rest) (s.setV d x) Q) :
    WP isa (.block (.vop op :: rest)) s Q := by
  rw [← List.singleton_append, WP.block_append_iff]
  obtain h₁ : WP isa (.block [.vop op]) s fun t => t = s.setV d x := by
    apply WP.of_runBlock
    simp only [runBlock_cons, exec, h, Option.map_some, runStep_some, runBlock_nil,
      Option.some.injEq, exists_eq_left']
  exact WP.mono h₁ fun t ht => by subst ht; exact hq

theorem wp_ldrq {s : State} {t : VReg} {n : Reg} {off : Nat} {rest : List Instr} {Q : State → Prop}
    (ho : off % 16 = 0 ∧ off < 4096 * 16)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 16)
    (hq : WP isa (.block rest) (s.setV t (s.mem.read (s.gpr n + BitVec.ofNat 64 off) 16)) Q) :
    WP isa (.block (.ldrq t n off :: rest)) s Q := by
  rw [← List.singleton_append, WP.block_append_iff]
  obtain h₁ : WP isa (.block [.ldrq t n off]) s fun u =>
      u = s.setV t (s.mem.read (s.gpr n + BitVec.ofNat 64 off) 16) := by
    apply WP.of_runBlock
    simp only [runBlock_cons, exec, addr, ho, and_self, ite_true, Option.bind_some, State.load, hr,
      Option.map_some, runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  exact WP.mono h₁ fun u hu => by subst hu; exact hq

theorem wp_strq {s : State} {t : VReg} {n : Reg} {off : Nat} {Q : State → Prop}
    (ho : off % 16 = 0 ∧ off < 4096 * 16) (hw : InRegions s.wr (s.gpr n + BitVec.ofNat 64 off) 16)
    (hq : Q { s with mem := s.mem.write (s.gpr n + BitVec.ofNat 64 off) 16 (s.v t) }) :
    WP isa (.block [.strq t n off]) s Q := by
  apply WP.of_runBlock
  simp only [runBlock_cons, exec, addr, ho, and_self, ite_true, Option.bind_some, State.store, hw,
    runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  exact hq

/-- `r = v`, keeping the vector registers. -/
theorem const64v_ok (s : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block (const64 r v)) s fun t => t.gpr r = v ∧ Keeps [r] s t ∧ t.v = s.v := by
  refine WP.mono (VG.Proof.Mont.AArch64.const64_run s r v) fun t e => ?_
  subst e
  refine ⟨RegUpd.gpr_write_self _ _ _ _, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [List.mem_singleton] at hq
  exact RegUpd.gpr_write_of_ne _ _ _ hq

/-! ## What the vector code keeps -/

/-- The registers but `gs`, the vector registers but `ws`, the memory and the
regions. -/
structure VKeep (gs : List Reg) (ws : List VReg) (s t : State) : Prop where
  gpr : ∀ r, r ∉ gs → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  v : ∀ r, r ∉ ws → t.v r = s.v r

theorem VKeep.refl (gs : List Reg) (ws : List VReg) (s : State) : VKeep gs ws s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem VKeep.trans {gs : List Reg} {ws : List VReg} {s t u : State} (h₁ : VKeep gs ws s t)
    (h₂ : VKeep gs ws t u) : VKeep gs ws s u :=
  ⟨fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr), h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd,
    h₂.wr.trans h₁.wr, h₂.sp.trans h₁.sp, fun r hr => (h₂.v r hr).trans (h₁.v r hr)⟩

theorem VKeep.mono {gs gs' : List Reg} {ws ws' : List VReg} {s t : State} (h : VKeep gs ws s t)
    (hg : ∀ r ∈ gs, r ∈ gs') (hw : ∀ r ∈ ws, r ∈ ws') : VKeep gs' ws' s t :=
  ⟨fun r hr => h.gpr r fun hm => hr (hg r hm), h.mem, h.rd, h.wr, h.sp,
    fun r hr => h.v r fun hm => hr (hw r hm)⟩

theorem VKeep.setV (s : State) (d : VReg) (x : BitVec 128) : VKeep [] [d] s (s.setV d x) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ hr =>
    RegUpd.v_setV_of_ne (s := s) x (by simpa only [List.mem_singleton] using hr)⟩

theorem VKeep.keeps {gs : List Reg} {ws : List VReg} {s t : State} (h : VKeep gs ws s t) :
    Keeps gs s t :=
  ⟨h.gpr, h.mem, h.rd, h.wr, h.sp⟩

/-! ## Lanes -/

/-- A word in both lanes. -/
abbrev dup2 (x : BitVec 64) : BitVec 128 := ofVDwords x x

theorem map2_dup2 (f : (w : Nat) → BitVec w → BitVec w → BitVec w) (x y : BitVec 64) :
    VArr.d2.map2 f (dup2 x) (dup2 y) = dup2 (f 64 x y) := by
  simp only [VArr.map2, vdword_ofVDwords_0, vdword_ofVDwords_1]

theorem dup2_zero : dup2 0 = 0 := by decide

theorem cmeq_dup2 (x y : BitVec 64) :
    VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (dup2 x) (dup2 y) =
      if x = y then BitVec.allOnes 128 else 0 := by
  rw [map2_dup2]
  by_cases h : x = y
  · simp only [h, ite_true]; decide
  · simp only [h, ite_false]; decide

theorem bit_mask (d n : BitVec 128) (c : Prop) [Decidable c] :
    VSelOp.bit.eval d n (if c then BitVec.allOnes 128 else 0) = if c then n else d := by
  by_cases hc : c
  · simp only [hc, ite_true, VSelOp.eval, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self,
      BitVec.zero_xor]
  · simp [hc, VSelOp.eval]

theorem ofNat_eq_iff {a m : Nat} (ha : a < 2 ^ 64) (hm : m < 2 ^ 64) :
    (BitVec.ofNat 64 m = BitVec.ofNat 64 a) ↔ a = m := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hm] at this
    exact this.symm
  · intro h; rw [h]

theorem vdword_zero {e : Nat} : vdword 0 e = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp [vdword]

theorem ofVDwords_vdword (x : BitVec 128) : ofVDwords (vdword x 0) (vdword x 1) = x :=
  vec64_ext (vdword_ofVDwords_0 _ _) (vdword_ofVDwords_1 _ _)

/-! ## The groups -/

/-- The vector registers a group writes. -/
def _root_.VG.Impl.Weierstrass.AArch64.SelGroup.wr (G : SelGroup) : List VReg := G.idx :: G.mask :: (G.acc ++ G.ld)

/-- A group's registers apart. -/
structure GOk (G : SelGroup) (c : Nat) : Prop where
  acc : ∀ i < c, ∀ i' < c, i ≠ i' → G.acc.getD i .v0 ≠ G.acc.getD i' .v0
  ld : ∀ i < c, ∀ i' < c, i ≠ i' → G.ld.getD i .v20 ≠ G.ld.getD i' .v20
  acc_ld : ∀ i < c, ∀ i' < c, G.acc.getD i .v0 ≠ G.ld.getD i' .v20
  acc_o : ∀ i < c, G.acc.getD i .v0 ∉ [G.idx, G.mask, .v18, .v19, .v28]
  ld_o : ∀ i < c, G.ld.getD i .v20 ∉ [G.idx, G.mask, .v18, .v19, .v28]
  idx : G.idx ∉ [G.mask, .v18, .v19, .v28]
  mask : G.mask ∉ [.v18, .v19, .v28]
  acc_wr : ∀ i < c, G.acc.getD i .v0 ∈ G.wr
  ld_wr : ∀ i < c, G.ld.getD i .v20 ∈ G.wr

theorem selA_ok {c : Nat} (hc : c ≤ 4) : GOk (selA c) c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert c <;> decide

theorem selB_ok {c : Nat} (hc : c ≤ 4) : GOk (selB c) c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert c <;> decide

/-! The two groups apart, and from the registers around them. -/

theorem selB_acc_A : ∀ c ≤ 4, ∀ i < c, (selB c).acc.getD i .v0 ∉ (selA c).wr := by decide
theorem selB_idx_A : ∀ c ≤ 4, (selB c).idx ∉ (selA c).wr := by decide
theorem selA_acc_B : ∀ c ≤ 4, ∀ i < c, (selA c).acc.getD i .v0 ∉ (selB c).wr := by decide
theorem selA_idx_B : ∀ c ≤ 4, (selA c).idx ∉ (selB c).wr := by decide
theorem v18_AB : ∀ c ≤ 4, VReg.v18 ∉ (selA c).wr ++ (selB c).wr := by decide
theorem v19_AB : ∀ c ≤ 4, VReg.v19 ∉ (selA c).wr ++ (selB c).wr := by decide
theorem v28_AB : ∀ c ≤ 4, VReg.v28 ∉ (selA c).wr ++ (selB c).wr := by decide
theorem selA_B : ∀ c ≤ 4, ∀ i < c, ∀ i' < c, (selA c).acc.getD i .v0 ≠ (selB c).acc.getD i' .v0 := by
  decide
theorem selA_o : ∀ c ≤ 4, ∀ i < c,
    (selA c).acc.getD i .v0 ∉ [VReg.v16, .v17, .v18, .v19, .v20, .v28, .v30] := by decide
theorem selA_mem : ∀ c ≤ 4, ∀ i < c, (selA c).acc.getD i .v0 ∈ (selA c).acc := by decide
theorem selB_mem : ∀ c ≤ 4, ∀ i < c, (selB c).acc.getD i .v0 ∈ (selB c).acc := by decide

theorem not_mem_map_range {f : Nat → VReg} {k : Nat} {r : VReg} (h : ∀ i < k, f i ≠ r) :
    r ∉ (List.range k).map f := fun hm => by
  obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
  exact h i (List.mem_range.mp hi) e

theorem map_range_sub {f : Nat → VReg} {k : Nat} {ws : List VReg} (h : ∀ i < k, f i ∈ ws) :
    ∀ r ∈ (List.range k).map f, r ∈ ws := fun r hm => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact h i (List.mem_range.mp hi)

/-- Pair `i` from byte `o` of entry `m` of the table at `tb` (`x16`), of `n`
words a coordinate. -/
abbrev ldE (n o : Nat) (s : State) (m i : Nat) (tb : Reg := .x16) : BitVec 128 :=
  s.mem.read (s.gpr tb + BitVec.ofNat 64 (16 * n * (m - 1) + o + 16 * i)) 16

/-- The loads of `k` pairs at `o + 16 i`. -/
theorem ldsV_ok (n : Nat) {tb : Reg} {G : SelGroup} (hG : GOk G n) {s : State} {o : Nat}
    (ho : o + 16 * n ≤ 65536) (ho16 : o % 16 = 0)
    (hr : ∀ i < n, InRegions (s.rd ++ s.wr) (s.gpr tb + BitVec.ofNat 64 (o + 16 * i)) 16) :
    ∀ k ≤ n, WP isa (.block ((List.range k).map fun i => Instr.ldrq (G.ld.getD i .v20) tb (o + 16 * i)))
      s fun t =>
      (∀ i < k, t.v (G.ld.getD i .v20) = s.mem.read (s.gpr tb + BitVec.ofNat 64 (o + 16 * i)) 16) ∧
      VKeep [] ((List.range k).map fun i => G.ld.getD i .v20) s t
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), VKeep.refl _ _ _⟩
  | k + 1, hk => by
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [WP.block_append_iff]
    refine WP.mono (ldsV_ok n hG ho ho16 hr k (by omega_using [hk])) fun s₁ ⟨v₁, k₁⟩ => ?_
    refine wp_ldrq (by omega_using [ho, ho16, hk]) (by rw [k₁.rd, k₁.wr, k₁.gpr _ List.not_mem_nil]; exact hr k (by omega_using [hk]))
      (WP.block_nil ⟨fun i hi => ?_, (k₁.mono (fun _ h => h) fun _ h => List.mem_append_left _ h).trans
        ((VKeep.setV _ _ _).mono (fun _ h => h) fun _ h => List.mem_append_right _ h)⟩)
    rcases Nat.lt_or_ge i k with h | h
    · rw [RegUpd.v_setV_of_ne _ _ (hG.ld i (by omega_using [hk, h]) k (by omega_using [hk]) (by omega_using [h])), v₁ i h]
    · obtain rfl : i = k := by omega_using [hi, h]
      rw [RegUpd.v_setV_self, k₁.mem, k₁.gpr _ List.not_mem_nil]

/-- `BIT` of `k` pairs into the accumulators, under the mask. -/
theorem bselsV_ok (n : Nat) {G : SelGroup} (hG : GOk G n) {s : State} :
    ∀ k ≤ n, WP isa (.block ((List.range k).map fun i =>
        Instr.vop (.bsel .bit (G.acc.getD i .v0) (G.ld.getD i .v20) G.mask))) s fun t =>
      (∀ i < k, t.v (G.acc.getD i .v0) =
        VSelOp.bit.eval (s.v (G.acc.getD i .v0)) (s.v (G.ld.getD i .v20)) (s.v G.mask)) ∧
      VKeep [] ((List.range k).map fun i => G.acc.getD i .v0) s t
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), VKeep.refl _ _ _⟩
  | k + 1, hk => by
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [WP.block_append_iff]
    refine WP.mono (bselsV_ok n hG k (by omega_using [hk])) fun s₁ ⟨v₁, k₁⟩ => ?_
    obtain e1 : s₁.v (G.acc.getD k .v0) = s.v (G.acc.getD k .v0) :=
      k₁.v _ (not_mem_map_range fun i hi => hG.acc i (by omega_using [hk, hi]) k (by omega_using [hk]) (by omega_using [hi]))
    obtain e2 : s₁.v (G.ld.getD k .v20) = s.v (G.ld.getD k .v20) :=
      k₁.v _ (not_mem_map_range fun i hi => hG.acc_ld i (by omega_using [hk, hi]) k (by omega_using [hk]))
    obtain e3 : s₁.v G.mask = s.v G.mask :=
      k₁.v _ (not_mem_map_range fun i hi e => hG.acc_o i (by omega_using [hk, hi]) (by rw [e]; simp))
    refine wp_vop (d := G.acc.getD k .v0) (x := VSelOp.bit.eval (s.v (G.acc.getD k .v0)) (s.v (G.ld.getD k .v20)) (s.v G.mask))
      (by simp only [VOp.eval, e1, e2, e3]) (WP.block_nil ⟨fun i hi => ?_,
        (k₁.mono (fun _ h => h) fun _ h => List.mem_append_left _ h).trans
        ((VKeep.setV _ _ _).mono (fun _ h => h) fun _ h => List.mem_append_right _ h)⟩)
    rcases Nat.lt_or_ge i k with h | h
    · rw [RegUpd.v_setV_of_ne _ _ (hG.acc i (by omega_using [hk, h]) k (by omega_using [hk]) (by omega_using [h])), v₁ i h]
    · obtain rfl : i = k := by omega_using [hi, h]
      rw [RegUpd.v_setV_self]

/-- Entry `m` into a group: its index `m`, and each accumulator entry `m`'s
pair if `m` is the magnitude `a` in `v19`, else what it held. -/
theorem selEntryV_ok (K : TCombCfg) {tb : Reg} {o c : Nat} {G : SelGroup} (hG : GOk G c) {s : State}
    {a m : Nat} {c0 : BitVec 64} (ha : a < 2 ^ 64) (hm : m < 2 ^ 64) (hidx : s.v G.idx = dup2 c0)
    (hc0 : c0 + 2 = BitVec.ofNat 64 m) (h18 : s.v .v18 = dup2 2)
    (h19 : s.v .v19 = dup2 (BitVec.ofNat 64 a)) (ho : 16 * K.M.n * (m - 1) + o + 16 * c ≤ 65536)
    (ho16 : o % 16 = 0)
    (hr : ∀ i < c, InRegions (s.rd ++ s.wr)
      (s.gpr tb + BitVec.ofNat 64 (16 * K.M.n * (m - 1) + o + 16 * i)) 16) :
    WP isa (.block (K.selEntry o c G m tb)) s fun t =>
      t.v G.idx = dup2 (BitVec.ofNat 64 m) ∧
      (∀ i < c, t.v (G.acc.getD i .v0) =
        if a = m then ldE K.M.n o s m i tb else s.v (G.acc.getD i .v0)) ∧
      VKeep [] G.wr s t := by
  obtain hi19 : VReg.v19 ≠ G.idx := fun e => hG.idx (by rw [← e]; simp)
  obtain hmi : G.mask ≠ G.idx := fun e => hG.idx (by rw [e]; simp)
  rw [TCombCfg.selEntry]
  simp only [List.cons_append, List.nil_append]
  refine wp_vop (d := G.idx) (x := dup2 (BitVec.ofNat 64 m)) (by simp only [reduceVOpEval, hidx, h18, map2_dup2, hc0]) ?_
  refine wp_vop (d := G.mask) (x := if a = m then BitVec.allOnes 128 else 0)
    (by simp only [reduceVOpEval, RegUpd.v_setV_self, RegUpd.v_setV_of_ne _ _ hi19, h19, cmeq_dup2,
      ofNat_eq_iff ha hm]) ?_
  rw [WP.block_append_iff]
  refine WP.mono (ldsV_ok c hG (o := 16 * K.M.n * (m - 1) + o)
    (s := (s.setV G.idx (dup2 (BitVec.ofNat 64 m))).setV G.mask (if a = m then BitVec.allOnes 128 else 0))
    (by omega_using [ho])
    (by rw [Nat.add_mod, Nat.mul_assoc, Nat.mul_mod_right, ho16]) (fun i hi => hr i hi) c (Nat.le_refl _))
    fun s₃ ⟨l₃, k₃⟩ => ?_
  refine WP.mono (bselsV_ok c hG (s := s₃) c (Nat.le_refl _)) fun t ⟨b₄, k₄⟩ => ?_
  obtain nld : ∀ r, (∀ i < c, G.ld.getD i .v20 ≠ r) →
      r ∉ (List.range c).map fun i => G.ld.getD i .v20 := fun _ h => not_mem_map_range h
  obtain nacc : ∀ r, (∀ i < c, G.acc.getD i .v0 ≠ r) →
      r ∉ (List.range c).map fun i => G.acc.getD i .v0 := fun _ h => not_mem_map_range h
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · rw [k₄.v _ (nacc _ fun i hi e => hG.acc_o i hi (by rw [e]; simp)),
      k₃.v _ (nld _ fun i hi e => hG.ld_o i hi (by rw [e]; simp)),
      RegUpd.v_setV_of_ne _ _ (Ne.symm hmi), RegUpd.v_setV_self]
  · have hm₃ : s₃.v G.mask = if a = m then BitVec.allOnes 128 else 0 := by
      rw [k₃.v _ (nld _ fun i hi e => hG.ld_o i hi (by rw [e]; simp)), RegUpd.v_setV_self]
    obtain hacc : s₃.v (G.acc.getD i .v0) = s.v (G.acc.getD i .v0) := by
      rw [k₃.v _ (nld _ fun i' hi' e => hG.acc_ld i hi i' hi' e.symm),
        RegUpd.v_setV_of_ne _ _ fun e => hG.acc_o i hi (by rw [e]; simp),
        RegUpd.v_setV_of_ne _ _ fun e => hG.acc_o i hi (by rw [e]; simp)]
    rw [b₄ i hi, hacc, l₃ i hi, hm₃, bit_mask]
    rfl
  · have hw : ∀ i < c, G.ld.getD i .v20 ∈ G.wr := hG.ld_wr
    exact ((((VKeep.setV _ _ _).mono (fun _ h => h) fun _ h => by
        simp only [List.mem_singleton] at h; simp [SelGroup.wr, h]).trans
      ((VKeep.setV _ _ _).mono (fun _ h => h) fun _ h => by
        simp only [List.mem_singleton] at h; simp [SelGroup.wr, h])).trans
      (k₃.mono (fun _ h => h) (map_range_sub hG.ld_wr))).trans
      (k₄.mono (fun _ h => h) (map_range_sub hG.acc_wr))

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (x y : α) : (if c then x else y) = x := by
  simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (x y : α) : (if c then x else y) = y := by
  simp [h]

/-- `16 n (2 (q + 1))` split. -/
theorem mul_two_succ (N q : Nat) : N * (2 * (q + 1)) = N * (2 * q) + N + N := by
  rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega_using [], Nat.mul_succ, Nat.mul_succ]

/-- The registers `rs` cleared. -/
theorem movisV_ok (s : State) : ∀ rs : List VReg,
    WP isa (.block (rs.map fun v => Instr.vop (.movi0 v))) s fun t =>
      (∀ r ∈ rs, t.v r = 0) ∧ VKeep [] rs s t
  | [] => WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil, VKeep.refl _ _ _⟩
  | r :: rs => by
    rw [List.map_cons]
    refine wp_vop (d := r) (x := 0) (by simp only [reduceVOpEval]) ?_
    refine WP.mono (movisV_ok (s.setV r 0) rs) fun t ⟨z, k⟩ => ⟨fun q hq => ?_, ?_⟩
    · by_cases h : q ∈ rs
      · exact z q h
      · rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rw [k.v _ h, RegUpd.v_setV_self]
        · exact absurd hq h
    · exact ((VKeep.setV _ _ _).mono (fun _ h => h) fun _ h => by
        simp only [List.mem_singleton] at h; simp [h]).trans
        (k.mono (fun _ h => h) fun _ h => List.mem_cons_of_mem _ h)

/-- The groups combined: `A |= B`. -/
theorem orrsV_ok (n : Nat) (hn : n ≤ 4) {s : State} : ∀ k ≤ n,
    WP isa (.block ((List.range k).map fun i => Instr.vop (.logic .orr ((selA n).acc.getD i .v0)
      ((selA n).acc.getD i .v0) ((selB n).acc.getD i .v0)))) s fun t =>
      (∀ i < k, t.v ((selA n).acc.getD i .v0) =
        s.v ((selA n).acc.getD i .v0) ||| s.v ((selB n).acc.getD i .v0)) ∧
      VKeep [] ((List.range k).map fun i => (selA n).acc.getD i .v0) s t
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), VKeep.refl _ _ _⟩
  | k + 1, hk => by
    obtain hA := selA_ok hn
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [WP.block_append_iff]
    refine WP.mono (orrsV_ok n hn k (by omega_using [hk])) fun s₁ ⟨v₁, k₁⟩ => ?_
    obtain e1 : s₁.v ((selA n).acc.getD k .v0) = s.v ((selA n).acc.getD k .v0) :=
      k₁.v _ (not_mem_map_range fun i hi => hA.acc i (by omega_using [hk, hi]) k (by omega_using [hk]) (by omega_using [hi]))
    obtain e2 : s₁.v ((selB n).acc.getD k .v0) = s.v ((selB n).acc.getD k .v0) :=
      k₁.v _ (not_mem_map_range fun i hi => selA_B n hn i (by omega_using [hk, hi]) k (by omega_using [hk]))
    refine wp_vop (d := (selA n).acc.getD k .v0)
      (x := s.v ((selA n).acc.getD k .v0) ||| s.v ((selB n).acc.getD k .v0))
      (by simp only [reduceVOpEval, e1, e2]) (WP.block_nil ⟨fun i hi => ?_,
        (k₁.mono (fun _ h => h) fun _ h => List.mem_append_left _ h).trans
        ((VKeep.setV _ _ _).mono (fun _ h => h) fun _ h => List.mem_append_right _ h)⟩)
    rcases Nat.lt_or_ge i k with h | h
    · rw [RegUpd.v_setV_of_ne _ _ (hA.acc i (by omega_using [hk, h]) k (by omega_using [hk]) (by omega_using [h])), v₁ i h]
    · obtain rfl : i = k := by omega_using [hi, h]
      rw [RegUpd.v_setV_self]

/-- Stores of `k` vector registers `f i` at `o + 16 i` of the working space. -/
theorem qstoresV_ok {size : Nat} (f : Nat → VReg) {s : State} {base : Addr} {o : Nat}
    (hs : Scr s base size) (ho16 : o % 16 = 0) : ∀ k, o + 16 * k ≤ size →
    WP isa (.block ((List.range k).map fun i => Instr.strq (f i) .x0 (o + 16 * i))) s fun t =>
      (∀ j < 2 * k, word t.mem base (o + 8 * j) = vdword (s.v (f (j / 2))) (j % 2)) ∧
      KeepRegs [] s t ∧ t.v = s.v ∧ Outside base o (16 * k) s.mem t.mem
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl,
      Outside.refl _ _ _ _⟩
  | k + 1, hk => by
    have hn := hs.nowrap
    have he := hs.enc
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [WP.block_append_iff]
    refine WP.mono (qstoresV_ok f hs ho16 k (by omega_using [hk])) fun s₁ ⟨w₁, k₁, v₁, O₁⟩ => ?_
    obtain hx0 : s₁.gpr .x0 = base := by rw [k₁.gpr _ List.not_mem_nil, hs.x0]
    refine wp_strq (by omega_using [ho16, hk, he]) (by rw [hx0, k₁.wr]; exact ⟨_, hs.wr, hs.contains (by omega_using [hk]) (by decide)⟩) ?_
    rw [hx0, v₁, ← ofVDwords_vdword (s.v (f k)), write16_dwords, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    obtain Oa := writeW_outside s₁.mem base (d := o + 16 * k) (vdword (s.v (f k)) 0) (by omega_using [hk, he])
    obtain Ob := writeW_outside (s₁.mem.writeW (off base (o + 16 * k)) (vdword (s.v (f k)) 0)) base
      (d := o + 16 * k + 8) (vdword (s.v (f k)) 1) (by omega_using [hk, he])
    refine ⟨fun j hj => ?_, k₁.trans ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    · rcases Nat.lt_or_ge j (2 * k) with h | h
      · rw [Ob.word (by omega_using [h]) (by omega_using [hk, he, h]), Oa.word (by omega_using [h]) (by omega_using [hk, he, h]), w₁ j h]
      · rcases Nat.lt_or_ge j (2 * k + 1) with h' | h'
        · obtain rfl : j = 2 * k := by omega_using [h, h']
          rw [Ob.word (by omega_using []) (by omega_using [hk, he]), show o + 8 * (2 * k) = o + 16 * k by omega_using [], word_writeW_self,
            show 2 * k / 2 = k by omega_using [], show 2 * k % 2 = 0 by omega_using []]
        · obtain rfl : j = 2 * k + 1 := by omega_using [hj, h']
          rw [show o + 8 * (2 * k + 1) = o + 16 * k + 8 by omega_using [], word_writeW_self,
            show (2 * k + 1) / 2 = k by omega_using [], show (2 * k + 1) % 2 = 1 by omega_using []]
    · exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans
        ((Oa.mono (by omega_using []) (by omega_using [])).trans (Ob.mono (by omega_using []) (by omega_using [])))

/-- The groups' values combined: entry `a`'s pair if `a ≥ 1`, else zero. -/
theorem orr_par {a H : Nat} (ha : a ≤ H) (L : BitVec 128) :
    ((if 1 ≤ a ∧ a ≤ H ∧ a % 2 = 1 then L else 0) ||| (if 1 ≤ a ∧ a ≤ H ∧ a % 2 = 0 then L else 0)) =
      if 1 ≤ a then L else 0 := by
  by_cases h : 1 ≤ a <;> by_cases hp : a % 2 = 1
  · simp (disch := omega_using [ha, hp]) only [ite_t, ite_f]; simp
  · simp (disch := omega_using [hp, ha, h]) only [ite_t, ite_f]; simp
  · simp (disch := omega_using [h, hp]) only [ite_f]; simp
  · simp (disch := omega_using [hp, h]) only [ite_f]; simp

/-- A word of a loaded pair. -/
theorem vdword_ldE {tb : Reg} (n o : Nat) (s : State) (a i : Nat) {e : Nat} (he : e < 2) :
    vdword (ldE n o s a i tb) e = word s.mem (s.gpr tb) (16 * n * (a - 1) + o + 16 * i + 8 * e) := by
  rw [ldE, vdword_read16 _ _ he, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- Words given word by word. -/
theorem wordsVal_of_words₂ {m m' : Mem} {b b' : Addr} : ∀ (o o' k : Nat),
    (∀ j < k, word m b (o + 8 * j) = word m' b' (o' + 8 * j)) → wordsVal m b o k = wordsVal m' b' o' k
  | _, _, 0, _ => rfl
  | o, o', k + 1, h => by
    obtain h0 := h 0 (by omega_using [])
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [wordsVal, wordsVal, h0, wordsVal_of_words₂ (o + 8) (o' + 8) k fun j hj => by
      have := h (j + 1) (by omega_using [hj])
      rwa [show o + 8 * (j + 1) = o + 8 + 8 * j by omega_using [],
        show o' + 8 * (j + 1) = o' + 8 + 8 * j by omega_using []] at this]

/-- The pairs of entries `1 … 2q`: the odd ones into `A`, the even ones into
`B`, `c` pairs from byte `o` each. -/
theorem pairsV_ok (K : TCombCfg) {tb : Reg} {o c : Nat} (hc : c ≤ 4) (hoc : o + 16 * c ≤ 16 * K.M.n)
    (ho16 : o % 16 = 0) {a : Nat} (ha : a < 2 ^ 64) {s : State}
    (h18 : s.v .v18 = dup2 2) (h19 : s.v .v19 = dup2 (BitVec.ofNat 64 a))
    {c0 : BitVec 64} (h17 : s.v .v17 = dup2 c0) (hc0 : c0 + 2 = BitVec.ofNat 64 1)
    (h30 : s.v .v30 = dup2 (BitVec.ofNat 64 0))
    (hA : ∀ i < c, s.v ((selA c).acc.getD i .v0) = 0)
    (hB : ∀ i < c, s.v ((selB c).acc.getD i .v0) = 0) :
    ∀ q, 2 * q < 2 ^ 64 → 16 * K.M.n * (2 * q) ≤ 65536 →
      (∀ e < 2 * q, ∀ i < c, InRegions (s.rd ++ s.wr)
        (s.gpr tb + BitVec.ofNat 64 (16 * K.M.n * e + o + 16 * i)) 16) →
      WP isa (.block ((List.range q).flatMap fun m =>
        K.selEntry o c (selA c) (2 * m + 1) tb ++ K.selEntry o c (selB c) (2 * m + 2) tb)) s fun t =>
        t.v .v18 = dup2 2 ∧ t.v .v19 = dup2 (BitVec.ofNat 64 a) ∧
        (∃ c', t.v .v17 = dup2 c' ∧ c' + 2 = BitVec.ofNat 64 (2 * q + 1)) ∧
        t.v .v30 = dup2 (BitVec.ofNat 64 (2 * q)) ∧
        (∀ i < c, t.v ((selA c).acc.getD i .v0) =
          if 1 ≤ a ∧ a ≤ 2 * q ∧ a % 2 = 1 then ldE K.M.n o s a i tb else 0) ∧
        (∀ i < c, t.v ((selB c).acc.getD i .v0) =
          if 1 ≤ a ∧ a ≤ 2 * q ∧ a % 2 = 0 then ldE K.M.n o s a i tb else 0) ∧
        VKeep [] ((selA c).wr ++ (selB c).wr) s t
  | 0, _, _, _ => WP.block_nil ⟨h18, h19, ⟨c0, h17, hc0⟩, h30,
      fun i hi => by rw [hA i hi]; simp (disch := omega_using []) only [ite_f],
      fun i hi => by rw [hB i hi]; simp (disch := omega_using []) only [ite_f],
      VKeep.refl _ _ _⟩
  | q + 1, hq, ho, hr => by
    obtain hA' := selA_ok hc
    obtain hB' := selB_ok hc
    obtain ho' := mul_two_succ (16 * K.M.n) q
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (pairsV_ok K hc hoc ho16 ha h18 h19 h17 hc0 h30 hA hB q (by omega_using [hq]) (by omega_using [ho, ho'])
      fun e he i hi => hr e (by omega_using [he]) i hi) fun s₁ ⟨a18, a19, ⟨c₁, a17, ac₁⟩, a30, vA, vB, k₁⟩ => ?_
    obtain n18 := v18_AB _ hc
    obtain n19 := v19_AB _ hc
    rw [WP.block_append_iff]
    refine WP.mono (selEntryV_ok K hA' (s := s₁) (m := 2 * q + 1) ha (by omega_using [hq]) a17 ac₁ a18 a19
      (by rw [show 2 * q + 1 - 1 = 2 * q by omega_using []]; omega_using [hoc, ho, ho']) ho16 fun i hi => by
        rw [k₁.rd, k₁.wr, k₁.gpr _ List.not_mem_nil, show 2 * q + 1 - 1 = 2 * q by omega_using []]
        exact hr (2 * q) (by omega_using []) i hi) fun s₂ ⟨i₂, v₂, k₂⟩ => ?_
    obtain b18 : s₂.v .v18 = dup2 2 := by
      rw [k₂.v _ fun h => n18 (List.mem_append_left _ h), a18]
    obtain b19 : s₂.v .v19 = dup2 (BitVec.ofNat 64 a) := by
      rw [k₂.v _ fun h => n19 (List.mem_append_left _ h), a19]
    refine WP.mono (selEntryV_ok K hB' (s := s₂) (m := 2 * q + 2) (c0 := BitVec.ofNat 64 (2 * q)) ha
      (by omega_using [hq]) (by rw [k₂.v _ (selB_idx_A _ hc)]; exact a30)
      (by rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, BitVec.ofNat_add_ofNat]) b18 b19
      (by rw [show 2 * q + 2 - 1 = 2 * q + 1 by omega_using [], Nat.mul_succ]; omega_using [hoc, ho, ho']) ho16 fun i hi => by
        rw [k₂.rd, k₂.wr, k₂.gpr _ List.not_mem_nil, k₁.rd, k₁.wr, k₁.gpr _ List.not_mem_nil,
          show 2 * q + 2 - 1 = 2 * q + 1 by omega_using []]
        exact hr (2 * q + 1) (by omega_using []) i hi) fun t ⟨i₃, v₃, k₃⟩ => ?_
    obtain hld : ∀ m i, ldE K.M.n o s₂ m i tb = ldE K.M.n o s m i tb ∧ ldE K.M.n o s₁ m i tb = ldE K.M.n o s m i tb :=
      fun m i => by
        refine ⟨?_, ?_⟩ <;>
          simp only [ldE, k₂.mem, k₂.gpr _ List.not_mem_nil, k₁.mem, k₁.gpr _ List.not_mem_nil]
    refine ⟨?_, ?_, ⟨BitVec.ofNat 64 (2 * q + 1), ?_, ?_⟩, ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [k₃.v _ fun h => n18 (List.mem_append_right _ h), b18]
    · rw [k₃.v _ fun h => n19 (List.mem_append_right _ h), b19]
    · exact (k₃.v _ (selA_idx_B _ hc)).trans i₂
    · rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, BitVec.ofNat_add_ofNat,
        show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega_using []]
    · rw [show 2 * (q + 1) = 2 * q + 2 by omega_using []]; exact i₃
    · rw [k₃.v _ (selA_acc_B _ hc i hi), v₂ i hi, vA i hi, (hld _ _).2]
      by_cases h : a = 2 * q + 1
      · subst h; simp (disch := omega_using []) only [ite_t, ↓reduceIte]
      · rw [ite_f h]
        by_cases h' : 1 ≤ a ∧ a ≤ 2 * q ∧ a % 2 = 1
        · simp (disch := omega_using [h']) only [ite_t]
        · simp (disch := omega_using [h', h]) only [ite_f]
    · rw [v₃ i hi, k₂.v _ (selB_acc_A _ hc i hi), vB i hi, (hld _ _).1]
      by_cases h : a = 2 * q + 2
      · subst h; simp (disch := omega_using []) only [ite_t, ↓reduceIte]
      · rw [ite_f h]
        by_cases h' : 1 ≤ a ∧ a ≤ 2 * q ∧ a % 2 = 0
        · simp (disch := omega_using [h']) only [ite_t]
        · simp (disch := omega_using [h', h]) only [ite_f]
    · exact (k₁.trans (k₂.mono (fun _ h => h) fun _ h => List.mem_append_left _ h)).trans
        (k₃.mono (fun _ h => h) fun _ h => List.mem_append_right _ h)

theorem VKeep.setV' {ws : List VReg} (s : State) {d : VReg} (x : BitVec 128) (h : d ∈ ws) :
    VKeep [] ws s (s.setV d x) :=
  (VKeep.setV s d x).mono (fun _ h => h) fun _ h' => by
    rw [List.mem_singleton] at h'; rw [h']; exact h

/-- The broadcasts: the magnitude in both lanes of `v19`, `x5` in both of
`v28` and `2 x5` in both of `v18`. -/
theorem bcastV_ok (s : State) :
    WP isa (.block selBcast) s fun t =>
      t.v .v19 = dup2 (s.gpr .x2) ∧ t.v .v28 = dup2 (s.gpr .x5) ∧
      t.v .v18 = dup2 (s.gpr .x5 + s.gpr .x5) ∧ VKeep [] [.v18, .v19, .v28] s t := by
  apply WP.of_runBlock
  simp only [selBcast, runBlock_cons, runStep_some, runBlock_nil, exec, reduceVOpEval, Option.map_some,
    RegUpd.v_setV, RegUpd.gpr_setV, reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left']
  rw [map2_dup2]
  refine ⟨trivial, trivial, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.v_setV, hr.1, hr.2.1, hr.2.2, ↓reduceIte]

theorem regs_not_acc : ∀ c ≤ 4, ∀ r ∈ [VReg.v16, .v17, .v18, .v19, .v20, .v28, .v30],
    r ∉ (selA c).acc ++ (selB c).acc := by decide

/-- A pass: `A`'s `c` accumulators hold entry `a`'s pairs from byte `o` if
`1 ≤ a ≤ H`, else zeros. -/
theorem passV_ok (K : TCombCfg) {tb : Reg} {o c : Nat} (hc : c ≤ 4) (hoc : o + 16 * c ≤ 16 * K.M.n)
    (ho16 : o % 16 = 0) {a : Nat} (ha : a ≤ K.H) (hH2 : K.H % 2 = 0) (hH : 16 * K.M.n * K.H ≤ 65536)
    (hHlt : K.H < 2 ^ 64) {s : State}
    (h18 : s.v .v18 = dup2 2) (h19 : s.v .v19 = dup2 (BitVec.ofNat 64 a)) (h28 : s.v .v28 = dup2 1)
    (hr : ∀ e < K.H, ∀ i < c, InRegions (s.rd ++ s.wr)
      (s.gpr tb + BitVec.ofNat 64 (16 * K.M.n * e + o + 16 * i)) 16) :
    WP isa (.block (K.selPass o c tb)) s fun t =>
      (∀ i < c, t.v ((selA c).acc.getD i .v0) = if 1 ≤ a then ldE K.M.n o s a i tb else 0) ∧
      t.v .v18 = s.v .v18 ∧ t.v .v19 = s.v .v19 ∧ t.v .v28 = s.v .v28 ∧
      VKeep [] ((selA c).wr ++ (selB c).wr) s t := by
  obtain hA := selA_ok hc
  obtain ha64 : a < 2 ^ 64 := by omega_using [ha, hHlt]
  obtain h2H : 2 * (K.H / 2) = K.H := by omega_using [hH2]
  obtain nAB := regs_not_acc _ hc
  rw [TCombCfg.selPass]
  iterate 3 rw [WP.block_append_iff]
  refine wp_vop (d := .v17) (x := 0) (by simp only [reduceVOpEval, selA]) ?_
  refine wp_vop (d := .v17) (x := dup2 (0 - 1))
    (by simp only [reduceVOpEval, selA, RegUpd.v_setV_self,
      RegUpd.v_setV_of_ne _ _ (show VReg.v28 ≠ .v17 by decide), h28]
        rw [← dup2_zero, map2_dup2]) ?_
  refine wp_vop (d := .v30) (x := 0) (by simp only [reduceVOpEval, selB]) (WP.block_nil ?_)
  obtain k₁ : VKeep [] ((selA c).wr ++ (selB c).wr) s
      (((s.setV .v17 0).setV .v17 (dup2 (0 - 1))).setV .v30 0) :=
    ((VKeep.setV' _ _ (by simp [SelGroup.wr, selA])).trans (VKeep.setV' _ _ (by simp [SelGroup.wr, selA]))).trans
      (VKeep.setV' _ _ (by simp [SelGroup.wr, selB]))
  obtain i17 : (((s.setV .v17 0).setV .v17 (dup2 (0 - 1))).setV .v30 0).v .v17 = dup2 (0 - 1) := by
    rw [RegUpd.v_setV_of_ne _ _ (by decide), RegUpd.v_setV_self]
  obtain i30 : (((s.setV .v17 0).setV .v17 (dup2 (0 - 1))).setV .v30 0).v .v30 = dup2 (BitVec.ofNat 64 0) := by
    rw [RegUpd.v_setV_self]; exact dup2_zero.symm
  generalize ((s.setV .v17 0).setV .v17 (dup2 (0 - 1))).setV .v30 0 = s₁ at k₁ i17 i30 ⊢
  obtain c₁ : ∀ r ∈ [VReg.v18, .v19, .v28], s₁.v r = s.v r := fun r hr => k₁.v r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact v18_AB _ hc
    · exact v19_AB _ hc
    · exact v28_AB _ hc)
  refine WP.mono (movisV_ok s₁ _) fun s₂ ⟨z₂, k₂⟩ => ?_
  obtain c₂ : ∀ r ∈ [VReg.v16, .v17, .v18, .v19, .v20, .v28, .v30], s₂.v r = s₁.v r := fun r hr =>
    k₂.v r (nAB r hr)
  refine WP.mono (pairsV_ok K hc hoc ho16 ha64 (s := s₂) (c0 := 0 - 1)
    (by rw [c₂ _ (by simp), c₁ _ (by simp), h18]) (by rw [c₂ _ (by simp), c₁ _ (by simp), h19])
    (by rw [c₂ _ (by simp), i17]) (by decide) (by rw [c₂ _ (by simp), i30])
    (fun i hi => z₂ _ (List.mem_append_left _ (selA_mem _ hc i hi)))
    (fun i hi => z₂ _ (List.mem_append_right _ (selB_mem _ hc i hi)))
    (K.H / 2) (by omega_using [hHlt]) (by rw [h2H]; omega_using [hH]) fun e he i hi => by
      rw [k₂.rd, k₂.wr, k₂.gpr _ List.not_mem_nil, k₁.rd, k₁.wr, k₁.gpr _ List.not_mem_nil]
      exact hr e (by omega_using [he]) i hi) fun s₃ ⟨p18, p19, _, _, pA, pB, k₃⟩ => ?_
  rw [h2H] at pA pB
  refine WP.mono (orrsV_ok c hc (s := s₃) c (Nat.le_refl _)) fun t ⟨o₄, k₄⟩ => ?_
  obtain hld : ∀ i, ldE K.M.n o s₂ a i tb = ldE K.M.n o s a i tb := fun i => by
    simp only [ldE, k₂.mem, k₂.gpr _ List.not_mem_nil, k₁.mem, k₁.gpr _ List.not_mem_nil]
  obtain nacc : ∀ r ∈ [VReg.v18, .v19, .v28], r ∉ (List.range c).map fun i => (selA c).acc.getD i .v0 :=
    fun r hr => not_mem_map_range fun i hi e => selA_o _ hc i hi (by
      rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp)
  obtain kv : ∀ r ∈ [VReg.v18, .v19, .v28], t.v r = s.v r := fun r hr => by
    rw [k₄.v _ (nacc r hr), k₃.v _ ?_, c₂ _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp), c₁ r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact v18_AB _ hc
    · exact v19_AB _ hc
    · exact v28_AB _ hc
  refine ⟨fun i hi => ?_, kv _ (by simp), kv _ (by simp), kv _ (by simp), ?_⟩
  · rw [o₄ i hi, pA i hi, pB i hi, orr_par ha, hld]
  · refine (((k₁.trans (k₂.mono (fun _ h => h) fun _ h => ?_)).trans k₃).trans
      (k₄.mono (fun _ h => h) (map_range_sub fun i hi => ?_)))
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (by simp [SelGroup.wr, h])
      · exact List.mem_append_right _ (by simp [SelGroup.wr, h])
    · exact List.mem_append_left _ (hA.acc_wr i hi)

/-- The pairs of every entry of a table in one region. -/
theorem tbl_region {rs : List Region} {X : Addr} {n H o c : Nat} (hreg : InRegions rs X (16 * n * H))
    (hoc : o + 16 * c ≤ 16 * n) :
    ∀ e < H, ∀ i < c, InRegions rs (X + BitVec.ofNat 64 (16 * n * e + o + 16 * i)) 16 :=
  fun e he i hi => by
    obtain ⟨r, hr, hc⟩ := hreg
    refine ⟨r, hr, Region.contains_off hc ?_⟩
    have := Nat.mul_le_mul_left (16 * n) (show e + 1 ≤ H by omega_using [he])
    rw [Nat.mul_succ] at this
    omega_using [hoc, hi, this]

/-- What the selection of `x` and `y` leaves: entry `a`'s `x` and `y` of the
table at `X` in `E` if `a ≥ 1`, else `(0, R)`. -/
structure SelXY (K : TCombCfg) (base : Addr) (size : Nat) (s : State) (a : Nat) (X : Addr)
    (t : State) : Prop where
  x : wordsVal t.mem base K.E.x K.M.n =
    if 1 ≤ a then wordsVal s.mem X (16 * K.M.n * (a - 1)) K.M.n else 0
  y : wordsVal t.mem base K.E.y K.M.n =
    if 1 ≤ a then wordsVal s.mem X (16 * K.M.n * (a - 1) + 8 * K.M.n) K.M.n else K.one
  keep : KeepRegs [.x6] s t
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n)] s.mem t.mem
  scr : Scr t base size

/-- `x` and `y` from word equations. -/
theorem selXY_vals (K : TCombCfg) {t : State} {base X : Addr} {a : Nat} (hone : K.one < 2 ^ (64 * K.M.n))
    {Mx My : Mem} (wx : ∀ j < K.M.n, word t.mem base (K.E.x + 8 * j) =
      if 1 ≤ a then word Mx X (16 * K.M.n * (a - 1) + 8 * j) else 0)
    (wy : ∀ j < K.M.n, word t.mem base (K.E.y + 8 * j) =
      if 1 ≤ a then word My X (16 * K.M.n * (a - 1) + 8 * K.M.n + 8 * j) else wordOf K.one j) :
    wordsVal t.mem base K.E.x K.M.n = (if 1 ≤ a then wordsVal Mx X (16 * K.M.n * (a - 1)) K.M.n else 0) ∧
    wordsVal t.mem base K.E.y K.M.n =
      (if 1 ≤ a then wordsVal My X (16 * K.M.n * (a - 1) + 8 * K.M.n) K.M.n else K.one) := by
  constructor
  · by_cases h : 1 ≤ a
    · rw [ite_t h]
      exact wordsVal_of_words₂ _ _ _ fun jj hj => by rw [wx jj hj, ite_t h]
    · rw [ite_f h]
      exact wordsVal_of_shifts _ _ _ _ 0 (Nat.two_pow_pos _) fun jj hj => by
        rw [wx jj hj, ite_f h]; simp
  · by_cases h : 1 ≤ a
    · rw [ite_t h]
      exact wordsVal_of_words₂ _ _ _ fun jj hj => by rw [wy jj hj, ite_t h, Nat.add_assoc]
    · rw [ite_f h]
      exact wordsVal_of_shifts _ _ _ _ _ hone fun jj hj => by rw [wy jj hj, ite_f h]; rfl

/-! ## An odd number of words, by thirds -/

/-- The words of `(0, v)`, `v` from word `n`. -/
theorem wordOf_shiftLeft_lt (v n w : Nat) (h : w < n) : wordOf (v <<< (64 * n)) w = 0 := by
  simp only [wordOf, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show 64 * n = 64 * (n - w - 1) + 64 + 64 * w by omega_using [h], Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← Nat.mul_assoc, Nat.mul_mod_left]
  rfl

theorem wordOf_shiftLeft_ge (v n j : Nat) : wordOf (v <<< (64 * n)) (n + j) = wordOf v j := by
  simp only [wordOf, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_add, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- The word `w` of the entry the selection of `a` leaves, `x ‖ y`: entry `a`'s
of the table at `X` if `a ≥ 1`, else `(0, R)`'s. -/
abbrev selEW (K : TCombCfg) (m : Mem) (X : Addr) (a w : Nat) : BitVec 64 :=
  if 1 ≤ a then word m X (16 * K.M.n * (a - 1) + 8 * w) else wordOf (K.one <<< (64 * K.M.n)) w

/-- `SelXY` from the words of `x ‖ y` at `E.x`, `y` following `x`
(`E.y = E.x + 8 n`). -/
theorem selXY_of_words (K : TCombCfg) (hxy : K.E.y = K.E.x + 8 * K.M.n) {s t : State} {base : Addr}
    {size : Nat} {a : Nat} {X : Addr} (hone : K.one < 2 ^ (64 * K.M.n))
    (w : ∀ w < 2 * K.M.n, word t.mem base (K.E.x + 8 * w) = selEW K s.mem X a w)
    (kt : KeepRegs [.x6] s t) (O : Outside base K.E.x (16 * K.M.n) s.mem t.mem) (ht : Scr t base size) :
    SelXY K base size s a X t := by
  obtain wx : ∀ j < K.M.n, word t.mem base (K.E.x + 8 * j) =
      if 1 ≤ a then word s.mem X (16 * K.M.n * (a - 1) + 8 * j) else 0 := fun j hj => by
    rw [w j (by omega_using [hj]), selEW]
    by_cases h : 1 ≤ a
    · rw [ite_t h, ite_t h]
    · rw [ite_f h, ite_f h, wordOf_shiftLeft_lt _ _ _ hj]
  obtain wy : ∀ j < K.M.n, word t.mem base (K.E.y + 8 * j) =
      if 1 ≤ a then word s.mem X (16 * K.M.n * (a - 1) + 8 * K.M.n + 8 * j) else wordOf K.one j :=
    fun j hj => by
      rw [hxy, show K.E.x + 8 * K.M.n + 8 * j = K.E.x + 8 * (K.M.n + j) by omega_using [],
        w _ (by omega_using [hj]), selEW]
      by_cases h : 1 ≤ a
      · rw [ite_t h, ite_t h, show 16 * K.M.n * (a - 1) + 8 * (K.M.n + j) =
          16 * K.M.n * (a - 1) + 8 * K.M.n + 8 * j by omega_using []]
      · rw [ite_f h, ite_f h, wordOf_shiftLeft_ge]
  obtain ⟨ex, ey⟩ := selXY_vals K hone wx wy
  refine ⟨ex, ey, kt, fun x hx => O x ?_, ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
  rw [hxy] at hx
  omega_using [hx]

end VG.Proof.Weierstrass.AArch64
