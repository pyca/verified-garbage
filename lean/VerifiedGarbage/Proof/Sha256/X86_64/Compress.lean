module

import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.StartTaint
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Sha256.Spec
public import VerifiedGarbage.Impl.Sha256.X86_64
import VerifiedGarbage.Proof.Sha256.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
public import VerifiedGarbage.Proof.Framework.X86_64.Spill
public import VerifiedGarbage.Proof.Sha256.X86_64.Contract
import VerifiedGarbage.Proof.Framework.X86_64.Bswap
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Inline
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.StartTaint
meta import VerifiedGarbage.Proof.Framework.X86_64.Syms
meta import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Sha256.Spec
meta import VerifiedGarbage.Impl.Sha256.X86_64
meta import VerifiedGarbage.Proof.Sha256.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Spill
meta import VerifiedGarbage.Proof.Sha256.X86_64.Contract
meta import VerifiedGarbage.Proof.Framework.X86_64.Bswap
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# SHA-256 compression function on x86-64: the message schedule and the rounds
-/

@[expose] public section

namespace VG.Proof.Sha256.X86_64

open VG VG.X86_64 VG.Impl.Sha256.X86_64
open VG.Spec.Sha256 (HashValue Word Block K W bsig0 bsig1 ch maj ssig0 ssig1)

/-- The working variables `v` are in the registers of round `t`. -/
def Vars (t : Nat) (s : State) (v : HashValue) : Prop :=
  s.gpr (var t 0) = v[0].setWidth 64 ∧ s.gpr (var t 1) = v[1].setWidth 64 ∧
  s.gpr (var t 2) = v[2].setWidth 64 ∧ s.gpr (var t 3) = v[3].setWidth 64 ∧
  s.gpr (var t 4) = v[4].setWidth 64 ∧ s.gpr (var t 5) = v[5].setWidth 64 ∧
  s.gpr (var t 6) = v[6].setWidth 64 ∧ s.gpr (var t 7) = v[7].setWidth 64

/-- The registers that hold pointers, `rsp` and `rbp`: never written by the rounds. -/
def pubRegs : List Reg := [.rdi, .rsi, .rcx, .rsp, .rbp]

/-- The working variables move one register along each round. -/
theorem var_succ (t k : Nat) (hk : k < 7) : var (t + 1) (k + 1) = var t k := by
  simp only [var]; congr 1; omega

theorem var_succ_zero (t : Nat) : var (t + 1) 0 = var t 7 := by
  simp only [var]; congr 1; omega_using []

/-- The registers a round reads are not those it writes after them (`T1`,
`T2`, `d`, `h`), nor are the others it keeps. In three parts: `decide` cannot
synthesize the instance of one long conjunction. -/
theorem round_ne₁ (t : Nat) :
    (¬var t 0 = .r14 ∧ ¬var t 0 = .r15 ∧ ¬var t 1 = .r14 ∧ ¬var t 1 = .r15 ∧
      ¬var t 2 = .r14 ∧ ¬var t 2 = .r15 ∧ ¬var t 3 = .r14 ∧ ¬var t 3 = .r15) ∧
    (¬var t 4 = .r14 ∧ ¬var t 4 = .r15 ∧ ¬var t 5 = .r14 ∧ ¬var t 5 = .r15 ∧
      ¬var t 6 = .r14 ∧ ¬var t 6 = .r15 ∧ ¬var t 7 = .r14 ∧ ¬var t 7 = .r15) := by
  simp only [var]
  have := Nat.mod_lt t (show 8 > 0 by bdd_omega)
  generalize t % 8 = c at *
  revert this; revert c; decide

theorem round_ne₂ (t : Nat) :
    (¬var t 0 = var t 3 ∧ ¬var t 0 = var t 7 ∧ ¬var t 1 = var t 3 ∧ ¬var t 1 = var t 7 ∧
      ¬var t 2 = var t 3 ∧ ¬var t 2 = var t 7 ∧ ¬var t 3 = var t 7 ∧ ¬var t 4 = var t 3) ∧
    (¬var t 4 = var t 7 ∧ ¬var t 5 = var t 3 ∧ ¬var t 5 = var t 7 ∧ ¬var t 6 = var t 3 ∧
      ¬var t 6 = var t 7 ∧ ¬var t 7 = var t 3 ∧ ¬Reg.r13 = var t 7) := by
  simp only [var]
  have := Nat.mod_lt t (show 8 > 0 by bdd_omega)
  generalize t % 8 = c at *
  revert this; revert c; decide

theorem round_ne₃ (t : Nat) :
    (¬Reg.rdi = var t 3 ∧ ¬Reg.rdi = var t 7 ∧ ¬Reg.rsi = var t 3 ∧ ¬Reg.rsi = var t 7) ∧
    (¬Reg.rbp = var t 3 ∧ ¬Reg.rbp = var t 7 ∧ ¬Reg.rcx = var t 3 ∧ ¬Reg.rcx = var t 7 ∧
      ¬Reg.rsp = var t 3 ∧ ¬Reg.rsp = var t 7) := by
  simp only [var]
  have := Nat.mod_lt t (show 8 > 0 by bdd_omega)
  generalize t % 8 = c at *
  revert this; revert c; decide

/-- The low half of the 64-bit sum of two words. -/
theorem low_add (a b : Word) : (a.setWidth 64 + b.setWidth 64).setWidth 32 = a + b := by
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq; simp

/-! ## The table of round constants -/

/-- The index of iteration `j`. -/
abbrev idx (j : Nat) : BitVec 64 := BitVec.ofNat 64 (128 * j)

theorem Ks_length : Ks.length = 64 := by rw [Ks, List.length_map, List.length_range]

theorem Ks_getD {t : Nat} (ht : t < 64) : Ks.getD t 0 = (K t).setWidth 64 := by
  rw [Ks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]; rfl

/-- What an `add` from the table at `T1`, `8 t` bytes in, adds. -/
theorem exec_table (s : State) (h : Reg) (k : MemOp) {t : Nat} (ht : t < 64) (hkb : k.base = T1)
    (hb : s.gpr T1 = s.syms kSym) (hea : s.ea k = s.gpr T1 + BitVec.ofNat 64 (8 * t)) :
    X86_64.exec (.aluTbl .add h k kSym Ks) s = execAluW .add h ((K t).setWidth 64) s := by
  obtain e : s.ea k - s.syms kSym = BitVec.ofNat 64 (8 * t) := by
    rw [hea, hb, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain e' : (BitVec.ofNat 64 (8 * t)).toNat = 8 * t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ht])]
  obtain hl : t < Ks.length := by rw [Ks_length]; exact ht
  simp only [X86_64.exec, e, e', hkb, hb, Nat.mul_mod_right,
    Nat.mul_div_right t (by decide : 0 < 8), hl, and_self, ↓reduceIte, Ks_getD ht]

/-- Round `t < 16` reads `Kₜ`. -/
theorem exec_kSlot0 (s : State) (h : Reg) {t : Nat} (ht : t < 16) (hb : s.gpr T1 = s.syms kSym) :
    X86_64.exec (.aluTbl .add h (kSlot0 t) kSym Ks) s = execAluW .add h ((K t).setWidth 64) s :=
  exec_table s h _ (by omega_using [ht]) rfl hb (by simp only [State.ea, kSlot0, ofInt_natCast])

/-- Round `16 j + t'` of iteration `j` reads `K (16 j + t')`. -/
theorem exec_kSlot (s : State) (h : Reg) {j : Nat} (t' : Nat) (hrsi : s.gpr .rsi = idx j)
    (hb : s.gpr T1 = s.syms kSym) (hn : 16 * j + t' < 64) :
    X86_64.exec (.aluTbl .add h (kSlot t') kSym Ks) s =
      execAluW .add h ((K (16 * j + t')).setWidth 64) s := by
  refine exec_table s h _ hn rfl hb ?_
  simp only [State.ea, kSlot, hrsi, ofInt_natCast, BitVec.mul_one]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * j + 8 * t' = 8 * (16 * j + t') by omega_using []]

/-- `T₁` as the round adds it, `Kₜ` and `Wₜ` first, in `a'`. -/
theorem t1_order (h k w s c r : Word) :
    h + (k + (w + (s + (c + r)))) = h + (s + (c + (k + (w + r)))) := by
  ac_rfl

/-- `T₁` as the round adds it, `Kₜ` and `Wₜ` first, in `e'`. -/
theorem t1_order' (d h k w s c : Word) :
    d + (h + (k + (w + (s + c)))) = d + (h + (s + (c + (k + w)))) := by
  ac_rfl

/-- The round is symbolically executed once, for any registers `a … h`
(which `round_ne₁ … round_ne₃` say are different where it matters), given what
its read of the table adds, with the register writes kept folded
(`VG.X86_64.RegUpd`). -/
theorem round_ok (t : Nat) (k : MemOp) (s : State) (v : HashValue) (kv w : Word)
    (hv : Vars t s v) (hk : X86_64.exec (.aluTbl .add (var t 7) k kSym Ks) s =
      execAluW .add (var t 7) (kv.setWidth 64) s) (hw : s.gpr T0 = w.setWidth 64) :
    WP isa (.block (round t k)) s fun s' =>
      Vars (t + 1) s' (roundKW v kv w) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ ∀ r ∈ pubRegs, s'.gpr r = s.gpr r := by
  obtain ⟨⟨n0, n1, n2, n3, n4, n5, n6, n7⟩, ⟨n8, n9, n10, n11, n12, n13, n14, n15⟩⟩ := round_ne₁ t
  obtain ⟨⟨m0, m1, m2, m3, m4, m5, m6, m7⟩, ⟨m8, m9, m10, m11, m12, m13, m14⟩⟩ := round_ne₂ t
  obtain ⟨⟨p2, p3, p4, p5⟩, ⟨p6, p7, p8, p9, p10, p11⟩⟩ := round_ne₃ t
  simp only [Vars, var_succ_zero, var_succ t _ (show 0 < 7 by bdd_omega),
    var_succ t _ (show 1 < 7 by bdd_omega), var_succ t _ (show 2 < 7 by bdd_omega),
    var_succ t _ (show 3 < 7 by bdd_omega), var_succ t _ (show 4 < 7 by bdd_omega),
    var_succ t _ (show 5 < 7 by bdd_omega), var_succ t _ (show 6 < 7 by bdd_omega)] at hv ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
  apply WP.of_runBlock
  rw [show round t k = .aluTbl .add (var t 7) k kSym Ks :: (round t k).tail from rfl, runBlock_cons, hk]
  simp only [Impl.Sha256.X86_64.round, List.tail_cons]
  generalize var t 0 = a at *
  generalize var t 1 = b at *
  generalize var t 2 = c at *
  generalize var t 3 = d at *
  generalize var t 4 = e at *
  generalize var t 5 = f at *
  generalize var t 6 = g at *
  generalize var t 7 = h at *
  simp only [T0, T1, T2] at hw ⊢
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32, execAluW, execShift32, readSrc32, isa,
    State.setReg32, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg,
    RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags,
    RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.gpr_setFlags, RegUpd.mem_setFlags,
    RegUpd.rd_setFlags, RegUpd.wr_setFlags, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, RegUpd.xmm_setFlags, ite_true, ite_false, and_self, Nat.reduceLeDiff,
    Nat.reduceEqDiff, not_false_eq_true, reduceCtorEq,
    n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15,
    m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14,
    h0, h1, h2, h3, h4, h5, h6, h7, hw, low_add, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
    Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial, trivial, trivial, fun r hr => ?_⟩
  rotate_right
  · have n : ¬r = .r14 ∧ ¬r = .r15 ∧ ¬r = d ∧ ¬r = h := by
      simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp only [p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, not_false_eq_true, and_self,
          reduceCtorEq]
    simp only [RegUpd.gpr_setReg_of_ne, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, n,
      not_false_eq_true]
  all_goals
    refine congrArg (BitVec.setWidth 64) ?_
    simp only [roundKW_0, roundKW_1, roundKW_2, roundKW_3, roundKW_4, roundKW_5, roundKW_6, roundKW_7, bsig1_eq, ch_eq, bsig0_eq, maj_eq, BitVec.add_assoc]
  · exact t1_order _ _ _ _ _ _
  · exact t1_order' _ _ _ _ _ _

/-- The address of `W[j mod 16]`. -/
abbrev slotAddr (scr : Addr) (j : Nat) : Addr := scr + BitVec.ofInt 64 ↑(4 * (j % 16))

theorem schedule_ok (t : Nat) (s : State) (M : Block) (bp scr : Addr)
    (hrsi : s.gpr .rsi = bp) (hrcx : s.gpr .rcx = scr)
    (hin : ∀ j, InRegions (s.rd ++ s.wr) (slotAddr scr j) 4)
    (hout : ∀ j, InRegions s.wr (slotAddr scr j) 4)
    (hbin : t < 16 → InRegions (s.rd ++ s.wr) (bp + BitVec.ofInt 64 ↑(4 * t)) 4)
    (hblk : t < 16 → bswap32 (s.mem.readW (bp + BitVec.ofInt 64 ↑(4 * t)) 32) = W M t)
    (hwin : 16 ≤ t → ∀ j, j < t → t ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j) :
    WP isa (.block (schedule t)) s fun s' =>
      s'.gpr T0 = (W M t).setWidth 64 ∧
      s'.mem = s.mem.writeW (slotAddr scr t) (W M t) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ ∀ r, r ≠ T0 → r ≠ T1 → r ≠ T2 → s'.gpr r = s.gpr r := by
  simp only [slotAddr] at hin hout hwin ⊢
  apply WP.of_runBlock
  by_cases ht : t < 16
  · have hi := hbin ht
    have hb := hblk ht
    simp only [Impl.Sha256.X86_64.schedule, ht, ite_true, slot, at_, T0, T1, T2]
    simp only [runBlock_cons, runStep_some,
      runBlock_nil, exec, readSrc32, isa, State.ea,
      State.load32, State.store32, State.setReg32, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne,
      RegUpd.mem_setReg, RegUpd.rd_setReg,
      RegUpd.wr_setReg, RegUpd.xmm_setReg, not_false_eq_true, reduceCtorEq,
      Nat.reduceLeDiff, hrsi, hrcx, hi, hout, ite_true,
      BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, hb,
      Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, trivial, trivial, trivial, trivial, fun r h0 _ _ => ?_⟩
    simp only [RegUpd.gpr_setReg_of_ne, h0, not_false_eq_true]
  · have hw := hwin (by bdd_omega)
    have e2 := hw (t - 2) (by bdd_omega) (by bdd_omega)
    have e7 := hw (t - 7) (by bdd_omega) (by bdd_omega)
    have e15 := hw (t - 15) (by bdd_omega) (by bdd_omega)
    have e16 := hw (t - 16) (by bdd_omega) (by bdd_omega)
    rw [show (t - 2) % 16 = (t + 14) % 16 by bdd_omega] at e2
    rw [show (t - 7) % 16 = (t + 9) % 16 by bdd_omega] at e7
    rw [show (t - 15) % 16 = (t + 1) % 16 by bdd_omega] at e15
    rw [show (t - 16) % 16 = t % 16 by bdd_omega] at e16
    simp only [Impl.Sha256.X86_64.schedule, ht, ite_false, slot, at_, T0, T1, T2]
    simp only [runBlock_cons, runStep_some,
      runBlock_nil, exec, execAlu32, execShift32, readSrc32,
      isa, State.ea, State.load32, State.store32, State.setReg32, RegUpd.gpr_setReg_self,
      RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg, RegUpd.rd_setReg,
      RegUpd.wr_setReg, RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags,
      RegUpd.wr_arithFlags, RegUpd.gpr_setFlags, RegUpd.mem_setFlags, RegUpd.rd_setFlags,
      RegUpd.wr_setFlags, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, RegUpd.xmm_setFlags, Nat.reduceLeDiff,
      Nat.reduceEqDiff, and_self, not_false_eq_true, reduceCtorEq, hrcx, hin, hout, ite_true,
      ite_false, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq, e2, e7, e15, e16,
      Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
    have hW := W_ge M (t := t) (by bdd_omega)
    rw [ssig0_eq, ssig1_eq] at hW
    refine ⟨by rw [hW], by rw [hW], trivial, trivial, trivial, fun r h0 h1 h2 => ?_⟩
    simp only [RegUpd.gpr_setReg_of_ne, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h0,
      h1, h2, not_false_eq_true]

/-! ## The 64 rounds -/

/-- The table's address, for a round. -/
theorem leaTable_ok {c : List Instr} {s : State} {Q : State → Prop}
    (h : WP isa (.block c) (s.setReg T1 (s.syms kSym)) Q) :
    WP isa (.block (.leaSym T1 kSym :: c)) s Q :=
  WP.block_cons_iff.mpr ⟨_, rfl, h⟩

theorem var_mem (t k : Nat) : var t k ∈ work := by
  unfold var List.getD
  cases h : work[(k + 8 - t % 8) % 8]?
  · simp [work]
  · exact List.mem_of_getElem? h

theorem work_ne {r : Reg} (h : r ∈ work) : r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 := by
  simp only [work, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pubRegs_ne {r : Reg} (h : r ∈ pubRegs) : r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 := by
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The window `⟨scr, 64⟩`. -/
abbrev winRegion (scr : Addr) : Region := ⟨scr, 64⟩

theorem win_contains (scr : Addr) (j : Nat) : (winRegion scr).Contains (slotAddr scr j) 4 := by
  simp only [Region.Contains, slotAddr, ofInt_natCast]
  have : j % 16 < 16 := Nat.mod_lt _ (by bdd_omega)
  generalize j % 16 = p at *
  rw [Offset.add_sub_cancel_left]
  simp only [BitVec.toNat_ofNat]
  omega_using [this]

theorem slot_sep (scr : Addr) {i j : Nat} (h : i % 16 ≠ j % 16) :
    Mem.Sep (slotAddr scr i) 4 (slotAddr scr j) 4 := by
  simp only [slotAddr, ofInt_natCast]
  exact Offset.sep _ (by bdd_omega) (by bdd_omega) (by bdd_omega)

/-! ## The loop's index -/

theorem e128 : BitVec.signExtend 64 (128 : BitVec 32) = 128 := by decide

theorem toLoop_ok (s : State) :
    WP isa (.block toLoop) s fun s' =>
      s'.gpr .rsi = idx 1 ∧ (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧
      (s'.xmm .xmm1).extractLsb' 0 64 = s.gpr .rsi ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  refine ⟨(s.setXmm .xmm1 ((0 : BitVec 64) ++ s.gpr .rsi)).setReg .rsi (idx 1), rfl,
    RegUpd.gpr_setReg_self _ _ _, fun r h => RegUpd.gpr_setReg_of_ne _ _ h, ?_, rfl, rfl, rfl⟩
  rw [RegUpd.xmm_setReg, RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]

theorem leave_ok (s : State) :
    WP isa (.block leave) s fun s' =>
      s'.gpr .rsi = (s.xmm .xmm1).extractLsb' 0 64 ∧
      (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  exact ⟨s.setReg .rsi ((s.xmm .xmm1).extractLsb' 0 64), rfl,
    RegUpd.gpr_setReg_self _ _ _, fun r h => RegUpd.gpr_setReg_of_ne _ _ h, rfl, rfl, rfl⟩

theorem step_ok (s : State) :
    WP isa (.block step) s fun s' =>
      eval .ne s' = some (!(s.gpr .rsi + 128 - BitVec.signExtend 64 (512 : BitVec 32) == 0)) ∧
      s'.gpr .rsi = s.gpr .rsi + 128 ∧ (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧ s'.xmm = s.xmm ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  simp only [step, ↓reduceIte, Nat.reducePow, and_self, runBlock_cons, runStep_some,
    runBlock_nil, exec, execAlu, readSrc, isa, State.setReg, arithFlags, State.setFlags, e128,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [eval], trivial, fun r h => by simp [h], trivial⟩

/-- The loop stops after iteration 3: `128 (j + 1) = 512`. -/
theorem step_idx {j : Nat} (hj : j < 4) :
    (idx j + 128 - BitVec.signExtend 64 (512 : BitVec 32) == 0) = (j + 1 == 4) := by
  revert j; decide

theorem idx_succ (j : Nat) : idx j + 128 = idx (j + 1) := by
  simp only [idx]
  rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add]
  congr 1

/-! ## The first sixteen rounds -/

/-- The registers the rounds keep. -/
theorem pub_of {s s' : State} (h : ∀ r, r ≠ T0 → r ≠ T1 → r ≠ T2 → s'.gpr r = s.gpr r) :
    ∀ r ∈ pubRegs, s'.gpr r = s.gpr r := fun r hr =>
  have := pubRegs_ne hr; h r this.1 this.2.1 this.2.2

theorem vars_of {t : Nat} {s s' : State} {v : HashValue} (hv : Vars t s v)
    (h : ∀ r, r ≠ T0 → r ≠ T1 → r ≠ T2 → s'.gpr r = s.gpr r) : Vars t s' v := by
  obtain e : ∀ k, s'.gpr (var t k) = s.gpr (var t k) := fun k =>
    have := work_ne (var_mem t k); h _ this.1 this.2.1 this.2.2
  simp only [Vars, e] at hv ⊢
  exact hv

/-- What the rounds keep of the state `sE` they start from, and the window
of the schedule after round `n`. -/
structure Win (M : Block) (scr : Addr) (sE : State) (n : Nat) (s : State) : Prop where
  rd : s.rd = sE.rd
  wr : s.wr = sE.wr
  syms : s.syms = sE.syms
  xmm : s.xmm = sE.xmm
  frame : Frame [winRegion scr] sE.mem s.mem
  win : ∀ j < n, n ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j

/-- After round `t`'s schedule step and round, the window holds `W M t`. -/
theorem Win.step {M : Block} {scr : Addr} {sE s s' : State} {t : Nat} (h : Win M scr sE t s)
    (hm : s'.mem = s.mem.writeW (slotAddr scr t) (W M t)) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hx : s'.xmm = s.xmm) (hsy : s'.syms = s.syms) : Win M scr sE (t + 1) s' := by
  refine ⟨hrd.trans h.rd, hwr.trans h.wr, hsy.trans h.syms, hx.trans h.xmm, ?_, fun j hj hj' => ?_⟩
  · rw [hm]; exact h.frame.writeW (List.mem_singleton_self _) _ (win_contains scr t)
  · rw [hm]
    by_cases hjt : j = t
    · subst hjt; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (slot_sep scr (by bdd_omega)) (by decide)]
      exact h.win j (by bdd_omega) (by bdd_omega)

/-- The first `n ≤ 16` rounds, from `sE`: the block at `rsi`. -/
theorem first_ok (H : HashValue) (M : Block) (bp scr : Addr) (sE : State)
    (hrsi : sE.gpr .rsi = bp) (hrcx : sE.gpr .rcx = scr)
    (hin : ∀ j, InRegions (sE.rd ++ sE.wr) (slotAddr scr j) 4)
    (hout : ∀ j, InRegions sE.wr (slotAddr scr j) 4)
    (hbin : ∀ t : Nat, t < 16 → InRegions (sE.rd ++ sE.wr) (bp + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 4)
    (hblk : ∀ m, Frame [winRegion scr] sE.mem m →
      ∀ t : Nat, t < 16 → bswap32 (m.readW (bp + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W M t)
    (h0 : Vars 0 sE H) :
    ∀ n ≤ 16, WP isa (first n) sE fun s =>
      Vars n s (VG.Spec.Sha256.rounds H M n) ∧ (∀ r ∈ pubRegs, s.gpr r = sE.gpr r) ∧
      Win M scr sE n s := by
  intro n hn
  induction n with
  | zero =>
    exact WP.block_nil (M := isa) ⟨by rw [rounds_zero]; exact h0, fun _ _ => rfl,
      ⟨rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (by bdd_omega)⟩⟩
  | succ n ih =>
    refine WP.seq (WP.mono (ih (by bdd_omega)) fun s ⟨hv, hpub, hW⟩ => ?_)
    rw [WP.block_append_iff]
    obtain hs_rsi : s.gpr .rsi = bp := (hpub .rsi (by decide)).trans hrsi
    obtain hs_rcx : s.gpr .rcx = scr := (hpub .rcx (by decide)).trans hrcx
    refine VG.X86_64.WP.mono_syms (schedule_ok n s M bp scr hs_rsi hs_rcx
      (by rw [hW.rd, hW.wr]; exact hin) (by rw [hW.wr]; exact hout)
      (fun h => by rw [hW.rd, hW.wr]; exact hbin n h) (hblk _ hW.frame n)
      (fun h => absurd h (by bdd_omega))) fun s₁ ⟨hT0, hm₁, hrd₁, hwr₁, hx₁, hr₁⟩ hsy₁ => ?_
    obtain hg : ∀ r, r ≠ T1 → (s₁.setReg T1 (s₁.syms kSym)).gpr r = s₁.gpr r := fun r h =>
      RegUpd.gpr_setReg_of_ne _ _ h
    obtain hv₁ := vars_of (vars_of hv hr₁) fun r _ h _ => hg r h
    refine leaTable_ok (VG.X86_64.WP.mono_syms (round_ok n (kSlot0 n) _ _ (K n) _ hv₁
      (exec_kSlot0 _ _ (by bdd_omega) (RegUpd.gpr_setReg_self _ _ _)) ((hg T0 (by decide)).trans hT0)) fun s₂ ⟨hv₂, hm₂, hrd₂, hwr₂, hx₂, hr₂⟩ hsy₂ => ?_)
    refine ⟨by rw [rounds_succ, round_eq]; exact hv₂, fun r hr => ?_,
      hW.step (hm₂.trans hm₁) (hrd₂.trans hrd₁) (hwr₂.trans hwr₁) (hx₂.trans hx₁) (hsy₂.trans hsy₁)⟩
    rw [hr₂ r hr, hg r (pubRegs_ne hr).2.1, pub_of hr₁ r hr, hpub r hr]

/-! ## The iterations -/

theorem slot_mod {a b : Nat} (h : a % 16 = b % 16) : slot a = slot b := by
  simp only [slot, h]

/-- The schedule step of round `16 + t'` is that of round `16 j + t'`. -/
theorem schedule_shift {j t' : Nat} (hj : 1 ≤ j) :
    schedule (16 + t') = schedule (16 * j + t') := by
  simp only [Impl.Sha256.X86_64.schedule, show ¬(16 + t' < 16) by bdd_omega, show ¬(16 * j + t' < 16) by bdd_omega,
    ite_false, slot_mod (show (16 + t' + 14) % 16 = (16 * j + t' + 14) % 16 by bdd_omega),
    slot_mod (show (16 + t' + 9) % 16 = (16 * j + t' + 9) % 16 by bdd_omega),
    slot_mod (show (16 + t' + 1) % 16 = (16 * j + t' + 1) % 16 by bdd_omega),
    slot_mod (show (16 + t') % 16 = (16 * j + t') % 16 by bdd_omega)]

/-- The working variables, through code that keeps all registers but `rsi`. -/
theorem vars0_of {s s' : State} {v : HashValue} (hv : Vars 0 s v)
    (h : ∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) : Vars 0 s' v := by
  simp only [Vars] at hv ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [h _ (by decide)]; assumption

theorem vars16 {s : State} {v : HashValue} : Vars 16 s v ↔ Vars 0 s v := by
  simp only [Vars, var]

/-- The first `n ≤ 16` rounds of iteration `j` (`1 ≤ j < 4`), from its start `sI`. -/
theorem iter_ok (H : HashValue) (M : Block) (scr : Addr) (sE sI : State) {j : Nat} (hj : 1 ≤ j) (hj' : j < 4)
    (hrcx : sE.gpr .rcx = scr)
    (hout : ∀ i, InRegions sE.wr (slotAddr scr i) 4)
    (hin : ∀ i, InRegions (sE.rd ++ sE.wr) (slotAddr scr i) 4)
    (h0 : Vars 0 sI (VG.Spec.Sha256.rounds H M (16 * j)))
    (hpub0 : ∀ r ∈ pubRegs, r ≠ .rsi → sI.gpr r = sE.gpr r) (hrsi0 : sI.gpr .rsi = idx j)
    (hW0 : Win M scr sE (16 * j) sI) :
    ∀ n ≤ 16, WP isa (iter n) sI fun s =>
      Vars n s (VG.Spec.Sha256.rounds H M (16 * j + n)) ∧
      (∀ r ∈ pubRegs, r ≠ .rsi → s.gpr r = sE.gpr r) ∧ s.gpr .rsi = idx j ∧
      Win M scr sE (16 * j + n) s := by
  intro n hn
  induction n with
  | zero => exact WP.block_nil (M := isa) ⟨h0, hpub0, hrsi0, hW0⟩
  | succ n ih =>
    refine WP.seq (WP.mono (ih (by bdd_omega)) fun s ⟨hv, hpub, hrsi, hW⟩ => ?_)
    rw [WP.block_append_iff, schedule_shift hj]
    obtain hs_rcx : s.gpr .rcx = scr := (hpub .rcx (by decide) (by decide)).trans hrcx
    refine VG.X86_64.WP.mono_syms (schedule_ok (16 * j + n) s M (s.gpr .rsi) scr rfl hs_rcx
      (by rw [hW.rd, hW.wr]; exact hin) (by rw [hW.wr]; exact hout)
      (fun h => absurd h (by bdd_omega)) (fun h => absurd h (by bdd_omega)) (fun _ => hW.win))
      fun s₁ ⟨hT0, hm₁, hrd₁, hwr₁, hx₁, hr₁⟩ hsy₁ => ?_
    obtain hg : ∀ r, r ≠ T1 → (s₁.setReg T1 (s₁.syms kSym)).gpr r = s₁.gpr r := fun r h =>
      RegUpd.gpr_setReg_of_ne _ _ h
    obtain hv₁ : Vars n (s₁.setReg T1 (s₁.syms kSym)) (VG.Spec.Sha256.rounds H M (16 * j + n)) :=
      vars_of (vars_of hv hr₁) fun r _ h _ => hg r h
    obtain hrsi₁ : (s₁.setReg T1 (s₁.syms kSym)).gpr .rsi = idx j :=
      (hg .rsi (by decide)).trans ((hr₁ .rsi (by decide) (by decide) (by decide)).trans hrsi)
    refine leaTable_ok (VG.X86_64.WP.mono_syms (round_ok n (kSlot n) _ _ (K (16 * j + n)) _ hv₁
      (exec_kSlot _ _ n hrsi₁ (RegUpd.gpr_setReg_self _ _ _) (by bdd_omega)) ((hg T0 (by decide)).trans hT0)) fun s₂ ⟨hv₂, hm₂, hrd₂, hwr₂, hx₂, hr₂⟩ hsy₂ => ?_)
    refine ⟨by rw [show 16 * j + (n + 1) = 16 * j + n + 1 by bdd_omega, rounds_succ, round_eq]; exact hv₂,
      fun r hr hr' => ?_, by rw [hr₂ .rsi (by decide)]; exact hrsi₁, ?_⟩
    · rw [hr₂ r hr, hg r (pubRegs_ne hr).2.1, pub_of hr₁ r hr, hpub r hr hr']
    · rw [show 16 * j + (n + 1) = 16 * j + n + 1 by bdd_omega]
      exact hW.step (hm₂.trans hm₁) (hrd₂.trans hrd₁) (hwr₂.trans hwr₁) (hx₂.trans hx₁) (hsy₂.trans hsy₁)

/-- `Win` through code that changes only `rsi` and the flags. -/
theorem Win.of_eq {M : Block} {scr : Addr} {sE s s' : State} {n : Nat} (h : Win M scr sE n s)
    (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hx : s'.xmm = s.xmm)
    (hsy : s'.syms = s.syms) : Win M scr sE n s' :=
  ⟨hrd.trans h.rd, hwr.trans h.wr, hsy.trans h.syms, hx.trans h.xmm, hm ▸ h.frame, fun j hj hj' => hm ▸ h.win j hj hj'⟩

/-- Rounds 16–63: the loop's three iterations. -/
theorem loop_ok (H : HashValue) (M : Block) (scr : Addr) (sE sL : State)
    (hrcx : sE.gpr .rcx = scr)
    (hout : ∀ i, InRegions sE.wr (slotAddr scr i) 4)
    (hin : ∀ i, InRegions (sE.rd ++ sE.wr) (slotAddr scr i) 4)
    (h0 : Vars 0 sL (VG.Spec.Sha256.rounds H M 16))
    (hpub0 : ∀ r ∈ pubRegs, r ≠ .rsi → sL.gpr r = sE.gpr r) (hrsi0 : sL.gpr .rsi = idx 1)
    (hW0 : Win M scr sE 16 sL) :
    WP isa (.loop (.seq (iter 16) (.block step)) .ne) sL fun s =>
      Vars 0 s (VG.Spec.Sha256.rounds H M 64) ∧ (∀ r ∈ pubRegs, r ≠ .rsi → s.gpr r = sE.gpr r) ∧
      Win M scr sE 64 s := by
  let Inv : Nat → State → Prop := fun m s => ∃ j, m = 4 - j ∧ 1 ≤ j ∧ j < 4 ∧
    Vars 0 s (VG.Spec.Sha256.rounds H M (16 * j)) ∧ (∀ r ∈ pubRegs, r ≠ .rsi → s.gpr r = sE.gpr r) ∧
    s.gpr .rsi = idx j ∧ Win M scr sE (16 * j) s
  obtain hstep : ∀ m s, Inv m s → WP isa (.seq (iter 16) (.block step)) s (fun s' =>
      (eval .ne s' = some false ∧ Vars 0 s' (VG.Spec.Sha256.rounds H M 64) ∧
        (∀ r ∈ pubRegs, r ≠ .rsi → s'.gpr r = sE.gpr r) ∧ Win M scr sE 64 s') ∨
      (eval .ne s' = some true ∧ ∃ m' < m, Inv m' s')) := by
    rintro m s ⟨j, rfl, hj, hj', hv, hpub, hrsi, hW⟩
    refine WP.seq (WP.mono (iter_ok H M scr sE s hj hj' hrcx hout hin hv hpub hrsi hW 16 (Nat.le_refl _))
      fun s₁ ⟨hv₁, hpub₁, hrsi₁, hW₁⟩ => ?_)
    refine VG.X86_64.WP.mono_syms (step_ok s₁) fun s₂ ⟨he, hrsi₂, hg, hx, hm, hrd, hwr⟩ hsy => ?_
    obtain hv₂ : Vars 0 s₂ (VG.Spec.Sha256.rounds H M (16 * (j + 1))) := by
      rw [show 16 * (j + 1) = 16 * j + 16 by bdd_omega]
      exact vars0_of (vars16.mp hv₁) hg
    obtain hpub₂ : ∀ r ∈ pubRegs, r ≠ .rsi → s₂.gpr r = sE.gpr r := fun r hr hr' =>
      (hg r hr').trans (hpub₁ r hr hr')
    obtain hW₂ : Win M scr sE (16 * (j + 1)) s₂ := by
      rw [show 16 * (j + 1) = 16 * j + 16 by bdd_omega]; exact hW₁.of_eq hm hrd hwr hx hsy
    rw [hrsi₁, step_idx hj'] at he
    by_cases hlast : j + 1 = 4
    · left
      obtain hb : (j + 1 == 4) = true := beq_iff_eq.mpr hlast
      refine ⟨by rw [he, hb]; rfl, ?_, hpub₂, ?_⟩
      · rw [show 64 = 16 * (j + 1) by bdd_omega]; exact hv₂
      · rw [show 64 = 16 * (j + 1) by bdd_omega]; exact hW₂
    · right
      obtain hb : (j + 1 == 4) = false := beq_eq_false_iff_ne.mpr hlast
      refine ⟨by rw [he, hb]; rfl, 4 - (j + 1), by bdd_omega, j + 1, rfl, by bdd_omega, by bdd_omega, hv₂, hpub₂,
        by rw [hrsi₂, hrsi₁, idx_succ], hW₂⟩
  exact WP.loop (M := isa) Inv hstep 3 sL ⟨1, rfl, Nat.le_refl _, by decide, h0, hpub0, hrsi0, hW0⟩

end VG.Proof.Sha256.X86_64

/-!
# SHA-256 compression function on x86-64: the whole function
-/

namespace VG.Proof.Sha256.X86_64

open VG VG.X86_64 VG.Impl.Sha256.X86_64
open VG.Spec.Sha256 (HashValue Word Block K W stateAt blockAt compressBlocks compress parseBlock)

/-! ## Addresses and regions -/

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem contains_offset {base : Addr} {len off n : Nat} (h : off + n ≤ len) (ho : off < 2 ^ 64) :
    (⟨base, len⟩ : Region).Contains (base + BitVec.ofNat 64 off) n := Offset.contains_base base h ho

theorem contains_offset' {base : Addr} {len off n : Nat} (h : off + n ≤ len) (ho : off < 2 ^ 64) :
    (⟨base, len⟩ : Region).Contains (base + BitVec.ofInt 64 (off : Int)) n := by
  rw [ofInt_natCast]; exact contains_offset h ho

theorem sub_offset {base : Addr} {off len len' : Nat} (h : off + len ≤ len') (_ho : off < 2 ^ 64) :
    Region.Sub ⟨base + BitVec.ofNat 64 off, len⟩ ⟨base, len'⟩ := Offset.sub_base base h

theorem word_sep (p : Addr) {j k : Nat} (hj : j < 8) (hk : k < 8) (h : j ≠ k) :
    Mem.Sep (p + BitVec.ofInt 64 ((4 * j : Nat) : Int)) 4 (p + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
  rw [ofInt_natCast, ofInt_natCast]
  exact Offset.sep p (by bdd_omega) (by bdd_omega) (by bdd_omega)

theorem readW_writeW_word (m : Mem) (p : Addr) (v : Word) {j k : Nat} (hj : j < 8) (hk : k < 8)
    (h : j ≠ k) :
    (m.writeW (p + BitVec.ofInt 64 ((4 * k : Nat) : Int)) v).readW
      (p + BitVec.ofInt 64 ((4 * j : Nat) : Int)) 32 =
    m.readW (p + BitVec.ofInt 64 ((4 * j : Nat) : Int)) 32 :=
  Mem.readW_writeW_sep (word_sep p hj hk h) (by decide)

theorem stateAt_eq {m : Mem} {p : Addr} {v : HashValue}
    (h : ∀ k : Nat, (hk : k < 8) → m.readW (p + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 = v[k]) :
    stateAt m p = v := by
  apply Vector.ext
  intro k hk
  simp only [stateAt, Vector.getElem_ofFn]
  rw [← ofInt_natCast]; exact h k hk

theorem stateAt_get (m : Mem) (p : Addr) {k : Nat} (hk : k < 8) :
    (stateAt m p)[k] = m.readW (p + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 := by
  simp only [stateAt, Vector.getElem_ofFn, ofInt_natCast]

theorem ea_at (s : State) (b : Reg) (d : Nat) :
    s.ea (at_ b d) = s.gpr b + BitVec.ofInt 64 (d : Int) := rfl

/-! ## The precondition -/

section
variable (s₀ : State)

abbrev st : Addr := s₀.gpr .rdi
abbrev bp : Addr := s₀.gpr .rsi
abbrev nb : Nat := (s₀.gpr .rdx).toNat
abbrev scr : Addr := s₀.gpr .rcx
abbrev stR : Region := ⟨st s₀, 32⟩
abbrev blR : Region := ⟨bp s₀, 64 * nb s₀⟩
abbrev scrR : Region := ⟨scr s₀, 560⟩
/-- The scratch space, of `n` bytes. -/
abbrev scrRN (n : Nat) : Region := ⟨scr s₀, n⟩
abbrev retR : Region := ⟨s₀.gpr .rsp, 8⟩
abbrev H₀ : HashValue := stateAt s₀.mem (st s₀)

/-- Block `i`, and where it starts. -/
abbrev blkAddr (i : Nat) : Addr := bp s₀ + BitVec.ofNat 64 (64 * i)
abbrev blk (i : Nat) : Block := blockAt s₀.mem (blkAddr s₀ i)

end

/-- The precondition, with `n` bytes of scratch space (`compressX86_64S n`):
this code uses 112, AVX2's 560 and the SHA extensions' none. -/
structure PreN (n : Nat) (s₀ : State) : Prop where
  rd : s₀.rd = [blR s₀]
  wr : s₀.wr = [stR s₀, scrRN s₀ n]
  st_scr : (stR s₀).Disjoint (scrRN s₀ n)
  blk_st : (blR s₀).Disjoint (stR s₀)
  blk_scr : (blR s₀).Disjoint (scrRN s₀ n)
  ret_st : (retR s₀).Disjoint (stR s₀)
  ret_scr : (retR s₀).Disjoint (scrRN s₀ n)

theorem preN_of (n : Nat) (s₀ : State) (h : (Proof.Sha256.compressX86_64S n).pre s₀) : PreN n s₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem pre_of (s₀ : State) (h : Proof.Sha256.compressX86_64.pre s₀) : PreN 560 s₀ := preN_of 560 s₀ h

namespace PreN
variable {n : Nat} {s₀ : State} (h : PreN n s₀)
include h

/-- The blocks fit in the address space (or they could not be disjoint from the state). -/
theorem nb_lt : 64 * nb s₀ < 2 ^ 64 := by
  by_contra hn
  refine h.blk_st (st s₀) ?_ (by simp [Region.Contains])
  simp only [Region.Contains]
  have := (st s₀ - bp s₀).isLt
  omega_using [hn]

theorem in_state {k : Nat} (hk : k < 8) :
    InRegions (s₀.rd ++ s₀.wr) (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 :=
  ⟨stR s₀, by simp [h.wr], contains_offset' (by bdd_omega) (by bdd_omega)⟩

theorem out_state {k : Nat} (hk : k < 8) :
    InRegions s₀.wr (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 :=
  ⟨stR s₀, by simp [h.wr], contains_offset' (by bdd_omega) (by bdd_omega)⟩


theorem blk_contains {i t : Nat} (hi : i < nb s₀) (ht : t < 16) :
    (blR s₀).Contains (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 4 := by
  have := h.nb_lt
  rw [ofInt_natCast, show blkAddr s₀ i + BitVec.ofNat 64 (4 * t) =
    bp s₀ + BitVec.ofNat 64 (64 * i + 4 * t) from Offset.add_add _ _ _]
  exact contains_offset (by bdd_omega) (by bdd_omega)

theorem in_blk {i t : Nat} (hi : i < nb s₀) (ht : t < 16) :
    InRegions (s₀.rd ++ s₀.wr) (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 4 :=
  ⟨blR s₀, by simp [h.rd], h.blk_contains hi ht⟩

end PreN

theorem PreN.in_slot {s₀ : State} (h : PreN 112 s₀) (j : Nat) :
    InRegions (s₀.rd ++ s₀.wr) (slotAddr (scr s₀) j) 4 :=
  ⟨scrRN s₀ 112, by simp [h.wr], contains_offset' (by bdd_omega) (by bdd_omega)⟩

theorem PreN.out_slot {s₀ : State} (h : PreN 112 s₀) (j : Nat) : InRegions s₀.wr (slotAddr (scr s₀) j) 4 :=
  ⟨scrRN s₀ 112, by simp [h.wr], contains_offset' (by bdd_omega) (by bdd_omega)⟩

/-! ## The loop invariant -/

/-- The callee-saved registers are saved in the scratch buffer. -/
abbrev Saved (s₀ : State) (m : Mem) : Prop := Spill.Saved m (scr s₀) s₀.gpr saved

theorem saved_bound : ∀ p ∈ saved, 64 ≤ p.2 ∧ p.2 + 8 ≤ 112 := by decide

/-- What holds between blocks, after `i` of them. -/
structure Common (s₀ : State) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = st s₀
  rcx : s.gpr .rcx = scr s₀
  rsp : s.gpr .rsp = s₀.gpr .rsp
  rbp : s.gpr .rbp = s₀.gpr .rbp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [stR s₀, scrRN s₀ 112] s₀.mem s.mem
  state : stateAt s.mem (st s₀) = compressBlocks (H₀ s₀) s₀.mem (bp s₀) i
  saved : Saved s₀ s.mem

/-- The loop invariant, at the start of block `i`. -/
structure LInv (s₀ : State) (i : Nat) (s : State) : Prop extends Common s₀ i s where
  rsi : s.gpr .rsi = blkAddr s₀ i
  left : (s.xmm .xmm2).extractLsb' 0 64 = BitVec.ofNat 64 (nb s₀ - i)

/-! ## One block -/

theorem load_eq : load = [
    .mov32 .rax (.mem (at_ .rdi (4 * 0))), .mov32 .rbx (.mem (at_ .rdi (4 * 1))),
    .mov32 .rdx (.mem (at_ .rdi (4 * 2))), .mov32 .r8 (.mem (at_ .rdi (4 * 3))),
    .mov32 .r9 (.mem (at_ .rdi (4 * 4))), .mov32 .r10 (.mem (at_ .rdi (4 * 5))),
    .mov32 .r11 (.mem (at_ .rdi (4 * 6))), .mov32 .r12 (.mem (at_ .rdi (4 * 7)))] := by
  decide

theorem update_eq : update = [
    .alu32 .add .rax (.mem (at_ .rdi (4 * 0))), .alu32 .add .rbx (.mem (at_ .rdi (4 * 1))),
    .alu32 .add .rdx (.mem (at_ .rdi (4 * 2))), .alu32 .add .r8 (.mem (at_ .rdi (4 * 3))),
    .alu32 .add .r9 (.mem (at_ .rdi (4 * 4))), .alu32 .add .r10 (.mem (at_ .rdi (4 * 5))),
    .alu32 .add .r11 (.mem (at_ .rdi (4 * 6))), .alu32 .add .r12 (.mem (at_ .rdi (4 * 7))),
    .store32 (at_ .rdi (4 * 0)) .rax, .store32 (at_ .rdi (4 * 1)) .rbx,
    .store32 (at_ .rdi (4 * 2)) .rdx, .store32 (at_ .rdi (4 * 3)) .r8,
    .store32 (at_ .rdi (4 * 4)) .r9, .store32 (at_ .rdi (4 * 5)) .r10,
    .store32 (at_ .rdi (4 * 6)) .r11, .store32 (at_ .rdi (4 * 7)) .r12] := by
  decide

theorem vars0 (s : State) (v : HashValue) : Vars 0 s v ↔
    s.gpr .rax = v[0].setWidth 64 ∧ s.gpr .rbx = v[1].setWidth 64 ∧
    s.gpr .rdx = v[2].setWidth 64 ∧ s.gpr .r8 = v[3].setWidth 64 ∧
    s.gpr .r9 = v[4].setWidth 64 ∧ s.gpr .r10 = v[5].setWidth 64 ∧
    s.gpr .r11 = v[6].setWidth 64 ∧ s.gpr .r12 = v[7].setWidth 64 := Iff.rfl

theorem load_ok {s₀ : State} (hp : PreN 112 s₀) {s : State} (hrdi : s.gpr .rdi = st s₀)
    (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    WP isa (.block load) s fun s₁ =>
      Vars 0 s₁ (stateAt s.mem (st s₀)) ∧ (∀ r ∈ pubRegs, s₁.gpr r = s.gpr r) ∧
      s₁.rd = s.rd ∧ s₁.wr = s.wr ∧ s₁.mem = s.mem := by
  have hin : ∀ k : Nat, k < 8 →
      InRegions (s.rd ++ s.wr) (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hrd, hwr]; exact fun k hk => hp.in_state hk
  apply WP.of_runBlock
  rw [load_eq]
  have h0 := hin 0 (by decide); have h1 := hin 1 (by decide); have h2 := hin 2 (by decide)
  have h3 := hin 3 (by decide); have h4 := hin 4 (by decide); have h5 := hin 5 (by decide)
  have h6 := hin 6 (by decide); have h7 := hin 7 (by decide)
  simp only [vars0, runBlock_cons, runStep_some,
    runBlock_nil, exec, readSrc32, isa, ea_at,
    State.load32, State.setReg32, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg,
    RegUpd.rd_setReg, RegUpd.wr_setReg,
    not_false_eq_true, reduceCtorEq, hrdi, h0, h1, h2, h3, h4, h5, h6, h7, ite_true,
    Option.map_some, Option.some.injEq, exists_eq_left']
  simp only [stateAt_get _ _ (show 0 < 8 by decide), stateAt_get _ _ (show 1 < 8 by decide),
    stateAt_get _ _ (show 2 < 8 by decide), stateAt_get _ _ (show 3 < 8 by decide),
    stateAt_get _ _ (show 4 < 8 by decide), stateAt_get _ _ (show 5 < 8 by decide),
    stateAt_get _ _ (show 6 < 8 by decide), stateAt_get _ _ (show 7 < 8 by decide)]
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, fun r hr => ?_,
    trivial, trivial, trivial⟩
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp only [RegUpd.gpr_setReg_of_ne, not_false_eq_true, reduceCtorEq]

/-- Eight 32-bit words written to consecutive addresses. -/
def writeState (m : Mem) (p : Addr) (v : HashValue) : Mem :=
  ((((((((m.writeW (p + BitVec.ofInt 64 ((4 * 0 : Nat) : Int)) v[0]).writeW
    (p + BitVec.ofInt 64 ((4 * 1 : Nat) : Int)) v[1]).writeW
    (p + BitVec.ofInt 64 ((4 * 2 : Nat) : Int)) v[2]).writeW
    (p + BitVec.ofInt 64 ((4 * 3 : Nat) : Int)) v[3]).writeW
    (p + BitVec.ofInt 64 ((4 * 4 : Nat) : Int)) v[4]).writeW
    (p + BitVec.ofInt 64 ((4 * 5 : Nat) : Int)) v[5]).writeW
    (p + BitVec.ofInt 64 ((4 * 6 : Nat) : Int)) v[6]).writeW
    (p + BitVec.ofInt 64 ((4 * 7 : Nat) : Int)) v[7])

set_option simprocs false in
theorem stateAt_writeState (m : Mem) (p : Addr) (v : HashValue) : stateAt (writeState m p v) p = v := by
  apply stateAt_eq
  intro k hk
  simp only [writeState]
  rcases (by bdd_omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with h | h | h | h | h | h | h | h <;> subst h <;>
  simp (config := {decide := true}) only [Mem.readW_writeW_self32, readW_writeW_word]

theorem frame_writeState {s₀ : State} {m m' : Mem} (h : Frame [stR s₀] m m') (v : HashValue) :
    Frame [stR s₀] m (writeState m' (st s₀) v) := by
  have c : ∀ k, k < 8 → (stR s₀).Contains (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) (32 / 8) :=
    fun k hk => contains_offset' (by bdd_omega) (by bdd_omega)
  simp only [writeState]
  refine (((((((h.writeW ?_ _ (c 0 ?_)).writeW ?_ _ (c 1 ?_)).writeW ?_ _ (c 2 ?_)).writeW ?_ _
    (c 3 ?_)).writeW ?_ _ (c 4 ?_)).writeW ?_ _ (c 5 ?_)).writeW ?_ _ (c 6 ?_)).writeW ?_ _ (c 7 ?_) <;>
  simp

theorem update_ok {s₀ : State} (hp : PreN 112 s₀) {s : State} (V H : HashValue) (hv : Vars 0 s V)
    (hrdi : s.gpr .rdi = st s₀) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr)
    (hH : ∀ k : Nat, (hk : k < 8) →
      s.mem.readW (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 = H[k]) :
    WP isa (.block update) s fun s' =>
      s'.mem = writeState s.mem (st s₀) (Vector.zipWith (· + ·) V H) ∧
      (∀ r ∈ pubRegs, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hin : ∀ k : Nat, k < 8 →
      InRegions (s.rd ++ s.wr) (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hrd, hwr]; exact fun k hk => hp.in_state hk
  have hout : ∀ k : Nat, k < 8 →
      InRegions s.wr (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hwr]; exact fun k hk => hp.out_state hk
  have i0 := hin 0 (by decide); have i1 := hin 1 (by decide); have i2 := hin 2 (by decide)
  have i3 := hin 3 (by decide); have i4 := hin 4 (by decide); have i5 := hin 5 (by decide)
  have i6 := hin 6 (by decide); have i7 := hin 7 (by decide)
  have o0 := hout 0 (by decide); have o1 := hout 1 (by decide); have o2 := hout 2 (by decide)
  have o3 := hout 3 (by decide); have o4 := hout 4 (by decide); have o5 := hout 5 (by decide)
  have o6 := hout 6 (by decide); have o7 := hout 7 (by decide)
  have m0 := hH 0 (by decide); have m1 := hH 1 (by decide); have m2 := hH 2 (by decide)
  have m3 := hH 3 (by decide); have m4 := hH 4 (by decide); have m5 := hH 5 (by decide)
  have m6 := hH 6 (by decide); have m7 := hH 7 (by decide)
  rw [vars0] at hv
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hv
  apply WP.of_runBlock
  rw [update_eq]
  simp only [runBlock_cons, runStep_some,
    runBlock_nil, exec, execAlu32, readSrc32,
    isa, ea_at, State.load32, State.store32, State.setReg32, RegUpd.gpr_setReg_self,
    RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags,
    not_false_eq_true, reduceCtorEq, hrdi, i0, i1, i2, i3,
    i4, i5, i6, i7, o0, o1, o2, o3, o4, o5, o6, o7,
    m0, m1, m2, m3, m4, m5, m6, m7, v0, v1, v2, v3, v4, v5, v6, v7, ite_true,
    RegUpd.setWidth_setWidth_32,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, trivial, trivial⟩
  · simp only [writeState, Vector.getElem_zipWith]
  · intro r hr
    simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp only [RegUpd.gpr_setReg_of_ne, RegUpd.gpr_arithFlags, not_false_eq_true, reduceCtorEq]

theorem advance_ok (s : State) {c : BitVec 64} (hc : (s.xmm .xmm2).extractLsb' 0 64 = c) :
    WP isa (.block advance) s fun s' =>
      s'.mem = s.mem ∧ s'.gpr .rsi = s.gpr .rsi + 64 ∧
      s'.zf = some (c - 1 == 0) ∧ (s'.xmm .xmm2).extractLsb' 0 64 = c - 1 ∧
      s'.gpr .rdi = s.gpr .rdi ∧ s'.gpr .rcx = s.gpr .rcx ∧ s'.gpr .rsp = s.gpr .rsp ∧
      s'.gpr .rbp = s.gpr .rbp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  have e64 : BitVec.signExtend 64 (64 : BitVec 32) = 64 := by decide
  have e1 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  simp only [advance, T0, runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, execAlu, readSrc, isa,
    RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm, RegUpd.zf_setXmm,
    RegUpd.xmm_setXmm_self, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg,
    RegUpd.xmm_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags,
    RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.xmm_arithFlags, RegUpd.zf_setReg, RegUpd.zf_arithFlags,
    not_false_eq_true, reduceCtorEq, hc, e64, e1, Option.bind_some, Option.some.injEq,
    exists_eq_left', BitVec.extractLsb'_append_eq_right, and_self]

theorem saved_frame {s₀ : State} (hp : PreN 112 s₀) {m m' : Mem} (h : Saved s₀ m)
    (hf : Frame [winRegion (scr s₀)] m m' ∨ Frame [stR s₀] m m') : Saved s₀ m' := by
  rcases hf with hf | hf <;> refine Spill.Saved.frame h hf fun p hp' r hr => ?_ <;>
    rw [List.mem_singleton.mp hr] <;> have := saved_bound p hp'
  · exact Offset.disjoint_base _ (by bdd_omega) (by bdd_omega)
  · exact Region.Disjoint.sub_left hp.st_scr.symm (Offset.sub_base _ (by bdd_omega))

theorem compressBlocks_succ (H : HashValue) (m : Mem) (p : Addr) (i : Nat) :
    compressBlocks H m p (i + 1) =
      compress (compressBlocks H m p i) (blockAt m (p + BitVec.ofNat 64 (64 * i))) := by
  simp [compressBlocks, List.range_succ, List.foldl_append]

theorem blk_word {s₀ : State} (i t : Nat) (ht : t < 16) :
    bswap32 (s₀.mem.readW (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) =
      W (blk s₀ i) t := by
  rw [W_lt _ ht, bswap32_readW, ofInt_natCast]
  simp only [blk, blockAt, parseBlock]
  rw [show blkAddr s₀ i + BitVec.ofNat 64 (4 * t) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 1) from
      Offset.add_add _ _ 1,
    show blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 1) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 2) from
      Offset.add_add _ _ 1,
    show blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 2) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 3) from
      Offset.add_add _ _ 1]

theorem win_sub (p : Addr) : Region.Sub (winRegion p) ⟨p, 112⟩ := Region.sub_prefix (by bdd_omega)

/-- The state's new value, and the step to the next block, after the rounds have
left the working variables `V` in the registers. -/
theorem tail_ok {s₀ : State} (hp : PreN 112 s₀) {i : Nat} (hi : i < nb s₀) {s s₂ : State}
    (hL : LInv s₀ i s) (V : HashValue) (hv : Vars 0 s₂ V) (hpub : ∀ r ∈ pubRegs, s₂.gpr r = s.gpr r)
    (hx : s₂.xmm .xmm2 = s.xmm .xmm2) (hrd : s₂.rd = s.rd) (hwr : s₂.wr = s.wr)
    (hf : Frame [winRegion (scr s₀)] s.mem s₂.mem) :
    WP isa (.block (update ++ advance)) s₂ fun s₃ =>
      s₃.gpr .rdi = st s₀ ∧ s₃.gpr .rcx = scr s₀ ∧ s₃.gpr .rsp = s₀.gpr .rsp ∧
      s₃.gpr .rbp = s₀.gpr .rbp ∧ s₃.gpr .rsi = blkAddr s₀ i + 64 ∧ s₃.rd = s₀.rd ∧ s₃.wr = s₀.wr ∧
      s₃.mem = writeState s₂.mem (st s₀) (Vector.zipWith (· + ·) V (stateAt s.mem (st s₀))) ∧
      s₃.zf = some (BitVec.ofNat 64 (nb s₀ - (i + 1)) == 0) ∧
      (s₃.xmm .xmm2).extractLsb' 0 64 = BitVec.ofNat 64 (nb s₀ - (i + 1)) := by
  have hst : ∀ r' ∈ [winRegion (scr s₀)], (stR s₀).Disjoint r' := by
    simpa using Region.Disjoint.sub_right hp.st_scr (win_sub _)
  rw [WP.block_append_iff]
  refine WP.mono (WP.xKeep (x := .xmm2) (by decide) (update_ok hp V (stateAt s.mem (st s₀)) hv
    ((hpub .rdi (by decide)).trans hL.rdi) (hrd.trans hL.rd) (hwr.trans hL.wr) fun k hk => ?_))
    fun sᵤ ⟨⟨hmᵤ, hpubᵤ, hrdᵤ, hwrᵤ⟩, hxᵤ⟩ => ?_
  · rw [hf.readW (contains_offset' (by bdd_omega) (by bdd_omega)) hst (by decide),
      stateAt_get _ _ hk]
  have pub : ∀ r ∈ pubRegs, sᵤ.gpr r = s.gpr r := fun r hr => (hpubᵤ r hr).trans (hpub r hr)
  refine WP.mono (advance_ok sᵤ (by rw [hxᵤ, hx, hL.left])) fun s₃ h₃ => ?_
  rw [show BitVec.ofNat 64 (nb s₀ - i) - 1 = BitVec.ofNat 64 (nb s₀ - (i + 1)) by
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Offset.ofNat_sub_ofNat (by bdd_omega),
      Nat.sub_sub]] at h₃
  obtain ⟨hm₃, hrsi₃, hzf₃, hx₃, hrdi₃, hrcx₃, hrsp₃, hrbp₃, hrd₃, hwr₃⟩ := h₃
  exact ⟨hrdi₃.trans ((pub .rdi (by decide)).trans hL.rdi), hrcx₃.trans ((pub .rcx (by decide)).trans hL.rcx),
    hrsp₃.trans ((pub .rsp (by decide)).trans hL.rsp), hrbp₃.trans ((pub .rbp (by decide)).trans hL.rbp),
    by rw [hrsi₃, pub .rsi (by decide), hL.rsi], hrd₃.trans (hrdᵤ.trans (hrd.trans hL.rd)),
    hwr₃.trans (hwrᵤ.trans (hwr.trans hL.wr)), hm₃.trans hmᵤ, hzf₃, hx₃⟩

/-- What the memory holds after a block. -/
theorem tail_mem {s₀ : State} (hp : PreN 112 s₀) {m m₂ : Mem} (V : HashValue)
    (hm : Frame [stR s₀, scrRN s₀ 112] s₀.mem m) (hs : Saved s₀ m)
    (hf : Frame [winRegion (scr s₀)] m m₂) :
    Frame [stR s₀, scrRN s₀ 112] s₀.mem (writeState m₂ (st s₀) V) ∧
    stateAt (writeState m₂ (st s₀) V) (st s₀) = V ∧
    Saved s₀ (writeState m₂ (st s₀) V) := by
  have hw : Frame [stR s₀] m₂ (writeState m₂ (st s₀) V) := frame_writeState (Frame.refl _ _) V
  refine ⟨(hm.trans (hf.sub fun r hr => ⟨scrRN s₀ 112, by simp, ?_⟩)).trans
      (hw.sub fun r hr => ⟨r, by simp [List.mem_singleton.mp hr], fun _ h => h⟩),
    stateAt_writeState m₂ (st s₀) V, saved_frame hp (saved_frame hp hs (.inl hf)) (.inr hw)⟩
  rw [List.mem_singleton.mp hr]; exact win_sub _

theorem body_ok {s₀ : State} (hp : PreN 112 s₀) {i : Nat} (hi : i < nb s₀) {s : State}
    (hL : LInv s₀ i s) :
    WP isa body s fun s' =>
      (eval .ne s' = some false ∧ Common s₀ (nb s₀) s') ∨
      (eval .ne s' = some true ∧ i + 1 < nb s₀ ∧ LInv s₀ (i + 1) s') := by
  -- the hash value loaded
  refine WP.seq (WP.mono (WP.xKeep (x := .xmm2) (by decide) (load_ok hp hL.rdi hL.rd hL.wr))
    fun sE ⟨⟨hvE, hpubE, hrdE', hwrE', hmE⟩, hcE⟩ => ?_)
  have hrdE : sE.rd = s₀.rd := hrdE'.trans hL.rd
  have hwrE : sE.wr = s₀.wr := hwrE'.trans hL.wr
  have hrsiE : sE.gpr .rsi = blkAddr s₀ i := (hpubE .rsi (by decide)).trans hL.rsi
  have hrcxE : sE.gpr .rcx = scr s₀ := (hpubE .rcx (by decide)).trans hL.rcx
  have hwin : ∀ r' ∈ [winRegion (scr s₀)], (blR s₀).Disjoint r' := by
    simpa using Region.Disjoint.sub_right hp.blk_scr (win_sub _)
  have hblk : ∀ m, Frame [winRegion (scr s₀)] sE.mem m → ∀ t : Nat, t < 16 →
      bswap32 (m.readW (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W (blk s₀ i) t := by
    intro m hm t ht
    rw [hm.readW (hp.blk_contains hi ht) hwin (by decide), hmE,
      hL.frame.readW (hp.blk_contains hi ht) (by simpa using ⟨hp.blk_st, hp.blk_scr⟩) (by decide)]
    exact blk_word i t ht
  -- the first sixteen rounds
  refine WP.seq (WP.mono (first_ok _ (blk s₀ i) _ (scr s₀) sE hrsiE hrcxE
    (by rw [hrdE, hwrE]; exact hp.in_slot) (by rw [hwrE]; exact hp.out_slot)
    (fun t ht => by rw [hrdE, hwrE]; exact hp.in_blk hi ht) hblk hvE 16 (Nat.le_refl _))
    fun sF ⟨hvF, hpubF, hWF⟩ => ?_)
  -- the loop
  refine WP.seq (WP.mono (WP.xKeep (x := .xmm2) (by decide) (toLoop_ok sF))
    fun sL ⟨⟨hrsiL, hgL, hx1L, hmL, hrdL, hwrL⟩, hcL⟩ => ?_)
  have hrdL' : sL.rd = s₀.rd := by rw [hrdL, hWF.rd, hrdE]
  have hwrL' : sL.wr = s₀.wr := by rw [hwrL, hWF.wr, hwrE]
  have hpubL : ∀ r ∈ pubRegs, r ≠ .rsi → sL.gpr r = sE.gpr r := fun r hr h => (hgL r h).trans (hpubF r hr)
  refine WP.seq (WP.mono (loop_ok (stateAt s.mem (st s₀)) (blk s₀ i) (scr s₀) sL sL
    ((hpubL .rcx (by decide) (by decide)).trans hrcxE)
    (by rw [hwrL']; exact hp.out_slot) (by rw [hrdL', hwrL']; exact hp.in_slot)
    (vars0_of (vars16.mp hvF) hgL) (fun _ _ _ => rfl) hrsiL
    ⟨rfl, rfl, rfl, rfl, Frame.refl _ _, hmL ▸ hWF.win⟩) fun sR ⟨hvR, hpubR, hWR⟩ => ?_)
  -- the pointers back, the state's new value and the next block
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (WP.xKeep (x := .xmm2) (by decide) (leave_ok sR))
    fun s₂ ⟨⟨hrsi₂, hg₂, hm₂, hrd₂, hwr₂⟩, hc₂⟩ => ?_
  have hf₂ : Frame [winRegion (scr s₀)] s.mem s₂.mem := by
    rw [hm₂, ← hmE]; exact hWF.frame.trans (hmL ▸ hWR.frame)
  have hpub₂ : ∀ r ∈ pubRegs, s₂.gpr r = s.gpr r := by
    intro r hr
    by_cases h₂ : r = .rsi
    · rw [h₂, hrsi₂, hWR.xmm, hx1L, hpubF .rsi (by decide)]; exact hpubE .rsi (by decide)
    rw [hg₂ r h₂, hpubR r hr h₂, hpubL r hr h₂, hpubE r hr]
  refine WP.mono (tail_ok hp hi hL _ (vars0_of hvR hg₂) hpub₂
    (by rw [hc₂, hWR.xmm, hcL, hWF.xmm, hcE])
    (by rw [hrd₂, hWR.rd, hrdL', hL.rd]) (by rw [hwr₂, hWR.wr, hwrL', hL.wr]) hf₂) fun s₃ h₃ => ?_
  obtain ⟨hrdi, hrcx, hrsp, hrbp, hrsi, hrd, hwr, hm, hzf, hx⟩ := h₃
  obtain ⟨hF, hS, hV⟩ := tail_mem hp _ hL.frame hL.saved hf₂
  rw [← hm] at hF hS hV
  have hcommon : Common s₀ (i + 1) s₃ := by
    refine ⟨hrdi, hrcx, hrsp, hrbp, hrd, hwr, hF, ?_, hV⟩
    rw [hS, compressBlocks_succ, ← hL.state]
    rfl
  have hev : eval .ne s₃ = some (!(BitVec.ofNat 64 (nb s₀ - (i + 1)) == 0)) := by
    simp [eval, hzf]
  by_cases hlast : i + 1 = nb s₀
  · left
    refine ⟨by rw [hev, hlast]; simp, hlast ▸ hcommon⟩
  · right
    have hne : nb s₀ - (i + 1) ≠ 0 := by bdd_omega
    refine ⟨?_, by bdd_omega, { hcommon with rsi := ?_, left := ?_ }⟩
    · rw [hev]
      have := hp.nb_lt
      have h0 : BitVec.ofNat 64 (nb s₀ - (i + 1)) ≠ 0 := by
        intro h
        have h' := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by bdd_omega)] at h'
        exact hne h'
      simpa using h0
    · rw [hrsi]
      exact (Offset.add_add _ _ 64).trans
        (congrArg (bp s₀ + ·) (congrArg (BitVec.ofNat 64) (by bdd_omega)))
    · exact hx

/-! ## Prologue and epilogue -/

/-- The memory after the prologue. -/
abbrev saveMem (s₀ : State) : Mem := Spill.saveMem s₀.mem (scr s₀) s₀.gpr saved

theorem save_ok {s₀ : State} (hp : PreN 112 s₀) :
    WP isa (.block (save ++ ([.xop (.movq .xmm2 .rdx), .alu .test .rdx (.reg .rdx)] : List Instr))) s₀ fun s₁ =>
      s₁.gpr = s₀.gpr ∧ s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr ∧ s₁.mem = saveMem s₀ ∧
      s₁.zf = some (s₀.gpr .rdx &&& s₀.gpr .rdx == 0) ∧
      (s₁.xmm .xmm2).extractLsb' 0 64 = s₀.gpr .rdx := by
  rw [WP.block_append_iff]
  refine WP.mono (Spill.save_ok .rcx saved s₀ fun p hp' => ?_) fun s₁ ⟨hg, hrd, hwr, hm⟩ => ?_
  · have := saved_bound p hp'
    exact ⟨scrRN s₀ 112, by simp [hp.wr], Offset.contains_base _ (by bdd_omega) (by bdd_omega)⟩
  · apply WP.of_runBlock
    refine ⟨_, rfl, hg, hrd, hwr, hm, ?_, ?_⟩
    · show some (s₁.gpr .rdx &&& s₁.gpr .rdx == 0) = _
      rw [hg]
    · show (((0 : BitVec 64) ++ s₁.gpr .rdx : BitVec 128)).extractLsb' 0 64 = _
      rw [BitVec.extractLsb'_append_eq_right, hg]

theorem saveMem_saved {s₀ : State} : Saved s₀ (saveMem s₀) := Spill.saveMem_saved _ _ _ _ (by decide)

theorem saveMem_frame {s₀ : State} : Frame [scrRN s₀ 112] s₀.mem (saveMem s₀) :=
  Spill.saveMem_frame_base _ _ _ _ (fun p hp => by have := saved_bound p hp; omega_using [this])
    (by decide)

theorem common_zero {s₀ : State} (hp : PreN 112 s₀) {s₁ : State} (hg : s₁.gpr = s₀.gpr)
    (hrd : s₁.rd = s₀.rd) (hwr : s₁.wr = s₀.wr) (hm : s₁.mem = saveMem s₀) : Common s₀ 0 s₁ := by
  refine ⟨by rw [hg], by rw [hg], by rw [hg], by rw [hg], hrd, hwr, ?_, ?_, by rw [hm]; exact saveMem_saved⟩
  · rw [hm]; exact saveMem_frame.sub fun r hr => ⟨r, by simp at hr; simp [hr], fun _ h => h⟩
  · rw [hm]
    apply stateAt_eq
    intro k hk
    rw [saveMem_frame.readW (contains_offset' (off := 4 * k) (len := 32) (by bdd_omega) (by bdd_omega))
      (by simpa using hp.st_scr)
      (by decide), ← stateAt_get _ _ hk]
    rfl

theorem restore_ok {s₀ : State} (hp : PreN 112 s₀) {s : State} (hc : Common s₀ (nb s₀) s) :
    WP isa (.block restore) s fun s' =>
      gprPreserved s₀ s' ∧ Proof.Sha256.compressX86_64.post s₀ s' := by
  have hret : s.mem.readW (s₀.gpr .rsp) 64 = s₀.mem.readW (s₀.gpr .rsp) 64 :=
    hc.frame.readW (Region.contains_self _ _) (by simpa using ⟨hp.ret_st, hp.ret_scr⟩) (by decide)
  refine WP.mono (Spill.restore_ok .rcx saved s₀.gpr s (by decide) (fun p hp' => ?_)
    (by rw [hc.rcx]; exact hc.saved)) fun s' ⟨h₁, h₂, hm, _⟩ => ?_
  · have := saved_bound p hp'
    rw [hc.rcx, hc.rd, hc.wr]
    exact ⟨scrRN s₀ 112, by simp [hp.wr], Offset.contains_base _ (by bdd_omega) (by bdd_omega)⟩
  · exact ⟨⟨Spill.calleeSaved_fp h₁ h₂ (by decide) hc.rsp hc.rbp, by rw [hm]; exact hret⟩,
      by show stateAt _ _ = _; rw [hm]; exact hc.state⟩

/-! ## The whole function -/

theorem correct {s₀ : State} (hp : PreN 112 s₀) :
    WP isa compress s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sha256.compressX86_64.post s₀ s' := by
  refine WP.seq (WP.mono (save_ok hp) fun s₁ ⟨hg, hrd, hwr, hm, hzf, hx⟩ => ?_)
  refine WP.seq (WP.mono (Q := Common s₀ (nb s₀)) ?_ fun s₂ hc => restore_ok hp hc)
  have hc₀ := common_zero hp hg hrd hwr hm
  refine WP.ite (s₀.gpr .rdx &&& s₀.gpr .rdx == 0) (by simp [eval, hzf]) (fun h => ?_) (fun h => ?_)
  · have h0 : nb s₀ = 0 := by simp at h; simp [nb, h]
    exact WP.block_nil (M := isa) (h0 ▸ hc₀)
  · have hpos : 0 < nb s₀ := by
      simp only [BitVec.and_self, beq_eq_false_iff_ne, ne_eq] at h
      exact Nat.pos_of_ne_zero fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    let Inv : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i < nb s₀ ∧ LInv s₀ i s
    have hstep : ∀ m s, Inv m s → WP isa body s (fun s' =>
        (eval .ne s' = some false ∧ Common s₀ (nb s₀) s') ∨
        (eval .ne s' = some true ∧ ∃ m' < m, Inv m' s')) := by
      rintro m s ⟨i, rfl, hi, hL⟩
      refine WP.mono (body_ok hp hi hL) fun s' h => ?_
      rcases h with ⟨he, hc⟩ | ⟨he, hi', hL'⟩
      · exact .inl ⟨he, hc⟩
      · exact .inr ⟨he, nb s₀ - (i + 1), by bdd_omega, i + 1, rfl, hi', hL'⟩
    have hL₀ : LInv s₀ 0 s₁ :=
      { hc₀ with
        rsi := by rw [hg]; simp [blkAddr]
        left := by rw [hx]; simp [nb] }
    exact WP.loop (M := isa) Inv hstep (nb s₀) s₁ ⟨0, rfl, hpos, hL₀⟩

/-- A state satisfying the precondition (with no blocks). -/
def satState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rcx => 0x3000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x2000, 0⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x3000, 560⟩]

/-- The compression function, verified with the 112 bytes of scratch space it
uses. -/
theorem compress_verified112 :
    Verified X86_64.target Impl.Sha256.X86_64.compress (Proof.Sha256.compressX86_64S 112) := by
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨t, s', he, h⟩ := correct (preN_of 112 s hs)
    exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he h.1, h.2⟩
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.mdStart 32 112)
      (fun _ _ ⟨_, w₁, d₁, _⟩ ⟨_, w₂, d₂, _⟩ ⟨h1, h2, h3, h4⟩ =>
        X86_64.Taint.agree_mdStart (by decide) (by decide) w₁ d₁ w₂ d₂ h1 h2 h3 h4) (by taint_decide)
  · refine ⟨{ satState with wr := [⟨0x1000, 32⟩, ⟨0x3000, 112⟩] }, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact Offset.disjoint_of_le (by decide) (by decide)
    | exact Region.Disjoint.symm (Offset.disjoint_of_le (by decide) (by decide))

/-- A compression function verified with `a` bytes of scratch space is with
any `b ≥ a` (`Verified.widen`: it runs as it does with `a`). -/
theorem compressS_widen {c : Prog isa} {a b : Nat}
    (h : Verified X86_64.target c (Proof.Sha256.compressX86_64S a)) (hab : a ≤ b)
    (hsat : ∃ s, (Proof.Sha256.compressX86_64S b).pre s) :
    Verified X86_64.target c (Proof.Sha256.compressX86_64S b) :=
  Verified.widen h (fun s => [⟨s.gpr .rdi, 32⟩, ⟨s.gpr .rcx, a⟩])
    (fun _ ⟨h₁, _, h₃, h₄, h₅, h₆, h₇⟩ => ⟨h₁, rfl, h₃.sub_right (Region.sub_prefix hab), h₄,
      h₅.sub_right (Region.sub_prefix hab), h₆, h₇.sub_right (Region.sub_prefix hab)⟩)
    (fun _ ⟨_, h₂, _⟩ => h₂ ▸ .cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, hab⟩ .nil))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) hsat

/-- A state satisfying the precondition with `vg_sha256_compress`'s 560 bytes
of scratch space. -/
theorem compressS_sat560 : ∃ s, (Proof.Sha256.compressX86_64S 560).pre s := by
  refine ⟨satState, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact Offset.disjoint_of_le (by decide) (by decide)
    | exact Region.Disjoint.symm (Offset.disjoint_of_le (by decide) (by decide))

/-- A state satisfying the precondition with no scratch space. -/
theorem compressS_sat0 : ∃ s, (Proof.Sha256.compressX86_64S 0).pre s := by
  refine ⟨{ satState with wr := [⟨0x1000, 32⟩, ⟨0x3000, 0⟩] }, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact Offset.disjoint_of_le (by decide) (by decide)
    | exact Region.Disjoint.symm (Offset.disjoint_of_le (by decide) (by decide))

/-- `compress_verified112` with the scratch space of `vg_sha256_compress`'s
contract, which every implementation is verified with. -/
theorem compress_verified :
    Verified X86_64.target Impl.Sha256.X86_64.compress Proof.Sha256.compressX86_64 :=
  compressS_widen compress_verified112 (by decide) compressS_sat560

end VG.Proof.Sha256.X86_64
