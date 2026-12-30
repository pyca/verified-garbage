module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Spec.Rc4.Contract
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Rc4.X86_64.Lit
import VerifiedGarbage.Proof.Rc4.Qword
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.StraightX
import VerifiedGarbage.Proof.Framework.X86_64.Sse
public import VerifiedGarbage.Impl.Rc4.X86_64
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Spec.Rc4.Contract
meta import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.Proof.Rc4.X86_64.Lit
meta import VerifiedGarbage.Impl.Rc4.X86_64
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Rc4.Stream
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Rc4.Table
meta import VerifiedGarbage.Proof.Rc4.Stream
meta import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Rc4.Table
public import VerifiedGarbage.Proof.Rc4.Memory
meta import VerifiedGarbage.Proof.Rc4.Memory
public import VerifiedGarbage.Proof.Rc4.Identity
public import VerifiedGarbage.Proof.Rc4.Schedule
public import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.TCB.Mem
public import Init.Data.BitVec.Basic
public import VerifiedGarbage.TCB.X86_64.State
meta import VerifiedGarbage.Proof.Rc4.Identity
meta import VerifiedGarbage.Proof.Rc4.Schedule
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.TCB.Mem
meta import Init.Data.BitVec.Basic
meta import VerifiedGarbage.TCB.X86_64.State

/-! ### `Rc4.X86_64.Schedule`, which only this module used -/

section

/-! # RC4 on x86-64: the table's lookup and replacement, a row of sixteen bytes at a time -/

@[expose] public section

namespace VG.Proof.Rc4.X86_64
open VG VG.X86_64 VG.Impl.Rc4.X86_64 VG.Proof.Rc4
open VG.Proof.MlKem.X86_64 (Keep WP.keep sx_ofNat)

theorem eaAt (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d := by
  simp only [State.ea, at_]
  congr 1

theorem eaIdx (s : State) (b i : Reg) : s.ea (atIdx b i) = s.gpr b + s.gpr i := by
  simp only [State.ea, atIdx]
  rw [show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.mul_one, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

theorem sx (n : Nat) (h : n < 2 ^ 31 := by decide) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := sx_ofNat h

theorem byte_addr (b : Byte) : b.setWidth 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- Steps a block of the RC4 code, from a state whose accesses the hypotheses permit. -/
syntax "rrun" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rrun) => `(tactic| rrun [])
  | `(tactic| rrun [$ls,*]) => `(tactic| (
      try unfold imm at *
      xrun [BitVec.xor_self, BitVec.setWidth_zero, eaAt, eaIdx, sx 0, sx 1, sx 16, sx 255, sx 256, List.cons_append,
        List.nil_append, $ls,*]))

/-! ## Bytes of a vector -/

theorem byte_ofBytes (f : Nat → BitVec 8) {i : Nat} (hi : i < 16) : byte (ofBytes f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  exact getLsbD_ofBytes f hi hr

theorem eq_ofBytes {v : BitVec 128} {f : Nat → BitVec 8} (h : ∀ i < 16, byte v i = f i) : v = ofBytes f := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hb := congrArg (·.getLsbD (j % 8)) (h (j / 8) (by omega_using [hj]))
  have hr : j % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and] at hb
  rw [show j = 8 * (j / 8) + j % 8 by omega_using [], getLsbD_ofBytes f (by omega_using [hj]) hr]
  exact hb

theorem byte_and (a b : BitVec 128) (i : Nat) : byte (a &&& b) i = byte a i &&& byte b i := BitVec.extractLsb'_and ..
theorem byte_or (a b : BitVec 128) (i : Nat) : byte (a ||| b) i = byte a i ||| byte b i := BitVec.extractLsb'_or ..
theorem byte_xor (a b : BitVec 128) (i : Nat) : byte (a ^^^ b) i = byte a i ^^^ byte b i := BitVec.extractLsb'_xor ..

theorem byte_readW (m : Mem) (a : Addr) {i : Nat} (hi : i < 16) :
    byte (m.readW a 128) i = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a (n := 16) hi]
  simp only [byte, Mem.readW]
  rfl

/-- The byte `b` in every lane. -/
def all (b : Byte) : BitVec 128 := ofBytes fun _ => b

theorem splat_eq : ∀ b : Byte,
    shufDwords ((0 : BitVec 64) ++ (BitVec.ofInt 32 (((b.setWidth 64).setWidth 32).toInt * (0x01010101 : BitVec 32).toInt)).setWidth 64) 0 = all b := by
  decide +kernel

/-- The numbers of row `k`'s bytes. -/
def nums (k : Nat) : BitVec 128 := ofBytes fun i => BitVec.ofNat 8 (16 * k + i)

/-- The lane of the byte `n` with `c` in it, once rows `0, …, k - 1` are visited. -/
def hit (n : Nat) (c : Byte) (k : Nat) : BitVec 128 :=
  ofBytes fun i => if n < 16 * k ∧ n % 16 = i then c else 0

theorem nums_succ (k : Nat) : XBinOp.eval .paddb (nums k) (all 16) = nums (k + 1) := by
  apply eq_ofBytes; intro i hi
  rw [show XBinOp.eval .paddb (nums k) (all 16) = ofBytes (fun i => byte (nums k) i + byte (all 16) i) from rfl,
    byte_ofBytes _ hi, nums, all, byte_ofBytes _ hi, byte_ofBytes _ hi]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (16 : Byte).toNat = 16 from rfl]
  omega_using []

/-- The mask of row `k`: all ones in the lane of the byte `idx`. -/
theorem mask_byte (idx : Byte) {k i : Nat} (hk : k < 16) (hi : i < 16) (y : Byte) :
    byte (XBinOp.eval .pcmpeqb (nums k) (all idx)) i &&& y = if 16 * k + i = idx.toNat then y else 0 := by
  rw [show XBinOp.eval .pcmpeqb (nums k) (all idx) =
      ofBytes (fun i => if byte (nums k) i = byte (all idx) i then 0xFF else 0) from rfl,
    byte_ofBytes _ hi, nums, all, byte_ofBytes _ hi, byte_ofBytes _ hi]
  have h : BitVec.ofNat 8 (16 * k + i) = idx ↔ 16 * k + i = idx.toNat := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk, hi])]
  simp only [h]
  split
  · exact BitVec.allOnes_and
  · exact BitVec.zero_and

theorem hit_zero (n : Nat) (c : Byte) : hit n c 0 = 0 := by
  simp only [hit, Nat.mul_zero, Nat.not_lt_zero, false_and, ite_false]
  decide

theorem hit_succ (n : Nat) (c : Byte) (k : Nat) (v : BitVec 128)
    (h : ∀ i < 16, byte v i = if 16 * k + i = n then c else 0) : hit n c k ||| v = hit n c (k + 1) := by
  apply eq_ofBytes; intro i hi
  rw [byte_or, h i hi, hit, byte_ofBytes _ hi]
  by_cases h1 : 16 * k + i = n
  · rw [ite_eq_right (by omega_using [h1]), ite_eq_left h1, ite_eq_left (by omega_using [h1, hi])]
    exact BitVec.zero_or
  · rw [ite_eq_right h1, BitVec.ofNat_eq_ofNat, BitVec.or_zero]
    by_cases h2 : n < 16 * k ∧ n % 16 = i
    · rw [ite_eq_left h2, ite_eq_left (by omega_using [h2])]
    · rw [ite_eq_right h2, ite_eq_right (by omega_using [h1, h2, hi])]

theorem fold_high (a b : BitVec 64) :
    ((a ++ b : BitVec 128) ||| shufDwords (a ++ b) 0xee).extractLsb' 0 64 = b ||| a := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hs : shufDwords (a ++ b) 0xee = ofDwords (dword (a ++ b) 2) (dword (a ++ b) 3) (dword (a ++ b) 2)
      (dword (a ++ b) 3) := rfl
  rw [hs]
  simp only [ofDwords, dword, BitVec.getLsbD_or, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', Nat.zero_add, hj, decide_true, Bool.true_and]
  congr 1
  by_cases h : j < 32
  · simp only [h, ite_true, decide_true, Bool.true_and, show ¬ 32 * 2 + j < 64 by omega_using [], ite_false,
      show 32 * 2 + j - 64 = j by omega_using []]
  · simp only [h, ite_false, show j - 32 < 32 by omega_using [hj, h], ite_true, decide_true, Bool.true_and,
      show ¬ 32 * 3 + (j - 32) < 64 by omega_using [], show 32 * 3 + (j - 32) - 64 = j by omega_using [h]]

theorem sad_hit {n : Nat} (hn : n < 256) (c : Byte) {q : Nat} (hq : q < 2) :
    sadBytes (hit n c 16) 0 q = if n % 16 / 8 = q then c.setWidth 64 else 0 := by
  have hb (j : Nat) (hj : j < 8) :
      ((if (byte (hit n c 16) (8 * q + j)).ult (byte 0 (8 * q + j)) then
          byte 0 (8 * q + j) - byte (hit n c 16) (8 * q + j)
        else byte (hit n c 16) (8 * q + j) - byte 0 (8 * q + j)).setWidth 64 : BitVec 64) =
        if n % 16 = 8 * q + j then c.setWidth 64 else 0 := by
    have h0 : byte 0 (8 * q + j) = 0#8 := BitVec.extractLsb'_zero ..
    rw [h0, hit, byte_ofBytes _ (by omega_using [hq, hj])]
    simp only [BitVec.ult, BitVec.toNat_zero, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ite_false,
      BitVec.sub_zero, show n < 16 * 16 from hn, true_and]
    split <;> rfl
  simp only [sadBytes]
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide), hb 5 (by decide),
    hb 6 (by decide), hb 7 (by decide)]
  generalize c.setWidth 64 = d
  have hl : n % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize n % 16 = l at hl
  have h2 : ∀ q < 2, ∀ l < 16, ∀ (d : BitVec 64),
      (if l = 8 * q + 0 then d else 0) + (if l = 8 * q + 1 then d else 0) + (if l = 8 * q + 2 then d else 0) +
        (if l = 8 * q + 3 then d else 0) + (if l = 8 * q + 4 then d else 0) + (if l = 8 * q + 5 then d else 0) +
        (if l = 8 * q + 6 then d else 0) + (if l = 8 * q + 7 then d else 0) = if l / 8 = q then d else 0 := by
    intro q _ l _ d
    by_cases h : l / 8 = q
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 8, l = 8 * q + j := ⟨l % 8, Nat.mod_lt _ (by decide), by omega_using [h]⟩
      rw [ite_eq_left h]
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp only [Nat.add_left_cancel_iff, Nat.reduceEqDiff, reduceCtorEq, ↓reduceIte, BitVec.ofNat_eq_ofNat,
          BitVec.add_zero, BitVec.zero_add]
    · have hne (j : Nat) (hj : j < 8) : ¬ l = 8 * q + j := by omega_using [h, hj]
      rw [ite_eq_right h, ite_eq_right (hne 0 (by decide)), ite_eq_right (hne 1 (by decide)),
        ite_eq_right (hne 2 (by decide)), ite_eq_right (hne 3 (by decide)), ite_eq_right (hne 4 (by decide)),
        ite_eq_right (hne 5 (by decide)), ite_eq_right (hne 6 (by decide)), ite_eq_right (hne 7 (by decide))]
      rfl
  exact h2 q hq l hl d

/-- What `found` leaves in `rax`. -/
theorem found_eq {n : Nat} (hn : n < 256) (c : Byte) :
    (XBinOp.eval .psadbw (hit n c 16) 0 ||| shufDwords (XBinOp.eval .psadbw (hit n c 16) 0) 0xee).extractLsb' 0 64 =
      c.setWidth 64 := by
  rw [show XBinOp.eval .psadbw (hit n c 16) 0 = sadBytes (hit n c 16) 0 1 ++ sadBytes (hit n c 16) 0 0 from rfl,
    fold_high, sad_hit hn c (by decide), sad_hit hn c (by decide)]
  have h := Nat.div_lt_of_lt_mul (show n % 16 < 8 * 2 from Nat.mod_lt _ (by decide))
  by_cases h0 : n % 16 / 8 = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega_using [h0])]; exact BitVec.or_zero
  · rw [ite_eq_right h0, ite_eq_left (by omega_using [h0, h])]; exact BitVec.zero_or

/-! ## The rows -/

theorem xmm_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).xmm = s.xmm := rfl
theorem xmm_setFlags (s : State) (c z n o : Option Bool) : (s.setFlags c z n o).xmm = s.xmm := rfl

/-- Steps a block of the scans. -/
syntax "srun" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| srun) => `(tactic| srun [])
  | `(tactic| srun [$ls,*]) => `(tactic| (
      try unfold x at *
      rrun [XOp.exec, VG.X86_64.StraightX.xmm_setXmm, RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm,
        xmm_setReg, xmm_setFlags, State.load128, State.store128, $ls,*]))

/-- Before row `k` of a scan for the byte `idx`. -/
def Rows (s₀ : State) (idx : Byte) (k : Nat) (t : State) : Prop :=
  t.xmm .xmm0 = nums k ∧ t.xmm .xmm1 = all idx ∧ t.xmm .xmm2 = all 16 ∧ t.gpr .r10 = BitVec.ofNat 64 (16 * k) ∧
    t.gpr .rdi = s₀.gpr .rdi ∧ t.rd = s₀.rd ∧ t.wr = s₀.wr

theorem offset_succ (k : Nat) : BitVec.ofNat 64 (16 * k) + 16#64 = BitVec.ofNat 64 (16 * (k + 1)) :=
  (BitVec.ofNat_add ..).symm

theorem start_ok (s : State) (idx : Byte) (h9 : s.gpr .r9 = idx.setWidth 64) :
    WP isa (.block start) s fun t => Rows s idx 0 t ∧ t.xmm .xmm3 = 0 ∧ t.xmm .xmm6 = s.xmm .xmm6 ∧
      t.gpr .r11 = s.gpr .r11 ∧ t.mem = s.mem := by
  unfold start splat Rows
  srun [h9, execImul32Imm]
  exact ⟨splat_eq idx, BitVec.xor_self⟩

/-- Sixteen rows, `I k` before row `k`. -/
theorem rows_loop {body : Prog isa} (I : Nat → State → Prop)
    (step : ∀ k < 16, ∀ s, I k s → WP isa body s fun t => I (k + 1) t ∧
      t.zf = some (BitVec.ofNat 64 (16 * (k + 1)) - BitVec.ofNat 64 256 == 0#64)) (s : State) (h : I 0 s) :
    WP isa (.loop body .ne) s (I 16) := by
  refine WP.loop (M := isa) (fun rem t => ∃ j, j < 16 ∧ rem = 16 - j ∧ I j t) ?_ 16 s ⟨0, by decide, rfl, h⟩
  intro rem t ⟨j, hj, hrem, ht⟩
  refine WP.mono (step j hj t ht) fun u ⟨hu, hz⟩ => ?_
  by_cases hend : j + 1 = 16
  · left
    refine ⟨?_, hend ▸ hu⟩
    simp only [eval, hz, hend, Option.map_some]
    rfl
  · right
    have hnz : BitVec.ofNat 64 (16 * (j + 1)) - BitVec.ofNat 64 256 ≠ 0#64 := by
      intro h0
      have h1 := congrArg BitVec.toNat (BitVec.sub_eq_iff_eq_add.mp h0)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      omega_using [h1, hj, hend]
    refine ⟨?_, 16 - (j + 1), by omega_using [hj, hrem], j + 1, by omega_using [hj, hend], rfl, hu⟩
    simp only [eval, hz, Option.map_some, beq_eq_false_iff_ne.mpr hnz, Bool.not_false]

theorem row_region {rs : List Region} {p : Addr} {k : Nat} (hk : k < 16) (h : InRegions rs p 256) :
    InRegions rs (p + BitVec.ofNat 64 (16 * k)) 16 :=
  region_offset _ _ _ _ _ (by omega_using [hk]) (by omega_using [hk]) h

theorem lookupRow_ok (s₀ s : State) (idx : Byte) {k : Nat} (hk : k < 16)
    (hr : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi) 256) (h : Rows s₀ idx k s) :
    WP isa (.block lookupRow) s fun t => Rows s₀ idx (k + 1) t ∧
      t.xmm .xmm3 = s.xmm .xmm3 ||| (XBinOp.eval .pcmpeqb (nums k) (all idx) &&&
        s.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (16 * k)) 128) ∧ t.mem = s.mem ∧
      t.zf = some (BitVec.ofNat 64 (16 * (k + 1)) - BitVec.ofNat 64 256 == 0#64) := by
  obtain ⟨h0, h1, h2, h10, hdi, hrd, hwr⟩ := h
  have hq := row_region hk hr
  unfold lookupRow nextRow Rows
  srun [h0, h1, h2, h10, hdi, hrd, hwr, hq]
  exact ⟨⟨nums_succ k, offset_succ k⟩, rfl, congrArg (· - 256#64 == 0) (offset_succ k)⟩

theorem found_ok (s : State) (n : Nat) (hn : n < 256) (c : Byte) (h : s.xmm .xmm3 = hit n c 16) :
    WP isa (.block found) s fun t => t.gpr .rax = c.setWidth 64 ∧ t.gpr .r11 = s.gpr .r11 ∧ t.mem = s.mem := by
  unfold found
  srun [h]
  rw [show XBinOp.eval .pxor (s.xmm .xmm4) (s.xmm .xmm4) = 0 from BitVec.xor_self]
  exact found_eq hn c

theorem lookup_core (s : State) (idx : Byte) (h9 : s.gpr .r9 = idx.setWidth 64)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 256) :
    WP isa lookup s fun t =>
      t.gpr .rax = (s.mem (s.gpr .rdi + BitVec.ofNat 64 idx.toNat)).setWidth 64 ∧
      t.mem = s.mem := by
  unfold lookup
  refine WP.seq (WP.mono (start_ok s idx h9) fun t ⟨tr, t3, _, _, tm⟩ => ?_)
  have hloop := rows_loop (body := .block lookupRow) (fun k t => Rows s idx k t ∧
      t.xmm .xmm3 = hit idx.toNat (s.mem (s.gpr .rdi + BitVec.ofNat 64 idx.toNat)) k ∧ t.mem = s.mem)
    (fun k hk u ⟨ur, u3, um⟩ => by
      refine WP.mono (lookupRow_ok s u idx hk hr ur) fun v ⟨vr, v3, vm, vz⟩ => ⟨⟨vr, ?_, vm.trans um⟩, vz⟩
      rw [v3, u3, um]
      refine hit_succ _ _ _ _ fun i hi => ?_
      rw [byte_and, mask_byte idx hk hi, byte_readW _ _ hi, Offset.add_ofNat_add_ofNat]
      split
      · next h => rw [h]
      · rfl)
    t ⟨tr, by rw [t3, hit_zero], tm⟩
  refine WP.seq (WP.mono hloop fun u ⟨_, u3, um⟩ => ?_)
  exact WP.mono (found_ok u _ idx.isLt _ u3) fun v ⟨vax, _, vm⟩ => ⟨vax, vm.trans um⟩

/-! ## The replacement -/

/-- The memory once rows `0, …, k - 1` are stored back, with `v` for the table's byte `n`. -/
def replaced (m : Mem) (p : Addr) (n : Nat) (v : Byte) (k : Nat) : Mem :=
  if n < 16 * k then m.write (p + BitVec.ofNat 64 n) 1 v else m

/-- The bits that a row's store changes. -/
def change (m : Mem) (p : Addr) (idx v : Byte) (k : Nat) : BitVec 128 :=
  XBinOp.eval .pcmpeqb (nums k) (all idx) &&& (m.readW (p + BitVec.ofNat 64 (16 * k)) 128 ^^^ all v)

theorem byte_change (m : Mem) (p : Addr) (idx v : Byte) {k i : Nat} (hk : k < 16) (hi : i < 16) :
    byte (change m p idx v k) i =
      if 16 * k + i = idx.toNat then m (p + BitVec.ofNat 64 (16 * k + i)) ^^^ v else 0 := by
  rw [change, byte_and, mask_byte idx hk hi, byte_xor, byte_readW _ _ hi, Offset.add_ofNat_add_ofNat, all,
    byte_ofBytes _ hi]

theorem at_ofNat {p x : Addr} {n : Nat} (hn : n < 2 ^ 64) : x = p + BitVec.ofNat 64 n ↔ (x - p).toNat = n := by
  constructor
  · intro h; rw [h, Mem.sub_ofNat_toNat p hn]
  · intro h
    rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Row `k` stored back. -/
theorem replaced_succ (m : Mem) (p : Addr) (idx v : Byte) {k : Nat} (hk : k < 16) :
    (replaced m p idx.toNat v k).writeW (p + BitVec.ofNat 64 (16 * k))
      ((replaced m p idx.toNat v k).readW (p + BitVec.ofNat 64 (16 * k)) 128 ^^^
        change (replaced m p idx.toNat v k) p idx v k) = replaced m p idx.toNat v (k + 1) := by
  have hidx := idx.isLt
  funext x
  have hx : x = p + BitVec.ofNat 64 (x - p).toNat := (at_ofNat (x - p).isLt).mpr rfl
  have hoff (i : Nat) (hi : i < 16) : (x - (p + BitVec.ofNat 64 (16 * k))).toNat = i ↔ (x - p).toNat = 16 * k + i := by
    rw [← at_ofNat (by omega_using [hi]), Offset.add_ofNat_add_ofNat, at_ofNat (by omega_using [hi, hk])]
  have hsame (h : ¬ (x - p).toNat = idx.toNat) (k : Nat) : replaced m p idx.toNat v k x = m x := by
    unfold replaced
    split
    · rw [write_byte, ite_eq_right fun h' => h ((at_ofNat (by omega_using [hidx])).mp h')]
    · rfl
  by_cases hd : (x - (p + BitVec.ofNat 64 (16 * k))).toNat < 16
  · have hxi := (hoff _ hd).mp rfl
    rw [show ∀ (m : Mem) (a : Addr) (w : BitVec 128), m.writeW a w x =
        if (x - a).toNat < 16 then byte w (x - a).toNat else m x from fun m a w => by
          simp only [Mem.writeW, Mem.write, byte]; rfl, ite_eq_left hd]
    generalize (x - (p + BitVec.ofNat 64 (16 * k))).toNat = i at hd hxi
    rw [byte_xor, byte_change _ _ _ _ hk hd, byte_readW _ _ hd, Offset.add_ofNat_add_ofNat, ← hxi, ← hx]
    by_cases h : (x - p).toNat = idx.toNat
    · rw [ite_eq_left h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      unfold replaced
      rw [ite_eq_left (by omega_using [h, hxi, hd]), write_byte, ite_eq_left ((at_ofNat (by omega_using [hidx])).mpr h)]
    · rw [ite_eq_right h, hsame h, hsame h]; exact BitVec.xor_zero
  · rw [show ∀ (m : Mem) (a : Addr) (w : BitVec 128), m.writeW a w x =
        if (x - a).toNat < 16 then byte w (x - a).toNat else m x from fun m a w => by
          simp only [Mem.writeW, Mem.write, byte]; rfl, ite_eq_right hd]
    by_cases h : (x - p).toNat = idx.toNat
    · unfold replaced
      have hne : ¬ (16 * k ≤ idx.toNat ∧ idx.toNat < 16 * k + 16) := fun ⟨h1, h2⟩ =>
        hd (((hoff (idx.toNat - 16 * k) (by omega_using [h1, h2])).mpr (by omega_using [h, h1])) ▸
          (by omega_using [h1, h2]))
      by_cases hl : idx.toNat < 16 * k
      · rw [ite_eq_left hl, ite_eq_left (by omega_using [hl])]
      · rw [ite_eq_right hl, ite_eq_right (by omega_using [hl, hne])]
    · rw [hsame h, hsame h]

theorem replaceRow_ok (s₀ s : State) (idx v : Byte) {k : Nat} (hk : k < 16)
    (hw : InRegions s₀.wr (s₀.gpr .rdi) 256) (h : Rows s₀ idx k s) (h6 : s.xmm .xmm6 = all v) :
    WP isa (.block replaceRow) s fun t => Rows s₀ idx (k + 1) t ∧ t.xmm .xmm6 = all v ∧
      t.gpr .r11 = s.gpr .r11 ∧
      t.xmm .xmm3 = s.xmm .xmm3 ||| change s.mem (s₀.gpr .rdi) idx v k ∧
      t.mem = s.mem.writeW (s₀.gpr .rdi + BitVec.ofNat 64 (16 * k))
        (s.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (16 * k)) 128 ^^^ change s.mem (s₀.gpr .rdi) idx v k) ∧
      t.zf = some (BitVec.ofNat 64 (16 * (k + 1)) - BitVec.ofNat 64 256 == 0#64) := by
  obtain ⟨h0, h1, h2, h10, hdi, hrd, hwr⟩ := h
  have hq := row_region hk hw
  have hq' : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (16 * k)) 16 := by
    obtain ⟨r, hr, hc⟩ := hq
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  unfold replaceRow nextRow Rows
  srun [h0, h1, h2, h6, h10, hdi, hrd, hwr, hq, hq']
  exact ⟨⟨nums_succ k, offset_succ k⟩, rfl, rfl, congrArg (· - 256#64 == 0) (offset_succ k)⟩

theorem xor_byte (a b : Byte) : a.setWidth 64 ^^^ b.setWidth 64 = (a ^^^ b).setWidth 64 := by
  rw [BitVec.setWidth_xor]

theorem replace_core (s : State) (idx ii : Byte) (h9 : s.gpr .r9 = idx.setWidth 64)
    (hcx : s.gpr .rcx = ii.setWidth 64) (hw : InRegions s.wr (s.gpr .rdi) 256) :
    WP isa replace s fun t =>
      t.gpr .rax = (s.mem (s.gpr .rdi + BitVec.ofNat 64 idx.toNat)).setWidth 64 ∧
      t.mem = s.mem.write (s.gpr .rdi + BitVec.ofNat 64 idx.toNat) 1
        (s.mem (s.gpr .rdi + BitVec.ofNat 64 ii.toNat)) := by
  have hi : InRegions (s.rd ++ s.wr) (s.gpr .rdi + ii.setWidth 64) 1 := by
    obtain ⟨r, hr, hc⟩ := region_offset _ _ _ ii.toNat 1 (by have := ii.isLt; omega_using [])
      (by have := ii.isLt; omega_using []) hw
    rw [byte_addr]
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  generalize hv : s.mem (s.gpr .rdi + BitVec.ofNat 64 ii.toNat) = v
  have hv' : s.mem (s.gpr .rdi + ii.setWidth 64) = v := by rw [byte_addr]; exact hv
  generalize hb : s.mem (s.gpr .rdi + BitVec.ofNat 64 idx.toNat) = b
  unfold replace
  rw [List.append_assoc]
  refine WP.seq ?_
  rw [← List.append_assoc, WP.block_append_iff]
  have hbefore : WP isa (.block ([.movzx8 .r11 (atIdx .rdi .rcx)] ++ splat .xmm6 .r11)) s fun t =>
      t.xmm .xmm6 = all v ∧ t.gpr .r11 = v.setWidth 64 ∧ t.gpr .r9 = s.gpr .r9 ∧ t.gpr .rdi = s.gpr .rdi ∧
        t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
    unfold splat
    srun [hcx, hi, hv', execImul32Imm]
    exact splat_eq v
  refine WP.mono hbefore fun a ⟨a6, a11, a9, adi, am, ard, awr⟩ => ?_
  refine WP.mono (start_ok a idx (a9.trans h9)) fun t ⟨tr, t3, t6, t11, tm⟩ => ?_
  have hloop := rows_loop (body := .block replaceRow) (fun k t => Rows a idx k t ∧ t.xmm .xmm6 = all v ∧
      t.gpr .r11 = v.setWidth 64 ∧ t.xmm .xmm3 = hit idx.toNat (b ^^^ v) k ∧
      t.mem = replaced s.mem (s.gpr .rdi) idx.toNat v k)
    (fun k hk u ⟨ur, u6, u11, u3, um⟩ => by
      refine WP.mono (replaceRow_ok a u idx v hk (by rw [awr, adi]; exact hw) ur u6)
        fun w ⟨wr, w6, w11, w3, wm, wz⟩ => ⟨⟨wr, w6, w11.trans u11, ?_, ?_⟩, wz⟩
      · rw [w3, u3]
        refine hit_succ _ _ _ _ fun i hi => ?_
        rw [byte_change _ _ _ _ hk hi]
        split
        · next h =>
          rw [h, um, adi, ← hb]
          unfold replaced
          rw [ite_eq_right (by omega_using [h])]
        · rfl
      · rw [wm, adi, um, replaced_succ _ _ _ _ hk])
    t ⟨tr, t6.trans a6, t11.trans a11, by rw [t3, hit_zero], by
      rw [tm, am]; unfold replaced; rw [ite_eq_right (by omega_using [])]⟩
  refine WP.seq (WP.mono hloop fun u ⟨_, _, u11, u3, um⟩ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (found_ok u _ idx.isLt _ u3) fun w ⟨wax, w11, wm⟩ => ?_
  srun [wax, w11, u11, wm, um]
  refine ⟨?_, ?_⟩
  · rw [xor_byte, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · unfold replaced
    rw [ite_eq_left (by have := idx.isLt; omega_using [])]

end VG.Proof.Rc4.X86_64

end

/-! # RC4 on x86-64: key scheduling -/

@[expose] public section

namespace VG.Proof.Rc4.X86_64
open VG VG.X86_64 VG.Impl.Rc4.X86_64 VG.Spec.Rc4 VG.Proof.Rc4
open VG.Proof.MlKem.X86_64 (Keep WP.keep writesOnly)

theorem writeW_byte8 (m : Mem) (a : Addr) (v : Byte) : m.writeW a v = m.write a 1 v := by
  change m.write a 1 (v.setWidth 8) = _
  rw [BitVec.setWidth_eq]

theorem low_byte (b : Byte) : (b.setWidth 64).setWidth 8 = b := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem ofNat_low (r : Nat) : (BitVec.ofNat 64 r).setWidth 8 = BitVec.ofNat 8 r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_using []

theorem mask255 (x : BitVec 64) : x &&& BitVec.ofNat 64 255 = (x.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (255 % 2 ^ 64 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega_using []

theorem byte_add (a b : Byte) :
    a.setWidth 64 + b.setWidth 64 &&& BitVec.ofNat 64 255 = (a + b).setWidth 64 := by
  rw [mask255]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega_using []

theorem byte_add3 (j a k : Byte) :
    j.setWidth 64 + a.setWidth 64 + k.setWidth 64 &&& BitVec.ofNat 64 255 =
      (j + a + k).setWidth 64 := by
  rw [mask255]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega_using []

/-! ## The identity permutation -/

def IdentityInv (s₀ : State) (r : Nat) (s : State) : Prop :=
  s.mem = identityMem s₀.mem (s₀.gpr .rdi) r ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧
    s.gpr .rdi = s₀.gpr .rdi ∧ s.gpr .rsi = s₀.gpr .rsi ∧ s.gpr .rdx = s₀.gpr .rdx ∧
    s.gpr .rcx = BitVec.ofNat 64 r

theorem identity_step (s₀ s : State) {r : Nat} (hr : r < 256)
    (hp : InRegions s₀.wr (s₀.gpr .rdi) 256) (h : IdentityInv s₀ r s) :
    WP isa (.block identityStep) s fun t => IdentityInv s₀ (r + 1) t ∧
      t.zf = some (BitVec.ofNat 64 (r + 1) - BitVec.ofNat 64 256 == 0#64) := by
  obtain ⟨hm, hrd, hwr, hdi, hsi, hdx, hcx⟩ := h
  have hw : InRegions s₀.wr (s₀.gpr .rdi + BitVec.ofNat 64 r) 1 :=
    region_offset _ _ _ _ _ (by omega_using [hr]) (by omega_using [hr]) hp
  have hadd : BitVec.ofNat 64 r + BitVec.ofNat 64 1 = BitVec.ofNat 64 (r + 1) := by
    rw [← BitVec.ofNat_add]
  unfold identityStep
  rrun [hw, hm, hrd, hwr, hdi, hsi, hdx, hcx, hadd, writeW_byte8, ofNat_low, IdentityInv]
  exact ⟨identityMem_store _ _ _ hr, rfl⟩

theorem identity_loop (s₀ s : State) {r : Nat} (hr : r < 256)
    (hp : InRegions s₀.wr (s₀.gpr .rdi) 256) (h : IdentityInv s₀ r s) :
    WP isa (.loop (.block identityStep) .ne) s (IdentityInv s₀ 256) := by
  refine WP.loop (M := isa) (fun rem t => ∃ j, j < 256 ∧ rem = 256 - j ∧ IdentityInv s₀ j t)
    ?_ (256 - r) s ⟨r, hr, rfl, h⟩
  intro rem t ⟨j, hj, hrem, ht⟩
  refine WP.mono (identity_step s₀ t hj hp ht) fun u ⟨hu, hz⟩ => ?_
  by_cases hend : j + 1 = 256
  · left
    refine ⟨?_, hend ▸ hu⟩
    simp only [eval, hz, hend, Option.map_some]
    rfl
  · right
    have hnz : BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 256 ≠ 0#64 := by bv_omega
    refine ⟨?_, 256 - (j + 1), by omega_using [hj, hrem], j + 1, by omega_using [hj, hend], rfl, hu⟩
    simp only [eval, hz, Option.map_some, beq_eq_false_iff_ne.mpr hnz, Bool.not_false]

/-! ## One round -/

theorem schedule_before (s : State) (i j : Byte)
    (hcx : s.gpr .rcx = i.setWidth 64) (h9 : s.gpr .r9 = j.setWidth 64)
    (hp : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 256)
    (hk : InRegions (s.rd ++ s.wr) (s.gpr .rsi + s.gpr .r8) 1) :
    WP isa (.block [.movzx8 .r10 (atIdx .rdi .rcx), .alu .add .r9 (.reg .r10),
      .movzx8 .r10 (atIdx .rsi .r8), .alu .add .r9 (.reg .r10), .alu .and .r9 (imm 255)]) s
      fun t => t.gpr .r9 = (j + s.mem (s.gpr .rdi + BitVec.ofNat 64 i.toNat) +
          s.mem (s.gpr .rsi + s.gpr .r8)).setWidth 64 ∧ Keep [.r9, .r10] s t ∧ t.mem = s.mem := by
  have hi : InRegions (s.rd ++ s.wr) (s.gpr .rdi + i.setWidth 64) 1 := by
    rw [byte_addr i]
    exact region_offset _ _ _ _ _ (by have := i.isLt; omega_using []) (by have := i.isLt; omega_using []) hp
  refine WP.mono (WP.keep (Q := fun t => t.gpr .r9 = (j + s.mem (s.gpr .rdi + BitVec.ofNat 64 i.toNat) +
      s.mem (s.gpr .rsi + s.gpr .r8)).setWidth 64 ∧ t.mem = s.mem) [.r9, .r10] ?_ (by decide +kernel))
    fun t ⟨h, hk⟩ => ⟨h.1, hk, h.2⟩
  rrun [hi, hk, h9, hcx]
  rw [byte_addr i, byte_add3]

theorem and_mask (x : BitVec 64) (p : Bool) :
    x &&& (0#64 - (BitVec.ofBool p).setWidth 64) = if p then x else 0 := by
  rw [borrow_mask]
  cases p
  · exact BitVec.and_zero
  · exact BitVec.and_allOnes

theorem schedule_after (s : State) (i b : Byte)
    (hcx : s.gpr .rcx = i.setWidth 64) (hax : s.gpr .rax = b.setWidth 64)
    (hw : InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 i.toNat) 1) :
    WP isa (.block [.store8 (atIdx .rdi .rcx) .rax,
      .alu .add .r8 (imm 1), .alu32 .xor .r10 (.reg .r10), .alu .cmp .r8 (.reg .rdx),
      .alu .sbb .r10 (.reg .r10),
      .alu .and .r8 (.reg .r10),
      .alu .add .rcx (imm 1), .alu .cmp .rcx (imm 256)]) s fun t =>
      t.mem = s.mem.write (s.gpr .rdi + BitVec.ofNat 64 i.toNat) 1 b ∧
      t.gpr .r8 = (if (s.gpr .r8 + 1#64).toNat < (s.gpr .rdx).toNat then s.gpr .r8 + 1#64
        else 0#64) ∧
      t.gpr .rcx = i.setWidth 64 + 1#64 ∧
      t.zf = some (i.setWidth 64 + 1#64 - BitVec.ofNat 64 256 == 0#64) ∧
      Keep [.rcx, .r8, .r10] s t := by
  have hw' : InRegions s.wr (s.gpr .rdi + i.setWidth 64) 1 := by rw [byte_addr i]; exact hw
  refine WP.mono (WP.keep (Q := fun t =>
      t.mem = s.mem.write (s.gpr .rdi + BitVec.ofNat 64 i.toNat) 1 b ∧
      t.gpr .r8 = (if (s.gpr .r8 + 1#64).toNat < (s.gpr .rdx).toNat then s.gpr .r8 + 1#64
        else 0#64) ∧
      t.gpr .rcx = i.setWidth 64 + 1#64 ∧
      t.zf = some (i.setWidth 64 + 1#64 - BitVec.ofNat 64 256 == 0#64)) [.rcx, .r8, .r10] ?_
    (by decide +kernel)) fun t ⟨h, hk⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hk⟩
  rrun [hw', hcx, hax, writeW_byte8, low_byte, and_mask]
  refine ⟨by rw [byte_addr i], ?_, rfl⟩
  simp only [decide_eq_true_eq]
  rfl

/-- One concrete key-scheduling round, with both swap operands read before either write. -/
theorem schedule_step (s : State) (i j : Byte)
    (hcx : s.gpr .rcx = i.setWidth 64) (h9 : s.gpr .r9 = j.setWidth 64)
    (hp : InRegions s.wr (s.gpr .rdi) 256)
    (hk : InRegions (s.rd ++ s.wr) (s.gpr .rsi + s.gpr .r8) 1) :
    let a := s.mem (s.gpr .rdi + BitVec.ofNat 64 i.toNat)
    let jj := j + a + s.mem (s.gpr .rsi + s.gpr .r8)
    let b := s.mem (s.gpr .rdi + BitVec.ofNat 64 jj.toNat)
    WP isa scheduleStep s fun t =>
      t.mem = (s.mem.write (s.gpr .rdi + BitVec.ofNat 64 jj.toNat) 1 a).write
        (s.gpr .rdi + BitVec.ofNat 64 i.toNat) 1 b ∧
      t.gpr .r8 = (if (s.gpr .r8 + 1#64).toNat < (s.gpr .rdx).toNat then s.gpr .r8 + 1#64
        else 0#64) ∧
      t.gpr .r9 = jj.setWidth 64 ∧ t.gpr .rcx = i.setWidth 64 + 1#64 ∧
      t.zf = some (i.setWidth 64 + 1#64 - BitVec.ofNat 64 256 == 0#64) ∧
      Keep ([.r9, .r10] ++ [.rax, .r10, .r11] ++ [.rcx, .r8, .r10]) s t := by
  intro a jj b
  have hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 256 := by
    obtain ⟨r, hr, hc⟩ := hp
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  unfold scheduleStep
  apply WP.seq
  refine WP.mono (schedule_before s i j hcx h9 hr hk) fun t ⟨t9, tk, tm⟩ => ?_
  have tcx : t.gpr .rcx = i.setWidth 64 := (tk.gpr (by decide)).trans hcx
  have tdi : t.gpr .rdi = s.gpr .rdi := tk.gpr (by decide)
  have tr8 : t.gpr .r8 = s.gpr .r8 := tk.gpr (by decide)
  have tdx : t.gpr .rdx = s.gpr .rdx := tk.gpr (by decide)
  have htp : InRegions t.wr (t.gpr .rdi) 256 := by rw [tk.2.2, tdi]; exact hp
  apply WP.seq
  refine WP.mono (WP.keep [.rax, .r10, .r11] (replace_core t jj i t9 tcx htp) (by decide +kernel))
    fun u ⟨⟨uax, um⟩, uk⟩ => ?_
  have ucx : u.gpr .rcx = i.setWidth 64 := (uk.gpr (by decide)).trans tcx
  have udi : u.gpr .rdi = s.gpr .rdi := (uk.gpr (by decide)).trans tdi
  have ur8 : u.gpr .r8 = s.gpr .r8 := (uk.gpr (by decide)).trans tr8
  have udx : u.gpr .rdx = s.gpr .rdx := (uk.gpr (by decide)).trans tdx
  have u9 : u.gpr .r9 = jj.setWidth 64 := (uk.gpr (by decide)).trans t9
  rw [tm, tdi] at uax um
  have hw : InRegions u.wr (u.gpr .rdi + BitVec.ofNat 64 i.toNat) 1 := by
    rw [uk.2.2, tk.2.2, udi]
    exact region_offset _ _ _ _ _ (by have := i.isLt; omega_using []) (by have := i.isLt; omega_using []) hp
  refine WP.mono (schedule_after u i b ucx uax hw) fun v ⟨vm, v8, vcx, vz, vk⟩ => ?_
  refine ⟨?_, ?_, (vk.gpr (by decide)).trans u9, vcx, vz, (tk.trans uk).trans vk⟩
  · rw [vm, um, udi]
  · rw [v8, ur8, udx]

/-- The key bytes, from the key pointer and length of a state. -/
def keyAt (s : State) : List Byte := bytesAt s.mem (s.gpr .rsi) (s.gpr .rdx).toNat

structure ScheduleInv (s₀ : State) (r : Nat) (s : State) : Prop where
  frame : TableFrame (s₀.gpr .rdi) s₀.mem s.mem
  table : (contextAt s.mem (s₀.gpr .rdi)).table = (schedulePrefix (keyAt s₀) r).1
  j : s.gpr .r9 = (schedulePrefix (keyAt s₀) r).2.setWidth 64
  i : s.gpr .rcx = BitVec.ofNat 64 r
  off : s.gpr .r8 = BitVec.ofNat 64 (r % (s₀.gpr .rdx).toNat)
  p : s.gpr .rdi = s₀.gpr .rdi
  len : s.gpr .rdx = s₀.gpr .rdx
  key : s.gpr .rsi = s₀.gpr .rsi
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem schedule_inv_step (s₀ s : State) {r : Nat} (hr : r < 256)
    (hlen : 1 ≤ (s₀.gpr .rdx).toNat ∧ (s₀.gpr .rdx).toNat ≤ 256)
    (hp : InRegions s₀.wr (s₀.gpr .rdi) 256)
    (hk : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rsi) (s₀.gpr .rdx).toNat)
    (hs : Mem.Sep (s₀.gpr .rsi) (s₀.gpr .rdx).toNat (s₀.gpr .rdi) 256)
    (h : ScheduleInv s₀ r s) :
    WP isa scheduleStep s fun t => ScheduleInv s₀ (r + 1) t ∧
      t.zf = some (BitVec.ofNat 64 (r + 1) - BitVec.ofNat 64 256 == 0#64) := by
  let key := keyAt s₀
  let st := schedulePrefix key r
  have hrt : (BitVec.ofNat 8 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  have hi : s.gpr .rcx = (BitVec.ofNat 8 r).setWidth 64 := by
    rw [h.i, byte_addr, hrt]
  have hpoint : InRegions s.wr (s.gpr .rdi) 256 := by rw [h.wr, h.p]; exact hp
  have hmod := Nat.mod_lt r (show 0 < (s₀.gpr .rdx).toNat by omega_using [hlen])
  have hkeypoint : InRegions (s.rd ++ s.wr) (s.gpr .rsi + s.gpr .r8) 1 := by
    rw [h.rd, h.wr, h.key, h.off]
    exact region_offset _ _ _ _ _ (by omega_using [hmod]) (by omega_using [hmod]) hk
  have hkeybyte : s.mem (s.gpr .rsi + s.gpr .r8) = key.getD (r % key.length) 0 := by
    rw [h.key, h.off]
    have hsep := hs (s₀.gpr .rsi + BitVec.ofNat 64 (r % (s₀.gpr .rdx).toNat))
      (by rw [Mem.sub_ofNat_toNat _ (by omega_using [hmod])]; exact hmod)
    rw [h.frame _ hsep]
    dsimp only [key, keyAt]
    rw [bytes_length, bytes_get _ _ _ _ hmod]
  have htablebyte : s.mem (s.gpr .rdi + BitVec.ofNat 64 r) = st.1.getD r 0 := by
    rw [h.p]
    have hg := table_get s.mem (s₀.gpr .rdi) (BitVec.ofNat 8 r)
    rw [hrt, h.table] at hg
    exact hg.symm
  refine WP.mono (schedule_step s _ _ hi h.j hpoint hkeypoint) fun t ⟨tm, t8, t9, tcx, tz, tk⟩ => ?_
  have hnext := schedule_succ key r
  dsimp only [scheduleRound] at hnext
  have hcast : (BitVec.ofNat 8 r).setWidth 64 + 1#64 = BitVec.ofNat 64 (r + 1) := by
    rw [byte_addr, hrt, ← BitVec.ofNat_add]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, (tk.gpr (by decide)).trans h.p, (tk.gpr (by decide)).trans h.len,
    (tk.gpr (by decide)).trans h.key, tk.2.1.trans h.rd, tk.2.2.trans h.wr⟩, ?_⟩
  · rw [tm, h.p]
    exact h.frame.trans (swap_frame _ _ _ _)
  · rw [tm, h.p, table_swap, h.table, hnext, hrt]
    have hb := htablebyte
    rw [h.p] at hb
    rw [hb, hkeybyte]
  · rw [t9, hrt, htablebyte, hkeybyte, hnext]
  · rw [tcx, hcast]
  · rw [t8, h.off, h.len]
    exact key_next r _ (by omega_using [hlen]) hlen.2
  · rw [tz, hcast]

/-- All 256 scheduling rounds realize the complete specified permutation. -/
theorem schedule_loop (s₀ s : State) {r : Nat} (hr : r < 256)
    (hlen : 1 ≤ (s₀.gpr .rdx).toNat ∧ (s₀.gpr .rdx).toNat ≤ 256)
    (hp : InRegions s₀.wr (s₀.gpr .rdi) 256)
    (hk : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rsi) (s₀.gpr .rdx).toNat)
    (hs : Mem.Sep (s₀.gpr .rsi) (s₀.gpr .rdx).toNat (s₀.gpr .rdi) 256)
    (h : ScheduleInv s₀ r s) :
    WP isa (.loop scheduleStep .ne) s (ScheduleInv s₀ 256) := by
  refine WP.loop (M := isa) (fun rem t => ∃ j, j < 256 ∧ rem = 256 - j ∧ ScheduleInv s₀ j t)
    ?_ (256 - r) s ⟨r, hr, rfl, h⟩
  intro rem t ⟨j, hj, hrem, ht⟩
  refine WP.mono (schedule_inv_step s₀ t hj hlen hp hk hs ht) fun u ⟨hu, hz⟩ => ?_
  by_cases hend : j + 1 = 256
  · left
    refine ⟨?_, hend ▸ hu⟩
    simp only [eval, hz, hend, Option.map_some]
    rfl
  · right
    have hnz : BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 256 ≠ 0#64 := by bv_omega
    refine ⟨?_, 256 - (j + 1), by omega_using [hj, hrem], j + 1, by omega_using [hj, hend], rfl, hu⟩
    simp only [eval, hz, Option.map_some, beq_eq_false_iff_ne.mpr hnz, Bool.not_false]

end VG.Proof.Rc4.X86_64

end

end

/-! ### `Rc4.X86_64.Init`, which only this module used -/

section

/-! # RC4 on x86-64: checked initialization -/

@[expose] public section

namespace VG.Proof.Rc4.X86_64
open VG VG.X86_64 VG.Impl.Rc4.X86_64 VG.Spec.Rc4 VG.Proof.Rc4
open VG.Proof.MlKem.X86_64 (Keep WP.keep writesOnly)

/-- Memory changed only within the 258-byte context at `p`. -/
def CtxFrame (p : Addr) (m m' : Mem) : Prop := ∀ x, ¬ (x - p).toNat < 258 → m' x = m x

theorem init_finish (s : State) (hp : InRegions s.wr (s.gpr .rdi) 258) :
    WP isa (.block [.alu32 .xor .rax (.reg .rax), .store8 (at_ .rdi 256) .rax,
      .store8 (at_ .rdi 257) .rax]) s fun t => t.gpr .rax = 0#64 ∧
      t.mem = (s.mem.write (s.gpr .rdi + 256#64) 1 0#8).write (s.gpr .rdi + 257#64) 1 0#8 := by
  have h256 := region_offset _ _ _ 256 1 (by decide) (by decide) hp
  have h257 := region_offset _ _ _ 257 1 (by decide) (by decide) hp
  rrun [h256, h257, writeW_byte8]

theorem ctx_frame_finish (m m' : Mem) (p : Addr) (h : TableFrame p m m') (a b : Byte) :
    CtxFrame p m ((m'.write (p + 256#64) 1 a).write (p + 257#64) 1 b) := by
  intro x hx
  have h1 : x ≠ p + 256#64 := by
    intro he; apply hx; rw [he, Mem.sub_ofNat_toNat p (by decide)]; decide
  have h2 : x ≠ p + 257#64 := by
    intro he; apply hx; rw [he, Mem.sub_ofNat_toNat p (by decide)]; decide
  rw [write_byte, ite_eq_right h2, write_byte, ite_eq_right h1]
  exact h x (by omega_using [hx])

theorem init_valid (s : State)
    (hlen : 1 ≤ (s.gpr .rsi).toNat ∧ (s.gpr .rsi).toNat ≤ 256)
    (hp : InRegions s.wr (s.gpr .rdx) 258)
    (hk : InRegions (s.rd ++ s.wr) (s.gpr .rdi) (s.gpr .rsi).toNat)
    (hs : Mem.Sep (s.gpr .rdi) (s.gpr .rsi).toNat (s.gpr .rdx) 256) :
    WP isa initValid s fun t => t.gpr .rax = 0#64 ∧
      contextAt t.mem (s.gpr .rdx) =
        { table := keySchedule (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat), i := 0, j := 0 } ∧
      CtxFrame (s.gpr .rdx) s.mem t.mem := by
  have hstart : WP isa (.block [.mov .rax (.reg .rdi), .mov .rdi (.reg .rdx), .mov .rdx (.reg .rsi),
      .mov .rsi (.reg .rax), .alu32 .xor .rcx (.reg .rcx)]) s fun a =>
      a.mem = s.mem ∧ a.rd = s.rd ∧ a.wr = s.wr ∧ a.gpr .rdi = s.gpr .rdx ∧
      a.gpr .rdx = s.gpr .rsi ∧ a.gpr .rsi = s.gpr .rdi ∧ a.gpr .rcx = 0#64 := by
    rrun
  unfold initValid
  refine WP.seq (WP.mono hstart fun a ha => ?_)
  obtain ⟨ham, har, haw, hadi, hadx, hasi, hacx⟩ := ha
  have hpa : InRegions a.wr (a.gpr .rdi) 256 := by
    rw [haw, hadi]
    have h' := region_offset _ _ _ 0 256 (by decide) (by decide) hp
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h'
  have hia : IdentityInv a 0 a :=
    ⟨by rw [identityMem_zero], rfl, rfl, rfl, rfl, rfl, by rw [hacx]⟩
  refine WP.seq (WP.mono (identity_loop a a (by decide) hpa hia) fun b hb => ?_)
  obtain ⟨hbm, hbr, hbw, hbdi, hbsi, hbdx, _⟩ := hb
  have hreset : WP isa (.block [.alu32 .xor .rcx (.reg .rcx), .alu32 .xor .r8 (.reg .r8), .alu32 .xor .r9 (.reg .r9)]) b
      fun c => c.mem = b.mem ∧ c.rd = b.rd ∧ c.wr = b.wr ∧ c.gpr .rdi = b.gpr .rdi ∧
        c.gpr .rsi = b.gpr .rsi ∧ c.gpr .rdx = b.gpr .rdx ∧ c.gpr .rcx = 0#64 ∧
        c.gpr .r8 = 0#64 ∧ c.gpr .r9 = 0#64 := by
    rrun
  refine WP.seq (WP.mono hreset fun c hc => ?_)
  obtain ⟨hcm, hcr, hcw, hcdi, hcsi, hcdx, hccx, hc8, hc9⟩ := hc
  have hlc : 1 ≤ (c.gpr .rdx).toNat ∧ (c.gpr .rdx).toNat ≤ 256 := by
    rw [hcdx, hbdx, hadx]; exact hlen
  have hpc : InRegions c.wr (c.gpr .rdi) 256 := by rw [hcw, hcdi, hbw, hbdi]; exact hpa
  have hkc : InRegions (c.rd ++ c.wr) (c.gpr .rsi) (c.gpr .rdx).toNat := by
    rw [hcr, hcw, hcsi, hcdx, hbr, hbw, hbsi, hbdx, har, haw, hasi, hadx]; exact hk
  have hsc : Mem.Sep (c.gpr .rsi) (c.gpr .rdx).toNat (c.gpr .rdi) 256 := by
    rw [hcsi, hcdx, hcdi, hbsi, hbdx, hbdi, hasi, hadx, hadi]; exact hs
  have hic : ScheduleInv c 0 c := by
    refine ⟨TableFrame.refl _ _, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hcm, hbm, hcdi, hbdi, identityMem_table, schedule_zero]
    · rw [hc9]; rfl
    · rw [hccx]
    · rw [hc8, Nat.zero_mod]
  refine WP.seq (WP.mono (schedule_loop c c (by decide) hlc hpc hkc hsc hic) fun d hd => ?_)
  have hpd : InRegions d.wr (d.gpr .rdi) 258 := by
    rw [hd.wr, hd.p, hcw, hcdi, hbw, hbdi, haw, hadi]; exact hp
  refine WP.mono (init_finish d hpd) fun e ⟨heax, hem⟩ => ?_
  have hp0 : d.gpr .rdi = s.gpr .rdx := by rw [hd.p, hcdi, hbdi, hadi]
  have hkey : keyAt c = bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat := by
    unfold keyAt
    rw [hcm, hcsi, hcdx, hbsi, hbdx, hasi, hadx, hbm, ham]
    exact bytes_table_frame _ _ _ _ _ (s.gpr .rsi).isLt
      (identityMem_frame _ _ _ (by decide)) (by rw [hadi]; exact hs)
  refine ⟨heax, ?_, ?_⟩
  · rw [hem, hp0, context_finish, ← hp0, hd.p, hd.table, ← keySchedule_eq, hkey]
    rfl
  · rw [hem, hp0]
    refine ctx_frame_finish _ _ _ ?_ _ _
    have hf := hd.frame
    rw [hcm, hbm, hcdi, hbdi, hadi, ham] at hf
    exact (identityMem_frame _ _ _ (by decide)).trans hf

theorem valid_length (len : BitVec 64) :
    (len - 1#64).toNat < 256 ↔ 1 ≤ len.toNat ∧ len.toNat ≤ 256 := by bv_omega

/-- The full checked initializer, including both key-length boundaries. -/
theorem init_ok (s : State)
    (hp : InRegions s.wr (s.gpr .rdx) 258)
    (hk : InRegions (s.rd ++ s.wr) (s.gpr .rdi) (s.gpr .rsi).toNat)
    (hs : Mem.Sep (s.gpr .rdi) (s.gpr .rsi).toNat (s.gpr .rdx) 256) :
    WP isa VG.Impl.Rc4.X86_64.init s fun t =>
      (match VG.Spec.Rc4.init (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) with
      | .ok ctx => t.gpr .rax = 0#64 ∧ contextAt t.mem (s.gpr .rdx) = ctx
      | .error .invalidKeyLength => t.gpr .rax = 1#64) ∧
      CtxFrame (s.gpr .rdx) s.mem t.mem := by
  have hcheck : WP isa (.block [.mov .rax (.reg .rsi), .alu .sub .rax (imm 1),
      .alu .cmp .rax (imm 256)]) s fun t =>
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .rdi = s.gpr .rdi ∧
      t.gpr .rsi = s.gpr .rsi ∧ t.gpr .rdx = s.gpr .rdx ∧
      t.cf = some (decide ((s.gpr .rsi - 1#64).toNat < 256)) := by
    rrun
    exact rfl
  unfold VG.Impl.Rc4.X86_64.init
  refine WP.seq (WP.mono hcheck fun t ht => ?_)
  obtain ⟨htm, htr, htw, htdi, htsi, htdx, htcf⟩ := ht
  let good := 1 ≤ (s.gpr .rsi).toNat ∧ (s.gpr .rsi).toNat ≤ 256
  have hcond : isa.eval .ae t = some (decide (¬ good)) := by
    simp only [eval, htcf, Option.map_some]
    congr 1
    by_cases hg : good
    · rw [decide_eq_true ((valid_length _).mpr hg), decide_eq_false (not_not_intro hg)]
      rfl
    · rw [decide_eq_false (fun h => hg ((valid_length _).mp h)), decide_eq_true hg]
      rfl
  refine WP.ite (decide (¬ good)) hcond (fun hn => ?_) (fun hy => ?_)
  · have hn' : ¬ good := of_decide_eq_true hn
    change ¬ (1 ≤ (s.gpr .rsi).toNat ∧ (s.gpr .rsi).toNat ≤ 256) at hn'
    simp only [VG.Spec.Rc4.init, bytes_length, hn', ite_false]
    rrun [htm]
    exact fun _ _ => rfl
  · have hg : good := Classical.not_not.mp (of_decide_eq_false hy)
    change 1 ≤ (s.gpr .rsi).toNat ∧ (s.gpr .rsi).toNat ≤ 256 at hg
    simp only [VG.Spec.Rc4.init, bytes_length, hg, and_self, ite_true]
    have hpt : InRegions t.wr (t.gpr .rdx) 258 := by rw [htw, htdx]; exact hp
    have hkt : InRegions (t.rd ++ t.wr) (t.gpr .rdi) (t.gpr .rsi).toNat := by
      rw [htr, htw, htdi, htsi]; exact hk
    have hst : Mem.Sep (t.gpr .rdi) (t.gpr .rsi).toNat (t.gpr .rdx) 256 := by
      rw [htdi, htsi, htdx]; exact hs
    have hlt : 1 ≤ (t.gpr .rsi).toNat ∧ (t.gpr .rsi).toNat ≤ 256 := htsi ▸ hg
    refine WP.mono (init_valid t hlt hpt hkt hst) fun u ⟨hu0, huc, huf⟩ => ?_
    simp only [htm, htdi, htsi, htdx] at huc huf
    exact ⟨⟨hu0, huc⟩, huf⟩

end VG.Proof.Rc4.X86_64

end

end

/-! ### `Rc4.X86_64.Apply`, which only this module used -/

section

/-! ### `Rc4.X86_64.ApplyStep`, which only this module used -/

section

/-! # RC4 on x86-64: one PRGA step -/

@[expose] public section

namespace VG.Proof.Rc4.X86_64
open VG VG.X86_64 VG.Impl.Rc4.X86_64 VG.Spec.Rc4 VG.Proof.Rc4
open VG.Proof.MlKem.X86_64 (Keep WP.keep writesOnly)

theorem byte_inc (i : Byte) :
    i.setWidth 64 + BitVec.ofNat 64 1 &&& BitVec.ofNat 64 255 = (i + 1#8).setWidth 64 := by
  have h := byte_add i 1#8
  rwa [show (1#8).setWidth 64 = BitVec.ofNat 64 1 from rfl] at h

theorem apply_before (s : State) (i j : Byte)
    (hcx : s.gpr .rcx = i.setWidth 64) (h8 : s.gpr .r8 = j.setWidth 64)
    (hp : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 256) :
    WP isa (.block [.alu .add .rcx (imm 1), .alu .and .rcx (imm 255),
      .movzx8 .r10 (atIdx .rdi .rcx), .alu .add .r8 (.reg .r10), .alu .and .r8 (imm 255),
      .mov .r9 (.reg .r8)]) s fun t =>
      t.gpr .rcx = (i + 1#8).setWidth 64 ∧
      t.gpr .r8 = (j + s.mem (s.gpr .rdi + BitVec.ofNat 64 (i + 1#8).toNat)).setWidth 64 ∧
      t.gpr .r9 = (j + s.mem (s.gpr .rdi + BitVec.ofNat 64 (i + 1#8).toNat)).setWidth 64 ∧
      Keep [.rcx, .r8, .r9, .r10] s t ∧ t.mem = s.mem := by
  have hi : InRegions (s.rd ++ s.wr) (s.gpr .rdi + (i + 1#8).setWidth 64) 1 := by
    rw [byte_addr (i + 1#8)]
    exact region_offset _ _ _ _ _ (by have := (i + 1#8).isLt; omega_using [])
      (by have := (i + 1#8).isLt; omega_using []) hp
  refine WP.mono (WP.keep (Q := fun t => t.gpr .rcx = (i + 1#8).setWidth 64 ∧
      t.gpr .r8 = (j + s.mem (s.gpr .rdi + BitVec.ofNat 64 (i + 1#8).toNat)).setWidth 64 ∧
      t.gpr .r9 = (j + s.mem (s.gpr .rdi + BitVec.ofNat 64 (i + 1#8).toNat)).setWidth 64 ∧
      t.mem = s.mem) [.rcx, .r8, .r9, .r10] ?_ (by decide +kernel))
    fun t ⟨h, hk⟩ => ⟨h.1, h.2.1, h.2.2.1, hk, h.2.2.2⟩
  rrun [hcx, h8, byte_inc, hi]
  rw [byte_addr (i + 1#8), byte_add]
  exact ⟨rfl, rfl⟩

theorem apply_middle (s : State) (ii b : Byte)
    (hcx : s.gpr .rcx = ii.setWidth 64) (hax : s.gpr .rax = b.setWidth 64)
    (hw : InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 ii.toNat) 1) :
    WP isa (.block [.movzx8 .r10 (atIdx .rdi .rcx), .store8 (atIdx .rdi .rcx) .rax,
      .alu .add .rax (.reg .r10), .alu .and .rax (imm 255), .mov .r9 (.reg .rax)]) s fun t =>
      t.mem = s.mem.write (s.gpr .rdi + BitVec.ofNat 64 ii.toNat) 1 b ∧
      t.gpr .r9 = (b + s.mem (s.gpr .rdi + BitVec.ofNat 64 ii.toNat)).setWidth 64 ∧
      Keep [.rax, .r9, .r10] s t := by
  have hw' : InRegions s.wr (s.gpr .rdi + ii.setWidth 64) 1 := by rw [byte_addr ii]; exact hw
  have hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + ii.setWidth 64) 1 := by
    obtain ⟨r, hr, hc⟩ := hw'
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  refine WP.mono (WP.keep (Q := fun t =>
      t.mem = s.mem.write (s.gpr .rdi + BitVec.ofNat 64 ii.toNat) 1 b ∧
      t.gpr .r9 = (b + s.mem (s.gpr .rdi + BitVec.ofNat 64 ii.toNat)).setWidth 64)
      [.rax, .r9, .r10] ?_ (by decide +kernel)) fun t ⟨h, hk⟩ => ⟨h.1, h.2, hk⟩
  rrun [hcx, hax, hw', hr, writeW_byte8, low_byte, byte_add]
  rw [byte_addr ii]
  exact ⟨rfl, rfl⟩

theorem low_xor (a b : Byte) : (a.setWidth 64 ^^^ b.setWidth 64).setWidth 8 = a ^^^ b := by
  rw [xor_byte, low_byte]

theorem apply_after (s : State) (k : Byte) (hax : s.gpr .rax = k.setWidth 64)
    (hd : InRegions s.wr (s.gpr .rsi) 1) :
    WP isa (.block [.movzx8 .r10 (at_ .rsi 0), .alu .xor .r10 (.reg .rax),
      .store8 (at_ .rsi 0) .r10, .alu .add .rsi (imm 1), .alu .sub .rdx (imm 1)]) s fun t =>
      t.mem = s.mem.write (s.gpr .rsi) 1 (s.mem (s.gpr .rsi) ^^^ k) ∧
      t.gpr .rsi = s.gpr .rsi + 1#64 ∧ t.gpr .rdx = s.gpr .rdx - 1#64 ∧
      t.zf = some (s.gpr .rdx - 1#64 == 0#64) ∧ Keep [.rsi, .rdx, .r10] s t := by
  have hr : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 1 := by
    obtain ⟨r, hr, hc⟩ := hd
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  refine WP.mono (WP.keep (Q := fun t =>
      t.mem = s.mem.write (s.gpr .rsi) 1 (s.mem (s.gpr .rsi) ^^^ k) ∧
      t.gpr .rsi = s.gpr .rsi + 1#64 ∧ t.gpr .rdx = s.gpr .rdx - 1#64 ∧
      t.zf = some (s.gpr .rdx - 1#64 == 0#64)) [.rsi, .rdx, .r10] ?_ (by decide +kernel))
    fun t ⟨h, hk⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hk⟩
  rrun [hax, hd, hr, writeW_byte8, low_xor]
  rfl

/-- One iteration, with the writes expressed against the original memory.
Both swap operands are read before either write, including for a self-swap. -/
theorem apply_step (s : State) (i j : Byte)
    (hcx : s.gpr .rcx = i.setWidth 64) (h8 : s.gpr .r8 = j.setWidth 64)
    (hp : InRegions s.wr (s.gpr .rdi) 256) (hd : InRegions s.wr (s.gpr .rsi) 1) :
    let ii := i + 1#8
    let a := s.mem (s.gpr .rdi + BitVec.ofNat 64 ii.toNat)
    let jj := j + a
    let b := s.mem (s.gpr .rdi + BitVec.ofNat 64 jj.toNat)
    let swapped := (s.mem.write (s.gpr .rdi + BitVec.ofNat 64 jj.toNat) 1 a).write
      (s.gpr .rdi + BitVec.ofNat 64 ii.toNat) 1 b
    let k := swapped (s.gpr .rdi + BitVec.ofNat 64 (a + b).toNat)
    WP isa applyStep s fun t =>
      t.mem = swapped.write (s.gpr .rsi) 1 (swapped (s.gpr .rsi) ^^^ k) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .rdi = s.gpr .rdi ∧
      t.gpr .rsi = s.gpr .rsi + 1#64 ∧ t.gpr .rdx = s.gpr .rdx - 1#64 ∧
      t.zf = some (s.gpr .rdx - 1#64 == 0#64) ∧
      t.gpr .rcx = ii.setWidth 64 ∧ t.gpr .r8 = jj.setWidth 64 := by
  intro ii a jj b swapped k
  have hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 256 := by
    obtain ⟨r, hr, hc⟩ := hp
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  unfold applyStep
  apply WP.seq
  refine WP.mono (apply_before s i j hcx h8 hr) fun t ⟨tcx, t8, t9, tk, tm⟩ => ?_
  have tdi : t.gpr .rdi = s.gpr .rdi := tk.gpr (by decide)
  have tsi : t.gpr .rsi = s.gpr .rsi := tk.gpr (by decide)
  have tdx : t.gpr .rdx = s.gpr .rdx := tk.gpr (by decide)
  have htp : InRegions t.wr (t.gpr .rdi) 256 := by rw [tk.2.2, tdi]; exact hp
  apply WP.seq
  refine WP.mono (WP.keep [.rax, .r10, .r11] (replace_core t jj ii t9 tcx htp) (by decide +kernel))
    fun u ⟨⟨uax, um⟩, uk⟩ => ?_
  rw [tm, tdi] at uax um
  have ucx : u.gpr .rcx = ii.setWidth 64 := (uk.gpr (by decide)).trans tcx
  have u8 : u.gpr .r8 = jj.setWidth 64 := (uk.gpr (by decide)).trans t8
  have udi : u.gpr .rdi = s.gpr .rdi := (uk.gpr (by decide)).trans tdi
  have usi : u.gpr .rsi = s.gpr .rsi := (uk.gpr (by decide)).trans tsi
  have udx : u.gpr .rdx = s.gpr .rdx := (uk.gpr (by decide)).trans tdx
  have urd : u.rd = s.rd := uk.2.1.trans tk.2.1
  have uwr : u.wr = s.wr := uk.2.2.trans tk.2.2
  have hw : InRegions u.wr (u.gpr .rdi + BitVec.ofNat 64 ii.toNat) 1 := by
    rw [uwr, udi]
    exact region_offset _ _ _ _ _ (by have := ii.isLt; omega_using []) (by have := ii.isLt; omega_using []) hp
  apply WP.seq
  refine WP.mono (apply_middle u ii b ucx uax hw) fun v ⟨vm, v9, vk⟩ => ?_
  have ha : u.mem (u.gpr .rdi + BitVec.ofNat 64 ii.toNat) = a := by
    rw [um, udi, write_byte]
    split <;> rfl
  rw [ha] at v9
  rw [udi, um] at vm
  have hvm : v.mem = swapped := vm
  have v9' : v.gpr .r9 = (a + b).setWidth 64 := by rw [v9, BitVec.add_comm]
  have vdi : v.gpr .rdi = s.gpr .rdi := (vk.gpr (by decide)).trans udi
  have vrd : v.rd = s.rd := vk.2.1.trans urd
  have vwr : v.wr = s.wr := vk.2.2.trans uwr
  have hvp : InRegions (v.rd ++ v.wr) (v.gpr .rdi) 256 := by rw [vrd, vwr, vdi]; exact hr
  apply WP.seq
  refine WP.mono (WP.keep [.rax, .r10, .r11] (lookup_core v (a + b) v9' hvp) (by decide +kernel))
    fun w ⟨⟨wax, wm⟩, wk⟩ => ?_
  rw [hvm, vdi] at wax
  have wsi : w.gpr .rsi = s.gpr .rsi := (wk.gpr (by decide)).trans ((vk.gpr (by decide)).trans usi)
  have wdx : w.gpr .rdx = s.gpr .rdx := (wk.gpr (by decide)).trans ((vk.gpr (by decide)).trans udx)
  have wdi : w.gpr .rdi = s.gpr .rdi := (wk.gpr (by decide)).trans vdi
  have wrd : w.rd = s.rd := wk.2.1.trans vrd
  have wwr : w.wr = s.wr := wk.2.2.trans vwr
  have hwd : InRegions w.wr (w.gpr .rsi) 1 := by rw [wwr, wsi]; exact hd
  refine WP.mono (apply_after w k wax hwd) fun z ⟨zm, zsi, zdx, zz, zk⟩ => ?_
  refine ⟨?_, zk.2.1.trans wrd, zk.2.2.trans wwr, (zk.gpr (by decide)).trans wdi, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [zm, wm, hvm, wsi]
  · rw [zsi, wsi]
  · rw [zdx, wdx]
  · rw [zz, wdx]
  · rw [zk.gpr (by decide), wk.gpr (by decide), vk.gpr (by decide), ucx]
  · rw [zk.gpr (by decide), wk.gpr (by decide), vk.gpr (by decide), u8]

end VG.Proof.Rc4.X86_64

end

end


/-! # RC4 on x86-64: the stream function -/

@[expose] public section

namespace VG.Proof.Rc4.X86_64
open VG VG.X86_64 VG.Impl.Rc4.X86_64 VG.Spec.Rc4 VG.Proof.Rc4
open VG.Proof.MlKem.X86_64 (Keep WP.keep writesOnly)

/-- The concrete stream iteration realizes the abstract PRGA transition. -/
theorem apply_step_table (s : State) (i j : Byte)
    (hcx : s.gpr .rcx = i.setWidth 64) (h8 : s.gpr .r8 = j.setWidth 64)
    (hp : InRegions s.wr (s.gpr .rdi) 256) (hd : InRegions s.wr (s.gpr .rsi) 1)
    (hs : Mem.Sep (s.gpr .rdi) 256 (s.gpr .rsi) 1) :
    let next := step { table := (contextAt s.mem (s.gpr .rdi)).table, i, j }
    WP isa applyStep s fun t =>
      (contextAt t.mem (s.gpr .rdi)).table = next.1.table ∧
      t.gpr .rcx = next.1.i.setWidth 64 ∧ t.gpr .r8 = next.1.j.setWidth 64 ∧
      t.mem (s.gpr .rsi) = s.mem (s.gpr .rsi) ^^^ next.2 ∧
      StreamFrame (s.gpr .rdi) (s.gpr .rsi) 1 s.mem t.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .rdi = s.gpr .rdi ∧
      t.gpr .rsi = s.gpr .rsi + 1#64 ∧ t.gpr .rdx = s.gpr .rdx - 1#64 ∧
      t.zf = some (s.gpr .rdx - 1#64 == 0#64) := by
  dsimp only
  rw [step_eq]
  dsimp only
  simp only [table_get]
  have hone : (1 : Byte) = 1#8 := rfl
  simp only [hone]
  refine WP.mono (apply_step s i j hcx h8 hp hd) fun t ht => ?_
  obtain ⟨hmem, hrd, hwr, h0, h1, h2, hz, hi, hj⟩ := ht
  refine ⟨?_, hi, hj, ?_, ?_, hrd, hwr, h0, h1, h2, hz⟩
  · rw [hmem, table_write_sep _ _ _ _ hs, table_swap]
  · rw [hmem, write_byte, ite_eq_left rfl]
    have hne (idx : Byte) : s.gpr .rsi ≠ s.gpr .rdi + BitVec.ofNat 64 idx.toNat := by
      intro he
      have hn := hs (s.gpr .rsi) (by rw [he, Mem.sub_ofNat_toNat _ (by omega_using [])]; exact idx.isLt)
      exact hn (by simp [BitVec.sub_self])
    rw [write_byte, ite_eq_right (hne _), write_byte, ite_eq_right (hne _)]
    have ht := table_swap s.mem (s.gpr .rdi) (i + 1#8)
      (j + s.mem (s.gpr .rdi + BitVec.ofNat 64 (i + 1#8).toNat))
    rw [← ht, table_get]
  · rw [hmem]
    exact stream_frame_step _ _ _ _ _ _

/-- The unconsumed data remains unchanged by a stream iteration. -/
theorem apply_step_tail (s : State) (i j : Byte) (n : Nat)
    (hn : n + 1 < 2 ^ 64)
    (hcx : s.gpr .rcx = i.setWidth 64) (h8 : s.gpr .r8 = j.setWidth 64)
    (hp : InRegions s.wr (s.gpr .rdi) 256) (hd : InRegions s.wr (s.gpr .rsi) 1)
    (hs : Mem.Sep (s.gpr .rdi) 256 (s.gpr .rsi) (n + 1)) :
    WP isa applyStep s fun t =>
      bytesAt t.mem (s.gpr .rsi + 1#64) n = bytesAt s.mem (s.gpr .rsi + 1#64) n := by
  refine WP.mono (apply_step s i j hcx h8 hp hd) fun t ht => ?_
  rw [ht.1]
  rw [bytes_write_sep _ _ _ _ _ (by omega_using [hn])
    (sep_symm (Offset.sep_base (s.gpr .rsi) (by decide) (by omega_using [hn])))]
  exact bytes_table_frame _ _ _ _ _ (by omega_using [hn]) (swap_frame _ _ _ _)
    (sep_symm (sep_tail hn hs))

structure LoopPost (s : State) (ctx : Context) (n : Nat) (t : State) : Prop where
  table : (contextAt t.mem (s.gpr .rdi)).table =
    (update ctx (bytesAt s.mem (s.gpr .rsi) n)).1.table
  i : t.gpr .rcx = (update ctx (bytesAt s.mem (s.gpr .rsi) n)).1.i.setWidth 64
  j : t.gpr .r8 = (update ctx (bytesAt s.mem (s.gpr .rsi) n)).1.j.setWidth 64
  data : bytesAt t.mem (s.gpr .rsi) n = (update ctx (bytesAt s.mem (s.gpr .rsi) n)).2
  frame : StreamFrame (s.gpr .rdi) (s.gpr .rsi) n s.mem t.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  p : t.gpr .rdi = s.gpr .rdi

/-- Streaming correctness by induction on the public byte count. -/
theorem apply_loop (n : Nat) (s : State) (ctx : Context)
    (hn : n + 1 < 2 ^ 64)
    (htable : (contextAt s.mem (s.gpr .rdi)).table = ctx.table)
    (hcx : s.gpr .rcx = ctx.i.setWidth 64) (h8 : s.gpr .r8 = ctx.j.setWidth 64)
    (hlen : s.gpr .rdx = BitVec.ofNat 64 (n + 1))
    (hp : InRegions s.wr (s.gpr .rdi) 256)
    (hd : InRegions s.wr (s.gpr .rsi) (n + 1))
    (hs : Mem.Sep (s.gpr .rdi) 256 (s.gpr .rsi) (n + 1)) :
    WP isa (.loop applyStep .ne) s (LoopPost s ctx (n + 1)) := by
  induction n generalizing s ctx with
  | zero =>
    have hd1 : InRegions s.wr (s.gpr .rsi) 1 := hd
    have hctx : ({ table := (contextAt s.mem (s.gpr .rdi)).table, i := ctx.i, j := ctx.j } :
        Context) = ctx := context_ext htable rfl rfl
    have hstep := apply_step_table s ctx.i ctx.j hcx h8 hp hd1 hs
    rw [hctx] at hstep
    obtain ⟨tr, t, he, ht⟩ := hstep
    obtain ⟨htab, hti, htj, hbyte, hf, hrd, hwr, hp0, _, hcount, hz⟩ := ht
    have hz' : t.zf = some true := by rw [hz, hlen]; rfl
    have hbytes (m : Mem) : bytesAt m (s.gpr .rsi) 1 = [m (s.gpr .rsi)] := by
      simp [bytesAt]
    refine ⟨_, t, .loopExit he ?_, ?_⟩
    · simp only [eval, hz', Option.map_some]
      rfl
    · constructor
      · simpa only [Nat.zero_add, hbytes, update] using htab
      · simpa only [Nat.zero_add, hbytes, update] using hti
      · simpa only [Nat.zero_add, hbytes, update] using htj
      · simp only [Nat.zero_add, hbytes, update, hbyte]
      · exact hf
      · exact hrd
      · exact hwr
      · exact hp0
  | succ n ih =>
    have hd1 : InRegions s.wr (s.gpr .rsi) 1 := by
      have hh := region_offset _ _ _ 0 1 (by decide) (by omega_using []) hd
      simpa only [BitVec.add_zero] using hh
    have hs1 : Mem.Sep (s.gpr .rdi) 256 (s.gpr .rsi) 1 := fun x hx hy => hs x hx (by omega_using [hy])
    have hctx : ({ table := (contextAt s.mem (s.gpr .rdi)).table, i := ctx.i, j := ctx.j } :
        Context) = ctx := context_ext htable rfl rfl
    have hstep := apply_step_table s ctx.i ctx.j hcx h8 hp hd1 hs1
    rw [hctx] at hstep
    obtain ⟨tr, t, he, ht⟩ := hstep
    obtain ⟨htab, hti, htj, hbyte, hf, hrd, hwr, hp0, hdptr, hcount, hz⟩ := ht
    have htail : bytesAt t.mem (s.gpr .rsi + 1#64) (n + 1) =
        bytesAt s.mem (s.gpr .rsi + 1#64) (n + 1) := by
      obtain ⟨_, u, he', hh⟩ := apply_step_tail s ctx.i ctx.j (n + 1) hn hcx h8 hp hd1 hs
      obtain ⟨_, rfl⟩ := Exec.det he' he
      exact hh
    have htlen : t.gpr .rdx = BitVec.ofNat 64 (n + 1) := by
      rw [hcount, hlen]
      exact Offset.ofNat_sub_ofNat (by omega_using [])
    have hpt : InRegions t.wr (t.gpr .rdi) 256 := by rw [hwr, hp0]; exact hp
    have hdt : InRegions t.wr (t.gpr .rsi) (n + 1) := by
      rw [hwr, hdptr]
      exact region_offset _ _ _ 1 (n + 1) (by decide) (by omega_using []) hd
    have hst : Mem.Sep (t.gpr .rdi) 256 (t.gpr .rsi) (n + 1) := by
      rw [hp0, hdptr]
      exact sep_tail hn hs
    have htab' : (contextAt t.mem (t.gpr .rdi)).table = (step ctx).1.table := by
      rw [hp0]; exact htab
    obtain ⟨tr', u, he', hu⟩ := ih t (step ctx).1 (by omega_using [hn]) htab' hti htj htlen hpt hdt hst
    refine ⟨_, u, .loopNext he ?_ he', ?_⟩
    · have hnz : BitVec.ofNat 64 (n + 1 + 1) - 1#64 ≠ 0#64 := by
        rw [Offset.ofNat_sub_ofNat (by omega_using [])]
        intro hz0
        have hh := congrArg BitVec.toNat hz0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hn])] at hh
        change n + 1 + 1 - 1 = 0 at hh
        omega_using [hh]
      rw [hlen] at hz
      simp only [eval, hz, Option.map_some, beq_eq_false_iff_ne.mpr hnz, Bool.not_false]
    · have hresult : update ctx (bytesAt s.mem (s.gpr .rsi) (n + 1 + 1)) =
          ((update (step ctx).1 (bytesAt t.mem (t.gpr .rsi) (n + 1))).1,
            (s.mem (s.gpr .rsi) ^^^ (step ctx).2) ::
              (update (step ctx).1 (bytesAt t.mem (t.gpr .rsi) (n + 1))).2) := by
        rw [bytes_cons, hdptr, htail]
        rfl
      constructor
      · rw [hresult, ← hp0]; exact hu.table
      · rw [hresult]; exact hu.i
      · rw [hresult]; exact hu.j
      · rw [bytes_cons, hresult]
        have hh : u.mem (s.gpr .rsi) = t.mem (s.gpr .rsi) := by
          have hf' := hu.frame
          rw [hp0, hdptr] at hf'
          exact stream_head _ _ _ _ _ hn hf' hs
        rw [hh, hbyte, ← hdptr, hu.data]
      · have hf' := hu.frame
        rw [hp0, hdptr] at hf'
        exact stream_frame_trans_tail hf hf'
      · exact hu.rd.trans hrd
      · exact hu.wr.trans hwr
      · exact hu.p.trans hp0

theorem apply_finish (s : State) (ctx : Context) (d : Addr) (n : Nat) (hn : n < 2 ^ 64)
    (htable : (contextAt s.mem (s.gpr .rdi)).table = ctx.table)
    (hcx : s.gpr .rcx = ctx.i.setWidth 64) (h8 : s.gpr .r8 = ctx.j.setWidth 64)
    (hp : InRegions s.wr (s.gpr .rdi) 258)
    (hs : Mem.Sep d n (s.gpr .rdi) 258) :
    WP isa (.block [.store8 (at_ .rdi 256) .rcx, .store8 (at_ .rdi 257) .r8]) s fun t =>
      contextAt t.mem (s.gpr .rdi) = ctx ∧ bytesAt t.mem d n = bytesAt s.mem d n ∧
      t.mem = (s.mem.write (s.gpr .rdi + 256#64) 1 ctx.i).write (s.gpr .rdi + 257#64) 1 ctx.j := by
  have h256 := region_offset _ _ _ 256 1 (by decide) (by decide) hp
  have h257 := region_offset _ _ _ 257 1 (by decide) (by decide) hp
  rrun [h256, h257, hcx, h8, writeW_byte8, low_byte]
  refine ⟨?_, ?_⟩
  · rw [context_finish, htable]
  · rw [bytes_write_sep _ _ _ _ _ hn (sep_offset_right hs (by decide) (by decide)),
      bytes_write_sep _ _ _ _ _ hn (sep_offset_right hs (by decide) (by decide))]

theorem apply_start (s : State) (hp : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 258) :
    WP isa (.block [.movzx8 .rcx (at_ .rdi 256), .movzx8 .r8 (at_ .rdi 257),
      .alu .test .rdx (.reg .rdx)]) s fun t =>
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .rdi = s.gpr .rdi ∧ t.gpr .rsi = s.gpr .rsi ∧ t.gpr .rdx = s.gpr .rdx ∧
      t.gpr .rcx = (contextAt s.mem (s.gpr .rdi)).i.setWidth 64 ∧
      t.gpr .r8 = (contextAt s.mem (s.gpr .rdi)).j.setWidth 64 ∧
      t.zf = some (s.gpr .rdx &&& s.gpr .rdx == 0#64) := by
  have h256 := region_offset _ _ _ 256 1 (by decide) (by decide) hp
  have h257 := region_offset _ _ _ 257 1 (by decide) (by decide) hp
  rrun [h256, h257, contextAt]
  exact ⟨rfl, rfl, rfl⟩

/-- Memory changed only within the context and the data. -/
def ApplyFrame (p d : Addr) (n : Nat) (m m' : Mem) : Prop :=
  ∀ x, ¬ (x - p).toNat < 258 → ¬ (x - d).toNat < n → m' x = m x

theorem apply_ok (s : State)
    (hp : InRegions s.wr (s.gpr .rdi) 258)
    (hd : InRegions s.wr (s.gpr .rsi) (s.gpr .rdx).toNat)
    (hs : Mem.Sep (s.gpr .rdi) 258 (s.gpr .rsi) (s.gpr .rdx).toNat) :
    WP isa VG.Impl.Rc4.X86_64.apply s fun t =>
      let result := update (contextAt s.mem (s.gpr .rdi))
        (bytesAt s.mem (s.gpr .rsi) (s.gpr .rdx).toNat)
      (contextAt t.mem (s.gpr .rdi) = result.1 ∧
        bytesAt t.mem (s.gpr .rsi) (s.gpr .rdx).toNat = result.2) ∧
      ApplyFrame (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx).toNat s.mem t.mem := by
  have hpRead : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 258 := by
    obtain ⟨region, hr, hc⟩ := hp
    exact ⟨region, List.mem_append_right _ hr, hc⟩
  unfold VG.Impl.Rc4.X86_64.apply
  refine WP.seq (WP.mono (apply_start s hpRead) fun a ha => ?_)
  obtain ⟨ham, har, haw, ha0, ha1, ha2, ha12, ha13, haz⟩ := ha
  refine WP.ite (s.gpr .rdx == 0#64) (by simp only [eval, haz, BitVec.and_self]) (fun hz => ?_)
    (fun hnz => ?_)
  · have hz' : s.gpr .rdx = 0#64 := beq_iff_eq.mp hz
    refine WP.block_nil ?_
    simp only [hz', ham]
    exact ⟨⟨context_ext rfl rfl rfl, rfl⟩, fun _ _ _ => rfl⟩
  · have hnz' : s.gpr .rdx ≠ 0#64 := beq_eq_false_iff_ne.mp hnz
    obtain ⟨n, hnEq⟩ := Nat.exists_eq_succ_of_ne_zero (show (s.gpr .rdx).toNat ≠ 0 by
      intro h; exact hnz' (BitVec.eq_of_toNat_eq h))
    change (s.gpr .rdx).toNat = n + 1 at hnEq
    have hbound : n + 1 < 2 ^ 64 := by rw [← hnEq]; exact (s.gpr .rdx).isLt
    have hpa : InRegions a.wr (a.gpr .rdi) 256 := by
      rw [haw, ha0]
      have hh := region_offset _ _ _ 0 256 (by decide) (by decide) hp
      simpa only [BitVec.add_zero] using hh
    have hda : InRegions a.wr (a.gpr .rsi) (n + 1) := by rw [haw, ha1, ← hnEq]; exact hd
    have hsa : Mem.Sep (a.gpr .rdi) 256 (a.gpr .rsi) (n + 1) := by
      rw [ha0, ha1, ← hnEq]
      exact fun x hx hy => hs x (by omega_using [hx]) hy
    have htable : (contextAt a.mem (a.gpr .rdi)).table = (contextAt s.mem (s.gpr .rdi)).table := by
      rw [ham, ha0]
    have hlen : a.gpr .rdx = BitVec.ofNat 64 (n + 1) := by
      rw [ha2, ← hnEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine WP.seq (WP.mono (apply_loop n a (contextAt s.mem (s.gpr .rdi)) hbound htable ha12 ha13
      hlen hpa hda hsa) fun b hb => ?_)
    have hpb : InRegions b.wr (b.gpr .rdi) 258 := by rw [hb.wr, hb.p, haw, ha0]; exact hp
    have hsb : Mem.Sep (s.gpr .rsi) (n + 1) (b.gpr .rdi) 258 := by
      rw [hb.p, ha0, ← hnEq]
      exact sep_symm hs
    have htab : (contextAt b.mem (b.gpr .rdi)).table =
        (update (contextAt s.mem (s.gpr .rdi)) (bytesAt a.mem (a.gpr .rsi) (n + 1))).1.table := by
      rw [hb.p]; exact hb.table
    refine WP.mono (apply_finish b _ (s.gpr .rsi) (n + 1) (by omega_using [hnEq]) htab hb.i hb.j hpb hsb)
      fun t ⟨htc, htd, htm⟩ => ?_
    have hdata := hb.data
    rw [ha1, ham] at hdata
    rw [hb.p, ha0, ham, ha1] at htc
    rw [hnEq]
    refine ⟨⟨htc, htd.trans hdata⟩, ?_⟩
    intro x hx hy
    have hf := hb.frame
    rw [ha0, ha1, ham] at hf
    rw [htm, hb.p, ha0]
    have h1 : x ≠ s.gpr .rdi + 256#64 := by
      intro he; apply hx; rw [he, Mem.sub_ofNat_toNat _ (by decide)]; decide
    have h2 : x ≠ s.gpr .rdi + 257#64 := by
      intro he; apply hx; rw [he, Mem.sub_ofNat_toNat _ (by decide)]; decide
    rw [write_byte, ite_eq_right h2, write_byte, ite_eq_right h1]
    exact hf x (by omega_using [hx]) hy

end VG.Proof.Rc4.X86_64

end

end

/-! # RC4 on x86-64: verified against the shared contracts -/

@[expose] public section

namespace VG.Proof.Rc4.X86_64
open VG VG.X86_64 VG.Impl.Rc4.X86_64 VG.Spec.Rc4 VG.Proof.Rc4
open VG.Proof.MlKem.X86_64 (Keep WP.keep writesOnly gprPreserved_of)

/-! ## Initialization -/

/-- The contract the proof of `vg_rc4_init` is written against. -/
def initX : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩
    let ctx : Region := ⟨s.gpr .rdx, 258⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [key] ∧ s.wr = [ctx] ∧ key.Disjoint ctx ∧ ret.Disjoint ctx
  post s s' :=
    match Spec.Rc4.init (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) with
    | .ok c => (s'.gpr .rax).setWidth 32 = 0 ∧ contextAt s'.mem (s.gpr .rdx) = c
    | .error .invalidKeyLength => (s'.gpr .rax).setWidth 32 = 1
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx

/-- The registers the code writes. -/
def written : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

theorem init_correct (s : State) (hs : initX.pre s) :
    ∃ t s', Exec isa init s t s' ∧ abiPreserved s s' ∧ initX.post s s' := by
  obtain ⟨hrd, hwr, hkc, hrc⟩ := hs
  have hp : InRegions s.wr (s.gpr .rdx) 258 :=
    ⟨⟨s.gpr .rdx, 258⟩, by rw [hwr]; exact List.mem_cons_self, Region.contains_self _ _⟩
  have hk : InRegions (s.rd ++ s.wr) (s.gpr .rdi) (s.gpr .rsi).toNat :=
    ⟨⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩, by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _),
      Region.contains_self _ _⟩
  have hsep : Mem.Sep (s.gpr .rdi) (s.gpr .rsi).toNat (s.gpr .rdx) 256 :=
    fun x hx hy => hkc x (by simp only [Region.Contains]; omega_using [hx]) (by simp only [Region.Contains]; omega_using [hy])
  obtain ⟨tr, t, he, ⟨hpost, hf⟩, hkeep⟩ := WP.keep written (init_ok s hp hk hsep) (by lit_decide)
  have hframe : Frame s.wr s.mem t.mem := by
    intro x hx
    refine hf x fun hlt => hx ⟨s.gpr .rdx, 258⟩ (by rw [hwr]; exact List.mem_cons_self) ?_
    simp only [Region.Contains]
    omega_using [hlt]
  refine ⟨tr, t, he, abiPreserved_of_exec (by lit_decide) he
    (gprPreserved_of hkeep (by decide) hframe ?_), ?_⟩
  · intro r hr
    rw [hwr] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact hrc
  · unfold initX
    dsimp only
    revert hpost
    cases Spec.Rc4.init (bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) with
    | ok c => intro hpost; exact ⟨by rw [hpost.1]; rfl, hpost.2⟩
    | error e => cases e; intro hpost; rw [hpost]; rfl

theorem init_ct : ConstantTime isa initX.pre initX.pub init := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rsi, .rdx]) ?_
    (by taint_decide)
  intro s₁ s₂ _ _ h
  apply Taint.agree_ofRegs
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def initSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 1 | .rdx => 0x2000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 1⟩]
  wr := [⟨0x2000, 258⟩]

theorem init_verified : Verified target init (Spec.Rc4.initContract abi) :=
  Verified.of_correct init_correct init_ct (by
    sig_implies [Spec.Rc4.initContract, Spec.Rc4.initSig, Spec.Rc4.initPost, initX, abi, argRegs]
      [initSat]
      using initSat)

/-! ## The stream function -/

/-- The contract the proof of `vg_rc4_apply` is written against. -/
def applyX : Contract isa where
  pre s :=
    let ctx : Region := ⟨s.gpr .rdi, 258⟩
    let data : Region := ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [] ∧ s.wr = [ctx, data] ∧ ctx.Disjoint data ∧ ret.Disjoint ctx ∧
      ret.Disjoint data
  post s s' :=
    let result := update (contextAt s.mem (s.gpr .rdi))
      (bytesAt s.mem (s.gpr .rsi) (s.gpr .rdx).toNat)
    contextAt s'.mem (s.gpr .rdi) = result.1 ∧
      bytesAt s'.mem (s.gpr .rsi) (s.gpr .rdx).toNat = result.2
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧
    [(s₁.mem (s₁.gpr .rdi + 256)).toNat] = [(s₂.mem (s₂.gpr .rdi + 256)).toNat]

theorem apply_correct (s : State) (hs : applyX.pre s) :
    ∃ t s', Exec isa apply s t s' ∧ abiPreserved s s' ∧ applyX.post s s' := by
  obtain ⟨_, hwr, hcd, hrc, hrd⟩ := hs
  have hp : InRegions s.wr (s.gpr .rdi) 258 :=
    ⟨⟨s.gpr .rdi, 258⟩, by rw [hwr]; exact List.mem_cons_self, Region.contains_self _ _⟩
  have hd : InRegions s.wr (s.gpr .rsi) (s.gpr .rdx).toNat :=
    ⟨⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩, by rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self,
      Region.contains_self _ _⟩
  have hsep : Mem.Sep (s.gpr .rdi) 258 (s.gpr .rsi) (s.gpr .rdx).toNat :=
    fun x hx hy => hcd x (by simp only [Region.Contains]; omega_using [hx]) (by simp only [Region.Contains]; omega_using [hy])
  obtain ⟨tr, t, he, ⟨hpost, hf⟩, hkeep⟩ := WP.keep written (apply_ok s hp hd hsep) (by lit_decide)
  have hframe : Frame s.wr s.mem t.mem := by
    intro x hx
    refine hf x (fun hlt => hx ⟨s.gpr .rdi, 258⟩ (by rw [hwr]; exact List.mem_cons_self) ?_)
      (fun hlt => hx ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩
        (by rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_)
    · simp only [Region.Contains]; omega_using [hlt]
    · simp only [Region.Contains]; omega_using [hlt]
  refine ⟨tr, t, he, abiPreserved_of_exec (by lit_decide) he
    (gprPreserved_of hkeep (by decide) hframe ?_), hpost⟩
  intro r hr
  rw [hwr] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hrc
  · exact hrd

structure EntryAgree (a b : State) : Prop where
  p : a.gpr .rdi = b.gpr .rdi
  data : a.gpr .rsi = b.gpr .rsi
  len : a.gpr .rdx = b.gpr .rdx
  i : (contextAt a.mem (a.gpr .rdi)).i = (contextAt b.mem (b.gpr .rdi)).i

def ReadValid (s : State) : Prop := InRegions (s.rd ++ s.wr) (s.gpr .rdi) 258

def startBlock : List Instr :=
  [.movzx8 .rcx (at_ .rdi 256), .movzx8 .r8 (at_ .rdi 257), .alu .test .rdx (.reg .rdx)]

/-- The PRGA index `i` is loaded from the context, where the taint analysis
takes it for secret: it may leak, so it is public. -/
theorem apply_start_ct : RelCT isa (fun a b => ReadValid a ∧ ReadValid b ∧ EntryAgree a b)
    (.block startBlock) fun a b =>
      VG.X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx]) a b ∧ a.zf = b.zf := by
  intro a b tr tr' a' b' ⟨hpa, hpb, hab⟩ ea eb
  have hct : RelCT isa (fun a b => EntryAgree a b) (.block startBlock) fun _ _ => True :=
    RelCT.taint (A := taint) (Taint.ofRegs [.rdi, .rsi, .rdx]) (fun a b h => by
      apply Taint.agree_ofRegs
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h.p
      · exact h.data
      · exact h.len) (by taint_decide)
  obtain ⟨htrace, -⟩ := hct a b tr tr' a' b' hab ea eb
  obtain ⟨_, u, eu, hau⟩ := apply_start a hpa
  obtain ⟨_, rfl⟩ := Exec.det eu ea
  obtain ⟨_, v, ev, hbv⟩ := apply_start b hpb
  obtain ⟨_, rfl⟩ := Exec.det ev eb
  obtain ⟨_, _, _, ha0, ha1, ha2, ha12, _, haz⟩ := hau
  obtain ⟨_, _, _, hb0, hb1, hb2, hb12, _, hbz⟩ := hbv
  refine ⟨htrace, Taint.agree_ofRegs fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ha0.trans (hab.p.trans hb0.symm)
    · exact ha1.trans (hab.data.trans hb1.symm)
    · exact ha2.trans (hab.len.trans hb2.symm)
    · rw [ha12, hb12, hab.i]
  · rw [haz, hbz, hab.len]

theorem apply_ct : ConstantTime isa ReadValid EntryAgree apply := by
  apply RelCT.constantTime (Q := fun _ _ => True)
  unfold apply
  refine RelCT.seq apply_start_ct (RelCT.ite ?_ ?_ ?_)
  · intro a b ⟨_, hz⟩
    simp only [eval, hz]
  · exact RelCT.taint (A := taint) (Taint.ofRegs []) (fun _ _ _ => Taint.agree_ofRegs (by simp))
      (by taint_decide)
  · exact RelCT.taint (A := taint) (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx]) (fun _ _ h => h.1.1)
      (by taint_decide)

theorem apply_ct' : ConstantTime isa applyX.pre applyX.pub apply := by
  intro s₁ s₂ tr₁ tr₂ t₁ t₂ h₁ h₂ hp e₁ e₂
  have hv (s : State) (h : applyX.pre s) : ReadValid s :=
    ⟨⟨s.gpr .rdi, 258⟩, List.mem_append_right _ (by rw [h.2.1]; exact List.mem_cons_self),
      Region.contains_self _ _⟩
  exact apply_ct s₁ s₂ tr₁ tr₂ t₁ t₂ (hv s₁ h₁) (hv s₂ h₂)
    ⟨hp.1, hp.2.1, hp.2.2.1, BitVec.eq_of_toNat_eq (List.cons.inj hp.2.2.2).1⟩ e₁ e₂

def applySat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 1 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 258⟩, ⟨0x2000, 1⟩]

theorem apply_verified : Verified target apply (Spec.Rc4.applyContract abi) :=
  Verified.of_correct apply_correct apply_ct' (by
    sig_implies [Spec.Rc4.applyContract, Spec.Rc4.applySig, Spec.Rc4.applyPost, Spec.Rc4.applyLeak,
      applyX, abi, argRegs] [applySat]
      using applySat)

end VG.Proof.Rc4.X86_64
