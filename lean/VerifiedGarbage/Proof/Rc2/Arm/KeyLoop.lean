module

public import VerifiedGarbage.Proof.Rc2.Arm.KeySteps
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Impl.Rc2.Arm.ExpandKey
public import VerifiedGarbage.Proof.Rc2.Arm.Lookup
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Rc2.PiLit
import VerifiedGarbage.Proof.Framework.WriteBytes

/-! ### `Rc2.Arm.PiScan`, which this module and modules that import it used -/

section

/-!
# RC2 on ARMv7: the lookups in PITABLE

`piLookup` visits the 256 bytes of the static `VG_RC2_PITABLE` as 32 rows of
two words, and leaves in `r3` PITABLE's byte at the low byte of `r3`
(`piLookup_ok`), given the table at the static's address (`PiAt`). Each
row's words are multiplied by a bit that is 1 exactly when the index is one
of the row's eight entries (`rowBit`) and added to their columns' registers,
which then hold the two words of the index's row (`piRows_ok`); the index's
word of the two, and its byte of that word, are then chosen by bits of the
index (`pick_shift`). The lookup keeps `lr`, so that, as the function
`vg_rc2_pi_lookup`, it returns to its caller (`piCall_ok`).
-/

@[expose] public section

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Impl.Rc2.Arm

/-- PITABLE at the 32-bit address `T`: readable, within the address space,
and holding PITABLE's bytes. -/
structure PiTab (T : BitVec 32) (s : State) : Prop where
  fit : T.toNat + 256 ≤ 2 ^ 32
  rd : (⟨State.addr T, 256⟩ : Region) ∈ s.rd
  held : ∀ i < 256, s.mem (State.addr T + BitVec.ofNat 64 i) = Spec.Rc2.piTable.getD i 0

/-- `PiTab`, at the address of `VG_RC2_PITABLE` in `s`. -/
structure PiAt (T : BitVec 32) (s : State) : Prop extends PiTab T s where
  syms : s.syms Impl.Rc2.piSym = T

theorem PiTab.keep {T : BitVec 32} {rs : List Reg} {s s' : State} (h : PiTab T s) (k : Keep rs s s') :
    PiTab T s' := ⟨h.fit, by rw [k.rd]; exact h.rd, by rw [k.mem]; exact h.held⟩

/-- The registers a lookup writes. -/
def piRegs : List Reg := [.r3, .r12, .r2, .r9, .r10, .r11]

/-- The registers `vg_rc2_pi_loop` writes. -/
def loopRegs : List Reg := [.r0, .r3, .r12, .r2, .r9, .r10, .r11]

/-- The registers a call of the loop writes: those the call leaves unknown
too. -/
def piCallRegs : List Reg := [.r0, .r3, .r12, .r2, .r9, .r10, .r11, .lr]

/-- The registers the rows of a lookup write. -/
def piRowRegs : List Reg := [.r12, .r9, .r10, .r11]

/-- A row: each column's register gains the row's word of the column times
the row's bit. -/
theorem piRow_ok (s : State) {n r : Nat} (hn : n < 256) (hr : r < 32)
    (h3 : s.gpr .r3 = BitVec.ofNat 32 n)
    (hin0 : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r2 + BitVec.ofNat 32 (8 * r))) 4)
    (hin1 : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r2 + BitVec.ofNat 32 (8 * r + 4))) 4) :
    ∃ s', runBlock isa (piRow r) s = some s' ∧
      s'.gpr .r9 = s.mem.readW (State.addr (s.gpr .r2 + BitVec.ofNat 32 (8 * r))) 32 *
        (if n / 8 = r then 1 else 0 : BitVec 32) + s.gpr .r9 ∧
      s'.gpr .r10 = s.mem.readW (State.addr (s.gpr .r2 + BitVec.ofNat 32 (8 * r + 4))) 32 *
        (if n / 8 = r then 1 else 0 : BitVec 32) + s.gpr .r10 ∧
      Keep piRowRegs s s' := by
  have er := encodable_row hr
  have ho0 : 8 * r < 4096 := by omega_arith
  have ho1 : 8 * r + 4 < 4096 := by omega_arith
  have bit := rowBit hn hr
  refine ⟨_, by
    simp only [piRow, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, State.load32,
      gpr_setReg, mem_setReg, rd_setReg, wr_setReg, reduceCtorEq, hin0, hin1, er, encodable_imm, ho0, ho1,
      Nat.reduceLeDiff, and_self, ite_true, ite_false]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ite_true, ite_false]
    rw [h3, bit]
  · simp only [gpr_setReg, reduceCtorEq, ite_true, ite_false]
    rw [h3, bit]
  · constructor
    · intro q hq
      simp only [piRowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      obtain ⟨h12, h9, h10, h11⟩ := hq
      simp only [gpr_setReg, h12, h9, h10, h11, ite_false]
    · rfl
    · rfl
    · rfl

/-- The word at offset `d` of row `r` of the table at `T` in the memory `m`. -/
def tw (m : Mem) (T : BitVec 32) (d r : Nat) : BitVec 32 := m.readW (State.addr T + BitVec.ofNat 64 (8 * r + d)) 32

/-- The state of the lookup from `s₀` with the rows before `k` visited. -/
structure PiScanAt (s₀ : State) (T : BitVec 32) (n k : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = BitVec.ofNat 32 n
  r2 : s.gpr .r2 = T
  r9 : s.gpr .r9 = if n / 8 < k then tw s₀.mem T 0 (n / 8) else 0
  r10 : s.gpr .r10 = if n / 8 < k then tw s₀.mem T 4 (n / 8) else 0
  keep : Keep piRowRegs s₀ s

theorem piRows_ok {s₀ : State} {T : BitVec 32} {n : Nat} (hn : n < 256) (hT : PiTab T s₀) :
    ∀ k ≤ 32, ∀ s, PiScanAt s₀ T n 0 s →
      WP isa (.block ((List.range k).flatMap piRow)) s (PiScanAt s₀ T n k) := by
  intro k hk
  induction k with
  | zero => intro s hs; exact WP.block_nil hs
  | succ k ih =>
    intro s hs
    rw [flatMap_succ, WP.block_append_iff]
    refine WP.mono (ih (by omega_arith) s hs) fun t ht => ?_
    have fit := hT.fit
    have ea : ∀ d < 8, State.addr (t.gpr .r2 + BitVec.ofNat 32 (8 * k + d)) =
        State.addr T + BitVec.ofNat 64 (8 * k + d) := fun d hd => by
      rw [ht.r2, addr_add (k := 8 * k + d) (by omega_arith)]
    have hin : ∀ d ≤ 4, InRegions (t.rd ++ t.wr) (State.addr (t.gpr .r2 + BitVec.ofNat 32 (8 * k + d))) 4 :=
      fun d hd => by
        rw [ht.keep.rd, ht.keep.wr, ea d (by omega_arith)]
        exact ⟨_, List.mem_append_left _ hT.rd, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
    obtain ⟨u, run, u9, u10, uk⟩ := piRow_ok t (r := k) hn (by omega_arith) ht.r3 (hin 0 (by decide))
      (hin 4 (by decide))
    refine WP.of_runBlock ⟨u, run, ?_, ?_, ?_, ?_, ht.keep.trans uk⟩
    · rw [uk.reg .r3 (by decide), ht.r3]
    · rw [uk.reg .r2 (by decide), ht.r2]
    · have e0 := ea 0 (by decide)
      rw [Nat.add_zero] at e0
      rw [u9, ht.r9, ht.keep.mem, e0]
      exact acc_step (tw s₀.mem T 0) (n / 8) k
    · rw [u10, ht.r10, ht.keep.mem, ea 4 (by decide)]
      exact acc_step (tw s₀.mem T 4) (n / 8) k

/-- The two conditional shifts: by `8 (n % 4)`. -/
theorem pick_shift (W : BitVec 32) (n : Nat) :
    (if n / 2 % 2 = 1 then (if n % 2 = 1 then W >>> 8 else W) >>> 16 else (if n % 2 = 1 then W >>> 8 else W)) =
      W >>> (8 * (n % 4)) := by
  have h4 : n % 4 = n % 2 + 2 * (n / 2 % 2) := by omega_arith
  rw [h4]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> rcases Nat.mod_two_eq_zero_or_one (n / 2) with h1 | h1 <;>
    rw [h0, h1]
  · exact (BitVec.ushiftRight_zero W).symm
  · rfl
  · rfl
  · exact (BitVec.shiftRight_add W 8 16).symm

/-- The low byte of `w >>> k`. -/
theorem shift_and_255 (w : BitVec 32) (k : Nat) : w >>> k &&& 255 = (w.extractLsb' k 8).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    show (255 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))).symm

/-- A byte, as a word. -/
theorem byte_ofNat (x : Byte) : x.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- The lookup: `r3 := PITABLE[r3 & 255]`; only `piRegs` are written. -/
theorem piLookup_ok (s : State) {T : BitVec 32} (hT : PiAt T s) :
    WP isa piLookup s (fun s' =>
      s'.gpr .r3 = (Spec.Rc2.pi ((s.gpr .r3).setWidth 8)).setWidth 32 ∧ Keep piRegs s s') := by
  obtain ⟨x, hx⟩ : ∃ x, (s.gpr .r3).setWidth 8 = x := ⟨_, rfl⟩
  have hn := x.isLt
  obtain ⟨b2, b1, b0⟩ := idxBits hn
  rw [hx]
  unfold piLookup
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (Q := fun s₁ => PiScanAt s₁ T x.toNat 0 s₁ ∧ Keep piRegs s s₁) (WP.of_runBlock ⟨_, by
      simp only [mask, imm, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec,
        Op2.eval, Option.map_some, Nat.reduceLeDiff, Nat.reduceSub, and_self, ite_true]
      rfl, ?_⟩) fun s₁ ⟨h₁, k₁⟩ => ?_
  · refine ⟨⟨?_, ?_, ?_, ?_, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩, ?_⟩
    · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
      rw [maskBits _ 8 (by decide), hx, byte_ofNat]
    · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true, syms_setReg]
      exact hT.syms
    · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
      rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
    · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
      rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
    · constructor
      · intro r hr
        simp only [piRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨h3, _, h2, h9, h10, _⟩ := hr
        simp only [gpr_setReg, h3, h2, h9, h10, ite_false]
      · rfl
      · rfl
      · rfl
  have hT₁ : PiTab T s₁ := hT.toPiTab.keep k₁
  rw [WP.block_append_iff]
  refine WP.mono (piRows_ok hn hT₁ 32 (Nat.le_refl _) s₁ h₁) fun v hv => ?_
  have e255 : encodable (255 : BitVec 32) = true := by decide
  refine WP.of_runBlock ⟨_, by
    simp only [piSelect, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some,
      encodable_imm, e255, Nat.reduceLeDiff, and_self, ite_true]
    rfl, ?_, ?_⟩
  · have hq : x.toNat / 8 < 32 := by omega_arith
    have hk : x.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    simp only [gpr_setReg, reduceCtorEq, ite_true, ite_false]
    rw [hv.r3, hv.r9, hv.r10, ite_eq_left hq, ite_eq_left hq, b2, b1, b0, sub_select, sub_select, sub_select,
      pick_shift, shift_and_255]
    refine congrArg (BitVec.setWidth 32) ?_
    have hw : (if x.toNat / 4 % 2 = 1 then tw s₁.mem T 4 (x.toNat / 8) else tw s₁.mem T 0 (x.toNat / 8)) =
        s₁.mem.readW (State.addr T + BitVec.ofNat 64 (4 * (x.toNat / 4))) 32 := by
      unfold tw
      by_cases hc : x.toNat / 4 % 2 = 1
      · rw [ite_eq_left hc, show 8 * (x.toNat / 8) + 4 = 4 * (x.toNat / 4) by omega_arith]
      · rw [ite_eq_right hc, show 8 * (x.toNat / 8) + 0 = 4 * (x.toNat / 4) by omega_arith]
    rw [hw, ← Mem.readW_byte _ _ hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod, hT₁.held _ hn]
    rfl
  · refine (k₁.trans (hv.keep.weaken (by
      intro r hr; simp only [piRowRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h <;> subst h <;> decide))).trans ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [piRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h3, h12, _, h9, h10, _⟩ := hr
    simp only [gpr_setReg, h12, h3, h9, h10, ite_false]

end VG.Proof.Rc2.Arm

end

end

@[expose] public section

section

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Impl.Rc2.Arm

/-- A block keeps the addresses of statics. -/
theorem runBlock_syms {is : List Instr} {s s' : State} (h : runBlock isa is s = some s') :
    s'.syms = s.syms := by
  induction is generalizing s with
  | nil => rw [runBlock_nil, Option.some.injEq] at h; rw [h]
  | cons i is ih =>
    rw [runBlock_cons] at h
    cases he : exec i s with
    | none => rw [he, runStep, Option.bind_none] at h; cases h
    | some s₁ => rw [he, runStep_some] at h; exact (ih h).trans (exec_syms he)

/-- The table, after a block that keeps memory and regions. -/
theorem PiAt.run {T : BitVec 32} {rs : List Reg} {is : List Instr} {s s' : State} (h : PiAt T s)
    (run : runBlock isa is s = some s') (k : Keep rs s s') : PiAt T s' :=
  ⟨h.toPiTab.keep k, by rw [runBlock_syms run]; exact h.syms⟩


end VG.Proof.Rc2.Arm

end

/-! # A bounded loop rule and frame invariant for key expansion -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Impl.Rc2.Arm

theorem forwardLoop (body : Prog isa) (I : Nat → State → Prop) (stop : Nat)
    (step : ∀ i < stop, ∀ s, I i s → WP isa body s (fun s' =>
      I (i + 1) s' ∧ zeroFlag s' = some (decide (i + 1 = stop))))
    (i : Nat) (hi : i < stop) (s : State) (hs : I i s) :
    WP isa (.loop body .ne) s (I stop) := by
  let Inv (n : Nat) (s : State) := ∃ i, i < stop ∧ stop - i = n ∧ I i s
  refine WP.loop (M := isa) Inv ?_ (stop - i) s ⟨i, hi, rfl, hs⟩
  intro n s ⟨j, hj, hn, hI⟩
  apply WP.mono (step j hj s hI)
  intro s' h'
  by_cases he : j + 1 = stop
  · left
    constructor
    · simp only [eval_nonzero, h'.2, he, decide_true, Option.map_some, Bool.not_true]
    · rw [he] at h'
      exact h'.1
  · right
    constructor
    · simp only [eval_nonzero, h'.2, he, decide_false, Option.map_some, Bool.not_false]
    · exact ⟨stop - (j + 1), by omega_using [hj, hn], j + 1, by omega_using [hj, he], rfl, h'.1⟩

/-- The registers key expansion's loops and calls may change. -/
def frameTemps : List Reg := [.r12, .r0, .r1, .r2, .r3, .r4, .r5, .r9, .r10, .r11, .lr]

/-- Across a key-expansion loop only the temporaries and the schedule
buffer change. The scratch saves, and return address are separate. -/
structure KeyFrame (s₀ s : State) : Prop where
  reg : ∀ r, r ∉ frameTemps → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : Frame [⟨State.addr (s₀.gpr .r6), 128⟩] s₀.mem s.mem
  syms : s.syms = s₀.syms

theorem KeyFrame.refl (s : State) : KeyFrame s s :=
  ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, rfl⟩

theorem KeyFrame.trans {s₀ s₁ s₂ : State} (h₁ : KeyFrame s₀ s₁) (h₂ : KeyFrame s₁ s₂) :
    KeyFrame s₀ s₂ := by
  refine ⟨fun r hr => (h₂.reg r hr).trans (h₁.reg r hr), h₂.rd.trans h₁.rd,
    h₂.wr.trans h₁.wr, ?_, h₂.syms.trans h₁.syms⟩
  have frame₂ := h₂.mem
  rw [h₁.reg .r6 (by decide)] at frame₂
  exact h₁.mem.trans frame₂

theorem KeyFrame.step {s₀ s s' : State} (h : KeyFrame s₀ s) (i : Nat) (hi : i < 128)
    (b : Byte) (keep : Keep frameTemps {s with mem := s.mem.writeW (State.addr (s₀.gpr .r6) + BitVec.ofNat 64 i) b} s')
    (hsy : s'.syms = s.syms) : KeyFrame s₀ s' := by
  refine ⟨fun r hr => (keep.reg r hr).trans (h.reg r hr), keep.rd.trans h.rd,
    keep.wr.trans h.wr, ?_, hsy.trans h.syms⟩
  rw [keep.mem]
  exact h.mem.writeW List.mem_cons_self _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))

theorem KeyFrame.keep {s₀ s s' : State} (h : KeyFrame s₀ s) (keep : Keep frameTemps s s')
    (hsy : s'.syms = s.syms) : KeyFrame s₀ s' := by
  refine ⟨fun r hr => (keep.reg r hr).trans (h.reg r hr), keep.rd.trans h.rd,
    keep.wr.trans h.wr, ?_, hsy.trans h.syms⟩
  rw [keep.mem]; exact h.mem

/-- The table, after a key-expansion loop, which writes only the schedule. -/
theorem PiAt.frame {T : BitVec 32} {s₀ s : State} (h : PiAt T s₀) (f : KeyFrame s₀ s)
    (sep : (⟨State.addr T, 256⟩ : Region).Disjoint ⟨State.addr (s₀.gpr .r6), 128⟩) : PiAt T s := by
  refine ⟨⟨h.fit, by rw [f.rd]; exact h.rd, fun i hi => ?_⟩, by rw [f.syms]; exact h.syms⟩
  rw [f.mem.bytes (R := ⟨State.addr T, 256⟩) (by simpa using sep) (by simp) hi]
  exact h.held i hi

theorem counter_add (i : Nat) : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by
  rw [BitVec.ofNat_add]
  rfl

theorem counter_eq (i n : Nat) (hi : i < 2 ^ 32) (hn : n < 2 ^ 32) :
    ((BitVec.ofNat 32 i - BitVec.ofNat 32 n) == 0#32) = decide (i = n) := by
  have he : (BitVec.ofNat 32 i - BitVec.ofNat 32 n = 0#32) ↔ i = n := by bv_omega
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq, decide_eq_true_eq] using he

theorem counter_sub (i : Nat) (hi : 1 ≤ i) :
    BitVec.ofNat 32 i - 1 = BitVec.ofNat 32 (i - 1) :=
  Offset.ofNat_sub_ofNat hi

end VG.Proof.Rc2.Arm

/-! # `vg_rc2_pi_loop` -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Impl.Rc2.Arm

/-- The operation of a step of `vg_rc2_pi_loop`: the sum if the step is 1,
else XOR. -/
def opB (x : Bool) (a b : Byte) : Byte := if x then a + b else a ^^^ b

/-- Code that writes only the registers `rs` and keeps the regions; memory
may change. -/
structure KeepR (rs : List Reg) (s t : State) : Prop where
  reg : ∀ r, r ∉ rs → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem lo8_add (p q : Byte) : (p.setWidth 32 + q.setWidth 32).setWidth 8 = p + q := by
  bv_omega

theorem lo8_xor (p q : Byte) : (p.setWidth 32 ^^^ q.setWidth 32).setWidth 8 = p ^^^ q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor]
  simp only [show i < 32 by omega_arith, hi, decide_true, Bool.true_and]

theorem lo8_setWidth (p : Byte) : (p.setWidth 32).setWidth 8 = p := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- The table, after code that keeps memory and regions and the statics. -/
theorem PiAt.keepSyms {T : BitVec 32} {rs : List Reg} {s s' : State} (h : PiAt T s) (k : Keep rs s s')
    (sy : s'.syms = s.syms) : PiAt T s' :=
  ⟨h.toPiTab.keep k, by rw [sy]; exact h.syms⟩

/-- The choice of the operation, by the flags of `s - 1`. -/
theorem piOp_ok (s : State) {p q : Byte} (h3 : s.gpr .r3 = p.setWidth 32) (h12 : s.gpr .r12 = q.setWidth 32)
    {x : Bool} (hz : zeroFlag s = some x) :
    WP isa piOp s (fun s' => (s'.gpr .r3).setWidth 8 = opB x p q ∧ Keep [.r3] s s') := by
  unfold piOp
  refine WP.ite x (by rw [show isa.eval .eq s = zeroFlag s from rfl, hz]) (fun hx => ?_) (fun hx => ?_)
  · obtain ⟨s', run, r3, k⟩ := piAdd_ok s
    refine WP.of_runBlock ⟨s', run, ?_, k⟩
    rw [r3, h3, h12, opB, hx]
    simp only [↓reduceIte]
    rw [lo8_add]
  · obtain ⟨s', run, r3, k⟩ := piEor_ok s
    refine WP.of_runBlock ⟨s', run, ?_, k⟩
    rw [r3, h3, h12, opB, hx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [lo8_xor]

/-- One step of `vg_rc2_pi_loop`, from `q` (`r0`), with `prev` (`r3`) the
byte `p`: `q + s := PITABLE[p op L[q + s + d]]`, the result in `r3`, and
the flags of `q + s - e`. -/
theorem piBody_ok (u : State) {T : BitVec 32} (hT : PiAt T u) {p : Byte} (h3 : u.gpr .r3 = p.setWidth 32)
    (readable : InRegions (u.rd ++ u.wr) (State.addr (u.gpr .r0 + u.gpr .r1 + u.gpr .r4)) 1)
    (writable : InRegions u.wr (State.addr (u.gpr .r0 + u.gpr .r1)) 1) :
    WP isa piBody u (fun v =>
      v.gpr .r0 = u.gpr .r0 + u.gpr .r1 ∧
      v.gpr .r3 = (Spec.Rc2.pi (opB (u.gpr .r1 - 1 == 0) p
        (u.mem (State.addr (u.gpr .r0 + u.gpr .r1 + u.gpr .r4))))).setWidth 32 ∧
      zeroFlag v = some ((u.gpr .r0 + u.gpr .r1 - u.gpr .r5) == 0) ∧
      v.mem = u.mem.writeW (State.addr (u.gpr .r0 + u.gpr .r1))
        (Spec.Rc2.pi (opB (u.gpr .r1 - 1 == 0) p (u.mem (State.addr (u.gpr .r0 + u.gpr .r1 + u.gpr .r4))))) ∧
      KeepR loopRegs u v) := by
  unfold piBody
  obtain ⟨u₁, run₁, r0₁, r12₁, z₁, k₁⟩ := piStep_ok u readable
  refine WP.seq (WP.of_runBlock ⟨u₁, run₁, ?_⟩)
  refine WP.seq (WP.mono_syms (piOp_ok u₁ (p := p) (by rw [k₁.reg .r3 (by decide)]; exact h3) r12₁ z₁)
    fun u₂ ⟨o₂, k₂⟩ sy₂ => ?_)
  have hT₂ : PiAt T u₂ := (hT.run run₁ k₁).keepSyms k₂ sy₂
  refine WP.seq (WP.mono_syms (piLookup_ok u₂ hT₂) fun u₃ ⟨r3₃, k₃⟩ _ => ?_)
  have r0₃ : u₃.gpr .r0 = u.gpr .r0 + u.gpr .r1 := by
    rw [k₃.reg .r0 (by decide), k₂.reg .r0 (by decide), r0₁]
  have w₃ : InRegions u₃.wr (State.addr (u₃.gpr .r0)) 1 := by
    rw [k₃.wr, k₂.wr, k₁.wr, r0₃]; exact writable
  obtain ⟨u₄, run₄, z₄, k₄⟩ := piStoreCmp_ok u₃ w₃
  refine WP.of_runBlock ⟨u₄, run₄, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k₄.reg .r0 (by decide), r0₃]
  · rw [k₄.reg .r3 (by decide), r3₃, o₂]
  · rw [z₄, r0₃, k₃.reg .r5 (by decide), k₂.reg .r5 (by decide), k₁.reg .r5 (by decide)]
  · rw [k₄.mem]
    show u₃.mem.writeW _ _ = _
    rw [k₃.mem, k₂.mem, k₁.mem, r0₃, r3₃, o₂, lo8_setWidth]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have n3 : r ∉ piRegs := fun h => hr (by
        simp only [piRegs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h <;> subst r <;> decide)
      have n2 : r ∉ [Reg.r3] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst r; decide)
      have n1 : r ∉ [Reg.r0, .r12] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> subst r <;> decide)
      rw [k₄.reg r (by simp), k₃.reg r n3, k₂.reg r n2, k₁.reg r n1]
    · rw [k₄.rd, k₃.rd, k₂.rd, k₁.rd]
    · rw [k₄.wr, k₃.wr, k₂.wr, k₁.wr]

/-- `vg_rc2_pi_loop`: `prev := L[q]`, then `n` steps, through `q`'s targets
`tgt j`, for any invariant `I` of memory that each step keeps (its
obligations, given `I j`). -/
theorem piLoop_ok (s : State) {T : BitVec 32} (hT : PiAt T s) {sv d e : BitVec 32}
    (h1 : s.gpr .r1 = sv) (h4 : s.gpr .r4 = d) (h5 : s.gpr .r5 = e)
    {n : Nat} (hn : 0 < n) (tgt : Nat → BitVec 32) (h0 : s.gpr .r0 = tgt 0)
    (hs : ∀ j < n, tgt (j + 1) = tgt j + sv)
    (he : ∀ j < n, (tgt (j + 1) - e == 0) = decide (j + 1 = n))
    (hr0 : InRegions (s.rd ++ s.wr) (State.addr (tgt 0)) 1) (I : Nat → Mem → Prop) (I0 : I 0 s.mem)
    (step : ∀ j < n, ∀ m, I j m →
      (∀ i < 256, m (State.addr T + BitVec.ofNat 64 i) = Spec.Rc2.piTable.getD i 0) ∧
      InRegions s.wr (State.addr (tgt (j + 1))) 1 ∧
      InRegions (s.rd ++ s.wr) (State.addr (tgt (j + 1) + d)) 1 ∧
      I (j + 1) (m.writeW (State.addr (tgt (j + 1)))
        (Spec.Rc2.pi (opB (sv - 1 == 0) (m (State.addr (tgt j))) (m (State.addr (tgt (j + 1) + d))))))) :
    WP isa piLoop s fun t => t.gpr .r0 = tgt n ∧ I n t.mem ∧ KeepR loopRegs s t := by
  unfold piLoop
  obtain ⟨s₀, run₀, r3₀, k₀⟩ := piLoad_ok s (by rw [h0]; exact hr0)
  refine WP.seq (WP.of_runBlock ⟨s₀, run₀, ?_⟩)
  let Inv (j : Nat) (u : State) : Prop := u.gpr .r0 = tgt j ∧
    u.gpr .r3 = (u.mem (State.addr (tgt j))).setWidth 32 ∧ I j u.mem ∧ KeepR loopRegs s u ∧ u.syms = s.syms
  refine WP.mono (forwardLoop piBody Inv n (fun j hj u ⟨g0, g3, hI, ku, sy⟩ => ?_) 0 hn s₀
    ⟨by rw [k₀.reg .r0 (by decide), h0], by rw [r3₀, k₀.mem, h0], by rw [k₀.mem]; exact I0,
      ⟨fun r hr => k₀.reg r (fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst r; decide)), k₀.rd, k₀.wr⟩,
      runBlock_syms run₀⟩) fun t ⟨g0, _, hI, kt, _⟩ => ⟨g0, hI, kt⟩
  obtain ⟨hP, hw, hr, hI'⟩ := step j hj u.mem hI
  obtain u1 : u.gpr .r1 = sv := by rw [ku.reg .r1 (by decide), h1]
  obtain u4 : u.gpr .r4 = d := by rw [ku.reg .r4 (by decide), h4]
  obtain u5 : u.gpr .r5 = e := by rw [ku.reg .r5 (by decide), h5]
  obtain et : u.gpr .r0 + u.gpr .r1 = tgt (j + 1) := by rw [g0, u1, hs j hj]
  obtain hTu : PiAt T u := ⟨⟨hT.fit, by rw [ku.rd]; exact hT.rd, hP⟩, by rw [sy]; exact hT.syms⟩
  refine WP.mono_syms (piBody_ok u hTu g3 (by rw [et, u4, ku.rd, ku.wr]; exact hr)
    (by rw [et, ku.wr]; exact hw)) fun v ⟨a, b, z, mv, kv⟩ syv => ?_
  rw [et] at a z
  rw [et, u4, u1] at b mv
  refine ⟨⟨a, ?_, by rw [mv]; exact hI', ⟨fun r hr => (kv.reg r hr).trans (ku.reg r hr),
    by rw [kv.rd, ku.rd], by rw [kv.wr, ku.wr]⟩, syv.trans sy⟩, ?_⟩
  · rw [b, mv, WriteBytes.writeW8_apply, ite_eq_left rfl]
  · rw [z, u5, he j hj]

/-- A call of the loop, `vg_rc2_pi_loop`: the loop runs from the state the
call leaves (`State.callEntry`) and keeps `lr`, so it returns; only
`piCallRegs` are written. -/
theorem piCall_ok (s : State) {T : BitVec 32} (hT : PiAt T s) {sv d e : BitVec 32}
    (h1 : s.gpr .r1 = sv) (h4 : s.gpr .r4 = d) (h5 : s.gpr .r5 = e)
    {n : Nat} (hn : 0 < n) (tgt : Nat → BitVec 32) (h0 : s.gpr .r0 = tgt 0)
    (hs : ∀ j < n, tgt (j + 1) = tgt j + sv)
    (he : ∀ j < n, (tgt (j + 1) - e == 0) = decide (j + 1 = n))
    (hr0 : InRegions (s.rd ++ s.wr) (State.addr (tgt 0)) 1) (I : Nat → Mem → Prop) (I0 : I 0 s.mem)
    (step : ∀ j < n, ∀ m, I j m →
      (∀ i < 256, m (State.addr T + BitVec.ofNat 64 i) = Spec.Rc2.piTable.getD i 0) ∧
      InRegions s.wr (State.addr (tgt (j + 1))) 1 ∧
      InRegions (s.rd ++ s.wr) (State.addr (tgt (j + 1) + d)) 1 ∧
      I (j + 1) (m.writeW (State.addr (tgt (j + 1)))
        (Spec.Rc2.pi (opB (sv - 1 == 0) (m (State.addr (tgt j))) (m (State.addr (tgt (j + 1) + d))))))) :
    WP isa piCall s fun t => t.gpr .r0 = tgt n ∧ I n t.mem ∧ KeepR piCallRegs s t := by
  have g (r : Reg) (hr : r ∉ linkRegs) : s.callEntry.gpr r = s.gpr r := State.callEntry_gpr s hr
  have g1 : s.callEntry.gpr .r1 = sv := by rw [g _ (by decide)]; exact h1
  have g4 : s.callEntry.gpr .r4 = d := by rw [g _ (by decide)]; exact h4
  have g5 : s.callEntry.gpr .r5 = e := by rw [g _ (by decide)]; exact h5
  have g0 : s.callEntry.gpr .r0 = tgt 0 := by rw [g _ (by decide)]; exact h0
  have hT' : PiAt T s.callEntry :=
    ⟨⟨hT.fit, by rw [State.callEntry_rd]; exact hT.rd, by rw [State.callEntry_mem]; exact hT.held⟩, hT.syms⟩
  have hr0' : InRegions (s.callEntry.rd ++ s.callEntry.wr) (State.addr (tgt 0)) 1 := by
    rw [State.callEntry_rd, State.callEntry_wr]; exact hr0
  have I0' : I 0 s.callEntry.mem := by rw [State.callEntry_mem]; exact I0
  obtain ⟨t, s', he', a, hI, k⟩ := piLoop_ok s.callEntry hT' g1 g4 g5 hn tgt g0 hs he hr0' I I0'
    (by rw [State.callEntry_rd, State.callEntry_wr]; exact step)
  refine ⟨_, s', .call (call_callEntry s) he' (by
    show (if _ then _ else _) = _; rw [ite_eq_left (k.reg .lr (by decide))]), a, hI, ?_⟩
  refine ⟨fun r hr => ?_, by rw [k.rd, State.callEntry_rd], by rw [k.wr, State.callEntry_wr]⟩
  simp only [piCallRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h0, h3, h12, h2, h9, h10, h11, hl⟩ := hr
  have nl : r ∉ loopRegs := by
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h0, h3, h12, h2, h9, h10, h11⟩
  have nk : r ∉ linkRegs := by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h12, hl⟩
  rw [k.reg r nl]
  exact g r nk

end VG.Proof.Rc2.Arm
