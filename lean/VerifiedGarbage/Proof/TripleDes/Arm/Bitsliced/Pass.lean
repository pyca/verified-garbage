module

public import VerifiedGarbage.Proof.TripleDes.Bitslice.Tdea
public import VerifiedGarbage.Proof.TripleDes.Core
import VerifiedGarbage.Proof.TripleDes.Schedule
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.ReadHalves
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Reduce
meta import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.Arm.Call
meta import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Machine
public import VerifiedGarbage.Proof.TripleDes.Bitslice.Pass
import VerifiedGarbage.Proof.TripleDes.Bitslice.LayoutLit
import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.TripleDes.Bitslice.LayoutLit
meta import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Machine
meta import VerifiedGarbage.Proof.TripleDes.Bitslice.Pass
public import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.SboxLit
public import VerifiedGarbage.Proof.Framework.Arm.StraightNot
public import VerifiedGarbage.Proof.TripleDes.SboxTables
import VerifiedGarbage.Proof.Framework.Arm.Align
meta import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.SboxLit
meta import VerifiedGarbage.Proof.Framework.Arm.StraightNot
meta import VerifiedGarbage.Proof.TripleDes.SboxTables

/-! ### `TripleDes.Arm.Bitsliced.Step`, which only this module used -/

section

/-! ### `TripleDes.Arm.Bitsliced.Sbox`, which only this module used -/

section

/-!
# The bitsliced S-box circuits' machine code on ARMv7

Untrusted. The kernel checks each allocated circuit on all 64 inputs, with
its values spilled to the first words of the working space (`sboxCfg`), and
the truth-table evaluator lifts that check to every bit position of
arbitrary 32-bit words. The circuits write only those words of memory
(`sbox_ok`'s frame), and never the working space's base.
-/

@[expose] public section

namespace VG.Proof.TripleDes.Arm.Bitsliced

open VG VG.Arm VG.Arm.Straight VG.Bitslice VG.Impl.TripleDes.Arm.Bitslice
open VG.Proof.TripleDes (inputTable outputTable)

noncomputable def sboxLiterals : Array (Prog isa) :=
  #[sbox0.lit, sbox1.lit, sbox2.lit, sbox3.lit, sbox4.lit, sbox5.lit, sbox6.lit, sbox7.lit]

noncomputable def sboxLiteral (j : Nat) : Prog isa := sboxLiterals.getD j (.block [])

/-- The words the circuits spill to. -/
def sboxCfg : Cfg := { base := .r3, slots := spills, ext := .r3, exts := 0 }

def sboxEnv : Env Nat :=
  { reg := fun r => ((List.range 6).find? (fun k => inReg k == r)).map inputTable,
    slot := fun _ => none }

def sboxPost (j : Nat) (e : Env Nat) : Bool :=
  (List.range 4).all fun i => e.reg (outReg j i) == some (outputTable j i)

theorem sbox_check : ∀ j < 8,
    checkN (table 32 64) sboxCfg (fun _ => none) (instrs (sboxLiteral j)) sboxEnv (sboxPost j) = true := by
  lit_decide

theorem sboxLiteral_eq : ∀ j < 8, sboxLiteral j = .block (sboxCode j)
  | 0, _ => sbox0.lit_eq.symm
  | 1, _ => sbox1.lit_eq.symm
  | 2, _ => sbox2.lit_eq.symm
  | 3, _ => sbox3.lit_eq.symm
  | 4, _ => sbox4.lit_eq.symm
  | 5, _ => sbox5.lit_eq.symm
  | 6, _ => sbox6.lit_eq.symm
  | 7, _ => sbox7.lit_eq.symm
  | n + 8, h => by omega

/-- Bit `p` of each input register, as the S-box's input. -/
def inputsAt (s : State) (p : Nat) : BitVec 6 :=
  ofBits 6 fun i => (s.gpr (inReg i)).getLsbD p

theorem inputsAt_bit (s : State) (p k : Nat) (hk : k < 6) :
    (inputsAt s p).toNat.testBit k = (s.gpr (inReg k)).getLsbD p := by
  simp only [inputsAt, BitVec.testBit_toNat, getLsbD_ofBits, hk, decide_true, Bool.true_and]

/-- Every S-box output bit, for arbitrary input words; only the spilled
words of memory change, and not the working space's base. -/
theorem sbox_ok (j : Nat) (hj : j < 8) {s : State} (hok : Ok sboxCfg s) :
    ∃ s', runBlock isa (sboxCode j) s = some s' ∧
      (∀ i < 4, ∀ p < 32, (s'.gpr (outReg j i)).getLsbD p =
        (Spec.TripleDes.sBox j (inputsAt s p)).getLsbD i) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.gpr .r3 = s.gpr .r3 ∧
      Frame [slotRegion sboxCfg s] s.mem s'.mem := by
  have codeEq : instrs (sboxLiteral j) = sboxCode j := by rw [sboxLiteral_eq j hj]; rfl
  obtain ⟨e', he, hpost⟩ := of_checkN _ _ _ (sbox_check j hj)
  rw [codeEq] at he
  have hout : ∀ i < 4, e'.reg (outReg j i) = some (outputTable j i) := by
    intro i hi
    have h := List.all_eq_true.mp hpost i (List.mem_range.mpr hi)
    exact beq_iff_eq.mp h
  have key : ∀ p < 32, ∃ s', runBlock isa (sboxCode j) s = some s' ∧
      Post (TableRel p (inputsAt s p).toNat) sboxCfg (fun _ => none) e' s s'
        (fun r => ((sboxCode j).all fun op => !clobbers op r) = false) := by
    intro p hp
    have hc := (inputsAt s p).isLt
    refine runN (table_sound hp hc) hok ⟨fun r a h => ?_,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩ he
    simp only [sboxEnv, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    have hqr := List.find?_some hk
    have hk6 := List.mem_range.mp (List.mem_of_find?_eq_some hk)
    simp only [beq_iff_eq] at hqr
    subst hqr
    simp only [TableRel, inputTable, testBit_tableOf, hc, decide_true, Bool.true_and,
      inputsAt_bit s p k hk6]
  obtain ⟨s', hs', p₀⟩ := key 0 (by decide)
  refine ⟨s', hs', fun i hi p hp => ?_, p₀.rd, p₀.wr, p₀.sp, p₀.base, p₀.frame⟩
  obtain ⟨s'', hs'', p₁⟩ := key p hp
  obtain rfl := run_unique hs'' hs'
  have h := p₁.rel.reg (outReg j i) _ (hout i hi)
  simp only [TableRel, outputTable, testBit_tableOf, (inputsAt s p).isLt,
    decide_true, Bool.true_and] at h
  rw [BitVec.ofNat_toNat] at h
  exact h.symm

end VG.Proof.TripleDes.Arm.Bitsliced

end

end

/-!
# One S-box of a bitsliced round on ARMv7, and the exchange of the halves

`sboxStep_ok`: the code of S-box `j` (the round key's words, in words 72 and
73 of the working space, into `r0` and `r1`; its inputs, the key's bits
`inBit j i` as masks XORed with the words of `E`; its circuit; XORing its
outputs into their words) does to the state words what `step` does, and
writes only the spilled words and the state words. `swapHalves_ok`: the
exchange of the halves does what `swapW` does.
-/

@[expose] public section

namespace VG.Proof.TripleDes.Arm.Bitsliced

open VG VG.Arm VG.Arm.Straight VG.Bitslice VG.Impl.TripleDes.Arm.Bitslice
open VG.Impl.TripleDes.Bitslice
open VG.Proof.TripleDes.Bitslice (step sboxIn sboxOut outIdx partner swapW)
open VG.Proof.X25519.Arm (dpVal op2_imm op2_reg op2_lsr)

/-- The all-zero or all-one word. -/
def maskVal (b : Bool) : BitVec 32 := if b then BitVec.allOnes 32 else 0

/-- Bit `c` of `x`, isolated and shifted down. -/
theorem bit_iso (x : BitVec 32) {c : Nat} (hc : c < 32) :
    (x &&& BitVec.ofNat 32 (2 ^ c)) >>> c = if x.getLsbD c then 1#32 else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h0 : i = 0
  · subst h0
    rw [Nat.add_zero, decide_eq_true hc, decide_eq_true rfl, Bool.and_self, Bool.and_true]
    cases x.getLsbD c <;> rfl
  · rw [decide_eq_false (by omega_using [h0] : ¬ c = c + i), Bool.and_false, Bool.and_false]
    have h2 : (1#32).getLsbD i = false := by
      rw [BitVec.getLsbD_one, decide_eq_false h0, Bool.and_false]
    cases x.getLsbD c
    · exact (BitVec.getLsbD_zero).symm
    · exact h2.symm

/-- Bit `c` of `x`, isolated, shifted down and subtracted from zero. -/
theorem bit_mask (x : BitVec 32) {c : Nat} (hc : c < 32) :
    0#32 - ((x &&& BitVec.ofNat 32 (2 ^ c)) >>> c) = maskVal (x.getLsbD c) := by
  rw [bit_iso x hc, maskVal]
  cases x.getLsbD c <;> decide

theorem getLsbD_mask (b : Bool) {p : Nat} (hp : p < 32) : (maskVal b).getLsbD p = b := by
  cases b
  · simp [maskVal]
  · simp only [maskVal, ite_true, BitVec.getLsbD_allOnes, hp, decide_true]

theorem pow_encodable : ∀ c < 32, encodable (BitVec.ofNat 32 (2 ^ c)) = true := by decide

theorem shrOp_eval (s : State) (r : Reg) {c : Nat} (hc : c < 32) :
    (shrOp r c).eval s = some (s.gpr r >>> c) := by
  unfold shrOp
  split
  · rename_i h; subst h; rw [op2_reg, BitVec.ushiftRight_zero]
  · rename_i h; exact op2_lsr ⟨by omega_using [h], by omega_using [hc]⟩

/-! ## Inputs -/

theorem inReg_ne : ∀ i < 6, inReg i ≠ .r3 ∧ inReg i ≠ .r2 ∧ inReg i ≠ .r10 ∧ inReg i ≠ .r0 ∧
    inReg i ≠ .r1 := by decide

theorem inReg_inj : ∀ a < 6, ∀ b < 6, inReg a = inReg b → a = b := by decide

/-- The round key's words and zero. -/
theorem keyRegs_run {s : State} (h : Room s) :
    ∃ s', runBlock isa keyRegs s = some s' ∧ s'.gpr .r0 = fw s 72 ∧ s'.gpr .r1 = fw s 73 ∧
      s'.gpr .r2 = 0 ∧ (∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  have e₁ := exec_ldr (s := s) (t := .r0) (n := .r3) (off := kloOff) (by decide) (slot_rd h (by decide))
  let s₁ := s.setReg .r0 (s.mem.readW (State.addr (s.gpr .r3 + BitVec.ofNat 32 kloOff)) 32)
  have e₂ := exec_ldr (s := s₁) (t := .r1) (n := .r3) (off := khiOff) (by decide) (slot_rd h (by decide))
  let s₂ := s₁.setReg .r1 (s₁.mem.readW (State.addr (s₁.gpr .r3 + BitVec.ofNat 32 khiOff)) 32)
  have e₃ := exec_mov (s := s₂) (d := .r2) (o := .imm 0) (op2_imm (by decide))
  refine ⟨s₂.setReg .r2 0, ?_, rfl, rfl, rfl, fun r h0 h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
  · rw [keyRegs, runBlock_cons, show klo = .r0 from rfl, show base = .r3 from rfl, e₁, runStep_some,
      runBlock_cons, show khi = .r1 from rfl, e₂, runStep_some, runBlock_cons, show zero = .r2 from rfl,
      e₃, runStep_some, runBlock_nil]
  · simp only [s₂, s₁, RegUpd.gpr_setReg, h0, h1, h2, ite_false]

/-- One input into `q`: bit `c` of `kr` as a mask, XORed with the word at `off`. -/
theorem inputAt_run {s : State} (h : Room s) (hz : s.gpr .r2 = 0) {q kr : Reg} (h3 : q ≠ .r3)
    (h2 : q ≠ .r2) (h10 : q ≠ .r10) {c off : Nat} (hc : c < 32) (ho : off + 4 ≤ 1024) :
    ∃ s', runBlock isa (inputAt q kr c off) s = some s' ∧
      s'.gpr q = maskVal ((s.gpr kr).getLsbD c) ^^^
        s.mem.readW (State.addr (s.gpr .r3 + BitVec.ofNat 32 off)) 32 ∧
      (∀ r, r ≠ q → r ≠ .r10 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ s'.sp = s.sp := by
  have e₁ := exec_dp (s := s) (op := .and) (d := q) (n := kr) (op2_imm (pow_encodable c hc))
  let s₁ := s.setReg q (dpVal .and (s.gpr kr) (BitVec.ofNat 32 (2 ^ c)))
  have e₂ := exec_dp (s := s₁) (op := .sub) (d := q) (n := .r2) (shrOp_eval s₁ q hc)
  let s₂ := s₁.setReg q (dpVal .sub (s₁.gpr .r2) (s₁.gpr q >>> c))
  have g3 : s₂.gpr .r3 = s.gpr .r3 := by
    simp only [s₂, s₁, RegUpd.gpr_setReg, Ne.symm h3, ite_false]
  have e₃ := exec_ldr (s := s₂) (t := .r10) (n := .r3) (off := off) (by omega_using [ho])
    (by rw [g3]; exact slot_rd h ho)
  let s₃ := s₂.setReg .r10 (s₂.mem.readW (State.addr (s₂.gpr .r3 + BitVec.ofNat 32 off)) 32)
  have e₄ := exec_dp (s := s₃) (op := .eor) (d := q) (n := q) (op2_reg s₃ .r10)
  refine ⟨s₃.setReg q (dpVal .eor (s₃.gpr q) (s₃.gpr .r10)), ?_, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl,
    rfl⟩
  · rw [inputAt, runBlock_cons, e₁, runStep_some, runBlock_cons, show zero = .r2 from rfl, e₂,
      runStep_some, runBlock_cons, show tmp = .r10 from rfl, show base = .r3 from rfl, e₃, runStep_some,
      runBlock_cons, e₄, runStep_some, runBlock_nil]
  · have g2 : s₁.gpr .r2 = 0 := by
      simp only [s₁, RegUpd.gpr_setReg, Ne.symm h2, ite_false, hz]
    have gq : s₃.gpr q = maskVal ((s.gpr kr).getLsbD c) := by
      simp only [s₃, RegUpd.gpr_setReg, h10, ite_false]
      simp only [s₂, RegUpd.gpr_setReg_self, g2, dpVal]
      simp only [s₁, RegUpd.gpr_setReg_self, dpVal]
      exact bit_mask _ hc
    have gt : s₃.gpr .r10 = s.mem.readW (State.addr (s.gpr .r3 + BitVec.ofNat 32 off)) 32 := by
      simp only [s₃, RegUpd.gpr_setReg_self, g3]
      rfl
    rw [RegUpd.gpr_setReg_self, gq, gt]
    rfl
  · simp only [s₃, s₂, s₁, RegUpd.gpr_setReg, h1, h2, ite_false]

def inputsN (ρ : Role) (j n : Nat) : List Instr := (List.range n).flatMap (inputStep ρ j)

theorem inputCode_eq (ρ : Role) (j : Nat) : inputCode ρ j = inputsN ρ j 6 := rfl

theorem inputsN_succ (ρ : Role) (j n : Nat) :
    inputsN ρ j (n + 1) = inputsN ρ j n ++ inputStep ρ j n := by
  simp only [inputsN, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem readWord_lt : ∀ ρ : Role, ∀ j < 8, ∀ i < 6, readWord ρ (eBit (inBit j i)) < 64 := by
  intro ρ; cases ρ <;> lit_decide

/-- The register of the key word with S-box `j`'s input `m`. -/
def keyReg (j m : Nat) : Reg := if inBit j m < 32 then klo else khi

theorem keyReg_ne (j m : Nat) : ∀ i < 6, keyReg j m ≠ inReg i := by
  unfold keyReg; split <;> decide

theorem inputsN_ok (ρ : Role) {j : Nat} (hj : j < 8) {n : Nat} (hn : n ≤ 6) {s : State} (h : Room s)
    (hz : s.gpr .r2 = 0) :
    ∃ s', runBlock isa (inputsN ρ j n) s = some s' ∧
      (∀ m < n, s'.gpr (inReg m) = maskVal ((s.gpr (keyReg j m)).getLsbD (inBit j m % 32)) ^^^
        words s (readWord ρ (eBit (inBit j m)))) ∧
      (∀ r, (∀ m < n, r ≠ inReg m) → r ≠ .r10 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  induction n with
  | zero => exact ⟨s, runBlock_nil, fun m hm => by omega, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨s₁, run₁, in₁, o₁, m₁, rd₁, wr₁, sp₁⟩ := ih (by omega_using [hn])
    have g3 : s₁.gpr .r3 = s.gpr .r3 :=
      o₁ _ (fun m hm => (inReg_ne m (by omega_using [hn, hm])).1.symm) (by decide)
    have g2 : s₁.gpr .r2 = s.gpr .r2 :=
      o₁ _ (fun m hm => (inReg_ne m (by omega_using [hn, hm])).2.1.symm) (by decide)
    have gk : s₁.gpr (keyReg j n) = s.gpr (keyReg j n) :=
      o₁ _ (fun m hm => keyReg_ne j n m (by omega_using [hn, hm])) (by unfold keyReg; split <;> decide)
    have h₁ : Room s₁ := h.congr g3 wr₁
    obtain ⟨i3, i2, i10, -⟩ := inReg_ne n (by omega_using [hn])
    have hw := readWord_lt ρ j hj n (by omega_using [hn])
    obtain ⟨s₂, run₂, q₂, o₂, m₂, rd₂, wr₂, sp₂⟩ :=
      inputAt_run h₁ (g2.trans hz) (q := inReg n) (kr := keyReg j n) i3 i2 i10 (c := inBit j n % 32)
        (off := stOff (readWord ρ (eBit (inBit j n)))) (Nat.mod_lt _ (by decide))
        (by unfold stOff spills; omega_using [hw])
    refine ⟨s₂, ?_, fun m hm => ?_, fun r hr h10 => ?_, m₂.trans m₁, rd₂.trans rd₁, wr₂.trans wr₁,
      sp₂.trans sp₁⟩
    · rw [inputsN_succ]; exact runBlock_cat_some run₁ run₂
    · by_cases he : m = n
      · subst he
        rw [q₂, gk, m₁, g3]
        rfl
      · have hne : inReg m ≠ inReg n := by
          intro e; exact he (inReg_inj _ (by omega_using [hn, hm]) _ (by omega_using [hn]) e)
        rw [o₂ _ hne (inReg_ne m (by omega_using [hn, hm])).2.2.1, in₁ m (by omega_using [hm, he])]
    · rw [o₂ _ (hr n (by omega_using [])) h10, o₁ _ (fun m hm => hr m (by omega_using [hm])) h10]

/-! ## Outputs -/

/-- S-box `j`'s output registers. -/
def outRegs (j : Nat) : List Reg := (List.range 4).map (outReg j)

def outPost (ρ : Role) (j : Nat) (e : Env Nat) : Bool :=
  (List.range 64).all fun k => e.slot (spills + k) ==
    some (match outIdx ρ j k with
      | some i => 2 ^ k ^^^ 2 ^ (64 + i)
      | none => 2 ^ k)

theorem output_check : ∀ ρ : Role, ∀ j < 8,
    check (vars 32) varsCfg (fun _ => none) (outputCode ρ j) (varEnv (outRegs j)) (outPost ρ j) = true := by
  intro ρ; cases ρ <;> lit_decide

theorem outIdx_lt (ρ : Role) (j x i : Nat) (h : outIdx ρ j x = some i) : i < 4 := by
  have := List.mem_of_find?_eq_some h
  simpa using this

theorem outputs_ok (ρ : Role) {j : Nat} (hj : j < 8) {s : State} (h : Room s) :
    ∃ s', runBlock isa (outputCode ρ j) s = some s' ∧
      (∀ k < 64, words s' k = match outIdx ρ j k with
        | some i => words s k ^^^ s.gpr (outReg j i)
        | none => words s k) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [stR s] s.mem s'.mem := by
  obtain ⟨e', s', hpost, hrun, p⟩ := varsRun (outRegs j) (output_check ρ j hj) h
  simp only [outPost, List.all_eq_true, List.mem_range, beq_iff_eq] at hpost
  refine ⟨s', hrun, fun k hk => ?_, p.base, p.rd, p.wr, p.sp, p.frame⟩
  rw [varRel_word p.rel hk (hpost k hk)]
  split
  · rename_i i hi
    have hi4 := outIdx_lt ρ j k i hi
    rw [xorSet_two_pow_xor (by simp [varN, outRegs]; omega_using [hk])
      (by simp [varN, outRegs]; omega_using [hi4])]
    have e1 : ¬ 64 + i < 64 := by omega_using []
    simp only [varVals, hk, ite_true, e1, ite_false, Nat.add_sub_cancel_left, outRegs]
    simp [List.getD_eq_getElem?_getD, hi4]
  · rw [xorSet_two_pow _ (by simp [varN]; omega_using [hk])]
    simp only [varVals, hk, ite_true]

/-! ## One S-box -/

theorem sboxStep_eq (ρ : Role) (j : Nat) :
    sboxStep ρ j = keyRegs ++ (inputsN ρ j 6 ++ (sboxCode j ++ outputCode ρ j)) := by
  simp only [sboxStep, inputCode_eq, List.append_assoc]

/-- The key `k`'s low and high words. -/
structure KeyWords (lo hi : BitVec 32) (k : BitVec 48) : Prop where
  lo : ∀ b < 32, lo.getLsbD b = k.getLsbD b
  hi : ∀ b < 16, hi.getLsbD b = k.getLsbD (32 + b)

theorem sboxStep_ok (ρ : Role) {j : Nat} (hj : j < 8) {s : State} (h : Room s) (k : BitVec 48)
    (hkey : KeyWords (fw s 72) (fw s 73) k) :
    ∃ s', runBlock isa (sboxStep ρ j) s = some s' ∧
      (∀ x < 64, words s' x = step ρ k j (words s) x) ∧ s'.gpr .r3 = s.gpr .r3 ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ Frame [stR s] s.mem s'.mem := by
  obtain ⟨s₀, run₀, k0, k1, z₀, o₀, m₀, rd₀, wr₀, sp₀⟩ := keyRegs_run h
  have g₀ : s₀.gpr .r3 = s.gpr .r3 := o₀ _ (by decide) (by decide) (by decide)
  have h₀ : Room s₀ := h.congr g₀ wr₀
  obtain ⟨s₁, run₁, in₁, o₁, m₁, rd₁, wr₁, sp₁⟩ := inputsN_ok ρ hj (Nat.le_refl 6) h₀ z₀
  have g₁ : s₁.gpr .r3 = s.gpr .r3 :=
    (o₁ _ (fun m hm => (inReg_ne m hm).1.symm) (by decide)).trans g₀
  have h₁ : Room s₁ := h.congr g₁ (wr₁.trans wr₀)
  obtain ⟨s₂, run₂, out₂, rd₂, wr₂, sp₂, g₂', f₂⟩ := sbox_ok j hj (h₁.ok rfl (by decide) rfl)
  have g₂ : s₂.gpr .r3 = s.gpr .r3 := g₂'.trans g₁
  have h₂ : Room s₂ := h.congr g₂ (wr₂.trans (wr₁.trans wr₀))
  obtain ⟨s₃, run₃, w₃, g₃, rd₃, wr₃, sp₃, f₃⟩ := outputs_ok ρ hj h₂
  have mem₁ : s₁.mem = s.mem := m₁.trans m₀
  have f₂' : Frame [headR s spills] s.mem s₂.mem := by
    have : slotRegion sboxCfg s₁ = headR s spills := by simp only [slotRegion, sboxCfg, headR, g₁]
    rw [this, mem₁] at f₂; exact f₂
  have w₂ : ∀ x < 64, words s₂ x = words s x := fun x hx => by
    simp only [words, fw, g₂]
    exact fw_frame h f₂' (Nat.le_add_right _ _) (by unfold spills; omega_using [hx])
  have kbit : ∀ i < 6, (s₀.gpr (keyReg j i)).getLsbD (inBit j i % 32) = k.getLsbD (inBit j i) := by
    intro i hi
    have hb : inBit j i < 48 := by unfold inBit; omega_using [hi]
    unfold keyReg
    split
    · rename_i hlt
      rw [show klo = .r0 from rfl, k0, Nat.mod_eq_of_lt hlt]; exact hkey.lo _ hlt
    · rename_i hge
      rw [show khi = .r1 from rfl, k1, show inBit j i % 32 = inBit j i - 32 by omega_using [hb, hge],
        hkey.hi _ (by omega_using [hb, hge])]
      congr 1; omega_using [hge]
  have hin : ∀ i < 6, s₁.gpr (inReg i) =
      maskVal (k.getLsbD (inBit j i)) ^^^ words s (readWord ρ (eBit (inBit j i))) := by
    intro i hi
    rw [in₁ i hi, kbit i hi]
    simp only [words, fw, m₀, g₀]
  refine ⟨s₃, ?_, fun x hx => ?_, g₃.trans g₂, rd₃.trans (rd₂.trans (rd₁.trans rd₀)),
    wr₃.trans (wr₂.trans (wr₁.trans wr₀)), sp₃.trans (sp₂.trans (sp₁.trans sp₀)), ?_⟩
  · rw [sboxStep_eq]
    exact runBlock_cat_some run₀ (runBlock_cat_some run₁ (runBlock_cat_some run₂ run₃))
  · rw [w₃ _ hx]
    simp only [VG.Proof.TripleDes.Bitslice.step]
    rcases hidx : outIdx ρ j x with _ | i
    · exact w₂ x hx
    · have hi4 := outIdx_lt ρ j x i hidx
      dsimp only
      rw [w₂ x hx]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      rw [out₂ i hi4 p hp]
      simp only [sboxOut, getLsbD_ofBits, hp, decide_true, Bool.true_and]
      congr 2
      apply BitVec.eq_of_getLsbD_eq
      intro i' hi'
      simp only [inputsAt, sboxIn, getLsbD_ofBits, hi', decide_true, Bool.true_and, hin i' hi',
        BitVec.getLsbD_xor, getLsbD_mask _ hp]
      rw [Bool.xor_comm]
  · refine (f₂'.sub fun r hr => ?_).trans (by rw [← stR_congr g₂]; exact f₃)
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by unfold spills; omega_using [])⟩

/-! ## The exchange of the halves -/

/-- The word that goes into word `k`. -/
def swapSlot (k : Nat) : Nat := match partner k with | some y => y | none => k

def swapPost (e : Env Nat) : Bool :=
  (List.range 64).all fun k => e.slot (spills + k) == some (2 ^ swapSlot k)

theorem swap_check :
    check (vars 32) varsCfg (fun _ => none) swapHalves (varEnv []) swapPost = true := by
  lit_decide

theorem swapSlot_lt : ∀ k < 64, swapSlot k < 64 := by lit_decide

theorem swapHalves_ok {s : State} (h : Room s) :
    ∃ s', runBlock isa swapHalves s = some s' ∧ (∀ x < 64, words s' x = swapW (words s) x) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [stR s] s.mem s'.mem := by
  obtain ⟨e', s', hpost, hrun, p⟩ := varsRun [] swap_check h
  simp only [swapPost, List.all_eq_true, List.mem_range, beq_iff_eq] at hpost
  have key : ∀ k < 64, words s' k = words s (swapSlot k) := by
    intro k hk
    rw [varRel_word p.rel hk (hpost k hk), xorSet_two_pow _ (by simp [varN]; exact swapSlot_lt k hk)]
    simp only [varVals, swapSlot_lt k hk, ite_true]
  refine ⟨s', hrun, fun x hx => ?_, p.base, p.rd, p.wr, p.sp, p.frame⟩
  rw [key _ hx]
  simp only [swapW, swapSlot]
  rcases partner x with _ | y <;> rfl

end VG.Proof.TripleDes.Arm.Bitsliced

end

end

/-!
# Bitsliced DES rounds and passes on ARMv7

`round_ok`: the code of a round copies the round key at the key pointer
(word 74 of the working space) into words 72 and 73, steps the pointer by
word 76, `δ d` (8 or −8), and does to the state words what `roundW` does
with the key's low 48 bits. `pass_ok`: a pass points the key pointer at its
first key in the schedule (whose address is word 77), sets the step, runs
eight pairs of rounds (counted down in word 75) and exchanges the halves:
what `passW` does with the component schedule. `passes_ok`: the three passes
do what `tdeaW` does. The rounds write only the first 76 words of the
working space, so they keep the step, and the passes the first 77.
-/

-- separate module: builds in parallel with `Transpose`, which does not import it

@[expose] public section

namespace VG.Proof.TripleDes.Arm.Bitsliced

open VG VG.Arm VG.Bitslice VG.Impl.TripleDes.Arm.Bitslice VG.Spec.TripleDes
open VG.Impl.TripleDes.Bitslice
open VG.Proof.TripleDes.Bitslice (step steps roundW passW tdeaW steps_succ)
open VG.Proof.TripleDes (roundKey componentSchedule_readW)
open VG.Arm.Straight (wordAddr add_ofNat_ofNat in_off toNat_addr)
open VG.Proof.X25519.Arm (dpVal op2_imm op2_reg)

/-- The key pointer's step. -/
def δ (d : Direction) : BitVec 32 := if d = .encrypt then 8 else -8

/-- The schedule at `Sb` is readable, does not wrap around and is apart from
the working space. -/
structure Sched (s : State) (Sb : BitVec 32) : Prop where
  rd : (⟨State.addr Sb, 384⟩ : Region) ∈ s.rd
  fit : Sb.toNat + 384 ≤ 2 ^ 32
  apart : (⟨State.addr Sb, 384⟩ : Region).Disjoint (frameR s)

theorem Sched.congr {s s' : State} {Sb : BitVec 32} (h : Sched s Sb) (hb : s'.gpr .r3 = s.gpr .r3)
    (hr : s'.rd = s.rd) : Sched s' Sb where
  rd := by rw [hr]; exact h.rd
  fit := h.fit
  apart := by rw [frameR, hb]; exact h.apart

/-- A round key's pointer: to word `i < 48` of the schedule. -/
def KeyAt (Sb P : BitVec 32) : Prop := ∃ i < 48, P = Sb + BitVec.ofNat 32 (8 * i)

/-- The key at `P`: the low 48 bits of its doubleword. -/
def keyW (m : Mem) (P : BitVec 32) : BitVec 48 := (m.readW (State.addr P) 64).setWidth 48

theorem keyAt_addr {Sb P : BitVec 32} (hf : Sb.toNat + 384 ≤ 2 ^ 32) (hk : KeyAt Sb P) :
    ∃ i < 48, P = Sb + BitVec.ofNat 32 (8 * i) ∧
      State.addr P = State.addr Sb + BitVec.ofNat 64 (8 * i) ∧ P.toNat + 8 ≤ 2 ^ 32 := by
  obtain ⟨i, hi, rfl⟩ := hk
  refine ⟨i, hi, rfl, addr_add (by omega_using [hf, hi]), ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * i) (by omega_using [hi]),
    Nat.mod_eq_of_lt (by omega_using [hf, hi])]
  omega_using [hf, hi]

theorem keyAt_rd {s : State} {Sb P : BitVec 32} (hs : Sched s Sb) (hk : KeyAt Sb P) {off : Nat}
    (ho : off + 4 ≤ 8) : InRegions (s.rd ++ s.wr) (State.addr (P + BitVec.ofNat 32 off)) 4 := by
  obtain ⟨i, hi, rfl⟩ := hk
  rw [add_ofNat_ofNat]
  exact in_off (List.mem_append_left _ hs.rd) hs.fit (by omega_using [hi, ho]) (by decide)

/-- A round key is not in the working space. -/
theorem keyW_frame {s : State} {Sb P : BitVec 32} (hs : Sched s Sb) (hk : KeyAt Sb P) {n : Nat}
    (hn : n ≤ 256) {m : Mem} (hf : Frame [headR s n] s.mem m) : keyW m P = keyW s.mem P := by
  obtain ⟨i, hi, -, ha, -⟩ := keyAt_addr hs.fit hk
  rw [keyW, keyW, ha]
  refine congrArg (BitVec.setWidth 48) (hf.readW (r := ⟨State.addr Sb, 384⟩)
    (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) (fun r hr => ?_) (by decide))
  simp only [List.mem_singleton] at hr; subst hr
  exact hs.apart.sub_right (Region.sub_prefix (by omega_using [hn]))

/-- The two words of a key. -/
theorem keyWords_read (m : Mem) {P : BitVec 32} (hP : P.toNat + 8 ≤ 2 ^ 32) :
    KeyWords (m.readW (State.addr (P + BitVec.ofNat 32 0)) 32)
      (m.readW (State.addr (P + BitVec.ofNat 32 4)) 32) (keyW m P) := by
  rw [BitVec.add_zero, addr_add (by omega_using [hP]), Mem.readW_lo32 rfl, Mem.readW_hi32 rfl, keyW]
  constructor
  · intro b hb
    simp only [BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and,
      show b < 48 by omega_using [hb]]
  · intro b hb
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', show b < 32 by omega_using [hb],
      decide_true, Bool.true_and, show 32 + b < 48 by omega_using [hb]]

/-! ## A round -/

theorem keyLoad_ok (d : Direction) {s : State} (h : Room s) {Sb P : BitVec 32} (hs : Sched s Sb)
    (hk : KeyAt Sb P) (hP : fw s 74 = P) (hδ : fw s 76 = δ d) :
    ∃ s', runBlock isa keyLoad s = some s' ∧
      KeyWords (fw s' 72) (fw s' 73) (keyW s.mem P) ∧ fw s' 74 = P + δ d ∧
      (∀ x < 64, words s' x = words s x) ∧ s'.gpr .r3 = s.gpr .r3 ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ Frame [headR s 75] s.mem s'.mem := by
  obtain ⟨-, -, -, -, hfit⟩ := keyAt_addr hs.fit hk
  have e₁ := exec_ldrFw h (t := .r0) (off := kpOff) 74 rfl (by decide)
  let s₁ := s.setReg .r0 (fw s 74)
  have p₁ : s₁.gpr .r0 = P := by simp only [s₁, RegUpd.gpr_setReg_self, hP]
  have e₂ := exec_ldr (s := s₁) (t := .r1) (n := .r0) (off := 0) (by decide)
    (by rw [p₁]; exact keyAt_rd hs hk (by decide))
  let s₂ := s₁.setReg .r1 (s₁.mem.readW (State.addr (s₁.gpr .r0 + BitVec.ofNat 32 0)) 32)
  have p₂ : s₂.gpr .r0 = P := by simp only [s₂, RegUpd.gpr_setReg, reduceCtorEq, ite_false, p₁]
  have e₃ := exec_ldr (s := s₂) (t := .r2) (n := .r0) (off := 4) (by decide)
    (by rw [p₂]; exact keyAt_rd hs hk (by decide))
  let s₃ := s₂.setReg .r2 (s₂.mem.readW (State.addr (s₂.gpr .r0 + BitVec.ofNat 32 4)) 32)
  have h₃ : Room s₃ := h.congr rfl rfl
  have e₄ := exec_strFw h₃ (t := .r1) (off := kloOff) 72 rfl (by decide)
  let s₄ := stFw s₃ 72 (s₃.gpr .r1)
  have h₄ : Room s₄ := h₃.stFw _ _
  have e₅ := exec_strFw h₄ (t := .r2) (off := khiOff) 73 rfl (by decide)
  let s₅ := stFw s₄ 73 (s₄.gpr .r2)
  have h₅ : Room s₅ := h₄.stFw _ _
  have e₆ := exec_ldrFw h₅ (t := .r1) (off := stepOff) 76 rfl (by decide)
  let s₆ := s₅.setReg .r1 (fw s₅ 76)
  have e₇ := exec_dp (s := s₆) (op := .add) (d := .r0) (n := .r0) (op2_reg s₆ .r1)
  let s₇ := s₆.setReg .r0 (dpVal .add (s₆.gpr .r0) (s₆.gpr .r1))
  have h₇ : Room s₇ := h₅.congr rfl rfl
  have e₈ := exec_strFw h₇ (t := .r0) (off := kpOff) 74 rfl (by decide)
  have lo : s₃.gpr .r1 = s.mem.readW (State.addr (P + BitVec.ofNat 32 0)) 32 := by
    simp only [s₃, s₂, RegUpd.gpr_setReg, reduceCtorEq, ite_false, ite_true, p₁]; rfl
  have hi : s₄.gpr .r2 = s.mem.readW (State.addr (P + BitVec.ofNat 32 4)) 32 := by
    show s₃.gpr .r2 = _
    simp only [s₃, RegUpd.gpr_setReg_self, p₂]; rfl
  have st₅ : fw s₅ 76 = δ d := by
    rw [fw_stFw h₄ (by decide) (by decide), ite_eq_right (by decide), fw_stFw h₃ (by decide) (by decide),
      ite_eq_right (by decide)]
    show fw ((s₁.setReg .r1 _).setReg .r2 _) 76 = _
    rw [fw_setReg _ (by decide), fw_setReg _ (by decide)]
    show fw (s.setReg .r0 _) 76 = _
    rw [fw_setReg _ (by decide)]
    exact hδ
  have nx : s₇.gpr .r0 = P + δ d := by
    have p₅ : s₅.gpr .r0 = P := p₂
    have p₆ : s₆.gpr .r0 = P := by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact p₅
    have q₆ : s₆.gpr .r1 = δ d := by rw [RegUpd.gpr_setReg_self]; exact st₅
    simp only [s₇, RegUpd.gpr_setReg_self, p₆, q₆, dpVal]
  have f : ∀ j, j < 256 → fw (stFw s₇ 74 (s₇.gpr .r0)) j =
      if j = 74 then P + δ d else if j = 73 then s.mem.readW (State.addr (P + BitVec.ofNat 32 4)) 32
      else if j = 72 then s.mem.readW (State.addr (P + BitVec.ofNat 32 0)) 32 else fw s j := by
    intro j hj
    rw [fw_stFw h₇ (by decide) hj, nx]
    by_cases e74 : j = 74
    · rw [ite_eq_left e74, ite_eq_left e74]
    rw [ite_eq_right e74, ite_eq_right e74, fw_setReg _ (by decide), fw_setReg _ (by decide)]
    rw [fw_stFw h₄ (by decide) hj, hi]
    by_cases e73 : j = 73
    · rw [ite_eq_left e73, ite_eq_left e73]
    rw [ite_eq_right e73, ite_eq_right e73, fw_stFw h₃ (by decide) hj, lo]
    rfl
  refine ⟨stFw s₇ 74 (s₇.gpr .r0), ?_, ?_, ?_, fun x hx => ?_, rfl, rfl, rfl, rfl, ?_⟩
  · rw [keyLoad, runBlock_cons, show base = .r3 from rfl, e₁, runStep_some, runBlock_cons, e₂,
      runStep_some, runBlock_cons, e₃, runStep_some, runBlock_cons, e₄, runStep_some, runBlock_cons,
      e₅, runStep_some, runBlock_cons, e₆, runStep_some, runBlock_cons, e₇, runStep_some,
      runBlock_cons, e₈, runStep_some, runBlock_nil]
  · rw [f 72 (by decide), f 73 (by decide)]
    exact keyWords_read s.mem hfit
  · rw [f 74 (by decide)]; rfl
  · have hx' : spills + x < 256 := by unfold spills; omega_using [hx]
    rw [words, f _ hx', ite_eq_right (by unfold spills; omega_using [hx]),
      ite_eq_right (by unfold spills; omega_using [hx]), ite_eq_right (by unfold spills; omega_using [hx])]
    rfl
  · have f₁ : Frame [headR s 75] s.mem s₄.mem := stFw_frame h₃ (by decide) (by decide) _
    have f₂ : Frame [headR s 75] s₄.mem s₅.mem := stFw_frame h₄ (by decide) (by decide) _
    have f₃ : Frame [headR s 75] s₅.mem (stFw s₇ 74 (s₇.gpr .r0)).mem :=
      stFw_frame h₇ (by decide) (by decide) _
    exact (f₁.trans f₂).trans f₃

def stepsCode (ρ : Role) (n : Nat) : List Instr := (List.range n).flatMap (sboxStep ρ)

theorem stepsCode_succ (ρ : Role) (n : Nat) :
    stepsCode ρ (n + 1) = stepsCode ρ n ++ sboxStep ρ n := by
  simp only [stepsCode, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem stepsCode_ok (ρ : Role) (k : BitVec 48) {n : Nat} (hn : n ≤ 8) {s : State} (h : Room s)
    (hkey : KeyWords (fw s 72) (fw s 73) k) :
    ∃ s', runBlock isa (stepsCode ρ n) s = some s' ∧
      (∀ x < 64, words s' x = steps ρ k n (words s) x) ∧ s'.gpr .r3 = s.gpr .r3 ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ Frame [stR s] s.mem s'.mem := by
  induction n with
  | zero => exact ⟨s, runBlock_nil, fun _ _ => rfl, rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  | succ n ih =>
    obtain ⟨s₁, run₁, w₁, g₁, rd₁, wr₁, sp₁, f₁⟩ := ih (by omega_using [hn])
    have h₁ : Room s₁ := h.congr g₁ wr₁
    have k₁ : KeyWords (fw s₁ 72) (fw s₁ 73) k := by
      rw [fw_of_frame h g₁ f₁ (by decide) (by decide), fw_of_frame h g₁ f₁ (by decide) (by decide)]
      exact hkey
    obtain ⟨s₂, run₂, w₂, g₂, rd₂, wr₂, sp₂, f₂⟩ := sboxStep_ok ρ (j := n) (by omega_using [hn]) h₁ k k₁
    refine ⟨s₂, ?_, fun x hx => ?_, g₂.trans g₁, rd₂.trans rd₁, wr₂.trans wr₁, sp₂.trans sp₁, ?_⟩
    · rw [stepsCode_succ]; exact runBlock_cat_some run₁ run₂
    · rw [w₂ x hx, steps_succ]
      exact VG.Proof.TripleDes.Bitslice.step_congr ρ k (by omega_using [hn]) w₁ (w₁ x hx)
    · rw [stR_congr g₁] at f₂; exact f₁.trans f₂

theorem round_eq (ρ : Role) : round ρ = keyLoad ++ stepsCode ρ 8 := rfl

theorem round_ok (d : Direction) (ρ : Role) {s : State} (h : Room s) {Sb P : BitVec 32}
    (hs : Sched s Sb) (hk : KeyAt Sb P) (hP : fw s 74 = P) (hδ : fw s 76 = δ d) :
    ∃ s', runBlock isa (round ρ) s = some s' ∧
      (∀ x < 64, words s' x = roundW ρ (keyW s.mem P) (words s) x) ∧ fw s' 74 = P + δ d ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [headR s 75] s.mem s'.mem := by
  obtain ⟨s₁, run₁, k₁, p₁, w₁, g₁, rd₁, wr₁, sp₁, f₁⟩ := keyLoad_ok d h hs hk hP hδ
  have h₁ : Room s₁ := h.congr g₁ wr₁
  obtain ⟨s₂, run₂, w₂, g₂, rd₂, wr₂, sp₂, f₂⟩ := stepsCode_ok ρ (keyW s.mem P) (Nat.le_refl 8) h₁ k₁
  refine ⟨s₂, ?_, fun x hx => ?_, ?_, g₂.trans g₁, rd₂.trans rd₁, wr₂.trans wr₁, sp₂.trans sp₁, ?_⟩
  · rw [round_eq]; exact runBlock_cat_some run₁ run₂
  · rw [w₂ x hx]
    exact VG.Proof.TripleDes.Bitslice.steps_congr ρ _ (Nat.le_refl 8) w₁ x hx
  · rw [fw_of_frame h₁ g₂ f₂ (by decide) (by decide), p₁]
  · rw [stR_congr g₁] at f₂
    exact f₁.trans (headR_mono (by decide) f₂)

/-! ## Pairs of rounds -/

/-- The count of pairs left, one less. -/
def countDown : List Instr := [.ldr .r0 base cntOff, .subs .r0 .r0 (.imm 1), .str .r0 base cntOff]

theorem roundPair_eq : roundPair = round .ba ++ (round .ab ++ countDown) := by
  simp only [roundPair, countDown, List.append_assoc]

theorem countDown_ok {s : State} (h : Room s) :
    ∃ s', runBlock isa countDown s = some s' ∧ fw s' 75 = fw s 75 - 1 ∧
      s'.z = (fw s 75 - 1 == 0) ∧ (∀ j < 256, j ≠ 75 → fw s' j = fw s j) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [headR s 76] s.mem s'.mem := by
  have e₁ := exec_ldrFw h (t := .r0) (off := cntOff) 75 rfl (by decide)
  let s₁ := s.setReg .r0 (fw s 75)
  have e₂ := exec_subs (s := s₁) (d := .r0) (n := .r0) (op2_imm (v := 1) (by decide))
  let s₂ := (subFlags s₁ (s₁.gpr .r0) 1).setReg .r0 (s₁.gpr .r0 - 1)
  have h₂ : Room s₂ := h.congr rfl rfl
  have e₃ := exec_strFw h₂ (t := .r0) (off := cntOff) 75 rfl (by decide)
  have v : s₂.gpr .r0 = fw s 75 - 1 := by
    simp only [s₂, s₁, RegUpd.gpr_setReg_self]
  refine ⟨stFw s₂ 75 (s₂.gpr .r0), ?_, ?_, ?_, fun j hj hne => ?_, rfl, rfl, rfl, rfl,
    stFw_frame h₂ (by decide) (by decide) _⟩
  · rw [countDown, runBlock_cons, show base = .r3 from rfl, e₁, runStep_some, runBlock_cons, e₂,
      runStep_some, runBlock_cons, e₃, runStep_some, runBlock_nil]
  · rw [fw_stFw h₂ (by decide) (by decide), ite_eq_left rfl, v]
  · show (s₁.gpr .r0 - 1 == 0) = _
    simp only [s₁, RegUpd.gpr_setReg_self]
  · rw [fw_stFw h₂ (by decide) hj, ite_eq_right hne]; rfl

theorem roundPair_ok (d : Direction) {s : State} (h : Room s) {Sb P : BitVec 32} (hs : Sched s Sb)
    (hk₁ : KeyAt Sb P) (hk₂ : KeyAt Sb (P + δ d)) (hP : fw s 74 = P) (hδ : fw s 76 = δ d) :
    ∃ s', runBlock isa roundPair s = some s' ∧
      (∀ x < 64, words s' x = roundW .ab (keyW s.mem (P + δ d))
        (roundW .ba (keyW s.mem P) (words s)) x) ∧
      fw s' 74 = P + δ d + δ d ∧ fw s' 75 = fw s 75 - 1 ∧ s'.z = (fw s 75 - 1 == 0) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [headR s 76] s.mem s'.mem := by
  obtain ⟨s₁, run₁, w₁, p₁, g₁, rd₁, wr₁, sp₁, f₁⟩ := round_ok d .ba h hs hk₁ hP hδ
  have h₁ : Room s₁ := h.congr g₁ wr₁
  have hs₁ : Sched s₁ Sb := hs.congr g₁ rd₁
  obtain ⟨s₂, run₂, w₂, p₂, g₂, rd₂, wr₂, sp₂, f₂⟩ := round_ok d .ab h₁ hs₁ hk₂ p₁
    ((fw_of_frame h g₁ f₁ (by decide) (by decide)).trans hδ)
  have g₂' : s₂.gpr .r3 = s.gpr .r3 := g₂.trans g₁
  have h₂ : Room s₂ := h.congr g₂' (wr₂.trans wr₁)
  have f₁₂ : Frame [headR s 75] s.mem s₂.mem := f₁.trans (by rw [← headR_congr g₁]; exact f₂)
  obtain ⟨s₃, run₃, c₃, z₃, o₃, g₃, rd₃, wr₃, sp₃, f₃⟩ := countDown_ok h₂
  have c₂ : fw s₂ 75 = fw s 75 := fw_of_frame h g₂' f₁₂ (by decide) (by decide)
  refine ⟨s₃, ?_, fun x hx => ?_, ?_, by rw [c₃, c₂], by rw [z₃, c₂], g₃.trans g₂',
    rd₃.trans (rd₂.trans rd₁), wr₃.trans (wr₂.trans wr₁), sp₃.trans (sp₂.trans sp₁), ?_⟩
  · rw [roundPair_eq]; exact runBlock_cat_some run₁ (runBlock_cat_some run₂ run₃)
  · have : words s₃ x = words s₂ x := by
      rw [words, o₃ _ (by unfold spills; omega_using [hx]) (by unfold spills; omega_using [hx])]; rfl
    rw [this, w₂ x hx, keyW_frame hs hk₂ (by decide) f₁]
    exact VG.Proof.TripleDes.Bitslice.roundW_congr .ab _ w₁ x hx
  · rw [o₃ _ (by decide) (by decide), p₂]
  · exact (headR_mono (by decide) f₁₂).trans (by rw [← headR_congr g₂']; exact f₃)

/-! ## A pass -/

/-- The word of the component that is round `r`'s key. -/
def ix (d : Direction) (r : Nat) : Nat := if d = .encrypt then r else 15 - r

theorem kaddr : ∀ c < 3, ∀ d : Direction, ∀ r < 16,
    BitVec.ofNat 32 (keyOff c d) + BitVec.ofNat 32 r * δ d = BitVec.ofNat 32 (8 * (16 * c + ix d r)) := by
  intro c hc d r hr
  cases d
  · exact (by decide : ∀ c < 3, ∀ r < 16, BitVec.ofNat 32 (keyOff c .encrypt) + BitVec.ofNat 32 r * δ .encrypt =
      BitVec.ofNat 32 (8 * (16 * c + ix .encrypt r))) c hc r hr
  · exact (by decide : ∀ c < 3, ∀ r < 16, BitVec.ofNat 32 (keyOff c .decrypt) + BitVec.ofNat 32 r * δ .decrypt =
      BitVec.ofNat 32 (8 * (16 * c + ix .decrypt r))) c hc r hr

theorem kptr_succ (a₀ δ : BitVec 32) (r : Nat) :
    a₀ + BitVec.ofNat 32 r * δ + δ = a₀ + BitVec.ofNat 32 (r + 1) * δ := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_mul]
  exact congrArg (fun t => a₀ + (BitVec.ofNat 32 r * δ + t)) (BitVec.one_mul δ).symm

/-- The keys of a pass: those at `P + r δ`. -/
def keyOf (m : Mem) (P δ : BitVec 32) (r : Nat) : BitVec 48 := keyW m (P + BitVec.ofNat 32 r * δ)

/-- The pass's first key's pointer. -/
def passP (Sb : BitVec 32) (c : Nat) (d : Direction) : BitVec 32 := Sb + BitVec.ofNat 32 (keyOff c d)

theorem ix_lt (d : Direction) {r : Nat} (hr : r < 16) : ix d r < 16 := by
  unfold ix; split <;> omega_arith

theorem passKeyAt (Sb : BitVec 32) {c : Nat} (hc : c < 3) (d : Direction) {r : Nat} (hr : r < 16) :
    KeyAt Sb (passP Sb c d + BitVec.ofNat 32 r * δ d) := by
  have := ix_lt d hr
  refine ⟨16 * c + ix d r, by omega_using [hc, this], ?_⟩
  rw [passP, BitVec.add_assoc, kaddr c hc d r hr]

theorem keyOf_pass (m : Mem) {Sb : BitVec 32} (hf : Sb.toNat + 384 ≤ 2 ^ 32) {c : Nat} (hc : c < 3)
    (d : Direction) {r : Nat} (hr : r < 16) :
    keyOf m (passP Sb c d) (δ d) r =
      roundKey (componentSchedule (scheduleAt m (State.addr Sb)) c) d r := by
  have hi := ix_lt d hr
  unfold roundKey
  rw [show (if d = .encrypt then r else 15 - r) = ix d r from rfl,
    componentSchedule_readW m _ _ _ hc hi, keyOf, keyW, passP, BitVec.add_assoc, kaddr c hc d r hr,
    addr_add (by omega_using [hf, hc, hi])]

/-- What the loop of pairs keeps after `m` pairs from `s₀`. -/
structure PairInv (s₀ : State) (Sb : BitVec 32) (c : Nat) (d : Direction) (m : Nat) (s : State) :
    Prop where
  le : m ≤ 8
  base : s.gpr .r3 = s₀.gpr .r3
  ptr : fw s 74 = passP Sb c d + BitVec.ofNat 32 (2 * m) * δ d
  cnt : fw s 75 = BitVec.ofNat 32 (8 - m)
  step : fw s 76 = δ d
  wds : ∀ x < 64, words s x =
    VG.Proof.TripleDes.Bitslice.pairs (keyOf s₀.mem (passP Sb c d) (δ d)) m (words s₀) x
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [headR s₀ 77] s₀.mem s.mem

theorem pair_step {s₀ : State} (h₀ : Room s₀) {Sb : BitVec 32} (hs₀ : Sched s₀ Sb) {c : Nat}
    (hc : c < 3) {d : Direction} {m : Nat} (hm : m < 8) {s : State} (I : PairInv s₀ Sb c d m s) :
    ∃ s', runBlock isa roundPair s = some s' ∧ PairInv s₀ Sb c d (m + 1) s' ∧
      s'.z = decide (m + 1 = 8) := by
  have h : Room s := h₀.congr I.base I.wr
  have hs : Sched s Sb := hs₀.congr I.base I.rd
  have hk₁ := passKeyAt Sb hc d (r := 2 * m) (by omega_using [hm])
  have hk₂ := passKeyAt Sb hc d (r := 2 * m + 1) (by omega_using [hm])
  rw [← kptr_succ] at hk₂
  obtain ⟨s', run, w, p74, p75, pz, g, rd, wr, sp, f⟩ := roundPair_ok d h hs hk₁ hk₂ I.ptr I.step
  have rk : ∀ r < 16, keyW s.mem (passP Sb c d + BitVec.ofNat 32 r * δ d) =
      keyW s₀.mem (passP Sb c d + BitVec.ofNat 32 r * δ d) := fun r hr =>
    keyW_frame hs₀ (passKeyAt Sb hc d hr) (by decide) I.frame
  have cnt : fw s 75 - 1 = BitVec.ofNat 32 (8 - (m + 1)) := by
    rw [I.cnt]
    exact (by decide : ∀ m < 8, BitVec.ofNat 32 (8 - m) - 1 = BitVec.ofNat 32 (8 - (m + 1))) m hm
  refine ⟨s', run, ⟨by omega_using [hm], g.trans I.base, ?_, by rw [p75, cnt],
    (fw_of_frame h g f (by decide) (by decide)).trans I.step, fun x hx => ?_,
    rd.trans I.rd, wr.trans I.wr, sp.trans I.sp, ?_⟩, ?_⟩
  · rw [p74, kptr_succ, kptr_succ]; congr 3
  · have e : passP Sb c d + BitVec.ofNat 32 (2 * m) * δ d + δ d =
        passP Sb c d + BitVec.ofNat 32 (2 * m + 1) * δ d := kptr_succ _ _ _
    rw [w x hx, e, rk _ (by omega_using [hm]), rk _ (by omega_using [hm])]
    simp only [VG.Proof.TripleDes.Bitslice.pairs]
    exact VG.Proof.TripleDes.Bitslice.roundW_congr .ab _
      (VG.Proof.TripleDes.Bitslice.roundW_congr .ba _ I.wds) x hx
  · exact I.frame.trans (by rw [← headR_congr I.base]; exact headR_mono (by decide) f)
  · rw [pz, cnt]
    exact (by decide : ∀ m < 8, (BitVec.ofNat 32 (8 - (m + 1)) == 0) = decide (m + 1 = 8)) m hm

theorem pairLoop_ok {s₀ : State} (h₀ : Room s₀) {Sb : BitVec 32} (hs₀ : Sched s₀ Sb) {c : Nat}
    (hc : c < 3) (d : Direction) {s : State} (I : PairInv s₀ Sb c d 0 s) :
    WP isa (.loop (.block roundPair) .ne) s (PairInv s₀ Sb c d 8) := by
  refine WP.loop (M := isa) (fun n v => ∃ m, m < 8 ∧ n = 8 - m ∧ PairInv s₀ Sb c d m v) ?_ 8 s
    ⟨0, by decide, rfl, I⟩
  intro n v ⟨m, hm, hn, J⟩
  obtain ⟨v', run, J', z⟩ := pair_step h₀ hs₀ hc hm J
  refine WP.of_runBlock ⟨v', run, ?_⟩
  rw [show isa.eval .ne v' = some !v'.z from rfl, z]
  by_cases e : m + 1 = 8
  · left; exact ⟨by simp [e], e ▸ J'⟩
  · right
    exact ⟨by simp [e], 8 - (m + 1), by omega_using [hm, hn], m + 1, by omega_using [hm, e], rfl, J'⟩

/-- The step's store, with `r0` 8: word 76 becomes `δ d`. -/
theorem stepStore_ok (d : Direction) {t : State} (h : Room t) (h8 : t.gpr .r0 = 8) :
    ∃ t', runBlock isa (stepStore d) t = some t' ∧
      (∀ j < 256, fw t' j = if j = 76 then δ d else fw t j) ∧ t'.gpr .r3 = t.gpr .r3 ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧ Frame [headR t 77] t.mem t'.mem := by
  cases d
  · have e₁ := exec_strFw h (t := .r0) (off := stepOff) 76 rfl (by decide)
    refine ⟨stFw t 76 (t.gpr .r0), ?_, fun j hj => ?_, rfl, rfl, rfl, rfl,
      stFw_frame h (by decide) (by decide) _⟩
    · rw [stepStore, runBlock_cons, show base = .r3 from rfl, e₁, runStep_some, runBlock_nil]
    · rw [fw_stFw h (by decide) hj, h8]; rfl
  · have e₁ := exec_mvn (s := t) (d := .r0) (op2_imm (v := 7) (by decide))
    let t₁ := t.setReg .r0 (~~~7)
    have h₁ : Room t₁ := h.congr rfl rfl
    have e₂ := exec_strFw h₁ (t := .r0) (off := stepOff) 76 rfl (by decide)
    refine ⟨stFw t₁ 76 (t₁.gpr .r0), ?_, fun j hj => ?_, rfl, rfl, rfl, rfl,
      stFw_frame h₁ (by decide) (by decide) _⟩
    · rw [stepStore, runBlock_cons, e₁, runStep_some, runBlock_cons, show base = .r3 from rfl, e₂,
        runStep_some, runBlock_nil]
    · rw [fw_stFw h₁ (by decide) hj, RegUpd.gpr_setReg_self, fw_setReg _ (by decide)]; rfl

theorem passStart_ok (c : Nat) (hc : c < 3) (d : Direction) {s : State} (h : Room s) {Sb : BitVec 32}
    (hS : fw s 77 = Sb) :
    ∃ s', runBlock isa (passStart c d) s = some s' ∧ PairInv s Sb c d 0 s' ∧ fw s' 6 = fw s 6 := by
  have e₁ := exec_ldrFw h (t := .r0) (off := schedOff) 77 rfl (by decide)
  let s₁ := s.setReg .r0 (fw s 77)
  have enc : encodable (BitVec.ofNat 32 (keyOff c d)) = true := by
    cases d
    · exact (by decide : ∀ c < 3, encodable (BitVec.ofNat 32 (keyOff c .encrypt)) = true) c hc
    · exact (by decide : ∀ c < 3, encodable (BitVec.ofNat 32 (keyOff c .decrypt)) = true) c hc
  have e₂ := exec_dp (s := s₁) (op := .add) (d := .r0) (n := .r0) (op2_imm enc)
  let s₂ := s₁.setReg .r0 (dpVal .add (s₁.gpr .r0) (BitVec.ofNat 32 (keyOff c d)))
  have h₂ : Room s₂ := h.congr rfl rfl
  have e₃ := exec_strFw h₂ (t := .r0) (off := kpOff) 74 rfl (by decide)
  let s₃ := stFw s₂ 74 (s₂.gpr .r0)
  have h₃ : Room s₃ := h₂.stFw _ _
  have e₄ := exec_mov (s := s₃) (d := .r0) (o := .imm 8) (op2_imm (by decide))
  let s₄ := s₃.setReg .r0 8
  have h₄ : Room s₄ := h₃.congr rfl rfl
  have e₅ := exec_strFw h₄ (t := .r0) (off := cntOff) 75 rfl (by decide)
  let s₅ := stFw s₄ 75 (s₄.gpr .r0)
  have h₅ : Room s₅ := h₄.stFw _ _
  obtain ⟨s₆, run₆, f₆, g₆, rd₆, wr₆, sp₆, fr₆⟩ :=
    stepStore_ok d h₅ (by simp only [s₅, gpr_stFw, s₄, RegUpd.gpr_setReg_self])
  have p : s₂.gpr .r0 = passP Sb c d := by
    simp only [s₂, s₁, RegUpd.gpr_setReg_self, hS, dpVal, passP]
  have z : BitVec.ofNat 32 (2 * 0) * δ d = 0#32 := by cases d <;> decide
  -- the words below the step, as `s₅` has them
  have f₅ : ∀ j < 256, j ≠ 76 → fw s₆ j = fw s₅ j := fun j hj hne => by
    rw [f₆ j hj, ite_eq_right hne]
  refine ⟨s₆, ?_, ⟨by decide, g₆, ?_, ?_, ?_, fun x hx => ?_, rd₆, wr₆, sp₆, ?_⟩, ?_⟩
  · refine runBlock_cat_some ?_ run₆
    rw [runBlock_cons, show base = .r3 from rfl, e₁, runStep_some, runBlock_cons, e₂,
      runStep_some, runBlock_cons, e₃, runStep_some, runBlock_cons, e₄, runStep_some, runBlock_cons,
      e₅, runStep_some, runBlock_nil]
  · rw [f₅ 74 (by decide) (by decide), fw_stFw h₄ (by decide) (by decide), ite_eq_right (by decide)]
    show fw s₃ 74 = _
    rw [fw_stFw h₂ (by decide) (by decide), ite_eq_left rfl, p, z, BitVec.add_zero]
  · rw [f₅ 75 (by decide) (by decide), fw_stFw h₄ (by decide) (by decide), ite_eq_left rfl]
    simp only [s₄, RegUpd.gpr_setReg_self]; rfl
  · rw [f₆ 76 (by decide), ite_eq_left rfl]
  · rw [words, f₅ _ (by unfold spills; omega_using [hx]) (by unfold spills; omega_using [hx])]
    show words s₅ x = _
    rw [words_stFw h₄ (by decide) (by decide) hx]
    show words s₃ x = _
    rw [words_stFw h₂ (by decide) (by decide) hx]
    rfl
  · have f₁ : Frame [headR s 77] s.mem s₃.mem := stFw_frame h₂ (by decide) (by decide) _
    have f₂ : Frame [headR s 77] s₃.mem s₅.mem := stFw_frame h₄ (by decide) (by decide) _
    exact (f₁.trans f₂).trans fr₆
  · rw [f₅ 6 (by decide) (by decide), fw_stFw h₄ (by decide) (by decide), ite_eq_right (by decide)]
    show fw (s₃.setReg .r0 8) 6 = _
    rw [fw_setReg _ (by decide)]
    show fw (stFw s₂ 74 (s₂.gpr .r0)) 6 = _
    rw [fw_stFw h₂ (by decide) (by decide), ite_eq_right (by decide)]
    show fw ((s.setReg .r0 (fw s 77)).setReg .r0 _) 6 = _
    rw [fw_setReg _ (by decide), fw_setReg _ (by decide)]

/-- A state with the words and permissions of one the loop of pairs is at
keeps its invariant. -/
theorem PairInv.transfer {s₀ : State} {Sb : BitVec 32} {c : Nat} {d : Direction} {m : Nat}
    {s s' : State} (I : PairInv s₀ Sb c d m s) (hb : s'.gpr .r3 = s.gpr .r3) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hsp : s'.sp = s.sp) (hw : ∀ k, 8 ≤ k → k < 77 → fw s' k = fw s k)
    (hf : Frame [headR s 77] s.mem s'.mem) : PairInv s₀ Sb c d m s' :=
  ⟨I.le, hb.trans I.base, (hw 74 (by decide) (by decide)).trans I.ptr,
    (hw 75 (by decide) (by decide)).trans I.cnt, (hw 76 (by decide) (by decide)).trans I.step,
    fun x hx => (hw (spills + x) (by unfold spills; omega_using []) (by unfold spills; omega_using [hx])).trans
      (I.wds x hx),
    hrd.trans I.rd, hwr.trans I.wr, hsp.trans I.sp,
    I.frame.trans (by rw [← headR_congr I.base]; exact hf)⟩

/-- A pass's rounds, from where its start leaves the loop of pairs. -/
theorem rounds_ok {s₀ : State} (h₀ : Room s₀) {Sb : BitVec 32} (hs₀ : Sched s₀ Sb) {c : Nat} (hc : c < 3)
    (d : Direction) {u : State} (I : PairInv s₀ Sb c d 0 u) :
    WP isa rounds u fun s' =>
      (∀ x < 64, words s' x =
        passW (componentSchedule (scheduleAt s₀.mem (State.addr Sb)) c) d (words s₀) x) ∧
      s'.gpr .r3 = s₀.gpr .r3 ∧ s'.rd = s₀.rd ∧ s'.wr = s₀.wr ∧ s'.sp = s₀.sp ∧
      Frame [headR s₀ 77] s₀.mem s'.mem := by
  unfold rounds
  apply WP.seq
  refine WP.mono (pairLoop_ok h₀ hs₀ hc d I) fun v J => ?_
  have hv : Room v := h₀.congr J.base J.wr
  obtain ⟨v', run, w, g, rd, wr, sp, f⟩ := swapHalves_ok hv
  refine WP.of_runBlock ⟨v', run, fun x hx => ?_, g.trans J.base, rd.trans J.rd, wr.trans J.wr,
    sp.trans J.sp, ?_⟩
  · rw [w x hx, VG.Proof.TripleDes.Bitslice.passW]
    refine VG.Proof.TripleDes.Bitslice.swapW_congr (fun y hy => ?_) x hx
    rw [J.wds y hy, VG.Proof.TripleDes.Bitslice.pairs_keys_congr 8
      (fun r hr => keyOf_pass _ hs₀.fit hc d hr)]
  · rw [stR_congr J.base] at f
    exact J.frame.trans (headR_mono (by decide) f)

/-! ## The rounds as a function

`roundsCall_ok`: a call of `vg_triple_des_rounds` does what the rounds do
(`rounds_ok`), in the direction whose step the pass set. The
function keeps its return address in word 7 of the working space, a word of
the spills that no instruction of the rounds stores to or that writes `r3`,
and keeps word 6, where the passes keep theirs, in the same way (`keepsW`,
checked of every instruction by evaluation, and `exec_keepsWord`). -/

/-- `i` stores only words of the working space other than word `k`, and does
not write `r3`. -/
def keepsW (k : Nat) : Instr → Bool
  | .str _ n d => n == .r3 && d % 4 == 0 && d / 4 != k && decide (d < 1024)
  | .strb .. | .push _ | .pop .. | .alloc _ | .free _ => false
  | i => !clobbers i .r3

theorem keepsW_r3 {k : Nat} {i : Instr} (hi : keepsW k i = true) : clobbers i .r3 = false := by
  cases i <;> simp_all [keepsW, clobbers, dstOf]

theorem exec_mem_of_noStore {i : Instr} {s s' : State} (h : exec i s = some s')
    (hi : ∀ t n off, i ≠ .str t n off) (hb : ∀ t n off, i ≠ .strb t n off) : s'.mem = s.mem := by
  cases i with
  | str t n off => exact absurd rfl (hi t n off)
  | strb t n off => exact absurd rfl (hb t n off)
  | _ =>
    simp only [reduceExec, State.load32, State.load8, Option.map_eq_some_iff] at h
    (repeat' split at h) <;>
    (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    first
    | (subst h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)
    | (cases h)

theorem exec_keepsW {k : Nat} (hk : k < 256) {i : Instr} {s s' : State} (hi : keepsW k i = true)
    (hfit : (s.gpr .r3).toNat + 1024 ≤ 2 ^ 32) (h : exec i s = some s') : fw s' k = fw s k := by
  cases i with
  | str t n d =>
    simp only [keepsW, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨rfl, h4⟩, hne⟩, hd⟩ := hi
    obtain ⟨j, rfl⟩ : ∃ j, d = 4 * j := ⟨d / 4, by omega_using [h4]⟩
    simp only [reduceExec, State.store32] at h
    split at h <;> [skip; cases h]
    split at h <;> [skip; cases h]
    simp only [Option.some.injEq] at h; subst h
    show (s.mem.writeW (wordAddr (s.gpr .r3) j) _).readW (wordAddr (s.gpr .r3) k) 32 = _
    exact Mem.readW_writeW_sep (w := 32) (w' := 32)
      (VG.Arm.Straight.slot_sep _ (by omega_using [hfit, hk]) (by omega_using [hfit, hd])
        (by omega_using [hne])) (by decide)
  | _ =>
    first
    | (simp [keepsW] at hi; done)
    | (simp only [fw, exec_gpr (keepsW_r3 hi) h,
        exec_mem_of_noStore h (fun _ _ _ e => nomatch e) (fun _ _ _ e => nomatch e)])

/-- What code that `keepsW k` accepts keeps: `r3`, and word `k` where the
working space fits. -/
def wGet (k : Nat) (s : State) : BitVec 32 × BitVec 32 :=
  (s.gpr .r3, if (s.gpr .r3).toNat + 1024 ≤ 2 ^ 32 then fw s k else 0)

/-- Code every instruction of which `keepsW k` accepts, without calls, keeps
`r3` and word `k`. -/
theorem exec_keepsWord {k : Nat} (hk : k < 256) {c : Prog isa} (hc : ∀ i ∈ instrs c, keepsW k i = true)
    (hn : c.noCalls = true) {s s' : State} {t : List Leak} (h : Exec isa c s t s')
    (hfit : (s.gpr .r3).toNat + 1024 ≤ 2 ^ 32) : fw s' k = fw s k := by
  have e := Exec.keep (wGet k) (ok := fun i => keepsW k i = true)
    (fun {i s s'} hi he => by
      have h3 : s'.gpr .r3 = s.gpr .r3 := exec_gpr (keepsW_r3 hi) he
      unfold wGet
      rw [h3]
      split
      · rename_i hf; rw [exec_keepsW hk hi hf he]
      · rfl)
    (fun {_ j _ _ _ _} hj _ hq _ => by
      change pop j _ _ = some _ at hq
      cases j <;> simp [keepsW, pop] at hj hq) hc (.inl hn) h
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [wGet] at e1 e2
  rw [e1] at e2
  simp only [hfit, ↓reduceIte] at e2
  exact e2

theorem rounds_keeps6 : (instrs rounds).all (keepsW 6) = true := by
  lit_decide

theorem rounds_keeps7 : (instrs rounds).all (keepsW 7) = true := by
  lit_decide

theorem rounds_noCalls : rounds.noCalls = true := by
  lit_decide

/-- The rounds, as a function: as `rounds_ok`, and `lr` and word 6 back. -/
theorem roundsFn_ok {s₀ : State} (h₀ : Room s₀) {Sb : BitVec 32} (hs₀ : Sched s₀ Sb) {c : Nat} (hc : c < 3)
    (d : Direction) {u : State} (I : PairInv s₀ Sb c d 0 u) :
    WP isa roundsFn u fun s' =>
      ((∀ x < 64, words s' x =
        passW (componentSchedule (scheduleAt s₀.mem (State.addr Sb)) c) d (words s₀) x) ∧
      s'.gpr .r3 = s₀.gpr .r3 ∧ s'.rd = s₀.rd ∧ s'.wr = s₀.wr ∧ s'.sp = s₀.sp ∧
      Frame [headR s₀ 77] s₀.mem s'.mem) ∧ s'.gpr .lr = u.gpr .lr ∧ fw s' 6 = fw u 6 := by
  have hu : Room u := h₀.congr I.base I.wr
  unfold roundsFn
  rw [wp_align]
  apply WP.seq
  refine WP.of_runBlock ⟨stFw u 7 (u.gpr .lr), ?_, ?_⟩
  · rw [runBlock_cons, show base = .r3 from rfl,
      exec_strFw hu (off := roundsLrOff) 7 rfl (by decide), runStep_some, runBlock_nil]
  have h₁ : Room (stFw u 7 (u.gpr .lr)) := hu.stFw _ _
  have I₁ : PairInv s₀ Sb c d 0 (stFw u 7 (u.gpr .lr)) :=
    I.transfer rfl rfl rfl rfl (fun k hk hk' => by
      rw [fw_stFw hu (by decide) (by omega_using [hk']), ite_eq_right (by omega_using [hk])])
      (stFw_frame hu (by decide) (by decide) _)
  apply WP.seq
  obtain ⟨tr, v, he, ⟨w, r3, rd, wr, sp, f⟩⟩ := rounds_ok h₀ hs₀ hc d I₁
  have l7 : fw v 7 = fw (stFw u 7 (u.gpr .lr)) 7 :=
    exec_keepsWord (k := 7) (by decide) (List.all_eq_true.mp rounds_keeps7) rounds_noCalls he h₁.fit
  have l6 : fw v 6 = fw (stFw u 7 (u.gpr .lr)) 6 :=
    exec_keepsWord (k := 6) (by decide) (List.all_eq_true.mp rounds_keeps6) rounds_noCalls he h₁.fit
  refine ⟨tr, v, he, ?_⟩
  have hv : Room v := h₀.congr r3 wr
  refine WP.of_runBlock ⟨v.setReg .lr (fw v 7), ?_, ⟨fun x hx => ?_, ?_, rd, wr, sp, f⟩, ?_, ?_⟩
  · rw [runBlock_cons, show base = .r3 from rfl,
      exec_ldrFw hv (off := roundsLrOff) 7 rfl (by decide), runStep_some, runBlock_nil]
  · simp only [words]
    rw [fw_setReg _ (by decide)]
    exact w x hx
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact r3
  · rw [RegUpd.gpr_setReg_self, l7, fw_stFw hu (by decide) (by decide), ite_eq_left rfl]
  · rw [fw_setReg _ (by decide), l6, fw_stFw hu (by decide) (by decide), ite_eq_right (by decide)]

/-- A call of the rounds does what the rounds do, and keeps word 6. -/
theorem roundsCall_ok {s₀ : State} (h₀ : Room s₀) {Sb : BitVec 32} (hs₀ : Sched s₀ Sb) {c : Nat}
    (hc : c < 3) (d : Direction) {u : State} (I : PairInv s₀ Sb c d 0 u) :
    WP isa roundsCall u fun s' =>
      ((∀ x < 64, words s' x =
        passW (componentSchedule (scheduleAt s₀.mem (State.addr Sb)) c) d (words s₀) x) ∧
      s'.gpr .r3 = s₀.gpr .r3 ∧ s'.rd = s₀.rd ∧ s'.wr = s₀.wr ∧ s'.sp = s₀.sp ∧
      Frame [headR s₀ 77] s₀.mem s'.mem) ∧ fw s' 6 = fw u 6 := by
  have g3 : u.callEntry.gpr .r3 = u.gpr .r3 := State.callEntry_gpr _ (by decide)
  have fe : ∀ k, fw u.callEntry k = fw u k := fun k => by simp only [fw, State.callEntry_mem, g3]
  have Ic : PairInv s₀ Sb c d 0 u.callEntry :=
    I.transfer g3 rfl rfl rfl (fun k _ _ => fe k) (by rw [State.callEntry_mem]; exact Frame.refl _ _)
  obtain ⟨tr, s₂, he, p, lr, six⟩ := roundsFn_ok h₀ hs₀ hc d Ic
  exact ⟨_, s₂, .call (call_callEntry u) he (by show (if _ then _ else _) = _; rw [ite_eq_left lr]),
    p, six.trans (fe 6)⟩

theorem pass_ok (c : Nat) (hc : c < 3) (d : Direction) {s : State} (h : Room s) {Sb : BitVec 32}
    (hs : Sched s Sb) (hS : fw s 77 = Sb) :
    WP isa (pass c d) s fun s' =>
      ((∀ x < 64, words s' x =
        passW (componentSchedule (scheduleAt s.mem (State.addr Sb)) c) d (words s) x) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [headR s 77] s.mem s'.mem) ∧ fw s' 6 = fw s 6 := by
  unfold pass
  apply WP.seq
  obtain ⟨s₁, run₁, I0, six₁⟩ := passStart_ok c hc d h hS
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  exact WP.mono (roundsCall_ok h hs hc d I0) fun v ⟨p, six⟩ => ⟨p, six.trans six₁⟩

/-! ## The three passes -/

theorem scheduleAt_frame {s : State} {Sb : BitVec 32} (hs : Sched s Sb) {n : Nat} (hn : n ≤ 256)
    {m : Mem} (hf : Frame [headR s n] s.mem m) :
    scheduleAt m (State.addr Sb) = scheduleAt s.mem (State.addr Sb) :=
  VG.Proof.TripleDes.scheduleAt_eq_of_frame _ hf fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hs.apart.sub_right (Region.sub_prefix (by omega_using [hn]))

theorem passes_ok (d : Direction) {s : State} (h : Room s) {Sb : BitVec 32} (hs : Sched s Sb)
    (hS : fw s 77 = Sb) :
    WP isa (passes d) s fun s' =>
      (∀ x < 64, words s' x = tdeaW (scheduleAt s.mem (State.addr Sb)) d (words s) x) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [headR s 77] s.mem s'.mem ∧ fw s' 6 = fw s 6 := by
  have step : ∀ (c : Nat) (_ : c < 3) (d' : Direction) {u : State}, u.gpr .r3 = s.gpr .r3 →
      u.rd = s.rd → u.wr = s.wr → Frame [headR s 77] s.mem u.mem →
      ∀ {Q : State → Prop}, (∀ u', (∀ x < 64, words u' x = passW (componentSchedule
        (scheduleAt s.mem (State.addr Sb)) c) d' (words u) x) → u'.gpr .r3 = u.gpr .r3 →
        u'.rd = u.rd → u'.wr = u.wr → u'.sp = u.sp → Frame [headR u 77] u.mem u'.mem →
        fw u' 6 = fw u 6 → Q u') →
      WP isa (pass c d') u Q := by
    intro c hc d' u gu rdu wru fu Q hQ
    have hu : Room u := h.congr gu wru
    have hsu : Sched u Sb := hs.congr gu rdu
    refine WP.mono (pass_ok c hc d' hu hsu ((fw_of_frame h gu fu (by decide) (by decide)).trans hS))
      fun u' ⟨⟨w, g, rd, wr, sp, f⟩, six⟩ => hQ u' ?_ g rd wr sp f six
    rw [scheduleAt_frame hs (by decide) fu] at w; exact w
  cases d
  all_goals
    unfold passes
    apply WP.seq
    refine step _ (by decide) _ rfl rfl rfl (Frame.refl _ _) fun u₁ w₁ g₁ rd₁ wr₁ sp₁ f₁ x₁ => ?_
    apply WP.seq
    refine step _ (by decide) _ g₁ rd₁ wr₁ f₁ fun u₂ w₂ g₂ rd₂ wr₂ sp₂ f₂ x₂ => ?_
    have g₂' : u₂.gpr .r3 = s.gpr .r3 := g₂.trans g₁
    have f₁₂ : Frame [headR s 77] s.mem u₂.mem := f₁.trans (by rw [← headR_congr g₁]; exact f₂)
    refine step _ (by decide) _ g₂' (rd₂.trans rd₁) (wr₂.trans wr₁) f₁₂
      fun u₃ w₃ g₃ rd₃ wr₃ sp₃ f₃ x₃ => ⟨fun x hx => ?_, g₃.trans g₂', rd₃.trans (rd₂.trans rd₁),
        wr₃.trans (wr₂.trans wr₁), sp₃.trans (sp₂.trans sp₁),
        f₁₂.trans (by rw [← headR_congr g₂']; exact f₃), x₃.trans (x₂.trans x₁)⟩
    rw [w₃ x hx]
    simp only [tdeaW]
    exact VG.Proof.TripleDes.Bitslice.passW_congr _ _
      (fun y hy => by rw [w₂ y hy]; exact VG.Proof.TripleDes.Bitslice.passW_congr _ _ w₁ y hy) x hx


/-! ## The passes as a function

`passesCall_ok`: a call of `vg_triple_des_passes_encrypt` or
`vg_triple_des_passes_decrypt` does what the passes do (`passes_ok`). The
function keeps its return address in word 6 of the working space, which the
passes keep (`passes_ok`, from `roundsCall_ok`). -/

theorem tdeaW_congrA (K : Spec.TripleDes.Schedule) (d : Direction) {W W' : Nat → BitVec 32}
    (hW : ∀ y < 64, W y = W' y) : ∀ x < 64, tdeaW K d W x = tdeaW K d W' x := by
  intro x hx
  cases d <;> simp only [tdeaW] <;>
  refine VG.Proof.TripleDes.Bitslice.passW_congr _ _ (fun y hy => ?_) x hx
  all_goals
    refine VG.Proof.TripleDes.Bitslice.passW_congr _ _ (fun y hy => ?_) y hy
    exact VG.Proof.TripleDes.Bitslice.passW_congr _ _ hW y hy

/-- The passes, as a function: as `passes_ok`, and `lr` back. -/
theorem passesFn_ok (d : Direction) {s : State} (h : Room s) {Sb : BitVec 32} (hs : Sched s Sb)
    (hS : fw s 77 = Sb) :
    WP isa (passesFn d) s fun s' =>
      ((∀ x < 64, words s' x = tdeaW (scheduleAt s.mem (State.addr Sb)) d (words s) x) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [headR s 77] s.mem s'.mem) ∧ s'.gpr .lr = s.gpr .lr := by
  unfold passesFn
  apply WP.seq
  refine WP.of_runBlock ⟨stFw s 6 (s.gpr .lr), ?_, ?_⟩
  · rw [runBlock_cons, show base = .r3 from rfl, exec_strFw h (off := lrOff) 6 rfl (by decide), runStep_some, runBlock_nil]
  have h₁ : Room (stFw s 6 (s.gpr .lr)) := h.stFw _ _
  have f₁ : Frame [headR s 77] s.mem (stFw s 6 (s.gpr .lr)).mem := stFw_frame h (by decide) (by decide) _
  have hS₁ : fw (stFw s 6 (s.gpr .lr)) 77 = Sb := by
    rw [fw_stFw h (by decide) (by decide), ite_eq_right (by decide), hS]
  have hl₁ : fw (stFw s 6 (s.gpr .lr)) 6 = s.gpr .lr := by
    rw [fw_stFw h (by decide) (by decide), ite_eq_left rfl]
  have ws₁ : ∀ y < 64, words (stFw s 6 (s.gpr .lr)) y = words s y := fun y hy => by
    simp only [words]
    rw [fw_stFw h (by decide) (by unfold spills; omega_using [hy]), ite_eq_right (by unfold spills; omega_using [])]
  apply WP.seq
  obtain ⟨tr, s₂, he, ⟨w₂, r3₂, rd₂, wr₂, sp₂, f₂, l₂⟩⟩ := passes_ok d h₁ (hs.congr rfl rfl) hS₁
  refine ⟨tr, s₂, he, ?_⟩
  have h₂ : Room s₂ := h₁.congr r3₂ wr₂
  refine WP.of_runBlock ⟨s₂.setReg .lr (fw s₂ 6), ?_, ⟨fun x hx => ?_, ?_, rd₂, wr₂, sp₂, ?_⟩, ?_⟩
  · rw [runBlock_cons, show base = .r3 from rfl, exec_ldrFw h₂ (off := lrOff) 6 rfl (by decide), runStep_some, runBlock_nil]
  · simp only [words]
    rw [fw_setReg _ (by decide)]
    show words s₂ x = _
    rw [w₂ x hx, scheduleAt_frame hs (by decide) f₁]
    exact tdeaW_congrA _ d ws₁ x hx
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact r3₂
  · exact f₁.trans f₂
  · rw [RegUpd.gpr_setReg_self, l₂, hl₁]

/-- A call of the passes does what the passes do. -/
theorem passesCall_ok (d : Direction) {s : State} (h : Room s) {Sb : BitVec 32} (hs : Sched s Sb)
    (hS : fw s 77 = Sb) :
    WP isa (passesCall d) s fun s' =>
      (∀ x < 64, words s' x = tdeaW (scheduleAt s.mem (State.addr Sb)) d (words s) x) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [headR s 77] s.mem s'.mem := by
  have g3 : s.callEntry.gpr .r3 = s.gpr .r3 := State.callEntry_gpr _ (by decide)
  have hc : Room s.callEntry := h.congr g3 rfl
  have hw : ∀ y, words s.callEntry y = words s y := fun y => by
    simp only [words, fw, State.callEntry_mem, g3]
  obtain ⟨tr, s₂, he, ⟨w, r3, rd, wr, sp, f⟩, lr⟩ :=
    passesFn_ok d hc (hs.congr g3 rfl) (by simp only [fw, State.callEntry_mem, g3]; exact hS)
  refine ⟨_, s₂, .call (call_callEntry s) he (by show (if _ then _ else _) = _; rw [ite_eq_left lr]), fun x hx => ?_,
    r3.trans g3, rd, wr, sp, ?_⟩
  · rw [w x hx, State.callEntry_mem]
    exact tdeaW_congrA _ d (fun y _ => hw y) x hx
  · rw [headR_congr g3, State.callEntry_mem] at f; exact f

end VG.Proof.TripleDes.Arm.Bitsliced
