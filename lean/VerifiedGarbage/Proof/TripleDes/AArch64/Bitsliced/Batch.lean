module

public import VerifiedGarbage.Proof.TripleDes.Bitslice.Tdea
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.TripleDes.Schedule
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.TripleDes.AArch64.Bitsliced.SboxLit
import VerifiedGarbage.Proof.TripleDes.Bitslice.LayoutLit
import VerifiedGarbage.Proof.TripleDes.SboxTables
public import VerifiedGarbage.Proof.TripleDes.AArch64.Bitsliced.Sbox
public import VerifiedGarbage.Proof.TripleDes.Bitslice.Io
public import VerifiedGarbage.Proof.Framework.Bitslice.Atoms
import VerifiedGarbage.Proof.TripleDes.Bitslice.TransposeIdx
public import VerifiedGarbage.Impl.TripleDes.AArch64.Bitsliced
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Spec.TripleDes
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.TripleDes.AArch64.Bytes
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.TripleDes.AArch64.Bitsliced.Step

/-! ### `TripleDes.AArch64.Bitsliced.Pass`, which this module and modules that import it used -/

section

/-! ### `TripleDes.AArch64.Bitsliced.Round`, which only this module used -/

section

/-!
# An AdvSIMD round on the machine

`round_ok`: the code of a round reads the round key at the key pointer
`x5`, broadcasts it, steps the pointer by `x10`, and does to the 64 state
words what `roundW` does, with the key's low 48 bits; then the pointers at
the halves trade places.
-/

@[expose] public section

namespace VG.Proof.TripleDes.AArch64.BitslicedNeon

open VG VG.AArch64 VG.AArch64.StraightV VG.AArch64.RegUpd VG.Impl.TripleDes.AArch64.BitsliceNeon
open VG.Impl.TripleDes.Bitslice
open VG.Spec.TripleDes (Direction)
open VG.Proof.TripleDes.Bitslice (step steps roundW steps_succ step_congr steps_congr flipRole rdOff_flip
  wrOff_flip)

theorem keyLoad_ok {s : State} (hkey : InRegions (s.rd ++ s.wr) (s.gpr .x5) 8) :
    ∃ s', runBlock isa keyLoad s = some s' ∧
      s'.v keyReg = ofVDwords (s.mem.readW (s.gpr .x5) 64) (s.mem.readW (s.gpr .x5) 64) ∧
      s'.gpr .x5 = s.gpr .x5 + s.gpr .x10 ∧
      (∀ r, r ≠ .x9 → r ≠ .x5 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ s'.sp = s.sp ∧ (∀ y, y ≠ keyReg → s'.v y = s.v y) := by
  let K := s.mem.readW (s.gpr .x5) 64
  have hk0 : InRegions (s.rd ++ s.wr) (s.gpr .x5 + BitVec.ofNat 64 0) 8 := by
    simpa using hkey
  let s₁ := s.write .x .x9 K
  have e₁ : exec (.ldr .x .x9 .x5 0) s = some s₁ := by
    rw [exec_ldr_x ⟨by decide, by decide⟩ hk0]; simp [s₁, K]
  let s₂ := s₁.setV keyReg (ofVDwords (s₁.gpr .x9) (s₁.gpr .x9))
  have e₂ : exec (.vop (.dup .d2 keyReg .x9)) s₁ = some s₂ := rfl
  have x9₁ : s₁.gpr .x9 = K := by simp [s₁, State.write]
  have x5₂ : s₂.gpr .x5 = s.gpr .x5 := by simp [s₂, s₁, State.write, State.setV]
  have x10₂ : s₂.gpr .x10 = s.gpr .x10 := by simp [s₂, s₁, State.write, State.setV]
  let s₃ := s₂.write .x .x5 (s₂.read .x .x5 + s₂.read .x .x10)
  have e₃ : exec (.add .x .x5 .x5 .x10) s₂ = some s₃ := exec_add
  refine ⟨s₃, ?_, ?_, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl, fun y hy => ?_⟩
  · rw [keyLoad, runBlock_cons, e₁, runStep_some, runBlock_cons, e₂, runStep_some, runBlock_cons,
      e₃, runStep_some, runBlock_nil]
  · show s₂.v keyReg = _; rw [v_setV_self, x9₁]
  · simp only [s₃, gpr_write_self, State.read, BitVec.setWidth_eq, x5₂, x10₂]
  · simp [s₃, s₂, s₁, State.write, State.setV, h1, h2]
  · show s₂.v y = s.v y; rw [v_setV_of_ne _ _ hy]; rfl

/-! ## The S-boxes -/

def stepsCode (n : Nat) : List Instr := (List.range n).flatMap sboxStep

theorem stepsCode_succ (n : Nat) : stepsCode (n + 1) = stepsCode n ++ sboxStep n := by
  simp only [stepsCode, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem stepsCode_ok (ρ : Role) {K : BitVec 64} {n : Nat} (hn : n ≤ 8) {s : State} (h : Room s)
    (hp : Ptrs ρ s) (hk : KeyRegs K s) :
    ∃ s', runBlock isa (stepsCode n) s = some s' ∧
      (∀ x < 64, words s' x = steps ρ (K.setWidth 48) n (words s) x) ∧
      KeyRegs K s' ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [stateR s] s.mem s'.mem := by
  induction n with
  | zero => exact ⟨s, runBlock_nil, fun _ _ => rfl, hk, rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  | succ n ih =>
    obtain ⟨s₁, run₁, w₁, k₁, g₁, rd₁, wr₁, sp₁, f₁⟩ := ih (by omega_using [hn])
    have h₁ := room_congr h (by rw [g₁]) wr₁
    obtain ⟨s₂, run₂, w₂, k₂, g₂, rd₂, wr₂, sp₂, -, f₂⟩ := sboxStep_ok ρ (by omega_using [hn] : n < 8) h₁
      (hp.congr (by rw [g₁]) (by rw [g₁]) (by rw [g₁])) k₁
    refine ⟨s₂, ?_, fun x hx => ?_, k₂, g₂.trans g₁, rd₂.trans rd₁, wr₂.trans wr₁, sp₂.trans sp₁, ?_⟩
    · rw [stepsCode_succ]; exact runBlock_cat_some run₁ run₂
    · rw [w₂ x hx, steps_succ]
      exact step_congr ρ _ (by omega_using [hn]) w₁ (w₁ x hx)
    · rw [show stateR s₁ = stateR s by simp only [stateR, g₁]] at f₂
      exact f₁.trans f₂

/-! ## A round -/

/-- The end of a round. -/
def roundEnd : List Instr := swapBases ++ ([.subImm .x .x7 .x7 1, .lsl .x .x9 .x7 60] : List Instr)

theorem roundEnd_run (s : State) :
    ∃ s', runBlock isa roundEnd s = some s' ∧ s'.gpr readBase = s.gpr writeBase ∧
      s'.gpr writeBase = s.gpr readBase ∧ s'.gpr .x7 = s.gpr .x7 - BitVec.ofNat 64 1 ∧
      s'.gpr .x9 = (s.gpr .x7 - BitVec.ofNat 64 1) <<< 60 ∧
      (∀ r, r ≠ .x7 → r ≠ .x9 → r ≠ .x16 → r ≠ .x17 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.v = s.v := by
  let s₁ := s.write .x .x9 (s.read .x .x16 + BitVec.ofNat _ 0)
  let s₂ := s₁.write .x .x16 (s₁.read .x .x17 + BitVec.ofNat _ 0)
  let s₃ := s₂.write .x .x17 (s₂.read .x .x9 + BitVec.ofNat _ 0)
  let s₄ := s₃.write .x .x7 (s₃.read .x .x7 - BitVec.ofNat _ 1)
  let s₅ := s₄.write .x .x9 (s₄.read .x .x7 <<< 60)
  refine ⟨s₅, ?_, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · show runBlock isa [.addImm .x .x9 .x16 0, .addImm .x .x16 .x17 0, .addImm .x .x17 .x9 0,
      .subImm .x .x7 .x7 1, .lsl .x .x9 .x7 60] s = _
    rw [runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons, exec_addImm_x (by decide),
      runStep_some, runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons,
      exec_subImm_x (by decide), runStep_some, runBlock_cons,
      show exec (.lsl .x .x9 .x7 60) s₄ = some s₅ from rfl, runStep_some, runBlock_nil]
  · simp [s₅, s₄, s₃, s₂, s₁, readBase, writeBase, gpr_write, State.read]
  · simp [s₅, s₄, s₃, s₂, s₁, readBase, writeBase, gpr_write, State.read]
  · simp [s₅, s₄, s₃, s₂, s₁, gpr_write, State.read]
  · simp [s₅, s₄, s₃, s₂, s₁, gpr_write, State.read]
  · simp [s₅, s₄, s₃, s₂, s₁, gpr_write, h1, h2, h3, h4]

theorem round_eq : round = keyLoad ++ stepsCode 8 ++ roundEnd := by
  simp only [round, stepsCode, roundEnd, List.append_assoc]

theorem round_ok (ρ : Role) {s : State} (h : Room s) (hp : Ptrs ρ s) (hz : s.v zeroReg = 0)
    (hkey : InRegions (s.rd ++ s.wr) (s.gpr .x5) 8) :
    ∃ s', runBlock isa round s = some s' ∧
      (∀ x < 64, words s' x = roundW ρ ((s.mem.readW (s.gpr .x5) 64).setWidth 48) (words s) x) ∧
      Ptrs (flipRole ρ) s' ∧ s'.gpr .x5 = s.gpr .x5 + s.gpr .x10 ∧
      s'.gpr .x7 = s.gpr .x7 - BitVec.ofNat 64 1 ∧ s'.gpr .x9 = (s.gpr .x7 - BitVec.ofNat 64 1) <<< 60 ∧
      (∀ r, r ≠ .x9 → r ≠ .x5 → r ≠ .x7 → r ≠ .x16 → r ≠ .x17 → s'.gpr r = s.gpr r) ∧
      s'.v zeroReg = 0 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [stateR s] s.mem s'.mem := by
  obtain ⟨s₁, run₁, k₁, x5₁, g₁, m₁, rd₁, wr₁, sp₁, v₁⟩ := keyLoad_ok hkey
  have x4₁ := g₁ .x4 (by decide) (by decide)
  have h₁ := room_congr h x4₁ wr₁
  have p₁ := hp.congr (g₁ _ (by decide) (by decide)) (g₁ _ (by decide) (by decide)) x4₁
  have kr : KeyRegs (s.mem.readW (s.gpr .x5) 64) s₁ := ⟨k₁, by rw [v₁ _ (by decide), hz]⟩
  obtain ⟨s₂, run₂, w₂, k₂, g₂, rd₂, wr₂, sp₂, f₂⟩ := stepsCode_ok ρ (Nat.le_refl 8) h₁ p₁ kr
  obtain ⟨s₃, run₃, r₃, b₃, x7₃, x9₃, g₃, m₃, rd₃, wr₃, sp₃, v₃⟩ := roundEnd_run s₂
  have x4₃ : s₃.gpr .x4 = s₁.gpr .x4 := by rw [g₃ _ (by decide) (by decide) (by decide) (by decide), g₂]
  refine ⟨s₃, ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, fun r h1 h2 h3 h4 h5 => ?_, by rw [v₃, k₂.zero],
    rd₃.trans (rd₂.trans rd₁), wr₃.trans (wr₂.trans wr₁), sp₃.trans (sp₂.trans sp₁), ?_⟩
  · rw [round_eq]; exact runBlock_cat_some (runBlock_cat_some run₁ run₂) run₃
  · have e₃ : words s₃ x = words s₂ x := by simp only [words, m₃, x4₃, g₂]
    rw [e₃, w₂ x hx]
    have e : ∀ y, words s₁ y = words s y := fun y => by
      simp only [words, m₁, x4₁]
    exact steps_congr ρ _ (Nat.le_refl 8) (fun y _ => e y) x hx
  · rw [r₃, g₂, p₁.wr, x4₃, rdOff_flip]
  · rw [b₃, g₂, p₁.rd, x4₃, wrOff_flip]
  · rw [g₃ _ (by decide) (by decide) (by decide) (by decide), g₂, x5₁]
  · rw [x7₃, g₂, g₁ _ (by decide) (by decide)]
  · rw [x9₃, g₂, g₁ _ (by decide) (by decide)]
  · rw [g₃ r h3 h1 h4 h5, g₂, g₁ r h1 h2]
  · rw [m₃]
    rw [show stateR s₁ = stateR s by simp only [stateR, x4₁], m₁] at f₂
    exact f₂

end VG.Proof.TripleDes.AArch64.BitslicedNeon

end

end

/-!
# An AdvSIMD DES pass on the machine

A pass, with `x5` at its first round key, runs sixteen rounds, stepping the
pointer by `x10`, and exchanges the pointers at the halves, rather than the
halves: from one pass to the next the state words are those of the passes
(`passW`) with their halves exchanged or not (`viewB`). `pass_wp`: a pass.
`passes_ok`: the three, and the halves' exchange, do what `tdeaW` does with
the schedule at `x0`, which is readable and apart from the state words.
-/

@[expose] public section

namespace VG.Proof.TripleDes.AArch64.BitslicedNeon

open VG VG.AArch64 VG.AArch64.StraightV VG.AArch64.RegUpd VG.Impl.TripleDes.AArch64.BitsliceNeon
open VG.Impl.TripleDes.Bitslice VG.Spec.TripleDes
open VG.Proof.TripleDes (roundKey componentSchedule_readW)
open VG.Proof.TripleDes.Bitslice (roundW swapW passW roundW_congr swapW_congr rounds rounds_two_mul
  roleAt roleAt_succ flipRole passW_congr tdeaW step steps step_congr steps_congr steps_succ sboxIn sboxOut
  outIdx partner eBit_lt)

/-- The schedule at `x0`: readable, and apart from the state words. -/
structure Sched (s : State) : Prop where
  read : ∀ i < 48, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (8 * i)) 8
  sep : (⟨s.gpr .x0, 384⟩ : Region).Disjoint (stateR s)

theorem Sched.congr {s s' : State} (h : Sched s) (h0 : s'.gpr .x0 = s.gpr .x0)
    (h4 : s'.gpr .x4 = s.gpr .x4) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : Sched s' where
  read i hi := by rw [h0, hrd, hwr]; exact h.read i hi
  sep := by simp only [stateR, h0, h4]; exact h.sep

/-- The index in the schedule of round `r`'s key of component `c`, in direction `d`. -/
def keyIdx (c : Nat) (d : Direction) (r : Nat) : Nat :=
  16 * c + if d = .encrypt then r else 15 - r

/-- The address of round `r`'s key. -/
def keyA (S : Addr) (c : Nat) (d : Direction) (r : Nat) : Addr :=
  S + BitVec.ofNat 64 (8 * keyIdx c d r)

theorem keyIdx_lt {c : Nat} (hc : c < 3) (d : Direction) {r : Nat} (hr : r < 16) :
    keyIdx c d r < 48 := by
  unfold keyIdx; split <;> omega_arith

/-- The step from a round key to the next. -/
def stepOf : Direction → BitVec 64
  | .encrypt => 8
  | .decrypt => 0 - 8

theorem keyA_succ (S : Addr) (c : Nat) (d : Direction) {r : Nat} (hr : r < 15) :
    keyA S c d r + stepOf d = keyA S c d (r + 1) := by
  cases d
  · simp only [stepOf, keyA, keyIdx, ite_true]
    rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl, Offset.add_ofNat_add_ofNat]
    exact congrArg (fun i => S + BitVec.ofNat 64 i) (by omega_arith)
  · simp only [stepOf, keyA, keyIdx, reduceCtorEq, ite_false]
    rw [show (0 - 8 : Addr) = -(BitVec.ofNat 64 8) by decide, ← BitVec.sub_eq_add_neg, Offset.add_ofNat_sub _ (by omega_arith)]
    exact congrArg (fun i => S + BitVec.ofNat 64 i) (by omega_arith)

/-- The other direction. -/
def flipD : Direction → Direction
  | .encrypt => .decrypt
  | .decrypt => .encrypt

theorem stepOf_flip (d : Direction) : 0 - stepOf d = stepOf (flipD d) := by cases d <;> decide

/-- The component of pass `p` of the operation in direction `d`, and its direction. -/
def compAt (d : Direction) (p : Nat) : Nat := if d = .encrypt then p else 2 - p
def dirAt (d : Direction) (p : Nat) : Direction := if p % 2 = 0 then d else flipD d

theorem dirAt_succ (d : Direction) (p : Nat) : flipD (dirAt d p) = dirAt d (p + 1) := by
  unfold dirAt
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> cases d <;> simp [h, Nat.add_mod, flipD]

theorem compAt_lt (d : Direction) {p : Nat} (hp : p < 3) : compAt d p < 3 := by
  unfold compAt; split <;> omega_arith

theorem reflect (S a b : Addr) (h : a + b = BitVec.ofNat 64 376) :
    S + S + BitVec.ofNat 64 376 - (S + a) = S + b := by
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega_arith

/-- The next pass's first key, from where a pass ends. -/
theorem keyA_next (S : Addr) (d : Direction) {p : Nat} (hp : p < 2) :
    S + S + BitVec.ofNat 64 376 - (keyA S (compAt d p) (dirAt d p) 15 + stepOf (dirAt d p)) =
      keyA S (compAt d (p + 1)) (dirAt d (p + 1)) 0 := by
  simp only [keyA, BitVec.add_assoc S]
  refine (congrArg (· - _) (BitVec.add_assoc S S _).symm).trans (reflect S _ _ ?_)
  rcases (by omega_using [hp] : p = 0 ∨ p = 1) with rfl | rfl <;> cases d <;> decide

theorem Sched.key {s : State} (h : Sched s) {c : Nat} (hc : c < 3) (d : Direction) {r : Nat}
    (hr : r < 16) : InRegions (s.rd ++ s.wr) (keyA (s.gpr .x0) c d r) 8 :=
  h.read _ (keyIdx_lt hc d hr)

theorem Sched.keySep {s : State} (h : Sched s) {c : Nat} (hc : c < 3) (d : Direction) {r : Nat}
    (hr : r < 16) : (⟨keyA (s.gpr .x0) c d r, 8⟩ : Region).Disjoint (stateR s) :=
  h.sep.sub_left (Offset.sub_base _ (by have := keyIdx_lt hc d hr; omega_arith))

theorem keyA_roundKey (m : Mem) (S : Addr) {c : Nat} (hc : c < 3) (d : Direction) {r : Nat}
    (hr : r < 16) :
    (m.readW (keyA S c d r) 64).setWidth 48 = roundKey (componentSchedule (scheduleAt m S) c) d r := by
  simp only [roundKey, keyA, keyIdx]
  rw [componentSchedule_readW m S c _ hc (by split <;> omega_arith)]

theorem cnt_sub (m : Nat) (h : 1 ≤ m) : BitVec.ofNat 64 m - 1 = BitVec.ofNat 64 (m - 1) := by
  have e : (1 : BitVec 64) = BitVec.ofNat 64 1 := rfl
  rw [e, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h]

/-! ## The halves, exchanged or not -/

/-- The words with their halves exchanged if `b`. -/
def viewB {w : Nat} (b : Bool) (W : Nat → BitVec w) : Nat → BitVec w :=
  fun x => if b then W (x ^^^ 1) else W x

def roleB (b : Bool) (ρ : Role) : Role := if b then flipRole ρ else ρ

theorem xor1_lt {x : Nat} (hx : x < 64) : x ^^^ 1 < 64 := Nat.xor_lt_two_pow (n := 6) hx (by decide)

theorem xor1_xor1 (x : Nat) : x ^^^ 1 ^^^ 1 = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem partner_xor1 : ∀ x < 64, partner x = some (x ^^^ 1) := by lit_decide

theorem swapW_view {w : Nat} (W : Nat → BitVec w) {x : Nat} (hx : x < 64) : swapW W x = W (x ^^^ 1) := by
  simp only [swapW, partner_xor1 x hx]

theorem outIdx_flip : ∀ ρ : Role, ∀ j < 8, ∀ x < 64, outIdx (flipRole ρ) j x = outIdx ρ j (x ^^^ 1) := by
  intro ρ; cases ρ <;> lit_decide

theorem readWord_flip : ∀ ρ : Role, ∀ q < 32, readWord (flipRole ρ) q = readWord ρ q ^^^ 1 := by
  intro ρ; cases ρ <;> lit_decide

theorem step_flip {w : Nat} (ρ : Role) (k : BitVec 48) {j : Nat} (hj : j < 8) (W : Nat → BitVec w) {x : Nat}
    (hx : x < 64) : step (flipRole ρ) k j (viewB true W) x = viewB true (step ρ k j W) x := by
  simp only [VG.Proof.TripleDes.Bitslice.step, viewB, ite_true, outIdx_flip ρ j hj x hx]
  split
  · rename_i i _
    refine congrArg (W (x ^^^ 1) ^^^ ·) ?_
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have e : sboxIn (flipRole ρ) k j (fun x => W (x ^^^ 1)) b = sboxIn ρ k j W b := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [sboxIn, VG.Bitslice.getLsbD_ofBits, hi, decide_true, Bool.true_and,
        readWord_flip ρ _ (eBit_lt j hj i hi), xor1_xor1]
    have e' : sboxIn (flipRole ρ) k j (viewB true W) b = sboxIn ρ k j W b := e
    simp only [sboxOut, VG.Bitslice.getLsbD_ofBits, hb, decide_true, Bool.true_and]
    rw [← e']
  · rfl

theorem steps_flip {w : Nat} (ρ : Role) (k : BitVec 48) {n : Nat} (hn : n ≤ 8) (W : Nat → BitVec w) :
    ∀ x < 64, steps (flipRole ρ) k n (viewB true W) x = viewB true (steps ρ k n W) x := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    have ih' := ih (by omega_using [hn])
    rw [steps_succ, steps_succ, ← step_flip ρ k (by omega_using [hn]) _ hx]
    exact step_congr _ k (by omega_using [hn]) ih' (ih' x hx)

theorem roundW_view {w : Nat} (b : Bool) (ρ : Role) (k : BitVec 48) (W : Nat → BitVec w) :
    ∀ x < 64, roundW (roleB b ρ) k (viewB b W) x = viewB b (roundW ρ k W) x := by
  cases b
  · intro x _; rfl
  · exact steps_flip ρ k (Nat.le_refl 8) W

theorem view_swap {w : Nat} (b : Bool) (W : Nat → BitVec w) {x : Nat} (hx : x < 64) :
    viewB b W x = viewB (!b) (swapW W) x := by
  cases b
  · simp only [viewB, Bool.false_eq_true, Bool.not_false, ite_true, ite_false, swapW_view W (xor1_lt hx), xor1_xor1]
  · simp only [viewB, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, swapW_view W hx]

theorem viewB_congr {w : Nat} (b : Bool) {W W' : Nat → BitVec w} (h : ∀ x < 64, W x = W' x) :
    ∀ x < 64, viewB b W x = viewB b W' x := by
  intro x hx
  cases b
  · exact h x hx
  · exact h _ (xor1_lt hx)

theorem roleB_flip (b : Bool) (ρ : Role) : flipRole (roleB b ρ) = roleB b (flipRole ρ) := by cases b <;> rfl

theorem roleB_not (b : Bool) : flipRole (roleB b .ba) = roleB (!b) .ba := by cases b <;> rfl

/-! ## The loop of rounds -/

/-- The keys of the pass. -/
abbrev passKeys (s₀ : State) (c : Nat) (d : Direction) : Nat → BitVec 48 :=
  roundKey (componentSchedule (scheduleAt s₀.mem (s₀.gpr .x0)) c) d

/-- The registers the passes write. -/
abbrev passGprs : List Reg := [.x5, .x7, .x9, .x10, .x16, .x17]

theorem passGprs_notin {r : Reg} (h : r ∉ passGprs) :
    r ≠ .x9 ∧ r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x10 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩

/-- What holds throughout the passes. -/
structure Base (s₀ s : State) : Prop where
  room : Room s
  zero : s.v zeroReg = 0
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  gpr : ∀ r, r ∉ passGprs → s.gpr r = s₀.gpr r
  frame : Frame [stateR s₀] s₀.mem s.mem

/-- `r` rounds of a pass are done, of words `V` with their halves exchanged if
`b`, and `t` passes are left after it. -/
structure PInv (b : Bool) (c : Nat) (d : Direction) (s₀ : State) (V : Nat → BitVec 128) (t r : Nat)
    (s : State) : Prop where
  base : Base s₀ s
  words : ∀ x < 64, words s x = viewB b (rounds (passKeys s₀ c d) r V) x
  ptrs : Ptrs (roleB b (roleAt r)) s
  key : s.gpr .x5 = if r < 16 then keyA (s₀.gpr .x0) c d r else keyA (s₀.gpr .x0) c d 15 + stepOf d
  step : s.gpr .x10 = stepOf d
  cnt : s.gpr .x7 = BitVec.ofNat 64 (16 * t + (16 - r))

theorem cnt_zero : ∀ n < 48, (BitVec.ofNat 64 n <<< 60 != 0) = decide (n % 16 ≠ 0) := by decide

theorem round_wp {b : Bool} {c : Nat} (hc : c < 3) {d : Direction} {s₀ : State} (hS : Sched s₀)
    {V : Nat → BitVec 128} {t : Nat} (ht : t < 3) {r : Nat} (hr : r < 16) {s : State} (hs : PInv b c d s₀ V t r s) :
    WP isa (.block round) s fun s' => PInv b c d s₀ V t (r + 1) s' ∧
      isa.eval (.nonzero .x .x9) s' = some (decide (r + 1 ≠ 16)) := by
  have h0 : s.gpr .x0 = s₀.gpr .x0 := hs.base.gpr _ (by decide)
  have h4 : s.gpr .x4 = s₀.gpr .x4 := hs.base.gpr _ (by decide)
  have st : stateR s = stateR s₀ := by simp only [stateR, h4]
  have hk : s.gpr .x5 = keyA (s₀.gpr .x0) c d r := by rw [hs.key, ite_eq_left_of_eq_true _ _ (eq_true hr)]
  obtain ⟨s', run', w', p', k', c', x9', g', z', rd', wr', sp', f'⟩ :=
    round_ok (roleB b (roleAt r)) hs.base.room hs.ptrs hs.base.zero
      (by rw [hk, hs.base.rd, hs.base.wr]; exact hS.key hc d hr)
  have rk : (s.mem.readW (s.gpr .x5) 64).setWidth 48 = passKeys s₀ c d r := by
    have e := hs.base.frame.readW (a := keyA (s₀.gpr .x0) c d r) (w := 64) (r := ⟨keyA (s₀.gpr .x0) c d r, 8⟩)
      (Region.contains_self _ _) (by simpa using hS.keySep hc d hr) (by decide)
    rw [hk, e]; exact keyA_roundKey _ _ hc d hr
  have cv : s.gpr .x7 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (16 * t + (16 - (r + 1))) := by
    rw [hs.cnt, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [hr])]
    exact congrArg _ (by omega_using [hr])
  refine WP.of_runBlock ⟨s', run', ⟨⟨room_congr hs.base.room (g' _ (by decide) (by decide) (by decide) (by decide)
      (by decide)) wr', z', rd'.trans hs.base.rd, wr'.trans hs.base.wr, sp'.trans hs.base.sp, fun q hq => ?_, ?_⟩,
    fun x hx => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨a, b', e, f, g, _⟩ := passGprs_notin hq
    rw [g' q a b' e f g, hs.base.gpr q hq]
  · rw [st] at f'; exact hs.base.frame.trans f'
  · rw [w' x hx, rk]
    simp only [rounds]
    rw [← roundW_view b _ _ _ x hx]
    exact roundW_congr _ _ hs.words x hx
  · rw [roleAt_succ, ← roleB_flip]; exact p'
  · rw [k', hk, hs.step]
    by_cases h : r + 1 < 16
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact keyA_succ _ c d (by omega_using [h])
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), show r = 15 by omega_using [hr, h]]
  · rw [g' _ (by decide) (by decide) (by decide) (by decide) (by decide), hs.step]
  · rw [c', cv]
  · have hn : 16 * t + (16 - (r + 1)) < 48 := by omega_using [ht]
    show some (s'.read .x .x9 != 0) = _
    simp only [State.read, BitVec.setWidth_eq, x9', cv]
    rw [cnt_zero _ hn]
    refine congrArg some (decide_eq_decide.mpr ?_)
    omega_using [hr]

theorem rounds_wp {b : Bool} {c : Nat} (hc : c < 3) {d : Direction} {s₀ : State} (hS : Sched s₀)
    {V : Nat → BitVec 128} {t : Nat} (ht : t < 3) {s : State} (hs : PInv b c d s₀ V t 0 s) :
    WP isa (.loop (.block round) (.nonzero .x .x9)) s (PInv b c d s₀ V t 16) := by
  refine WP.loop (M := isa) (fun m u => ∃ r, r < 16 ∧ m = 16 - r ∧ PInv b c d s₀ V t r u) ?_ 16 s
    ⟨0, by decide, rfl, hs⟩
  intro m u ⟨r, hr, hm, I⟩
  refine WP.mono (round_wp hc hS ht hr I) fun u' ⟨I', e⟩ => ?_
  by_cases h : r + 1 = 16
  · left; exact ⟨by rw [e]; simp [h], h ▸ I'⟩
  · right
    exact ⟨by rw [e]; simp [h], 16 - (r + 1), by omega_using [hr, hm], r + 1, by omega_using [hr, h], rfl, I'⟩

/-! ## The passes -/

/-- The words after `p` passes of the operation in direction `d`. -/
def passesW (K : Schedule) (d : Direction) : Nat → (Nat → BitVec 128) → Nat → BitVec 128
  | 0, W => W
  | p + 1, W => passW (componentSchedule K (compAt d p)) (dirAt d p) (passesW K d p W)

theorem passesW_three (K : Schedule) (d : Direction) (W : Nat → BitVec 128) :
    passesW K d 3 W = tdeaW K d W := by cases d <;> rfl

/-- Whether the halves are exchanged after `p` passes. -/
def odd (p : Nat) : Bool := p % 2 == 1

theorem odd_succ (p : Nat) : odd (p + 1) = !odd p := by
  unfold odd
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h, Nat.add_mod]

/-- `p` passes are done. -/
structure OInv (d : Direction) (s₀ : State) (W : Nat → BitVec 128) (p : Nat) (s : State) : Prop where
  base : Base s₀ s
  words : ∀ x < 64, words s x = viewB (odd p) (passesW (scheduleAt s₀.mem (s₀.gpr .x0)) d p W) x
  ptrs : Ptrs (roleB (odd p) .ba) s
  key : p < 3 → s.gpr .x5 = keyA (s₀.gpr .x0) (compAt d p) (dirAt d p) 0
  step : s.gpr .x10 = stepOf (dirAt d p)
  cnt : s.gpr .x7 = BitVec.ofNat 64 (16 * (3 - p))

theorem passEnd_run (s : State) :
    ∃ s', runBlock isa passEnd s = some s' ∧ s'.gpr readBase = s.gpr writeBase ∧
      s'.gpr writeBase = s.gpr readBase ∧
      s'.gpr .x5 = s.gpr .x0 + s.gpr .x0 + BitVec.ofNat 64 376 - s.gpr .x5 ∧ s'.gpr .x10 = 0 - s.gpr .x10 ∧
      (∀ r, r ≠ .x5 → r ≠ .x9 → r ≠ .x10 → r ≠ .x16 → r ≠ .x17 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.v = s.v := by
  let s₁ := s.write .x .x9 (s.read .x .x16 + BitVec.ofNat _ 0)
  let s₂ := s₁.write .x .x16 (s₁.read .x .x17 + BitVec.ofNat _ 0)
  let s₃ := s₂.write .x .x17 (s₂.read .x .x9 + BitVec.ofNat _ 0)
  let s₄ := s₃.write .x .x9 (s₃.read .x .x0 + s₃.read .x .x0)
  let s₅ := s₄.write .x .x9 (s₄.read .x .x9 + BitVec.ofNat _ 376)
  let s₆ := s₅.write .x .x5 (s₅.read .x .x9 - s₅.read .x .x5)
  let s₇ := s₆.write .x .x9 ((0 : BitVec 16).setWidth 64 <<< (16 * 0))
  let s₈ := s₇.write .x .x10 (s₇.read .x .x9 - s₇.read .x .x10)
  refine ⟨s₈, ?_, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 h5 => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · show runBlock isa [.addImm .x .x9 .x16 0, .addImm .x .x16 .x17 0, .addImm .x .x17 .x9 0,
      .add .x .x9 .x0 .x0, .addImm .x .x9 .x9 376, .sub .x .x5 .x9 .x5, .movz .x .x9 0 0,
      .sub .x .x10 .x9 .x10] s = _
    rw [runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons, exec_addImm_x (by decide),
      runStep_some, runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons, exec_add,
      runStep_some, runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons,
      show exec (.sub .x .x5 .x9 .x5) s₅ = some s₆ from rfl, runStep_some, runBlock_cons,
      show exec (.movz .x .x9 0 0) s₆ = some s₇ from rfl, runStep_some, runBlock_cons,
      show exec (.sub .x .x10 .x9 .x10) s₇ = some s₈ from rfl, runStep_some, runBlock_nil]
  · simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, readBase, writeBase, gpr_write, State.read]
  · simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, readBase, writeBase, gpr_write, State.read]
  · simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, gpr_write, State.read]
  · simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, gpr_write, State.read]
  · simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, gpr_write, h1, h2, h3, h4, h5]

theorem pass_wp {d : Direction} {s₀ : State} (hS : Sched s₀) {W : Nat → BitVec 128} {p : Nat} (hp : p < 3)
    {s : State} (hs : OInv d s₀ W p s) : WP isa pass s (OInv d s₀ W (p + 1)) := by
  let K := scheduleAt s₀.mem (s₀.gpr .x0)
  have I : PInv (odd p) (compAt d p) (dirAt d p) s₀ (passesW K d p W) (2 - p) 0 s :=
    ⟨hs.base, hs.words, hs.ptrs, by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hs.key hp,
      hs.step, by rw [hs.cnt]; exact congrArg _ (by omega_using [hp])⟩
  refine WP.seq (WP.mono (rounds_wp (compAt_lt d hp) hS (by omega_using []) I) fun s₁ J => ?_)
  obtain ⟨s₂, run₂, r₂, b₂, x5₂, x10₂, g₂, m₂, rd₂, wr₂, sp₂, v₂⟩ := passEnd_run s₁
  have x4₂ : s₂.gpr .x4 = s₁.gpr .x4 := g₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have k₁ : s₁.gpr .x5 = keyA (s₀.gpr .x0) (compAt d p) (dirAt d p) 15 + stepOf (dirAt d p) := by
    rw [J.key, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine WP.of_runBlock ⟨s₂, run₂, ⟨room_congr J.base.room x4₂ wr₂, by rw [v₂]; exact J.base.zero,
    rd₂.trans J.base.rd, wr₂.trans J.base.wr, sp₂.trans J.base.sp, fun q hq => ?_, by rw [m₂]; exact J.base.frame⟩,
    fun x hx => ?_, ?_, fun h => ?_, ?_, ?_⟩
  · obtain ⟨a, b, _, f, g, e⟩ := passGprs_notin hq
    rw [g₂ q b a e f g, J.base.gpr q hq]
  · have e : words s₂ x = words s₁ x := by simp only [words, m₂, x4₂]
    rw [e, J.words x hx, view_swap _ _ hx, odd_succ]
    refine viewB_congr _ (fun y _ => ?_) x hx
    show _ = passW _ _ _ y
    rw [passW, ← rounds_two_mul]
  · rw [odd_succ, ← roleB_not]
    have P := J.ptrs
    have e16 : roleAt 16 = .ba := rfl
    rw [e16] at P
    exact ⟨by rw [r₂, P.wr, x4₂, VG.Proof.TripleDes.Bitslice.rdOff_flip],
      by rw [b₂, P.rd, x4₂, VG.Proof.TripleDes.Bitslice.wrOff_flip]⟩
  · rw [x5₂, J.base.gpr _ (by decide), k₁]
    exact keyA_next _ d (by omega_using [h])
  · rw [x10₂, J.step, stepOf_flip, dirAt_succ]
  · rw [g₂ _ (by decide) (by decide) (by decide) (by decide) (by decide), J.cnt]
    exact congrArg _ (by omega_using [hp])

theorem eval_nz7 (s : State) {n : Nat} (hn : n < 64) (h : s.gpr .x7 = BitVec.ofNat 64 n) :
    isa.eval (.nonzero .x .x7) s = some (decide (n ≠ 0)) := by
  show some (s.read .x .x7 != 0) = _
  simp only [State.read, BitVec.setWidth_eq, h]
  exact congrArg some ((by decide : ∀ n < 64, (BitVec.ofNat 64 n != 0) = decide (n ≠ 0)) n hn)

theorem threePasses_wp {d : Direction} {s₀ : State} (hS : Sched s₀) {W : Nat → BitVec 128}
    {s : State} (hs : OInv d s₀ W 0 s) : WP isa (.loop pass (.nonzero .x .x7)) s (OInv d s₀ W 3) := by
  refine WP.loop (M := isa) (fun m u => ∃ p, p < 3 ∧ m = 3 - p ∧ OInv d s₀ W p u) ?_ 3 s
    ⟨0, by decide, rfl, hs⟩
  intro m u ⟨p, hp, hm, I⟩
  refine WP.mono (pass_wp hS hp I) fun u' I' => ?_
  have e := eval_nz7 u' (by omega_using []) I'.cnt
  by_cases h : p + 1 = 3
  · left; exact ⟨by rw [e]; simp [h], h ▸ I'⟩
  · right
    exact ⟨by rw [e]; simp; omega_using [hp, h], 3 - (p + 1), by omega_using [hp, hm], p + 1, by omega_using [hp, h], rfl, I'⟩

theorem vAddr_add (D : Addr) (a k : Nat) : vAddr (vAddr D a) k = vAddr D (a + k) := by
  simp only [vAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]

theorem addX_run (s : State) (r : Reg) {k : Nat} (hk : k < 4096) :
    ∃ s', runBlock isa [.addImm .x r r k] s = some s' ∧ s'.gpr r = s.gpr r + BitVec.ofNat 64 k ∧
      (∀ r', r' ≠ r → s'.gpr r' = s.gpr r') ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.sp = s.sp := by
  refine ⟨s.write .x r (s.read .x r + BitVec.ofNat _ k), by rw [runBlock_cons, exec_addImm_x hk]; rfl,
    ?_, fun r' h => gpr_write_of_ne _ _ _ h, rfl, rfl, rfl, rfl⟩
  simp [gpr_write_self, State.read]

theorem subX_run (s : State) (r : Reg) {k : Nat} (hk : k < 4096) :
    ∃ s', runBlock isa [.subImm .x r r k] s = some s' ∧ s'.gpr r = s.gpr r - BitVec.ofNat 64 k ∧
      (∀ r', r' ≠ r → s'.gpr r' = s.gpr r') ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.sp = s.sp := by
  refine ⟨s.write .x r (s.read .x r - BitVec.ofNat _ k), by rw [runBlock_cons, exec_subImm_x hk]; rfl,
    ?_, fun r' h => gpr_write_of_ne _ _ _ h, rfl, rfl, rfl, rfl⟩
  simp [gpr_write_self, State.read]

/-! ## The exchange of the halves -/

/-- `m` pairs of words are exchanged. -/
structure SInv (s₀ : State) (m : Nat) (s : State) : Prop where
  ptr : s.gpr readBase = vAddr (s₀.gpr .x4) (2 * m)
  cnt : s.gpr .x9 = BitVec.ofNat 64 (32 - m)
  words : ∀ x < 64, words s x = if x < 2 * m then words s₀ (x ^^^ 1) else words s₀ x
  gpr : ∀ r, r ≠ .x9 → r ≠ .x16 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [stateR s₀] s₀.mem s.mem

theorem swapPair_eq : swapPair = swapMem ++ ([.addImm .x readBase readBase 32, .subImm .x .x9 .x9 1] : List Instr) := rfl

theorem swapPair_ok {s₀ : State} (h : Room s₀) {m : Nat} (hm : m < 32) {s : State} (I : SInv s₀ m s) :
    ∃ s', runBlock isa swapPair s = some s' ∧ SInv s₀ (m + 1) s' := by
  have x4 : s.gpr .x4 = s₀.gpr .x4 := I.gpr _ (by decide) (by decide)
  have hok : Ok ⟨readBase, 2⟩ s := ⟨fun k hk => by
      have hk' : k < 2 := hk
      show InRegions s.wr (vAddr (s.gpr readBase) k) 16
      rw [I.ptr, vAddr_add, I.wr]
      exact h.slotIn (2 * m + k) (by show 2 * m + k < 64; omega_using [hm, hk']), by decide⟩
  obtain ⟨s₁, run₁, w0, w1, g₁, rd₁, wr₁, sp₁, f₁⟩ := swapMem_ok hok
  obtain ⟨s₂, run₂, p₂, g₂, m₂, rd₂, wr₂, sp₂⟩ := addX_run s₁ readBase (k := 32) (by decide)
  obtain ⟨s₃, run₃, c₃, g₃, m₃, rd₃, wr₃, sp₃⟩ := subX_run s₂ .x9 (k := 1) (by decide)
  have gE : ∀ r, r ≠ .x9 → r ≠ .x16 → s₃.gpr r = s.gpr r := fun r a b => by rw [g₃ r a, g₂ r b, g₁]
  have memE : s₃.mem = s₁.mem := m₃.trans m₂
  have wd : ∀ k, wordsB readBase s k = words s (2 * m + k) := fun k => by
    simp only [wordsB, words, I.ptr, vAddr_add, x4]
  have wd₁ : ∀ k, wordsB readBase s₁ k = words s₁ (2 * m + k) := fun k => by
    simp only [wordsB, words, g₁, I.ptr, vAddr_add, x4]
  have wE : ∀ x, words s₃ x = words s₁ x := fun x => by
    simp only [words, memE, gE .x4 (by decide) (by decide), g₁]
  have xo : ∀ m < 32, (2 * m) ^^^ 1 = 2 * m + 1 ∧ (2 * m + 1) ^^^ 1 = 2 * m := by decide
  refine ⟨s₃, ?_, ⟨?_, ?_, fun x hx => ?_, fun r a b => (gE r a b).trans (I.gpr r a b),
    rd₃.trans (rd₂.trans (rd₁.trans I.rd)), wr₃.trans (wr₂.trans (wr₁.trans I.wr)),
    sp₃.trans (sp₂.trans (sp₁.trans I.sp)), ?_⟩⟩
  · rw [swapPair_eq]
    exact runBlock_cat_some run₁ (runBlock_cat_some (b := [.subImm .x .x9 .x9 1]) run₂ run₃)
  · rw [g₃ _ (by decide), p₂, g₁, I.ptr]
    simp only [vAddr]
    rw [Offset.add_ofNat_add_ofNat]
    exact congrArg _ (congrArg _ (by omega_using []))
  · rw [c₃, g₂ _ (by decide), g₁, I.cnt, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [hm])]
    exact congrArg _ (by omega_using [hm])
  · rw [wE]
    by_cases e0 : x = 2 * m
    · subst e0
      have := w0
      rw [wd₁, wd, Nat.add_zero] at this
      rw [this, I.words _ (by omega_using [hm]), ite_eq_right_of_eq_false _ _ (eq_false (by omega_using [])),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega_using [])), (xo m hm).1]
    · by_cases e1 : x = 2 * m + 1
      · subst e1
        have := w1
        rw [wd₁, wd] at this
        rw [this, I.words _ (by omega_using [hm]), ite_eq_right_of_eq_false _ _ (eq_false (by omega_using [])),
          ite_eq_left_of_eq_true _ _ (eq_true (by omega_using [])), (xo m hm).2, Nat.add_zero]
      · have e : words s₁ x = words s x := by
          simp only [words, g₁]
          rw [f₁.readW (r := ⟨vAddr (s.gpr .x4) x, 16⟩) (Region.contains_self _ _) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            rw [I.ptr, x4]
            exact Offset.disjoint _ (by omega_using [e0, e1]) (by omega_using [hx]) (by omega_using [hm])) (by decide)]
        rw [e, I.words x hx]
        by_cases hlt : x < 2 * m
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ite_eq_left_of_eq_true _ _ (eq_true (by omega_using [hlt]))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega_using [hlt, e0, e1]))]
  · rw [memE]
    refine I.frame.trans (f₁.sub fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    refine ⟨stateR s₀, List.mem_singleton_self _, ?_⟩
    rw [I.ptr]
    exact Offset.sub_base _ (by omega_using [hm])

theorem swapHalves_wp {s : State} (h : Room s) :
    WP isa swapHalves s fun s' => (∀ x < 64, words s' x = words s (x ^^^ 1)) ∧
      (∀ r, r ≠ .x9 → r ≠ .x16 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [stateR s] s.mem s'.mem := by
  let s₁ := s.write .x .x16 (s.read .x .x4 + BitVec.ofNat _ 0)
  let s₂ := s₁.write .x .x9 ((32 : BitVec 16).setWidth 64 <<< (16 * 0))
  refine WP.seq (WP.of_runBlock ⟨s₂, by
    show runBlock isa [.addImm .x .x16 .x4 0, .movz .x .x9 32 0] s = _
    rw [runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons,
      show exec (.movz .x .x9 32 0) s₁ = some s₂ from rfl, runStep_some, runBlock_nil], ?_⟩)
  have g₂ : ∀ r, r ≠ .x9 → r ≠ .x16 → s₂.gpr r = s.gpr r := fun r a b => by
    simp [s₂, s₁, gpr_write, a, b]
  have I : SInv s 0 s₂ := ⟨by simp [s₂, s₁, readBase, gpr_write, State.read, vAddr], by simp [s₂, gpr_write],
    fun x _ => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega_using []))]
      simp only [words, g₂ .x4 (by decide) (by decide)]; rfl,
    g₂, rfl, rfl, rfl, Frame.refl _ _⟩
  refine WP.mono (WP.loop (M := isa) (Q := SInv s 32) (fun n u => ∃ m, m < 32 ∧ n = 32 - m ∧ SInv s m u) ?_ 32 s₂
    ⟨0, by decide, rfl, I⟩) fun u J => ⟨fun x hx => ?_, J.gpr, J.rd, J.wr, J.sp, J.frame⟩
  · intro n u ⟨m, hm, hn, I⟩
    obtain ⟨u', run, I'⟩ := swapPair_ok h hm I
    refine WP.of_runBlock ⟨u', run, ?_⟩
    have e : isa.eval (.nonzero .x .x9) u' = some (decide (32 - (m + 1) ≠ 0)) := by
      show some (u'.read .x .x9 != 0) = _
      simp only [State.read, BitVec.setWidth_eq, I'.cnt]
      exact congrArg some ((by decide : ∀ n < 32, (BitVec.ofNat 64 n != 0) = decide (n ≠ 0)) _ (by omega_using []))
    by_cases hl : m + 1 = 32
    · left; exact ⟨by rw [e]; simp [hl], hl ▸ I'⟩
    · right
      exact ⟨by rw [e]; simp; omega_using [hm, hl], 32 - (m + 1), by omega_using [hm, hn], m + 1, by omega_using [hm, hl], rfl, I'⟩
  · rw [J.words x hx, ite_eq_left_of_eq_true _ _ (eq_true hx)]

end VG.Proof.TripleDes.AArch64.BitslicedNeon

end

end

/-! ### `TripleDes.AArch64.Bitsliced.Bytes`, which only this module used -/

section

/-!
# Blocks as little-endian words

A block's little-endian word holds bit `i` of the block (big-endian, as
`decodeBlock` reads it) at bit `i ^^^ 56`: the byte order is reversed.
-/

@[expose] public section

namespace VG.Proof.TripleDes.AArch64.BitslicedNeon

open VG VG.AArch64 VG.Spec.TripleDes

theorem xor56_eq : ∀ p < 64, p ^^^ 56 = 8 * (7 - p / 8) + p % 8 := by decide

theorem xor56_lt {p : Nat} (hp : p < 64) : p ^^^ 56 < 64 := Nat.xor_lt_two_pow (n := 6) hp (by decide)

theorem xor56_xor56 (a : Nat) : a ^^^ 56 ^^^ 56 = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem getLsbD_rev64' (x : BitVec 64) {p : Nat} (hp : p < 64) :
    (rev64 x).getLsbD p = x.getLsbD (p ^^^ 56) := by
  rw [getLsbD_rev64 _ hp, xor56_eq p hp]

/-- The little-endian word of a block, bit by bit. -/
theorem readW_bit (m : Mem) (p : Addr) {j : Nat} (hj : j < 64) :
    (m.readW p 64).getLsbD j = (decodeBlock (blockAt m p)).getLsbD (j ^^^ 56) := by
  rw [VG.Proof.TripleDes.AArch64.decodeBlock_readW, getLsbD_rev64' _ (xor56_lt hj), xor56_xor56]

/-- A word whose bits are those of `x` at `j ^^^ 56` is the little-endian word of
the block `encodeBlock x`. -/
theorem blockAt_of_readW (m : Mem) (p : Addr) (x : BitVec 64)
    (h : ∀ j < 64, (m.readW p 64).getLsbD j = x.getLsbD (j ^^^ 56)) :
    blockAt m p = encodeBlock x := by
  have hw : m.readW p 64 = rev64 x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [h j hj, getLsbD_rev64' _ hj]
  apply Vector.ext
  intro i hi
  simp only [blockAt, encodeBlock, Vector.getElem_ofFn]
  rw [← Mem.extractLsb'_read m p (n := 8) hi]
  have e : (m.read p 8) = m.readW p 64 := by simp only [Mem.readW]; rfl
  rw [e, hw]
  exact VG.Proof.TripleDes.AArch64.rev64_byte x i hi

end VG.Proof.TripleDes.AArch64.BitslicedNeon

end

end

/-! ### `TripleDes.AArch64.Bitsliced.Transpose`, which only this module used -/

section

/-!
# The transposition of the AdvSIMD state

The 64 state words are the 16-byte slots at `x4`. The transposition runs
two stages of eight groups each, in loops: a group moves and XORs bits
within the doubleword lanes of eight words, masked with constants, so the
lane domain evaluates one group once, on words of atoms (bit `t` of word
`i` is atom `64 i + t`), for any base (`bodyA_check`, `bodyB_check`). The
first stage's group at word `i` exchanges the high three bits of the word
index and the bit index of the words `i + 8 k` (`stA`); the second's group
at word `8 g` exchanges the low three bits of those of the words `8 g + k`
(`stB`). Together they transpose the 64 doublewords of every lane
(`stB_stA`, `transpose_ok`).
-/

@[expose] public section

namespace VG.Proof.TripleDes.AArch64.BitslicedNeon

open VG VG.AArch64 VG.AArch64.StraightV VG.AArch64.RegUpd VG.Bitslice VG.Impl.TripleDes.AArch64.BitsliceNeon
open VG.Proof.TripleDes.Bitslice (transposeW)

/-- Doubleword lane `q` of the 16-byte words at `D`. -/
def laneAt (m : Mem) (D : Addr) (q j : Nat) : BitVec 64 := vdword (m.readW (vAddr D j) 128) q

/-! ## The stages, on the lanes -/

/-- The first stage: bit `p` of word `j` is bit `(p mod 8) + 8 (j / 8)` of
word `(j mod 8) + 8 (p / 8)`. -/
def stA (W : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  ofBits 64 fun p => (W (j % 8 + 8 * ((p >>> 3) &&& 7))).getLsbD ((p &&& 7) ||| ((j / 8) <<< 3))

/-- The second stage: bit `p` of word `j` is bit `8 (p / 8) + (j mod 8)` of
word `8 (j / 8) + (p mod 8)`. -/
def stB (W : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  ofBits 64 fun p => (W (8 * (j / 8) + (p &&& 7))).getLsbD ((p &&& 56) ||| (j % 8))

theorem stB_stA_idx : ∀ j < 64, ∀ p < 64,
    (8 * (j / 8) + (p &&& 7)) % 8 + 8 * ((((p &&& 56) ||| (j % 8)) >>> 3) &&& 7) = p ∧
    ((((p &&& 56) ||| (j % 8)) &&& 7) ||| (((8 * (j / 8) + (p &&& 7)) / 8) <<< 3)) = j ∧
    ((p &&& 56) ||| (j % 8)) < 64 :=
  VG.Proof.TripleDes.Bitslice.stB_stA_idx

/-- The two stages transpose. -/
theorem stB_stA (W : Nat → BitVec 64) {j : Nat} (hj : j < 64) : stB (stA W) j = transposeW W j := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  obtain ⟨e₁, e₂, e₃⟩ := stB_stA_idx j hj p hp
  simp only [stB, stA, transposeW, getLsbD_ofBits, hp, e₃, decide_true, Bool.true_and, e₁, e₂]

/-! ## One group, by evaluation -/

/-- The slots below `n`, each a word of atoms. -/
def envIn (n : Nat) : Env (Nat × Nat) :=
  { reg := fun _ => none, slot := fun k => if k < n then some (inWord k) else none }

/-- Bit `p` of slot `j` is atom `g j p`. -/
def postOut (n : Nat) (g : Nat → Nat → Nat) (e : Env (Nat × Nat)) : Bool :=
  (List.range n).all fun j => e.slot j == some (outWord fun p => [g j p])

/-- Code checked to move bit `g j p mod 64` of slot `g j p / 64` to bit `p` of
slot `j`, for the `n` slots at `x4`. -/
theorem group_run {n K : Nat} {is : List Instr} {g : Nat → Nat → Nat} {s : State}
    (hn : 64 * n ≤ 2 ^ K) (hg : ∀ j < n, ∀ p < 64, g j p < 64 * n)
    (hchk : check (lanes 64 K) ⟨.x4, n⟩ is (envIn n) (postOut n g) = true)
    (hok : Ok ⟨.x4, n⟩ s) :
    ∃ s', runBlock isa is s = some s' ∧
      (∀ q < 2, ∀ j < n, ∀ p < 64, (laneAt s'.mem (s.gpr .x4) q j).getLsbD p =
        (laneAt s.mem (s.gpr .x4) q (g j p / 64)).getLsbD (g j p % 64)) ∧
      (∀ r, (is.all fun i => !clobbers i r) = true → s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ Frame [⟨s.gpr .x4, 16 * n⟩] s.mem s'.mem := by
  obtain ⟨e', he, hpost⟩ := of_check _ _ hchk
  have hrel : Rel (fun q => LaneRel K (assign (laneW s q) (2 ^ K))) ⟨.x4, n⟩ (envIn n) s := by
    refine ⟨(fun r a h => by cases h), (fun j a hj hsl q hq => ?_), (fun _ _ h => by cases h)⟩
    have hj' : j < n := hj
    simp only [envIn, hj', ↓reduceIte, Option.some.injEq] at hsl
    subst hsl
    exact inWord_rel (laneW s q) (by omega_arith)
  obtain ⟨s', hs', p⟩ := run (fun _ _ => lanes_sound) hok hrel he
  refine ⟨s', hs', fun q hq j hj b hb => ?_, fun r hr => p.gpr r (by simp [hr]), p.rd, p.wr, p.sp, p.frame⟩
  have hpj := List.all_eq_true.mp hpost j (List.mem_range.mpr hj)
  have hs := p.rel.slot j _ hj (beq_iff_eq.mp hpj) q hq
  have bits := outWord_rel (fun p hp a ha => by
    simp only [List.mem_singleton] at ha; subst ha; have := hg j hj p hp; omega_arith) hs
  have hb' : s'.gpr .x4 = s.gpr .x4 := p.base
  have hsj : laneAt s'.mem (s.gpr .x4) q j =
      vdword (s'.mem.readW (vAddr (s'.gpr (⟨.x4, n⟩ : Cfg).base) j) 128) q := by
    show _ = vdword (s'.mem.readW (vAddr (s'.gpr .x4) j) 128) q
    rw [hb']; rfl
  rw [hsj, bits b hb]
  simp only [xorBits_cons, xorBits_nil, Bool.xor_false]
  rfl

/-- A group of the first stage: the words `8 k` from `x4` of the 57 words. -/
def bodyA : List Instr := masks 8 ++ group (fun k => 8 * k) 8

/-- A group of the second stage: the eight words from `x4`. -/
def bodyB : List Instr := masks 1 ++ group (fun k => k) 1

def gA (j p : Nat) : Nat :=
  if j % 8 = 0 then 64 * (8 * ((p >>> 3) &&& 7)) + ((p &&& 7) ||| ((j / 8) <<< 3)) else 64 * j + p

def gB (j p : Nat) : Nat := 64 * (p &&& 7) + ((p &&& 56) ||| j)

theorem bodyA_check : check (lanes 64 12) ⟨.x4, 57⟩ bodyA (envIn 57) (postOut 57 gA) = true := by
  decide +kernel

theorem bodyB_check : check (lanes 64 9) ⟨.x4, 8⟩ bodyB (envIn 8) (postOut 8 gB) = true := by
  decide +kernel

theorem gA_lt : ∀ j < 57, ∀ p < 64, gA j p < 64 * 57 := by
  intro j hj p hp
  unfold gA
  split
  · have h1 : (p >>> 3) &&& 7 ≤ 7 := Nat.and_le_right
    have h2 : ((p &&& 7) ||| ((j / 8) <<< 3)) < 2 ^ 6 :=
      Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by rw [Nat.shiftLeft_eq]; omega_arith)
    omega_arith
  · omega_arith

theorem gB_lt : ∀ j < 8, ∀ p < 64, gB j p < 64 * 8 := by decide +kernel

theorem bodyA_nogpr : bodyA.all (fun op => (dsts op).all (· == .x10)) = true := by
  decide +kernel

theorem bodyB_nogpr : bodyB.all (fun op => (dsts op).all (· == .x10)) = true := by
  decide +kernel

theorem keeps_of_nogpr {is : List Instr} (h : is.all (fun op => (dsts op).all (· == .x10)) = true)
    {r : Reg} (hr : r ≠ .x10) : (is.all fun i => !clobbers i r) = true := by
  rw [List.all_eq_true] at h ⊢
  intro op hop
  simpa using clobbers_eq_false_of_all (h op hop) (by simpa using hr)

/-! ## Where a group is, in the state -/

/-- The slots of a group, within the state's. -/
theorem ok_window {s₀ s : State} {D : Addr} (h₀ : Ok stateCfg s₀) (hD : s₀.gpr .x4 = D) {a n : Nat}
    (ha : a + n ≤ 64) (hb : s.gpr .x4 = vAddr D a) (hw : s.wr = s₀.wr) : Ok ⟨.x4, n⟩ s where
  slotIn k hk := by
    have hk' : k < n := hk
    show InRegions s.wr (vAddr (s.gpr .x4) k) 16
    rw [hb, vAddr_add, hw, ← hD]
    exact h₀.slotIn (a + k) (by show a + k < 64; omega_arith)
  slots := by show 16 * n < 2 ^ 64; omega_arith

/-- A word outside a group's slots is unchanged. -/
theorem lane_out {m m' : Mem} {D : Addr} {a n : Nat} (ha : a + n ≤ 64)
    (hf : Frame [⟨vAddr D a, 16 * n⟩] m m') {j : Nat} (hj : j < 64) (hout : j < a ∨ a + n ≤ j) (q : Nat) :
    laneAt m' D q j = laneAt m D q j := by
  simp only [laneAt]
  rw [hf.readW (r := ⟨vAddr D j, 16⟩) (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint D (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)]

/-- A word in a group's slots, from the group's view. -/
theorem lane_in (m : Mem) (D : Addr) (a q j : Nat) : laneAt m (vAddr D a) q j = laneAt m D q (a + j) := by
  simp only [laneAt, vAddr_add]

/-! ## The register steps -/

theorem movz8_run (s : State) (r : Reg) :
    ∃ s', runBlock isa [.movz .x r 8 0] s = some s' ∧ s'.gpr r = BitVec.ofNat 64 8 ∧
      (∀ r', r' ≠ r → s'.gpr r' = s.gpr r') ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.sp = s.sp := by
  refine ⟨s.write .x r (BitVec.ofNat 64 8), by rw [runBlock_cons]; rfl,
    by rw [gpr_write_self]; rfl, fun r' h => gpr_write_of_ne _ _ _ h, rfl, rfl, rfl, rfl⟩

theorem cnt8_sub (n : Nat) (h₁ : 1 ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) :=
  BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h₁

theorem cnt8_zero : ∀ n < 8, (BitVec.ofNat 64 n != 0) = !decide (n = 0) := by decide

/-! ## The stages -/

/-- What every step of a stage keeps, from `s₀`, with the state words at `D`. -/
structure Keep (s₀ s : State) : Prop where
  gpr : ∀ r, r ≠ .x10 → r ≠ .x4 → r ≠ .x9 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [stateR s₀] s₀.mem s.mem

/-- A group's slots are in the state words. -/
theorem frame_state {s₀ : State} {m m' : Mem} {a n : Nat} (ha : a + n ≤ 64)
    (hf : Frame [⟨vAddr (s₀.gpr .x4) a, 16 * n⟩] m m') : Frame [stateR s₀] m m' :=
  hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega_arith)⟩

/-- A group's code, then `x4` past it and the count down: what each keeps. -/
theorem group_step {s : State} {body : List Instr} {step : Nat} (hst : step < 4096) {Q : State → Prop}
    {s₁ : State} (run₁ : runBlock isa body s = some s₁) (hk₁ : ∀ r, r ≠ .x10 → s₁.gpr r = s.gpr r)
    (hsp₁ : s₁.sp = s.sp)
    (hQ : ∀ s₃ : State, s₃.mem = s₁.mem → s₃.rd = s₁.rd → s₃.wr = s₁.wr → s₃.sp = s.sp →
      s₃.gpr .x4 = s.gpr .x4 + BitVec.ofNat 64 step → s₃.gpr .x9 = s.gpr .x9 - BitVec.ofNat 64 1 →
      (∀ r, r ≠ .x10 → r ≠ .x4 → r ≠ .x9 → s₃.gpr r = s.gpr r) → Q s₃) :
    WP isa (.block (body ++ ([.addImm .x .x4 .x4 step, .subImm .x .x9 .x9 1] : List Instr))) s Q := by
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  rw [show ([.addImm .x .x4 .x4 step, .subImm .x .x9 .x9 1] : List Instr) =
    [.addImm .x .x4 .x4 step] ++ [.subImm .x .x9 .x9 1] from rfl, WP.block_append_iff]
  obtain ⟨s₂, run₂, si₂, g₂, m₂, rd₂, wr₂, sp₂⟩ := addX_run s₁ .x4 hst
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  obtain ⟨s₃, run₃, c₃, g₃, m₃, rd₃, wr₃, sp₃⟩ := subX_run s₂ .x9 (k := 1) (by decide)
  refine WP.of_runBlock ⟨s₃, run₃, hQ s₃ (m₃.trans m₂) (rd₃.trans rd₂) (wr₃.trans wr₂)
    (sp₃.trans (sp₂.trans hsp₁)) ?_ ?_ ?_⟩
  · rw [g₃ _ (by decide), si₂, hk₁ _ (by decide)]
  · rw [c₃, g₂ _ (by decide), hk₁ _ (by decide)]
  · intro r a b c; rw [g₃ r c, g₂ r b, hk₁ r a]

theorem vAddr_succ (D : Addr) (i : Nat) (k : Nat) :
    vAddr D i + BitVec.ofNat 64 (16 * k) = vAddr D (i + k) := by
  simp only [vAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]

/-- After the groups below `8 - n` of the first stage. -/
structure InvA (s₀ : State) (n : Nat) (s : State) : Prop where
  keep : Keep s₀ s
  pos : 1 ≤ n
  le : n ≤ 8
  x4 : s.gpr .x4 = vAddr (s₀.gpr .x4) (8 - n)
  x9 : s.gpr .x9 = BitVec.ofNat 64 n
  lanes : ∀ q < 2, ∀ j < 64, laneAt s.mem (s₀.gpr .x4) q j =
    if j % 8 < 8 - n then stA (laneW s₀ q) j else laneW s₀ q j

/-- The first stage, done. -/
structure DoneA (s₀ : State) (s : State) : Prop where
  keep : Keep s₀ s
  x4 : s.gpr .x4 = vAddr (s₀.gpr .x4) 8
  lanes : ∀ q < 2, ∀ j < 64, laneAt s.mem (s₀.gpr .x4) q j = stA (laneW s₀ q) j

theorem gA_idx : ∀ k < 8, ∀ p < 64, ((p &&& 7) ||| (k <<< 3)) < 64 ∧ ((p >>> 3) &&& 7) < 8 := by
  decide +kernel

theorem gB_idx : ∀ k < 8, ∀ p < 64, ((p &&& 56) ||| k) < 64 ∧ (p &&& 7) < 8 := by
  decide +kernel

theorem eval_nz (s : State) : isa.eval (.nonzero .x .x9) s = some (s.gpr .x9 != 0) := by
  show some (s.read .x .x9 != 0) = _
  simp [State.read]

theorem stageA_step {s₀ : State} (h₀ : Ok stateCfg s₀) {n : Nat} {s : State} (hs : InvA s₀ n s) :
    WP isa (.block (stageBody (fun k => 8 * k) 8 16)) s fun s' =>
      (isa.eval (.nonzero .x .x9) s' = some false ∧ DoneA s₀ s') ∨
      (isa.eval (.nonzero .x .x9) s' = some true ∧ ∃ m < n, InvA s₀ m s') := by
  let D := s₀.gpr .x4
  have hn₁ := hs.pos
  have hn₂ := hs.le
  have hok := ok_window (a := 8 - n) (n := 57) h₀ rfl (by omega_arith) hs.x4 hs.keep.wr
  obtain ⟨s₁, run₁, l₁, k₁, rd₁, wr₁, sp₁, f₁⟩ := group_run (by decide) gA_lt bodyA_check hok
  rw [show stageBody (fun k => 8 * k) 8 16 =
    bodyA ++ ([.addImm .x .x4 .x4 16, .subImm .x .x9 .x9 1] : List Instr) by
      simp only [stageBody, bodyA, List.append_assoc]]
  refine group_step (by decide) run₁ (fun r hr => k₁ r (keeps_of_nogpr bodyA_nogpr hr)) sp₁
    fun s₃ m₃ rd₃ wr₃ sp₃ si₃ c₃ g₃ => ?_
  rw [hs.x4] at f₁ l₁
  -- the lanes after this group
  have lanes₃ : ∀ q < 2, ∀ j < 64, laneAt s₃.mem D q j =
      if j % 8 < 8 - n + 1 then stA (laneW s₀ q) j else laneW s₀ q j := by
    intro q hq j hj
    rw [m₃]
    by_cases hw : 8 - n ≤ j ∧ j < 8 - n + 57
    · obtain ⟨j', rfl⟩ : ∃ j', j = 8 - n + j' := ⟨j - (8 - n), by omega_arith⟩
      have hj' : j' < 57 := by omega_arith
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      rw [← lane_in, l₁ q hq j' hj' p hp, lane_in]
      by_cases h8 : j' % 8 = 0
      · obtain ⟨e₁, e₂⟩ := gA_idx (j' / 8) (by omega_arith) p hp
        have eg : gA j' p = 64 * (8 * ((p >>> 3) &&& 7)) + ((p &&& 7) ||| ((j' / 8) <<< 3)) := by
          simp only [gA, h8, ↓reduceIte]
        rw [eg, show (64 * (8 * ((p >>> 3) &&& 7)) + ((p &&& 7) ||| ((j' / 8) <<< 3))) / 64 =
            8 * ((p >>> 3) &&& 7) by omega_arith,
          show (64 * (8 * ((p >>> 3) &&& 7)) + ((p &&& 7) ||| ((j' / 8) <<< 3))) % 64 =
            ((p &&& 7) ||| ((j' / 8) <<< 3)) by omega_arith,
          hs.lanes q hq _ (by omega_arith)]
        have c₁ : ¬ (8 - n + 8 * ((p >>> 3) &&& 7)) % 8 < 8 - n := by omega_arith
        have c₂ : (8 - n + j') % 8 < 8 - n + 1 := by omega_arith
        simp only [c₁, c₂, ↓reduceIte, stA, getLsbD_ofBits, hp, decide_true, Bool.true_and]
        rw [show (8 - n + j') % 8 = 8 - n by omega_arith, show (8 - n + j') / 8 = j' / 8 by omega_arith]
      · have eg : gA j' p = 64 * j' + p := by simp only [gA, h8, ↓reduceIte]
        rw [eg, show (64 * j' + p) / 64 = j' by omega_arith, show (64 * j' + p) % 64 = p by omega_arith,
          hs.lanes q hq _ hj]
        have : ((8 - n + j') % 8 < 8 - n) = ((8 - n + j') % 8 < 8 - n + 1) := by
          apply propext; constructor <;> intro h <;> omega_arith
        simp only [this]
    · rw [lane_out (by omega_arith) f₁ hj (by omega_arith) q, hs.lanes q hq j hj]
      have : (j % 8 < 8 - n) = (j % 8 < 8 - n + 1) := by
        apply propext; constructor <;> intro h <;> omega_arith
      simp only [this]
  have keep₃ : Keep s₀ s₃ :=
    ⟨fun r a b c => (g₃ r a b c).trans (hs.keep.gpr r a b c), rd₃.trans (rd₁.trans hs.keep.rd),
      wr₃.trans (wr₁.trans hs.keep.wr), sp₃.trans hs.keep.sp, hs.keep.frame.trans (m₃ ▸ frame_state (by omega_arith) f₁)⟩
  have rsi₃ : s₃.gpr .x4 = vAddr D (8 - n + 1) := by
    rw [si₃, hs.x4, show BitVec.ofNat 64 16 = BitVec.ofNat 64 (16 * 1) from rfl]
    exact vAddr_succ D (8 - n) 1
  have cnt : s.gpr .x9 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by rw [hs.x9]; exact cnt8_sub n hn₁
  rw [eval_nz, c₃, cnt, cnt8_zero (n - 1) (by omega_arith)]
  by_cases h1 : n = 1
  · subst h1
    left
    refine ⟨rfl, keep₃, rsi₃, fun q hq j hj => ?_⟩
    have c : j % 8 < 8 - 1 + 1 := by omega_arith
    rw [lanes₃ q hq j hj]; simp only [c, ↓reduceIte]
  · right
    refine ⟨by simp; omega_arith, n - 1, by omega_arith, keep₃, by omega_arith, by omega_arith,
      by rw [rsi₃]; congr 1; omega_arith, by rw [c₃, cnt], fun q hq j hj => ?_⟩
    rw [lanes₃ q hq j hj, show 8 - (n - 1) = 8 - n + 1 by omega_arith]

/-- Before the second stage: the first done, `x4` back at the state words. -/
structure PreB (s₀ : State) (s : State) : Prop where
  keep : Keep s₀ s
  x4 : s.gpr .x4 = s₀.gpr .x4
  lanes : ∀ q < 2, ∀ j < 64, laneAt s.mem (s₀.gpr .x4) q j = stA (laneW s₀ q) j

/-- After the groups below `8 - n` of the second stage. -/
structure InvB (s₀ : State) (n : Nat) (s : State) : Prop where
  keep : Keep s₀ s
  pos : 1 ≤ n
  le : n ≤ 8
  x4 : s.gpr .x4 = vAddr (s₀.gpr .x4) (8 * (8 - n))
  x9 : s.gpr .x9 = BitVec.ofNat 64 n
  lanes : ∀ q < 2, ∀ j < 64, laneAt s.mem (s₀.gpr .x4) q j =
    if j / 8 < 8 - n then stB (stA (laneW s₀ q)) j else stA (laneW s₀ q) j

/-- The second stage, done. -/
structure DoneB (s₀ : State) (s : State) : Prop where
  keep : Keep s₀ s
  x4 : s.gpr .x4 = vAddr (s₀.gpr .x4) 64
  lanes : ∀ q < 2, ∀ j < 64, laneAt s.mem (s₀.gpr .x4) q j = stB (stA (laneW s₀ q)) j

theorem stageB_step {s₀ : State} (h₀ : Ok stateCfg s₀) {n : Nat} {s : State} (hs : InvB s₀ n s) :
    WP isa (.block (stageBody (fun k => k) 1 128)) s fun s' =>
      (isa.eval (.nonzero .x .x9) s' = some false ∧ DoneB s₀ s') ∨
      (isa.eval (.nonzero .x .x9) s' = some true ∧ ∃ m < n, InvB s₀ m s') := by
  let D := s₀.gpr .x4
  have hn₁ := hs.pos
  have hn₂ := hs.le
  have hok := ok_window (a := 8 * (8 - n)) (n := 8) h₀ rfl (by omega_arith) hs.x4 hs.keep.wr
  obtain ⟨s₁, run₁, l₁, k₁, rd₁, wr₁, sp₁, f₁⟩ := group_run (by decide) gB_lt bodyB_check hok
  rw [show stageBody (fun k => k) 1 128 =
    bodyB ++ ([.addImm .x .x4 .x4 128, .subImm .x .x9 .x9 1] : List Instr) by
      simp only [stageBody, bodyB, List.append_assoc]]
  refine group_step (by decide) run₁ (fun r hr => k₁ r (keeps_of_nogpr bodyB_nogpr hr)) sp₁
    fun s₃ m₃ rd₃ wr₃ sp₃ si₃ c₃ g₃ => ?_
  rw [hs.x4] at f₁ l₁
  have lanes₃ : ∀ q < 2, ∀ j < 64, laneAt s₃.mem D q j =
      if j / 8 < 8 - n + 1 then stB (stA (laneW s₀ q)) j else stA (laneW s₀ q) j := by
    intro q hq j hj
    rw [m₃]
    by_cases hw : 8 * (8 - n) ≤ j ∧ j < 8 * (8 - n) + 8
    · obtain ⟨j', rfl⟩ : ∃ j', j = 8 * (8 - n) + j' := ⟨j - 8 * (8 - n), by omega_arith⟩
      have hj' : j' < 8 := by omega_arith
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      rw [← lane_in, l₁ q hq j' hj' p hp, lane_in]
      obtain ⟨e₁, e₂⟩ := gB_idx j' hj' p hp
      rw [show gB j' p / 64 = p &&& 7 by simp only [gB]; omega_arith,
        show gB j' p % 64 = (p &&& 56) ||| j' by simp only [gB]; omega_arith,
        hs.lanes q hq _ (by omega_arith)]
      have c₁ : ¬ (8 * (8 - n) + (p &&& 7)) / 8 < 8 - n := by omega_arith
      have c₂ : (8 * (8 - n) + j') / 8 < 8 - n + 1 := by omega_arith
      simp only [c₁, c₂, ↓reduceIte, stB, getLsbD_ofBits, hp, decide_true, Bool.true_and]
      rw [show (8 * (8 - n) + j') / 8 = 8 - n by omega_arith, show (8 * (8 - n) + j') % 8 = j' by omega_arith]
    · rw [lane_out (by omega_arith) f₁ hj (by omega_arith) q, hs.lanes q hq j hj]
      have : (j / 8 < 8 - n) = (j / 8 < 8 - n + 1) := by
        apply propext; constructor <;> intro h <;> omega_arith
      simp only [this]
  have keep₃ : Keep s₀ s₃ :=
    ⟨fun r a b c => (g₃ r a b c).trans (hs.keep.gpr r a b c), rd₃.trans (rd₁.trans hs.keep.rd),
      wr₃.trans (wr₁.trans hs.keep.wr), sp₃.trans hs.keep.sp, hs.keep.frame.trans (m₃ ▸ frame_state (by omega_arith) f₁)⟩
  have rsi₃ : s₃.gpr .x4 = vAddr D (8 * (8 - n) + 8) := by
    rw [si₃, hs.x4, show BitVec.ofNat 64 128 = BitVec.ofNat 64 (16 * 8) from rfl]
    exact vAddr_succ D (8 * (8 - n)) 8
  have cnt : s.gpr .x9 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by rw [hs.x9]; exact cnt8_sub n hn₁
  rw [eval_nz, c₃, cnt, cnt8_zero (n - 1) (by omega_arith)]
  by_cases h1 : n = 1
  · subst h1
    left
    refine ⟨rfl, keep₃, by rw [rsi₃], fun q hq j hj => ?_⟩
    have c : j / 8 < 8 - 1 + 1 := by omega_arith
    rw [lanes₃ q hq j hj]; simp only [c, ↓reduceIte]
  · right
    refine ⟨by simp; omega_arith, n - 1, by omega_arith, keep₃, by omega_arith, by omega_arith,
      by rw [rsi₃]; congr 1; omega_arith, by rw [c₃, cnt], fun q hq j hj => ?_⟩
    rw [lanes₃ q hq j hj, show 8 - (n - 1) = 8 - n + 1 by omega_arith]

theorem vAddr_zero (D : Addr) : vAddr D 0 = D := by simp [vAddr]

theorem stageA_ok {s₀ : State} (h₀ : Ok stateCfg s₀) :
    WP isa (stage (fun k => 8 * k) 8 16) s₀ (DoneA s₀) := by
  obtain ⟨s₁, run₁, c₁, g₁, m₁, rd₁, wr₁, sp₁⟩ := movz8_run s₀ .x9
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.loop (M := isa) (InvA s₀) (fun n s hs => stageA_step h₀ hs) 8 s₁
    ⟨⟨fun r _ _ c => g₁ r c, rd₁, wr₁, sp₁, m₁ ▸ Frame.refl _ _⟩, by decide, by decide,
      by rw [g₁ _ (by decide), Nat.sub_self, vAddr_zero], by rw [c₁], fun q _ j _ => ?_⟩
  simp only [laneAt, m₁]; rfl

theorem stageB_ok {s₀ s : State} (h₀ : Ok stateCfg s₀) (hs : PreB s₀ s) :
    WP isa (stage (fun k => k) 1 128) s (DoneB s₀) := by
  obtain ⟨s₁, run₁, c₁, g₁, m₁, rd₁, wr₁, sp₁⟩ := movz8_run s .x9
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.loop (M := isa) (InvB s₀) (fun n s hs => stageB_step h₀ hs) 8 s₁
    ⟨⟨fun r a b c => (g₁ r c).trans (hs.keep.gpr r a b c), rd₁.trans hs.keep.rd, wr₁.trans hs.keep.wr,
      sp₁.trans hs.keep.sp, m₁ ▸ hs.keep.frame⟩, by decide, by decide,
      by rw [g₁ _ (by decide), hs.x4, Nat.sub_self, Nat.mul_zero, vAddr_zero], by rw [c₁],
      fun q hq j hj => ?_⟩
  simp only [m₁]
  exact hs.lanes q hq j hj

/-- Each doubleword lane of the state words, transposed. Only `x10` (the
masks' constants), `x9` (the count of groups) and vector registers change,
and in memory only the state words. -/
theorem transpose_ok {s : State} (hok : Room s) :
    WP isa transpose s fun s' => (∀ q < 2, ∀ j < 64, laneW s' q j = transposeW (laneW s q) j) ∧
      (∀ r, r ≠ .x10 → r ≠ .x9 → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Frame [stateR s] s.mem s'.mem := by
  let D := s.gpr .x4
  refine WP.seq (WP.mono (stageA_ok hok) fun sA hA => ?_)
  obtain ⟨s₂, run₂, si₂, g₂, m₂, rd₂, wr₂, sp₂⟩ := subX_run sA .x4 (k := 128) (by decide)
  refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
  have pre : PreB s s₂ :=
    ⟨⟨fun r a b c => (g₂ r b).trans (hA.keep.gpr r a b c), rd₂.trans hA.keep.rd, wr₂.trans hA.keep.wr,
      sp₂.trans hA.keep.sp, m₂ ▸ hA.keep.frame⟩,
      by rw [si₂, hA.x4]; simp only [vAddr]; rw [show (16 * 8 : Nat) = 128 from rfl, BitVec.add_sub_cancel],
      fun q hq j hj => by rw [m₂]; exact hA.lanes q hq j hj⟩
  refine WP.seq (WP.mono (stageB_ok hok pre) fun sB hB => ?_)
  obtain ⟨s₄, run₄, si₄, g₄, m₄, rd₄, wr₄, sp₄⟩ := subX_run sB .x4 (k := 1024) (by decide)
  refine WP.of_runBlock ⟨s₄, run₄, ?_⟩
  have rsi₄ : s₄.gpr .x4 = D := by
    rw [si₄, hB.x4]; simp only [vAddr]
    rw [show (16 * 64 : Nat) = 1024 from rfl, BitVec.add_sub_cancel]
  refine ⟨fun q hq j hj => ?_, fun r a b => ?_, sp₄.trans hB.keep.sp, rd₄.trans hB.keep.rd,
    wr₄.trans hB.keep.wr, m₄ ▸ hB.keep.frame⟩
  · show laneAt s₄.mem (s₄.gpr .x4) q j = _
    rw [rsi₄, m₄, hB.lanes q hq j hj, stB_stA _ hj]
  · by_cases hr : r = .x4
    · subst hr; exact rsi₄
    · rw [g₄ r hr]; exact hB.keep.gpr r a hr b

end VG.Proof.TripleDes.AArch64.BitslicedNeon

end

end

/-!
# An AdvSIMD batch

A batch of 128 blocks, in place: each doubleword lane `q` of the 64 state
words (the 1024 bytes at `x4`) is transposed, so that lane `64 q + i` of
the words is IP of block `2 i + q`; the three passes run; the lanes are
transposed back, and each block becomes its TDEA encryption or decryption
(`batch_ok`).
-/

@[expose] public section

namespace VG.Proof.TripleDes.AArch64.BitslicedNeon

open VG VG.AArch64 VG.AArch64.StraightV VG.AArch64.RegUpd VG.Impl.TripleDes.AArch64.BitsliceNeon
open VG.Spec.TripleDes
open VG.Proof.TripleDes.Bitslice (ipLane transposeW ipLane_bit passW passW_congr tdeaW tdeaW_lane
  blockOut blockOut_cores ipLane_congr wAt)

/-! ## Doubleword lanes as blocks -/

/-- Doubleword `q` of state word `i` is block `2 i + q`. -/
theorem laneW_eq (s : State) {q i : Nat} (hq : q < 2) :
    laneW s q i = s.mem.readW (wAt (s.gpr .x4) (2 * i + q)) 64 := by
  simp only [laneW, words, vAddr]
  rw [← read16_readW, vdword_read16 _ _ hq, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
    show 16 * i + 8 * q = 8 * (2 * i + q) by omega_using []]

/-- Lane `64 q + i` of 128-bit words is lane `i` of their doublewords `q`. -/
theorem ipLane_dw {W : Nat → BitVec 128} {q i : Nat} (hi : i < 64) :
    ipLane W (64 * q + i) = ipLane (fun j => vdword (W j) q) i := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  rw [ipLane_bit _ _ ht, ipLane_bit _ _ ht, getLsbD_vdword _ hi]

/-! ## The passes -/

/-- What the passes leave. -/
structure PassesPost (d : Direction) (s s' : State) : Prop where
  room : Room s'
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  words : ∀ x < 64, words s' x = tdeaW (scheduleAt s.mem (s.gpr .x0)) d (words s) x
  x7 : s'.gpr .x7 = 0
  gpr : ∀ r, r ∉ passGprs → s'.gpr r = s.gpr r
  frame : Frame [stateR s] s.mem s'.mem

theorem passesStart_run (s : State) :
    ∃ s', runBlock isa [.vop (.movi0 zeroReg), .addImm .x .x10 .x7 0, .addImm .x writeBase .x4 0,
        .addImm .x readBase .x4 16, .movz .x .x7 48 0] s = some s' ∧ s'.v zeroReg = 0 ∧
      s'.gpr .x10 = s.gpr .x7 ∧ s'.gpr writeBase = s.gpr .x4 ∧ s'.gpr readBase = s.gpr .x4 + BitVec.ofNat 64 16 ∧
      s'.gpr .x7 = BitVec.ofNat 64 48 ∧ (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x16 → r ≠ .x17 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  let s₁ := s.setV zeroReg 0
  let s₂ := s₁.write .x .x10 (s₁.read .x .x7 + BitVec.ofNat _ 0)
  let s₃ := s₂.write .x .x17 (s₂.read .x .x4 + BitVec.ofNat _ 0)
  let s₄ := s₃.write .x .x16 (s₃.read .x .x4 + BitVec.ofNat _ 16)
  let s₅ := s₄.write .x .x7 ((48 : BitVec 16).setWidth 64 <<< (16 * 0))
  refine ⟨s₅, ?_, ?_, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 => ?_, rfl, rfl, rfl, rfl⟩
  · show runBlock isa [.vop (.movi0 zeroReg), .addImm .x .x10 .x7 0, .addImm .x .x17 .x4 0,
        .addImm .x .x16 .x4 16, .movz .x .x7 48 0] s = _
    rw [runBlock_cons, show exec (.vop (.movi0 zeroReg)) s = some s₁ from rfl, runStep_some, runBlock_cons,
      exec_addImm_x (by decide), runStep_some, runBlock_cons, exec_addImm_x (by decide), runStep_some,
      runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons,
      show exec (.movz .x .x7 48 0) s₄ = some s₅ from rfl, runStep_some, runBlock_nil]
  · show s₁.v zeroReg = 0
    exact v_setV_self _ _ _
  · simp [s₅, s₄, s₃, s₂, s₁, gpr_write, gpr_setV, State.read]
  · simp [s₅, s₄, s₃, s₂, s₁, writeBase, gpr_write, gpr_setV, State.read]
  · simp [s₅, s₄, s₃, s₂, s₁, readBase, gpr_write, gpr_setV, State.read]
  · simp [s₅, gpr_write]
  · simp [s₅, s₄, s₃, s₂, s₁, gpr_write, gpr_setV, h1, h2, h3, h4]

theorem passes_ok (d : Direction) {s : State} (h : Room s) (hS : Sched s)
    (h5 : s.gpr .x5 = keyA (s.gpr .x0) (compAt d 0) (dirAt d 0) 0) (h7 : s.gpr .x7 = stepOf d) :
    WP isa passes s (PassesPost d s) := by
  obtain ⟨s₁, run₁, z₁, x10₁, w₁, r₁, x7₁, g₁, m₁, rd₁, wr₁, sp₁⟩ := passesStart_run s
  have x4₁ : s₁.gpr .x4 = s.gpr .x4 := g₁ _ (by decide) (by decide) (by decide) (by decide)
  have x0₁ : s₁.gpr .x0 = s.gpr .x0 := g₁ _ (by decide) (by decide) (by decide) (by decide)
  have st₁ : stateR s₁ = stateR s := by simp only [stateR, x4₁]
  have e : ∀ x, words s₁ x = words s x := fun x => by simp only [words, m₁, x4₁]
  have O : OInv d s₁ (words s) 0 s₁ := ⟨⟨room_congr h x4₁ wr₁, z₁, rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _⟩,
    fun x _ => e x, ⟨by rw [r₁, x4₁]; rfl, by rw [w₁, x4₁]; exact (BitVec.add_zero _).symm⟩,
    fun _ => by rw [g₁ _ (by decide) (by decide) (by decide) (by decide), x0₁, h5], by rw [x10₁, h7]; rfl, x7₁⟩
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.seq (WP.mono (threePasses_wp (hS.congr x0₁ x4₁ rd₁ wr₁) O) fun s₂ J => ?_)
  refine WP.mono (swapHalves_wp J.base.room) fun s₃ ⟨w₃, g₃, rd₃, wr₃, sp₃, f₃⟩ => ?_
  have x4₂ : s₂.gpr .x4 = s₁.gpr .x4 := J.base.gpr _ (by decide)
  refine ⟨room_congr J.base.room (g₃ _ (by decide) (by decide)) wr₃, rd₃.trans (J.base.rd.trans rd₁),
    wr₃.trans (J.base.wr.trans wr₁), sp₃.trans (J.base.sp.trans sp₁), fun x hx => ?_, ?_, fun r hr => ?_, ?_⟩
  · rw [w₃ x hx, J.words _ (xor1_lt hx), passesW_three, m₁, x0₁]
    simp only [viewB, show odd 3 = true from rfl, ite_true, xor1_xor1]
  · rw [g₃ _ (by decide) (by decide), J.cnt]; rfl
  · obtain ⟨a, b, c, f, g, k⟩ := passGprs_notin hr
    rw [g₃ r a f, J.base.gpr r hr, g₁ r c k f g]
  · have a : Frame [stateR s] s.mem s₂.mem := by rw [← st₁, ← m₁]; exact J.base.frame
    have b : Frame [stateR s] s₂.mem s₃.mem := by
      rw [show stateR s₂ = stateR s by simp only [stateR, x4₂, x4₁]] at f₃
      exact f₃
    exact a.trans b

/-! ## The batch -/

structure BatchPost (d : Direction) (s s' : State) : Prop where
  out : ∀ b < 128, blockAt s'.mem (wAt (s.gpr .x4) b) =
    blockOut (scheduleAt s.mem (s.gpr .x0)) d (blockAt s.mem (wAt (s.gpr .x4) b))
  gpr : ∀ r, r ∉ passGprs → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  frame : Frame [stateR s] s.mem s'.mem

/-- The batch after the first transposition and the passes: `s₂` is the state
between them. -/
structure Mid (d : Direction) (s s' : State) : Prop where
  room : Room s'
  words : ∃ s₂ : State, (∀ q < 2, ∀ j < 64, laneW s₂ q j = transposeW (laneW s q) j) ∧
    ∀ x < 64, words s' x = tdeaW (scheduleAt s.mem (s.gpr .x0)) d (words s₂) x
  x7 : s'.gpr .x7 = 0
  gpr : ∀ r, r ∉ passGprs → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  frame : Frame [stateR s] s.mem s'.mem

theorem movz9_run (s : State) (v : BitVec 16) :
    runBlock isa [.movz .x .x9 v 0] s = some (s.write .x .x9 (v.setWidth 64 <<< (16 * 0))) := rfl

theorem stepOf_ne (d : Direction) : stepOf d ≠ 0 := by cases d <;> decide

theorem eval_z7 (s : State) : isa.eval (.zero .x .x7) s = some (s.gpr .x7 == 0) := by
  show some (s.read .x .x7 == 0) = _
  simp only [State.read, BitVec.setWidth_eq]

theorem batch_ok (d : Direction) {s : State} (h : Room s) (hS : Sched s)
    (h5 : s.gpr .x5 = keyA (s.gpr .x0) (compAt d 0) (dirAt d 0) 0) (h7 : s.gpr .x7 = stepOf d) :
    WP isa batch s (BatchPost d s) := by
  let S := s.gpr .x0
  let D := s.gpr .x4
  have n10 : Reg.x10 ∈ passGprs := by decide
  have n9 : Reg.x9 ∈ passGprs := by decide
  rw [batch]
  refine WP.loop (M := isa) (fun n u => (n = 2 ∧ u = s) ∨ (n = 1 ∧ Mid d s u)) ?_ 2 s (Or.inl ⟨rfl, rfl⟩)
  rintro n u (⟨rfl, rfl⟩ | ⟨rfl, M⟩)
  · -- the transposition and the passes
    refine WP.seq (WP.mono (transpose_ok h) fun s₂ ⟨w₂, g₂, sp₂, rd₂, wr₂, f₂⟩ => ?_)
    have x7₂ : s₂.gpr .x7 = stepOf d := (g₂ _ (by decide) (by decide)).trans h7
    have x0₂ : s₂.gpr .x0 = u.gpr .x0 := g₂ _ (by decide) (by decide)
    have x4₂ : s₂.gpr .x4 = u.gpr .x4 := g₂ _ (by decide) (by decide)
    have st₂ : stateR s₂ = stateR u := by simp only [stateR, x4₂]
    apply WP.ite _ (eval_z7 s₂)
    · intro h0
      rw [x7₂] at h0
      exact absurd (by simpa using h0) (stepOf_ne d)
    · intro _
      refine WP.seq (WP.mono (passes_ok d (room_congr h x4₂ wr₂) (hS.congr x0₂ x4₂ rd₂ wr₂)
        (by rw [g₂ _ (by decide) (by decide), x0₂, h5]) x7₂) fun s₃ q => ?_)
      refine WP.of_runBlock ⟨_, movz9_run s₃ 1, ?_⟩
      have K₂ : scheduleAt s₂.mem (s₂.gpr .x0) = scheduleAt u.mem S := by
        rw [x0₂]
        exact VG.Proof.TripleDes.scheduleAt_eq_of_frame S f₂ fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact hS.sep
      have g₃ : ∀ r, r ≠ .x9 → (s₃.write .x .x9 ((1 : BitVec 16).setWidth 64 <<< (16 * 0))).gpr r = s₃.gpr r :=
        fun r hr => gpr_write_of_ne _ _ _ hr
      refine Or.inr ⟨by rfl, 1, by decide, Or.inr ⟨rfl, room_congr q.room (g₃ _ (by decide)) rfl,
        ⟨s₂, w₂, fun x hx => ?_⟩, (g₃ _ (by decide)).trans q.x7, fun r hr => ?_, q.rd.trans rd₂, q.wr.trans wr₂,
        q.sp.trans sp₂, ?_⟩⟩
      · show words s₃ x = _
        rw [q.words x hx, K₂]
      · rw [g₃ r fun e => hr (e ▸ n9), q.gpr r hr, g₂ r (fun e => hr (e ▸ n10)) (fun e => hr (e ▸ n9))]
      · have := q.frame
        rw [st₂] at this
        exact f₂.trans this
  · -- the transposition back
    obtain ⟨s₂, w₂, wp⟩ := M.words
    refine WP.seq (WP.mono (transpose_ok M.room) fun s₄ ⟨w₄, g₄, sp₄, rd₄, wr₄, f₄⟩ => ?_)
    have x7₄ : s₄.gpr .x7 = 0 := (g₄ _ (by decide) (by decide)).trans M.x7
    apply WP.ite _ (eval_z7 s₄)
    case' he =>
      intro h0
      rw [x7₄] at h0
      exact absurd h0 (by decide)
    intro _
    refine WP.of_runBlock ⟨_, movz9_run s₄ 0, Or.inl ⟨by rfl, ?_⟩⟩
    have g₅ : ∀ r, r ≠ .x9 → (s₄.write .x .x9 ((0 : BitVec 16).setWidth 64 <<< (16 * 0))).gpr r = s₄.gpr r :=
      fun r hr => gpr_write_of_ne _ _ _ hr
    have si₄ : s₄.gpr .x4 = D := (g₄ .x4 (by decide) (by decide)).trans (M.gpr _ (by decide))
    refine ⟨fun b hb => ?_, fun r hr => by
      rw [g₅ r fun e => hr (e ▸ n9), g₄ r (fun e => hr (e ▸ n10)) (fun e => hr (e ▸ n9)), M.gpr r hr],
      rd₄.trans M.rd, wr₄.trans M.wr, sp₄.trans M.sp, ?_⟩
    · show blockAt s₄.mem _ = _
      have hq : b % 2 < 2 := Nat.mod_lt _ (by decide)
      have hi : b / 2 < 64 := by omega_using [hb]
      have eb : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
      -- lane 64 q + i before the passes: IP of the block
      have lane₂ : ipLane (words s₂) (64 * (b % 2) + b / 2) =
          permute ip (decodeBlock (blockAt s.mem (wAt D b))) := by
        rw [ipLane_dw hi]
        have e : ∀ j < 64, vdword (words s₂ j) (b % 2) = transposeW (laneW s (b % 2)) j := by
          intro j hj; exact w₂ _ hq j hj
        rw [ipLane_congr e]
        refine VG.Proof.TripleDes.Bitslice.ipLane_transpose _ _ hi fun j hj => ?_
        rw [laneW_eq s hq, eb]
        exact readW_bit s.mem (wAt D b) hj
      -- the block's word at the end
      have word₄ : s₄.mem.readW (wAt D b) 64 = transposeW (laneW u (b % 2)) (b / 2) := by
        rw [← w₄ _ hq _ hi, laneW_eq s₄ hq, si₄, eb]
      rw [blockOut_cores]
      apply blockAt_of_readW
      intro j hj
      rw [word₄, VG.Proof.TripleDes.Bitslice.transpose_out _ _ j hj]
      have e₃ : ipLane (laneW u (b % 2)) (b / 2) = ipLane (words u) (64 * (b % 2) + b / 2) :=
        (ipLane_dw hi).symm
      rw [e₃, ipLane_congr wp, tdeaW_lane _ d _ (by omega_using [hb]), lane₂]
    · show Frame _ s.mem s₄.mem
      rw [show stateR u = stateR s by simp only [stateR, M.gpr .x4 (by decide)]] at f₄
      exact M.frame.trans f₄

end VG.Proof.TripleDes.AArch64.BitslicedNeon
