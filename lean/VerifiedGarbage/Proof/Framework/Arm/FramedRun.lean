module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Proof.Framework.Arm.MoveArgs
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd

/-!
# The run of a function with a frame record (32-bit ARM)

`framed m c` (`Impl/Frame/Arm.lean`) runs `c` from `frameEntered m s`: the state
`s` after the push of the frame record, `mov r11, sp` and, if there are stack
arguments, the allocation of the second frame and the copies of them.
`frameEntered_moved`: that is `s` with its arguments moved (`Moved`), so `c` runs
from `movedSt`, the same state with the permissions of `c`'s contract.
`framed_run` turns such a run of `c` into one of the framed code, and `FramedEnd`
says what state it ends in.
-/

@[expose] public section

namespace VG.Arm.Rec

open VG.Impl.Frame.Arm
open VG.Impl.StackScratch.Arm (copyArg)
open VG.Arm.FrameStack

/-- How far below the caller's `sp` the function's runs. -/
abbrev argDrop (m : Nat) : Nat := argFrame m + 8

/-- What the frame of the copies satisfies. -/
theorem argFrame_ok (m : Nat) :
    4 * m ≤ argFrame m ∧ argFrame m % 8 = 0 ∧ argFrame m ≤ 4 * m + 7 ∧ argDrop m = argFrame m + 8 := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp only [argFrame] <;> omega

/-- `s` after `push {r11, lr}; mov r11, sp`. -/
def recorded (s : State) : State := (pushed [.r11, .lr] s).setReg .r11 (s.sp - BitVec.ofNat 32 8)

/-- `recorded s` after the allocation of the frame of the copies, and `mov r12, sp`. -/
def opened (m : Nat) (s : State) : State :=
  (allocated (argFrame m) (recorded s)).setReg .r12 (s.sp - BitVec.ofNat 32 (argDrop m))

/-- `s` after the frame's record, its allocation and the copies of the arguments. -/
def frameEntered : Nat → State → State
  | 0, s => recorded s
  | m + 1, s => (copiedState (argDrop (m + 1)) (opened (m + 1) s) (m + 1)).setReg .lr (s.gpr .lr)

/-- `frameEntered m s` with the permissions of the contract of the code in the frame. -/
def movedSt (m j : Nat) (s : State) : State :=
  (frameEntered m s).withRegions (movedRd j m (argDrop m) s) s.wr

theorem sub_drop (e : BitVec 32) (F : Nat) :
    e - BitVec.ofNat 32 8 - BitVec.ofNat 32 F = e - BitVec.ofNat 32 (F + 8) := by
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]

theorem copiedState_keep (bytes : Nat) (u : State) : ∀ m,
    (copiedState bytes u m).syms = u.syms ∧ (copiedState bytes u m).unknowns = u.unknowns ∧
      (copiedState bytes u m).n = u.n ∧ (copiedState bytes u m).z = u.z ∧ (copiedState bytes u m).c = u.c ∧
      (copiedState bytes u m).v = u.v
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | m + 1 => copiedState_keep bytes u m

theorem drop_add (e : BitVec 32) (d k : Nat) : e - BitVec.ofNat 32 d + BitVec.ofNat 32 (d + k) = e + BitVec.ofNat 32 k := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem encodable_lt256 (k : Nat) (h : k < 256) : encodable (BitVec.ofNat 32 k) = true := by
  refine List.any_eq_true.mpr ⟨0, by decide, decide_eq_true ?_⟩
  rw [Nat.mul_zero, BitVec.toNat_rotateLeft]
  simp only [Nat.zero_mod, Nat.shiftLeft_zero, Nat.sub_zero, BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := k) (by omega_using [h]), Nat.div_eq_of_lt (by omega_using [h]), Nat.or_zero,
    Nat.mod_eq_of_lt (by omega_using [h])]
  exact h

theorem opened_sp (m : Nat) (s : State) : (opened m s).sp = s.sp - BitVec.ofNat 32 (argDrop m) := sub_drop _ _

theorem opened_wr (m : Nat) (s : State) : (opened m s).wr =
    ⟨State.addr (s.sp - BitVec.ofNat 32 (argDrop m)), argFrame m⟩ :: belowA s.sp 8 :: s.wr := by
  show (⟨State.addr (s.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 (argFrame m)), argFrame m⟩ : Region) :: _ = _
  rw [sub_drop]; rfl

theorem opened_gpr (m : Nat) (s : State) {r : Reg} (h : r ≠ .r11) (h' : r ≠ .r12) : (opened m s).gpr r = s.gpr r := by
  rw [opened, RegUpd.gpr_setReg_of_ne _ _ h', allocated_gpr _ _ h', recorded, RegUpd.gpr_setReg_of_ne _ _ h]; rfl

theorem frameEntered_sp : ∀ (m : Nat) (s : State), (frameEntered m s).sp = s.sp - BitVec.ofNat 32 (argDrop m)
  | 0, _ => rfl
  | m + 1, s => by rw [frameEntered, RegUpd.sp_setReg, copiedState_sp, opened_sp]

theorem frameEntered_r11 : ∀ (m : Nat) (s : State), (frameEntered m s).gpr .r11 = s.sp - BitVec.ofNat 32 8
  | 0, s => by rw [frameEntered, recorded, RegUpd.gpr_setReg_self]
  | m + 1, s => by
    rw [frameEntered, RegUpd.gpr_setReg_of_ne _ _ (by decide), copiedState_gpr _ _ (by decide), opened,
      RegUpd.gpr_setReg_of_ne _ _ (by decide), allocated_gpr _ _ (by decide), recorded, RegUpd.gpr_setReg_self]

theorem frameEntered_gpr : ∀ (m : Nat) (s : State) {r : Reg}, r ≠ .r11 → r ≠ .r12 → (frameEntered m s).gpr r = s.gpr r
  | 0, s, r, h, _ => by rw [frameEntered, recorded, RegUpd.gpr_setReg_of_ne _ _ h]; rfl
  | m + 1, s, r, h, h' => by
    rw [frameEntered]
    by_cases hl : r = .lr
    · subst hl; rw [RegUpd.gpr_setReg_self]
    · rw [RegUpd.gpr_setReg_of_ne _ _ hl, copiedState_gpr _ _ hl, opened_gpr _ _ h h']

theorem frameEntered_r12 : ∀ (m : Nat) (s : State),
    (frameEntered m s).gpr .r12 = if m = 0 then s.gpr .r12 else s.sp - BitVec.ofNat 32 (argDrop m)
  | 0, s => by rw [frameEntered, recorded, RegUpd.gpr_setReg_of_ne _ _ (by decide)]; rfl
  | m + 1, s => by
    rw [frameEntered, RegUpd.gpr_setReg_of_ne _ _ (by decide), copiedState_gpr _ _ (by decide), opened,
      RegUpd.gpr_setReg_self, ite_eq_right (Nat.succ_ne_zero m)]

theorem frameEntered_keep : ∀ (m : Nat) (s : State), (frameEntered m s).rd = s.rd ∧ (frameEntered m s).syms = s.syms ∧
    (frameEntered m s).unknowns = s.unknowns ∧ (frameEntered m s).n = s.n ∧ (frameEntered m s).z = s.z ∧
    (frameEntered m s).c = s.c ∧ (frameEntered m s).v = s.v
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | m + 1, s => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := copiedState_keep (argDrop (m + 1)) (opened (m + 1) s) (m + 1)
    exact ⟨copiedState_rd _ _ _, h1, h2, h3, h4, h5, h6⟩

theorem argsAt_sub_frame (e : BitVec 32) (m : Nat) :
    Region.Sub (argsAt (e - BitVec.ofNat 32 (argDrop m)) m) ⟨State.addr (e - BitVec.ofNat 32 (argDrop m)), argFrame m⟩ :=
  Region.sub_prefix (argFrame_ok m).1

/-- The memory `c` runs from: the record's, and the copies. -/
theorem frameEntered_mem {m : Nat} {s : State} (hd : argDrop m ≤ s.sp.toNat) (hf : s.sp.toNat + 4 * m ≤ 2 ^ 32) :
    Frame [argsAt (s.sp - BitVec.ofNat 32 (argDrop m)) m] (recorded s).mem (frameEntered m s).mem ∧
      ∀ i < m, stackArg (frameEntered m s) i = (recorded s).mem.readW (stackArgAddr s i) 32 := by
  cases m with
  | zero => exact ⟨Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m =>
    obtain ⟨h1, -, -, h4⟩ := argFrame_ok (m + 1)
    have hn := sub_toNat' hd
    obtain ⟨f, hv⟩ := copiedState_mem (bytes := argDrop (m + 1)) (w := opened (m + 1) s) (m + 1)
      (by rw [opened_sp, hn]; omega_using [hd, hf]) (by omega_using [h1, h4])
    rw [opened_sp] at f hv
    refine ⟨f, fun i hi => ?_⟩
    have := hv i hi
    rw [stackArg, stackArgAddr, frameEntered_sp]
    refine this.trans (congrArg (fun a => (recorded s).mem.readW (State.addr a) 32) (drop_add _ _ _))

theorem recorded_frame {s : State} (h : 8 ≤ s.sp.toNat) : Frame [belowA s.sp 8] s.mem (recorded s).mem :=
  pushed_frameA (rs := [.r11, .lr]) h

theorem frameEntered_moved {m : Nat} {s : State} (hd : argDrop m ≤ s.sp.toNat) (hf : s.sp.toNat + 4 * m ≤ 2 ^ 32) :
    Moved (argDrop m) m s (frameEntered m s) := by
  obtain ⟨h1, -, -, h4⟩ := argFrame_ok m
  obtain ⟨f, hv⟩ := frameEntered_mem hd hf
  have hp := recorded_frame (s := s) (by omega_using [hd, h4])
  refine ⟨frameEntered_sp m s, hd, fun r hr => ?_, fun i hi => ?_, fun x hx => ?_, (frameEntered_keep m s).2.1⟩
  · exact frameEntered_gpr m s (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)
  · rw [hv i hi, stackArg]
    refine hp.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rw [List.mem_singleton.mp hr, belowA, addr_sub' (by omega_using [hd, h4]), stackArgAddr, addr_add (by omega_using [hf, hi])]
    exact Offset.disjoint_below _ (by omega_using [hf, hi])
  · refine (f x fun r hr hc => hx ?_).trans (hp x fun r hr hc => hx ?_)
    · rw [List.mem_singleton.mp hr] at hc
      exact argsAt_sub_below hd (by omega_using [h1, h4]) x hc
    · rw [List.mem_singleton.mp hr] at hc
      exact belowA_sub (by omega_using [h4]) hd x hc

/-! ## The record -/

theorem recorded_words {s : State} (h : 8 ≤ s.sp.toNat) :
    (recorded s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 8)) 32 = s.gpr .r11 ∧
      (recorded s).mem.readW (sa (s.sp - BitVec.ofNat 32 8) 4) 32 = s.gpr .lr := by
  have hs := sub_toNat' h
  have hl := s.sp.isLt
  have e4 : State.addr (s.sp - BitVec.ofNat 32 8 + 4) = State.addr (s.sp - BitVec.ofNat 32 8) + BitVec.ofNat 64 4 :=
    addr_add (k := 4) (by rw [hs]; omega_using [h, hl])
  show ((s.mem.writeW (State.addr (s.sp - BitVec.ofNat 32 8)) (s.gpr .r11)).writeW
    (State.addr (s.sp - BitVec.ofNat 32 8 + 4)) (s.gpr .lr)).readW _ 32 = _ ∧
    ((s.mem.writeW (State.addr (s.sp - BitVec.ofNat 32 8)) (s.gpr .r11)).writeW
    (State.addr (s.sp - BitVec.ofNat 32 8 + 4)) (s.gpr .lr)).readW _ 32 = _
  rw [e4]
  refine ⟨?_, ?_⟩
  · rw [Mem.readW_writeW_sep (Offset.sep_base _ (by decide) (by decide)) (by decide), Mem.readW_writeW_self32]
  · rw [sa, show BitVec.ofNat 32 4 = (4 : BitVec 32) from rfl, e4, Mem.readW_writeW_self32]

/-- The record lies above the frame of the copies. -/
theorem record_above {m : Nat} {e : BitVec 32} (hd : argDrop m ≤ e.toNat) {k n : Nat} (hk : k + n ≤ 8) :
    (⟨sa (e - BitVec.ofNat 32 8) k, n⟩ : Region).Disjoint
      ⟨State.addr (e - BitVec.ofNat 32 (argDrop m)), argFrame m⟩ := by
  obtain ⟨-, -, -, h4⟩ := argFrame_ok m
  have hl := e.isLt
  rw [sa_sub (by omega_using [hk]) (by omega_using [hd, h4]), addr_sub' hd]
  exact below_disjoint _ (argDrop m) (by omega_using [h4]) (Nat.le_refl _) (.inr (by omega_using [h4, hk]))
    (by omega_using [hd, hl, h4, hk]) (by omega_using [hd, hl, h4])

/-- The record survives the copies. -/
theorem frameEntered_record {m : Nat} {s : State} (hd : argDrop m ≤ s.sp.toNat) (hf : s.sp.toNat + 4 * m ≤ 2 ^ 32) :
    (frameEntered m s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 8)) 32 = s.gpr .r11 := by
  obtain ⟨-, -, -, h4⟩ := argFrame_ok m
  have hr := record_above (n := 4) (k := 0) hd (by decide)
  rw [sa, BitVec.add_zero] at hr
  refine ((frameEntered_mem hd hf).1.readW (Region.contains_self _ _) (fun r hr' => ?_) (by decide)).trans
    (recorded_words (by omega_using [hd, h4])).1
  rw [List.mem_singleton.mp hr']; exact hr.sub_right (argsAt_sub_frame _ _)

/-! ## The run -/

/-- What the code in the frame record leaks when `c` leaks `t`. -/
def argsTrace (e : BitVec 32) (t : List Leak) : Nat → List Leak
  | 0 => t
  | m + 1 => copyTrace (argDrop (m + 1)) (e - BitVec.ofNat 32 (argDrop (m + 1))) (m + 1) ++
      [.addr (sa (e - BitVec.ofNat 32 (argDrop (m + 1))) (argFrame (m + 1) + 4))] ++ t

/-- What the framed code leaks when the code in the frame leaks `t`. -/
def framedTrace (m : Nat) (e : BitVec 32) (t : List Leak) : List Leak :=
  (words (e - BitVec.ofNat 32 8) 2).map .addr ++ argsTrace e t m ++ [.addr (State.addr (e - BitVec.ofNat 32 8))]

/-- The state `u` the framed code ends in, from `s`, when the code in the frame ends in `σ'`. -/
structure FramedEnd (m : Nat) (s σ' u : State) : Prop where
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  sp : u.sp = s.sp
  r11 : u.gpr .r11 = s.gpr .r11
  gpr : ∀ r, r ≠ .r11 → u.gpr r = σ'.gpr r
  n : u.n = σ'.n
  z : u.z = σ'.z
  c : u.c = σ'.c
  v : u.v = σ'.v
  mem : u.mem = lose (lose σ'.mem (State.addr (s.sp - BitVec.ofNat 32 (argDrop m))) (argFrame m) σ'.unknowns)
    (State.addr (s.sp - BitVec.ofNat 32 8)) 8 (fun n => σ'.unknowns (n + argFrame m / 2))

theorem mem_movedRd {j m d : Nat} {s : State} {r : Region} (h : r ∈ movedRd j m d s) :
    r ∈ s.rd ∨ (m ≠ 0 ∧ r = argsAt (s.sp - BitVec.ofNat 32 d) m) := by
  unfold movedRd at h
  split at h
  · exact .inl h
  · next hc =>
    rcases List.mem_append.mp h with h | h
    · exact .inl (List.mem_of_mem_take ((List.dropLast_sublist _).subset h))
    · rcases List.mem_cons.mp h with h | h
      · exact .inr ⟨hc, h⟩
      · exact .inl (List.mem_of_mem_drop h)

theorem lose_zero (M : Mem) (a : Addr) (u : Nat → BitVec 32) : lose M a 0 u = M := by
  funext x; simp only [lose, Nat.not_lt_zero, ite_false]

/-- The state after `free F` from `w`. -/
def unframed (F : Nat) (w : State) : State :=
  { w with
    sp := w.sp + BitVec.ofNat 32 F
    wr := w.wr.tail
    mem := lose w.mem (State.addr w.sp) F w.unknowns
    unknowns := fun k => w.unknowns (k + F / 2) }

/-- The state after `ldr r11, [sp], #8` from `w`. -/
def unrecorded (w : State) : State :=
  { w.setReg .r11 (w.mem.readW (State.addr w.sp) 32) with
    sp := w.sp + BitVec.ofNat 32 8
    wr := w.wr.tail
    mem := lose w.mem (State.addr w.sp) 8 w.unknowns
    unknowns := fun k => w.unknowns (k + 8 / 2) }

/-- The run of the code in the frame record. -/
theorem withArgs_run {m j : Nat} {c : Prog isa} {s σ' : State} {t : List Leak}
    (hM : argFrame m < 256) (hd : argDrop m ≤ s.sp.toNat)
    (hf : s.sp.toNat + 4 * m ≤ 2 ^ 32) (hargs : m ≠ 0 → argsAt s.sp m ∈ s.rd)
    (he : Exec isa c (movedSt m j s) t σ') :
    ∃ u, Exec isa (withArgs m c) (recorded s) (argsTrace s.sp t m) u ∧ u.rd = s.rd ∧ u.wr = belowA s.sp 8 :: s.wr ∧
      u.sp = s.sp - BitVec.ofNat 32 8 ∧ u.gpr = σ'.gpr ∧ u.n = σ'.n ∧ u.z = σ'.z ∧ u.c = σ'.c ∧ u.v = σ'.v ∧
      u.mem = lose σ'.mem (State.addr (s.sp - BitVec.ofNat 32 (argDrop m))) (argFrame m) σ'.unknowns ∧
      u.unknowns = fun k => σ'.unknowns (k + argFrame m / 2) := by
  have hσ : σ'.sp = s.sp - BitVec.ofNat 32 (argDrop m) := (Exec.rdwr he).2.2.trans (frameEntered_sp m s)
  cases m with
  | zero =>
    have hw := Exec.widen he (rd := (recorded s).rd) (wr := (recorded s).wr)
      (Covers.of_mem fun r hr => by
        rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_left _ hr
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr))
      (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
    refine ⟨_, hw, rfl, rfl, hσ, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    rw [show argFrame 0 = 0 from rfl, lose_zero]; rfl
  | succ m =>
    generalize hm : m + 1 = M at *
    have h0 : M ≠ 0 := by omega_using [hm]
    obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok M
    have hl := s.sp.isLt
    have hn := sub_toNat' hd
    have henc : encodable (BitVec.ofNat 32 (argFrame M)) = true := encodable_lt256 _ hM
    -- The frame.
    have hpush : isa.push (.alloc (argFrame M)) (recorded s) = some (allocated (argFrame M) (recorded s)) := by
      have hsp : (recorded s).sp.toNat = s.sp.toNat - 8 := sub_toNat' (k := 8) (by omega_using [hd, h4])
      simp only [isa, push, show 0 < argFrame M by omega_using [h1, h0], show argFrame M ≤ frameMax by unfold frameMax; omega_using [hM], h2, henc,
        show argFrame M ≤ (recorded s).sp.toNat by rw [hsp]; omega_using [hd, h4], and_self, ite_true]
      rfl
    have hfr : (⟨State.addr (s.sp - BitVec.ofNat 32 (argDrop M)), argFrame M⟩ : Region) ∈ (opened M s).wr := by
      rw [opened_wr]; exact List.mem_cons_self ..
    -- The copies.
    have hr12 : (opened M s).gpr .r12 = (opened M s).sp := by rw [opened_sp, opened, RegUpd.gpr_setReg_self]
    have hcopy := copies_run (bytes := argDrop M) (w := opened M s) hr12 M (by omega_using [h4, h1, hM])
      (fun i hi => ⟨argsAt s.sp M, List.mem_append_left _ (hargs h0), by
        rw [opened_sp, sa, drop_add, addr_add (by omega_using [hf, hi]), argsAt]
        exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hf, hi])⟩)
      (fun i hi => ⟨_, hfr, by
        rw [opened_sp, sa_eq (by rw [hn]; omega_using [hd, hl, hi, h1, h4])]
        exact Offset.contains_base _ (by omega_using [hi, h1]) (by omega_using [hM, hi, h1])⟩)
    rw [opened_sp] at hcopy
    have hentered : frameEntered M s = (copiedState (argDrop M) (opened M s) M).setReg .lr (s.gpr .lr) := by
      subst hm; rfl
    -- `lr`, from the record.
    have hsa : sa (s.sp - BitVec.ofNat 32 (argDrop M)) (argFrame M + 4) = sa (s.sp - BitVec.ofNat 32 8) 4 := by
      rw [sa_sub (by omega_using [h4]) hd, sa_sub (by decide) (by omega_using [hd, h4]),
        show argDrop M - (argFrame M + 4) = 8 - 4 by omega_using [h4]]
    have hlr : (copiedState (argDrop M) (opened M s) M).mem.readW (sa (s.sp - BitVec.ofNat 32 (argDrop M)) (argFrame M + 4)) 32 =
        s.gpr .lr := by
      have f := (frameEntered_mem hd hf).1
      rw [hentered] at f
      rw [hsa, ← (recorded_words (by omega_using [hd, h4])).2]
      refine f.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      rw [List.mem_singleton.mp hr]
      exact (record_above (k := 4) hd (by decide)).sub_right (argsAt_sub_frame _ _)
    have hset : execBlock isa (copyArgs M) (allocated (argFrame M) (recorded s)) =
        some (frameEntered M s, copyTrace (argDrop M) (s.sp - BitVec.ofNat 32 (argDrop M)) M ++
          [.addr (sa (s.sp - BitVec.ofNat 32 (argDrop M)) (argFrame M + 4))]) := by
      have e0 : execBlock isa [Instr.addSp .r12 0] (allocated (argFrame M) (recorded s)) = some (opened M s, []) := by
        simp only [execBlock, isa, exec, show (0 : Nat) < 256 by decide, ite_true, Option.map_some, addrs, List.map_nil,
          List.append_nil]
        rw [opened, show (allocated (argFrame M) (recorded s)).sp + BitVec.ofNat 32 0 = s.sp - BitVec.ofNat 32 (argDrop M) from
          (BitVec.add_zero _).trans (sub_drop _ _)]
      have e1 : execBlock isa [Instr.ldrSp .lr (argFrame M + 4)] (copiedState (argDrop M) (opened M s) M) =
          some (frameEntered M s, [.addr (sa (s.sp - BitVec.ofNat 32 (argDrop M)) (argFrame M + 4))]) := by
        have hin : InRegions ((copiedState (argDrop M) (opened M s) M).rd ++ (copiedState (argDrop M) (opened M s) M).wr)
            (State.addr ((copiedState (argDrop M) (opened M s) M).sp + BitVec.ofNat 32 (argFrame M + 4))) 4 := by
          rw [copiedState_sp, copiedState_wr, opened_sp, opened_wr]
          refine ⟨belowA s.sp 8, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
          show (belowA s.sp 8).Contains (sa _ _) 4
          have hs8 := sub_toNat' (sp := s.sp) (k := 8) (by omega_using [hd, h4])
          rw [hsa, belowA, sa_eq (by rw [hs8]; omega_using [hl, hd, h4])]
          exact Offset.contains_base _ (by decide) (by decide)
        simp only [execBlock, isa, exec, show argFrame M + 4 < 4096 by omega_using [hM], ite_true, State.load32, hin, Option.map_some,
          addrs, List.map_cons, List.map_nil, List.append_nil]
        rw [hentered, copiedState_sp, opened_sp, hlr]
      rw [copyArgs, ← List.singleton_append, execBlock_append, e0]
      simp only [Option.bind_some]
      rw [execBlock_append, hcopy]
      simp only [Option.bind_some, e1, Option.map_some, List.nil_append]
    -- The run of `c`, with the permissions it has in the frame.
    have hwr : (frameEntered M s).wr = ⟨State.addr (s.sp - BitVec.ofNat 32 (argDrop M)), argFrame M⟩ :: belowA s.sp 8 :: s.wr := by
      rw [hentered, RegUpd.wr_setReg, copiedState_wr, opened_wr]
    have hcovW : Covers s.wr (frameEntered M s).wr :=
      Covers.of_mem fun r hr => by rw [hwr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
    have hcovR : Covers (movedSt M j s).rd ((frameEntered M s).rd ++ (frameEntered M s).wr) := by
      refine Covers.of_forall fun r hr => ?_
      rw [hwr, (frameEntered_keep M s).1]
      rcases mem_movedRd hr with h | ⟨-, rfl⟩
      · exact Covers.of_mem fun x hx => by
          rw [List.mem_singleton.mp hx]; exact List.mem_append_left _ h
      · exact Covers.of_sub fun x hx => by
          rw [List.mem_singleton.mp hx]
          exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), 0, (BitVec.add_zero _).symm, by
            show 0 + 4 * M ≤ argFrame M; omega_using [h1]⟩
    have hw := Exec.widen he (Covers.append_left hcovR (Covers.right hcovW)) hcovW
    rw [show (movedSt M j s).withRegions (frameEntered M s).rd (frameEntered M s).wr = frameEntered M s from rfl] at hw
    have hsp' : s.sp - BitVec.ofNat 32 (argDrop M) + BitVec.ofNat 32 (argFrame M) = s.sp - BitVec.ofNat 32 8 := by
      rw [← sub_drop, BitVec.sub_add_cancel]
    have hpop : isa.pop (.free (argFrame M)) (allocated (argFrame M) (recorded s))
        (σ'.withRegions (frameEntered M s).rd (frameEntered M s).wr) =
        some (unframed (argFrame M) (σ'.withRegions (frameEntered M s).rd (frameEntered M s).wr)) := by
      simp only [isa, pop]
      exact ite_eq_left ⟨by omega_using [h1, h0], by unfold frameMax; omega_using [hM], h2, henc, hσ.trans (sub_drop _ _).symm,
        hwr.trans (opened_wr M s).symm, rfl⟩
    have hex := Exec.frame hpush (Exec.seq (Exec.block hset) hw) hpop
    refine ⟨unframed (argFrame M) (σ'.withRegions (frameEntered M s).rd (frameEntered M s).wr), ?_, ?_, ?_, ?_, rfl, rfl, rfl,
      rfl, rfl, ?_, rfl⟩
    · subst hm
      refine cast (congrArg (fun T => Exec isa _ _ T _) ?_) hex
      show ([] ++ _) ++ [] = _
      rw [List.nil_append, List.append_nil]; rfl
    · exact (frameEntered_keep M s).1
    · show (frameEntered M s).wr.tail = _; rw [hwr]; rfl
    · show σ'.sp + _ = _; rw [hσ, hsp']
    · show lose σ'.mem (State.addr σ'.sp) _ σ'.unknowns = _; rw [hσ]

theorem framed_run {m j : Nat} {c : Prog isa} {s σ' : State} {t : List Leak}
    (hM : argFrame m < 256) (hd : argDrop m ≤ s.sp.toNat)
    (hf : s.sp.toNat + 4 * m ≤ 2 ^ 32) (hargs : m ≠ 0 → argsAt s.sp m ∈ s.rd)
    (hrec : σ'.mem.readW (State.addr (s.sp - BitVec.ofNat 32 8)) 32 = s.gpr .r11)
    (he : Exec isa c (movedSt m j s) t σ') :
    ∃ u, Exec isa (framed m c) s (framedTrace m s.sp t) u ∧ FramedEnd m s σ' u := by
  obtain ⟨-, -, -, h4⟩ := argFrame_ok m
  obtain ⟨w, hw, wrd, wwr, wsp, wgpr, wn, wz, wc, wv, wmem, wunk⟩ := withArgs_run hM hd hf hargs he
  have h8 : 8 ≤ s.sp.toNat := by omega_using [hd, h4]
  have hpush : isa.push (.push [.r11, .lr]) s = some (pushed [.r11, .lr] s) := push_pushed (by decide) h8
  have hset : execBlock isa [Instr.addSp .r11 0] (pushed [.r11, .lr] s) = some (recorded s, []) := by
    simp only [execBlock, isa, exec, show (0 : Nat) < 256 by decide, ite_true, Option.map_some, addrs, List.map_nil,
      List.append_nil]
    rw [recorded, show (pushed [.r11, .lr] s).sp + BitVec.ofNat 32 0 = s.sp - BitVec.ofNat 32 8 from BitVec.add_zero _]
  have hpop : isa.pop (.pop .r11 8) (pushed [.r11, .lr] s) w = some (unrecorded w) := by
    simp only [isa, pop]
    exact ite_eq_left ⟨by decide, by decide, wsp, wwr, rfl⟩
  have hlose : w.mem.readW (State.addr w.sp) 32 = s.gpr .r11 := by
    rw [wsp, wmem, ← hrec]
    have hr := record_above (n := 4) (k := 0) hd (by decide)
    rw [sa, BitVec.add_zero] at hr
    exact (lose_frame _ _ _ _).readW (Region.contains_self _ _) (fun r hr' => by rw [List.mem_singleton.mp hr']; exact hr)
      (by decide)
  have hex := Exec.frame hpush (Exec.seq (Exec.block hset) hw) hpop
  refine ⟨unrecorded w, ?_, wrd, ?_, ?_, ?_, fun r hr => ?_, wn, wz, wc, wv, ?_⟩
  · refine cast (congrArg (fun T => Exec isa _ s T _) ?_) hex
    show _ ++ ([] ++ _) ++ [Leak.addr (State.addr w.sp)] = _
    rw [List.nil_append, wsp]; rfl
  · show w.wr.tail = _; rw [wwr]; rfl
  · show w.sp + _ = _; rw [wsp]; exact BitVec.sub_add_cancel _ _
  · show (w.setReg .r11 _).gpr .r11 = _; exact (RegUpd.gpr_setReg_self _ _ _).trans hlose
  · show (w.setReg .r11 _).gpr r = _; rw [RegUpd.gpr_setReg_of_ne _ _ hr, wgpr]
  · show lose w.mem (State.addr w.sp) 8 w.unknowns = _; rw [wsp, wmem, wunk]

end VG.Arm.Rec
