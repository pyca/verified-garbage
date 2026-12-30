module

public import VerifiedGarbage.Proof.Argon2.AArch64.FillCompressCall
public import VerifiedGarbage.Impl.Argon2.AArch64.FillCompress
public import VerifiedGarbage.Proof.Argon2.AArch64.DivideStep
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Argon2.AArch64.Instructions
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Argon2.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Impl.Argon2.AArch64.BlockAddress
public import VerifiedGarbage.Impl.Argon2.AArch64.Instructions
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Argon2.AArch64.Compress

/-! ### `Argon2.AArch64.BlockAddress`, which the modules that import this one used -/

section

/-! ### `Argon2.AArch64.MemoryInitScale`, which this module and modules that import it used -/

section

/-! # Fixed scaling by public powers of two on ARM64 -/

@[expose] public section

namespace VG.Proof.Argon2.AArch64.MemoryInit
open VG VG.AArch64 VG.Impl.Argon2.AArch64

structure Scaled (s t : State) (r : Reg) (n : Nat) : Prop where
  value : t.gpr r = s.gpr r * BitVec.ofNat 64 (2 ^ n)
  other : ∀ q, q ≠ r → q ≠ .x15 → t.gpr q = s.gpr q
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem double_ok (s : State) (r : Reg) :
    WP isa (.block (Instructions.add r r)) s fun t =>
      t.gpr r = s.gpr r + s.gpr r ∧
      (∀ q, q ≠ r → q ≠ .x15 → t.gpr q = s.gpr q) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  apply WP.of_runBlock
  simp only [Instructions.add, Instructions.mark, Instructions.mov,
    List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
    exec, State.read, Size.bits, BitVec.setWidth_eq,
    show 0 < 4096 from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun q hq hq' => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [RegUpd.gpr_write, ite_true, BitVec.setWidth_eq, BitVec.add_zero, ite_self]
  · simp only [RegUpd.gpr_write, hq, hq', ite_false]

theorem scale_ok (s : State) (r : Reg) (n : Nat) :
    WP isa (.block (List.replicate n (Instructions.add r r)).flatten) s
      fun t => Scaled s t r n := by
  induction n generalizing s with
  | zero =>
    exact WP.block_nil ⟨by rw [Nat.pow_zero]; exact (BitVec.mul_one _).symm,
      fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rw [WP.block_append_iff]
    refine (double_ok s r).mono ?_
    rintro a ⟨value, other, mem, rd, wr, sp⟩
    refine (ih a).mono ?_
    intro t ht
    refine ⟨?_, fun q hq hq' => (ht.other q hq hq').trans (other q hq hq'),
      ht.mem.trans mem, ht.rd.trans rd, ht.wr.trans wr, ht.sp.trans sp⟩
    rw [ht.value, value, ← BitVec.mul_two, Nat.pow_succ, BitVec.ofNat_mul,
      BitVec.mul_assoc]
    exact congrArg (fun v => s.gpr r * v) (BitVec.mul_comm _ _)
end VG.Proof.Argon2.AArch64.MemoryInit

end

end

/-! Fault-free matrix pointer calculation, with no memory accesses. -/

@[expose] public section

namespace VG.Proof.Argon2.AArch64.BlockAddress

open VG VG.AArch64 VG.Impl.Argon2.AArch64.BlockAddress
open VG.Impl.Argon2.AArch64

theorem flatten_ok (s : State) : WP isa (.block flatten) s fun t =>
    t.gpr .x8 = s.gpr .x8 * s.gpr .x20 + s.gpr .x3 ∧
    Divide.Keeps [.x8, .x2, .x15] s t := by
  apply WP.of_runBlock
  simp only [flatten, Instructions.mul, Instructions.add, Instructions.mark, Instructions.mov,
    List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
    runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    RegUpd.gpr_write, Size.bits, BitVec.setWidth_eq,
    show 0 < 4096 from by decide, BitVec.add_zero,
    reduceCtorEq, ite_true, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ?_⟩
  constructor
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]
  all_goals rfl

theorem scale_ok (s : State) : WP isa (.block scale) s fun t =>
    t.gpr .x8 = s.gpr .x8 * 1024 ∧ Divide.Keeps [.x8, .x15] s t := by
  apply WP.of_runBlock
  simp only [scale, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    RegUpd.gpr_write, Size.bits, BitVec.setWidth_eq, show 10 < 64 from by decide,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨by rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl, ?_⟩
  constructor
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, ite_false]
  all_goals rfl

theorem base_ok (s : State) : WP isa (.block ([Instructions.add .x8 .x4].flatten)) s fun t =>
    t.gpr .x8 = s.gpr .x8 + s.gpr .x4 ∧ Divide.Keeps [.x8, .x15] s t := by
  apply WP.of_runBlock
  simp only [Instructions.add, Instructions.mark, Instructions.mov,
    List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
    runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    RegUpd.gpr_write, Size.bits, BitVec.setWidth_eq,
    show 0 < 4096 from by decide, BitVec.add_zero,
    reduceCtorEq, ite_true, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ?_⟩
  constructor
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]
  all_goals rfl

theorem code_ok (s : State) : WP isa code s fun t =>
    t.gpr .x8 = (s.gpr .x8 * s.gpr .x20 + s.gpr .x3) * 1024 + s.gpr .x4 ∧
    Divide.Keeps [.x8, .x2, .x15] s t := by
  unfold code
  refine WP.seq ((flatten_ok s).mono ?_)
  rintro a ⟨flat, ka⟩
  refine WP.seq ((scale_ok a).mono ?_)
  rintro b ⟨scaled, kb⟩
  refine (base_ok b).mono ?_
  rintro t ⟨result, kt⟩
  refine ⟨?_, ka.trans ((kb.mono (by decide)).trans (kt.mono (by decide)))⟩
  rw [result, scaled, flat, kb.regs .x4 (by decide), ka.regs .x4 (by decide)]

theorem code_nat_ok (s : State) (lane column q : Nat)
    (hl : s.gpr .x8 = BitVec.ofNat 64 lane)
    (hc : s.gpr .x3 = BitVec.ofNat 64 column)
    (hq : s.gpr .x20 = BitVec.ofNat 64 q) :
    WP isa code s fun t =>
      t.gpr .x8 = s.gpr .x4 + BitVec.ofNat 64 ((lane * q + column) * 1024) ∧
      Divide.Keeps [.x8, .x2, .x15] s t := by
  refine (code_ok s).mono ?_
  rintro t ⟨h, k⟩
  refine ⟨?_, k⟩
  rw [h, hl, hc, hq, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  change BitVec.ofNat 64 (lane * q + column) * BitVec.ofNat 64 1024 + s.gpr .x4 = _
  rw [← BitVec.ofNat_mul, BitVec.add_comm]

end VG.Proof.Argon2.AArch64.BlockAddress

end

end


/-! Compression into the current cell, from the frame and the allocations. -/

@[expose] public section

namespace VG.Proof.Argon2.AArch64.FillCompress

open VG VG.AArch64 VG.Spec.Argon2 VG.Impl.Argon2.AArch64.FillCompress
open VG.Impl.Argon2.AArch64

def work (s : State) : Addr := s.mem.readW (off (s.gpr .x19) 248) 64

def pass (s : State) : Addr := s.mem.readW (off (s.gpr .x19) 0) 64

/-- The arguments of G, set up by `args`. -/
structure Args (s t : State) : Prop where
  output : t.gpr .x2 = s.gpr .x6
  scratch : t.gpr .x3 = work s
  counter : t.gpr .x4 = pass s
  keeps : Divide.Keeps [.x2, .x3, .x4] s t

theorem args_ok (s : State) (hr : ∀ d ∈ [0, 248], InRegions (s.rd ++ s.wr) (off (s.gpr .x19) d) 8) :
    WP isa (.block args) s (Args s) := by
  simp only [args, List.flatten_cons, List.flatten_nil, List.append_nil]
  apply WP.block_append
  refine (Instructions.mov_ok s .x2 .x6).mono ?_
  rintro a ⟨output, ka⟩
  have bp := ka.regs .x19 (by decide)
  apply WP.block_append
  refine (Instructions.load_ok a .x3 .x19 248 (by decide) (by decide) (by
    rw [ka.rd, ka.wr, bp]; exact hr 248 (by simp))).mono ?_
  rintro b ⟨scratch, kb⟩
  have bp' := (kb.regs .x19 (by decide)).trans bp
  refine (Instructions.load_ok b .x4 .x19 0 (by decide) (by decide) (by
    rw [kb.rd, kb.wr, ka.rd, ka.wr, bp']; exact hr 0 (by simp))).mono ?_
  rintro t ⟨counter, kt⟩
  refine ⟨(kt.regs .x2 (by decide)).trans ((kb.regs .x2 (by decide)).trans output),
    (kt.regs .x3 (by decide)).trans ?_, ?_,
    (ka.mono (by decide)).trans ((kb.mono (by decide)).trans (kt.mono (by decide)))⟩
  · rw [scratch, bp, ka.mem]; rfl
  · rw [counter, bp', kb.mem, ka.mem]; rfl

structure Ready (s : State) : Prop where
  frameRead : ∀ d ∈ [0, 248], InRegions (s.rd ++ s.wr) (off (s.gpr .x19) d) 8
  leftRead : Covers [⟨s.gpr .x0, 1024⟩] (s.rd ++ s.wr)
  rightRead : Covers [⟨s.gpr .x1, 1024⟩] (s.rd ++ s.wr)
  destinationWrite : Covers [⟨s.gpr .x6, 1024⟩] s.wr
  workWrite : Covers [⟨work s, 4096⟩] s.wr
  leftWork : (⟨s.gpr .x0, 1024⟩ : Region).Disjoint ⟨work s, 4096⟩
  rightWork : (⟨s.gpr .x1, 1024⟩ : Region).Disjoint ⟨work s, 4096⟩
  destinationWork : (⟨s.gpr .x6, 1024⟩ : Region).Disjoint ⟨work s, 4096⟩
  leftDestination : s.gpr .x0 = s.gpr .x6 ∨ (⟨s.gpr .x0, 1024⟩ : Region).Disjoint ⟨s.gpr .x6, 1024⟩
  rightDestination : s.gpr .x1 = s.gpr .x6 ∨ (⟨s.gpr .x1, 1024⟩ : Region).Disjoint ⟨s.gpr .x6, 1024⟩
  stackLeft : (below s.sp 8).Disjoint ⟨s.gpr .x0, 1024⟩
  stackRight : (below s.sp 8).Disjoint ⟨s.gpr .x1, 1024⟩
  stackDestination : (below s.sp 8).Disjoint ⟨s.gpr .x6, 1024⟩
  stackWork : (below s.sp 8).Disjoint ⟨work s, 4096⟩

theorem Args.call_ready {s t : State} (a : Args s t) (h : Ready s) : CallReady t := by
  have left : t.gpr .x0 = s.gpr .x0 := a.keeps.regs .x0 (by decide)
  have right : t.gpr .x1 = s.gpr .x1 := a.keeps.regs .x1 (by decide)
  constructor
  all_goals simp only [left, right, a.output, a.scratch, a.keeps.rd, a.keeps.wr, a.keeps.sp]
  · exact h.leftRead
  · exact h.rightRead
  · exact h.destinationWrite
  · exact h.workWrite
  · exact h.leftWork
  · exact h.rightWork
  · exact h.destinationWork
  · exact h.leftDestination
  · exact h.rightDestination
  · exact h.stackLeft
  · exact h.stackRight
  · exact h.stackDestination
  · exact h.stackWork

def writes (s : State) : List Region := [⟨s.gpr .x6, 1024⟩, ⟨work s, 4096⟩, below s.sp 8]

structure Done (s t : State) : Prop where
  block : blockAt t.mem (s.gpr .x6) = update (pass s)
    (Spec.Argon2.compress (blockAt s.mem (s.gpr .x0)) (blockAt s.mem (s.gpr .x1))) (blockAt s.mem (s.gpr .x6))
  regs : ∀ r ∈ loopRegs, t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  frame : Frame (writes s) s.mem t.mem

theorem code_ok (s : State) (h : Ready s) : WP isa code s (Done s) := by
  unfold code
  refine WP.seq ((args_ok s h.frameRead).mono fun a args => ?_)
  refine (call_ok _ a (args.call_ready h)).mono fun t called => ?_
  have result := called.result
  have frame := called.frame
  rw [args.output, args.counter, args.keeps.regs .x0 (by decide), args.keeps.regs .x1 (by decide), args.keeps.mem] at result
  rw [args.output, args.scratch, args.keeps.sp, args.keeps.mem] at frame
  refine ⟨result, fun r hr => (called.regs r hr).trans (args.keeps.regs r ?_), called.rd.trans args.keeps.rd,
    called.wr.trans args.keeps.wr, called.sp.trans args.keeps.sp, frame⟩
  revert r
  decide

theorem block_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m')
    (p : Addr) (sep : ∀ r ∈ rs, (⟨p, 1024⟩ : Region).Disjoint r) :
    blockAt m' p = blockAt m p := by
  apply Vector.ext
  intro i hi
  have read : m'.readW (off p (8 * i)) 64 = m.readW (off p (8 * i)) 64 :=
    hf.readW (r := ⟨p, 1024⟩) (Offset.contains_base p (by omega_using [hi]) (by omega_using [hi])) sep (by decide)
  rw [← blockAt_get m' p ⟨i, hi⟩, ← blockAt_get m p ⟨i, hi⟩] at read
  exact read

end VG.Proof.Argon2.AArch64.FillCompress
