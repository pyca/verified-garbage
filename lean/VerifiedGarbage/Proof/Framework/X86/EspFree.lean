module

public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.X86.Isa

/-!
# x86 (32-bit): code that never reads or writes `esp`

Code that never names `esp` (`progEspFree`: no call or frame, and no
instruction with `esp` as an operand or a memory operand's base) runs alike
from two states that differ only in `esp`, and leaks the same addresses
(`Exec.setEsp`). A proof of such code from a state with more stack apart
from its working space (`Scr`) thus holds from one with less, where the code
uses none: `WP.of_setEsp`.
-/

@[expose] public section

namespace VG.X86

/-- `src` never reads `esp`. -/
def Src.espFree : Src → Bool
  | .reg r => r != .esp
  | .imm _ => true
  | .mem m => m.base != .esp

/-- The instruction never reads or writes `esp`: one of the integer
instructions of the inversions, with no operand `esp`. -/
def Instr.espFree : Instr → Bool
  | .mov d src => d != .esp && src.espFree
  | .store m r => m.base != .esp && r != .esp
  | .alu _ d src => d != .esp && src.espFree
  | .shift _ d _ => d != .esp
  | .mul r => r != .esp
  | _ => false

/-- The code calls nothing, pushes no frame, and no instruction of it reads
or writes `esp` (`Instr.espFree`). -/
def progEspFree : Prog isa → Bool
  | .block is => is.all Instr.espFree
  | .seq a b => progEspFree a && progEspFree b
  | .ite _ a b => progEspFree a && progEspFree b
  | .loop b _ => progEspFree b
  | _ => false

namespace EspFree

variable (v : BitVec 32)

theorem setReg_comm (s : State) {d : Reg} (hd : d ≠ .esp) (x : BitVec 32) :
    (s.setReg .esp v).setReg d x = (s.setReg d x).setReg .esp v := by
  simp only [State.setReg, State.mk.injEq, and_true]
  funext r
  by_cases h₁ : r = d
  · subst h₁; simp [hd]
  · simp [h₁]

theorem setFlags_comm (s : State) (cf of zf sf : Option Bool) :
    (s.setReg .esp v).setFlags cf of zf sf = (s.setFlags cf of zf sf).setReg .esp v := rfl

theorem arithFlags_comm (s : State) (r : BitVec 32) (c o : Bool) :
    arithFlags (s.setReg .esp v) r c o = (arithFlags s r c o).setReg .esp v := rfl

theorem cf_eq (s : State) : (s.setReg .esp v).cf = s.cf := rfl

theorem gpr_of_ne (s : State) {r : Reg} (h : r ≠ .esp) : (s.setReg .esp v).gpr r = s.gpr r := by
  simp [State.setReg, h]

theorem ea_eq (s : State) {m : MemOp} (h : m.base ≠ .esp) : (s.setReg .esp v).ea m = s.ea m := by
  simp only [State.ea, gpr_of_ne v s h]

theorem readSrc_eq (s : State) {src : Src} (h : src.espFree = true) :
    readSrc (s.setReg .esp v) src = readSrc s src := by
  cases src with
  | reg r =>
    simp only [Src.espFree, bne_iff_ne, ne_eq] at h
    simp only [readSrc, gpr_of_ne v s h]
  | imm _ => rfl
  | mem m =>
    simp only [Src.espFree, bne_iff_ne, ne_eq] at h
    simp only [readSrc, ea_eq v s h]; rfl

theorem srcAddrs_eq (s : State) {src : Src} (h : src.espFree = true) :
    srcAddrs (s.setReg .esp v) src = srcAddrs s src := by
  cases src with
  | reg _ | imm _ => rfl
  | mem m =>
    simp only [Src.espFree, bne_iff_ne, ne_eq] at h
    simp only [srcAddrs, ea_eq v s h]

theorem addrs_eq {i : Instr} (h : i.espFree = true) (s : State) :
    addrs i (s.setReg .esp v) = addrs i s := by
  cases i
  case mov d src =>
    simp only [Instr.espFree, Bool.and_eq_true] at h
    exact srcAddrs_eq v s h.2
  case alu op d src =>
    simp only [Instr.espFree, Bool.and_eq_true] at h
    exact srcAddrs_eq v s h.2
  case store m r =>
    simp only [Instr.espFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [addrs, ea_eq v s h.1]
  case shift => rfl
  case mul => rfl
  all_goals simp [Instr.espFree] at h

theorem execAlu_eq {op : AluOp} {d : Reg} {src : Src} (hd : d ≠ .esp) (hs : src.espFree = true)
    (s : State) :
    execAlu op d src (s.setReg .esp v) = (execAlu op d src s).map (·.setReg .esp v) := by
  simp only [execAlu, readSrc_eq v s hs, gpr_of_ne v s hd]
  cases readSrc s src with
  | none => rfl
  | some b =>
    cases op <;> simp only [Option.bind_some, Option.map_some, Option.map_map, arithFlags_comm,
      setReg_comm _ _ hd, cf_eq] <;> first
      | rfl
      | (cases s.cf <;> rfl)

theorem execShift_eq {op : ShiftOp} {d : Reg} {n : Nat} (hd : d ≠ .esp) (s : State) :
    execShift op d n (s.setReg .esp v) = (execShift op d n s).map (·.setReg .esp v) := by
  simp only [execShift, gpr_of_ne v s hd]
  split
  · cases op <;> simp only [Option.map_some, setFlags_comm, setReg_comm _ _ hd] <;> rfl
  · rfl

theorem execMul_eq {r : Reg} (hr : r ≠ .esp) (s : State) :
    execMul r (s.setReg .esp v) = (execMul r s).setReg .esp v := by
  simp only [execMul, gpr_of_ne v s hr, gpr_of_ne v s (show Reg.eax ≠ .esp by decide), setFlags_comm,
    setReg_comm _ _ (show Reg.eax ≠ .esp by decide), setReg_comm _ _ (show Reg.edx ≠ .esp by decide)]

theorem exec_eq {i : Instr} (h : i.espFree = true) (s : State) :
    exec i (s.setReg .esp v) = (exec i s).map (·.setReg .esp v) := by
  cases i
  case mov d src =>
    simp only [Instr.espFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [exec, readSrc_eq v s h.2, Option.map_map]
    cases readSrc s src <;> simp only [Option.map_none, Option.map_some, Function.comp_apply,
      setReg_comm _ _ h.1]
  case store m r =>
    simp only [Instr.espFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [exec, ea_eq v s h.1, gpr_of_ne v s h.2, State.store32]
    by_cases hi : InRegions s.wr (s.ea m) 4
    · simp only [show (s.setReg .esp v).wr = s.wr from rfl, hi, ↓reduceIte, Option.map_some]; rfl
    · simp only [show (s.setReg .esp v).wr = s.wr from rfl, hi, ↓reduceIte, Option.map_none]
  case alu op d src =>
    simp only [Instr.espFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact execAlu_eq v h.1 h.2 s
  case shift op d n =>
    simp only [Instr.espFree, bne_iff_ne, ne_eq] at h
    exact execShift_eq v h s
  case mul r =>
    simp only [Instr.espFree, bne_iff_ne, ne_eq] at h
    simp only [exec, Option.map_some, execMul_eq v h]
  all_goals simp [Instr.espFree] at h

theorem execBlock_eq {is : List Instr} (h : is.all Instr.espFree = true) (s : State) :
    execBlock isa is (s.setReg .esp v) = (execBlock isa is s).map fun p => (p.1.setReg .esp v, p.2) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [execBlock]
    rw [exec_eq v h.1, addrs_eq v h.1]
    cases exec i s with
    | none => rfl
    | some s₁ =>
      simp only [Option.map_some, ih h.2, Option.map_map]
      rfl

theorem eval_eq (c : Cond) (s : State) : eval c (s.setReg .esp v) = eval c s := by
  cases c <;> rfl

end EspFree

open EspFree in
/-- Code that never names `esp` runs from a state with `esp` set to any
value as from the state, to its end state with `esp` set alike. -/
theorem Exec.setEsp {c : Prog isa} {s s' : State} {t : List Leak} (hc : progEspFree c = true)
    (h : Exec isa c s t s') (v : BitVec 32) : Exec isa c (s.setReg .esp v) t (s'.setReg .esp v) := by
  induction h with
  | block hb =>
    refine .block ?_
    rw [execBlock_eq v hc, hb]; rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [progEspFree, Bool.and_eq_true] at hc
    exact .seq (ih₁ hc.1) (ih₂ hc.2)
  | iteT he _ ih =>
    simp only [progEspFree, Bool.and_eq_true] at hc
    exact .iteT (by change eval _ _ = _; rw [eval_eq]; exact he) (ih hc.1)
  | iteF he _ ih =>
    simp only [progEspFree, Bool.and_eq_true] at hc
    exact .iteF (by change eval _ _ = _; rw [eval_eq]; exact he) (ih hc.2)
  | loopExit _ he ih =>
    exact .loopExit (ih hc) (by change eval _ _ = _; rw [eval_eq]; exact he)
  | loopNext _ he _ ih₁ ih₂ =>
    exact .loopNext (ih₁ hc) (by change eval _ _ = _; rw [eval_eq]; exact he) (ih₂ hc)
  | call | frame | icall | icallNext => simp [progEspFree] at hc

/-- A run of code that never names `esp`, from `s`, proven from the state
with `esp` set to `v` (where, say, more stack is apart from the working
space): its end states, with `esp` as `s` has it. -/
theorem WP.of_setEsp {c : Prog isa} {s : State} {Q : State → Prop} (hc : progEspFree c = true) (v : BitVec 32)
    (h : WP isa c (s.setReg .esp v) fun u => Q (u.setReg .esp (s.gpr .esp))) : WP isa c s Q := by
  obtain ⟨t, u, he, hq⟩ := h
  have e : (s.setReg .esp v).setReg .esp (s.gpr .esp) = s := by
    simp only [State.setReg]
    congr 1
    funext r
    by_cases hr : r = .esp
    · subst hr; simp
    · simp [hr]
  exact ⟨t, _, e ▸ Exec.setEsp hc he (s.gpr .esp), hq⟩

end VG.X86
