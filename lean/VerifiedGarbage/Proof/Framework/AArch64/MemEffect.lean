module

public import VerifiedGarbage.Proof.Framework.AArch64.Residue
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# What an instruction writes to memory (AArch64)

`exec_mem`: an instruction's run leaves the memory as its stores write it
(`stores`), each the bytes of a register (or zeros, from the zero register)
at the address of a base (a register or the stack pointer) and an offset,
read in the state before it;
every other instruction leaves the memory as it was.
-/

@[expose] public section

namespace VG.AArch64.MemEffect

open VG.AArch64

/-- The base of a store's address: a register, the stack pointer, or `n + m <<< k`
(`strR`). -/
inductive Base | reg (r : Reg) | sp | idx (n m : Reg) (k : Nat)
  deriving DecidableEq, Repr

/-- What a store writes: the low bytes of a general-purpose register, a vector
register, or zeros (the zero register). -/
inductive Src | gpr (r : Reg) | vec (v : VReg) | zero
  deriving DecidableEq, Repr

def Base.val (b : Base) (s : State) : Addr :=
  match b with
  | .reg r => s.gpr r
  | .sp => s.sp
  | .idx n m k => s.gpr n + s.gpr m <<< k

/-- The `n` bytes `src` writes, in `s`. -/
def Src.val (src : Src) (n : Nat) (s : State) : BitVec (8 * n) :=
  match src with
  | .gpr r => (s.gpr r).setWidth (8 * n)
  | .vec v => (s.v v).setWidth (8 * n)
  | .zero => 0

/-- The stores of an instruction: base, offset, bytes and source. -/
def stores : Instr → List (Base × Nat × Nat × Src)
  | .str sz t n off => [(.reg n, off, sz.bytes, .gpr t)]
  | .strb t n off => [(.reg n, off, 1, .gpr t)]
  | .strh t n off => [(.reg n, off, 2, .gpr t)]
  | .stp t1 t2 n off => [(.reg n, off, 8, .gpr t1), (.reg n, off + 8, 8, .gpr t2)]
  | .stp32 t1 t2 n off => [(.reg n, off, 4, .gpr t1), (.reg n, off + 4, 4, .gpr t2)]
  | .strz n off => [(.reg n, off, 8, .zero)]
  | .stpz n off => [(.reg n, off, 8, .zero), (.reg n, off + 8, 8, .zero)]
  | .strq t n off => [(.reg n, off, 16, .vec t)]
  | .stpq t1 t2 n off => [(.reg n, off, 16, .vec t1), (.reg n, off + 16, 16, .vec t2)]
  | .strSp t off => [(.sp, off, 8, .gpr t)]
  | .strSp32 t off => [(.sp, off, 4, .gpr t)]
  | .strbSp t off => [(.sp, off, 1, .gpr t)]
  | .stur ms t n imm9 => [(.reg n, (imm9.signExtend 64).toNat, ms.bytes, .gpr t)]
  | .strR ms t n m sc => [(.idx n m (if sc then ms.log else 0), 0, ms.bytes, .gpr t)]
  | .sturq t n imm9 => [(.reg n, (imm9.signExtend 64).toNat, 16, .vec t)]
  | .stpqPost t1 t2 n _ => [(.reg n, 0, 16, .vec t1), (.reg n, 16, 16, .vec t2)]
  | .strPost ms t n _ => [(.reg n, 0, ms.bytes, .gpr t)]
  | .strdR t n m sc => [(.idx n m (if sc then MemSize.log .x else 0), 0, 8, .vec t)]
  | .strdZr t n => [(.reg n, 0, 8, .vec t)]
  | .st1 t n | .st1Post t n | .st1PostR t n _ => [(.reg n, 0, 16, .vec t)]
  | .st1x4 t n | .st1x4Post t n => [(.reg n, 0, 16, .vec t), (.reg n, 16, 16, .vec t.succ),
      (.reg n, 32, 16, .vec t.succ.succ), (.reg n, 48, 16, .vec t.succ.succ.succ)]
  | _ => []

/-- The memory after the stores `l`, from `s`. -/
def writeAll (s : State) : List (Base × Nat × Nat × Src) → Mem → Mem
  | [], m => m
  | (b, off, n, src) :: l, m =>
    writeAll s l (m.write (b.val s + BitVec.ofNat 64 off) n (src.val n s))

theorem exec_mem {i : Instr} {s s' : State} (h : exec i s = some s') :
    s'.mem = writeAll s (stores i) s.mem := by
  by_cases hr : Residue.regOnly i = true
  · obtain ⟨-, -, hm⟩ := Residue.exec_regOnly hr h
    rw [hm]
    cases i <;> first | rfl | cases hr
  · cases i <;> first | exact absurd rfl hr | clear hr
    case str sz t n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, State.store, addr] at h
      obtain ⟨a, ha, h⟩ := h
      split at ha <;> [skip; cases ha]
      obtain rfl := Option.some.inj ha
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val, State.read]
      congr 1
      cases sz <;> first | rfl | simp | (rw [BitVec.setWidth_setWidth_of_le _ (by decide)])
    case strb t n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, State.store, addr] at h
      obtain ⟨a, ha, h⟩ := h
      split at ha <;> [skip; cases ha]
      obtain rfl := Option.some.inj ha
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val, State.read]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
    case strh t n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, State.store, addr] at h
      obtain ⟨a, ha, h⟩ := h
      split at ha <;> [skip; cases ha]
      obtain rfl := Option.some.inj ha
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val, State.read]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
    case stur ms t n imm9 | sturq t n imm9 | strR ms t n m sc | strdR t n m sc | strdZr t n | st1 t n =>
      simp only [reduceExec, State.store] at h
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val, State.read, addrR, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.add_zero]
    case stpqPost t1 t2 n off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [State.store] at hu hw
      split at hu <;> [skip; cases hu]
      obtain rfl := Option.some.inj hu
      split at hw <;> [skip; cases hw]
      obtain rfl := Option.some.inj hw
      simp only [stores, writeAll, Base.val, Src.val, BitVec.setWidth_eq, BitVec.add_zero]
      rfl
    case strPost ms t n off =>
      obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
      obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [State.store] at hu
      split at hu <;> cases hu
      simp only [stores, writeAll, Base.val, Src.val, State.read, State.write, BitVec.setWidth_eq, BitVec.add_zero]
    case st1Post t n | st1PostR t n m =>
      obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [State.store] at hu
      split at hu <;> cases hu
      simp only [stores, writeAll, Base.val, Src.val, State.write, BitVec.setWidth_eq, BitVec.add_zero]
    case st1x4 t n =>
      obtain ⟨_, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h
      simp only [State.store] at h₁ h₂ h₃ h₄
      split at h₁ <;> cases h₁
      split at h₂ <;> cases h₂
      split at h₃ <;> cases h₃
      split at h₄ <;> cases h₄
      simp only [stores, writeAll, Base.val, Src.val, BitVec.setWidth_eq, BitVec.add_zero]
      rfl
    case st1x4Post t n =>
      obtain ⟨_, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, h₃, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, h₄, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [State.store] at h₁ h₂ h₃ h₄
      split at h₁ <;> cases h₁
      split at h₂ <;> cases h₂
      split at h₃ <;> cases h₃
      split at h₄ <;> cases h₄
      simp only [stores, writeAll, Base.val, Src.val, State.write, BitVec.setWidth_eq, BitVec.add_zero]
      rfl
    case ldrdPost t n off =>
      obtain ⟨_, rfl⟩ := exec_ldrdPost_eq h
      simp [stores, writeAll, State.write, State.setV]
    case ld1PostR t n m =>
      obtain ⟨_, rfl⟩ := exec_ld1PostR_eq h
      simp [stores, writeAll, State.write, State.setV]
    case ld1rPost t n =>
      obtain ⟨_, rfl⟩ := exec_ld1rPost_eq h
      simp [stores, writeAll, State.write, State.setV]
    case ld1x4Post t n =>
      obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq h
      simp [stores, writeAll, State.write, State.setV]
    case ld1x4 t n =>
      obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq h
      simp [stores, writeAll, State.setV]
    case ldrPost ms t n off =>
      obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq h
      simp [stores, writeAll, State.write]
    case ldpPost t1 t2 n off =>
      obtain ⟨_, _, rfl⟩ := exec_ldpPost_eq h
      simp [stores, writeAll, State.write]
    case ldpqPost t1 t2 n off =>
      obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq h
      simp [stores, writeAll, State.write, State.setV]
    case ld1Post t n =>
      obtain ⟨_, rfl⟩ := exec_ld1Post_eq h
      simp [stores, writeAll, State.write, State.setV]
    case strz n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, State.store, addr] at h
      obtain ⟨a, ha, h⟩ := h
      split at ha <;> [skip; cases ha]
      obtain rfl := Option.some.inj ha
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val]
    case stpz n off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [State.store] at hu h
      split at hu <;> [skip; cases hu]
      obtain rfl := Option.some.inj hu
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val]
      rw [show s.gpr n + BitVec.ofNat 64 off + 8 = s.gpr n + BitVec.ofNat 64 (off + 8) by
        rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
    case strq t n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, State.store, addr] at h
      obtain ⟨a, ha, h⟩ := h
      split at ha <;> [skip; cases ha]
      obtain rfl := Option.some.inj ha
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp [stores, writeAll, Base.val, Src.val]
    case strSp t off | strbSp t off | strSp32 t off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      simp only [State.store] at h
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp [stores, writeAll, Base.val, Src.val, State.read]
    case stp t1 t2 n off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [State.store] at hu h
      split at hu <;> [skip; cases hu]
      obtain rfl := Option.some.inj hu
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val, State.read, BitVec.setWidth_eq]
      rw [show s.gpr n + BitVec.ofNat 64 off + 8 = s.gpr n + BitVec.ofNat 64 (off + 8) by
        rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
    case stp32 t1 t2 n off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [State.store] at hu h
      split at hu <;> [skip; cases hu]
      obtain rfl := Option.some.inj hu
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val, State.read, BitVec.setWidth_eq]
      rw [show s.gpr n + BitVec.ofNat 64 off + 4 = s.gpr n + BitVec.ofNat 64 (off + 4) by
        rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
    case stpq t1 t2 n off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [State.store] at hu h
      split at hu <;> [skip; cases hu]
      obtain rfl := Option.some.inj hu
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp only [stores, writeAll, Base.val, Src.val, BitVec.setWidth_eq]
      rw [show s.gpr n + BitVec.ofNat 64 off + 16 = s.gpr n + BitVec.ofNat 64 (off + 16) by
        rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
    case ldr sz t n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, -, v, -, rfl⟩ := h
      simp [stores, writeAll, State.write]
    case ldrb t n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, -, v, -, rfl⟩ := h
      simp [stores, writeAll, State.write]
    case ldrh t n off | ldrsh t n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, -, v, -, rfl⟩ := h
      simp [stores, writeAll, State.write]
    case ldurh t n imm9 | ldur ms t n imm9 | ldrR ms t n m sc | ldrshR t n m =>
      simp only [reduceExec] at h
      obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [stores, writeAll, State.write]
    case ldrq t n off | ldrd t n off =>
      simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, -, v, -, rfl⟩ := h
      simp [stores, writeAll, State.setV]
    case ldurq t n imm9 | ldrdR t n m sc | ld1 t n =>
      simp only [reduceExec] at h
      obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [stores, writeAll, State.setV]
    case ldrSp t off | ldrbSp t off | ldrSp32 t off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [stores, writeAll, State.write]
    case ldp t1 t2 n off | ldp32 t1 t2 n off | ldpSp t1 t2 off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [stores, writeAll, State.write]
    case ldpq t1 t2 n off =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [stores, writeAll, State.setV]
    case ldrqTbl t n off name ws =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp [stores, writeAll, State.setV]
    case ldrTbl sz t n off name ws =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      simp [stores, writeAll, State.write]
    case ccmp sz n imm nzcv cond | ccmpR sz n m nzcv cond =>
      simp only [reduceExec] at h
      split at h <;> [skip; cases h]
      obtain rfl := Option.some.inj h
      split <;> simp [stores, writeAll, State.flagsAdd]
    case adrSym d name =>
      simp only [reduceExec] at h
      obtain rfl := Option.some.inj h
      simp [stores, writeAll, State.write]
    all_goals simp only [reduceExec] at h; cases h

end VG.AArch64.MemEffect
