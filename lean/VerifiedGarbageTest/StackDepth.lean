module

import VerifiedGarbage.TCB.Rust
meta import VerifiedGarbage.TCB.Rust
import VerifiedGarbageTest.RenderOnly
meta import VerifiedGarbageTest.RenderOnly
import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.TCB.Arm.Print
meta import VerifiedGarbage.TCB.Arm.Print
import VerifiedGarbage.TCB.PPC64LE.Print
meta import VerifiedGarbage.TCB.PPC64LE.Print
import VerifiedGarbage.TCB.RISCV64.Print
meta import VerifiedGarbage.TCB.RISCV64.Print
import VerifiedGarbage.TCB.X86.Print
meta import VerifiedGarbage.TCB.X86.Print
import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.TCB.AArch64.Target
meta import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.TCB.Arm.Target
meta import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.TCB.RISCV64.Target
meta import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.TCB.X86.Target
meta import VerifiedGarbage.TCB.X86.Target
import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86_64.Framed
meta import VerifiedGarbage.Proof.Framework.X86_64.Framed

/-!
# The stack a function's calls and frames take (`Rust.checkStack`, #6397)
and how far apart they access it (`Rust.checkProbes`)

A contract is for an implementation whose calls and frames take at most some
bytes of stack (`Sig.contract`'s `stack`): no buffer overlaps those bytes, and
the documentation says so. The proof does not see that they do: an x86-64
function that calls another and is proven for the stack of its frame alone
(`verified`) may store the return address over one of its buffers. The emitter
refuses it.

Nor does it see a guard page below the stack: code whose frames together are
larger, and that accesses none of them in between, may reach past it. The
printers access each frame as it is taken, and the emitter checks that they
do.
-/

namespace VG.Test.StackDepth
open VG

/-! ## What a push takes: how far it moves the stack pointer down

At most its bytes (`Emitter.frameBytes`): exactly, but for a frame whose size
is in a register (`allocDyn`), whose bytes are those of the largest it may
push. -/

theorem x86_64_push {i : X86_64.Instr} {s s' : X86_64.State} (h : X86_64.push i s = some s') :
    ∃ n ≤ X86_64.emitter.frameBytes i, s'.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 n := by
  have regs : ∀ (rs : List X86_64.Reg) (s : X86_64.State),
      (X86_64.pushRegs s rs).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) := by
    intro rs
    induction rs with
    | nil => intro s; simp [X86_64.pushRegs]
    | cons r rs ih =>
      intro s
      rw [X86_64.pushRegs, ih, List.length_cons, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add,
        ← BitVec.sub_sub]
      rfl
  cases i <;> simp only [X86_64.push, reduceCtorEq] at h
  all_goals
    split at h <;> cases h
  · exact ⟨_, Nat.le_refl _, regs _ _⟩
  · exact ⟨_, Nat.le_refl _, rfl⟩
  · rename_i hc
    exact ⟨_, Nat.add_le_add_right hc.2.1 _, rfl⟩

theorem x86_push {i : X86.Instr} {s s' : X86.State} (h : X86.push i s = some s') :
    ∃ n ≤ X86.emitter.frameBytes i, s'.gpr .esp = s.gpr .esp - BitVec.ofNat 32 n := by
  have regs : ∀ (rs : List X86.Reg) (s : X86.State),
      (X86.pushRegs s rs).gpr .esp = s.gpr .esp - BitVec.ofNat 32 (4 * rs.length) := by
    intro rs
    induction rs with
    | nil => intro s; simp [X86.pushRegs]
    | cons r rs ih =>
      intro s
      rw [X86.pushRegs, ih, List.length_cons, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add,
        ← BitVec.sub_sub]
      rfl
  cases i <;> simp only [X86.push, reduceCtorEq] at h
  all_goals
    split at h <;> cases h
  all_goals first
    | exact ⟨_, Nat.le_refl _, regs _ _⟩
    | exact ⟨_, Nat.le_refl _, rfl⟩
    | exact ⟨_, Nat.le_refl _, (BitVec.sub_zero _).symm⟩
    | (rename_i hd; exact ⟨_, Nat.le_refl _, ite_eq_right (Ne.symm hd.1)⟩)
    | (rename_i hc; exact ⟨_, Nat.add_le_add_right hc.2.1 _, rfl⟩)

theorem aarch64_push {i : AArch64.Instr} {s s' : AArch64.State} (h : AArch64.push i s = some s') :
    ∃ n ≤ AArch64.emitter.frameBytes i, s'.sp = s.sp - BitVec.ofNat 64 n := by
  cases i <;> simp only [AArch64.push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals first
    | exact ⟨_, Nat.le_refl _, rfl⟩
    | exact ⟨0, Nat.zero_le _, (BitVec.sub_zero _).symm⟩
    | (rename_i hc; exact ⟨_, Nat.add_le_add_right hc.2.1 _, rfl⟩)

theorem arm_push {i : Arm.Instr} {s s' : Arm.State} (h : Arm.push i s = some s') :
    ∃ n ≤ Arm.emitter.frameBytes i, s'.sp = s.sp - BitVec.ofNat 32 n := by
  cases i <;> simp only [Arm.push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals first
    | exact ⟨_, Nat.le_refl _, rfl⟩
    | (rename_i hc; exact ⟨_, Nat.add_le_add_right hc.2.1 _, rfl⟩)

theorem riscv64_push {i : RISCV64.Instr} {s s' : RISCV64.State} (h : RISCV64.push i s = some s') :
    ∃ n ≤ RISCV64.emitter.frameBytes i, s'.sp = s.sp - BitVec.ofNat 64 n := by
  cases i <;> simp only [RISCV64.push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals first
    | exact ⟨_, Nat.le_refl _, rfl⟩
    | (rename_i hc; exact ⟨_, Nat.add_le_add_right hc.2.1 _, rfl⟩)

theorem ppc64le_push {i : PPC64LE.Instr} {s s' : PPC64LE.State} (h : PPC64LE.push i s = some s') :
    ∃ n ≤ PPC64LE.emitter.frameBytes i, s'.sp = s.sp - BitVec.ofNat 64 n := by
  cases i <;> simp only [PPC64LE.push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals first
    | exact ⟨_, Nat.le_refl _, rfl⟩
    | (rename_i hc; exact ⟨_, Nat.add_le_add_right hc.2.1 _, rfl⟩)

/-! ## What a call takes: how far it moves the stack pointer down -/

theorem x86_64_call {s s' : X86_64.State} (h : X86_64.call s = some s') :
    s'.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 X86_64.emitter.callBytes := by cases h; rfl

theorem x86_call {s s' : X86.State} (h : X86.call s = some s') :
    s'.gpr .esp = s.gpr .esp - BitVec.ofNat 32 X86.emitter.callBytes := by cases h; rfl

theorem aarch64_call {s s' : AArch64.State} (h : AArch64.call s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 AArch64.emitter.callBytes := by
  cases h; exact (BitVec.sub_zero _).symm

theorem arm_call {s s' : Arm.State} (h : Arm.call s = some s') :
    s'.sp = s.sp - BitVec.ofNat 32 Arm.emitter.callBytes := by
  cases h; exact (BitVec.sub_zero _).symm

theorem riscv64_call {s s' : RISCV64.State} (h : RISCV64.call s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 RISCV64.emitter.callBytes := by
  cases h; exact (BitVec.sub_zero _).symm

theorem ppc64le_call {s s' : PPC64LE.State} (h : PPC64LE.call s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 PPC64LE.emitter.callBytes := by
  cases h; exact (BitVec.sub_zero _).symm

/-! ## The depth of code -/

def x64 : EmitTarget := .of X86_64.target X86_64.emitter
def a64 : EmitTarget := .of AArch64.target AArch64.emitter

/-- A function with a frame of 24 bytes. -/
def f24 : Prog X86_64.isa := .frame (.push [.rbx, .rbp, .r12]) (.block []) (.pop .rbx 3)

-- Straight-line code takes none, a frame its bytes, a call its return address and what its
-- function takes, of a sequence or a choice the most of either.
#guard Rust.stackSeen x64 (.block []) [] == (0, [])
#guard Rust.stackSeen x64 f24 [] == (24, [])
#guard Rust.stackSeen x64 (.frame (.subRsp 40) f24 (.addRsp 40)) [] == (64, [])
#guard Rust.stackSeen x64 (.call "f" f24) [] == (32, [("f", 24)])
#guard Rust.stackSeen x64 (.seq (.call "f" f24) (.loop (.call "g" (.call "f" f24)) .e)) [] ==
  (40, [("g", 32), ("f", 24)])
#guard (Rust.stackSeen x64 (.ite .e (.block []) (.frame (.subRsp 8) (.call "f" f24) (.addRsp 8))) []).1 == 40
#guard (Rust.stackSeen x64 (.ite .e (.frame (.subRsp 8) (.call "f" f24) (.addRsp 8)) (.block [])) []).1 == 40
-- An indirect call takes what the function of its candidates that takes the most does.
#guard (Rust.stackSeen x64 (.icall (.callr .r11) "e" (.block []) (.icall (.callr .r11) "f" f24 (.block []))) []) ==
  (32, [("f", 24), ("e", 0)])
#guard (Rust.stackSeen x64 (.icall (.callr .r11) "f" f24 (.icall (.callr .r11) "e" (.block []) (.block []))) []).1 ==
  32
-- A call that leaves its return address in a register takes what its function does.
#guard (Rust.stackSeen a64 (.call "f" (.frame (.push .x30) (.block []) (.pop .x30))) []).1 == 16
#guard (Rust.stackSeen a64 (.frame (.push .x30) (.call "f" (.frame (.alloc 64) (.block []) (.free 64)))
  (.pop .x30)) []).1 == 80

/-! ## What a push accesses (`Emitter.frameAccesses`)

Each push that stores: the lowest byte it changes, of memory that is all zeros,
where every register is not. The load that follows an `alloc` on RISC-V,
AArch64 and Arm, and the `test` that follows one on x86 and a `subRsp` on
x86-64, change no memory, so the models leave them out: the printers' tests
show them (`Print.lean`, `AArch64Stack.lean`, `ArmStack.lean`, `X86Stack.lean`,
`X86_64Stack.lean`). -/

/-- The least `k < n` such that `m` is not zero `k` bytes above `sp`. -/
def lowest (m : Mem) (sp : Addr) (n : Nat) : Option Nat :=
  (List.range n).find? fun k => m (sp + BitVec.ofNat 64 k) != 0

def x64s : X86_64.State where
  gpr _ := 0x1111111111111111
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := []

#guard ([.push [.rbx], .push [.rbx, .rbp]] : List X86_64.Instr).all fun i =>
  (X86_64.push i x64s).map (fun t => lowest t.mem (t.gpr .rsp) 64) == (X86_64.emitter.frameAccesses i).min?

def x86s : X86.State where
  gpr _ := 0x11111111
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := []
  unknowns _ := 0x11111111

#guard ([.push [.ebx], .push [.ebx, .ebp], .symPush .ebx "x", .mcdtEnter .ebx] : List X86.Instr).all fun i =>
  (X86.push i x86s).map (fun t => lowest t.mem ((t.gpr .esp).setWidth 64) 64) == (X86.emitter.frameAccesses i).min?

def a64s : AArch64.State where
  gpr _ := 0x1111111111111111
  sp := 0x8000
  mem _ := 0
  rd := []
  wr := []

#guard ([.push .x30, .pushPair .x19 .x30 64] : List AArch64.Instr).all fun i =>
  (AArch64.push i a64s).map (fun t => lowest t.mem t.sp 64) == (AArch64.emitter.frameAccesses i).min?

def arms : Arm.State where
  gpr _ := 0x11111111
  sp := 0x8888
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := []
  wr := []

#guard ([.push [.r4, .lr]] : List Arm.Instr).all fun i =>
  (Arm.push i arms).map (fun t => lowest t.mem (Arm.State.addr t.sp) 64) == (Arm.emitter.frameAccesses i).min?

def rv64s : RISCV64.State where
  gpr _ := 0x1111111111111111
  sp := 0x8000
  mem _ := 0
  rd := []
  wr := []

#guard ([.push .ra] : List RISCV64.Instr).all fun i =>
  (RISCV64.push i rv64s).map (fun t => lowest t.mem t.sp 64) == (RISCV64.emitter.frameAccesses i).min?

def ppc64s : PPC64LE.State where
  gpr _ := 0x1111111111111111
  sp := 0x11111111
  lr := 0
  mem _ := 0
  rd := []
  wr := []

#guard ([.push .r30, .alloc 112] : List PPC64LE.Instr).all fun i =>
  (PPC64LE.push i ppc64s).map (fun t => lowest t.mem t.sp 64) == (PPC64LE.emitter.frameAccesses i).min?

-- PowerPC's `alloc` of more than a page, in steps of 1024, 4096 and 4096 bytes, stores a
-- back chain at the bottom of each: the stack pointer before it, of which the highest
-- is the stack pointer before the frame.
#guard (PPC64LE.push (.alloc 9216) ppc64s).map (fun t =>
    ([0, 4096, 8192, 9208].map fun k => t.mem.read (t.sp + BitVec.ofNat 64 k) 8,
      (List.range 9216).filter fun k => t.mem (t.sp + BitVec.ofNat 64 k) != 0)) ==
  some ([0x11111111 - 5120, 0x11111111 - 1024, 0x11111111, 0],
    [0, 4096, 8192].flatMap fun o => (List.range 4).map (o + ·))
#guard PPC64LE.emitter.frameAccesses (.alloc 9216) == [8192, 4096, 0]

-- Every push accesses the stack it takes, a page at most below what it accessed
-- before: of more than a page, in steps.
#guard ([.push .ra, .alloc 16, .alloc 4064, .alloc 16384] : List RISCV64.Instr).all
  fun i => !(RISCV64.emitter.frameAccesses i).isEmpty
#guard ([.push .x30, .pushPair .x19 .x30 64, .alloc 16, .alloc 4080, .alloc 16384] : List AArch64.Instr).all
  fun i => !(AArch64.emitter.frameAccesses i).isEmpty
#guard ([.push [.rbx], .subRsp 8, .subRsp 4088, .subRsp 16384] : List X86_64.Instr).all
  fun i => !(X86_64.emitter.frameAccesses i).isEmpty
#guard ([.push [.ebx], .alloc 4, .alloc 4092, .alloc 16384] : List X86.Instr).all
  fun i => !(X86.emitter.frameAccesses i).isEmpty
#guard ([.push [.r4, .lr], .alloc 8, .alloc 4088, .alloc 16384] : List Arm.Instr).all
  fun i => !(Arm.emitter.frameAccesses i).isEmpty
#guard RISCV64.emitter.frameAccesses (.alloc 16384) == [16320, 12240, 8160, 4080, 0]
#guard RISCV64.emitter.frameAccesses (.alloc 4064) == [0]
#guard AArch64.emitter.frameAccesses (.alloc 8192) == [4096, 0]
#guard X86_64.emitter.frameAccesses (.subRsp 10000) == [8192, 4096, 0]
#guard X86.emitter.frameAccesses (.alloc 4100) == [4096, 0]
#guard Arm.emitter.frameAccesses (.alloc 12288) == [8192, 4096, 0]

-- A frame whose size is in a register (`allocDyn`) takes the bytes of the largest it may
-- push, its header's included, accessed at the bottom of each step of its loop: whole
-- steps, then what is left (`loopSteps`).
#guard X86_64.emitter.frameBytes (.allocDyn .rdi .rax 10000) == 10008
#guard X86_64.emitter.frameAccesses (.allocDyn .rdi .rax 10000) == [5912, 1816, 0]
#guard X86.emitter.frameBytes (.allocDyn .edi .eax 10000) == 10004
#guard X86.emitter.frameAccesses (.allocDyn .edi .eax 10000) == [5908, 1812, 0]
#guard AArch64.emitter.frameBytes (.allocDyn .x0 .x9 10000) == 10016
#guard AArch64.emitter.frameAccesses (.allocDyn .x0 .x9 10000) == [5920, 1824, 0]
#guard Arm.emitter.frameBytes (.allocDyn .r0 .r12 10000) == 10008
#guard Arm.emitter.frameAccesses (.allocDyn .r0 .r12 10000) == [5912, 1816, 0]
#guard RISCV64.emitter.frameBytes (.allocDyn .a0 .t0 10000) == 10016
#guard RISCV64.emitter.frameAccesses (.allocDyn .a0 .t0 10000) == [7984, 5952, 3920, 1888, 0]
#guard PPC64LE.emitter.frameBytes (.allocDyn .r3 .r4 10000) == 10032
#guard PPC64LE.emitter.frameAccesses (.allocDyn .r3 .r4 10000) == [5936, 1840, 0]
#guard loopSteps 4096 4096 == [4096] && loopSteps 4096 4097 == [4096, 1] && loopSteps 4096 16 == [16]
#guard loopRest 4096 8192 == 4096 && loopRest 4096 8193 == 1

-- Where Arm's and PowerPC's loops store, at the bottom of each step of the largest frame
-- (`max`, of 0x2000 bytes here), and where they store the back chain, is where their
-- accesses say.
#guard (Arm.push (.allocDyn .r0 .r12 0x2000) { arms with gpr := fun _ => 0x2000, sp := 0x10000 }).map
    (fun t => ((List.range 0x2008).filter fun k => k % 4 == 0 &&
      t.mem.readW (Arm.State.addr t.sp + BitVec.ofNat 64 k) 32 != 0).reverse) ==
  some (Arm.emitter.frameAccesses (.allocDyn .r0 .r12 0x2000))
#guard (PPC64LE.push (.allocDyn .r3 .r4 0x2000) { ppc64s with gpr := fun _ => 0x2000, sp := 0x10000 }).map
    (fun t => ((List.range 0x2020).filter fun k => k % 8 == 0 &&
      t.mem.read (t.sp + BitVec.ofNat 64 k) 8 != 0).reverse) ==
  some (PPC64LE.emitter.frameAccesses (.allocDyn .r3 .r4 0x2000))
-- The others store it only at the frame's bottom, and probe the rest with loads, which
-- the printers' tests show (`Print.lean`).
#guard (RISCV64.push (.allocDyn .a0 .t0 0x2000) { rv64s with gpr := fun _ => 0x2000, sp := 0x10008 }).map
    (fun t => lowest t.mem t.sp 64) == some (some 0)

/-! ## How far code goes below what it has accessed (`Rust.checkProbes`) -/

def rv64 : EmitTarget := .of RISCV64.target RISCV64.emitter

/-- Nested frames of 272 and twice 2032 bytes. -/
def nested : Prog RISCV64.isa :=
  .frame (.alloc 272) (.frame (.alloc 2032) (.frame (.alloc 2032) (.block []) (.free 2032)) (.free 2032))
    (.free 272)

-- The frames of code, and of the functions it calls, each once.
#guard Rust.framesSeen rv64 nested [] == ([(272, [0]), (2032, [0]), (2032, [0])], [])
#guard Rust.framesSeen rv64 (.seq (.frame (.push .ra) (.call "f" nested) (.pop .ra)) (.call "f" nested)) [] ==
  ([(16, [8]), (272, [0]), (2032, [0]), (2032, [0])], ["f"])
#guard Rust.framesSeen x64 (.icall (.callr .r11) "e" (.block []) (.icall (.callr .r11) "f" f24 (.block []))) [] ==
  ([(24, [0])], ["f", "e"])

-- Each frame within a page of what was accessed before it.
#guard (Rust.checkFrames "riscv64" ((Rust.framesSeen rv64 nested []).1.map ("f", ·))) matches .ok _
#guard (Rust.checkFrames "riscv64" [("f", 4088, [0]), ("f", 16, [8])]) matches .ok _
#guard (Rust.checkFrames "riscv64" [("f", 4092, [0]), ("f", 16, [8])]) matches .error _
#guard (Rust.checkFrames "riscv64" [("f", 4092, [0]), ("f", 16, [0])]) matches .ok _
#guard (Rust.checkFrames "x86_64" [("f", 4088, [0]), ("f", 8, [0])]) matches .ok _
-- A frame of more than a page, each of whose steps is.
#guard (Rust.checkFrames "riscv64"
  [("f", 16384, RISCV64.emitter.frameAccesses (.alloc 16384)), ("f", 16, [8])]) matches .ok _
#guard (Rust.checkFrames "x86_64"
  [("f", 16384, X86_64.emitter.frameAccesses (.subRsp 16384)), ("f", 8, [0])]) matches .ok _
#guard (Rust.checkFrames "x86_64" [("f", 8192, [0]), ("f", 8, [0])]) matches .error _
#guard (Rust.checkFrames "x86_64" [("f", 8192, [4096, 0]), ("f", 8, [0])]) matches .ok _
-- A frame whose size is in a register, however large, each of whose steps is.
#guard (Rust.checkFrames "riscv64"
  [("f", 1 <<< 20, RISCV64.emitter.frameAccesses (.allocDyn .a0 .t0 ((1 <<< 20) - 16))),
    ("f", 16, [8])]) matches .ok _
#guard (Rust.checkFrames "x86_64"
  [("f", 1 <<< 20, X86_64.emitter.frameAccesses (.allocDyn .rdi .rax ((1 <<< 20) - 8))),
    ("f", 8, [0])]) matches .ok _
#guard (Rust.checkFrames "x86_64" [("f", 8192, [4095, 0]), ("f", 8, [0])]) matches .error _
#guard (Rust.checkFrames "x86_64" [("f", 8192, [4096, 0]), ("f", 8, [1])]) matches .error _
-- An access above the lowest before it goes no further down.
#guard (Rust.checkFrames "x86_64" [("f", 8192, [4096, 0, 2048]), ("f", 8, [0])]) matches .ok _
#guard (Rust.checkFrames "x86_64" [("f", 12288, [8192, 0]), ("f", 8, [0])]) matches .error _
-- A frame that accesses none of it.
#guard match Rust.checkFrames "riscv64" [("f", 16, [8]), ("g", 1008, [])] with
  | .error e => e == "riscv64: a frame of 1008 bytes in g accesses none of the stack it takes \
      (`Emitter.frameAccesses`), so frames that nest could reach past the guard page below the stack"
  | .ok _ => false
-- Nor more than a page below.
#guard match Rust.checkFrames "riscv64" [("f", 4096, [0]), ("g", 16, [8])] with
  | .error e => e == "riscv64: a frame of 4096 bytes in f accesses the stack 0 bytes above its \
      bottom, 4104 bytes below what it or another frame (of 8) accessed before, more than the \
      4096 bytes of the guard page below the stack"
  | .ok _ => false

/-! ## A function that takes more stack than its contract is for -/

def sig : Sig := { params := [("buf", .array false .u8 8)] }

/-- The postcondition, which says nothing. -/
def Nothing (_ : Addr) : Prop := True

/-- The contract, for an implementation that takes `n` bytes of stack. -/
def contract (n : Nat) : Contract X86_64.isa :=
  sig.contract X86_64.abi (post := fun buf _ _ _ => Nothing buf) (stack := n)

/-- A call of a function that does nothing, which stores a return address, in
a frame that holds the function's frame record (`Artifact.callsInRecord`). -/
def code : Prog X86_64.isa := Impl.Frame.X86_64.framedP (.call "vg_test_nothing" (.block []))

/-- A state satisfying the precondition: `buf` at `0x1000`. -/
def sat : X86_64.State where
  gpr r := if r = .rdi then 0x1000 else if r = .rsp then 0x8000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 8⟩]
  wr := []

/-- The state after the call, in the frame. -/
def called (s : X86_64.State) : X86_64.State :=
  let s₁ := (X86_64.Framed.recTop s).callEntry
  s₁.setReg .rsp (s₁.gpr .rsp + 8)

/-- The state it returns in. -/
def fin (s : X86_64.State) : X86_64.State := X86_64.Framed.popOne .rbp (called s)

/-- The addresses of the record and of the return address, each stored and loaded. -/
def tr (s : X86_64.State) : List Leak :=
  [.addr (s.gpr .rsp - 8), .addr (s.gpr .rsp - 8 - 8), .addr (s.gpr .rsp - 8 - 8), .addr (s.gpr .rsp - 8)]

theorem called_rsp (s : X86_64.State) : (called s).gpr .rsp = s.gpr .rsp - 8 := by
  show s.gpr .rsp - 8 - 8 + 8 = _
  exact BitVec.sub_add_cancel ..

theorem called_mem (s : X86_64.State) : (called s).mem =
    (s.mem.writeW (s.gpr .rsp - 8) (s.gpr .rbp)).writeW (s.gpr .rsp - 8 - 8) (s.unknowns 0) := rfl

/-- It runs from any state with room for its record, storing the return
address below that. -/
theorem runs {s : X86_64.State} (h : 8 ≤ (s.gpr .rsp).toNat) : Exec X86_64.isa code s (tr s) (fin s) := by
  have e₁ : Exec X86_64.isa (.block [.mov .rbp (.reg .rsp)]) (X86_64.pushed [.rbp] s) []
      (X86_64.Framed.recTop s) := .block rfl
  have hr : X86_64.isa.ret (X86_64.Framed.recTop s).callEntry (X86_64.Framed.recTop s).callEntry =
      some (called s) := ite_eq_left ⟨rfl, rfl⟩
  have e₂ : Exec X86_64.isa (.call "vg_test_nothing" (.block [])) (X86_64.Framed.recTop s)
      [.addr (s.gpr .rsp - 8 - 8), .addr (s.gpr .rsp - 8 - 8)] (called s) :=
    .call (t := []) (X86_64.call_callEntry _) (.block rfl) hr
  have e := Exec.frame (X86_64.push_pushed (rs := [.rbp]) (by simp) (by simp) h) (.seq e₁ e₂)
    (X86_64.Framed.pop_popOne (r := .rbp) (s₂ := called s) (by decide) (by rw [called_rsp]; rfl) rfl rfl)
  have ht : X86_64.isa.addrs (.pop .rbp 1) (called s) = [s.gpr .rsp - 8] := by
    simp [X86_64.addrs, called_rsp]
  rw [ht] at e
  exact e

theorem room {n : Nat} (hn : 8 ≤ n) {s : X86_64.State} (h : (contract n).pre s) : 8 ≤ (s.gpr .rsp).toNat := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hw : n + 8 ≤ (s.gpr .rsp).toNat := h.1
  omega

/-- The proof is for any `n` of at least the frame's 8 bytes, without which its
push may fault: it does not see what the call takes. -/
theorem verified {n : Nat} (hn : 8 ≤ n) (hsat : ∃ s, (contract n).pre s) :
    Verified X86_64.target code (contract n) := by
  refine ⟨fun s h => ⟨_, _, runs (room hn h), ⟨fun r hr => ?_, ?_, rfl⟩, ?_⟩, ?_, hsat⟩
  · show (fin s).gpr r = _
    rw [fin, X86_64.Framed.popOne_gpr, called_rsp, called_mem]
    by_cases h₁ : r = .rsp
    · subst h₁; simp only [ite_true]; exact BitVec.sub_add_cancel ..
    by_cases h₂ : r = .rbp
    · subst h₂
      simp only [reduceCtorEq, ite_false, ite_true]
      rw [Mem.readW_writeW_sep (by simp only [Mem.Sep]; bv_omega) (by decide), Mem.readW_writeW_self64]
    · simp only [h₁, h₂, ite_false]
      simp [called, X86_64.State.callEntry, X86_64.State.setReg, X86_64.Framed.recTop_gpr, h₁, h₂]
  · show (fin s).mem.readW _ 64 = _
    refine Mem.readW_congr fun t ht => ?_
    rw [fin, X86_64.Framed.popOne_mem, called_rsp, called_mem]
    simp only [Nat.reduceDiv] at ht
    rw [X86_64.lose_frame _ _ _ _ _ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      simp only [Region.Contains]; bv_omega)]
    simp only [Mem.writeW]
    rw [Mem.write_apply (by bv_omega), Mem.write_apply (by bv_omega)]
  · sig_post [contract, sig, X86_64.abi, X86_64.argRegs]
    exact True.intro
  · exact .of_leakage tr (fun s t s' h e => (Exec.det e (runs (room hn h))).1) (fun _ _ _ _ h => by
      have : X86_64.abi.pub _ _ := h.1
      simp only [tr, this.1])

theorem sat8 : ∃ s, (contract 8).pre s := by
  refine ⟨sat, ?_⟩
  sig_pre [contract, sig, X86_64.abi, X86_64.argRegs, stackBelow, sat]
  exact ⟨by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), by decide⟩

theorem sat16 : ∃ s, (contract 16).pre s := by
  refine ⟨sat, ?_⟩
  sig_pre [contract, sig, X86_64.abi, X86_64.argRegs, stackBelow, sat]
  exact ⟨by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), by decide⟩

def artifact (n : Nat) (hn : 8 ≤ n) (h : ∃ s, (contract n).pre s) : EmitArtifact where
  target := .of (renderOnly X86_64.target) X86_64.emitter
  api := { module := "test", name := "vg_test_stack", sig := sig, safety := ["None."], summary := "Nothing." }
  code := code
  contract := contract n
  verified := renderOnly_verified (verified hn h) (hf := X86_64.fpSafe_of_verified (verified hn h) (by
    simp only [code, Impl.Frame.X86_64.framedP, Code.fpSafe]
    exact ⟨trivial, trivial, fun h => absurd h (by decide), ⟨by simp only [ite_true],
      fun _ h => absurd h List.not_mem_nil⟩, trivial, trivial⟩))
  stack := n

def understated : EmitArtifact := artifact 8 (by decide) sat8
def stated : EmitArtifact := artifact 16 (by decide) sat16

#guard match Rust.checkStack [understated] with
  | .error e => e == "x86_64: the calls and frames of vg_test_stack take 16 bytes of stack, but its contract is for 8"
  | .ok _ => false
#guard (Rust.checkStack [stated]) matches .ok _
#guard (Rust.checkProbes [stated]) matches .ok _
-- Whatever the artifacts before it.
#guard !(Rust.checkStack [stated, understated]) matches .ok _

/-- What the contract for the frame's stack alone lets the call do: the return
address it stores is over a buffer that the function may only read. -/
def overlapping : X86_64.State :=
  { sat with gpr := fun r => if r = .rdi then 0x1000 else if r = .rsp then 0x1010 else 0
             unknowns := fun _ => 1 }

example : (contract 8).pre overlapping ∧ overlapping.mem 0x1000 = 0 ∧
    ∃ t s', Exec X86_64.isa code overlapping t s' ∧ s'.mem 0x1000 = 1 := by
  refine ⟨?_, rfl, _, _, runs (by decide), by decide⟩
  sig_pre [contract, sig, X86_64.abi, X86_64.argRegs, stackBelow, overlapping, sat]
  exact ⟨by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), by decide⟩

-- The contract for the bytes it takes does not.
example : ¬ (contract 16).pre overlapping := by
  sig_pre [contract, sig, X86_64.abi, X86_64.argRegs, stackBelow, overlapping, sat]
  intro h
  exact h.2.2.1 0x1000 (by decide) (by decide)

end VG.Test.StackDepth
