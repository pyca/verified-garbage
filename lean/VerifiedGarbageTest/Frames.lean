module

import VerifiedGarbage.TCB.AArch64.Isa
meta import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.TCB.Arm.Isa
meta import VerifiedGarbage.TCB.Arm.Isa
import VerifiedGarbage.TCB.X86.Isa
meta import VerifiedGarbage.TCB.X86.Isa
import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.TCB.PPC64LE.Isa
meta import VerifiedGarbage.TCB.PPC64LE.Isa
import VerifiedGarbage.TCB.RISCV64.Isa
meta import VerifiedGarbage.TCB.RISCV64.Isa
import VerifiedGarbage.Proof.Framework.AArch64.Inline
meta import VerifiedGarbage.Proof.Framework.AArch64.Inline

/-!
# Golden tests for the push and pop of frames

The ISA models are part of the TCB; these tests run the push and pop of a
frame on concrete states, so that what they store, load and permit, and when
they fault, show up in review.
-/

namespace VG.Test.Frames

/-! ## AArch64 -/

def a64 : AArch64.State :=
  { gpr := fun r => if r = .x30 then 0x1122334455667788 else 0, sp := 0x1000,
    mem := fun _ => 0, rd := [], wr := [⟨0x8000, 8⟩] }

def a64push : Option AArch64.State := AArch64.push (.push .x30) a64

-- `x30` is stored at `sp - 16`, which becomes a writable region at the head of `wr`.
#guard (a64push.map fun s => (s.sp, s.mem.read 0xff0 8, s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xff0, 0x1122334455667788, [0xff0, 0x8000], [16, 8])

-- The pop loads its register from the frame, moves `sp` back and removes the region.
#guard (a64push.bind fun s₁ => (AArch64.pop (.pop .x9) s₁ s₁).map fun s =>
    (s.sp, s.gpr .x9, s.wr.map (·.base))) == some (0x1000, 0x1122334455667788, [0x8000])

-- It faults if the stack pointer or the regions are not those the push left.
#guard (a64push.bind fun s₁ => AArch64.pop (.pop .x9) s₁ { s₁ with sp := s₁.sp + 16 }).isNone
#guard (a64push.bind fun s₁ => AArch64.pop (.pop .x9) s₁ { s₁ with wr := s₁.wr.tail }).isNone
#guard (AArch64.pop (.pop .x9) a64 a64).isNone
-- The push faults if the frame would wrap around the address space.
#guard (AArch64.push (.push .x30) { a64 with sp := 8 }).isNone
-- Neither is an instruction of a block.
#guard (AArch64.exec (.push .x30) a64).isNone && (AArch64.exec (.pop .x30) a64).isNone

/-! ## ARMv7 -/

def arm : Arm.State :=
  { gpr := fun r => if r = .r0 then 0x11111111 else if r = .lr then 0x22222222 else 0,
    sp := 0x1000, n := false, z := false, c := false, v := false,
    mem := fun _ => 0, rd := [], wr := [] }

def armPush : Option Arm.State := Arm.push (.push [.r0, .lr]) arm

-- The lowest-numbered register at the lowest address.
#guard (armPush.map fun s => (s.sp, s.mem.readW 0xff8 32, s.mem.readW 0xffc 32,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xff8, 0x11111111, 0x22222222, [0xff8], [8])

-- The pop loads the word at `sp` and removes the whole frame.
#guard (armPush.bind fun s₁ => (Arm.pop (.pop .r5 8) s₁ s₁).map fun s =>
    (s.sp, s.gpr .r5, s.wr.length)) == some (0x1000, 0x11111111, 0)

-- It faults unless the frame has the size popped.
#guard (armPush.bind fun s₁ => Arm.pop (.pop .r5 4) s₁ s₁).isNone
-- Register lists must be ascending and not empty.
#guard Arm.regList [.r0, .r4, .lr] && !Arm.regList [.lr, .r0] && !Arm.regList [.r4, .r4] &&
  !Arm.regList []
#guard (Arm.push (.push [.lr, .r0]) arm).isNone
#guard (Arm.push (.push [.r0]) { arm with sp := 2 }).isNone
#guard (Arm.exec (.push [.r0]) arm).isNone && (Arm.exec (.pop .r0 4) arm).isNone

/-! ## x86 -/

def x86 : X86.State :=
  { gpr := fun r => if r = .esp then 0x1000 else if r = .eax then 0xaaaaaaaa
      else if r = .ecx then 0xcccccccc else 0,
    cf := none, zf := none, sf := none, of := none, mem := fun _ => 0, rd := [], wr := [] }

def x86Push : Option X86.State := X86.push (.push [.ecx, .eax]) x86

-- `push ecx; push eax`: `eax` at the lower address.
#guard (x86Push.map fun s => (s.gpr .esp, s.mem.readW 0xff8 32, s.mem.readW 0xffc 32,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xff8, 0xaaaaaaaa, 0xcccccccc, [0xff8], [8])

-- `pop edx; pop edx`: `edx` holds the last word, and `esp` is back.
#guard (x86Push.bind fun s₁ => (X86.pop (.pop .edx 2) s₁ s₁).map fun s =>
    (s.gpr .esp, s.gpr .edx, s.wr.length)) == some (0x1000, 0xcccccccc, 0)

#guard (x86Push.bind fun s₁ => X86.pop (.pop .edx 1) s₁ s₁).isNone
#guard (x86Push.bind fun s₁ => X86.pop (.pop .esp 2) s₁ s₁).isNone
#guard (X86.push (.push [.esp]) x86).isNone && (X86.push (.push []) x86).isNone
#guard (X86.exec (.push [.eax]) x86).isNone && (X86.exec (.pop .eax 1) x86).isNone

/-! ## x86-64 -/

def x64 : X86_64.State :=
  { gpr := fun r => if r = .rsp then 0x1000 else if r = .rax then 0xaaaaaaaaaaaaaaaa
      else if r = .rcx then 0xcccccccccccccccc else 0,
    cf := none, zf := none, sf := none, of := none, mem := fun _ => 0, rd := [], wr := [⟨0x8000, 8⟩] }

def x64Push : Option X86_64.State := X86_64.push (.push [.rcx, .rax]) x64

-- `push rcx; push rax`: `rax` at the lower address; the 16 bytes become a
-- writable region at the head of `wr`.
#guard (x64Push.map fun s => (s.gpr .rsp, s.mem.readW 0xff0 64, s.mem.readW 0xff8 64,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xff0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, [0xff0, 0x8000], [16, 8])

-- `pop rdx; pop rdx`: `rdx` holds the last quadword, `rsp` is back and the
-- frame's region is removed.
#guard (x64Push.bind fun s₁ => (X86_64.pop (.pop .rdx 2) s₁ s₁).map fun s =>
    (s.gpr .rsp, s.gpr .rdx, s.wr.map (·.base))) == some (0x1000, 0xcccccccccccccccc, [0x8000])

-- The pop faults unless the frame has the size popped, `rsp` and the regions
-- are those the push left, and its register is not `rsp`.
#guard (x64Push.bind fun s₁ => X86_64.pop (.pop .rdx 1) s₁ s₁).isNone
#guard (x64Push.bind fun s₁ => X86_64.pop (.pop .rdx 2) s₁ (s₁.setReg .rsp (s₁.gpr .rsp + 16))).isNone
#guard (x64Push.bind fun s₁ => X86_64.pop (.pop .rdx 2) s₁ { s₁ with wr := s₁.wr.tail }).isNone
#guard (x64Push.bind fun s₁ => X86_64.pop (.pop .rsp 2) s₁ s₁).isNone
#guard (X86_64.pop (.pop .rdx 1) x64 x64).isNone
-- The push faults on an empty list, on `rsp`, and if the frame would wrap
-- around the address space.
#guard (X86_64.push (.push [.rsp]) x64).isNone && (X86_64.push (.push []) x64).isNone
#guard (X86_64.push (.push [.rcx, .rax]) (x64.setReg .rsp 8)).isNone
-- Neither is an instruction of a block.
#guard (X86_64.exec (.push [.rax]) x64).isNone && (X86_64.exec (.pop .rax 1) x64).isNone

-- Passing two arguments on the stack: pushed the last first, just before the
-- call, they are the callee's first two stack arguments at `[rsp + 8]` and
-- `[rsp + 16]` on entry, above the return address, in the region the frame
-- made readable, which is the callee's argument area.
def x64Entry : Option X86_64.State := x64Push.bind X86_64.call

#guard (x64Entry.map fun s => (s.gpr .rsp, X86_64.stackArg s 0, X86_64.stackArg s 1)) ==
  some (0xfe8, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc)
#guard (x64Entry.map fun s => (X86_64.abi.argArea (List.replicate 8 64) s).map
    fun (r, w) => (r.base, r.len, w)) == some [(0xff0, 16, false)]
#guard (x64Entry.map fun s => decide (InRegions (s.rd ++ s.wr) (X86_64.stackArgAddr s 0) 16)) ==
  some true

/-! ## PPC64LE -/

def ppc : PPC64LE.State :=
  { gpr := fun r => if r = .r0 then 0x1122334455667788 else 0, lr := 0, sp := 0x1000,
    mem := fun _ => 0, rd := [], wr := [⟨0x8000, 8⟩] }

def ppcPush : Option PPC64LE.State := PPC64LE.push (.push .r0) ppc

-- `stdu r1, -48(r1)` stores the back chain (the old `sp`) at the new `sp`; `std r0, 32(r1)`
-- stores `r0` above the 32-byte header, and the 16 bytes there become a writable region at
-- the head of `wr`.
#guard (ppcPush.map fun s => (s.sp, s.mem.read 0xfd0 8, s.mem.read 0xff0 8, s.mem.read 0xfd8 24,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xfd0, 0x1000, 0x1122334455667788, 0, [0xff0, 0x8000], [16, 8])

-- The pop loads its register from the frame, moves `sp` back and removes the region.
#guard (ppcPush.bind fun s₁ => (PPC64LE.pop (.pop .r9) s₁ s₁).map fun s =>
    (s.sp, s.gpr .r9, s.wr.map (·.base))) == some (0x1000, 0x1122334455667788, [0x8000])

-- It faults if the stack pointer or the regions are not those the push left.
#guard (ppcPush.bind fun s₁ => PPC64LE.pop (.pop .r9) s₁ { s₁ with sp := s₁.sp + 16 }).isNone
#guard (ppcPush.bind fun s₁ => PPC64LE.pop (.pop .r9) s₁ { s₁ with wr := s₁.wr.tail }).isNone
#guard (PPC64LE.pop (.pop .r9) ppc ppc).isNone
-- The push faults if the frame would wrap around the address space.
#guard (PPC64LE.push (.push .r0) { ppc with sp := 32 }).isNone
-- Neither is an instruction of a block.
#guard (PPC64LE.exec (.push .r0) ppc).isNone && (PPC64LE.exec (.pop .r0) ppc).isNone

def ppcAlloc : Option PPC64LE.State := PPC64LE.push (.alloc 112) ppc

-- `stdu r1, -112(r1)` stores the back chain at the new `sp`; the 80 bytes above the 32-byte
-- header become a writable region at the head of `wr`, unwritten.
#guard (ppcAlloc.map fun s => (s.sp, s.mem.read 0xf90 8, s.mem.read 0xfb0 80 == 0,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xf90, 0x1000, true, [0xfb0, 0x8000], [80, 8])
-- `addi r9, r1, 32` points at that region.
#guard (ppcAlloc.bind fun s => (PPC64LE.exec (.addSp .r9 32) s).map (·.gpr .r9)) == some 0xfb0
#guard (PPC64LE.exec (.addSp .r9 32768) ppc).isNone

-- `addi r1, r1, 112` moves `sp` back and removes the region, changing no register.
#guard (ppcAlloc.bind fun s₁ => (PPC64LE.pop (.free 112) s₁ s₁).map fun s =>
    (s.sp, s.gpr .r0, s.wr.map (·.base))) == some (0x1000, 0x1122334455667788, [0x8000])
-- It faults unless the frame has the size released and `sp` and the regions are those the
-- push left.
#guard (ppcAlloc.bind fun s₁ => PPC64LE.pop (.free 96) s₁ s₁).isNone
#guard (ppcAlloc.bind fun s₁ => PPC64LE.pop (.free 112) s₁ { s₁ with sp := s₁.sp + 16 }).isNone
#guard (ppcAlloc.bind fun s₁ => PPC64LE.pop (.free 112) s₁ { s₁ with wr := s₁.wr.tail }).isNone
-- A `push` frame has the shape of an `alloc 48` frame, so `free 48` releases it too, as on
-- hardware (`addi r1, r1, 48`), without reloading the register.
#guard (ppcPush.bind fun s₁ => (PPC64LE.pop (.free 48) s₁ s₁).map fun s =>
    (s.sp, s.gpr .r9, s.wr.map (·.base))) == some (0x1000, 0, [0x8000])
-- The allocation faults unless its size is a multiple of 16 above 32 and at most
-- `frameMax`, or if it would wrap around the address space.
#guard (PPC64LE.push (.alloc 32) ppc).isNone && (PPC64LE.push (.alloc 120) ppc).isNone
#guard (PPC64LE.push (.alloc 4096) { ppc with sp := 0x8000 }).isSome
#guard (PPC64LE.push (.alloc 16384) { ppc with sp := 0x8000 }).isSome
#guard (PPC64LE.push (.alloc 16400) { ppc with sp := 0x8000 }).isNone
#guard (PPC64LE.push (.alloc 112) { ppc with sp := 96 }).isNone
-- Neither is an instruction of a block.
#guard (PPC64LE.exec (.alloc 112) ppc).isNone && (PPC64LE.exec (.free 112) ppc).isNone

/-! ## RISC-V -/

def rv : RISCV64.State :=
  { gpr := fun r => if r = .ra then 0x1122334455667788 else 0, sp := 0x1000,
    mem := fun _ => 0, rd := [], wr := [⟨0x8000, 8⟩] }

def rvPush : Option RISCV64.State := RISCV64.push (.push .ra) rv

-- `addi sp, sp, -16` then `sd ra, 8(sp)`: the 16 bytes of the frame become a writable
-- region at the head of `wr`, of which the push writes only the upper 8.
#guard (rvPush.map fun s => (s.sp, s.mem.read 0xff8 8, s.mem.read 0xff0 8,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xff0, 0x1122334455667788, 0, [0xff0, 0x8000], [16, 8])

-- The pop loads its register from the frame, moves `sp` back and removes the region.
#guard (rvPush.bind fun s₁ => (RISCV64.pop (.pop .s1) s₁ s₁).map fun s =>
    (s.sp, s.gpr .s1, s.wr.map (·.base))) == some (0x1000, 0x1122334455667788, [0x8000])

-- It faults if the stack pointer or the regions are not those the push left.
#guard (rvPush.bind fun s₁ => RISCV64.pop (.pop .s1) s₁ { s₁ with sp := s₁.sp + 16 }).isNone
#guard (rvPush.bind fun s₁ => RISCV64.pop (.pop .s1) s₁ { s₁ with wr := s₁.wr.tail }).isNone
#guard (RISCV64.pop (.pop .s1) rv rv).isNone
-- The push faults if the frame would wrap around the address space.
#guard (RISCV64.push (.push .ra) { rv with sp := 8 }).isNone
-- Neither is an instruction of a block.
#guard (RISCV64.exec (.push .ra) rv).isNone && (RISCV64.exec (.pop .ra) rv).isNone

def rvAlloc : Option RISCV64.State := RISCV64.push (.alloc 112) rv

-- `addi sp, sp, -112`: the 112 bytes become a writable region at the head of `wr`,
-- unwritten.
#guard (rvAlloc.map fun s => (s.sp, s.mem.read 0xf90 112 == 0, s.wr.map (·.base),
    s.wr.map (·.len))) ==
  some (0xf90, true, [0xf90, 0x8000], [112, 8])
-- `addi s1, sp, 32` points into that region.
#guard (rvAlloc.bind fun s => (RISCV64.exec (.addSp .s1 32) s).map (·.gpr .s1)) == some 0xfb0
#guard (RISCV64.exec (.addSp .s1 2048) rv).isNone

-- `addi sp, sp, 112` moves `sp` back and removes the region, changing no register.
#guard (rvAlloc.bind fun s₁ => (RISCV64.pop (.free 112) s₁ s₁).map fun s =>
    (s.sp, s.gpr .ra, s.wr.map (·.base))) == some (0x1000, 0x1122334455667788, [0x8000])
-- It faults unless the frame has the size released and `sp` and the regions are those the
-- push left.
#guard (rvAlloc.bind fun s₁ => RISCV64.pop (.free 96) s₁ s₁).isNone
#guard (rvAlloc.bind fun s₁ => RISCV64.pop (.free 112) s₁ { s₁ with sp := s₁.sp + 16 }).isNone
#guard (rvAlloc.bind fun s₁ => RISCV64.pop (.free 112) s₁ { s₁ with wr := s₁.wr.tail }).isNone
-- A `push` frame has the shape of an `alloc 16` frame, so `free 16` releases it too, as on
-- hardware (`addi sp, sp, 16`), without reloading the register.
#guard (rvPush.bind fun s₁ => (RISCV64.pop (.free 16) s₁ s₁).map fun s =>
    (s.sp, s.gpr .s1, s.wr.map (·.base))) == some (0x1000, 0, [0x8000])
-- The allocation faults unless its size is a multiple of 16 of at most `frameMax` (one
-- `addi` below 2048, two from 2048 on for each step of at most 4080 bytes), or if it would
-- wrap around the address space.
#guard (RISCV64.push (.alloc 0) rv).isNone && (RISCV64.push (.alloc 120) rv).isNone
#guard (RISCV64.push (.alloc 2032) rv).isSome && (RISCV64.push (.alloc 2048) rv).isSome
#guard (RISCV64.push (.alloc 4064) { rv with sp := 0x8000 }).isSome
#guard (RISCV64.push (.alloc 4080) { rv with sp := 0x8000 }).isSome
#guard (RISCV64.push (.alloc 16384) { rv with sp := 0x8000 }).isSome
#guard (RISCV64.push (.alloc 16400) { rv with sp := 0x8000 }).isNone
#guard (RISCV64.push (.alloc 112) { rv with sp := 96 }).isNone
#guard (RISCV64.push (.alloc 4064) rv).isSome && (RISCV64.push (.alloc 4064) { rv with sp := 4048 }).isNone
-- A frame of 2048 bytes or more is released like any other, and `free` of a size above
-- `frameMax` faults.
#guard ((RISCV64.push (.alloc 2304) rv).bind fun s₁ => (RISCV64.pop (.free 2304) s₁ s₁).map fun s =>
    (s.sp, s.wr.map (·.base))) == some (0x1000, [0x8000])
#guard ((RISCV64.push (.alloc 2304) rv).map fun s => (s.sp, s.wr.map (·.len))) == some (0x700, [2304, 8])
#guard (RISCV64.pop (.free 16400) { rv with wr := ⟨rv.sp, 16400⟩ :: rv.wr }
  { rv with wr := ⟨rv.sp, 16400⟩ :: rv.wr }).isNone
#guard (RISCV64.pop (.free 16384) { rv with wr := ⟨rv.sp, 16384⟩ :: rv.wr }
  { rv with wr := ⟨rv.sp, 16384⟩ :: rv.wr }).isSome
-- Neither is an instruction of a block.
#guard (RISCV64.exec (.alloc 112) rv).isNone && (RISCV64.exec (.free 112) rv).isNone

/-! ## Frames whose size is in a register (`allocDyn`, `freeDyn`)

Each pushes a frame of the bytes in a register and a header below them that
holds the back chain, the stack pointer before the push, which the pop loads
back. Here 0x2000 bytes from a stack pointer of 0x10000: the loop takes two
whole pages, then what is left. -/

def x64d : X86_64.State := (x64.setReg .rdi 0x2000).setReg .rsp 0x10000
def x64Dyn : Option X86_64.State := X86_64.push (.allocDyn .rdi .rax 0x4000) x64d

-- `rsp` 0x2008 lower, the back chain at it, the 0x2000 bytes above it a region; `rax` the
-- back chain, `rdi` as it was.
#guard (x64Dyn.map fun s => (s.gpr .rsp, s.mem.readW 0xdff8 64, s.gpr .rax, s.gpr .rdi,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xdff8, 0x10000, 0x10000, 0x2000, [0xe000, 0x8000], [0x2000, 8])
#guard X86_64.addrs (.allocDyn .rdi .rax 0x4000) x64d == [0xdff8]
-- `pop rsp` loads the back chain and removes the region; it faults unless the back chain,
-- `rsp` and the regions are those the push left.
#guard (x64Dyn.bind fun s₁ => (X86_64.pop .freeDyn s₁ s₁).map fun s =>
    (s.gpr .rsp, s.wr.map (·.base))) == some (0x10000, [0x8000])
#guard (x64Dyn.bind fun s₁ => X86_64.pop .freeDyn s₁ { s₁ with mem := s₁.mem.writeW 0xdff8 (0x10008 : BitVec 64) }).isNone
#guard (x64Dyn.bind fun s₁ => X86_64.pop .freeDyn s₁ (s₁.setReg .rsp 0xe000)).isNone
#guard (x64Dyn.bind fun s₁ => X86_64.pop .freeDyn s₁ { s₁ with wr := s₁.wr.tail }).isNone
#guard (X86_64.pop .freeDyn x64d x64d).isNone
-- The push faults unless the size is a multiple of 8, more than 0 and at most `max`, its
-- registers differ and are not `rsp`, and the frame does not wrap around.
#guard (X86_64.push (.allocDyn .rdi .rax 0x1ff8) x64d).isNone
#guard (X86_64.push (.allocDyn .rdi .rax 0x2000) x64d).isSome
#guard (X86_64.push (.allocDyn .rdi .rax 0x4000) (x64d.setReg .rdi 0)).isNone
#guard (X86_64.push (.allocDyn .rdi .rax 0x4000) (x64d.setReg .rdi 0x2004)).isNone
#guard (X86_64.push (.allocDyn .rdi .rdi 0x4000) x64d).isNone
#guard (X86_64.push (.allocDyn .rdi .rsp 0x4000) x64d).isNone
#guard (X86_64.push (.allocDyn .rdi .rax 0x4000) (x64d.setReg .rsp 0x2000)).isNone
-- Nor may the page above the frame's bottom, which the loop compares `rsp` with.
#guard (X86_64.push (.allocDyn .rdi .rax 0x4000) ((x64d.setReg .rdi 8).setReg .rsp (0 - 0xff8))).isSome
#guard (X86_64.push (.allocDyn .rdi .rax 0x4000) ((x64d.setReg .rdi 8).setReg .rsp (0 - 0xff0))).isNone
#guard (X86_64.exec (.allocDyn .rdi .rax 0x4000) x64d).isNone && (X86_64.exec .freeDyn x64d).isNone

def x86d : X86.State :=
  { x86 with gpr := fun r => if r = .esp then 0x10000 else if r = .edi then 0x2000 else 0 }
def x86Dyn : Option X86.State := X86.push (.allocDyn .edi .eax 0x4000) x86d

#guard (x86Dyn.map fun s => (s.gpr .esp, s.mem.readW 0xdffc 32, s.gpr .eax, s.gpr .edi,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xdffc, 0x10000, 0x10000, 0x2000, [0xe000], [0x2000])
#guard (x86Dyn.bind fun s₁ => (X86.pop .freeDyn s₁ s₁).map fun s =>
    (s.gpr .esp, s.wr.length)) == some (0x10000, 0)
#guard (x86Dyn.bind fun s₁ => X86.pop .freeDyn s₁ { s₁ with mem := s₁.mem.writeW 0xdffc (0 : BitVec 32) }).isNone
#guard (X86.push (.allocDyn .edi .eax 0x4000) { x86d with gpr := fun r => if r = .esp then 0x10000 else if r = .edi then 0x2002 else 0 }).isNone
#guard (X86.push (.allocDyn .edi .edi 0x4000) x86d).isNone
#guard (X86.push (.allocDyn .edi .eax 0x1000) x86d).isNone

def a64d : AArch64.State := { a64 with gpr := fun r => if r = .x0 then 0x2000 else 0, sp := 0x10000 }
def a64Dyn : Option AArch64.State := AArch64.push (.allocDyn .x0 .x9 0x4000) a64d

#guard (a64Dyn.map fun s => (s.sp, s.mem.read 0xdff0 8, s.gpr .x9, s.gpr .x0,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xdff0, 0x10000, 0x10000, 0x2000, [0xe000, 0x8000], [0x2000, 8])
-- NZCV of the last `cmp sp, x9`: 0xe000 − 0xeff0, negative, with a borrow.
#guard (a64Dyn.map fun s => (s.nf, s.zf, s.c, s.vf)) == some (true, false, false, false)
-- `ldr x9, [sp]` and `mov sp, x9`: `x9` and `sp` the back chain.
#guard (a64Dyn.bind fun s₁ => (AArch64.pop (.freeDyn .x10) s₁ s₁).map fun s =>
    (s.sp, s.gpr .x10, s.wr.map (·.base))) == some (0x10000, 0x10000, [0x8000])
#guard (a64Dyn.bind fun s₁ => AArch64.pop (.freeDyn .x10) s₁ { s₁ with mem := s₁.mem.write 0xdff0 8 0 }).isNone
#guard (AArch64.push (.allocDyn .x0 .x9 0x4000) { a64d with gpr := fun _ => 0x2008 }).isNone
#guard (AArch64.push (.allocDyn .x0 .x0 0x4000) a64d).isNone
#guard (AArch64.push (.allocDyn .x0 .x9 0x4000) { a64d with sp := 0x2000 }).isNone
#guard (AArch64.push (.allocDyn .x0 .x9 0x4000) { a64d with gpr := fun _ => 16, sp := 0 - 0xff0 }).isSome
#guard (AArch64.push (.allocDyn .x0 .x9 0x4000) { a64d with gpr := fun _ => 16, sp := 0 - 0xfe0 }).isNone

-- A frame record: `stp x29, x30, [sp, #-32]!`, the caller's frame pointer below
-- the return address at the new `sp`, then `mov x29, sp`, which makes it the
-- frame pointer's, and `ldp x29, x30, [sp], #32`, which loads both back. The
-- code in the frame may access the 16 bytes above the record, not the record.
def a64r : AArch64.State :=
  { a64d with gpr := fun r => if r = .x30 then 0x4444 else if r = .x29 then 0x12340 else 0 }
def a64Fp : Option AArch64.State := (AArch64.push (.pushPair .x29 .x30 32) a64r).bind (AArch64.exec (.addSp .x29 0))

#guard (a64Fp.map fun s => (s.sp, AArch64.isa.fp s, s.mem.read 0xffe0 8, s.mem.read 0xffe8 8, s.wr.map (·.len))) ==
  some (0xffe0, 0xffe0, 0x12340, 0x4444, [16, 8])
#guard (a64Fp.map fun s => s.wr.map (·.base)) == some [0xfff0, 0x8000]
#guard [0, 8, 16, 24].map (fun off => (a64Fp.bind (AArch64.exec (.strSp .x0 off))).isSome) ==
  [false, false, true, true]
#guard [0, 8, 16, 24].map (fun off => (a64Fp.bind (AArch64.exec (.ldrSp .x0 off))).isSome) ==
  [false, false, true, true]
-- A pair without the frame pointer is no record: all of its frame is the code's.
#guard ((AArch64.push (.pushPair .x30 .x19 32) a64r).map fun s => (s.wr.map (·.base), s.wr.map (·.len))) ==
  some ([0xffe0, 0x8000], [32, 8])
#guard ((a64Fp.bind fun s => AArch64.pop (.popPair .x29 .x30 32) s (s.write .x .x30 1)).map fun s =>
    (s.sp, AArch64.isa.fp s, s.gpr .x30, s.wr.map (·.len))) == some (0x10000, 0x12340, 0x4444, [8])

-- Go's frame: `str x30, [sp, #-32]!`, `stur x29, [sp, #-8]`, `sub x29, sp, #8`: the
-- return address at the new `sp`, the caller's frame pointer in the word below
-- it, and the frame pointer at that word. The code in the frame may access
-- what is between the return address and the frame's highest word.
def a64Go₁ : Option AArch64.State := AArch64.push (.strLrPre 32) a64r
def a64Go : Option AArch64.State :=
  (a64Go₁.bind (AArch64.push .sturFp)).bind (AArch64.exec (.subSp .x29 8))

#guard (a64Go.map fun s => (s.sp, AArch64.isa.fp s, s.mem.read 0xffe0 8, s.mem.read 0xffd8 8,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xffe0, 0xffd8, 0x4444, 0x12340, [0xffe0, 0xffe8, 0x8000], [0, 16, 8])
#guard [0, 8, 16, 24].map (fun off => (a64Go.bind (AArch64.exec (.strSp .x0 off))).isSome) ==
  [false, true, true, false]
#guard [0, 8, 16, 24].map (fun off => (a64Go.bind (AArch64.exec (.ldrSp .x0 off))).isSome) ==
  [false, true, true, false]
-- `ldur x29, [sp, #-8]` and `ldr x30, [sp], #32` load both back.
def a64GoPop (n : Nat) (f : AArch64.State → AArch64.State := id) : Option AArch64.State := do
  let s₁ ← a64Go₁
  let s₂ ← AArch64.push .sturFp s₁
  let s₃ ← AArch64.exec (.subSp .x29 8) s₂
  let s₄ ← AArch64.pop .ldurFp s₂ (f s₃)
  AArch64.pop (.ldrLrPost n) s₁ s₄
#guard ((a64GoPop 32 (·.write .x .x30 1)).map fun s =>
    (s.sp, AArch64.isa.fp s, s.gpr .x30, s.wr.map (·.len))) == some (0x10000, 0x12340, 0x4444, [8])
-- They load what memory holds, and close only the frame that was opened.
#guard ((a64GoPop 32 fun s => { s with mem := s.mem.write 0xffd8 8 7 }).map AArch64.isa.fp) == some 7
#guard (a64GoPop 48).isNone
#guard (a64GoPop 32 fun s => { s with sp := s.sp + 16 }).isNone
-- What they release is lost, but the frame's highest word, where the caller's `stur x29` was.
#guard ((a64GoPop 32 fun s => { s with unknowns := fun _ => -1, mem := s.mem.write 0xfff8 8 9 }).map fun s =>
    [0xffd8, 0xffe0, 0xffe8, 0xfff0, 0xfff8].map (s.mem.read · 8)) == some [-1, -1, -1, -1, 9]
-- The sizes Go's assembler writes them for, a multiple of 16 up to 240.
#guard [0, 16, 24, 240, 256].map (fun n => (AArch64.push (.strLrPre n) a64r).isSome) ==
  [false, true, false, true, false]
#guard (AArch64.push .sturFp { a64r with sp := 0 }).isNone
#guard [AArch64.Instr.strLrPre 16, .sturFp, .ldurFp, .ldrLrPost 16].all fun i => (AArch64.exec i a64r).isNone

/-! `Code.fpSafe`: the frame pointer is set by the first instruction of a frame
that saved it, in every such frame, and nowhere else. (The last is
`Instr.usesFp` here, for these tests to evaluate, rather than what an
instruction does, `ISA.KeepsFp`; `Instr.usesFp` counts `strLrPre`, which keeps
it.) -/

def a64Safe (c : Prog AArch64.isa) : Prop :=
  c.fpSafe (fun i => i.usesFp = false ∨ i matches .strLrPre _) AArch64.isa.setsFp AArch64.isa.savesFp false
def a64Rec (b : Prog AArch64.isa) : Prog AArch64.isa := .frame (.pushPair .x29 .x30 16) b (.popPair .x29 .x30 16)
def a64Set : AArch64.Instr := .addSp .x29 0

/-- Decides `a64Safe` of code written out. -/
local macro "a64_safe" : tactic =>
  `(tactic| (simp only [a64Safe, a64Rec, a64Set, Code.fpSafe]; decide))

example : a64Safe (a64Rec (.block [a64Set])) := by a64_safe
example : a64Safe (a64Rec (.seq (.block [a64Set, .addSp .x0 0]) (.block []))) := by a64_safe
example : a64Safe (a64Rec (.seq (.block [a64Set]) (.call "f" (a64Rec (.block [a64Set]))))) := by a64_safe
example : a64Safe (.frame (.alloc 16) (.block []) (.free 16)) := by a64_safe
-- Set outside a frame that saved it, or not the first instruction of one, or twice, or not at all.
example : ¬ a64Safe (.block [a64Set]) := by a64_safe
example : ¬ a64Safe (.frame (.alloc 16) (.block [a64Set]) (.free 16)) := by a64_safe
example : ¬ a64Safe (a64Rec (.block [])) := by a64_safe
example : ¬ a64Safe (a64Rec (.block [.addSp .x0 0, a64Set])) := by a64_safe
example : ¬ a64Safe (a64Rec (.block [a64Set, a64Set])) := by a64_safe
example : ¬ a64Safe (a64Rec (.call "f" (.block [a64Set]))) := by a64_safe
-- Set to anything but the record, or used as data.
example : ¬ a64Safe (a64Rec (.block [.addSp .x29 16])) := by a64_safe
example : ¬ a64Safe (a64Rec (.block [a64Set, .movz .x .x29 0 0])) := by a64_safe
example : ¬ a64Safe (.block [.movz .x .x29 0 0]) := by a64_safe
-- Saved but not loaded back, loaded but not saved, or saved elsewhere than in a record.
example : ¬ a64Safe (.frame (.pushPair .x29 .x30 16) (.block [a64Set]) (.free 16)) := by a64_safe
example : ¬ a64Safe (.frame (.alloc 16) (.block []) (.popPair .x29 .x30 16)) := by a64_safe
example : ¬ a64Safe (.frame (.pushPair .x30 .x29 16) (.block []) (.popPair .x30 .x29 16)) := by a64_safe

-- Go's frame sets it, 8 below the stack pointer, in the frame of `sturFp`.
def a64GoF (b : Prog AArch64.isa) : Prog AArch64.isa :=
  .frame (.strLrPre 32) (.frame .sturFp b .ldurFp) (.ldrLrPost 32)
example : a64Safe (a64GoF (.seq (.block [.subSp .x29 8]) (.block []))) := by simp only [a64GoF]; a64_safe
example : ¬ a64Safe (a64GoF (.block [])) := by simp only [a64GoF]; a64_safe
example : ¬ a64Safe (a64GoF (.block [.subSp .x29 16])) := by simp only [a64GoF]; a64_safe
example : ¬ a64Safe (.frame (.strLrPre 32) (.block [.subSp .x29 8]) (.ldrLrPost 32)) := by a64_safe

/-- `FpSafe` of code with a record. -/
example (k : Contract AArch64.isa) : FpSafe AArch64.isa (a64Rec (.block [a64Set])) k where
  sets := by
    simp only [a64Rec, a64Set, Code.fpSafe]
    exact ⟨trivial, trivial, (nomatch ·), (ite_eq_left trivial).mpr trivial, fun _ h => nomatch h⟩
  kept s t s' _ e := by
    cases e with | frame hpush hbody hpop =>
    cases hbody with | block hb =>
    simp only [AArch64.isa, AArch64.push] at hpush
    split at hpush <;> cases hpush
    simp only [a64Set, execBlock, AArch64.isa, AArch64.exec, Nat.reduceLT, ite_true] at hb
    cases hb
    simp only [AArch64.isa, AArch64.pop] at hpop
    split at hpop <;> cases hpop
    simp only [AArch64.State.write, ite_eq_right (show ¬ AArch64.Reg.x29 = .x30 by decide), ite_true]
    rw [Mem.read_write_sep (by unfold Mem.Sep; bv_omega) (by decide)]
    exact (BitVec.setWidth_eq _).trans (Mem.readW_writeW_self64 s.mem _ _)

def armd : Arm.State := { arm with gpr := fun r => if r = .r0 then 0x2000 else 0, sp := 0x10000 }
def armDyn : Option Arm.State := Arm.push (.allocDyn .r0 .r12 0x4000) armd

-- The frame's bottom holds the back chain, each whole step's bottom the page above the
-- frame's bottom, which `r12` holds in the loop; the flags those of the last `cmp sp, r12`.
#guard (armDyn.map fun s => (s.sp, [0xdff8, 0xe000, 0xf000].map (s.mem.readW · 32), s.gpr .r12,
    s.gpr .r0, s.wr.map (·.base), s.wr.map (·.len), s.n, s.z, s.c, s.v)) ==
  some (0xdff8, [0x10000, 0xeff8, 0xeff8], 0x10000, 0x2000, [0xe000], [0x2000], true, false, false,
    false)
#guard (armDyn.bind fun s₁ => (Arm.pop (.freeDyn .r12) s₁ s₁).map fun s =>
    (s.sp, s.gpr .r12, s.wr.length)) == some (0x10000, 0x10000, 0)
#guard (armDyn.bind fun s₁ => Arm.pop (.freeDyn .r12) s₁ { s₁ with mem := s₁.mem.writeW 0xdff8 (0 : BitVec 32) }).isNone
#guard (Arm.push (.allocDyn .r0 .r12 0x4000) { armd with gpr := fun _ => 0x2004 }).isNone
#guard (Arm.push (.allocDyn .r0 .r0 0x4000) armd).isNone

def rvd : RISCV64.State := { rv with gpr := fun r => if r = .a0 then 0x2000 else 0, sp := 0x10000 }
def rvDyn : Option RISCV64.State := RISCV64.push (.allocDyn .a0 .t0 0x4000) rvd

#guard (rvDyn.map fun s => (s.sp, s.mem.read 0xdff0 8, s.gpr .t0, s.gpr .a0,
    s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xdff0, 0x10000, 0x10000, 0x2000, [0xe000, 0x8000], [0x2000, 8])
-- `ld sp, 0(sp)`.
#guard (rvDyn.bind fun s₁ => (RISCV64.pop .freeDyn s₁ s₁).map fun s =>
    (s.sp, s.wr.map (·.base))) == some (0x10000, [0x8000])
#guard (rvDyn.bind fun s₁ => RISCV64.pop .freeDyn s₁ { s₁ with mem := s₁.mem.write 0xdff0 8 0 }).isNone
#guard (RISCV64.push (.allocDyn .a0 .t0 0x4000) { rvd with gpr := fun _ => 0x2008 }).isNone
#guard (RISCV64.push (.allocDyn .a0 .a0 0x4000) rvd).isNone
#guard (RISCV64.push (.allocDyn .a0 .t0 0x4000) { rvd with gpr := fun _ => 16, sp := 0 - 2016 }).isSome
#guard (RISCV64.push (.allocDyn .a0 .t0 0x4000) { rvd with gpr := fun _ => 16, sp := 0 - 2000 }).isNone

def ppcd : PPC64LE.State := { ppc with gpr := fun r => if r = .r3 then 0x2000 else 0, sp := 0x10000 }
def ppcDyn : Option PPC64LE.State := PPC64LE.push (.allocDyn .r3 .r4 0x4000) ppcd

-- Each `stdu` stores the stack pointer before it, and the frame's bottom holds the back chain.
#guard (ppcDyn.map fun s => (s.sp, [0xdfe0, 0xe000, 0xf000].map (s.mem.read · 8), s.gpr .r4,
    s.gpr .r3, s.wr.map (·.base), s.wr.map (·.len))) ==
  some (0xdfe0, [0x10000, 0xf000, 0x10000], 0x10000, 0x2000, [0xe000, 0x8000], [0x2000, 8])
#guard PPC64LE.addrs (.allocDyn .r3 .r4 0x4000) ppcd == [0xdfe0]
-- `ld r1, 0(r1)`.
#guard (ppcDyn.bind fun s₁ => (PPC64LE.pop .freeDyn s₁ s₁).map fun s =>
    (s.sp, s.wr.map (·.base))) == some (0x10000, [0x8000])
#guard (ppcDyn.bind fun s₁ => PPC64LE.pop .freeDyn s₁ { s₁ with mem := s₁.mem.write 0xdfe0 8 0 }).isNone
#guard (PPC64LE.push (.allocDyn .r3 .r4 0x4000) { ppcd with gpr := fun _ => 0x2008 }).isNone
#guard (PPC64LE.push (.allocDyn .r3 .r3 0x4000) ppcd).isNone
-- `addi r4, r0, 4064` would add to 0, not to `r0`; `r0` may hold the size.
#guard (PPC64LE.push (.allocDyn .r3 .r0 0x4000) ppcd).isNone
#guard (PPC64LE.push (.allocDyn .r0 .r4 0x4000) { ppcd with gpr := fun _ => 0x2000 }).isSome
#guard (PPC64LE.exec (.allocDyn .r3 .r4 0x4000) ppcd).isNone && (PPC64LE.exec .freeDyn ppcd).isNone

end VG.Test.Frames
