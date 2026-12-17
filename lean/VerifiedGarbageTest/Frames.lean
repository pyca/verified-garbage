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

end VG.Test.Frames
