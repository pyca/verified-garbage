module

import VerifiedGarbage.TCB.X86.Print
meta import VerifiedGarbage.TCB.X86.Print

/-! Golden tests for stack buffer frames (`alloc`/`free`) on x86. -/
namespace VG.Test.X86Stack
open X86

private def initial : State where
  gpr r := if r = .esp then 0x1000 else 42
  cf := some true
  zf := some false
  sf := none
  of := some false
  mem _ := 0xa5
  rd := [⟨0x8000, 32⟩]
  wr := [⟨0x9000, 64⟩]

private def reserved := push (.alloc 256) initial

-- Allocation moves only `esp`, leaves memory unchanged and the flags undefined
-- (its probe writes them), and makes the whole buffer one writable region.
#guard (reserved.map fun s =>
  (s.gpr .esp, s.wr, s.rd, s.gpr .eax, s.cf, s.zf, s.sf, s.of, s.mem 0xf00)) ==
    some (0xf00, [⟨0xf00, 256⟩, ⟨0x9000, 64⟩], initial.rd, 42, none, none, none, none, 0xa5)
#guard (reserved.bind fun s => s.store32 0xf00 0).isSome
#guard (reserved.bind fun s => s.store32 0xffc 0).isSome
#guard (reserved.bind fun s => s.store32 0xffe 0).isNone
#guard (reserved.bind fun s => s.store32 0xefc 0).isNone

-- Release requires the frame's size, `esp` and the writable regions the
-- allocation left; it restores `esp` and removes the region.
#guard (reserved.bind fun s => (pop (.free 256) s s).map fun t =>
  (t.gpr .esp, t.wr, t.rd, t.gpr .eax, t.cf, t.mem 0xf00)) ==
    some (0x1000, initial.wr, initial.rd, 42, none, 0xa5)
#guard (reserved.bind fun s => pop (.free 128) s s).isNone
#guard (reserved.bind fun s => pop (.free 256) s (s.setReg .esp (s.gpr .esp + 4))).isNone
#guard (reserved.bind fun s => pop (.free 256) s { s with wr := s.wr.tail }).isNone
#guard (pop (.free 256) initial initial).isNone
-- The pop of a frame of registers releases a buffer frame of its size too.
#guard (reserved.bind fun s => (pop (.pop .ecx 64) s s).map fun t => (t.gpr .esp, t.wr)) ==
    some (0x1000, initial.wr)

-- Size: positive, a multiple of 4, at most `frameMax`; no wrapping.
#guard (push (.alloc 0) initial).isNone
#guard (push (.alloc 6) initial).isNone
#guard (push (.alloc 4096) initial).isSome
#guard (push (.alloc 4092) initial).isSome
#guard (push (.alloc 16384) (initial.setReg .esp 0x10000)).isSome
#guard (push (.alloc 16388) (initial.setReg .esp 0x10000)).isNone
#guard (push (.alloc 256) (initial.setReg .esp 128)).isNone
#guard (push (.alloc 128) (initial.setReg .esp 128)).isSome
#guard (exec (.alloc 256) initial).isNone
#guard (exec (.free 256) initial).isNone
#guard addrs (.alloc 256) initial == []
#guard addrs (.free 256) initial == []

#guard Instr.asm (.alloc 256) == ["lea esp, [esp-256]", "test byte ptr [esp], 0"]
#guard Instr.asm (.free 256) == ["lea esp, [esp+256]"]
#guard Instr.encode (.alloc 256) == some [[0x8d, 0xa4, 0x24, 0x00, 0xff, 0xff, 0xff], [0xf6, 0x04, 0x24, 0x00]]
#guard Instr.encode (.alloc 8) == some [[0x8d, 0x64, 0x24, 0xf8], [0xf6, 0x04, 0x24, 0x00]]
-- A frame of more than a page: a `lea` and a probe for each of its steps, what is
-- left over beyond pages first (the encodings are LLVM 18's, `llvm-mc -triple=i686
-- -show-encoding`); its release, one `lea`.
#guard Instr.asm (.alloc 8196) == ["lea esp, [esp-4]", "test byte ptr [esp], 0",
  "lea esp, [esp-4096]", "test byte ptr [esp], 0", "lea esp, [esp-4096]", "test byte ptr [esp], 0"]
#guard Instr.encode (.alloc 8196) == some [[0x8d, 0x64, 0x24, 0xfc], [0xf6, 0x04, 0x24, 0x00],
  [0x8d, 0xa4, 0x24, 0x00, 0xf0, 0xff, 0xff], [0xf6, 0x04, 0x24, 0x00], [0x8d, 0xa4, 0x24, 0x00, 0xf0, 0xff, 0xff], [0xf6, 0x04, 0x24, 0x00]]
#guard Instr.encode (.free 8196) == some [[0x8d, 0xa4, 0x24, 0x04, 0x20, 0x00, 0x00]]
#guard ([Instr.alloc 256, .free 256].all (·.requires.isEmpty))
#guard isa.writesSp (.alloc 256) == false
#guard isa.writesSp (.free 256) == false

end VG.Test.X86Stack
