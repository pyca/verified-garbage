module

import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.TCB.X86_64.Encode
meta import VerifiedGarbage.TCB.X86_64.Encode

/-! Golden tests for stack buffer frames (`subRsp`/`addRsp`) on x86-64. -/
namespace VG.Test.X86_64Stack
open X86_64

private def initial : State where
  gpr r := if r = .rsp then 0x1000 else 42
  cf := some true
  zf := some false
  sf := none
  of := some false
  mem _ := 0xa5
  rd := [⟨0x8000, 32⟩]
  wr := [⟨0x9000, 64⟩]

private def reserved := push (.subRsp 256) initial

-- Allocation moves only `rsp`, leaves memory unchanged and the flags
-- undefined, and makes the whole buffer one writable region.
#guard (reserved.map fun s =>
  (s.gpr .rsp, s.wr, s.rd, s.gpr .rax, s.cf, s.zf, s.sf, s.of, s.mem 0xf00)) ==
    some (0xf00, [⟨0xf00, 256⟩, ⟨0x9000, 64⟩], initial.rd, 42, none, none, none, none, 0xa5)
#guard (reserved.bind fun s => s.store64 0xf00 0).isSome
#guard (reserved.bind fun s => s.store64 0xff8 0).isSome
#guard (reserved.bind fun s => s.store64 0xffc 0).isNone
#guard (reserved.bind fun s => s.store64 0xef8 0).isNone

-- Release requires the frame's size, `rsp` and the writable regions the
-- allocation left; it restores `rsp`, removes the region and sets the flags
-- as its `add rsp, 256` does: 0xf00 + 0x100 carries out of no bit, does not
-- overflow, and is neither zero nor negative.
#guard (reserved.bind fun s => (pop (.addRsp 256) { s with cf := some true } s).map fun t =>
  (t.gpr .rsp, t.wr, t.rd, t.gpr .rax, t.cf, t.zf, t.sf, t.of, t.mem 0xf00)) ==
    some (0x1000, initial.wr, initial.rd, 42, some false, some false, some false, some false, 0xa5)
#guard (reserved.bind fun s => (pop (.addRsp 256) s { s with cf := some true }).map (·.cf)) ==
    some (some false)
#guard (reserved.bind fun s => pop (.addRsp 128) s s).isNone
#guard (reserved.bind fun s => pop (.addRsp 256) s (s.setReg .rsp (s.gpr .rsp + 8))).isNone
#guard (reserved.bind fun s => pop (.addRsp 256) s { s with wr := s.wr.tail }).isNone
#guard (pop (.addRsp 256) initial initial).isNone
-- The pop of a frame of registers releases a buffer frame of its size too.
#guard (reserved.bind fun s => (pop (.pop .rcx 32) s s).map fun t => (t.gpr .rsp, t.wr)) ==
    some (0x1000, initial.wr)

-- Size: positive, a multiple of 8, at most `frameMax`; no wrapping.
#guard (push (.subRsp 0) initial).isNone
#guard (push (.subRsp 12) initial).isNone
#guard (push (.subRsp 4096) initial).isSome
#guard (push (.subRsp 4088) initial).isSome
#guard (push (.subRsp 16384) (initial.setReg .rsp 0x10000)).isSome
#guard (push (.subRsp 16392) (initial.setReg .rsp 0x10000)).isNone
#guard (push (.subRsp 256) (initial.setReg .rsp 128)).isNone
#guard (push (.subRsp 128) (initial.setReg .rsp 128)).isSome
#guard (exec (.subRsp 256) initial).isNone
#guard (exec (.addRsp 256) initial).isNone
#guard addrs (.subRsp 256) initial == []
#guard addrs (.addRsp 256) initial == []

-- As Go's assembler encodes `ADJSP $n` and `ADJSP $-n`: an 8-bit immediate
-- below 128, a 32-bit one from 136, and for 128 the 8-bit -128 of the
-- other operation; an allocation then accesses the quadword at the new `rsp`.
#guard Instr.encode (.subRsp 8) == some [[0x48, 0x83, 0xec, 0x08], [0xf6, 0x04, 0x24, 0x00]]
#guard Instr.encode (.addRsp 8) == some [[0x48, 0x83, 0xc4, 0x08]]
#guard Instr.encode (.subRsp 120) == some [[0x48, 0x83, 0xec, 0x78], [0xf6, 0x04, 0x24, 0x00]]
#guard Instr.encode (.subRsp 128) == some [[0x48, 0x83, 0xc4, 0x80], [0xf6, 0x04, 0x24, 0x00]]
#guard Instr.encode (.addRsp 128) == some [[0x48, 0x83, 0xec, 0x80]]
#guard Instr.encode (.subRsp 136) == some [[0x48, 0x81, 0xec, 0x88, 0x00, 0x00, 0x00], [0xf6, 0x04, 0x24, 0x00]]
#guard Instr.encode (.addRsp 4088) == some [[0x48, 0x81, 0xc4, 0xf8, 0x0f, 0x00, 0x00]]
#guard Instr.asm (.subRsp 256) == ["sub rsp, 256", "test byte ptr [rsp], 0"]
#guard Instr.asm (.addRsp 256) == ["add rsp, 256"]
#guard Instr.asm (.subRsp 128) == ["add rsp, -128", "test byte ptr [rsp], 0"]
#guard Instr.asm (.addRsp 128) == ["sub rsp, -128"]
-- A frame of more than a page: a `sub` and a probe for each of its steps, what is
-- left over beyond pages first (the encodings are LLVM 18's, `llvm-mc
-- -triple=x86_64 -show-encoding`); its release, one `add`.
#guard Instr.asm (.subRsp 8200) == ["sub rsp, 8", "test byte ptr [rsp], 0", "sub rsp, 4096",
  "test byte ptr [rsp], 0", "sub rsp, 4096", "test byte ptr [rsp], 0"]
#guard Instr.asm (.subRsp 4096) == ["sub rsp, 4096", "test byte ptr [rsp], 0"]
#guard Instr.encode (.subRsp 4224) == some [[0x48, 0x83, 0xc4, 0x80], [0xf6, 0x04, 0x24, 0x00],
  [0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00], [0xf6, 0x04, 0x24, 0x00]]
#guard Instr.encode (.addRsp 16384) == some [[0x48, 0x81, 0xc4, 0x00, 0x40, 0x00, 0x00]]
#guard ([Instr.subRsp 256, .addRsp 256].all (·.requires.isEmpty))
#guard isa.writesSp (.subRsp 256) == false
#guard isa.writesSp (.addRsp 256) == false

end VG.Test.X86_64Stack
