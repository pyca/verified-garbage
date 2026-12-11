module

import VerifiedGarbage.TCB.X86.Print
import VerifiedGarbage.TCB.X86.Encode
meta import VerifiedGarbage.TCB.X86.Print
meta import VerifiedGarbage.TCB.X86.Encode

/-!
# Semantics tests for the x86 (32-bit) `imul r32, r32, imm32`

Each expected value was computed on an x86-64 CPU (an Intel Xeon), by the
same instruction with 32-bit operands (`imul ecx, edx, imm` in inline
assembly, reading the flags with `pushfq` after it), whose result and flags
are those of the 32-bit form, and is compared with the model's result on the
same inputs. This tests the transcription of the SDM's pseudocode, which
review of the TCB would otherwise have to catch by eye: the low half of the
product, the immediate as a signed number, and CF and OF set when the signed
product does not fit (SF and ZF undefined). The encodings (`6B /r ib` for an
immediate from -128 to 127, else `69 /r id`) are checked against
`llvm-mc --disassemble -triple=i386`, which reads `6B C1 13` as
`imul eax, ecx, 19`, `6B D6 FD` as `imul edx, esi, -3` and
`69 C1 E8 03 00 00` as `imul eax, ecx, 1000`.
-/

namespace VG.Test.X86Imul3

open X86

/-- A state with `a` in `ecx`, and every flag defined. -/
def s (a : BitVec 32) : State where
  gpr r := if r = .ecx then a else 7
  cf := some false
  zf := some true
  sf := some true
  of := some false
  mem _ := 0
  rd := []
  wr := []

/-- `imul eax, ecx, v` with `a` in `ecx`: the expected product and CF (= OF),
with SF and ZF undefined. -/
def imul3 (a : BitVec 32) (v : Int) (p : BitVec 32) (c : Bool) : Bool :=
  (exec (.imul3 .eax .ecx (BitVec.ofInt 32 v)) (s a)).map
      (fun t => (t.gpr .eax, t.cf, t.of, t.sf.isNone && t.zf.isNone)) ==
    some (p, some c, some c, true)

#guard imul3 0x0 (19) 0x0 false
#guard imul3 0x1 (19) 0x13 false
#guard imul3 0x2 (19) 0x26 false
#guard imul3 0x3 (19) 0x39 false
#guard imul3 0x7fffffff (19) 0x7fffffed true
#guard imul3 0x80000000 (19) 0x80000000 true
#guard imul3 0xffffffff (19) 0xffffffed false
#guard imul3 0x12345678 (19) 0x59e26ae8 true
#guard imul3 0xdeadbeef (19) 0x86e52bbd true
#guard imul3 0x6bca1af (19) 0x7ffffffd false
#guard imul3 0x40000000 (19) 0xc0000000 true
#guard imul3 0x8000001 (19) 0x98000013 true
#guard imul3 0x0 (15) 0x0 false
#guard imul3 0x1 (15) 0xf false
#guard imul3 0x2 (15) 0x1e false
#guard imul3 0x3 (15) 0x2d false
#guard imul3 0x7fffffff (15) 0x7ffffff1 true
#guard imul3 0x80000000 (15) 0x80000000 true
#guard imul3 0xffffffff (15) 0xfffffff1 false
#guard imul3 0x12345678 (15) 0x11111108 true
#guard imul3 0xdeadbeef (15) 0xc2e3001 true
#guard imul3 0x6bca1af (15) 0x650d7941 false
#guard imul3 0x40000000 (15) 0xc0000000 true
#guard imul3 0x8000001 (15) 0x7800000f false
#guard imul3 0x0 (129) 0x0 false
#guard imul3 0x1 (129) 0x81 false
#guard imul3 0x2 (129) 0x102 false
#guard imul3 0x3 (129) 0x183 false
#guard imul3 0x7fffffff (129) 0x7fffff7f true
#guard imul3 0x80000000 (129) 0x80000000 true
#guard imul3 0xffffffff (129) 0xffffff7f false
#guard imul3 0x12345678 (129) 0x2c5f9278 true
#guard imul3 0xdeadbeef (129) 0x358d366f true
#guard imul3 0x6bca1af (129) 0x650d792f true
#guard imul3 0x40000000 (129) 0x40000000 true
#guard imul3 0x8000001 (129) 0x8000081 true
#guard imul3 0x0 (-3) 0x0 false
#guard imul3 0x1 (-3) 0xfffffffd false
#guard imul3 0x2 (-3) 0xfffffffa false
#guard imul3 0x3 (-3) 0xfffffff7 false
#guard imul3 0x7fffffff (-3) 0x80000003 true
#guard imul3 0x80000000 (-3) 0x80000000 true
#guard imul3 0xffffffff (-3) 0x3 false
#guard imul3 0x12345678 (-3) 0xc962fc98 false
#guard imul3 0xdeadbeef (-3) 0x63f6c333 false
#guard imul3 0x6bca1af (-3) 0xebca1af3 false
#guard imul3 0x40000000 (-3) 0x40000000 true
#guard imul3 0x8000001 (-3) 0xe7fffffd false

#guard (exec (.imul3 .eax .ecx 19) (s 3)).map (fun t => (t.gpr .ecx, t.gpr .ebx, t.gpr .esp)) ==
  some (3, 7, 7)

#guard Instr.asm (.imul3 .eax .ecx 19) == ["imul eax, ecx, 19"]
#guard Instr.asm (.imul3 .edx .esi (BitVec.ofInt 32 (-3))) == ["imul edx, esi, -3"]
#guard Instr.encode (.imul3 .eax .ecx 19) == some [[0x6B, 0xC1, 0x13]]
#guard Instr.encode (.imul3 .edx .esi (BitVec.ofInt 32 (-3))) == some [[0x6B, 0xD6, 0xFD]]
#guard Instr.encode (.imul3 .eax .ecx 1000) == some [[0x69, 0xC1, 0xE8, 0x03, 0x00, 0x00]]
#guard Instr.encode (.imul3 .eax .ecx 127) == some [[0x6B, 0xC1, 0x7F]]
#guard Instr.encode (.imul3 .eax .ecx 128) == some [[0x69, 0xC1, 0x80, 0x00, 0x00, 0x00]]
#guard Instr.encode (.imul3 .eax .ecx (BitVec.ofInt 32 (-128))) == some [[0x6B, 0xC1, 0x80]]
#guard isa.requires (.imul3 .eax .ecx 19) == []
#guard isa.writesSp (.imul3 .esp .ecx 19)
#guard !isa.writesSp (.imul3 .eax .esp 19)

end VG.Test.X86Imul3
