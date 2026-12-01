module

import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.TCB.AArch64.Encode
meta import VerifiedGarbage.TCB.AArch64.Encode
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide

/-! Golden tests for LDP and STP of Q registers, signed offset (DDI 0487 C7.2
"LDP (SIMD&FP)", "STP (SIMD&FP)"): the two 16-byte values at `n + off` and
`n + off + 16`, in little-endian order, the encodable offsets, the overlap of
LDP's destinations, the permissions, the addresses leaked, the printer, the
encoding (as `llvm-mc` has it), and the registers the framework says they
write. -/
namespace VG.Test.AArch64PairQ
open AArch64

private def initial : State where
  gpr r := match r with
    | .x0 => 0x1000
    | .x6 => 0x2000
    | _ => 0
  v r := match r with
    | .v1 => 0x11112222333344445555666677778888
    | .v2 => 0x9999aaaabbbbccccddddeeeeffff0000
    | _ => 0
  sp := 0x8000
  -- Each byte of memory is the low byte of its address.
  mem a := BitVec.ofNat 8 a.toNat
  rd := [⟨0x1000, 1040⟩]
  wr := [⟨0x2000, 64⟩]

-- `ldp q3, q4, [x0, #16]`: the 16 bytes at 0x1010 and 0x1020, little-endian.
#guard ((exec (.ldpq .v3 .v4 .x0 16) initial).map fun s => (s.v .v3, s.v .v4, s.v .v1, s.gpr .x0)) ==
  some (0x1f1e1d1c1b1a19181716151413121110, 0x2f2e2d2c2b2a29282726252423222120,
    0x11112222333344445555666677778888, 0x1000)
-- The destinations must differ, and the offset be a multiple of 16 of at most 1008.
#guard (exec (.ldpq .v3 .v3 .x0 0) initial).isNone
#guard (exec (.ldpq .v3 .v4 .x0 1008) initial).isSome
#guard (exec (.ldpq .v3 .v4 .x0 1024) initial).isNone
#guard (exec (.ldpq .v3 .v4 .x0 8) initial).isNone
#guard (exec (.stpq .v1 .v2 .x6 1024) initial).isNone
#guard (exec (.stpq .v1 .v2 .x6 8) initial).isNone
-- All 32 bytes must be readable, the two halves by regions of their own.
#guard (exec (.ldpq .v3 .v4 .x0 1008) { initial with rd := [⟨0x1000, 1039⟩] }).isNone
#guard (exec (.ldpq .v3 .v4 .x0 0) { initial with rd := [⟨0x1000, 16⟩, ⟨0x1010, 16⟩] }).isSome

-- `stp q1, q2, [x6, #16]`: `q1` at 0x2010, `q2` at 0x2020, and nothing else.
#guard ((exec (.stpq .v1 .v2 .x6 16) initial).map fun s =>
  (s.mem.read 0x2010 16, s.mem.read 0x2020 16, s.mem 0x200f, s.mem 0x2030)) ==
  some (0x11112222333344445555666677778888, 0x9999aaaabbbbccccddddeeeeffff0000, 0x0f, 0x30)
-- The same register twice is a store of it twice.
#guard ((exec (.stpq .v1 .v1 .x6 0) initial).map fun s => (s.mem.read 0x2000 16, s.mem.read 0x2010 16)) ==
  some (0x11112222333344445555666677778888, 0x11112222333344445555666677778888)
-- Both must be writable.
#guard (exec (.stpq .v1 .v2 .x0 0) initial).isNone
#guard (exec (.stpq .v1 .v2 .x6 48) initial).isNone

-- The addresses of both accesses are leaked.
#guard addrs (.ldpq .v3 .v4 .x0 16) initial == [0x1010, 0x1020]
#guard addrs (.stpq .v1 .v2 .x6 16) initial == [0x2010, 0x2020]

#guard Instr.asm (.ldpq .v3 .v4 .x0 16) == ["ldp q3, q4, [x0, #16]"]
#guard Instr.asm (.stpq .v19 .v20 .x1 1008) == ["stp q19, q20, [x1, #1008]"]
#guard ([Instr.ldpq .v3 .v4 .x0 16, .stpq .v1 .v2 .x6 16].all (·.requires.isEmpty))

-- The encodings, as `llvm-mc -triple=aarch64 --show-encoding` gives them.
#guard Instr.encode (.ldpq .v3 .v4 .x0 16) == some [0xad409003]
#guard Instr.encode (.ldpq .v31 .v0 .x28 1008) == some [0xad5f839f]
#guard Instr.encode (.stpq .v1 .v2 .x6 16) == some [0xad0088c1]
#guard Instr.encode (.stpq .v19 .v20 .x1 1008) == some [0xad1fd033]
#guard Instr.encode (.ldpq .v3 .v4 .x0 1024) == none

-- The taint analysis: a public base; the loaded values are never public.
#guard (AArch64.Taint.step (AArch64.Taint.ofRegs []) (.ldpq .v3 .v4 .x0 16)).isNone
#guard (AArch64.Taint.step (AArch64.Taint.ofRegs [.x0]) (.ldpq .v3 .v4 .x0 16)).isSome
#guard (AArch64.Taint.step (AArch64.Taint.ofRegs []) (.stpq .v1 .v2 .x6 16)).isNone
#guard (AArch64.Taint.step (AArch64.Taint.ofRegs [.x6]) (.stpq .v1 .v2 .x6 16)).isSome

-- The registers the framework says they write.
#guard [VReg.v3, .v4, .v5].map (vclobbers (.ldpq .v3 .v4 .x0 16)) == [true, true, false]
#guard [VReg.v1, .v2, .v5].map (vclobbers (.stpq .v1 .v2 .x6 16)) == [false, false, false]
#guard [Reg.x0, .x3, .x4].map (clobbers (.ldpq .v3 .v4 .x0 16)) == [false, false, false]
#guard keepsV (.ldpq .v7 .v8 .x0 16) == false
#guard keepsV (.ldpq .v8 .v7 .x0 16) == false
#guard keepsV (.ldpq .v7 .v16 .x0 16) == true
#guard Scrub.vkeeps (RegSet.ofList [.v4]) (.ldpq .v3 .v4 .x0 16) == false
#guard Scrub.vkeeps (RegSet.ofList [.v5]) (.ldpq .v3 .v4 .x0 16) == true

end VG.Test.AArch64PairQ
