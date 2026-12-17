module

import VerifiedGarbage.TCB.AArch64.Encode
meta import VerifiedGarbage.TCB.AArch64.Encode
import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Proof.Framework.AArch64.Call
meta import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
import VerifiedGarbage.Proof.Framework.AArch64.Steps
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-! Golden tests for contiguous stack buffers and SP-relative addresses. -/
namespace VG.Test.AArch64Stack
open AArch64

private def initial : State where
  gpr _ := 42
  sp := 0x1000
  c := true
  mem _ := 0xa5
  rd := [⟨0x8000, 32⟩]
  wr := [⟨0x9000, 64⟩]

private def reserved := push (.alloc 256) initial

-- Allocation leaves registers, flags and memory unchanged; the whole buffer
-- is one writable region so it can be passed to an existing verified callee.
#guard (reserved.map fun s =>
  (s.sp, s.wr, s.gpr .x0, s.c, s.mem 0xf00)) ==
    some (0xf00, [⟨0xf00, 256⟩, ⟨0x9000, 64⟩], 42, true, 0xa5)
#guard (reserved.bind fun s => s.store 0xf00 64 0).isSome
#guard (reserved.bind fun s => s.store 0xff8 16 0).isNone
#guard (reserved.bind fun s => s.store 0xef8 8 0).isNone

#guard (reserved.bind fun s => (pop (.free 256) s s).map fun t =>
  (t.sp, t.wr, t.rd, t.gpr .x0, t.c)) ==
    some (0x1000, initial.wr, initial.rd, 42, true)
#guard (reserved.bind fun s => pop (.free 128) s s).isNone
#guard (reserved.bind fun s => pop (.free 256) s { s with sp := s.sp + 16 }).isNone
#guard (reserved.bind fun s => pop (.free 256) s { s with wr := s.wr.tail }).isNone
#guard (pop (.free 256) initial initial).isNone

-- Immediate encoding, alignment, positivity and no-underflow restrictions.
#guard (push (.alloc 0) initial).isNone
#guard (push (.alloc 24) initial).isNone
#guard (push (.alloc 4096) initial).isSome
#guard (push (.alloc 16384) { initial with sp := 0x10000 }).isSome
#guard (push (.alloc 16400) { initial with sp := 0x10000 }).isNone
#guard (push (.alloc 256) { initial with sp := 128 }).isNone
#guard (push (.alloc 4080) initial).isSome
#guard (exec (.alloc 256) initial).isNone
#guard (exec (.free 256) initial).isNone

#guard ((exec (.addSp .x3 192) initial).map fun s =>
  (s.gpr .x3, s.sp, s.c)) == some (0x10c0, 0x1000, true)
#guard ((exec (.addSp .x3 4095) initial).map fun s => s.gpr .x3) == some 0x1fff
#guard (exec (.addSp .x3 4096) initial).isNone
#guard ((exec (.addSp .x3 16) { initial with sp := 0xfffffffffffffff0 }).map
  fun s => s.gpr .x3) == some 0

#guard Instr.asm (.alloc 256) == ["sub sp, sp, #256", "ldr xzr, [sp]"]
#guard Instr.encode (.alloc 256) == some [0xd10403ff, 0xf94003ff]
#guard Instr.asm (.free 256) == ["add sp, sp, #256"]
-- A frame of more than a page: a `sub` and a probe for each of its steps, what is
-- left over beyond pages first; its release, an `add` of its pages, shifted, and
-- one of the rest (the words are LLVM 18's, `llvm-mc -triple=aarch64
-- -show-encoding`).
#guard Instr.asm (.alloc 8208) ==
  ["sub sp, sp, #16", "ldr xzr, [sp]", "sub sp, sp, #4096", "ldr xzr, [sp]", "sub sp, sp, #4096", "ldr xzr, [sp]"]
#guard Instr.encode (.alloc 8208) == some [0xd10043ff, 0xf94003ff, 0xd14007ff, 0xf94003ff, 0xd14007ff, 0xf94003ff]
#guard Instr.asm (.free 8208) == ["add sp, sp, #8192", "add sp, sp, #16"]
#guard Instr.encode (.free 8208) == some [0x91400bff, 0x910043ff]
#guard Instr.encode (.free 8192) == some [0x91400bff]
#guard Instr.asm (.addSp .x3 192) == ["add x3, sp, #192"]

#guard ([Instr.alloc 256, .free 256, .addSp .x3 192].all (·.requires.isEmpty))
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs []) (.addSp .x3 192)).map
  (fun τ => AArch64.Taint.pub τ .x3)) == some true
#guard (AArch64.Taint.push (AArch64.Taint.ofRegs [.x0]) (.alloc 256)).isSome
#guard ((AArch64.Taint.pop (AArch64.Taint.ofRegs [.x0]) (.free 256)).map
  (fun τ => AArch64.Taint.pub τ .x0)) == some true

-- The old frame-depth bound would wrongly report 32 bytes here.
#guard (Code.frame (Instr.push .x30)
  (.frame (.alloc 256) (.block []) (.free 256)) (.pop .x30)).aarch64Depth == 17

/-! Pair frames: `stp xt1, xt2, [sp, #-bytes]!` opens a frame of `bytes`
bytes and saves two registers at its bottom; `ldp xt1, xt2, [sp], #bytes`
restores them and closes it. The words are LLVM 18's (`llvm-mc
-triple=aarch64 -show-encoding`), which Go's assembler (`STP.W (R19, R30),
-16(RSP)`, `LDP.P 16(RSP), (R19, R30)`) also gives. -/

private def pairInit : State := { initial with gpr := fun r => BitVec.ofNat 64 (r.index + 1) }

private def paired := push (.pushPair .x19 .x30 32) pairInit

-- The push moves SP by the frame's size, stores the two registers at the
-- new SP (`t1` at the lower address), and makes the frame writable.
#guard (paired.map fun s =>
  (s.sp, s.wr, s.mem.read 0xfe0 8, s.mem.read 0xfe8 8, s.mem 0xff0, s.c, s.gpr .x19)) ==
    some (0xfe0, [⟨0xfe0, 32⟩, ⟨0x9000, 64⟩], 20, 31, 0xa5, true, 20)
#guard (paired.bind fun s => s.store 0xff0 16 0).isSome
#guard (paired.bind fun s => s.store 0xff8 16 0).isNone

-- The pop loads the two words at SP, then closes the frame.
#guard (paired.bind fun s => (pop (.popPair .x1 .x2 32) s s).map fun t =>
  (t.sp, t.wr, t.rd, t.gpr .x1, t.gpr .x2, t.gpr .x3, t.c)) ==
    some (0x1000, initial.wr, initial.rd, 20, 31, 4, true)
#guard (paired.bind fun s => pop (.popPair .x1 .x1 32) s s).isNone
#guard (paired.bind fun s => pop (.popPair .x1 .x2 16) s s).isNone
#guard (paired.bind fun s => pop (.free 32) s s).isSome
#guard (reserved.bind fun s => pop (.popPair .x1 .x2 256) s s).isSome
#guard (paired.bind fun s => pop (.popPair .x1 .x2 32) s { s with sp := s.sp + 16 }).isNone
#guard (pop (.popPair .x1 .x2 32) pairInit pairInit).isNone

-- The size is a multiple of 16 that `imm7` encodes, and SP does not underflow.
#guard (push (.pushPair .x19 .x30 0) pairInit).isNone
#guard (push (.pushPair .x19 .x30 8) pairInit).isNone
#guard (push (.pushPair .x19 .x30 24) pairInit).isNone
#guard (push (.pushPair .x19 .x30 512) pairInit).isNone
#guard (push (.pushPair .x19 .x30 496) pairInit).isSome
#guard (push (.pushPair .x19 .x30 32) { pairInit with sp := 16 }).isNone
#guard (exec (.pushPair .x19 .x30 32) pairInit).isNone
#guard (exec (.popPair .x19 .x30 32) pairInit).isNone

#guard Instr.encode (.pushPair .x19 .x30 16) == some [0xA9BF7BF3]
#guard Instr.encode (.pushPair .x19 .x20 496) == some [0xA9A153F3]
#guard Instr.encode (.pushPair .x1 .x2 32) == some [0xA9BE0BE1]
#guard Instr.encode (.popPair .x19 .x30 16) == some [0xA8C17BF3]
#guard Instr.encode (.popPair .x19 .x20 496) == some [0xA8DF53F3]
#guard Instr.encode (.popPair .x1 .x2 32) == some [0xA8C20BE1]
#guard Instr.encode (.pushPair .x1 .x2 512) == none
#guard Instr.encode (.popPair .x1 .x2 24) == none
#guard Instr.asm (.pushPair .x19 .x30 16) == ["stp x19, x30, [sp, #-16]!"]
#guard Instr.asm (.popPair .x19 .x30 16) == ["ldp x19, x30, [sp], #16"]
#guard ([Instr.pushPair .x19 .x30 16, .popPair .x19 .x30 16].all (·.requires.isEmpty))

-- A pair push keeps the taint (it stores to the frame, which is secret); a
-- pair pop makes both loaded registers secret and keeps the others.
#guard ((AArch64.Taint.push (AArch64.Taint.ofRegs [.x0, .x19]) (.pushPair .x19 .x30 32)).map
  (fun τ => (AArch64.Taint.pub τ .x0, AArch64.Taint.pub τ .x19))) == some (true, true)
#guard ((AArch64.Taint.pop (AArch64.Taint.ofRegs [.x0, .x19, .x30]) (.popPair .x19 .x30 32)).map
  (fun τ => (AArch64.Taint.pub τ .x0, AArch64.Taint.pub τ .x19, AArch64.Taint.pub τ .x30))) ==
  some (true, false, false)
-- The whole analysis of a pair frame around a block.
#guard ((VG.Taint.check AArch64.taint (AArch64.Taint.ofRegs [.x0, .x19, .x30])
  (.frame (Instr.pushPair .x19 .x30 16) (.block [Instr.addImm .x .x0 .x0 1]) (.popPair .x19 .x30 16))
  (.frame (.block [] 256))).map
  (fun τ => (AArch64.Taint.pub τ .x0, AArch64.Taint.pub τ .x19))) == some (true, false)

#guard (Code.frame (Instr.pushPair .x19 .x30 48) (.block []) (.popPair .x19 .x30 48)).aarch64Depth == 3

-- The residue analyses: a pair frame counts `bytes` into the window, and
-- must fit in it; its push marks each stored slot public iff its register
-- is (bits 32 to 47 of the window's mask, for a frame of 32 bytes at the
-- top of a 64-byte window); its pop makes both registers secret.
#guard (RTaintF.pushF 64 (RTaintB.init, some 0) (.pushPair .x19 .x30 32)).map (·.2) == some (some 32)
#guard (RTaintF.pushF 16 (RTaintB.init, some 0) (.pushPair .x19 .x30 32)).isNone
#guard ((RTaintF.pushF 64 (RTaintB.init, some 0) (.pushPair .x19 .x30 32)).bind
  (RTaintF.popF · (.popPair .x19 .x30 32))).map (fun τ => (τ.2, τ.1.1.1.1.1.mem .x19)) ==
  some (some 0, false)
#guard (RTaintG.pushG 64 (RTaintB.init, some (0, 0, [])) (.pushPair .x19 .x30 32)).map (·.2) ==
  some (some (32, 0xFFFF00000000, []))
#guard ((RTaintG.pushG 64 (RTaintB.init, some (0, 0, [])) (.pushPair .x19 .x30 32)).bind
  (RTaintG.popG · (.popPair .x19 .x30 32))).map
  (fun τ => (τ.2, τ.1.1.1.1.1.mem .x19, τ.1.1.1.1.1.mem .x30, τ.1.1.1.1.1.mem .x0)) ==
  some (some (0, 0xFFFF00000000, []), false, false, true)
-- Pushing the now secret `x19` and `x30` again clears their slots.
#guard (((RTaintG.pushG 64 (RTaintB.init, some (0, 0, [])) (.pushPair .x19 .x30 32)).bind
  (RTaintG.popG · (.popPair .x19 .x30 32))).bind
  (RTaintG.pushG 64 · (.pushPair .x19 .x30 32))).map (·.2) == some (some (32, 0, []))

-- `WP.frameRegPair` as code uses it: a pair frame saving `x30` and `x19`
-- around a body that overwrites `x19` gives both back, and the stack pointer.
example (s : State) (hsp : 16 ≤ s.sp.toNat)
    (hd : ∀ R ∈ s.wr, Region.Disjoint ⟨s.sp - 16, 16⟩ R) :
    WP isa (.frame (.pushPair .x30 .x19 16) (.block [.movz .x .x19 7 0]) (.popPair .x30 .x19 16)) s
      fun s' => s'.gpr .x19 = s.gpr .x19 ∧ s'.gpr .x30 = s.gpr .x30 ∧ s'.sp = s.sp := by
  refine WP.frameRegPair (by decide) hsp hd ?_
  refine Steps.wp_movz fun s' _ => WP.block_nil_iff.mpr fun m u _ => ⟨?_, ?_, rfl⟩
  · show ((s'.write .x .x30 (s.gpr .x30)).write .x .x19 (s.gpr .x19)).gpr .x19 = s.gpr .x19
    rw [RegUpd.gpr_write_self]; exact BitVec.setWidth_eq _
  · show ((s'.write .x .x30 (s.gpr .x30)).write .x .x19 (s.gpr .x19)).gpr .x30 = s.gpr .x30
    rw [RegUpd.gpr_write_of_ne _ _ _ (by decide), RegUpd.gpr_write_self]; exact BitVec.setWidth_eq _

end VG.Test.AArch64Stack
