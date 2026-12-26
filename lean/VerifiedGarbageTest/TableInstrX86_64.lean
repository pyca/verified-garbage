module

import VerifiedGarbage.TCB.Rust
meta import VerifiedGarbage.TCB.Rust
import VerifiedGarbageTest.RenderOnly
meta import VerifiedGarbageTest.RenderOnly
import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract

/-!
# Tables of constants carried by instructions (`aluTbl`, `vmovdquTbl`) on x86-64

A function `() -> u64` that returns 1 plus word 1 of a table of constants:
`lea rdx, [rip + VG_TEST_ALUTBL]` (`leaSym`), `movabs rax, 1`, then `add rax,
QWORD PTR [rdx+8]` (`aluTbl`, carrying the table). It is proven against the
contract of its signature under the plain calling convention, without
`abi.withConsts`: the instruction carries the table's words, and its access
is observed as its offset in the table, 8, whatever the table's address. The
emitter writes the static from the instruction, byte for byte, and refuses a
table two artifacts give different words; the model's semantics read the
word at the table's offset, and fault outside the table, between its words,
or through a base register not holding its address.
-/

namespace VG.Test.TableInstrX86_64
open VG VG.X86_64

def sig : Sig := { params := [], ret := some .u64 }
def name : String := "VG_TEST_ALUTBL"

/-- The table `[7, w]`. -/
def tbl (w : BitVec 64) : List (BitVec 64) := [7, w]

def contract (w : BitVec 64) : Contract isa :=
  sig.contract abi (post := fun m m' r => r.toNat = (1 + w).toNat ∧ m' = m)

def add (w : BitVec 64) : Instr := .aluTbl .add .rax { base := .rdx, disp := 8 } name (tbl w)

def code (w : BitVec 64) : Prog isa := .block [.leaSym .rdx name, .movImm64 .rax 1, add w]

/-- The state after the code. -/
def res (w : BitVec 64) (s : State) : State :=
  let s₂ := (s.setReg .rdx (s.syms name)).setReg .rax 1
  (arithFlags s₂ (1 + w) (decide (2 ^ 64 ≤ (1 : BitVec 64).toNat + w.toNat))
    (addOverflow 1 w (1 + w))).setReg .rax (1 + w)

theorem exec_code (w : BitVec 64) (s : State) :
    execBlock isa [.leaSym .rdx name, .movImm64 .rax 1, add w] s =
      some (res w s, [Leak.addr (BitVec.ofInt 64 8)]) := by
  let s₂ := (s.setReg .rdx (s.syms name)).setReg .rax 1
  have hoff : s₂.ea { base := .rdx, disp := 8 } - s₂.gpr .rdx = BitVec.ofInt 64 8 := by
    simp only [State.ea]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hoff' : s₂.ea { base := .rdx, disp := 8 } - s₂.syms name = BitVec.ofInt 64 8 := hoff
  have h8 : (BitVec.ofInt 64 8).toNat = 8 := by decide
  have e₁ : X86_64.exec (.leaSym .rdx name) s = some (s.setReg .rdx (s.syms name)) := rfl
  have e₂ : X86_64.exec (.movImm64 .rax 1) (s.setReg .rdx (s.syms name)) = some s₂ := rfl
  have e₃ : X86_64.exec (add w) s₂ = execAluW .add .rax w s₂ := by
    have hb : s₂.gpr .rdx = s₂.syms name := rfl
    simp only [X86_64.exec, add, hb, hoff', h8, tbl, List.length_cons, List.length_nil]
    rfl
  have hA : addrs (add w) s₂ = [BitVec.ofInt 64 8] := by simp only [addrs, add, hoff]
  simp only [execBlock, isa, e₁, e₂, e₃, execAluW, Option.map_some, hA]
  rfl

theorem res_gpr (w : BitVec 64) (s : State) (r : Reg) (h1 : r ≠ .rax) (h2 : r ≠ .rdx) :
    (res w s).gpr r = s.gpr r := by
  simp only [res, State.setReg, arithFlags, State.setFlags, h1, h2, ↓reduceIte]

/-- A state satisfying the precondition: the stack at `0x10000`. -/
def sat : State where
  gpr r := if r = .rsp then 0x10000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := []
  syms _ := 0x1000

theorem verified (w : BitVec 64) : Verified target (code w) (contract w) := by
  refine ⟨fun s _ => ?_, .of_leakage (fun _ => [Leak.addr (BitVec.ofInt 64 8)])
      (fun s t s' _ e => ?_) (fun _ _ _ _ _ => rfl), ⟨sat, ?_⟩⟩
  · refine ⟨_, _, .block (exec_code w s), ⟨fun r hr' => ?_, rfl, rfl⟩, ?_⟩
    · have h1 : r ≠ .rax := fun e => by subst e; exact absurd hr' (by decide)
      have h2 : r ≠ .rdx := fun e => by subst e; exact absurd hr' (by decide)
      exact res_gpr w s r h1 h2
    · sig_post [contract, sig, abi, argRegs]
  · cases e with | block e => rw [exec_code w s] at e; cases e; rfl
  · sig_pre [contract, sig, abi, argRegs, stackBelow, sat]

def artifactOf (fn : String) (w : BitVec 64) : EmitArtifact where
  target := .of (renderOnly target) emitter
  api := { module := "test", name := fn, sig := sig, safety := []
           summary := "Returns 1 plus word 1 of its table." }
  code := code w
  contract := contract w
  verified := renderOnly_verified (verified w)
  spSafe := rfl

def artifact : EmitArtifact := artifactOf "vg_test_alutbl" 42

/-- The rendering: the table read through a register, as any memory operand. -/
def expected : String := "/// Returns 1 plus word 1 of its table.
///
/// It returns without secret residue: what it leaves in the registers, the flags and the stack below the caller's stack pointer is determined by what its caller left there and by public data (`Target.noResidue`).
///
/// # Safety
///
///
#[unsafe(naked)]
pub unsafe extern \"sysv64\" fn vg_test_alutbl() -> u64 {
    core::arch::naked_asm!(
        r#\"lea rdx, [rip + {VG_TEST_ALUTBL}]
.base64 \"SMfAAQAAAEgDQgjD\"
.p2align 6\"#,
        VG_TEST_ALUTBL = sym super::consts::VG_TEST_ALUTBL,
    )
}
"

#guard Rust.function artifact (fun _ => "") == expected

-- The emitter writes the static from the instruction's words, byte for byte,
-- and the code may name it without `Artifact.consts`.
#guard (Rust.checkConsts (.of artifact.toArtifact)).isOk && (Rust.checkTables "" [("", Rust.tablesOf artifact)]).isOk
#guard Rust.tables [artifact] == [(name, tbl 42)]
#guard Rust.tableFile "x86_64" name (tbl 42) ==
  Rust.header ++ "//! The table of constants `VG_TEST_ALUTBL` of the verified functions for `x86_64` (`Artifact.consts`).
#![allow(dead_code)]

use super::Table;

/// The table of constants `VG_TEST_ALUTBL` (`Artifact.consts`).
pub static VG_TEST_ALUTBL: Table<16> = Table(*b\"\\
    \\x07\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\
    \\x2a\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\
\");
"

-- Two artifacts carrying the same table: one static. Another giving it other
-- words: refused.
def same : EmitArtifact := artifactOf "vg_test_alutbl_same" 42
def other : EmitArtifact := artifactOf "vg_test_alutbl_other" 41
#guard (Rust.checkTables "" [("a", Rust.tablesOf artifact), ("b", Rust.tablesOf same)]).isOk
#guard Rust.tables [artifact, same] == [(name, tbl 42)]
#guard !(Rust.checkTables "" [("a", Rust.tablesOf artifact), ("b", Rust.tablesOf other)]).isOk
#guard !(Rust.checkTables "" [("b", Rust.tablesOf other), ("a", Rust.tablesOf artifact)]).isOk
-- Nor may one artifact give it two lists of words.
#guard !(Rust.checkTables "" [("a", Rust.tablesOf artifact ++ Rust.tablesOf other)]).isOk

-- The semantics: the word at the table's offset, else a fault.
#guard Instr.asm (add 42) == ["add rax, QWORD PTR [rdx+8]"]
#guard (add 42).requires.isEmpty
#guard isa.writesSp (add 42) == false
-- The access is observed as the offset, wherever the table is.
#guard addrs (add 42) { sat with gpr := fun r => if r = .rdx then 0x1000 else 0 } == [8]
#guard addrs (add 42) { sat with gpr := fun r => if r = .rdx then 0x2000 else 0 } == [8]
#guard ((X86_64.exec (add 42)
  { sat with gpr := fun r => if r = .rdx then 0x1000 else if r = .rax then 1 else 0 }).map fun t =>
    (t.gpr .rax, t.cf, t.zf)) == some (43, some false, some false)
-- Word 0, through an index register.
#guard ((X86_64.exec (.aluTbl .sub .rax { base := .rdx, index := some .rcx, scale := 8 } name (tbl 42))
  { sat with gpr := fun r => if r = .rdx then 0x1000 else if r = .rax then 10 else 0 }).map fun t =>
    t.gpr .rax) == some 3
-- Past the table, and between its words: faults.
#guard (X86_64.exec (.aluTbl .add .rax { base := .rdx, disp := 16 } name (tbl 42))
  { sat with gpr := fun r => if r = .rdx then 0x1000 else 0 }).isNone
#guard (X86_64.exec (.aluTbl .add .rax { base := .rdx, disp := 4 } name (tbl 42))
  { sat with gpr := fun r => if r = .rdx then 0x1000 else 0 }).isNone
-- Below the table: the offset wraps around, and faults.
#guard (X86_64.exec (.aluTbl .add .rax { base := .rdx, disp := -8 } name (tbl 42))
  { sat with gpr := fun r => if r = .rdx then 0x1008 else 0 }).isNone
-- A base register not holding the table's address: faults, even when the
-- address it forms is in the table.
#guard (X86_64.exec (.aluTbl .add .rax { base := .rdx, disp := 8 } name (tbl 42))
  { sat with gpr := fun r => if r = .rdx then 0x0FF8 else 0 }).isNone

/-! ## `vmovdquTbl`: four words of a table into a `ymm` register -/

/-- The table `[8, 9, …, 15]`, whose words differ from their indices. -/
def vtbl : List (BitVec 64) := (List.range 8).map fun j => BitVec.ofNat 64 (8 + j)

def vld (m : MemOp) : Instr := .vmovdquTbl .xmm3 m name vtbl

def at1000 : State := { sat with gpr := fun r => if r = .rdx then 0x1000 else 0 }

-- Printed as any `vmovdqu` load; needs AVX, as `vmovdquLoad`; carries its table.
#guard Instr.asm (vld { base := .rdx, disp := 32 }) == ["vmovdqu ymm3, YMMWORD PTR [rdx+32]"]
#guard (vld { base := .rdx }).requires == ["avx"]
#guard isa.writesSp (vld { base := .rdx }) == false
#guard printer.tables (vld { base := .rdx }) == [(name, vtbl)]
-- The access is observed as the offset, wherever the table is.
#guard addrs (vld { base := .rdx, disp := 32 }) at1000 == [32]
#guard addrs (vld { base := .rdx, disp := 32 })
  { sat with gpr := fun r => if r = .rdx then 0x2000 else 0 } == [32]
-- Words 4 to 7, the first in bits 63:0: the 32 bytes at the offset,
-- little-endian, as `vmovdquLoad .l256` reads them from memory.
#guard ((X86_64.exec (vld { base := .rdx, disp := 32 }) at1000).map fun t => t.ymm .xmm3) ==
  some ((BitVec.ofNat 64 15 ++ BitVec.ofNat 64 14) ++ (BitVec.ofNat 64 13 ++ BitVec.ofNat 64 12))
-- Words 1 to 4, through an index register: any multiple of 8 is allowed.
#guard ((X86_64.exec (vld { base := .rdx, index := some .rcx, scale := 8 })
  { sat with gpr := fun r => if r = .rdx then 0x1000 else if r = .rcx then 1 else 0 }).map
    fun t => t.ymm .xmm3) ==
  some ((BitVec.ofNat 64 12 ++ BitVec.ofNat 64 11) ++ (BitVec.ofNat 64 10 ++ BitVec.ofNat 64 9))
-- Past the table (the last word past its end), and between its words: faults.
#guard (X86_64.exec (vld { base := .rdx, disp := 40 }) at1000).isNone
#guard (X86_64.exec (vld { base := .rdx, disp := 4 }) at1000).isNone
-- Below the table: the offset wraps around, and faults.
#guard (X86_64.exec (vld { base := .rdx, disp := -8 })
  { sat with gpr := fun r => if r = .rdx then 0x1008 else 0 }).isNone
-- A base register not holding the table's address: faults.
#guard (X86_64.exec (vld { base := .rdx, disp := 8 })
  { sat with gpr := fun r => if r = .rdx then 0x0FF8 else 0 }).isNone

/-! ## `vmovdqu32Tbl`: eight words of a table into a `zmm` register -/

/-- The table `[16, 17, …, 31]`. -/
def ztbl : List (BitVec 64) := (List.range 16).map fun j => BitVec.ofNat 64 (16 + j)

def zld (m : MemOp) : Instr := .vmovdqu32Tbl .xmm3 m name ztbl

/-- `zmm3` after the load: words `j` to `j + 7`, the first in bits 63:0. -/
def words (j : Nat) : BitVec 512 :=
  (List.range 8).foldl (fun v k => v ||| BitVec.ofNat 512 ((16 + j + k) <<< (64 * k))) 0

-- Printed and encoded as any `vmovdqu32` load (GNU as 2.42); needs AVX-512F; carries its table.
#guard Instr.asm (zld { base := .rdx, disp := 64 }) == ["vmovdqu32 zmm3, ZMMWORD PTR [rdx+64]"]
#guard Instr.encode (zld { base := .rdx, disp := 64 }) == some [[0x62, 0xf1, 0x7e, 0x48, 0x6f, 0x5a, 0x01]]
#guard Instr.encode (.vmovdqu32Tbl .xmm11 { base := .r9, index := some .r8, disp := 40 } name ztbl) ==
  some [[0x62, 0x11, 0x7e, 0x48, 0x6f, 0x9c, 0x01, 0x28, 0x00, 0x00, 0x00]]
#guard (zld { base := .rdx }).requires == ["avx512f"]
#guard isa.writesSp (zld { base := .rdx }) == false
#guard printer.tables (zld { base := .rdx }) == [(name, ztbl)]
-- The access is observed as the offset, wherever the table is.
#guard addrs (zld { base := .rdx, disp := 32 }) at1000 == [32]
#guard addrs (zld { base := .rdx, disp := 32 })
  { sat with gpr := fun r => if r = .rdx then 0x2000 else 0 } == [32]
-- The 64 bytes at the offset, little-endian, as `vmovdqu32Load` reads them from memory.
#guard ((X86_64.exec (zld { base := .rdx, disp := 64 }) at1000).map fun t => t.zmm .xmm3) == some (words 8)
#guard ((X86_64.exec (zld { base := .rdx, index := some .rcx, scale := 8 })
  { sat with gpr := fun r => if r = .rdx then 0x1000 else if r = .rcx then 1 else 0 }).map
    fun t => t.zmm .xmm3) == some (words 1)
-- Past the table, between its words, below it, and from a base not holding its address: faults.
#guard (X86_64.exec (zld { base := .rdx, disp := 72 }) at1000).isNone
#guard (X86_64.exec (zld { base := .rdx, disp := 4 }) at1000).isNone
#guard (X86_64.exec (zld { base := .rdx, disp := -8 })
  { sat with gpr := fun r => if r = .rdx then 0x1008 else 0 }).isNone
#guard (X86_64.exec (zld { base := .rdx, disp := 8 })
  { sat with gpr := fun r => if r = .rdx then 0x0FF8 else 0 }).isNone

/-! ## `ememTbl`: an `EVEX` instruction with a table's words as its memory source -/

/-- `op` into `d` from the table `ztbl` at `m`. -/
def eld (op : EMemOp) (d : VReg) (m : MemOp) : Instr := .ememTbl op d m name ztbl

/-- The four lanes of `d` in `t`, as 512 bits. -/
def lanes (t : State) (d : VReg) : BitVec 512 := t.vz d 3 ++ t.vz d 2 ++ t.vz d 1 ++ t.vz d 0

/-- Two quadwords of a lane. -/
def qq (hi lo : Nat) : BitVec 128 := BitVec.ofNat 64 hi ++ BitVec.ofNat 64 lo

-- Printed and encoded as the same instruction of `emem` (GNU as 2.42, and its
-- `objdump`), with registers of all thirty-two; needs what that needs; carries its table.
#guard Instr.asm (eld .vmovdqu32 (.hi .xmm20) { base := .rdx, disp := 64 }) ==
  ["vmovdqu32 zmm20, ZMMWORD PTR [rdx+64]"]
#guard Instr.encode (eld .vmovdqu32 (.hi .xmm20) { base := .rdx, disp := 64 }) ==
  some [[0x62, 0xe1, 0x7e, 0x48, 0x6f, 0x62, 0x01]]
#guard Instr.encode (eld (.vprolvq (.hi .xmm17)) (.hi .xmm20) { base := .rdx, disp := 64 }) ==
  some [[0x62, 0xe2, 0xf5, 0x40, 0x15, 0x62, 0x01]]
#guard Instr.encode (eld (.bin .vpxorq (.lo .xmm15)) (.lo .xmm0)
    { base := .r8, index := some .rcx, scale := 8, disp := 40 }) ==
  some [[0x62, 0xd1, 0x85, 0x48, 0xef, 0x84, 0xc8, 0x28, 0x00, 0x00, 0x00]]
#guard Instr.encode (eld .vpbroadcastq (.hi .xmm20) { base := .rdx, disp := 120 }) ==
  some [[0x62, 0xe2, 0xfd, 0x48, 0x59, 0x62, 0x0f]]
#guard (eld (.vprolvq (.hi .xmm17)) (.hi .xmm20) { base := .rdx }).requires == ["avx512f"]
#guard isa.writesSp (eld .vmovdqu32 (.hi .xmm20) { base := .rdx }) == false
#guard printer.tables (eld .vmovdqu32 (.hi .xmm20) { base := .rdx }) == [(name, ztbl)]
#guard addrs (eld .vmovdqu32 (.hi .xmm20) { base := .rdx, disp := 32 })
  { sat with gpr := fun r => if r = .rdx then 0x2000 else 0 } == [32]
-- A load: the 64 bytes at the offset, little-endian, as `vmovdqu32Tbl` reads them.
#guard ((X86_64.exec (eld .vmovdqu32 (.hi .xmm20) { base := .rdx, disp := 64 }) at1000).map
  fun t => lanes t (.hi .xmm20)) == some (words 8)
-- `vprolvq` with the words as the counts: 1 rotated left by 24 to 31 (words 8 to 15).
#guard ((X86_64.exec (eld (.vprolvq (.hi .xmm17)) (.hi .xmm20) { base := .rdx, disp := 64 })
    (at1000.setVz (.hi .xmm17) (qq 1 1) (qq 1 1) (qq 1 1) (qq 1 1))).map fun t => lanes t (.hi .xmm20)) ==
  some (qq (2 ^ 31) (2 ^ 30) ++ qq (2 ^ 29) (2 ^ 28) ++ qq (2 ^ 27) (2 ^ 26) ++ qq (2 ^ 25) (2 ^ 24))
-- `vpxorq` with the words as the second source.
#guard ((X86_64.exec (eld (.bin .vpxorq (.lo .xmm15)) (.lo .xmm0) { base := .rdx, disp := 64 })
    (at1000.setVz (.lo .xmm15) (qq 1 1) (qq 1 1) (qq 1 1) (qq 1 1))).map fun t => lanes t (.lo .xmm0)) ==
  some (qq 30 31 ++ qq 28 29 ++ qq 26 27 ++ qq 24 25)
-- An 8-byte source reads one word: the last of the table, in every quadword.
#guard ((X86_64.exec (eld .vpbroadcastq (.hi .xmm20) { base := .rdx, disp := 120 }) at1000).map
  fun t => lanes t (.hi .xmm20)) == some (qq 31 31 ++ qq 31 31 ++ qq 31 31 ++ qq 31 31)
-- Past the table, between its words, below it, and from a base not holding its address: faults.
#guard (X86_64.exec (eld .vmovdqu32 (.hi .xmm20) { base := .rdx, disp := 72 }) at1000).isNone
#guard (X86_64.exec (eld .vpbroadcastq (.hi .xmm20) { base := .rdx, disp := 128 }) at1000).isNone
#guard (X86_64.exec (eld .vmovdqu32 (.hi .xmm20) { base := .rdx, disp := 4 }) at1000).isNone
#guard (X86_64.exec (eld .vmovdqu32 (.hi .xmm20) { base := .rdx, disp := -8 })
  { sat with gpr := fun r => if r = .rdx then 0x1008 else 0 }).isNone
#guard (X86_64.exec (eld .vmovdqu32 (.hi .xmm20) { base := .rdx, disp := 8 })
  { sat with gpr := fun r => if r = .rdx then 0x0FF8 else 0 }).isNone
-- `vmovdqa64` needs its address a multiple of 64.
#guard (X86_64.exec (eld .vmovdqa64 (.hi .xmm20) { base := .rdx, disp := 64 }) at1000).isSome
#guard (X86_64.exec (eld .vmovdqa64 (.hi .xmm20) { base := .rdx, disp := 8 }) at1000).isNone

end VG.Test.TableInstrX86_64
