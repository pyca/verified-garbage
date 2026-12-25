module

import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Inline
meta import VerifiedGarbage.Proof.Framework.AArch64.Inline

/-!
# AArch64 condition flags: ADDS/SUBS, TST, CCMP, CSEL, CSNEG and B.cond; and TBZ and TBNZ

Expected results below were produced by the same instructions in a Clang
inline-assembly probe on an Apple M1 Max (macOS 27), the flags set beforehand
with `msr nzcv` and read back with `mrs`: NZCV is written as a nibble (N in
bit 3, V in bit 0). Those of B.cond, TBZ and TBNZ were produced the same way on an Arm
Neoverse-N1 (Linux, in a virtual machine). These are instruction-semantic checks, not cryptographic
known-answer vectors.
-/

namespace VG.Test.AArch64Flags
open AArch64

def input (f : Nat) (a b : BitVec 64) : State where
  gpr r := if r = .x1 then a else if r = .x2 then b else 0xdeadbeefdeadbeef
  sp := 0x1000
  nf := f.testBit 3
  zf := f.testBit 2
  c := f.testBit 1
  vf := f.testBit 0
  mem _ := 0
  rd := []
  wr := []

def nzcv (s : State) : Nat :=
  8 * s.nf.toNat + 4 * s.zf.toNat + 2 * s.c.toNat + s.vf.toNat

def run (f : Nat) (a b : BitVec 64) (i : Instr) : Option (BitVec 64 × Nat) :=
  (exec i (input f a b)).map fun s => (s.gpr .x0, nzcv s)

def flagsAfter (f : Nat) (a b : BitVec 64) (i : Instr) : Option Nat := (exec i (input f a b)).map nzcv

#guard run 0 0x7fffffffffffffff 0x0000000000000001 (.adds .x .x0 .x1 .x2) == some (0x8000000000000000, 0x9)
#guard run 0 0xffffffffffffffff 0x0000000000000001 (.adds .x .x0 .x1 .x2) == some (0x0000000000000000, 0x6)
#guard run 0 0x8000000000000000 0x8000000000000000 (.adds .x .x0 .x1 .x2) == some (0x0000000000000000, 0x7)
#guard run 0 0x0000000000000001 0x0000000000000002 (.adds .x .x0 .x1 .x2) == some (0x0000000000000003, 0x0)
#guard run 0 0xdeadbeef7fffffff 0x0000000000000001 (.adds .w .x0 .x1 .x2) == some (0x0000000080000000, 0x9)
#guard run 0 0x00000000ffffffff 0x0000000000000001 (.adds .w .x0 .x1 .x2) == some (0x0000000000000000, 0x6)
#guard run 0 0x0000000000000005 0x0000000000000005 (.subs .x .x0 .x1 .x2) == some (0x0000000000000000, 0x6)
#guard run 0 0x0000000000000003 0x0000000000000005 (.subs .x .x0 .x1 .x2) == some (0xfffffffffffffffe, 0x8)
#guard run 0 0x8000000000000000 0x0000000000000001 (.subs .x .x0 .x1 .x2) == some (0x7fffffffffffffff, 0x3)
#guard run 0 0x0000000000000005 0x0000000000000003 (.subs .x .x0 .x1 .x2) == some (0x0000000000000002, 0x2)
#guard flagsAfter 0 0x8000000000000001 0x8000000000000000 (.tst .x .x1 .x2) == some 0x8
#guard flagsAfter 0 0x0000000000000002 0x0000000000000001 (.tst .x .x1 .x2) == some 0x4
#guard flagsAfter 0 0x0000000000000003 0x0000000000000001 (.tst .x .x1 .x2) == some 0x0
#guard flagsAfter 0 0xffffffff00000000 0xffffffff00000000 (.tst .w .x1 .x2) == some 0x4
#guard flagsAfter 0 0x0000000080000000 0x00000000ffffffff (.tst .w .x1 .x2) == some 0x8
#guard flagsAfter 0 0x0000000000000005 0 (.ccmp .x .x1 5 8 .eq) == some 0x8
#guard flagsAfter 4 0x0000000000000005 0 (.ccmp .x .x1 5 8 .eq) == some 0x6
#guard flagsAfter 4 0x0000000000000003 0 (.ccmp .x .x1 5 0 .eq) == some 0x8
#guard flagsAfter 0 0x0000000000000003 0 (.ccmp .x .x1 7 6 .ne) == some 0x8
#guard flagsAfter 8 0x0000000000000000 0 (.ccmp .x .x1 0 8 .ne) == some 0x6
#guard flagsAfter 9 0x0000000000000001 0 (.ccmp .x .x1 31 15 .ge) == some 0x8
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0xfedcba9876543210
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0xfedcba9876543210
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0xfedcba9876543210
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdf0
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0xfedcba9876543210
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0x0123456789abcdef
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0xfedcba9876543210
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdf0
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0xfedcba9876543210
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0xfedcba9876543210
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0xfedcba9876543210
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdf0
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0xfedcba9876543210
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0x0123456789abcdef
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0xfedcba9876543210
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0x0123456789abcdef
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdf0
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0xfedcba9876543210
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdf0
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdf0
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0xfedcba9876543210
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0x0123456789abcdef
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdf0
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdf0
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0xfedcba9876543210
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdf0
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdf0
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0xfedcba9876543210
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0x0123456789abcdef
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdf0
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdf0
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0xfedcba9876543210
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0x0123456789abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0xfedcba9876543210
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdf0
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0xfedcba9876543210
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0xfedcba9876543210
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0xfedcba9876543210
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdf0
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0xfedcba9876543210
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0x0123456789abcdef
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0xfedcba9876543210
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0x0123456789abcdef
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdf0
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0xfedcba9876543210
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0xfedcba9876543210
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0x0123456789abcdef
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0xfedcba9876543210
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdf0
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0xfedcba9876543210
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0x0123456789abcdef
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdf0
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdf0
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0xfedcba9876543210
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdf0
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdf0
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0xfedcba9876543210
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0x0123456789abcdef
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdf0
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdf0
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .lt)).map (·.1) == some 0xfedcba9876543210
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .hi)).map (·.1) == some 0xfedcba9876543210
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.cselc .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.csneg .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdf0
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.csneg .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdf0

-- CSINV, computed under `qemu-aarch64`, and its words by `aarch64-linux-gnu-as`.
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 0 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 3 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 5 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 7 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 10 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 11 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 12 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 13 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 14 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ge)).map (·.1) == some 0x0123456789abcdef
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ne)).map (·.1) == some 0x0123456789abcdef
#guard (run 15 0x0123456789abcdef 0xfedcba9876543210 (.csinv .w .x0 .x1 .x2 .lt)).map (·.1) == some 0x0000000089abcdef
#guard (run 4 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .eq)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .hs)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .lo)).map (·.1) == some 0x0123456789abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .mi)).map (·.1) == some 0x0123456789abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .pl)).map (·.1) == some 0x0123456789abcdef
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .vs)).map (·.1) == some 0x0123456789abcdef
#guard (run 1 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .vc)).map (·.1) == some 0x0123456789abcdef
#guard (run 2 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .hi)).map (·.1) == some 0x0123456789abcdef
#guard (run 6 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .ls)).map (·.1) == some 0x0123456789abcdef
#guard (run 9 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .gt)).map (·.1) == some 0x0123456789abcdef
#guard (run 8 0x0123456789abcdef 0xfedcba9876543210 (.csinv .x .x0 .x1 .x2 .le)).map (·.1) == some 0x0123456789abcdef
#guard Instr.asm (.csinv .x .x0 .x1 .x2 .ge) == ["csinv x0, x1, x2, ge"]
#guard Instr.asm (.csinv .w .x3 .x4 .x5 .lt) == ["csinv w3, w4, w5, lt"]
#guard Instr.encode (.csinv .x .x0 .x1 .x2 .ge) == some [0xDA82A020]
#guard Instr.encode (.csinv .w .x3 .x4 .x5 .lt) == some [0x5A85B083]
#guard Instr.requires (.csinv .x .x0 .x1 .x2 .lt) == []
#guard dstOf (.csinv .x .x0 .x1 .x2 .ge) == some .x0

-- Encodable immediates only.
#guard exec (.ccmp .x .x1 32 0 .eq) (input 0 0 0) |>.isNone
#guard exec (.ccmp .x .x1 0 16 .eq) (input 0 0 0) |>.isNone

-- No optional CPU features, and the framework recognizes writes.
#guard Instr.requires (.tst .x .x1 .x2) == []
#guard Instr.requires (.ccmp .x .x1 0 8 .ne) == []
#guard Instr.requires (.csneg .x .x0 .x1 .x2 .lt) == []
#guard dstOf (.cselc .x .x0 .x1 .x2 .ge) == some .x0
#guard dstOf (.csneg .x .x0 .x1 .x2 .ge) == some .x0
#guard dstOf (.tst .x .x1 .x2) == none

#guard Instr.asm (.tst .x .x3 .x11) == ["tst x3, x11"]
#guard Instr.asm (.tst .w .x3 .x11) == ["tst w3, w11"]
#guard Instr.asm (.ccmp .x .x1 0 8 .ne) == ["ccmp x1, #0, #8, ne"]
#guard Instr.asm (.cselc .x .x0 .x1 .x2 .ge) == ["csel x0, x1, x2, ge"]
#guard Instr.asm (.csneg .w .x0 .x1 .x2 .lt) == ["csneg w0, w1, w2, lt"]

-- The flags are not tracked, so a value selected by them is secret, and
-- instructions writing only the flags keep the public registers.
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x1, .x2])
  (.cselc .x .x0 .x1 .x2 .ge)).map (AArch64.Taint.pub · .x0)) == some false
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x1, .x2])
  (.csneg .x .x0 .x1 .x2 .ge)).map (AArch64.Taint.pub · .x0)) == some false
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x1, .x2])
  (.tst .x .x1 .x2)).map (AArch64.Taint.pub · .x1)) == some true
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs [.x1, .x2])
  (.ccmp .x .x1 0 8 .ne)).map (AArch64.Taint.pub · .x1)) == some true

/-- Whether `b.cond` is taken, with NZCV from 0 to 15. -/
def taken (c : Cond) : String :=
  String.join ((List.range 16).map fun f => match eval c (input f 0 0) with
    | some true => "1" | some false => "0" | none => "?")

#guard taken .eq == "0000111100001111"
#guard taken .ne == "1111000011110000"
#guard taken .hs == "0011001100110011"
#guard taken .lo == "1100110011001100"
#guard taken .mi == "0000000011111111"
#guard taken .pl == "1111111100000000"
#guard taken .hi == "0011000000110000"
#guard taken .ls == "1100111111001111"
#guard taken .ge == "1010101001010101"
#guard taken .lt == "0101010110101010"
#guard taken .gt == "1010000001010000"
#guard taken .le == "0101111110101111"

-- They print as the condition's name.
#guard [Cond.eq, .ne, .hs, .lo, .mi, .pl, .hi, .ls, .ge, .lt, .gt, .le].map (printer.branch · "2b") ==
  ["b.eq 2b", "b.ne 2b", "b.hs 2b", "b.lo 2b", "b.mi 2b", "b.pl 2b", "b.hi 2b", "b.ls 2b",
    "b.ge 2b", "b.lt 2b", "b.gt 2b", "b.le 2b"].map ([.text ·])

-- The flags are not tracked, so no branch on them is public.
#guard [Cond.eq, .ne, .hs, .lo, .mi, .pl, .hi, .ls, .ge, .lt, .gt, .le].all fun c => !AArch64.Taint.condPub (AArch64.Taint.ofRegs [.x0, .x1]) c

/-! ## `tbz` and `tbnz` -/

/-- Whether `tbz` and `tbnz` of each bit of `bs` are taken, with `a` in `x1`. -/
def bits (a : BitVec 64) (bs : List Nat) : List (Option Bool × Option Bool) :=
  bs.map fun b => (eval (.bitClear .x1 b) (input 0 a 0), eval (.bitSet .x1 b) (input 0 a 0))

def no : Option Bool × Option Bool := (some true, some false)
def yes : Option Bool × Option Bool := (some false, some true)

#guard bits 0x0000000000000005 [0, 1, 2, 3, 63] == [yes, no, yes, no, no]
#guard bits 0xfffffffffffffff7 [0, 1, 2, 3, 63] == [yes, yes, yes, no, yes]
#guard bits 0x8000000100000000 [0, 31, 32, 33, 62, 63] == [no, no, yes, no, no, yes]
#guard bits 0x7ffffffe80000000 [30, 31, 32, 33, 62, 63] == [no, yes, no, yes, yes, no]
-- A register has no bit 64, and the instruction no field for it.
#guard bits 0 [64, 127] == [(none, none), (none, none)] && bits (-1) [64, 127] == [(none, none), (none, none)]

#guard [Cond.bitClear .x3 0, .bitSet .x30 63].map (printer.branch · "2b") ==
  [[.text "tbz x3, #0, 2b"], [.text "tbnz x30, #63, 2b"]]

-- The branch is on a secret unless its register is public.
#guard [Cond.bitClear .x1 0, .bitSet .x1 0].all fun c =>
  AArch64.Taint.condPub (AArch64.Taint.ofRegs [.x1]) c && !AArch64.Taint.condPub (AArch64.Taint.ofRegs [.x0, .x2]) c

end VG.Test.AArch64Flags
