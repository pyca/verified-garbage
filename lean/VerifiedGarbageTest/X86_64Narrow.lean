module

import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-!
# Semantics tests for x86-64 forms of 8, 16 and 32 bits, conditions, arithmetic on memory, and byte vectors

Each expected value was measured on an x86-64 CPU (an Intel Xeon, family 6,
model 106, stepping 6), by running the instruction's machine code on the same
inputs and reading the general-purpose and `ymm` registers, RFLAGS (with
`pushfq`) and memory after it, and is compared with the model's result (from
`popcnt` of 32 bits to `pmaddubsw`, on an AMD Ryzen 5 5600X instead, and for
`imul r32, r32, imm32`, on an Intel Xeon 6975P-C). Only the `?`s are not
measured: the flags that the SDM leaves undefined, and the model too.
-/

namespace VG.Test.X86_64Narrow

open X86_64

/-- The writable region of memory. -/
def buf : Addr := 0x10000000

/-- Byte `a` of memory before each instruction, as it was on the CPU. -/
def byte (a : Addr) : Byte := BitVec.ofNat 8 ((a - buf).toNat * 37 + 11)

/-- A flag, from `0`, `1`, or `?` for an undefined one. -/
def flag (c : Char) : Option Bool := if c = '?' then none else some (c = '1')

/-- A state with CF, ZF, SF and OF from `f`, the registers of `g` (7 in the
others) and the vector registers of `x` (0 in the others), as bits 127:0 and 255:128. -/
def st (f : String) (g : List (Reg × BitVec 64)) (x : List (XReg × BitVec 128 × BitVec 128)) : State where
  gpr r := (g.lookup r).getD 7
  cf := flag (f.toList.getD 0 '?')
  zf := flag (f.toList.getD 1 '?')
  sf := flag (f.toList.getD 2 '?')
  of := flag (f.toList.getD 3 '?')
  xmm r := ((x.lookup r).getD (0, 0)).1
  ymmHi r := ((x.lookup r).getD (0, 0)).2
  mem := byte
  rd := [⟨buf + 65536, 64⟩]
  wr := [⟨buf, 65536⟩]

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def gprs : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def xregs : List XReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

/-- What `i` does to `st f g x`: CF, ZF, SF and OF after it, and every register
and every byte of memory near its operand (by its offset in the region) that it changed. -/
def run (f : String) (g : List (Reg × BitVec 64)) (i : Instr) (x : List (XReg × BitVec 128 × BitVec 128) := []) : String :=
  let s := st f g x
  match exec i s with
  | none => "fault"
  | some t =>
    let fl := String.join ([t.cf, t.zf, t.sf, t.of].map fun
      | none => "?" | some b => if b then "1" else "0")
    let gs := gprs.filterMap fun r => if t.gpr r = s.gpr r then none else some s!"{r.name}={hex (t.gpr r).toNat}"
    let xs := xregs.filterMap fun r =>
      if t.xmm r = s.xmm r ∧ t.ymmHi r = s.ymmHi r then none
      else some s!"x{r.num}={hex (t.ymmHi r).toNat}:{hex (t.xmm r).toNat}"
    let ms := (addrs i s).flatMap fun a => (List.range 48).filterMap fun k =>
      let a := a - 16 + BitVec.ofNat 64 k
      if t.mem a = s.mem a then none else some s!"{hex (a - buf).toNat}:{hex (t.mem a).toNat}"
    " ".intercalate (fl :: gs ++ xs ++ ms)

def code (i : Instr) (t : String) (b : List Nat) : Bool :=
  i.asm == [t] && i.encode == some [b] && (printer.unencodable i).isNone

/-! ## `mov m8, imm8`, `mov r8, m8`, `mov r16, m16`, `movzx r, r8` and `movzx r, r16` -/

#guard run "1010" [(.rax, 0x10000100)] (.storeImm8 { base := .rax } 0x0) == "1010 100:0"
#guard run "1010" [(.rax, 0x10000100)] (.storeImm8 { base := .rax } 0x7f) == "1010 100:7f"
#guard run "1010" [(.rax, 0x10000100)] (.storeImm8 { base := .rax } 0xff) == "1010 100:ff"
#guard run "0101" [(.rax, 0x10000100), (.rcx, 0xfedcba9876543210)] (.movLow8 .rcx { base := .rax }) == "0101 rcx=fedcba987654320b"
#guard run "1010" [(.rax, 0x10000100), (.r9, 0xfedcba9876543210)] (.movLow16 .r9 { base := .rax }) == "1010 r9=fedcba987654300b"
#guard run "0101" [(.rax, 0x10000104), (.rcx, 0xfedcba9876543210)] (.movLow8 .rcx { base := .rax }) == "0101 rcx=fedcba987654329f"
#guard run "1010" [(.rax, 0x10000104), (.r9, 0xfedcba9876543210)] (.movLow16 .r9 { base := .rax }) == "1010 r9=fedcba987654c49f"
#guard run "0101" [(.rax, 0x10000104)] (.movLow8 .rax { base := .rax }) == "0101 rax=1000019f"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rax, 0xffffffffffffffff)] (.movzx8r .rax .rsi) == "1111 rax=10"
#guard run "0000" [(.rsi, 0xfedcba987654b210), (.rax, 0xffffffffffffffff)] (.movzx16r .rax .rsi) == "0000 rax=b210"
#guard run "1111" [(.rsi, 0xfedcba987654b210), (.rax, 0xffffffffffffffff)] (.movzx16rq .rax .rsi) == "1111 rax=b210"
#guard run "1111" [(.rsi, 0xffffffffffffff80), (.rax, 0xffffffffffffffff)] (.movzx8r .rax .rsi) == "1111 rax=80"
#guard run "0000" [(.rsi, 0xffffffffffffff80), (.rax, 0xffffffffffffffff)] (.movzx16r .rax .rsi) == "0000 rax=ff80"
#guard run "1111" [(.rsi, 0xffffffffffffff80), (.rax, 0xffffffffffffffff)] (.movzx16rq .rax .rsi) == "1111 rax=ff80"

/-! ## `cmp r8, r8` and `cmp m, r` -/

#guard run "0000" [(.rsi, 0x1122334455667705), (.rcx, 0x5)] (.cmp8 .rsi .rcx) == "0100"
#guard run "0000" [(.rsi, 0x80), (.rcx, 0x1)] (.cmp8 .rsi .rcx) == "0001"
#guard run "0000" [(.rsi, 0x7f), (.rcx, 0xff)] (.cmp8 .rsi .rcx) == "1011"
#guard run "0000" [(.rsi, 0x1122334455667701), (.rcx, 0x102)] (.cmp8 .rsi .rcx) == "1010"
#guard run "0000" [(.rsi, 0xff), (.rcx, 0x7f)] (.cmp8 .rsi .rcx) == "0010"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0xa57a)] (.cmpMem .b { base := .rax } .rcx) == "0100"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0x7b)] (.cmpMem .b { base := .rax } .rcx) == "1010"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0xfa)] (.cmpMem .b { base := .rax } .rcx) == "1011"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xa59f)] (.cmpMem .b { base := .rax } .rcx) == "0100"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xa0)] (.cmpMem .b { base := .rax } .rcx) == "1010"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x1f)] (.cmpMem .b { base := .rax } .rcx) == "0010"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0xa59f7a)] (.cmpMem .w { base := .rax } .rcx) == "0100"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0x9f7b)] (.cmpMem .w { base := .rax } .rcx) == "1010"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0x1f7a)] (.cmpMem .w { base := .rax } .rcx) == "0010"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xa5c49f)] (.cmpMem .w { base := .rax } .rcx) == "0100"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xc4a0)] (.cmpMem .w { base := .rax } .rcx) == "1010"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x449f)] (.cmpMem .w { base := .rax } .rcx) == "0010"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0xa5e9c49f7a)] (.cmpMem .d { base := .rax } .rcx) == "0100"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0xe9c49f7b)] (.cmpMem .d { base := .rax } .rcx) == "1010"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0x69c49f7a)] (.cmpMem .d { base := .rax } .rcx) == "0010"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xa50ee9c49f)] (.cmpMem .d { base := .rax } .rcx) == "0100"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xee9c4a0)] (.cmpMem .d { base := .rax } .rcx) == "1010"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x8ee9c49f)] (.cmpMem .d { base := .rax } .rcx) == "1011"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0x7d58330ee9c49f7a)] (.cmpMem .q { base := .rax } .rcx) == "0100"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0x7d58330ee9c49f7b)] (.cmpMem .q { base := .rax } .rcx) == "1010"
#guard run "0000" [(.rax, 0x10000103), (.rcx, 0xfd58330ee9c49f7a)] (.cmpMem .q { base := .rax } .rcx) == "1011"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xa27d58330ee9c49f)] (.cmpMem .q { base := .rax } .rcx) == "0100"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xa27d58330ee9c4a0)] (.cmpMem .q { base := .rax } .rcx) == "1010"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x227d58330ee9c49f)] (.cmpMem .q { base := .rax } .rcx) == "0010"

/-! ## `shl r8, n`, `rol` and `sar` -/

#guard run "1010" [(.rcx, 0x1122334455667740)] (.shl8 .rcx 1) == "0011 rcx=1122334455667780"
#guard run "1010" [(.rcx, 0x11223344556677c1)] (.shl8 .rcx 1) == "1010 rcx=1122334455667782"
#guard run "1010" [(.rcx, 0x1122334455667780)] (.shl8 .rcx 1) == "1101 rcx=1122334455667700"
#guard run "1010" [(.rcx, 0x1122334455667725)] (.shl8 .rcx 3) == "100? rcx=1122334455667728"
#guard run "1010" [(.rcx, 0x1122334455667703)] (.shl8 .rcx 7) == "101? rcx=1122334455667780"
#guard run "1010" [(.rcx, 0x112233445566770f)] (.shl8 .rcx 4) == "001? rcx=11223344556677f0"
#guard run "1010" [(.rdx, 0x8000000000000001)] (.shift .rol .rdx 1) == "1011 rdx=3"
#guard run "1010" [(.rdx, 0x4000000000000000)] (.shift .rol .rdx 1) == "0011 rdx=8000000000000000"
#guard run "1010" [(.rdx, 0xfedcba9876543210)] (.shift .rol .rdx 17) == "101? rdx=7530eca86421fdb9"
#guard run "1010" [(.rdx, 0x8000000000000002)] (.shift .rol .rdx 63) == "101? rdx=4000000000000001"
#guard run "1010" [(.rdx, 0x80)] (.shift .rol .rdx 8) == "001? rdx=8000"
#guard run "0101" [(.rdx, 0xffffffff80000001)] (.shift32 .rol .rdx 1) == "1101 rdx=3"
#guard run "0101" [(.rdx, 0x40000000)] (.shift32 .rol .rdx 1) == "0101 rdx=80000000"
#guard run "0101" [(.rdx, 0xfedcba9876543210)] (.shift32 .rol .rdx 13) == "010? rdx=86420eca"
#guard run "0101" [(.rdx, 0x80000002)] (.shift32 .rol .rdx 31) == "110? rdx=40000001"
#guard run "1010" [(.rdx, 0x8000000000000001)] (.shift .sar .rdx 1) == "1010 rdx=c000000000000000"
#guard run "1010" [(.rdx, 0x4000000000000000)] (.shift .sar .rdx 1) == "0000 rdx=2000000000000000"
#guard run "1010" [(.rdx, 0xfedcba9876543210)] (.shift .sar .rdx 17) == "001? rdx=ffffff6e5d4c3b2a"
#guard run "1010" [(.rdx, 0x8000000000000002)] (.shift .sar .rdx 63) == "001? rdx=ffffffffffffffff"
#guard run "1010" [(.rdx, 0x80)] (.shift .sar .rdx 8) == "110? rdx=0"
#guard run "0101" [(.rdx, 0xffffffff80000001)] (.shift32 .sar .rdx 1) == "1010 rdx=c0000000"
#guard run "0101" [(.rdx, 0x40000000)] (.shift32 .sar .rdx 1) == "0000 rdx=20000000"
#guard run "0101" [(.rdx, 0xfedcba9876543210)] (.shift32 .sar .rdx 13) == "100? rdx=3b2a1"
#guard run "0101" [(.rdx, 0x80000002)] (.shift32 .sar .rdx 31) == "001? rdx=ffffffff"

/-! ## `lea r32, m`, `inc r32`, `dec r32`, `neg r64` -/

#guard run "1010" [(.rax, 0x10), (.rcx, 0x20), (.rdx, 0xffffffffffffffff)] (.lea32 .rdx { base := .rax, index := some .rcx, scale := 4, disp := -9 }) == "1010 rdx=87"
#guard run "1010" [(.rax, 0xffffffff), (.rcx, 0x40000001), (.rdx, 0xffffffffffffffff)] (.lea32 .rdx { base := .rax, index := some .rcx, scale := 4, disp := -9 }) == "1010 rdx=fffffffa"
#guard run "1010" [(.rax, 0x0), (.rcx, 0x1), (.rdx, 0xffffffffffffffff)] (.lea32 .rdx { base := .rax, index := some .rcx, scale := 4, disp := -9 }) == "1010 rdx=fffffffb"
#guard run "0111" [(.r9, 0xffffffff7fffffff)] (.inc32 .r9) == "0011 r9=80000000"
#guard run "0111" [(.r9, 0xffffffff80000000)] (.inc32 .r9) == "0010 r9=80000001"
#guard run "0111" [(.r9, 0xffffffff)] (.inc32 .r9) == "0100 r9=0"
#guard run "0111" [(.r9, 0x1)] (.inc32 .r9) == "0000 r9=2"
#guard run "0111" [(.r9, 0x0)] (.inc32 .r9) == "0000 r9=1"
#guard run "1000" [(.r9, 0xffffffff7fffffff)] (.inc32 .r9) == "1011 r9=80000000"
#guard run "1000" [(.r9, 0xffffffff80000000)] (.inc32 .r9) == "1010 r9=80000001"
#guard run "1000" [(.r9, 0xffffffff)] (.inc32 .r9) == "1100 r9=0"
#guard run "1000" [(.r9, 0x1)] (.inc32 .r9) == "1000 r9=2"
#guard run "1000" [(.r9, 0x0)] (.inc32 .r9) == "1000 r9=1"
#guard run "0111" [(.r9, 0xffffffff7fffffff)] (.dec32 .r9) == "0000 r9=7ffffffe"
#guard run "0111" [(.r9, 0xffffffff80000000)] (.dec32 .r9) == "0001 r9=7fffffff"
#guard run "0111" [(.r9, 0xffffffff)] (.dec32 .r9) == "0010 r9=fffffffe"
#guard run "0111" [(.r9, 0x1)] (.dec32 .r9) == "0100 r9=0"
#guard run "0111" [(.r9, 0x0)] (.dec32 .r9) == "0010 r9=ffffffff"
#guard run "1000" [(.r9, 0xffffffff7fffffff)] (.dec32 .r9) == "1000 r9=7ffffffe"
#guard run "1000" [(.r9, 0xffffffff80000000)] (.dec32 .r9) == "1001 r9=7fffffff"
#guard run "1000" [(.r9, 0xffffffff)] (.dec32 .r9) == "1010 r9=fffffffe"
#guard run "1000" [(.r9, 0x1)] (.dec32 .r9) == "1100 r9=0"
#guard run "1000" [(.r9, 0x0)] (.dec32 .r9) == "1010 r9=ffffffff"
#guard run "0101" [(.r9, 0x0)] (.neg .r9) == "0100"
#guard run "0101" [(.r9, 0x1)] (.neg .r9) == "1010 r9=ffffffffffffffff"
#guard run "0101" [(.r9, 0x8000000000000000)] (.neg .r9) == "1011"
#guard run "0101" [(.r9, 0xffffffffffffffff)] (.neg .r9) == "1000 r9=1"
#guard run "0101" [(.r9, 0x100000000)] (.neg .r9) == "1010 r9=ffffffff00000000"

/-! ## `imul r32, r32`, `imul r32, r32, imm32`, `bt r32, n`, `bts r32, r32` -/

#guard run "0011" [(.rdx, 0x7), (.rcx, 0xffffffff00000006)] (.imul32 .rdx .rcx) == "0??0 rdx=2a"
#guard run "0011" [(.rdx, 0x10000), (.rcx, 0x8000)] (.imul32 .rdx .rcx) == "1??1 rdx=80000000"
#guard run "0011" [(.rdx, 0xffffffff), (.rcx, 0x80000000)] (.imul32 .rdx .rcx) == "1??1 rdx=80000000"
#guard run "0011" [(.rdx, 0xfffffffe), (.rcx, 0x3)] (.imul32 .rdx .rcx) == "0??0 rdx=fffffffa"
#guard run "0011" [(.rdx, 0x12345678), (.rcx, 0x9abcdef0)] (.imul32 .rdx .rcx) == "1??1 rdx=242d2080"
#guard run "0011" [(.r11, 0xb5931e22f467f7c1)] (.imul32Imm .r11 .r11 0xebb92ccc) == "1??1 r11=d6e799cc"
#guard run "0001" [(.r8, 0xc03277ee00006e71), (.r10, 0x1)] (.imul32Imm .r10 .r8 0x80) == "0??0 r10=373880"
#guard run "1001" [(.rdx, 0x94f2d7b40000aba0)] (.imul32Imm .rdx .rdx 0x80) == "0??0 rdx=55d000"
#guard run "1000" [(.rcx, 0x80000000), (.r12, 0x1b1395210000e87c)] (.imul32Imm .rcx .r12 0xffffffff) == "0??0 rcx=ffff1784"
#guard run "1100" [(.rcx, 0xf66828c6f93de0a), (.rbx, 0xffffffffffffa6ae)] (.imul32Imm .rcx .rbx 0xffffff7f) == "0??0 rcx=2d0252"
#guard run "0000" [(.rax, 0x61962bfa3b12928b), (.rcx, 0xafecd17300002ff7)] (.imul32Imm .rax .rcx 0x80000000) == "1??1 rax=80000000"
#guard run "0100" [(.rdx, 0x789058db00010c26), (.rbx, 0x7fffffff)] (.imul32Imm .rbx .rdx 0x85ebca77) == "1??1 rbx=b8f4a1aa"
#guard run "0011" [(.r10, 0x9d874789dd3aaa13), (.r14, 0x571791e4c6093b15)] (.imul32Imm .r10 .r14 0x9e3779b1) == "1??1 r10=f0d1c685"
#guard run "0000" [(.r8, 0xef2d3c99000028c0), (.r14, 0x25cd8b789a5d950)] (.imul32Imm .r14 .r8 0xc2b2ae3d) == "1??1 r14=f13c35c0"
#guard run "0010" [(.rcx, 0x7fffffff), (.rbp, 0xf125a350b618283a)] (.imul32Imm .rcx .rbp 0x165667b1) == "1??1 rcx=1e5f261a"
#guard run "0000" [(.rbx, 0xffffffffffff1e72), (.rsi, 0xec642a5d4bd6da63)] (.imul32Imm .rsi .rbx 0x27d4eb2f) == "1??1 rsi=c5313cee"
#guard run "0101" [(.rsi, 0x1)] (.bt32 .rsi 0) == "11??"
#guard run "1010" [(.rsi, 0x1)] (.bt32 .rsi 0) == "10??"
#guard run "0101" [(.rsi, 0x80000000)] (.bt32 .rsi 31) == "11??"
#guard run "1010" [(.rsi, 0x80000000)] (.bt32 .rsi 31) == "10??"
#guard run "0101" [(.rsi, 0x7fffffff)] (.bt32 .rsi 31) == "01??"
#guard run "1010" [(.rsi, 0x7fffffff)] (.bt32 .rsi 31) == "00??"
#guard run "0101" [(.rsi, 0xfffffffffffffdff)] (.bt32 .rsi 9) == "01??"
#guard run "1010" [(.rsi, 0xfffffffffffffdff)] (.bt32 .rsi 9) == "00??"
#guard run "0110" [(.rdx, 0xffffffff00000000), (.rcx, 0x1f)] (.bts32 .rdx .rcx) == "01?? rdx=80000000"
#guard run "0110" [(.rdx, 0xffffffff00000001), (.rcx, 0x20)] (.bts32 .rdx .rcx) == "11?? rdx=1"
#guard run "0110" [(.rdx, 0x10), (.rcx, 0x44)] (.bts32 .rdx .rcx) == "11??"
#guard run "0110" [(.rdx, 0x0), (.rcx, 0xffffffffffffffff)] (.bts32 .rdx .rcx) == "01?? rdx=80000000"

/-! ## `cmovcc r32, r32` and the signed conditions -/

#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .e .rdx .rcx) == "0000 rdx=11111111"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .e .rdx .rcx) == "0010 rdx=11111111"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .e .rdx .rcx) == "0001 rdx=11111111"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .e .rdx .rcx) == "0011 rdx=11111111"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .e .rdx .rcx) == "0110 rdx=22222222"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .e .rdx .rcx) == "1000 rdx=11111111"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ne .rdx .rcx) == "0000 rdx=22222222"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ne .rdx .rcx) == "0010 rdx=22222222"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ne .rdx .rcx) == "0001 rdx=22222222"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ne .rdx .rcx) == "0011 rdx=22222222"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ne .rdx .rcx) == "0110 rdx=11111111"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ne .rdx .rcx) == "1000 rdx=22222222"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .b .rdx .rcx) == "0000 rdx=11111111"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .b .rdx .rcx) == "0010 rdx=11111111"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .b .rdx .rcx) == "0001 rdx=11111111"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .b .rdx .rcx) == "0011 rdx=11111111"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .b .rdx .rcx) == "0110 rdx=11111111"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .b .rdx .rcx) == "1000 rdx=22222222"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ae .rdx .rcx) == "0000 rdx=22222222"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ae .rdx .rcx) == "0010 rdx=22222222"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ae .rdx .rcx) == "0001 rdx=22222222"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ae .rdx .rcx) == "0011 rdx=22222222"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ae .rdx .rcx) == "0110 rdx=22222222"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ae .rdx .rcx) == "1000 rdx=11111111"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .a .rdx .rcx) == "0000 rdx=22222222"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .a .rdx .rcx) == "0010 rdx=22222222"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .a .rdx .rcx) == "0001 rdx=22222222"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .a .rdx .rcx) == "0011 rdx=22222222"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .a .rdx .rcx) == "0110 rdx=11111111"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .a .rdx .rcx) == "1000 rdx=11111111"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .be .rdx .rcx) == "0000 rdx=11111111"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .be .rdx .rcx) == "0010 rdx=11111111"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .be .rdx .rcx) == "0001 rdx=11111111"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .be .rdx .rcx) == "0011 rdx=11111111"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .be .rdx .rcx) == "0110 rdx=22222222"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .be .rdx .rcx) == "1000 rdx=22222222"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .l .rdx .rcx) == "0000 rdx=11111111"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .l .rdx .rcx) == "0010 rdx=22222222"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .l .rdx .rcx) == "0001 rdx=22222222"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .l .rdx .rcx) == "0011 rdx=11111111"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .l .rdx .rcx) == "0110 rdx=22222222"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .l .rdx .rcx) == "1000 rdx=11111111"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ge .rdx .rcx) == "0000 rdx=22222222"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ge .rdx .rcx) == "0010 rdx=11111111"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ge .rdx .rcx) == "0001 rdx=11111111"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ge .rdx .rcx) == "0011 rdx=22222222"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ge .rdx .rcx) == "0110 rdx=11111111"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .ge .rdx .rcx) == "1000 rdx=22222222"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .le .rdx .rcx) == "0000 rdx=11111111"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .le .rdx .rcx) == "0010 rdx=22222222"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .le .rdx .rcx) == "0001 rdx=22222222"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .le .rdx .rcx) == "0011 rdx=11111111"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .le .rdx .rcx) == "0110 rdx=22222222"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .le .rdx .rcx) == "1000 rdx=11111111"
#guard run "0000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .g .rdx .rcx) == "0000 rdx=22222222"
#guard run "0010" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .g .rdx .rcx) == "0010 rdx=11111111"
#guard run "0001" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .g .rdx .rcx) == "0001 rdx=11111111"
#guard run "0011" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .g .rdx .rcx) == "0011 rdx=22222222"
#guard run "0110" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .g .rdx .rcx) == "0110 rdx=11111111"
#guard run "1000" [(.rdx, 0xaaaaaaaa11111111), (.rcx, 0xbbbbbbbb22222222)] (.cmov32 .g .rdx .rcx) == "1000 rdx=22222222"
#guard run "0010" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .l .rdx (.reg .rcx)) == "0010 rdx=2"
#guard run "0011" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .l .rdx (.reg .rcx)) == "0011"
#guard run "0100" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .l .rdx (.reg .rcx)) == "0100"
#guard run "0010" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .ge .rdx (.reg .rcx)) == "0010"
#guard run "0011" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .ge .rdx (.reg .rcx)) == "0011 rdx=2"
#guard run "0100" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .ge .rdx (.reg .rcx)) == "0100 rdx=2"
#guard run "0010" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .le .rdx (.reg .rcx)) == "0010 rdx=2"
#guard run "0011" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .le .rdx (.reg .rcx)) == "0011"
#guard run "0100" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .le .rdx (.reg .rcx)) == "0100 rdx=2"
#guard run "0010" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .g .rdx (.reg .rcx)) == "0010"
#guard run "0011" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .g .rdx (.reg .rcx)) == "0011 rdx=2"
#guard run "0100" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .g .rdx (.reg .rcx)) == "0100"

/-! ## `movdqa m128, xmm`, `paddb`, `vpaddb` and `vpblendvb` -/

#guard run "1010" [(.rax, 0x10000100)] (.movdqaStore { base := .rax } .xmm1) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef)] == "1010 100:2 101:fe 102:81 103:7e 104:1 105:80 106:ff 107:7f 108:4 109:3 10a:2 10b:1 10c:80 10d:7f 10e:ff 10f:0"
#guard run "1010" [(.rax, 0x10000108)] (.movdqaStore { base := .rax } .xmm1) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef)] == "fault"
#guard run "1010" [] (.xop (.bin .paddb .xmm1 .xmm2)) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x101010180ff7e01018080ff02ff0304, 0x11111111eeeeeeee7f7f7f7f80808080)] == "1010 x1=fedcba98765432100123456789abcdef:100808181018105807f000080800106"
#guard run "0101" [] (.vop (.vbin .vpaddb .l128 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x101010180ff7e01018080ff02ff0304, 0x11111111eeeeeeee7f7f7f7f80808080)] == "0101 x0=0:100808181018105807f000080800106"
#guard run "0101" [] (.vop (.vpblendvb .l128 .xmm0 .xmm1 .xmm2 .xmm3)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x101010180ff7e01018080ff02ff0304, 0x11111111eeeeeeee7f7f7f7f80808080), (.xmm3, 0x80007fff01ff807f8000ff0100807f81, 0x800080ff00ff007f807f8001fe01fe)] == "0101 x0=0:1ff7f0101ff7e0401ff80017efffe04"
#guard run "0101" [] (.vop (.vbin .vpaddb .l256 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x101010180ff7e01018080ff02ff0304, 0x11111111eeeeeeee7f7f7f7f80808080)] == "0101 x0=fedcba9644220fe80a2c4e6092b4d6f:100808181018105807f000080800106"
#guard run "0101" [] (.vop (.vpblendvb .l256 .xmm0 .xmm1 .xmm2 .xmm3)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x101010180ff7e01018080ff02ff0304, 0x11111111eeeeeeee7f7f7f7f80808080), (.xmm3, 0x80007fff01ff807f8000ff0100807f81, 0x800080ff00ff007f807f8001fe01fe)] == "0101 x0=fe11ba11ee54ee10017f457f8980cd80:1ff7f0101ff7e0401ff80017efffe04"

/-! ## `bzhi`, `bextr`, `bts r64, r64`, `rol r64, cl` -/

#guard run "1101" [(.rsi, 0xfedcba9876543210), (.rcx, 0x0)] (.bzhi .rdx .rsi .rcx) == "0100 rdx=0"
#guard run "1101" [(.rsi, 0xfedcba9876543210), (.rcx, 0x1)] (.bzhi .rdx .rsi .rcx) == "0100 rdx=0"
#guard run "1101" [(.rsi, 0xfedcba9876543210), (.rcx, 0x25)] (.bzhi .rdx .rsi .rcx) == "0000 rdx=1876543210"
#guard run "1101" [(.rsi, 0xfedcba9876543210), (.rcx, 0x3f)] (.bzhi .rdx .rsi .rcx) == "0000 rdx=7edcba9876543210"
#guard run "1101" [(.rsi, 0xfedcba9876543210), (.rcx, 0x40)] (.bzhi .rdx .rsi .rcx) == "1010 rdx=fedcba9876543210"
#guard run "1101" [(.rsi, 0xfedcba9876543210), (.rcx, 0xff)] (.bzhi .rdx .rsi .rcx) == "1010 rdx=fedcba9876543210"
#guard run "1101" [(.rsi, 0xfedcba9876543210), (.rcx, 0x100)] (.bzhi .rdx .rsi .rcx) == "0100 rdx=0"
#guard run "1101" [(.rsi, 0xffffffffffffffff), (.rcx, 0xff20)] (.bzhi .rdx .rsi .rcx) == "0000 rdx=ffffffff"
#guard run "1101" [(.rsi, 0x0), (.rcx, 0x5)] (.bzhi .rdx .rsi .rcx) == "0100 rdx=0"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rcx, 0x804)] (.bextr .rdx .rsi .rcx) == "00?0 rdx=21"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rcx, 0x4000)] (.bextr .rdx .rsi .rcx) == "00?0 rdx=fedcba9876543210"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rcx, 0xff00)] (.bextr .rdx .rsi .rcx) == "00?0 rdx=fedcba9876543210"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rcx, 0x3f)] (.bextr .rdx .rsi .rcx) == "01?0 rdx=0"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rcx, 0x13f)] (.bextr .rdx .rsi .rcx) == "00?0 rdx=1"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rcx, 0x840)] (.bextr .rdx .rsi .rcx) == "01?0 rdx=0"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rcx, 0x3f01)] (.bextr .rdx .rsi .rcx) == "00?0 rdx=7f6e5d4c3b2a1908"
#guard run "1111" [(.rsi, 0xfedcba9876543210), (.rcx, 0x5550c30)] (.bextr .rdx .rsi .rcx) == "00?0 rdx=edc"
#guard run "1111" [(.rsi, 0xff00), (.rcx, 0x808)] (.bextr .rdx .rsi .rcx) == "00?0 rdx=ff"
#guard run "0110" [(.rdx, 0x0), (.rcx, 0x3f)] (.bts .rdx .rcx) == "01?? rdx=8000000000000000"
#guard run "0110" [(.rdx, 0x1), (.rcx, 0x40)] (.bts .rdx .rcx) == "11??"
#guard run "0110" [(.rdx, 0x100000000), (.rcx, 0x60)] (.bts .rdx .rcx) == "11??"
#guard run "0110" [(.rdx, 0x0), (.rcx, 0xffffffffffffffff)] (.bts .rdx .rcx) == "01?? rdx=8000000000000000"
#guard run "0110" [(.rdx, 0x2), (.rcx, 0x0)] (.bts .rdx .rcx) == "01?? rdx=3"
#guard run "0110" [(.rdx, 0x8000000000000001), (.rcx, 0x1)] (.rolCl .rdx) == "1111 rdx=3"
#guard run "0110" [(.rdx, 0x4000000000000000), (.rcx, 0x1)] (.rolCl .rdx) == "0111 rdx=8000000000000000"
#guard run "1011" [(.rdx, 0xfedcba9876543210), (.rcx, 0x0)] (.rolCl .rdx) == "1011"
#guard run "1011" [(.rdx, 0xfedcba9876543210), (.rcx, 0x40)] (.rolCl .rdx) == "1011"
#guard run "0110" [(.rdx, 0xfedcba9876543210), (.rcx, 0x41)] (.rolCl .rdx) == "1110 rdx=fdb97530eca86421"
#guard run "0110" [(.rdx, 0xfedcba9876543210), (.rcx, 0x14)] (.rolCl .rdx) == "111? rdx=a9876543210fedcb"
#guard run "0110" [(.rdx, 0xfedcba9876543210), (.rcx, 0x3f)] (.rolCl .rdx) == "011? rdx=7f6e5d4c3b2a1908"
#guard run "0000" [(.rcx, 0x8000000000000004)] (.rolCl .rcx) == "000? rcx=48"

/-! ## `movzx r32, ah`, `movsx r64, m16`, `setcc r8` -/

#guard run "1111" [(.rax, 0xffffffffffff80ff)] (.movzxAh .rdx) == "1111 rdx=80"
#guard run "1111" [(.rax, 0xffffffffffff80ff)] (.movzxAh .rax) == "1111 rax=80"
#guard run "0101" [(.rax, 0x10000100)] (.movsx16 .rcx { base := .rax }) == "0101 rcx=300b"
#guard run "0101" [(.rax, 0x10000101)] (.movsx16 .rcx { base := .rax }) == "0101 rcx=5530"
#guard run "0101" [(.rax, 0x10000104)] (.movsx16 .rcx { base := .rax }) == "0101 rcx=ffffffffffffc49f"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .e .rsi) == "0000 rsi=1122334455667700"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .e .rsi) == "1000 rsi=1122334455667700"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .e .rsi) == "0100 rsi=1122334455667701"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .e .rsi) == "0010 rsi=1122334455667700"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .e .rsi) == "0001 rsi=1122334455667700"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .e .rsi) == "0011 rsi=1122334455667700"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .ne .rsi) == "0000 rsi=1122334455667701"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .ne .rsi) == "1000 rsi=1122334455667701"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .ne .rsi) == "0100 rsi=1122334455667700"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .ne .rsi) == "0010 rsi=1122334455667701"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .ne .rsi) == "0001 rsi=1122334455667701"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .ne .rsi) == "0011 rsi=1122334455667701"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .b .rsi) == "0000 rsi=1122334455667700"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .b .rsi) == "1000 rsi=1122334455667701"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .b .rsi) == "0100 rsi=1122334455667700"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .b .rsi) == "0010 rsi=1122334455667700"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .b .rsi) == "0001 rsi=1122334455667700"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .b .rsi) == "0011 rsi=1122334455667700"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .ae .rsi) == "0000 rsi=1122334455667701"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .ae .rsi) == "1000 rsi=1122334455667700"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .ae .rsi) == "0100 rsi=1122334455667701"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .ae .rsi) == "0010 rsi=1122334455667701"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .ae .rsi) == "0001 rsi=1122334455667701"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .ae .rsi) == "0011 rsi=1122334455667701"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .a .rsi) == "0000 rsi=1122334455667701"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .a .rsi) == "1000 rsi=1122334455667700"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .a .rsi) == "0100 rsi=1122334455667700"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .a .rsi) == "0010 rsi=1122334455667701"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .a .rsi) == "0001 rsi=1122334455667701"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .a .rsi) == "0011 rsi=1122334455667701"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .be .rsi) == "0000 rsi=1122334455667700"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .be .rsi) == "1000 rsi=1122334455667701"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .be .rsi) == "0100 rsi=1122334455667701"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .be .rsi) == "0010 rsi=1122334455667700"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .be .rsi) == "0001 rsi=1122334455667700"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .be .rsi) == "0011 rsi=1122334455667700"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .s .rsi) == "0000 rsi=1122334455667700"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .s .rsi) == "1000 rsi=1122334455667700"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .s .rsi) == "0100 rsi=1122334455667700"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .s .rsi) == "0010 rsi=1122334455667701"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .s .rsi) == "0001 rsi=1122334455667700"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .s .rsi) == "0011 rsi=1122334455667701"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .ns .rsi) == "0000 rsi=1122334455667701"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .ns .rsi) == "1000 rsi=1122334455667701"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .ns .rsi) == "0100 rsi=1122334455667701"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .ns .rsi) == "0010 rsi=1122334455667700"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .ns .rsi) == "0001 rsi=1122334455667701"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .ns .rsi) == "0011 rsi=1122334455667700"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .l .rsi) == "0000 rsi=1122334455667700"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .l .rsi) == "1000 rsi=1122334455667700"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .l .rsi) == "0100 rsi=1122334455667700"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .l .rsi) == "0010 rsi=1122334455667701"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .l .rsi) == "0001 rsi=1122334455667701"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .l .rsi) == "0011 rsi=1122334455667700"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .ge .rsi) == "0000 rsi=1122334455667701"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .ge .rsi) == "1000 rsi=1122334455667701"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .ge .rsi) == "0100 rsi=1122334455667701"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .ge .rsi) == "0010 rsi=1122334455667700"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .ge .rsi) == "0001 rsi=1122334455667700"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .ge .rsi) == "0011 rsi=1122334455667701"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .le .rsi) == "0000 rsi=1122334455667700"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .le .rsi) == "1000 rsi=1122334455667700"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .le .rsi) == "0100 rsi=1122334455667701"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .le .rsi) == "0010 rsi=1122334455667701"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .le .rsi) == "0001 rsi=1122334455667701"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .le .rsi) == "0011 rsi=1122334455667700"
#guard run "0000" [(.rsi, 0x1122334455667780)] (.setcc .g .rsi) == "0000 rsi=1122334455667701"
#guard run "1000" [(.rsi, 0x1122334455667780)] (.setcc .g .rsi) == "1000 rsi=1122334455667701"
#guard run "0100" [(.rsi, 0x1122334455667780)] (.setcc .g .rsi) == "0100 rsi=1122334455667700"
#guard run "0010" [(.rsi, 0x1122334455667780)] (.setcc .g .rsi) == "0010 rsi=1122334455667700"
#guard run "0001" [(.rsi, 0x1122334455667780)] (.setcc .g .rsi) == "0001 rsi=1122334455667700"
#guard run "0011" [(.rsi, 0x1122334455667780)] (.setcc .g .rsi) == "0011 rsi=1122334455667701"

/-! ## The conditions `s` and `ns`, for `cmovcc` -/

#guard run "0010" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .s .rdx (.reg .rcx)) == "0010 rdx=2"
#guard run "1101" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .s .rdx (.reg .rcx)) == "1101"
#guard run "0010" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .ns .rdx (.reg .rcx)) == "0010"
#guard run "1101" [(.rdx, 0x1), (.rcx, 0x2)] (.cmov .ns .rdx (.reg .rcx)) == "1101 rdx=2"

/-! ## `cmp r16, imm8` and `cmp m64, imm` -/

#guard run "0000" [(.rcx, 0x11227fff)] (.cmpImm16 .rcx 0xff) == "1011"
#guard run "0000" [(.rcx, 0xffffffff8000)] (.cmpImm16 .rcx 0x1) == "0001"
#guard run "0000" [(.rcx, 0x5)] (.cmpImm16 .rcx 0x5) == "0100"
#guard run "0000" [(.rcx, 0xffff)] (.cmpImm16 .rcx 0xff) == "0100"
#guard run "0000" [(.rcx, 0xff)] (.cmpImm16 .rcx 0xff) == "1000"
#guard run "0000" [(.rcx, 0x7f)] (.cmpImm16 .rcx 0x80) == "1000"
#guard run "0000" [(.rax, 0x10000100)] (.cmpMemImm { base := .rax } 0x7a55300b) == "0000"
#guard run "0000" [(.rax, 0x10000100)] (.cmpMemImm { base := .rax } 0xffffffff) == "1000"
#guard run "0000" [(.rax, 0x10000100)] (.cmpMemImm { base := .rax } 0x80000000) == "1000"
#guard run "0000" [(.rax, 0x10000100)] (.cmpMemImm { base := .rax } 0x7) == "0000"
#guard run "0000" [(.rax, 0x10000103)] (.cmpMemImm { base := .rax } 0xe9c49f7a) == "1000"
#guard run "0000" [(.rax, 0x10000103)] (.cmpMemImm { base := .rax } 0xffffffff) == "1000"
#guard run "0000" [(.rax, 0x10000103)] (.cmpMemImm { base := .rax } 0x80000000) == "1000"
#guard run "0000" [(.rax, 0x10000103)] (.cmpMemImm { base := .rax } 0x7) == "0000"

/-! ## `add`, `sub`, `or`, `inc` and `dec` of a quadword of memory -/

#guard run "0000" [(.rax, 0x10000100), (.rcx, 0xf1163b6085aacff5)] (.aluStore .add { base := .rax } .rcx) == "1100 100:0 101:0 102:0 103:0 104:0 105:0 106:0 107:0"
#guard run "0000" [(.rax, 0x10000100), (.rcx, 0x8000000000000000)] (.aluStore .add { base := .rax } .rcx) == "0010 107:8e"
#guard run "0000" [(.rax, 0x10000100), (.rcx, 0x1234)] (.aluStore .add { base := .rax } .rcx) == "0000 100:3f 101:42"
#guard run "0000" [(.rax, 0x10000100), (.rcx, 0xee9c49f7a55300b)] (.aluStore .sub { base := .rax } .rcx) == "0100 100:0 101:0 102:0 103:0 104:0 105:0 106:0 107:0"
#guard run "0000" [(.rax, 0x10000100), (.rcx, 0x8000000000000000)] (.aluStore .sub { base := .rax } .rcx) == "1011 107:8e"
#guard run "0000" [(.rax, 0x10000100), (.rcx, 0x1234)] (.aluStore .sub { base := .rax } .rcx) == "0000 100:d7 101:1d"
#guard run "0000" [(.rax, 0x10000100), (.rcx, 0xf1163b6085aacff4)] (.aluStore .or { base := .rax } .rcx) == "0010 100:ff 101:ff 102:ff 103:ff 104:ff 105:ff 106:ff 107:ff"
#guard run "0000" [(.rax, 0x10000100), (.rcx, 0x8000000000000000)] (.aluStore .or { base := .rax } .rcx) == "0010 107:8e"
#guard run "0000" [(.rax, 0x10000100), (.rcx, 0x1234)] (.aluStore .or { base := .rax } .rcx) == "0000 100:3f 101:32"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x5d82a7ccf1163b61)] (.aluStore .add { base := .rax } .rcx) == "1100 104:0 105:0 106:0 107:0 108:0 109:0 10a:0 10b:0"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x8000000000000000)] (.aluStore .add { base := .rax } .rcx) == "1001 10b:22"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x1234)] (.aluStore .add { base := .rax } .rcx) == "0010 104:d3 105:d6"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0xa27d58330ee9c49f)] (.aluStore .sub { base := .rax } .rcx) == "0100 104:0 105:0 106:0 107:0 108:0 109:0 10a:0 10b:0"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x8000000000000000)] (.aluStore .sub { base := .rax } .rcx) == "0000 10b:22"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x1234)] (.aluStore .sub { base := .rax } .rcx) == "0010 104:6b 105:b2"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x5d82a7ccf1163b60)] (.aluStore .or { base := .rax } .rcx) == "0010 104:ff 105:ff 106:ff 107:ff 108:ff 109:ff 10a:ff 10b:ff"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x8000000000000000)] (.aluStore .or { base := .rax } .rcx) == "0010"
#guard run "0000" [(.rax, 0x10000104), (.rcx, 0x1234)] (.aluStore .or { base := .rax } .rcx) == "0010 104:bf 105:d6"
#guard run "1111" [(.rax, 0x10000100)] (.aluStore .add { base := .rax } .rax) == "0000 101:31 103:8a"
#guard run "1111" [(.rax, 0x10000100)] (.orStoreImm { base := .rax } 0x80) == "0000 100:8b"
#guard run "1111" [(.rax, 0x10000100)] (.orStoreImm { base := .rax } 0x80000000) == "0010 103:fa 104:ff 105:ff 106:ff 107:ff"
#guard run "1111" [(.rax, 0x10000100)] (.orStoreImm { base := .rax } 0xffffffff) == "0010 100:ff 101:ff 102:ff 103:ff 104:ff 105:ff 106:ff 107:ff"
#guard run "0111" [(.rax, 0x10000100)] (.incMem { base := .rax }) == "0000 100:c"
#guard run "0111" [(.rax, 0x10000104)] (.incMem { base := .rax }) == "0010 104:a0"
#guard run "1000" [(.rax, 0x10000100)] (.incMem { base := .rax }) == "1000 100:c"
#guard run "1000" [(.rax, 0x10000104)] (.incMem { base := .rax }) == "1010 104:a0"
#guard run "0111" [(.rax, 0x10000100)] (.decMem { base := .rax }) == "0000 100:a"
#guard run "0111" [(.rax, 0x10000104)] (.decMem { base := .rax }) == "0010 104:9e"
#guard run "1000" [(.rax, 0x10000100)] (.decMem { base := .rax }) == "1000 100:a"
#guard run "1000" [(.rax, 0x10000104)] (.decMem { base := .rax }) == "1010 104:9e"

/-! ## `movups`, `vmovd`, `vpbroadcastb`, and the byte vectors `pminub`, `pmaxub`, `pcmpeqb` and `psadbw` -/

#guard run "1010" [(.rax, 0x10000105)] (.movupsStore { base := .rax } .xmm1) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef)] == "1010 105:2 106:fe 107:81 108:7e 109:1 10a:80 10b:ff 10c:7f 10d:4 10e:3 10f:2 110:1 112:7f 113:ff 114:0"
#guard run "1010" [(.rax, 0x10000105)] (.movupsLoad .xmm1 { base := .rax }) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef)] == "1010 x1=fedcba98765432100123456789abcdef:efcaa5805b3611ecc7a27d58330ee9c4"
#guard run "0101" [(.rcx, 0xfedcba9876543210)] (.vop (.vmovd .xmm1 .rcx)) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef)] == "0101 x1=0:76543210"
#guard run "0101" [] (.vop (.vpbroadcastb .l128 .xmm0 .xmm1)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef)] == "0101 x0=0:2020202020202020202020202020202"
#guard run "0101" [] (.vop (.vpbroadcastb .l256 .xmm0 .xmm1)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef)] == "0101 x0=2020202020202020202020202020202:2020202020202020202020202020202"
#guard run "1010" [] (.xop (.bin .pminub .xmm1 .xmm2)) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "1010 x1=fedcba98765432100123456789abcdef:ff018001020104018080010281fe02"
#guard run "0101" [] (.vop (.vbin .vpminub .l128 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "0101 x0=0:ff018001020104018080010281fe02"
#guard run "0101" [] (.vop (.vbin .vpminub .l256 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "0101 x0=11dcba11765432100123456780abcd80:ff018001020104018080010281fe02"
#guard run "1010" [] (.xop (.bin .pmaxub .xmm1 .xmm2)) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "1010 x1=fedcba98765432100123456789abcdef:1ff7f80ff7e03047fff80ff7efffe04"
#guard run "0101" [] (.vop (.vbin .vpmaxub .l128 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "0101 x0=0:1ff7f80ff7e03047fff80ff7efffe04"
#guard run "0101" [] (.vop (.vbin .vpmaxub .l256 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "0101 x0=fedcba98eeee32ee7f7f7f7f89abcdef:1ff7f80ff7e03047fff80ff7efffe04"
#guard run "1010" [] (.xop (.bin .pcmpeqb .xmm1 .xmm2)) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "1010 x1=fedcba98765432100123456789abcdef:ff00ff000000ff0000ff000000ff00"
#guard run "0101" [] (.vop (.vbin .vpcmpeqb .l128 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "0101 x0=0:ff00ff000000ff0000ff000000ff00"
#guard run "0101" [] (.vop (.vbin .vpcmpeqb .l256 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "0101 x0=ffff000000ff000000000000ffff00:ff00ff000000ff0000ff000000ff00"
#guard run "1010" [] (.xop (.bin .psadbw .xmm1 .xmm2)) [(.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "1010 x1=fedcba98765432100123456789abcdef:1fb00000000000002f7"
#guard run "0101" [] (.vop (.vbin .vpsadbw .l128 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "0101 x0=0:1fb00000000000002f7"
#guard run "0101" [] (.vop (.vbin .vpsadbw .l256 .xmm0 .xmm1 .xmm2)) [(.xmm0, 0x5555, 0x6666), (.xmm1, 0xff7f80010203047fff80017e81fe02, 0xfedcba98765432100123456789abcdef), (.xmm2, 0x1ff0180ff7e0104018080ff02fffe04, 0x11dcba11eeee32ee7f7f7f7f80abcd80)] == "0101 x0=36400000000000001a4:1fb00000000000002f7"

/-! ## `popcnt`, `bzhi` and `not` of 32 bits, `test r8, imm8`, `add r16, m16` and `movzx r32, bh`

Measured, as the next two sections are, on an AMD Ryzen 5 5600X (family 25, model 33, stepping 0). -/

#guard run "1101" [(.rcx, 0x100000000)] (.popcnt32 .rcx .rcx) == "0100 rcx=0"
#guard run "1011" [(.r9, 0x1c203dd418f8bfef)] (.popcnt32 .r9 .r9) == "0000 r9=15"
#guard run "0101" [(.rcx, 0x8000), (.rdx, 0x100000000)] (.popcnt32 .rcx .rdx) == "0100 rcx=0"
#guard run "1110" [(.r15, 0x1), (.r8, 0x7d1ae7dd95a016fb)] (.popcnt32 .r15 .r8) == "0000 r15=10"
#guard run "1001" [(.rbp, 0x0), (.r15, 0x119097a5efef1a4d), (.r14, 0x7f)] (.bzhi32 .rbp .r15 .r14) == "1010 rbp=efef1a4d"
#guard run "0100" [(.rbp, 0x2), (.r13, 0x56edb58fb52ea3e7), (.r11, 0x94651804f0a65e1f)] (.bzhi32 .rbp .r13 .r11) == "0000 rbp=352ea3e7"
#guard run "0001" [(.rdx, 0x80), (.r12, 0x303f48e885f13d40), (.rax, 0x9c97849bfec2f601)] (.bzhi32 .rdx .r12 .rax) == "0100 rdx=0"
#guard run "1111" [(.r11, 0x7fffffff), (.rsi, 0xc1542821fd03cdf4), (.r13, 0x79dc2c2e3a9c9d21)] (.bzhi32 .r11 .rsi .r13) == "1010 r11=fd03cdf4"
#guard run "0101" [(.rdx, 0x1487ee33127b475e), (.r10, 0xbc376ba3e34662), (.r14, 0x991713caa86fb20)] (.bzhi32 .rdx .r10 .r14) == "1010 rdx=a3e34662"
#guard run "1010" [(.rsi, 0xa39bb9cf2d978e1e), (.r9, 0x88b3ae099c24cb1a), (.r13, 0x2131c6a3cde6d800)] (.bzhi32 .rsi .r9 .r13) == "0100 rsi=0"
#guard run "0100" [(.r8, 0x0)] (.test8 .r8 0x23) == "0100"
#guard run "1101" [(.r9, 0x80)] (.test8 .r9 0xdc) == "0010"
#guard run "1000" [(.r9, 0x7f)] (.test8 .r9 0x7e) == "0000"
#guard run "0010" [(.r14, 0x0)] (.not32 .r14) == "0010 r14=ffffffff"
#guard run "0011" [(.rcx, 0x1)] (.not32 .rcx) == "0011 rcx=fffffffe"
#guard run "0110" [(.r8, 0x1000022b)] (.addLoad16 .r8 { base := .r8, disp := -1 }) == "0000 r8=10004448"
#guard run "0101" [(.r9, 0x1000304c)] (.addLoad16 .r9 { base := .r9, disp := 127 }) == "0010 r9=1000b7ae"
#guard run "0111" [(.r11, 0x10004a06)] (.addLoad16 .r11 { base := .r11, disp := -129 }) == "0011 r11=1000b34a"
#guard run "0101" [(.r11, 0x100011bd), (.r14, 0xffff)] (.addLoad16 .r14 { base := .r11 }) == "1010 r14=815b"
#guard run "0001" [(.rax, 0x1000fc15), (.r11, 0xed8f135edf5d80f)] (.addLoad16 .r11 { base := .rax }) == "1000 r11=ed8f135edf51123"
#guard run "1010" [(.rbp, 0x1000959a), (.rbx, 0x8000)] (.addLoad16 .rbx { base := .rbp, disp := -128 }) == "1001 rbx=72cd"
#guard run "0110" [(.rbx, 0x80)] (.movzxBh .rbx) == "0110 rbx=0"
#guard run "1010" [(.rbx, 0xffff)] (.movzxBh .rbx) == "1010 rbx=ff"

/-! ## `vmovd` and `vmovq` out of a vector register, and vectors from and to memory -/

#guard run "0101" [(.r10, 0x80)] (.vmovdR .r10 .xmm7) [(.xmm7, 0xff8000ff007f0080010000ff7fff0001, 0x0)] == "0101 r10=7fff0001"
#guard run "0000" [(.r9, 0x8000)] (.vmovdR .r9 .xmm15) [(.xmm15, 0x2707e45ac456945b120e1b852bd9a44d, 0x0)] == "0000 r9=2bd9a44d"
#guard run "0000" [(.rbx, 0x1)] (.vmovqR .rbx .xmm3) [(.xmm3, 0x8080ff027e80fe817e7efeff7f817eff, 0x0)] == "0000 rbx=7e7efeff7f817eff"
#guard run "1101" [(.r8, 0x7fff)] (.vmovqR .r8 .xmm0) [(.xmm0, 0x7f7f817e7f81807f7e807f7e7f7e02fe, 0x0)] == "1101 r8=7e807f7e7f7e02fe"
#guard run "1010" [(.rbx, 0x10000651)] (.vmovdStore { base := .rbx } .xmm0) [(.xmm0, 0xae830d3523b163133f83266378efc2d6, 0x0)] == "1010 651:d6 652:c2 653:ef 654:78"
#guard run "1000" [(.r12, 0x1000033c)] (.vmovdStore { base := .r12, disp := -128 } .xmm6) [(.xmm6, 0x94ffff000100d5015b00ff00f2, 0x0)] == "1000 2bc:f2 2bd:0 2be:ff 2bf:0"
#guard run "1110" [(.r9, 0x10000c46)] (.vmovqStore { base := .r9 } .xmm14) [(.xmm14, 0x0, 0x14a016001ee00010000000c001dff80)] == "1110 c46:0 c47:0 c48:0 c49:0 c4a:0 c4b:0 c4c:0 c4d:0"
#guard run "1111" [(.r12, 0x10001523)] (.vmovqStore { base := .r12 } .xmm7) [(.xmm7, 0x0, 0xfefe0202ff0201fe81017fffff020202)] == "1111 1523:0 1524:0 1525:0 1526:0 1527:0 1528:0 1529:0 152a:0"
#guard run "0010" [(.r13, 0x1000414d)] (.vinserti128Load .xmm15 .xmm15 { base := .r13 } 0x7f) [(.xmm15, 0x7c95dac79cfbd86246254c22e84ca713, 0x8002028181ff7f80807f81fffe010000)] == "0010 x15=57320de8c39e79542f0ae5c09b76512c:7c95dac79cfbd86246254c22e84ca713"
#guard run "0010" [(.r9, 0x100053a1)] (.vinserti128Load .xmm12 .xmm12 { base := .r9, disp := 127 } 0x0) [(.xmm12, 0xfe80ff7f02fe7f000101027f807f81, 0x2e00a500ff01017fff01018000014d)] == "0010 x12=2e00a500ff01017fff01018000014d:d6b18c67421df8d3ae89643f1af5d0ab"
#guard run "0001" [(.rbp, 0x1000c5d3)] (.vinserti128Load .xmm8 .xmm8 { base := .rbp, disp := 127 } 0x1) [(.xmm8, 0xfffffe02fe00fe02ffff027f0101ff81, 0xc36ad49ba04655c6326c8e288e44880f)] == "0001 x8=10ebc6a17c57320de8c39e79542f0ae5:fffffe02fe00fe02ffff027f0101ff81"
#guard run "0001" [(.r12, 0x5b8), (.r9, 0x10003b34)] (.vinserti128Load .xmm1 .xmm1 { base := .r9, index := some .r12, scale := 1, disp := -1 } 0xce) [(.xmm1, 0xf21c18e8db76c4a7ed1e63a5dca794ca, 0x7fff0001ffff000c00ff0006010a01a3)] == "0001 x1=7fff0001ffff000c00ff0006010a01a3:2d08e3be99744f2a05e0bb96714c2702"
#guard run "1000" [(.r9, 0x100033dc)] (.vextracti128Store { base := .r9, disp := 128 } .xmm5 0x0) [(.xmm5, 0x100006100b4005f80000001015b7fff, 0x0)] == "1000 345c:ff 345d:7f 345e:5b 345f:1 3460:1 3461:0 3462:0 3463:80 3464:5f 3465:0 3466:b4 3467:0 3468:61 3469:0 346a:0 346b:1"
#guard run "1011" [(.rcx, 0x10009a0f)] (.vextracti128Store { base := .rcx } .xmm2 0x1) [(.xmm2, 0xab21abcc4262b73736a6b702a154d07e, 0x1f0101ffffffff00800101ff800001)] == "1011 9a0f:1 9a10:0 9a12:ff 9a13:1 9a14:1 9a15:80 9a16:0 9a17:ff 9a18:ff 9a19:ff 9a1a:ff 9a1b:1 9a1c:1 9a1d:1f 9a1e:0"
#guard run "1001" [(.rsi, 0x1000db07)] (.vextracti128Store { base := .rsi } .xmm2 0x80) [(.xmm2, 0xff027e7efe0002807e807e7e7f800101, 0xffff7e8001ff81fe807efe0000017e01)] == "1001 db07:1 db08:1 db09:80 db0a:7f db0b:7e db0c:7e db0d:80 db0e:7e db0f:80 db10:2 db11:0 db12:fe db13:7e db14:7e db15:2 db16:ff"
#guard run "1110" [(.rbp, 0x10001774)] (.vextracti128Store { base := .rbp } .xmm10 0x77) [(.xmm10, 0xff8102ff807e027f0080807f8101ff7e, 0xfeff007e01810102ffff007e81027e7e)] == "1110 1774:7e 1775:7e 1776:2 1777:81 1778:7e 1779:0 177a:ff 177b:ff 177c:2 177d:1 177e:81 177f:1 1780:7e 1781:0 1782:ff 1783:fe"
#guard run "0101" [(.rbp, 0xffffa5b)] (.vpbroadcastdLoad .xmm3 { base := .rbp, disp := 4096 }) [(.xmm3, 0x0, 0xff8000ec00000000ff80008001eaff80)] == "0101 x3=a17c5732a17c5732a17c5732a17c5732:a17c5732a17c5732a17c5732a17c5732"
#guard run "0010" [(.r13, 0x1000ea49)] (.vpbroadcastdLoad .xmm3 { base := .r13, disp := 128 }) [(.xmm3, 0x10cae47606669e0f1dc754d8a87a165a, 0x0)] == "0010 x3=87623d1887623d1887623d1887623d18:87623d1887623d1887623d1887623d18"
#guard run "0111" [(.r15, 0x10004ce4)] (.vpmovzxbwLoad .xmm8 { base := .r15 }) [(.xmm8, 0x7ffe818002ff81020280ff027e7f027f, 0x0)] == "0111 x8=2a000500e000bb00960071004c0027:200dd00b80093006e0049002400ff"
#guard run "0100" [(.rcx, 0x10007a5c)] (.vpmovzxbwLoad .xmm9 { base := .rcx, disp := 128 }) [(.xmm9, 0x0, 0x16000f980008000000100b400000000)] == "0100 x9=200dd00b80093006e0049002400ff:da00b50090006b0046002100fc00d7"

/-! ## `packuswb`, `psubusb` and `pmaddubsw` -/

#guard run "1110" [] (.xop (.bin .packuswb .xmm8 .xmm1)) [(.xmm8, 0xffff02fe81ff01ff817e8081ff7f027e, 0xb091b44537054f96d6fba3043821e0ba), (.xmm1, 0x10001ff807fff01ce007f007f7fff, 0x0)] == "1110 x8=b091b44537054f96d6fba3043821e0ba:10100ffff7f7fff00ff00ff000000ff"
#guard run "1011" [] (.xop (.bin .packuswb .xmm3 .xmm7)) [(.xmm3, 0x7e7efefe808080000200800100808100, 0x0), (.xmm7, 0x28181fefefe7fff00feffff00010080, 0x172017c000001000150010b7fff7fff)] == "1011 x3=0:ff0000fffe000180ff000000ff008000"
#guard run "0100" [] (.vop (.vbin .vpackuswb .l128 .xmm2 .xmm13 .xmm3)) [(.xmm2, 0x0, 0x7e7f02fffeff7e01020281808180ff7e), (.xmm13, 0x1a40101001500c801db008001a9005f, 0x800001a201d200e47fff010080007fff), (.xmm3, 0xff7e00017e7f0180ff7f7f02ffff00fe, 0x1000000570000010000ef00ef)] == "0100 x2=0:1ffff00ff00feffff15c8ff80ff5f"
#guard run "1001" [] (.vop (.vbin .vpackuswb .l128 .xmm5 .xmm12 .xmm1)) [(.xmm5, 0x744f4fe86a98c4bcbc173878948723c7, 0x0), (.xmm12, 0x101017ffe81fe0280fefefefe0180ff, 0x7f000100808000010001000100ffff), (.xmm1, 0xe0010001f7007f80000050010f7fff, 0x1017f81ff81fe7f807e0080817ffeff)] == "1001 x5=0:e0ffff7f0050ffffffff000000000000"
#guard run "1110" [] (.vop (.vbin .vpackuswb .l256 .xmm6 .xmm2 .xmm12)) [(.xmm6, 0xdcfe601bda8498360997291767ca201d, 0x100003c010001e90189010a01000101), (.xmm2, 0x0, 0x0), (.xmm12, 0xbb080426e8c5cb2d3bc62281eafc1fc5, 0x10101007f800000fe010a010d)] == "1110 x6=1ff7f00feffff0000000000000000:ff0000ffff00ff0000000000000000"
#guard run "0011" [] (.vop (.vbin .vpackuswb .l256 .xmm9 .xmm5 .xmm7)) [(.xmm9, 0x0, 0x27efe7e7eff807fff0202000202fe01), (.xmm5, 0x5fe973fc3d8cfa01dd7a0fa0f6e168ca, 0x7f7fff005d00ddffffff807fff00b5), (.xmm7, 0x800080000019007fffff00ff008001df, 0xffff007f015000b4008000010100ff80)] == "0011 x9=7fffb48001ff007fff5ddd0000ffb5:197f00ff80ffffffff0000ff00ff"
#guard run "0101" [] (.xop (.bin .psubusb .xmm1 .xmm9)) [(.xmm1, 0x7ffefffe7f7eff008100fefe01ff, 0x1ff81fe027f7e7e00ff7e00800100fe), (.xmm9, 0x7f7e800281ff8002007f00007f027e00, 0x0)] == "0101 x1=1ff81fe027f7e7e00ff7e00800100fe:fc7e00007cff0081007ffc00ff"
#guard run "0110" [] (.xop (.bin .psubusb .xmm6 .xmm1)) [(.xmm6, 0x81fe80ff80ff00000281028002817e81, 0x0), (.xmm1, 0xb7fff0001007f0100003900ffffff, 0x10100ff009c00007fff00ffffff007b)] == "0110 x6=0:81f3010080fe00000181024702000000"
#guard run "1110" [] (.vop (.vbin .vpsubusb .l128 .xmm11 .xmm1 .xmm8)) [(.xmm11, 0x0, 0xffff0000800000e8010100ffff8001cb), (.xmm1, 0xcb58f56ecb8e7fb4e0a5d4cb83f1d79e, 0xa5f3e2044355921ddd7f562820c1fcc6), (.xmm8, 0x0, 0x81ff010081fe81ff01027e0102feff81)] == "1110 x11=0:cb58f56ecb8e7fb4e0a5d4cb83f1d79e"
#guard run "1110" [] (.vop (.vbin .vpsubusb .l128 .xmm6 .xmm9 .xmm7)) [(.xmm6, 0x536b85ef1232de99b029e6d87b1bc799, 0x0), (.xmm9, 0x27e84c7ad49d59765935bd21084f3e81, 0xffffff7fff0000ffff003d01738000), (.xmm7, 0x817e007f007e00fe7f7f0201808181, 0x80010600000080800000ff001d00ff)] == "1110 x6=0:2767007a559d007600003e1f07000000"
#guard run "0000" [] (.vop (.vbin .vpsubusb .l256 .xmm3 .xmm5 .xmm1)) [(.xmm3, 0xfffe02ff02000081017e0102fe7e0181, 0x8000ff80010b0101000e00ff00ff7fff), (.xmm5, 0x6ef2990c770fa34c97fde5fa0a2e176a, 0x0), (.xmm1, 0x0, 0xec9bfdeb80de1849d0069226a459ec7c)] == "0000 x3=0:6ef2990c770fa34c97fde5fa0a2e176a"
#guard run "0011" [] (.vop (.vbin .vpsubusb .l256 .xmm12 .xmm4 .xmm2)) [(.xmm12, 0xfe80800101ff80ff007f818080fefefe, 0x0), (.xmm4, 0x181027f017e817f7e02fe80017eff81, 0x16674e87d70d728281d50d1cbeebc05e), (.xmm2, 0x7fff00d60117ffff007200c8007f00da, 0x0)] == "0011 x12=16674e87d70d728281d50d1cbeebc05e:200006700007e00fe000100ff00"
#guard run "0101" [] (.xop (.bin .pmaddubsw .xmm8 .xmm5)) [(.xmm8, 0x7e0181000001027f8181fe8100028000, 0xff8081007efe01ff017fff0081017e7f), (.xmm5, 0x0, 0xff7e7e02027fff7f010201017e7e)] == "0101 x8=ff8081007efe01ff017fff0081017e7f:0"
#guard run "1101" [] (.xop (.bin .pmaddubsw .xmm3 .xmm8)) [(.xmm3, 0x1ff81817f807eff818100ffff8081ff, 0x0), (.xmm8, 0xffff007f0000011d00ff000100ffff80, 0xbb0100ffff0133000b010001b1014a)] == "1101 x3=0:ff003fff00001d61ff7f00ffff808000"
#guard run "0001" [] (.vop (.vbin .vpmaddubsw .l128 .xmm8 .xmm10 .xmm7)) [(.xmm8, 0x0, 0x58000101007fff7fff014effffffff), (.xmm10, 0x7e81807efe7ffe7e7f00ff00fefe0001, 0xd12f585a8bf125ff12697fe830a8a0d0), (.xmm7, 0x81fffffe7f81010180fffe0200fe7f02, 0x8000000000800080ff80ffff00b9)] == "0001 x8=0:c0fdfe843f01017cc080fe02fe040002"
#guard run "0010" [] (.vop (.vbin .vpmaddubsw .l128 .xmm3 .xmm15 .xmm5)) [(.xmm3, 0xfefefe027e00fe0000ff027eff008101, 0x0), (.xmm15, 0xffff7fff00b40100009eff800100, 0x807fff0000817f01007f0200ff7f7fff), (.xmm5, 0xc3e1d1b5bb91769dceb29ec7553b8b9c, 0x1007ffeff7f8100fe02020201fffe00)] == "0010 x3=0:867a8000ba64ffcedcd2722bff8b"
#guard run "0000" [] (.vop (.vbin .vpmaddubsw .l256 .xmm15 .xmm3 .xmm6)) [(.xmm15, 0x7eff0202007f7f7e01ff007e8000fe00, 0x19a014e00ffff800080000100807fff), (.xmm3, 0xe8138a5ccba3f8adfeae9769f49ec517, 0x80000101b0800000800001), (.xmm6, 0x81feffff7e02ff02fe7e7e7f00ff8080, 0x0)] == "0000 x15=0:8cc2ff1a6530006253a87e69ff629200"
#guard run "1001" [] (.vop (.vbin .vpmaddubsw .l256 .xmm3 .xmm6 .xmm1)) [(.xmm3, 0x0, 0x1aa8000800001a301fc007f00808000), (.xmm6, 0x1018180ff02807e00007e7f7e007f00, 0xaeffff01e101d40107ff80ff8001f4), (.xmm1, 0x9232700792ce3df150f27ace20a1cecc, 0x101ed00ff008000007fff00ff00ee)] == "1001 x3=aeee12ff1f960000007e01ff80eed8:ffc43bf0920a171e0000233e0fc0e732"

/-! ## Machine code

The bytes LLVM 19's assembler gives for the printed text. -/

#guard code (.storeImm8 { base := .r13, index := some .r12, scale := 8, disp := -129 } 0xff) "mov BYTE PTR [r13+r12*8-129], 255" [0x43, 0xc6, 0x84, 0xe5, 0x7f, 0xff, 0xff, 0xff, 0xff]
#guard code (.movLow8 .rsi { base := .rsp }) "mov sil, BYTE PTR [rsp]" [0x40, 0x8a, 0x34, 0x24]
#guard code (.movLow16 .r9 { base := .rbp }) "mov r9w, WORD PTR [rbp]" [0x66, 0x44, 0x8b, 0x4d, 0x00]
#guard code (.movzx8r .rax .rdi) "movzx eax, dil" [0x40, 0x0f, 0xb6, 0xc7]
#guard code (.movzx16r .r8 .rcx) "movzx r8d, cx" [0x44, 0x0f, 0xb7, 0xc1]
#guard code (.movzx16rq .rax .r9) "movzx rax, r9w" [0x49, 0x0f, 0xb7, 0xc1]
#guard code (.cmp8 .rax .rcx) "cmp al, cl" [0x38, 0xc8]
#guard code (.cmp8 .rsi .r9) "cmp sil, r9b" [0x44, 0x38, 0xce]
#guard code (.cmpMem .b { base := .r13, index := some .r12, scale := 8, disp := -129 } .rdi) "cmp BYTE PTR [r13+r12*8-129], dil" [0x43, 0x38, 0xbc, 0xe5, 0x7f, 0xff, 0xff, 0xff]
#guard code (.cmpMem .w { base := .r13, index := some .r12, scale := 8, disp := -129 } .rax) "cmp WORD PTR [r13+r12*8-129], ax" [0x66, 0x43, 0x39, 0x84, 0xe5, 0x7f, 0xff, 0xff, 0xff]
#guard code (.cmpMem .d { base := .rax } .r9) "cmp DWORD PTR [rax], r9d" [0x44, 0x39, 0x08]
#guard code (.cmpMem .q { base := .rax } .rcx) "cmp QWORD PTR [rax], rcx" [0x48, 0x39, 0x08]
#guard code (.shl8 .rbp 1) "shl bpl, 1" [0x40, 0xd0, 0xe5]
#guard code (.shl8 .rax 4) "shl al, 4" [0xc0, 0xe0, 0x04]
#guard code (.lea32 .rax { base := .r13, index := some .r12, scale := 8, disp := -129 }) "lea eax, DWORD PTR [r13+r12*8-129]" [0x43, 0x8d, 0x84, 0xe5, 0x7f, 0xff, 0xff, 0xff]
#guard code (.inc32 .r8) "inc r8d" [0x41, 0xff, 0xc0]
#guard code (.dec32 .rax) "dec eax" [0xff, 0xc8]
#guard code (.neg .r12) "neg r12" [0x49, 0xf7, 0xdc]
#guard code (.movdqaStore { base := .rsp, disp := 16 } .xmm9) "movdqa XMMWORD PTR [rsp+16], xmm9" [0x66, 0x44, 0x0f, 0x7f, 0x4c, 0x24, 0x10]
#guard code (.imul32 .r8 .rax) "imul r8d, eax" [0x44, 0x0f, 0xaf, 0xc0]
#guard code (.imul32Imm .rax .rax 0x85ebca77) "imul eax, eax, -2048144777" [0x69, 0xc0, 0x77, 0xca, 0xeb, 0x85]
#guard code (.imul32Imm .rdx .r11 0x9e3779b1) "imul edx, r11d, -1640531535" [0x41, 0x69, 0xd3, 0xb1, 0x79, 0x37, 0x9e]
#guard code (.imul32Imm .r10 .rbx 0x9e3779b1) "imul r10d, ebx, -1640531535" [0x44, 0x69, 0xd3, 0xb1, 0x79, 0x37, 0x9e]
#guard code (.imul32Imm .rax .rcx 127) "imul eax, ecx, 127" [0x6b, 0xc1, 0x7f]
#guard code (.imul32Imm .rax .rcx 128) "imul eax, ecx, 128" [0x69, 0xc1, 0x80, 0x00, 0x00, 0x00]
#guard code (.imul32Imm .r15 .r8 0xffffff80) "imul r15d, r8d, -128" [0x45, 0x6b, 0xf8, 0x80]
#guard code (.imul32Imm .rax .rcx 0xffffff7f) "imul eax, ecx, -129" [0x69, 0xc1, 0x7f, 0xff, 0xff, 0xff]
#guard code (.bt32 .rcx 31) "bt ecx, 31" [0x0f, 0xba, 0xe1, 0x1f]
#guard code (.bts32 .rax .r9) "bts eax, r9d" [0x44, 0x0f, 0xab, 0xc8]
#guard code (.cmov32 .l .rax .r9) "cmovl eax, r9d" [0x41, 0x0f, 0x4c, 0xc1]
#guard code (.cmov .ge .rax (.reg .r9)) "cmovge rax, r9" [0x49, 0x0f, 0x4d, 0xc1]
#guard code (.cmov .le .rax (.reg .rcx)) "cmovle rax, rcx" [0x48, 0x0f, 0x4e, 0xc1]
#guard code (.cmov32 .g .r9 .rax) "cmovg r9d, eax" [0x44, 0x0f, 0x4f, 0xc8]
#guard code (.shift .rol .rax 8) "rol rax, 8" [0x48, 0xc1, 0xc0, 0x08]
#guard code (.shift32 .rol .r9 1) "rol r9d, 1" [0x41, 0xd1, 0xc1]
#guard code (.shift .sar .rcx 63) "sar rcx, 63" [0x48, 0xc1, 0xf9, 0x3f]
#guard code (.shift32 .sar .rcx 31) "sar ecx, 31" [0xc1, 0xf9, 0x1f]
#guard code (.xop (.bin .paddb .xmm1 .xmm9)) "paddb xmm1, xmm9" [0x66, 0x41, 0x0f, 0xfc, 0xc9]
#guard code (.vop (.vbin .vpaddb .l256 .xmm8 .xmm1 .xmm9)) "vpaddb ymm8, ymm1, ymm9" [0xc5, 0x35, 0xfc, 0xc1]
#guard code (.vop (.vpblendvb .l128 .xmm0 .xmm9 .xmm2 .xmm15)) "vpblendvb xmm0, xmm9, xmm2, xmm15" [0xc4, 0xe3, 0x31, 0x4c, 0xc2, 0xf0]
#guard code (.vop (.vpblendvb .l256 .xmm8 .xmm1 .xmm9 .xmm3)) "vpblendvb ymm8, ymm1, ymm9, ymm3" [0xc4, 0x43, 0x75, 0x4c, 0xc1, 0x30]
#guard code (.bzhi .rax .r9 .r14) "bzhi rax, r9, r14" [0xc4, 0xc2, 0x88, 0xf5, 0xc1]
#guard code (.bextr .r8 .rcx .rdx) "bextr r8, rcx, rdx" [0xc4, 0x62, 0xe8, 0xf7, 0xc1]
#guard code (.bts .rax .r9) "bts rax, r9" [0x4c, 0x0f, 0xab, 0xc8]
#guard code (.rolCl .r9) "rol r9, cl" [0x49, 0xd3, 0xc1]
#guard code (.movzxAh .rdi) "movzx edi, ah" [0x0f, 0xb6, 0xfc]
#guard code (.movsx16 .r9 { base := .r13, index := some .r12, scale := 8, disp := -129 }) "movsx r9, WORD PTR [r13+r12*8-129]" [0x4f, 0x0f, 0xbf, 0x8c, 0xe5, 0x7f, 0xff, 0xff, 0xff]
#guard code (.cmpImm16 .r9 0x80) "cmp r9w, -128" [0x66, 0x41, 0x83, 0xf9, 0x80]
#guard code (.cmpMemImm { base := .r13, index := some .r12, scale := 8, disp := -129 } 0x7f) "cmp QWORD PTR [r13+r12*8-129], 127" [0x4b, 0x83, 0xbc, 0xe5, 0x7f, 0xff, 0xff, 0xff, 0x7f]
#guard code (.cmpMemImm { base := .rax } 0x80) "cmp QWORD PTR [rax], 128" [0x48, 0x81, 0x38, 0x80, 0x00, 0x00, 0x00]
#guard code (.aluStore .add { base := .r13, index := some .r12, scale := 8, disp := -129 } .rsi) "add QWORD PTR [r13+r12*8-129], rsi" [0x4b, 0x01, 0xb4, 0xe5, 0x7f, 0xff, 0xff, 0xff]
#guard code (.aluStore .sub { base := .rsp } .r9) "sub QWORD PTR [rsp], r9" [0x4c, 0x29, 0x0c, 0x24]
#guard code (.aluStore .or { base := .rbp } .rax) "or QWORD PTR [rbp], rax" [0x48, 0x09, 0x45, 0x00]
#guard code (.orStoreImm { base := .rax } 0xffffff80) "or QWORD PTR [rax], -128" [0x48, 0x83, 0x08, 0x80]
#guard code (.orStoreImm { base := .rax } 0x80000000) "or QWORD PTR [rax], -2147483648" [0x48, 0x81, 0x08, 0x00, 0x00, 0x00, 0x80]
#guard code (.incMem { base := .r13, index := some .r12, scale := 8, disp := -129 }) "inc QWORD PTR [r13+r12*8-129]" [0x4b, 0xff, 0x84, 0xe5, 0x7f, 0xff, 0xff, 0xff]
#guard code (.decMem { base := .rax }) "dec QWORD PTR [rax]" [0x48, 0xff, 0x08]
#guard code (.setcc .s .rsi) "sets sil" [0x40, 0x0f, 0x98, 0xc6]
#guard code (.setcc .be .rax) "setbe al" [0x0f, 0x96, 0xc0]
#guard code (.setcc .ns .r9) "setns r9b" [0x41, 0x0f, 0x99, 0xc1]
#guard code (.cmov .ns .rax (.reg .r9)) "cmovns rax, r9" [0x49, 0x0f, 0x49, 0xc1]
#guard code (.cmov .s .r9 (.reg .rax)) "cmovs r9, rax" [0x4c, 0x0f, 0x48, 0xc8]
#guard code (.movupsLoad .xmm9 { base := .rsp, disp := 16 }) "movups xmm9, XMMWORD PTR [rsp+16]" [0x44, 0x0f, 0x10, 0x4c, 0x24, 0x10]
#guard code (.movupsStore { base := .r13, index := some .r12, scale := 8, disp := -129 } .xmm1) "movups XMMWORD PTR [r13+r12*8-129], xmm1" [0x43, 0x0f, 0x11, 0x8c, 0xe5, 0x7f, 0xff, 0xff, 0xff]
#guard code (.vop (.vmovd .xmm9 .rcx)) "vmovd xmm9, ecx" [0xc5, 0x79, 0x6e, 0xc9]
#guard code (.vop (.vmovd .xmm1 .r9)) "vmovd xmm1, r9d" [0xc4, 0xc1, 0x79, 0x6e, 0xc9]
#guard code (.vop (.vpbroadcastb .l256 .xmm9 .xmm1)) "vpbroadcastb ymm9, xmm1" [0xc4, 0x62, 0x7d, 0x78, 0xc9]
#guard code (.vop (.vpbroadcastb .l128 .xmm1 .xmm9)) "vpbroadcastb xmm1, xmm9" [0xc4, 0xc2, 0x79, 0x78, 0xc9]
#guard code (.xop (.bin .pminub .xmm1 .xmm9)) "pminub xmm1, xmm9" [0x66, 0x41, 0x0f, 0xda, 0xc9]
#guard code (.xop (.bin .pmaxub .xmm9 .xmm1)) "pmaxub xmm9, xmm1" [0x66, 0x44, 0x0f, 0xde, 0xc9]
#guard code (.xop (.bin .pcmpeqb .xmm1 .xmm2)) "pcmpeqb xmm1, xmm2" [0x66, 0x0f, 0x74, 0xca]
#guard code (.xop (.bin .psadbw .xmm1 .xmm9)) "psadbw xmm1, xmm9" [0x66, 0x41, 0x0f, 0xf6, 0xc9]
#guard code (.vop (.vbin .vpminub .l256 .xmm8 .xmm1 .xmm9)) "vpminub ymm8, ymm1, ymm9" [0xc5, 0x35, 0xda, 0xc1]
#guard code (.vop (.vbin .vpmaxub .l128 .xmm8 .xmm1 .xmm2)) "vpmaxub xmm8, xmm1, xmm2" [0xc5, 0x71, 0xde, 0xc2]
#guard code (.vop (.vbin .vpcmpeqb .l256 .xmm0 .xmm9 .xmm2)) "vpcmpeqb ymm0, ymm9, ymm2" [0xc5, 0xb5, 0x74, 0xc2]
#guard code (.vop (.vbin .vpsadbw .l256 .xmm0 .xmm1 .xmm9)) "vpsadbw ymm0, ymm1, ymm9" [0xc5, 0xb5, 0xf6, 0xc1]

-- The bytes GNU Binutils 2.46 gives.
#guard code (.vmovqStore { base := .r13, index := some .r12, scale := 1, disp := 1 } .xmm12) "vmovq QWORD PTR [r13+r12*1+1], xmm12" [0xc4, 0x01, 0x79, 0xd6, 0x64, 0x25, 0x01]
#guard code (.addLoad16 .r12 { base := .r8, index := some .rcx, scale := 4, disp := -129 }) "add r12w, WORD PTR [r8+rcx*4-129]" [0x66, 0x45, 0x03, 0xa4, 0x88, 0x7f, 0xff, 0xff, 0xff]
#guard code (.vpbroadcastdLoad .xmm11 { base := .r13, index := some .r10, scale := 4, disp := 4096 }) "vpbroadcastd ymm11, DWORD PTR [r13+r10*4+4096]" [0xc4, 0x02, 0x7d, 0x58, 0x9c, 0x95, 0x00, 0x10, 0x00, 0x00]
#guard code (.vextracti128Store { base := .r12, index := some .r11, scale := 2, disp := -128 } .xmm15 0xd7) "vextracti128 XMMWORD PTR [r12+r11*2-128], ymm15, 215" [0xc4, 0x03, 0x7d, 0x39, 0x7c, 0x5c, 0x80, 0xd7]
#guard code (.vinserti128Load .xmm6 .xmm8 { base := .rax, index := some .r13, scale := 2, disp := -128 } 0xbe) "vinserti128 ymm6, ymm8, XMMWORD PTR [rax+r13*2-128], 190" [0xc4, 0xa3, 0x3d, 0x38, 0x74, 0x68, 0x80, 0xbe]
#guard code (.vmovdStore { base := .r12, index := some .rsi, scale := 2, disp := 128 } .xmm6) "vmovd DWORD PTR [r12+rsi*2+128], xmm6" [0xc4, 0xc1, 0x79, 0x7e, 0xb4, 0x74, 0x80, 0x00, 0x00, 0x00]
#guard code (.vpmovzxbwLoad .xmm5 { base := .rsi, index := some .r13, scale := 2, disp := 127 }) "vpmovzxbw ymm5, XMMWORD PTR [rsi+r13*2+127]" [0xc4, 0xa2, 0x7d, 0x30, 0x6c, 0x6e, 0x7f]
#guard code (.bzhi32 .rax .r12 .r15) "bzhi eax, r12d, r15d" [0xc4, 0xc2, 0x00, 0xf5, 0xc4]
#guard code (.vmovqR .r13 .xmm12) "vmovq r13, xmm12" [0xc4, 0x41, 0xf9, 0x7e, 0xe5]
#guard code (.test8 .r13 0x7e) "test r13b, 126" [0x41, 0xf6, 0xc5, 0x7e]
#guard code (.vmovdR .r12 .xmm11) "vmovd r12d, xmm11" [0xc4, 0x41, 0x79, 0x7e, 0xdc]
#guard code (.popcnt32 .r13 .rbp) "popcnt r13d, ebp" [0xf3, 0x44, 0x0f, 0xb8, 0xed]
#guard code (.not32 .r13) "not r13d" [0x41, 0xf7, 0xd5]
#guard code (.movzxBh .rdi) "movzx edi, bh" [0x0f, 0xb6, 0xff]
#guard code (.xop (.bin .pmaddubsw .xmm1 .xmm0)) "pmaddubsw xmm1, xmm0" [0x66, 0x0f, 0x38, 0x04, 0xc8]
#guard code (.xop (.bin .packuswb .xmm14 .xmm11)) "packuswb xmm14, xmm11" [0x66, 0x45, 0x0f, 0x67, 0xf3]
#guard code (.vop (.vbin .vpackuswb .l256 .xmm9 .xmm0 .xmm13)) "vpackuswb ymm9, ymm0, ymm13" [0xc4, 0x41, 0x7d, 0x67, 0xcd]
#guard code (.xop (.bin .psubusb .xmm0 .xmm11)) "psubusb xmm0, xmm11" [0x66, 0x41, 0x0f, 0xd8, 0xc3]
#guard code (.vop (.vbin .vpmaddubsw .l256 .xmm15 .xmm11 .xmm3)) "vpmaddubsw ymm15, ymm11, ymm3" [0xc4, 0x62, 0x25, 0x04, 0xfb]
#guard code (.vop (.vbin .vpsubusb .l256 .xmm15 .xmm8 .xmm13)) "vpsubusb ymm15, ymm8, ymm13" [0xc4, 0x41, 0x3d, 0xd8, 0xfd]
#guard code (.test8 .rdi 0x1) "test dil, 1" [0x40, 0xf6, 0xc7, 0x01]
#guard code (.test8 .rax 0xff) "test al, 255" [0xa8, 0xff]

/-! ## What the measurements cannot show -/

-- A condition faults if a flag it reads is undefined, even where the others decide it.
#guard ["?100", "0?00", "00?0", "000?"].map (fun f => [Cond.l, .ge, .le, .g].map fun c => (eval c (st f [] [])).isSome) ==
  [[true, true, true, true], [true, true, false, false], [false, false, false, false], [false, false, false, false]]

-- Counts and offsets the model leaves out.
#guard [Instr.shl8 .rax 0, .shl8 .rax 8, .bt32 .rax 32].all fun i => run "0000" [] i == "fault"
#guard [Instr.shl8 .rax 7, .bt32 .rax 31].all fun i => run "0000" [] i != "fault"

-- `cmp` reads only its operand's bytes, which must all be readable; a store's must be writable.
#guard [(OpSize.b, 1), (.w, 2), (.d, 4), (.q, 8)].all fun (z, k) =>
  run "0000" [(.rax, buf + 65600 - k)] (.cmpMem z { base := .rax } .rcx) != "fault" &&
    run "0000" [(.rax, buf + 65601 - k)] (.cmpMem z { base := .rax } .rcx) == "fault"
#guard run "0000" [(.rax, buf + 65599)] (.movLow8 .rcx { base := .rax }) != "fault"
#guard run "0000" [(.rax, buf + 65600)] (.movLow8 .rcx { base := .rax }) == "fault"
#guard run "0000" [(.rax, buf + 65598)] (.movLow16 .rcx { base := .rax }) != "fault"
#guard run "0000" [(.rax, buf + 65599)] (.movLow16 .rcx { base := .rax }) == "fault"
#guard run "0000" [(.rax, buf + 65535)] (.storeImm8 { base := .rax } 1) != "fault"
#guard run "0000" [(.rax, buf + 65536)] (.storeImm8 { base := .rax } 1) == "fault"
#guard run "0000" [(.rax, buf + 65520)] (.movdqaStore { base := .rax } .xmm1) != "fault"
#guard run "0000" [(.rax, buf + 65536)] (.movdqaStore { base := .rax } .xmm1) == "fault"

-- An instruction with a REX prefix, as one that names `r8` to `r15` has, cannot name `ah`.
#guard [Reg.rdi, .r8, .r15].map (fun d => (run "0000" [] (.movzxAh d) != "fault", (Instr.encode (.movzxAh d)).isSome)) ==
  [(true, true), (false, false), (false, false)]
#guard [Reg.rdi, .rbx, .r8, .r15].map (fun d => (run "0000" [] (.movzxBh d) != "fault", (Instr.encode (.movzxBh d)).isSome)) ==
  [(true, true), (true, true), (false, false), (false, false)]
-- `setcc` of a condition on an undefined flag faults.
#guard run "??0?" [] (.setcc .s .rax) != "fault"
#guard run "01?1" [] (.setcc .s .rax) == "fault"
-- Arithmetic on memory needs all of its 8 bytes writable, not only readable.
#guard [Instr.aluStore .add { base := .rax } .rcx, .orStoreImm { base := .rax } 1, .incMem { base := .rax }, .decMem { base := .rax }].all fun i =>
  run "0000" [(.rax, buf + 65528)] i != "fault" && run "0000" [(.rax, buf + 65529)] i == "fault" &&
    run "0000" [(.rax, buf + 65536)] i == "fault"
#guard run "0000" [(.rax, buf + 65592)] (.cmpMemImm { base := .rax } 1) != "fault"
#guard run "0000" [(.rax, buf + 65593)] (.cmpMemImm { base := .rax } 1) == "fault"
-- Each form with a memory operand accesses its bytes and no more: all of a load's readable, all of a store's writable.
#guard [(Instr.addLoad16 .rcx { base := .rax }, 2), (.vpbroadcastdLoad .xmm0 { base := .rax }, 4),
  (.vinserti128Load .xmm0 .xmm1 { base := .rax } 1, 16), (.vpmovzxbwLoad .xmm0 { base := .rax }, 16)].all fun (i, k) =>
  run "0000" [(.rax, buf + 65600 - k)] i != "fault" && run "0000" [(.rax, buf + 65601 - k)] i == "fault"
#guard [(Instr.vmovdStore { base := .rax } .xmm0, 4), (.vmovqStore { base := .rax } .xmm0, 8),
  (.vextracti128Store { base := .rax } .xmm0 1, 16)].all fun (i, k) =>
  run "0000" [(.rax, buf + 65536 - k)] i != "fault" && run "0000" [(.rax, buf + 65537 - k)] i == "fault"

/-! ## The addresses leaked, the features required, and the framework -/

def m : MemOp := { base := .rax, index := some .rcx, disp := 1 }

#guard [Instr.storeImm8 m 0, .movLow8 .rdx m, .movLow16 .rdx m, .cmpMem .q m .rdx, .movdqaStore m .xmm0].all fun i =>
  addrs i (st "0000" [] []) == [15]
#guard addrs (.lea32 .rdx m) (st "0000" [] []) == []
#guard [Instr.aluStore .sub m .rdx, .orStoreImm m 1, .incMem m, .decMem m, .cmpMemImm m 1, .movsx16 .rdx m,
  .movupsLoad .xmm0 m, .movupsStore m .xmm0].all fun i => addrs i (st "0000" [] []) == [15]
#guard [Instr.addLoad16 .rdx m, .vmovdStore m .xmm0, .vmovqStore m .xmm0, .vinserti128Load .xmm0 .xmm1 m 1, .vextracti128Store m .xmm0 1,
  .vpbroadcastdLoad .xmm0 m, .vpmovzxbwLoad .xmm0 m].all fun i => addrs i (st "0000" [] []) == [15]

-- `bzhi` and `bextr` leak both of their sources: neither may take secret data.
#guard [Instr.bzhi .rdx .rsi .rcx, .bextr .rdx .rsi .rcx].all fun i => addrs i (st "0000" [(.rsi, 1), (.rcx, 2)] []) == [1, 2]
example : ¬ ConstantTime (M := isa) (fun _ => True) (fun _ _ => True) (.block [.bzhi .rdx .rsi .rcx]) := fun h =>
  absurd (h (st "0000" [(.rcx, 1)] []) (st "0000" [(.rcx, 2)] []) _ _ _ _ trivial trivial trivial
    (.block rfl) (.block rfl)) (by decide +kernel)
example : ¬ ConstantTime (M := isa) (fun _ => True) (fun _ _ => True) (.block [.bextr .rdx .rsi .rcx]) := fun h =>
  absurd (h (st "0000" [(.rsi, 1)] []) (st "0000" [(.rsi, 2)] []) _ _ _ _ trivial trivial trivial
    (.block rfl) (.block rfl)) (by decide +kernel)
-- So do `popcnt` and `bzhi` of 32 bits.
#guard addrs (.popcnt32 .rdx .rsi) (st "0000" [(.rsi, 1), (.rcx, 2)] []) == [1]
#guard addrs (.bzhi32 .rdx .rsi .rcx) (st "0000" [(.rsi, 1), (.rcx, 2)] []) == [1, 2]
example : ¬ ConstantTime (M := isa) (fun _ => True) (fun _ _ => True) (.block [.popcnt32 .rdx .rsi]) := fun h =>
  absurd (h (st "0000" [(.rsi, 1)] []) (st "0000" [(.rsi, 2)] []) _ _ _ _ trivial trivial trivial
    (.block rfl) (.block rfl)) (by decide +kernel)
example : ¬ ConstantTime (M := isa) (fun _ => True) (fun _ _ => True) (.block [.bzhi32 .rdx .rsi .rcx]) := fun h =>
  absurd (h (st "0000" [(.rcx, 1)] []) (st "0000" [(.rcx, 2)] []) _ _ _ _ trivial trivial trivial
    (.block rfl) (.block rfl)) (by decide +kernel)

#guard [Instr.storeImm8 m 0, .cmp8 .rax .rcx, .neg .rax, .cmov32 .l .rax .rcx, .movdqaStore m .xmm0,
  .xop (.bin .paddb .xmm0 .xmm1)].all (isa.requires · == [])
#guard isa.requires (.vop (.vbin .vpaddb .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vpblendvb .l256 .xmm0 .xmm1 .xmm2 .xmm3)) == ["avx2"]
#guard isa.requires (.vop (.vpblendvb .l128 .xmm0 .xmm1 .xmm2 .xmm3)) == ["avx"]
#guard [Instr.bzhi .rax .rcx .rdx, .bextr .rax .rcx .rdx, .vop (.vmovd .xmm0 .rax), .vop (.vpbroadcastb .l128 .xmm0 .xmm1),
  .vop (.vbin .vpsadbw .l128 .xmm0 .xmm1 .xmm2), .vop (.vbin .vpsadbw .l256 .xmm0 .xmm1 .xmm2)].map (isa.requires ·) ==
  [["bmi2"], ["bmi1"], ["avx"], ["avx2"], ["avx"], ["avx2"]]
#guard [Instr.popcnt32 .rax .rcx, .bzhi32 .rax .rcx .rdx, .vmovdR .rax .xmm0, .vmovdStore m .xmm0, .vmovqR .rax .xmm0,
  .vmovqStore m .xmm0, .vinserti128Load .xmm0 .xmm1 m 1, .vextracti128Store m .xmm0 1, .vpbroadcastdLoad .xmm0 m,
  .vpmovzxbwLoad .xmm0 m, .xop (.bin .pmaddubsw .xmm0 .xmm1)].map (isa.requires ·) ==
  [["popcnt"], ["bmi2"], ["avx"], ["avx"], ["avx"], ["avx"], ["avx2"], ["avx2"], ["avx2"], ["avx2"], ["ssse3"]]
#guard [VBinOp.vpackuswb, .vpsubusb, .vpmaddubsw].all fun op =>
  isa.requires (.vop (.vbin op .l128 .xmm0 .xmm1 .xmm2)) == ["avx"] && isa.requires (.vop (.vbin op .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard [Instr.test8 .rax 1, .not32 .rax, .addLoad16 .rax m, .movzxBh .rax, .xop (.bin .packuswb .xmm0 .xmm1),
  .xop (.bin .psubusb .xmm0 .xmm1)].all (isa.requires · == [])
#guard [Instr.bts .rax .rcx, .rolCl .rax, .incMem m, .setcc .s .rax, .movupsLoad .xmm0 m, .xop (.bin .psadbw .xmm0 .xmm1)].all
  (isa.requires · == [])

/-- Whether `rdx` and the flags are public after `i`, from the public
registers `rs` and secret flags; `none` where the analysis refuses `i`. -/
def pub (rs : List Reg) (i : Instr) : Option (Bool × Bool) :=
  (X86_64.Taint.step (Taint.ofRegs rs) i).map fun τ => (X86_64.Taint.pub τ .rdx, τ.flags)

-- What is loaded is secret, and so is a comparison with it, or a `cmov` on secret flags.
#guard [Instr.movLow8 .rdx m, .cmpMem .b m .rdx, .cmp8 .rdx .rcx, .cmov32 .l .rdx .rcx, .movzx8r .rdx .rcx, .lea32 .rdx m].map
    (pub [.rax, .rcx, .rdx]) ==
  [some (false, false), some (true, false), some (true, true), some (false, false), some (true, false), some (true, false)]
-- An access at a secret address is refused.
#guard [Instr.movLow8 .rdx m, .movLow16 .rdx m, .cmpMem .b m .rdx, .storeImm8 m 0, .movdqaStore m .xmm0].all fun i =>
  pub [.rax, .rdx] i == none
#guard [Instr.movzx8r .rdx .rcx, .lea32 .rdx m, .bts32 .rdx .rcx, .imul32 .rdx .rcx].all fun i =>
  pub [.rax, .rdx] i == some (false, false)

-- `imul` by an immediate is as public as its source, whatever its destination was, and leaks nothing.
#guard [[Reg.rcx], [.rdx]].map (pub · (.imul32Imm .rdx .rcx 19)) == [some (true, true), some (false, false)]
#guard addrs (.imul32Imm .rdx .rcx 19) (st "0000" [] []) == [] && isa.requires (.imul32Imm .rdx .rcx 19) == []
#guard isa.writesSp (.imul32Imm .rsp .rcx 19) && !isa.writesSp (.imul32Imm .rcx .rsp 19)

-- `bzhi` and `bextr` are refused unless both sources are public.
#guard [Instr.bzhi .rdx .rsi .rcx, .bextr .rdx .rsi .rcx].all fun i =>
  pub [.rsi, .rcx] i == some (true, true) && pub [.rsi] i == none && pub [.rcx] i == none
#guard pub [.rsi] (.popcnt32 .rdx .rsi) == some (true, true) && pub [.rcx] (.popcnt32 .rdx .rsi) == none
#guard pub [.rsi, .rcx] (.bzhi32 .rdx .rsi .rcx) == some (true, true) && pub [.rsi] (.bzhi32 .rdx .rsi .rcx) == none &&
  pub [.rcx] (.bzhi32 .rdx .rsi .rcx) == none
-- `pdep` and the vector instructions for public data only are refused whatever is public.
#guard [Instr.pdep .rdx .rsi .rcx, .epub (.vpopcntb (.lo .xmm1)) (.lo .xmm0), .epub (.vpexpandb .k1 (.lo .xmm1)) (.lo .xmm0),
    .epubLoad (.ypermb (.lo .xmm1)) (.lo .xmm0) m, .epubLoad (.vpexpandb .k1) (.lo .xmm0) m].all fun i =>
  pub [.rax, .rcx, .rsi] i == none
-- What comes from memory or a vector register is secret, and an access at a secret address is refused.
#guard [Instr.addLoad16 .rdx m, .vmovdR .rdx .xmm0, .vmovqR .rdx .xmm0].map (pub [.rax, .rcx, .rdx]) ==
  [some (false, false), some (false, false), some (false, false)]
#guard [Instr.addLoad16 .rdx m, .vmovdStore m .xmm0, .vmovqStore m .xmm0, .vinserti128Load .xmm0 .xmm1 m 1, .vextracti128Store m .xmm0 1,
  .vpbroadcastdLoad .xmm0 m, .vpmovzxbwLoad .xmm0 m].all fun i => pub [.rax, .rdx] i == none && (pub [.rax, .rcx] i).isSome
-- `test` leaves flags as public as its register, `not` a register as public as it was, `movzx` of `bh` as public as `rbx`.
#guard [Instr.test8 .rdx 1, .not32 .rdx, .movzxBh .rdx].map (pub [.rdx]) == [some (true, true), some (true, false), some (false, false)]
#guard [Instr.test8 .rdx 1, .not32 .rdx, .movzxBh .rdx].map (pub [.rbx]) == [some (false, false), some (false, false), some (true, false)]
-- What arithmetic on memory leaves in the flags is secret, and its address must be public.
#guard [Instr.aluStore .add m .rdx, .orStoreImm m 1, .incMem m, .decMem m, .cmpMemImm m 1].all fun i =>
  pub [.rax, .rcx, .rdx] i == some (true, false) && pub [.rax, .rdx] i == none
-- `movzx` of `ah` is as public as `rax`; `setcc` depends on the flags and on `rdx`; `cmp` with an immediate on its register.
#guard [Instr.movzxAh .rdx, .setcc .s .rdx, .cmpImm16 .rdx 1, .bts .rdx .rcx, .rolCl .rdx].map (pub [.rdx]) ==
  [some (false, false), some (false, false), some (true, true), some (false, false), some (false, false)]

/-- Whether the taint analysis leaves the memory a store wrote public: `rdx`
loaded again after `is`, from the public registers `rsp`, `rax` and `rdx`. -/
def reload (is : List Instr) : Option Bool :=
  let τ₀ : X86_64.Taint.T := { Taint.ofRegs [.rax, .rdx] with lens := [64], bases := [(.rax, 0, 0)] }
  ((is ++ [Instr.mov .rdx (.mem { base := .rax })]).foldlM (X86_64.Taint.step ·) τ₀).map (X86_64.Taint.pub · .rdx)

-- A public quadword is secret again after arithmetic on it, and not after a store beside it.
#guard reload [.store { base := .rax } .rdx] == some true
#guard [Instr.aluStore .add { base := .rax } .rdx, .orStoreImm { base := .rax } 1, .incMem { base := .rax }, .decMem { base := .rax }].all fun i =>
  reload [.store { base := .rax } .rdx, i] == some false
#guard reload [.store { base := .rax } .rdx, .incMem { base := .rax, disp := 8 }] == some true
-- So it is after a store of a vector register over any of its bytes.
#guard [Instr.vmovdStore { base := .rax, disp := 4 } .xmm0, .vmovqStore { base := .rax, disp := 7 } .xmm0,
  .vextracti128Store { base := .rax, disp := 7 } .xmm0 1].all fun i => reload [.store { base := .rax } .rdx, i] == some false
#guard [Instr.vmovdStore { base := .rax, disp := 8 } .xmm0, .vmovqStore { base := .rax, disp := 8 } .xmm0,
  .vextracti128Store { base := .rax, disp := 8 } .xmm0 1].all fun i => reload [.store { base := .rax } .rdx, i] == some true

end VG.Test.X86_64Narrow
