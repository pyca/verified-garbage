module

import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-!
# Semantics tests for x86-64 forms of 8, 16 and 32 bits, signed conditions, and byte vectors

Each expected value was measured on an x86-64 CPU (an Intel Xeon, family 6,
model 106, stepping 6), by running the instruction's machine code on the same
inputs and reading the general-purpose and `ymm` registers, RFLAGS (with
`pushfq`) and memory after it, and is compared with the model's result. Only
the `?`s are not measured: the flags that the SDM leaves undefined, and the
model too.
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

/-! ## `imul r32, r32`, `bt r32, n`, `bts r32, r32` -/

#guard run "0011" [(.rdx, 0x7), (.rcx, 0xffffffff00000006)] (.imul32 .rdx .rcx) == "0??0 rdx=2a"
#guard run "0011" [(.rdx, 0x10000), (.rcx, 0x8000)] (.imul32 .rdx .rcx) == "1??1 rdx=80000000"
#guard run "0011" [(.rdx, 0xffffffff), (.rcx, 0x80000000)] (.imul32 .rdx .rcx) == "1??1 rdx=80000000"
#guard run "0011" [(.rdx, 0xfffffffe), (.rcx, 0x3)] (.imul32 .rdx .rcx) == "0??0 rdx=fffffffa"
#guard run "0011" [(.rdx, 0x12345678), (.rcx, 0x9abcdef0)] (.imul32 .rdx .rcx) == "1??1 rdx=242d2080"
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

/-! ## The addresses leaked, the features required, and the framework -/

def m : MemOp := { base := .rax, index := some .rcx, disp := 1 }

#guard [Instr.storeImm8 m 0, .movLow8 .rdx m, .movLow16 .rdx m, .cmpMem .q m .rdx, .movdqaStore m .xmm0].all fun i =>
  addrs i (st "0000" [] []) == [15]
#guard addrs (.lea32 .rdx m) (st "0000" [] []) == []

#guard [Instr.storeImm8 m 0, .cmp8 .rax .rcx, .neg .rax, .cmov32 .l .rax .rcx, .movdqaStore m .xmm0,
  .xop (.bin .paddb .xmm0 .xmm1)].all (isa.requires · == [])
#guard isa.requires (.vop (.vbin .vpaddb .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vpblendvb .l256 .xmm0 .xmm1 .xmm2 .xmm3)) == ["avx2"]
#guard isa.requires (.vop (.vpblendvb .l128 .xmm0 .xmm1 .xmm2 .xmm3)) == ["avx"]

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

end VG.Test.X86_64Narrow
