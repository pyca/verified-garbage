module

import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print

/-!
# Semantics tests for the x86-64 `lea r64, m`, `inc r64`, `dec r64` and `mov m64, imm32`

Each expected value was measured on an x86-64 CPU (an Intel Xeon, family 6,
model 106, stepping 6), by running the instruction's machine code on the same
inputs and reading the registers, RFLAGS (with `pushfq`) and memory after it,
and is compared with the model's result. This tests the transcription of the
SDM's pseudocode, which review of the TCB would otherwise have to catch by
eye: CF kept, and OF, SF and ZF from the result, for `inc` and `dec`; the
address modulo 2^64, and no flag changed, for `lea`; and the immediate
sign-extended, the 8 bytes written and no other, for the store.
-/

namespace VG.Test.X86_64LeaIncDecStoreImm

open X86_64

/-- The writable region of `s`, and a readable one after it. -/
def buf : Addr := 0x10000000

/-- Byte `a` of memory before each store, as it was on the CPU. -/
def byte (a : Addr) : Byte := BitVec.ofNat 8 ((a - buf).toNat * 37 + 11)

/-- A state with `a` in `rax`, `b` in `rcx` and 7 in every other register. -/
def s (a b : BitVec 64) (cf zf sf o : Option Bool) : State where
  gpr r := if r = .rax then a else if r = .rcx then b else 7
  cf := cf
  zf := zf
  sf := sf
  of := o
  mem := byte
  rd := [⟨buf + 65536, 64⟩]
  wr := [⟨buf, 65536⟩]

/-- `inc rax` or `dec rax` with `a` in `rax`, `c` in CF and `!c` in the other
flags: the expected result, CF, ZF, SF and OF, and no other register changed. -/
def un (i : Reg → Instr) (c : Bool) (a r : BitVec 64) (cf zf sf o : Bool) : Bool :=
  (exec (i .rax) (s a 7 (some c) (some !c) (some !c) (some !c))).map
      (fun t => (t.gpr .rax, t.cf, t.zf, t.sf, t.of, t.gpr .rcx, t.gpr .rsp)) ==
    some (r, some cf, some zf, some sf, some o, 7, 7)

/-- `lea rdx, [m]` with `a` in `rax` and `b` in `rcx`: the expected result,
with the flags, defined or not, and the other registers unchanged. -/
def lea (m : MemOp) (a b r : BitVec 64) : Bool :=
  [some false, some true, none].all fun f =>
    (exec (.lea .rdx m) (s a b f f f f)).map
        (fun t => (t.gpr .rdx, t.gpr .rax, t.gpr .rcx, t.cf, t.zf, t.sf, t.of)) ==
      some (r, a, b, f, f, f, f)

/-- `mov QWORD PTR [m], v` with `a` in `rax` and `b` in `rcx`: the address it
writes, the only one it accesses, the expected quadword there, and the bytes
around it and the flags unchanged. -/
def storeImm (m : MemOp) (v : Int) (a b : BitVec 64) (ea : Addr) (w : BitVec 64) : Bool :=
  let i : Instr := .storeImm m (BitVec.ofInt 32 v)
  let s₀ := s a b (some true) (some false) (some true) none
  addrs i s₀ == [ea] &&
  match exec i s₀ with
  | none => false
  | some t => t.mem.readW ea 64 == w &&
      (List.range 16).all (fun k => t.mem (ea - 16 + BitVec.ofNat 64 k) == byte (ea - 16 + BitVec.ofNat 64 k) &&
        t.mem (ea + 8 + BitVec.ofNat 64 k) == byte (ea + 8 + BitVec.ofNat 64 k)) &&
      (t.gpr .rax, t.gpr .rcx, t.cf, t.zf, t.sf, t.of) == (a, b, some true, some false, some true, none)

/-- The text and the bytes of an instruction, which the printer can encode. -/
def code (i : Instr) (t : String) (b : List Nat) : Bool :=
  i.asm == [t] && i.encode == some [b] && (printer.unencodable i).isNone

/-! ## `inc rax` -/

#guard un .inc false 0x0 0x1 false false false false
#guard un .inc true 0x0 0x1 true false false false
#guard un .inc false 0x1 0x2 false false false false
#guard un .inc true 0x1 0x2 true false false false
#guard un .inc false 0x2 0x3 false false false false
#guard un .inc true 0x2 0x3 true false false false
#guard un .inc false 0x7ffffffffffffffe 0x7fffffffffffffff false false false false
#guard un .inc true 0x7ffffffffffffffe 0x7fffffffffffffff true false false false
#guard un .inc false 0x7fffffffffffffff 0x8000000000000000 false false true true
#guard un .inc true 0x7fffffffffffffff 0x8000000000000000 true false true true
#guard un .inc false 0x8000000000000000 0x8000000000000001 false false true false
#guard un .inc true 0x8000000000000000 0x8000000000000001 true false true false
#guard un .inc false 0x8000000000000001 0x8000000000000002 false false true false
#guard un .inc true 0x8000000000000001 0x8000000000000002 true false true false
#guard un .inc false 0xffffffffffffffff 0x0 false true false false
#guard un .inc true 0xffffffffffffffff 0x0 true true false false
#guard un .inc false 0xfffffffffffffffe 0xffffffffffffffff false false true false
#guard un .inc true 0xfffffffffffffffe 0xffffffffffffffff true false true false
#guard un .inc false 0xffffffff 0x100000000 false false false false
#guard un .inc true 0xffffffff 0x100000000 true false false false
#guard un .inc false 0x100000000 0x100000001 false false false false
#guard un .inc true 0x100000000 0x100000001 true false false false
#guard un .inc false 0xdeadbeefcafebabe 0xdeadbeefcafebabf false false true false
#guard un .inc true 0xdeadbeefcafebabe 0xdeadbeefcafebabf true false true false

/-! ## `dec rax` -/

#guard un .dec false 0x0 0xffffffffffffffff false false true false
#guard un .dec true 0x0 0xffffffffffffffff true false true false
#guard un .dec false 0x1 0x0 false true false false
#guard un .dec true 0x1 0x0 true true false false
#guard un .dec false 0x2 0x1 false false false false
#guard un .dec true 0x2 0x1 true false false false
#guard un .dec false 0x7ffffffffffffffe 0x7ffffffffffffffd false false false false
#guard un .dec true 0x7ffffffffffffffe 0x7ffffffffffffffd true false false false
#guard un .dec false 0x7fffffffffffffff 0x7ffffffffffffffe false false false false
#guard un .dec true 0x7fffffffffffffff 0x7ffffffffffffffe true false false false
#guard un .dec false 0x8000000000000000 0x7fffffffffffffff false false false true
#guard un .dec true 0x8000000000000000 0x7fffffffffffffff true false false true
#guard un .dec false 0x8000000000000001 0x8000000000000000 false false true false
#guard un .dec true 0x8000000000000001 0x8000000000000000 true false true false
#guard un .dec false 0xffffffffffffffff 0xfffffffffffffffe false false true false
#guard un .dec true 0xffffffffffffffff 0xfffffffffffffffe true false true false
#guard un .dec false 0xfffffffffffffffe 0xfffffffffffffffd false false true false
#guard un .dec true 0xfffffffffffffffe 0xfffffffffffffffd true false true false
#guard un .dec false 0xffffffff 0xfffffffe false false false false
#guard un .dec true 0xffffffff 0xfffffffe true false false false
#guard un .dec false 0x100000000 0xffffffff false false false false
#guard un .dec true 0x100000000 0xffffffff true false false false
#guard un .dec false 0xdeadbeefcafebabe 0xdeadbeefcafebabd false false true false
#guard un .dec true 0xdeadbeefcafebabe 0xdeadbeefcafebabd true false true false

/-! ## `lea rdx, [rax + rcx * scale + disp]` -/

#guard lea { base := .rax } 0x1000 0x20 0x1000
#guard lea { base := .rax } 0xdeadbeefcafebabe 0x123456789abcdef 0xdeadbeefcafebabe
#guard lea { base := .rax } 0xffffffffffffffff 0x8000000000000001 0xffffffffffffffff
#guard lea { base := .rax, disp := -32 } 0x1000 0x20 0xfe0
#guard lea { base := .rax, disp := -32 } 0xdeadbeefcafebabe 0x123456789abcdef 0xdeadbeefcafeba9e
#guard lea { base := .rax, disp := -32 } 0xffffffffffffffff 0x8000000000000001 0xffffffffffffffdf
#guard lea { base := .rax, disp := 2147483647 } 0x1000 0x20 0x80000fff
#guard lea { base := .rax, disp := 2147483647 } 0xdeadbeefcafebabe 0x123456789abcdef 0xdeadbef04afebabd
#guard lea { base := .rax, disp := 2147483647 } 0xffffffffffffffff 0x8000000000000001 0x7ffffffe
#guard lea { base := .rax, disp := -2147483648 } 0x1000 0x20 0xffffffff80001000
#guard lea { base := .rax, disp := -2147483648 } 0xdeadbeefcafebabe 0x123456789abcdef 0xdeadbeef4afebabe
#guard lea { base := .rax, disp := -2147483648 } 0xffffffffffffffff 0x8000000000000001 0xffffffff7fffffff
#guard lea { base := .rax, index := some .rcx, scale := 1 } 0x1000 0x20 0x1020
#guard lea { base := .rax, index := some .rcx, scale := 1 } 0xdeadbeefcafebabe 0x123456789abcdef 0xdfd1045754aa88ad
#guard lea { base := .rax, index := some .rcx, scale := 1 } 0xffffffffffffffff 0x8000000000000001 0x8000000000000000
#guard lea { base := .rax, index := some .rcx, scale := 1, disp := -32 } 0x1000 0x20 0x1000
#guard lea { base := .rax, index := some .rcx, scale := 1, disp := -32 } 0xdeadbeefcafebabe 0x123456789abcdef 0xdfd1045754aa888d
#guard lea { base := .rax, index := some .rcx, scale := 1, disp := -32 } 0xffffffffffffffff 0x8000000000000001 0x7fffffffffffffe0
#guard lea { base := .rax, index := some .rcx, scale := 2, disp := 127 } 0x1000 0x20 0x10bf
#guard lea { base := .rax, index := some .rcx, scale := 2, disp := 127 } 0xdeadbeefcafebabe 0x123456789abcdef 0xe0f449bede56571b
#guard lea { base := .rax, index := some .rcx, scale := 2, disp := 127 } 0xffffffffffffffff 0x8000000000000001 0x80
#guard lea { base := .rax, index := some .rcx, scale := 4, disp := -129 } 0x1000 0x20 0xfff
#guard lea { base := .rax, index := some .rcx, scale := 4, disp := -129 } 0xdeadbeefcafebabe 0x123456789abcdef 0xe33ad48df1adf1f9
#guard lea { base := .rax, index := some .rcx, scale := 4, disp := -129 } 0xffffffffffffffff 0x8000000000000001 0xffffffffffffff82
#guard lea { base := .rax, index := some .rcx, scale := 8, disp := 4096 } 0x1000 0x20 0x2100
#guard lea { base := .rax, index := some .rcx, scale := 8, disp := 4096 } 0xdeadbeefcafebabe 0x123456789abcdef 0xe7c7ea2c185d3a36
#guard lea { base := .rax, index := some .rcx, scale := 8, disp := 4096 } 0xffffffffffffffff 0x8000000000000001 0x1007
#guard lea { base := .rax, index := some .rax, scale := 8, disp := 1 } 0x1000 0x20 0x9001
#guard lea { base := .rax, index := some .rax, scale := 8, disp := 1 } 0xdeadbeefcafebabe 0x123456789abcdef 0xd41bb66e22f490af
#guard lea { base := .rax, index := some .rax, scale := 8, disp := 1 } 0xffffffffffffffff 0x8000000000000001 0xfffffffffffffff8

/-! ## `mov QWORD PTR [rax + rcx * scale + disp], imm32` -/

#guard storeImm { base := .rax } (0) 0x10000100 0x7 0x10000100 0x0
#guard storeImm { base := .rax } (1) 0x10000100 0x7 0x10000100 0x1
#guard storeImm { base := .rax } (32) 0x10000100 0x7 0x10000100 0x20
#guard storeImm { base := .rax } (-1) 0x10000100 0x7 0x10000100 0xffffffffffffffff
#guard storeImm { base := .rax } (2147483647) 0x10000100 0x7 0x10000100 0x7fffffff
#guard storeImm { base := .rax } (-2147483648) 0x10000100 0x7 0x10000100 0xffffffff80000000
#guard storeImm { base := .rax } (305419896) 0x10000100 0x7 0x10000100 0x12345678
#guard storeImm { base := .rax } (-305419896) 0x10000100 0x7 0x10000100 0xffffffffedcba988
#guard storeImm { base := .rax, index := some .rcx, scale := 8, disp := -32 } (0) 0x10000100 0x20 0x100001e0 0x0
#guard storeImm { base := .rax, index := some .rcx, scale := 8, disp := -32 } (1) 0x10000100 0x20 0x100001e0 0x1
#guard storeImm { base := .rax, index := some .rcx, scale := 8, disp := -32 } (32) 0x10000100 0x20 0x100001e0 0x20
#guard storeImm { base := .rax, index := some .rcx, scale := 8, disp := -32 } (-1) 0x10000100 0x20 0x100001e0 0xffffffffffffffff
#guard storeImm { base := .rax, index := some .rcx, scale := 8, disp := -32 } (2147483647) 0x10000100 0x20 0x100001e0 0x7fffffff
#guard storeImm { base := .rax, index := some .rcx, scale := 8, disp := -32 } (-2147483648) 0x10000100 0x20 0x100001e0 0xffffffff80000000
#guard storeImm { base := .rax, index := some .rcx, scale := 8, disp := -32 } (305419896) 0x10000100 0x20 0x100001e0 0x12345678
#guard storeImm { base := .rax, index := some .rcx, scale := 8, disp := -32 } (-305419896) 0x10000100 0x20 0x100001e0 0xffffffffedcba988

/-! ## Machine code

The bytes LLVM 19's assembler gives for the printed text, which GNU `as`
and `objdump` agree with. -/

#guard code (.inc .rax) "inc rax" [0x48, 0xff, 0xc0]
#guard code (.inc .rsp) "inc rsp" [0x48, 0xff, 0xc4]
#guard code (.inc .r8) "inc r8" [0x49, 0xff, 0xc0]
#guard code (.inc .r15) "inc r15" [0x49, 0xff, 0xc7]
#guard code (.dec .rcx) "dec rcx" [0x48, 0xff, 0xc9]
#guard code (.dec .r12) "dec r12" [0x49, 0xff, 0xcc]
#guard code (.lea .rax { base := .rbx }) "lea rax, QWORD PTR [rbx]" [0x48, 0x8d, 0x03]
#guard code (.lea .r12 { base := .rax, index := some .r14, scale := 1, disp := -32 }) "lea r12, QWORD PTR [rax+r14*1-32]" [0x4e, 0x8d, 0x64, 0x30, 0xe0]
#guard code (.lea .rsi { base := .rsi, index := some .r14, scale := 1, disp := 3 }) "lea rsi, QWORD PTR [rsi+r14*1+3]" [0x4a, 0x8d, 0x74, 0x36, 0x03]
#guard code (.lea .r15 { base := .r13 }) "lea r15, QWORD PTR [r13]" [0x4d, 0x8d, 0x7d, 0x00]
#guard code (.lea .rdx { base := .rbp, index := some .r9, scale := 8 }) "lea rdx, QWORD PTR [rbp+r9*8]" [0x4a, 0x8d, 0x54, 0xcd, 0x00]
#guard code (.lea .rcx { base := .rsp, disp := 128 }) "lea rcx, QWORD PTR [rsp+128]" [0x48, 0x8d, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00]
#guard code (.lea .r8 { base := .r12, index := some .rbp, scale := 4, disp := -2147483648 }) "lea r8, QWORD PTR [r12+rbp*4-2147483648]" [0x4d, 0x8d, 0x84, 0xac, 0x00, 0x00, 0x00, 0x80]
#guard code (.storeImm { base := .rsp, disp := 96 } (0)) "mov QWORD PTR [rsp+96], 0" [0x48, 0xc7, 0x44, 0x24, 0x60, 0x00, 0x00, 0x00, 0x00]
#guard code (.storeImm { base := .rsp, disp := 96 } (32)) "mov QWORD PTR [rsp+96], 32" [0x48, 0xc7, 0x44, 0x24, 0x60, 0x20, 0x00, 0x00, 0x00]
#guard code (.storeImm { base := .r13 } (-1)) "mov QWORD PTR [r13], -1" [0x49, 0xc7, 0x45, 0x00, 0xff, 0xff, 0xff, 0xff]
#guard code (.storeImm { base := .rax, index := some .r15, scale := 2, disp := -129 } (305419896)) "mov QWORD PTR [rax+r15*2-129], 305419896" [0x4a, 0xc7, 0x84, 0x78, 0x7f, 0xff, 0xff, 0xff, 0x78, 0x56, 0x34, 0x12]

/-! ## What the measurements cannot show -/

-- `inc` and `dec` keep an undefined CF, and do not fault on it.
#guard (exec (.inc .rax) (s 1 7 none none none none)).map (fun t => (t.gpr .rax, t.cf, t.of)) == some (2, none, some false)
#guard (exec (.dec .rax) (s 1 7 none none none none)).map (fun t => (t.gpr .rax, t.cf, t.zf)) == some (0, none, some true)

-- `lea` accesses nothing: its address may be outside every region, and is not observed.
#guard addrs (.lea .rdx { base := .rax }) (s 0 0 none none none none) == []

-- The store faults unless all 8 bytes are writable: at the region's last 8
-- bytes it does not, one byte on it does, as before the region and where
-- memory may only be read.
#guard (exec (.storeImm { base := .rax } 1) (s (buf + 65528) 7 none none none none)).isSome
#guard (exec (.storeImm { base := .rax } 1) (s (buf + 65529) 7 none none none none)).isNone
#guard (exec (.storeImm { base := .rax } 1) (s (buf - 1) 7 none none none none)).isNone
#guard (exec (.storeImm { base := .rax } 1) (s (buf + 65536) 7 none none none none)).isNone

-- An operand with no encoding is refused: `rsp` as an index, a scale other
-- than 1, 2, 4 and 8, and a displacement of more than 32 bits.
#guard [({ base := .rax, index := some .rsp } : MemOp), { base := .rax, index := some .rcx, scale := 3 },
    { base := .rax, disp := 2 ^ 31 }, { base := .rax, disp := -2 ^ 31 - 1 }].all fun m =>
  (printer.unencodable (.lea .rdx m)).isSome && (printer.unencodable (.storeImm m 0)).isSome

-- All four are in the x86-64 baseline, and write `rsp` only as their destination.
#guard [Instr.lea .rax { base := .rcx }, .inc .rax, .dec .rax, .storeImm { base := .rax } 0].all fun i =>
  isa.requires i == []
#guard [Instr.lea .rsp { base := .rax }, .inc .rsp, .dec .rsp].all isa.writesSp
#guard [Instr.lea .rax { base := .rsp }, .inc .rax, .dec .rax, .storeImm { base := .rsp } 0].all (!isa.writesSp ·)

end VG.Test.X86_64LeaIncDecStoreImm
