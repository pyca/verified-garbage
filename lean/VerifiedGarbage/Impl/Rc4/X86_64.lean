module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# RC4 on baseline x86-64

The 256-byte table at `rdi` is sixteen rows of sixteen bytes. A
secret-indexed lookup visits every row at its fixed address, comparing the
numbers of the row's bytes with the index (`pcmpeqb`) and keeping the byte
whose number it is. A secret-indexed replacement visits every row the same
way and stores it back, with the selected byte exclusive-ored with the
difference of its old and new values. Only the row addresses, the PRGA index
`i`, the key offset and the pointers are public.

Registers: the table at `rdi`, the public index `i` in `rcx`, the secret
index of a lookup or replacement in `r9`, its result in `rax`; `r10` and
`r11` are scratch, and so are the vector registers, which hold nothing from
one lookup to the next. Initialization keeps the key at `rsi`, its length in
`rdx`, the key offset in `r8` and `j` in `r9`; the stream function keeps
the data at `rsi`, the remaining length in `rdx` and `j` in `r8`. Only
caller-saved registers are used, and no stack.
-/

@[expose] public section

namespace VG.Impl.Rc4.X86_64

open VG.X86_64

/-- `[base + offset]`. -/
def at_ (base : Reg) (offset : Nat) : MemOp := { base, disp := Int.ofNat offset }

/-- `[base + index]`. -/
def atIdx (base index : Reg) : MemOp := { base, index := some index }

/-- An immediate. -/
def imm (n : Nat) : Src := .imm (BitVec.ofNat 32 n)

/-- A vector instruction on two registers. -/
def x (op : XBinOp) (a b : XReg) : Instr := .xop (.bin op a b)

/-- Every byte of `d` := the byte in `r`. Clobbers `r10` and the flags. -/
def splat (d : XReg) (r : Reg) : List Instr :=
  [.imul32Imm .r10 r 0x01010101, .xop (.movq d .r10), .xop (.pshufd d d 0)]

/-- Before the rows: the index `r9` in every byte of `xmm1`, the numbers of
the first row's bytes in `xmm0`, 16 in every byte of `xmm2`, nothing found
yet in `xmm3`, and the first row's offset in `r10`. -/
def start : List Instr :=
  splat .xmm1 .r9 ++
    ([.movImm64 .r10 0x0706050403020100, .xop (.movq .xmm0 .r10),
      .movImm64 .r10 0x0f0e0d0c0b0a0908, .xop (.movq .xmm2 .r10), x .punpcklqdq .xmm0 .xmm2,
      .mov32 .r10 (imm 0x10101010), .xop (.movq .xmm2 .r10), .xop (.pshufd .xmm2 .xmm2 0),
      x .pxor .xmm3 .xmm3, .alu32 .xor .r10 (.reg .r10)] : List Instr)

/-- After a row: the numbers of the next one's bytes, and its offset. -/
def nextRow : List Instr :=
  [x .paddb .xmm0 .xmm2, .alu .add .r10 (imm 16), .alu .cmp .r10 (imm 256)]

/-- `rax` := the only byte of `xmm3` that may not be zero. -/
def found : List Instr :=
  [x .pxor .xmm4 .xmm4, x .psadbw .xmm3 .xmm4, .xop (.pshufd .xmm4 .xmm3 0xee),
   x .por .xmm3 .xmm4, .movqR .rax .xmm3]

/-- Keep the row's byte `r9` in `xmm3`, if it has it. -/
def lookupRow : List Instr :=
  ([x .movdqa .xmm4 .xmm0, x .pcmpeqb .xmm4 .xmm1, .movdquLoad .xmm5 (atIdx .rdi .r10),
    x .pand .xmm4 .xmm5, x .por .xmm3 .xmm4] : List Instr) ++ nextRow

/-- The byte of the table at `rdi` indexed by the byte `r9`, into `rax`.
Clobbers `r10`, `xmm0` to `xmm5` and the flags. -/
def lookup : Prog isa :=
  .seq (.block start) (.seq (.loop (.block lookupRow) .ne) (.block found))

/-- Replace the row's byte `r9`, if it has it, with the one in every byte of
`xmm6`, and keep in `xmm3` the bits of it that change. -/
def replaceRow : List Instr :=
  ([x .movdqa .xmm4 .xmm0, x .pcmpeqb .xmm4 .xmm1, .movdquLoad .xmm5 (atIdx .rdi .r10),
    x .movdqa .xmm7 .xmm5, x .pxor .xmm7 .xmm6, x .pand .xmm4 .xmm7, x .pxor .xmm5 .xmm4,
    .movdquStore (atIdx .rdi .r10) .xmm5, x .por .xmm3 .xmm4] : List Instr) ++ nextRow

/-- Replace the byte of the table at `rdi` indexed by the byte `r9` with the
byte at the public index `rcx`, returning its original value in `rax`.
Clobbers `r10`, `r11`, `xmm0` to `xmm7` and the flags. -/
def replace : Prog isa :=
  .seq (.block (([.movzx8 .r11 (atIdx .rdi .rcx)] : List Instr) ++ splat .xmm6 .r11 ++ start))
    (.seq (.loop (.block replaceRow) .ne) (.block (found ++ [.alu .xor .rax (.reg .r11)])))

/-- Store the identity permutation, a byte at a time. -/
def identityStep : List Instr :=
  [.store8 (atIdx .rdi .rcx) .rcx, .alu .add .rcx (imm 1), .alu .cmp .rcx (imm 256)]

/-- `j += S[i] + key[off]`, the swap, then the next key offset (0 at the key
length, without a branch: `r10` is zeroed first, so that the mask `sbb` makes
of it is visibly public) and `i`. -/
def scheduleStep : Prog isa :=
  .seq (.block [.movzx8 .r10 (atIdx .rdi .rcx), .alu .add .r9 (.reg .r10),
      .movzx8 .r10 (atIdx .rsi .r8), .alu .add .r9 (.reg .r10), .alu .and .r9 (imm 255)])
    (.seq replace
      (.block [.store8 (atIdx .rdi .rcx) .rax,
        .alu .add .r8 (imm 1), .alu32 .xor .r10 (.reg .r10), .alu .cmp .r8 (.reg .rdx),
        .alu .sbb .r10 (.reg .r10),
        .alu .and .r8 (.reg .r10),
        .alu .add .rcx (imm 1), .alu .cmp .rcx (imm 256)]))

/-- Key scheduling after the key-length check: the context to `rdi`, the key
to `rsi` and its length to `rdx`. -/
def initValid : Prog isa :=
  .seq (.block [.mov .rax (.reg .rdi), .mov .rdi (.reg .rdx), .mov .rdx (.reg .rsi),
      .mov .rsi (.reg .rax), .alu32 .xor .rcx (.reg .rcx)])
    (.seq (.loop (.block identityStep) .ne)
      (.seq (.block [.alu32 .xor .rcx (.reg .rcx), .alu32 .xor .r8 (.reg .r8), .alu32 .xor .r9 (.reg .r9)])
        (.seq (.loop scheduleStep .ne)
          (.block [.alu32 .xor .rax (.reg .rax), .store8 (at_ .rdi 256) .rax,
            .store8 (at_ .rdi 257) .rax]))))

/-- Checked key scheduling: CF is set by `key_len - 1 < 256`; invalid
lengths return 1, valid lengths 0. -/
def init : Prog isa :=
  .seq (.block [.mov .rax (.reg .rsi), .alu .sub .rax (imm 1), .alu .cmp .rax (imm 256)])
    (.ite .ae (.block [.mov .rax (imm 1)]) initValid)

/-- One PRGA step: `i += 1`, `j += S[i]`, the swap, then the keystream byte
`S[S[i] + S[j]]` XORed into the next data byte. -/
def applyStep : Prog isa :=
  .seq (.block [.alu .add .rcx (imm 1), .alu .and .rcx (imm 255),
      .movzx8 .r10 (atIdx .rdi .rcx), .alu .add .r8 (.reg .r10), .alu .and .r8 (imm 255),
      .mov .r9 (.reg .r8)])
    (.seq replace
      (.seq (.block [.movzx8 .r10 (atIdx .rdi .rcx), .store8 (atIdx .rdi .rcx) .rax,
          .alu .add .rax (.reg .r10), .alu .and .rax (imm 255), .mov .r9 (.reg .rax)])
        (.seq lookup
          (.block [.movzx8 .r10 (at_ .rsi 0), .alu .xor .r10 (.reg .rax), .store8 (at_ .rsi 0) .r10,
            .alu .add .rsi (imm 1), .alu .sub .rdx (imm 1)]))))

/-- Streaming XOR, preserving the permutation and both PRGA indices. The
indices are loaded first, and `len` tested. -/
def apply : Prog isa :=
  .seq (.block [.movzx8 .rcx (at_ .rdi 256), .movzx8 .r8 (at_ .rdi 257),
      .alu .test .rdx (.reg .rdx)])
    (.ite .e (.block [])
      (.seq (.loop applyStep .ne)
        (.block [.store8 (at_ .rdi 256) .rcx, .store8 (at_ .rdi 257) .r8])))

end VG.Impl.Rc4.X86_64
