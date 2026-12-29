module

public import VerifiedGarbage.Impl.Sha3.X86_64

/-!
# SLH-DSA on x86-64: four SHA-256 tweakable hashes, for the SHA2 parameter sets

`thash4(in = rdi, stride = rsi, len = rdx, out = rcx, work = r8)` of the
SHA2 parameter sets of security category 1 (`n = 16`): for each lane `k`,
whose message is `PK.seed ‖ ADRS ‖ M` (`len` bytes at `in + k·stride`), it
writes `Trunc_n(SHA-256(PK.seed ‖ toByte(0, 64 − n) ‖ ADRSᶜ ‖ M))` to the `n`
bytes at `in + k·stride + n + 32`, over the start of `M` (FIPS 205 §11.2.1).
The hash value of SHA-256 after the first block, `PK.seed ‖ toByte(0, 48)`,
is the 32 bytes at `work + 1600`, which the caller computed once for the key
(and the code only reads): the code hashes, from it, the rest of each lane's
padded message, `ADRSᶜ ‖ M` with SHA-256's padding for a message of
`64 + 22 + |M|` bytes, `nb = ⌈(22 + |M| + 9) / 64⌉` blocks, and does not read
the lane's own `PK.seed`.

It hashes one lane after the other (`lane`): for the lane in `r12`, it copies
the hash value to `work[ST]`, builds the lane's blocks in `work[BUF]`
(`build`), calls the variant's compression function, which updates the hash
value with the `nb` blocks (`r15`), and writes the hash value's first four
words, big-endian, to the lane's output (`out`). It finds the pointers of the
call from `r8` (`work`). With a compression function of two messages at once
(`Compress2.lean`), `thash4x2` builds the blocks of two lanes, the second's
hash value and blocks after the first's, before each call.

`build` stores the blocks 16 bytes at a time, as the compression functions
load them: a load of bytes that several shorter stores have just written has to
wait for all of them, which slows the SHA extensions' compression function down
noticeably. The first 16 bytes are `ADRS[3] ‖
ADRS[8 : 16] ‖ ADRS[19] ‖ ADRS[20 : 26]`, put together in `xmm0` (`head`). What
follows them in `ADRSᶜ ‖ M` is `ADRS[26 : 32] ‖ M`, contiguous in the lane, of
which `msgCopy` copies all but the last six bytes (`|M| = len − 48` is a
positive multiple of 16). `padding` stores those six bytes, `0x80` and zeros,
then zeros, and `8·(len + 38)`, the bit length, big-endian in the last eight
bytes of the last block. Every address and branch depends only on the pointers
and `len`.

Registers: `r8` = `work`, `rbx` = the number of lanes done, `r12` = the lane,
`r13` = `stride`, `r14` = `len`, `r15` = `nb`; the caller's values of these
but `r8` are saved in `work[SAVE]` and restored at the end.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Thash4Sha2

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

/-- Where things are in `work`: the lane's blocks (10 blocks, the most a
message `LenOk` allows takes) and its hash value, each with room for a second
lane's after it, the saved registers and the
compression function's working space. -/
def oBuf : Nat := 0
def oSt : Nat := 1280
def oSave : Nat := 1344
def oScr : Nat := 1392
/-- The hash value after `PK.seed`'s block. -/
def oMid : Nat := 1600

/-- The registers the code uses that the calling convention preserves, saved
in `work[oSave]`. -/
def saved : List Reg := [.rbx, .r12, .r13, .r14, .r15]

/-- `[b + i + d]`. -/
def ix (b i : Reg) (d : Int) : MemOp := { base := b, index := some i, scale := 1, disp := d }

/-- Save the registers, and set `rbx` = 0, `r12`
= lane 0, `r13` = `stride`, `r14` = `len` and `r15` = `nb = (len + 46) / 64`. -/
def pro : List Instr :=
  (List.range 5).map (fun i => .store (at_ .r8 (oSave + 8 * i)) (saved.getD i .rbx)) ++
  [.mov32 .rbx (.imm 0), .mov .r12 (.reg .rdi), .mov .r13 (.reg .rsi), .mov .r14 (.reg .rdx),
    .mov .r15 (.reg .rdx), .alu .add .r15 (.imm 46), .shift .shr .r15 6]

/-- Restore them. -/
def epi : List Instr :=
  (List.range 5).map fun i => .mov (saved.getD i .rbx) (.mem (at_ .r8 (oSave + 8 * i)))

/-- The hash value after `PK.seed`'s block to `work[st]`. -/
def midCopy (st : Nat) : List Instr :=
  (List.range 2).flatMap fun i => [.movdquLoad .xmm0 (at_ .r8 (oMid + 16 * i)), .movdquStore (at_ .r8 (st + 16 * i)) .xmm0]

/-- The first 16 bytes, of `ADRSᶜ`, of the lane at `L` (its address at
`L + 16`) to `work[buf]`: `ADRS[3]`, `ADRS[8 : 16]` from the second byte on,
and `ADRS[19 : 26]` from the tenth. -/
def head (L : Reg) (buf : Nat) : List Instr :=
  [.movzx8 .rax (at_ L 19), .mov .rdx (.mem (at_ L 24)), .xop (.movq .xmm0 .rax), .xop (.movq .xmm1 .rdx),
    .xop (.shift .pslldq .xmm1 1), .xop (.bin .por .xmm0 .xmm1), .movdquLoad .xmm1 (at_ L 26),
    .xop (.shift .psrldq .xmm1 9), .xop (.shift .pslldq .xmm1 9), .xop (.bin .por .xmm0 .xmm1),
    .movdquStore (at_ .r8 buf) .xmm0]

/-- The rest of `ADRSᶜ` and the message `M` of the lane at `L` but its last
six bytes, to `work[buf + 16]`, 16 bytes at a time (`rcx` the position in
`work[buf]`, up to `rdx = len − 32`). -/
def msgCopy (L : Reg) (buf : Nat) : Prog isa :=
  .seq (.block [.mov .rdx (.reg .r14), .alu .sub .rdx (.imm 32), .mov32 .rcx (.imm 16)])
    (.loop (.block [.movdquLoad .xmm0 (ix L .rcx 26), .movdquStore (ix .r8 .rcx buf) .xmm0,
      .alu .add .rcx (.imm 16), .alu .cmp .rcx (.reg .rdx)]) .ne)

/-- The last six bytes of `M` and the padding, from `rcx = len − 32` on:
`xmm0` holds the 16 bytes to store next, at first the six bytes, `0x80` and
zeros and then zeros, until the last block's last 16 bytes (at
`rdx = 64·nb − 16`), which take the bit length in their second half. -/
def padding (L : Reg) (buf : Nat) : Prog isa :=
  .seq (.block [.mov .rax (.mem (ix L .r14 (-8))), .shift .shr .rax 16, .mov32 .rdx (.imm 0x80), .shift .shl .rdx 48,
      .alu .or .rax (.reg .rdx), .mov .rdx (.reg .r15), .shift .shl .rdx 6, .alu .sub .rdx (.imm 16),
      .alu .cmp .rcx (.reg .rdx), .xop (.movq .xmm0 .rax)])
    (.seq (.ite .ne
        (.loop (.block [.movdquStore (ix .r8 .rcx buf) .xmm0, .alu .add .rcx (.imm 16), .alu .cmp .rcx (.reg .rdx),
          .xop (.bin .pxor .xmm0 .xmm0)]) .ne)
        (.block []))
      (.block [.mov .rax (.reg .r14), .alu .add .rax (.imm 38), .shift .shl .rax 3, .bswap .rax,
        .xop (.movq .xmm1 .rax), .xop (.shift .pslldq .xmm1 8), .xop (.bin .por .xmm0 .xmm1),
        .movdquStore (ix .r8 .rcx buf) .xmm0]))

/-- The lane at `L`'s hash value and blocks, in `work[st]` and `work[buf]`. -/
def build (L : Reg) (st buf : Nat) : Prog isa :=
  .seq (.block (midCopy st ++ head L buf)) (.seq (msgCopy L buf) (padding L buf))

/-- The first four words of `work[st]`, big-endian, to the lane at `L`'s output. -/
def out (L : Reg) (st : Nat) : List Instr :=
  (List.range 4).flatMap fun i =>
    [.mov32 .rax (.mem (at_ .r8 (st + 4 * i))), .bswap32 .rax, .store32 (at_ L (48 + 4 * i)) .rax]

/-! ## The lanes -/

/-- `rdi ← work + ST`, `rsi ← work + BUF`, `rdx ← nb`, `rcx ← work + oScr`: the
arguments of a compression function (`compress(state, blocks, n, scratch)`). -/
def args : List Instr :=
  [.mov .rdi (.reg .r8), .alu .add .rdi (.imm (BitVec.ofNat 32 oSt)), .mov .rsi (.reg .r8),
    .alu .add .rsi (.imm (BitVec.ofNat 32 oBuf)), .mov .rdx (.reg .r15), .mov .rcx (.reg .r8),
    .alu .add .rcx (.imm (BitVec.ofNat 32 oScr))]

/-- The lane in `r12`: its blocks, a call of the compression function `code`
named `name`, its output. The compression function keeps `rcx`, from which
`work` is found after the call. -/
def lane (name : String) (code : Prog isa) (rest : List Instr) : Prog isa :=
  .seq (build .r12 oSt oBuf) (.seq (.block args) (.seq (.call name code)
    (.block ([.mov .r8 (.reg .rcx), .alu .sub .r8 (.imm (BitVec.ofNat 32 oScr))] ++ (out .r12 oSt ++ rest)))))

/-- The next lane, setting ZF after the last. -/
def next : List Instr := [.alu .add .r12 (.reg .r13), .alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 4)]

/-- `thash4` with the compression function `code` named `name`. -/
def thash4 (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (.loop (lane name code next) .ne) (.block epi))

/-! ## Two lanes at a time -/

/-- `rdi ← work + ST`, `rsi ← work + BUF`, `rdx ← nb`: the arguments of a
compression function of two messages (`compress2(states, blocks, n)`), whose
hash values are at `ST` and `ST + 32` and whose blocks at `BUF` and
`BUF + 640`. -/
def args2 : List Instr :=
  [.mov .rdi (.reg .r8), .alu .add .rdi (.imm (BitVec.ofNat 32 oSt)), .mov .rsi (.reg .r8), .mov .rdx (.reg .r15)]

/-- The lanes in `r12` and, after it, `r9`: their blocks, a call of the
compression function `code` named `name`, which keeps `r8` and `r9`, their
outputs; then the next two, setting ZF after the last. -/
def pair (name : String) (code : Prog isa) : Prog isa :=
  .seq (build .r12 oSt oBuf) (.seq (.block [.mov .r9 (.reg .r12), .alu .add .r9 (.reg .r13)])
    (.seq (build .r9 (oSt + 32) (oBuf + 640)) (.seq (.block args2) (.seq (.call name code)
      (.block (out .r12 oSt ++ (out .r9 (oSt + 32) ++
        [.mov .r12 (.reg .r9), .alu .add .r12 (.reg .r13), .alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 2)])))))))

/-- `thash4` with the compression function `code` of two messages named `name`. -/
def thash4x2 (name : String) (code : Prog isa) : Prog isa :=
  .seq (.block pro) (.seq (.loop (pair name code) .ne) (.block epi))

/-- `thash1`, with `thash4`'s arguments and working space, does what it does
for lane 0 and leaves the others as they are. -/
def thash1 (name : String) (code : Prog isa) : Prog isa := .seq (.block pro) (lane name code epi)

end VG.Impl.SlhDsa.X86_64.Thash4Sha2
