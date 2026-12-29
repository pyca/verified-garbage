module

public import VerifiedGarbage.Impl.Sha256.X86_64.ShaNi

/-!
# SLH-DSA on x86-64: two SHA-256 messages at once with the SHA extensions

`compress2(states = rdi, blocks = rsi, n = rdx)` updates the two hash values
at `rdi` and `rdi + 32` with the `n > 0` consecutive blocks at `rsi` and at
`rsi + 640`. A round of the SHA extensions waits for the one before it, so one
message leaves most of the processor's units idle; two messages, which do not
depend on each other, fill them. It alternates between the messages every four
rounds, which is as close as out-of-order execution needs, and lets both use
`xmm0`, the implicit operand of `sha256rnds2`, and `xmm7`.

The rounds are those of `Impl/Sha256/X86_64/ShaNi.lean`, with its table of
constants, for a message (`Msg`) in registers of its own: rounds 0 to 15 with
the block's words, then a loop of three times 16 with the message schedule.
`rcx` is the offset of the 16 rounds' constants from the table's address in
`rax`. Each block starts from the hash values in memory and adds to them there,
so that no register has to hold them during the rounds.

Every address and branch depends only on the pointers and `n`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Compress2

open VG.X86_64
open VG.Impl.Sha256.X86_64.ShaNi (at_ kName kTable)

/-- The registers and the offsets of one of the two messages: `ABEF` and `CDGH`
in `s1` and `s2`, `W₄ᵢ … W₄ᵢ₊₃` in `m i`, the hash value at `rdi + st`, the
blocks at `rsi + buf`. -/
structure Msg where
  s1 : XReg
  s2 : XReg
  m : Nat → XReg
  st : Nat
  buf : Nat

def fst : Msg := ⟨.xmm1, .xmm2, fun i => [.xmm3, .xmm4, .xmm5, .xmm6].getD (i % 4) .xmm3, 0, 0⟩
def snd : Msg := ⟨.xmm9, .xmm10, fun i => [.xmm11, .xmm12, .xmm13, .xmm14].getD (i % 4) .xmm11, 32, 640⟩

variable (u : Msg)

/-- `W₄ᵢ … W₄ᵢ₊₃` from the block, for `i < 4`. -/
def words (i : Nat) : List Instr := [.movdquLoad (u.m i) (at_ .rsi (u.buf + 16 * i)), .xop (.bin .pshufb (u.m i) .xmm8)]

/-- The next four words from the last sixteen, whose oldest four are in `m i`. -/
def sched (i : Nat) : List Instr :=
  [.xop (.bin .sha256msg1 (u.m i) (u.m (i + 1))), .xop (.bin .movdqa .xmm7 (u.m (i + 3))),
    .xop (.palignr .xmm7 (u.m (i + 2)) 4), .xop (.bin .paddd (u.m i) .xmm7), .xop (.bin .sha256msg2 (u.m i) (u.m (i + 3)))]

/-- The `i`-th four of these 16 rounds. -/
def rounds4 (i : Nat) : List Instr :=
  [.movdquTbl .xmm0 { base := .rax, index := some .rcx, scale := 1, disp := ((16 * i : Nat) : Int) } kName kTable,
    .xop (.bin .paddd .xmm0 (u.m i)), .xop (.sha256rnds2 u.s2 u.s1), .xop (.pshufd .xmm0 .xmm0 0x0e),
    .xop (.sha256rnds2 u.s1 u.s2)]

/-- 16 rounds of both messages, with the words that `w` computes. -/
def rounds16 (w : Msg → Nat → List Instr) : List Instr :=
  (List.range 4).flatMap fun i => (w fst i ++ rounds4 fst i) ++ (w snd i ++ rounds4 snd i)

/-- The hash value as `ABEF` and `CDGH`. -/
def load : List Instr :=
  [.movdquLoad u.s1 (at_ .rdi u.st), .movdquLoad u.s2 (at_ .rdi (u.st + 16)),
    .xop (.pshufd u.s1 u.s1 0xb1), .xop (.pshufd u.s2 u.s2 0xb1), .xop (.bin .movdqa .xmm7 u.s2),
    .xop (.bin .punpcklqdq .xmm7 u.s1), .xop (.bin .punpckhqdq u.s2 u.s1), .xop (.bin .movdqa u.s1 .xmm7)]

/-- `ABEF` and `CDGH` added to the hash value. -/
def add : List Instr :=
  [.xop (.bin .movdqa .xmm7 u.s1), .xop (.bin .punpckhqdq .xmm7 u.s2), .xop (.bin .punpcklqdq u.s1 u.s2),
    .xop (.pshufd .xmm7 .xmm7 0xb1), .xop (.pshufd u.s1 u.s1 0xb1),
    .movdquLoad .xmm0 (at_ .rdi u.st), .xop (.bin .paddd .xmm7 .xmm0),
    .movdquLoad .xmm0 (at_ .rdi (u.st + 16)), .xop (.bin .paddd u.s1 .xmm0),
    .movdquStore (at_ .rdi u.st) .xmm7, .movdquStore (at_ .rdi (u.st + 16)) u.s1]

/-- Rounds 16 to 63, 16 at a time. -/
def later : Prog isa :=
  .loop (.block (rounds16 sched ++ [.alu .add .rcx (.imm 64), .alu .cmp .rcx (.imm 256)])) .ne

/-- A block of each message, setting ZF after the last. -/
def body : Prog isa :=
  .seq (.block ((load fst ++ load snd) ++ ([.mov32 .rcx (.imm 0)] ++ (rounds16 words ++ [.mov32 .rcx (.imm 64)]))))
    (.seq later (.block ((add fst ++ add snd) ++ [.alu .add .rsi (.imm 64), .alu .sub .rdx (.imm 1)])))

def compress2 : Prog isa :=
  .seq (.block [.leaSym .rax kName, .movdquTbl .xmm8 (at_ .rax 256) kName kTable]) (.loop body .ne)

/-- Its name. -/
def name : String := "vg_slhdsa_sha2_compress2_shani"

end VG.Impl.SlhDsa.X86_64.Compress2
