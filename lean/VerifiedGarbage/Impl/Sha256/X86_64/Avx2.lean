module

public import VerifiedGarbage.Spec.Sha256
public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.Weave

/-!
# SHA-256 compression function: x86-64 implementation with AVX2 and BMI

`vg_sha256_compress_avx2(state = rdi, blocks = rsi, n = rdx, scratch = rcx)`,
with the contract of `vg_sha256_compress`, for CPUs with AVX, AVX2, BMI1 and
BMI2 (and without the SHA extensions, which `vg_sha256_compress_shani`
uses). This is the technique of OpenSSL's AVX2+BMI2 SHA-256
(`sha512-x86_64.pl`, by Andy Polyakov): two blocks at a time, their message
schedules computed together in the two 128-bit lanes of the `ymm`
registers, and the rounds in general-purpose registers.

* The message schedule of the two blocks is kept four words to a register,
  `W₄ᵢ … W₄ᵢ₊₃` of the second block in lane 0 and of the first in lane 1 of
  `msg i` (`ymm0 … ymm3`). Words `4i+16 … 4i+19` are computed during rounds
  `4i … 4i+3` of the first block (woven into them, `Impl.Weave.weave`), with
  `ymm4 … ymm7` as temporaries, and the `pshufb` masks in `ymm8` (`σ₁` into
  words 0 and 1), `ymm9` (into words 2 and 3) and `ymm10` (big-endian words).
* `K₄ᵢ + W₄ᵢ …` of both, with the constants from a table that has each four of
  them twice (`Ks`), are stored as soon as the words are known: the second
  block's to `scratch[16i..16i+16)`, where they stay for its own rounds, and the
  first block's to one of the four places from `scratch[320..384)`, which its
  rounds have read by the time it is written again. The rounds read them twelve
  rounds later. Storing them just before instead makes the function 15 to 25%
  slower on AMD's Zen 4 and Zen 5, which wait for the store.
* The working variables `a … h` are renamed by the rounds as in
  `vg_sha256_compress` (`var`), back to the registers they started in after
  eight: the first block's rounds are a loop of four iterations of sixteen,
  and the second's one of eight iterations of eight. The last iteration of the
  first computes and stores words that nothing reads, from the end of the
  table, where the constants are zeros. `Σ₀` and `Σ₁` are three
  `rorx`, `Ch(e, f, g)` is `(¬e ∧ g) + (e ∧ f)`, and `Maj(a, b, c)` is
  `((a ⊕ b) ∧ (b ⊕ c)) ⊕ b`, where `b ⊕ c` is the previous round's `a ⊕ b`,
  kept in `carry t`.
* `rsi` is the loops' index, four bytes a round; the blocks' address is kept
  in `scratch[504..512)` meanwhile. The first block takes it modulo 256 (`and`),
  which changes nothing but tells the residue analysis (`X86_64.RTaint`)
  where the stores through it may write.
* If only one block is left, it is loaded into both lanes and only the
  first block's rounds run.
* `rbx, r12–r15` are saved in `scratch[512..520)` and `scratch[528..560)`,
  and restored on exit; `rbp`, the frame pointer, and `rdi` are never written.
  The count of blocks left is in `rdx` between iterations and in
  `scratch[520..528)`, as a working variable has `rdx`. `vzeroupper` before returning avoids the penalty of dirty upper
  halves in the caller's SSE code.
* `rdi, rsi, rdx, rcx` (the pointers and the block count) are public; no
  address and no branch depends on anything else.
-/

@[expose] public section

namespace VG.Impl.Sha256.X86_64.Avx2

open VG.X86_64
open VG.Spec.Sha256 (K)

def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }

/-! ## Rounds -/

/-- The registers holding the working variables. -/
def work : List Reg := [.rax, .rbx, .rdx, .r8, .r9, .r10, .r11, .r12]

/-- The register holding working variable `k` (`a = 0, …, h = 7`) at the start of round `t`. -/
def var (t k : Nat) : Reg := work.getD ((k + 8 - t % 8) % 8) .rax

/-- The register holding `b ⊕ c` at the start of round `t`; round `t` leaves
the next one's in `carry (t + 1)`. -/
def carry (t : Nat) : Reg := if t % 2 = 0 then .r13 else .r14

/-- The other temporary. -/
def T : Reg := .r15

/-- `[b + rsi + d]`. -/
def idx (b : Reg) (d : Nat) : MemOp := { base := b, index := some .rsi, scale := 1, disp := (d : Int) }

/-- Where round `t` of an iteration of the first block (`t < 16`) reads `Kₜ + Wₜ`. -/
def wSlot0 (t : Nat) : MemOp := at_ .rcx (320 + 16 * (t / 4) + 4 * (t % 4))

/-- Where round `t` of an iteration of the second block (`t < 8`) reads `Kₜ + Wₜ`. -/
def wSlot1 (t : Nat) : MemOp := idx .rcx (4 * t)

/-- Round `t`, with `Kₜ + Wₜ` at `w`. `T₁ = h + Kₜ + Wₜ + Ch(e, f, g) + Σ₁(e)` is summed
in `h` in that order, so that only the last three additions wait for `e`
(the round's longest dependency chain, through `e' = d + T₁`, is five
operations), then `T₂ = Σ₀(a) + Maj(a, b, c)` is added to it. -/
def round (w : MemOp) (t : Nat) : List Instr :=
  let a := var t 0; let b := var t 1; let d := var t 3
  let e := var t 4; let f := var t 5; let g := var t 6; let h := var t 7
  let x := carry t; let y := carry (t + 1)
  [ -- h := h + (Kₜ + Wₜ), independent of this round's other inputs
    .alu32 .add h (.mem w),
    -- h := h + Ch(e, f, g), as (¬e ∧ g) + (e ∧ f)
    .andn32 T e g, .alu32 .add h (.reg T),
    .mov32 y (.reg e), .alu32 .and y (.reg f), .alu32 .add h (.reg y),
    -- h := h + Σ₁(e), which is T₁
    .rorx32 y e 6, .rorx32 T e 11, .alu32 .xor y (.reg T), .rorx32 T e 25, .alu32 .xor y (.reg T),
    .alu32 .add h (.reg y),
    -- e' := d + T₁
    .alu32 .add d (.reg h),
    -- h := h + Σ₀(a)
    .rorx32 y a 2, .rorx32 T a 13, .alu32 .xor y (.reg T), .rorx32 T a 22, .alu32 .xor y (.reg T),
    .alu32 .add h (.reg y),
    -- h := h + Maj(a, b, c), as ((a ⊕ b) ∧ (b ⊕ c)) ⊕ b, with b ⊕ c in x;
    -- a ⊕ b, in y, is the next round's b ⊕ c
    .mov32 y (.reg a), .alu32 .xor y (.reg b), .alu32 .and x (.reg y), .alu32 .xor x (.reg b),
    .alu32 .add h (.reg x)]

/-- Set up `carry 0 = b ⊕ c` for the rounds. -/
def initCarry : List Instr := [.mov32 (carry 0) (.reg (var 0 1)), .alu32 .xor (carry 0) (.reg (var 0 2))]

/-! ## Message schedule -/

/-- The register holding `W₄ᵢ … W₄ᵢ₊₃` of both blocks. -/
def msg (i : Nat) : XReg := [.xmm0, .xmm1, .xmm2, .xmm3].getD (i % 4) .xmm0

def t0 : XReg := .xmm4
def t1 : XReg := .xmm5
def t2 : XReg := .xmm6
def t3 : XReg := .xmm7
/-- `pshufb` mask: dwords 0 and 2 into dwords 0 and 1, zeros above. -/
def mBA : XReg := .xmm8
/-- `pshufb` mask: dwords 0 and 2 into dwords 2 and 3, zeros below. -/
def mDC : XReg := .xmm9
/-- `pshufb` mask: big-endian words. -/
def mBswap : XReg := .xmm10
def tmp : XReg := .xmm11

def vb (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l256 d a b)
def vs (op : XShiftOp) (d a : XReg) (n : BitVec 8) : Instr := .vop (.vshift op .l256 d a n)

/-- `W₄ᵢ … W₄ᵢ₊₃` of both blocks into `msg i` (for `i ≥ 4`), from the previous
sixteen words (whose register `msg i` held the oldest four). As
in OpenSSL: `σ₀` of four words at once, then `σ₁` of two at a time, from the
words doubled into quadwords (so that a quadword shift rotates them). -/
def schedule (i : Nat) : List Instr :=
  let x0 := msg i; let x1 := msg (i + 1); let x2 := msg (i + 2); let x3 := msg (i + 3)
  [ .vop (.vpalignr .l256 t0 x1 x0 4),      -- W₄ᵢ₋₁₅ … W₄ᵢ₋₁₂
    .vop (.vpalignr .l256 t3 x3 x2 4),      -- W₄ᵢ₋₇ … W₄ᵢ₋₄
    vs .psrld t2 t0 7,
    vb .vpaddd x0 x0 t3,                    -- W₄ᵢ₋₁₆ + W₄ᵢ₋₇ …
    vs .psrld t3 t0 3,
    vs .pslld t1 t0 14,
    vb .vpxor t0 t3 t2,
    .vop (.vpshufd .l256 t3 x3 0xfa),       -- W₄ᵢ₋₂, W₄ᵢ₋₂, W₄ᵢ₋₁, W₄ᵢ₋₁
    vs .psrld t2 t2 11,
    vb .vpxor t0 t0 t1,
    vs .pslld t1 t1 11,
    vb .vpxor t0 t0 t2,
    vs .psrld t2 t3 10,
    vb .vpxor t0 t0 t1,                     -- σ₀(W₄ᵢ₋₁₅ … W₄ᵢ₋₁₂)
    vs .psrlq t3 t3 17,
    vb .vpaddd x0 x0 t0,
    vb .vpxor t2 t2 t3,
    vs .psrlq t3 t3 2,
    vb .vpxor t2 t2 t3,
    vb .vpshufb t2 t2 mBA,                  -- σ₁(W₄ᵢ₋₂), σ₁(W₄ᵢ₋₁), 0, 0
    vb .vpaddd x0 x0 t2,                    -- W₄ᵢ, W₄ᵢ₊₁
    .vop (.vpshufd .l256 t3 x0 0x50),       -- W₄ᵢ, W₄ᵢ, W₄ᵢ₊₁, W₄ᵢ₊₁
    vs .psrld t2 t3 10,
    vs .psrlq t3 t3 17,
    vb .vpxor t2 t2 t3,
    vs .psrlq t3 t3 2,
    vb .vpxor t2 t2 t3,
    vb .vpshufb t2 t2 mDC,                  -- 0, 0, σ₁(W₄ᵢ), σ₁(W₄ᵢ₊₁)
    vb .vpaddd x0 x0 t2]                    -- W₄ᵢ₊₂, W₄ᵢ₊₃

/-- `W₄ᵢ … W₄ᵢ₊₃` (`i < 4`) of the blocks at `r15` and `rsi` into the lanes of `msg i`. -/
def load (i : Nat) : List Instr :=
  [.vmovdquLoad .l128 (msg i) (at_ T (16 * i)), .vmovdquLoad .l128 tmp (at_ .rsi (16 * i)),
   .vop (.vinserti128 (msg i) (msg i) tmp 1), vb .vpshufb (msg i) (msg i) mBswap]

/-- The name of the table of round constants. -/
def kSym : String := "VG_SHA256_K4X2"

/-- `Kₜ` and `Kₜ₊₁`. -/
def kq (t : Nat) : BitVec 64 := K (t + 1) ++ K t

/-- The round constants, `K₄ᵢ … K₄ᵢ₊₃` twice for each `i`, and zeros for the four
groups after the last. -/
def Ks : List (BitVec 64) :=
  (List.range 20).flatMap fun i => [kq (4 * i), kq (4 * i + 2), kq (4 * i), kq (4 * i + 2)]

/-- `Kₜ + Wₜ` of both blocks stored, for the four rounds of group `i` of an
iteration (or for `i ≥ 4`, of group `i - 4` of the next one). -/
def addK (i : Nat) : List Instr :=
  [.leaSym T kSym,
   .vmovdquTbl t0 { base := T, index := some .rsi, scale := 2, disp := ((32 * i : Nat) : Int) } kSym Ks,
   vb .vpaddd t0 t0 (msg i), .vmovdquStore .l128 (idx .rcx (16 * i)) t0,
   .vop (.vextracti128 t0 t0 1), .vmovdquStore .l128 (at_ .rcx (320 + 16 * (i % 4))) t0]

/-- Rounds `4i … 4i+3` of the first block. -/
def rounds4 (i : Nat) : List Instr :=
  round (wSlot0 (4 * i)) (4 * i) ++ round (wSlot0 (4 * i + 1)) (4 * i + 1) ++
    round (wSlot0 (4 * i + 2)) (4 * i + 2) ++ round (wSlot0 (4 * i + 3)) (4 * i + 3)

/-- Group `i` (`i < 4`) of an iteration of the first block: its rounds `4i … 4i+3`,
and words `4i+16 … 4i+19` meanwhile (which the last iteration does not need). -/
def group (i : Nat) : List Instr := VG.Impl.Weave.weave (schedule (i + 4)) (rounds4 i) ++ addK (i + 4)

/-- Groups `0 … n-1` of an iteration. -/
def groups : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (groups n) (.block (group n))

/-- Rounds `0 … n-1` of an iteration of the second block. -/
def rounds2 : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (rounds2 n) (.block (round (wSlot1 n) n))

/-- The next iteration: `a` bytes further, up to 256 (round 64). -/
def step (a : BitVec 32) : List Instr := [.alu .add .rsi (.imm a), .alu .cmp .rsi (.imm 256)]

/-! ## The blocks -/

/-- The 128-bit constant `c` into both lanes of `x`, through `rax` and `tmp`. -/
def const (x : XReg) (c : BitVec 128) : List Instr :=
  [.movImm64 .rax (c.extractLsb' 0 64), .vop (.vmovq x .rax),
   .movImm64 .rax (c.extractLsb' 64 64), .vop (.vmovq tmp .rax),
   .vop (.vbin .vpunpcklqdq .l128 x x tmp), .vop (.vinserti128 x x x 1)]

def bswapMask : BitVec 128 := 0x0c0d0e0f08090a0b0405060700010203#128
def maskBA : BitVec 128 := 0xffffffffffffffff0b0a090803020100#128
def maskDC : BitVec 128 := 0x0b0a090803020100ffffffffffffffff#128

/-- The callee-saved registers we use, and where they are saved. -/
def saved : List (Reg × Nat) :=
  [(.rbx, 512), (.r12, 528), (.r13, 536), (.r14, 544), (.r15, 552)]

/-- Where the number of blocks left is kept. -/
def left : MemOp := at_ .rcx 520

def save : List Instr := saved.map fun (r, d) => .store (at_ .rcx d) r
def restore : List Instr := saved.map fun (r, d) => .mov r (.mem (at_ .rcx d))

/-- Load the hash value into the variables of round 0. -/
def loadState : List Instr := (List.range 8).map fun k => .mov32 (var 0 k) (.mem (at_ .rdi (4 * k)))

/-- Add the variables into the hash value (`64 % 8 = 0`, so after 64 rounds
they are in the registers of round 0), and leave the sum in them too. -/
def addState : List Instr :=
  (List.range 8).map (fun k => .alu32 .add (var 0 k) (.mem (at_ .rdi (4 * k)))) ++
  (List.range 8).map (fun k => .store32 (at_ .rdi (4 * k)) (var 0 k))

/-- Where the blocks' address is kept while `rsi` is the loops' index. -/
def spill : MemOp := at_ .rcx 504

/-- Keep `rsi`, and make it the index of the first iteration. -/
def enter : List Instr := [.store spill .rsi, .alu32 .xor .rsi (.reg .rsi)]

/-- Advance `a` bytes and take `b` blocks off the count, into `rdx` (setting ZF
when it hits 0). -/
def advance (a b : BitVec 32) : List Instr :=
  [.alu .add .rsi (.imm a), .mov .rdx (.mem left), .alu .sub .rdx (.imm b), .store left .rdx]

/-- The first block of an iteration, up to the test of whether there is a
second. That is at `rsi + 64` if there is one (the count is at least 2), and
otherwise the first is loaded twice; `r15` points at it while the words are
loaded. -/
def first : Prog isa :=
  .seq (.block [.mov T (.reg .rsi), .alu .cmp .rdx (.imm 1)])
  (.seq (.ite .e (.block []) (.block [.alu .add T (.imm 64)]))
  (.seq (.block (load 0 ++ load 1 ++ load 2 ++ load 3 ++ loadState ++ initCarry ++ enter ++
    (.alu .and .rsi (.imm 192) :: addK 0 ++ addK 1 ++ addK 2 ++ addK 3)))
  (.seq (.loop (.seq (.block [.alu .and .rsi (.imm 192)]) (.seq (groups 4) (.block (step 64)))) .ne)
  (.block (addState ++ ([.mov .rsi (.mem spill), .mov T (.mem left), .alu .cmp T (.imm 1)] : List Instr))))))

/-- The second block of an iteration, from its words kept in the scratch space. -/
def second : Prog isa :=
  .seq (.block (initCarry ++ enter))
  (.seq (.loop (.seq (rounds2 8) (.block (step 32))) .ne)
    (.block (addState ++ (.mov .rsi (.mem spill) :: advance 128 2))))

/-- One iteration: two blocks, or the last one. -/
def body : Prog isa := .seq first (.ite .e (.block (advance 64 1)) second)

def compress : Prog isa :=
  .seq (.block (save ++ const mBswap bswapMask ++ const mBA maskBA ++ const mDC maskDC ++
      ([.store left .rdx, .alu .test .rdx (.reg .rdx)] : List Instr)))
    (.seq (.ite .e (.block []) (.loop body .ne)) (.block (restore ++ ([.vop .vzeroupper] : List Instr))))

end VG.Impl.Sha256.X86_64.Avx2
