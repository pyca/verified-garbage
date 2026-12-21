module

public import VerifiedGarbage.Spec.Sha512
public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# SHA-512 compression function: the pieces of the x86-64 implementation with AVX2 and BMI

What `Impl.Sha512.X86_64.Avx2Rolled` is made of. The technique is that of
OpenSSL's AVX2+BMI2 SHA-512 (`sha512-x86_64.pl`, by Andy Polyakov): two blocks
at a time, their message schedules computed together in the two 128-bit lanes
of the `ymm` registers, and the rounds in general-purpose registers.

* The message schedule of the two blocks is kept two words to a register,
  `W₂ᵢ` and `W₂ᵢ₊₁` of a block in a lane of `msg i` (`ymm0 … ymm7`), with
  `ymm8 … ymm11` as temporaries; `ymm12` holds the `pshufb` mask that makes
  the words big-endian. AVX2 has no rotation, so `σ₀` and `σ₁` rotate by a
  shift each way.
* The working variables `a … h` are renamed by the unrolled rounds as in
  `Impl.Sha512.X86_64` (`var`), and as there one of their registers is `rdi`,
  which holds the hash value's address between blocks, so that `rbp`, the
  caller's frame pointer, is left alone. `b ⊕ c`, which `Maj(a, b, c)` needs,
  is the previous round's `a ⊕ b`, kept in `carry t`.
-/

@[expose] public section

namespace VG.Impl.Sha512.X86_64.Avx2

open VG.X86_64

def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }

/-! ## Working variables -/

/-- The registers holding the working variables. `rdi` is the last, so that
`loadState` reads the hash value through it. -/
def work : List Reg := [.rax, .rbx, .r12, .r8, .r9, .r10, .r11, .rdi]

/-- The register holding working variable `k` (`a = 0, …, h = 7`) at the start of round `t`. -/
def var (t k : Nat) : Reg := work.getD ((k + 8 - t % 8) % 8) .rax

/-- The register holding `b ⊕ c` at the start of round `t`; round `t` leaves
the next one's in `carry (t + 1)`. -/
def carry (t : Nat) : Reg := if t % 2 = 0 then .r13 else .r14

/-- The other temporary, and the hash value's address after the rounds. -/
def T : Reg := .r15

/-- Set up `carry 0 = b ⊕ c` for the rounds. -/
def initCarry : List Instr := [.mov (carry 0) (.reg (var 0 1)), .alu .xor (carry 0) (.reg (var 0 2))]

/-! ## Message schedule -/

/-- The register holding `W₂ᵢ` and `W₂ᵢ₊₁` of both blocks. -/
def msg (i : Nat) : XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7].getD (i % 8) .xmm0

def t0 : XReg := .xmm8
def t1 : XReg := .xmm9
def t2 : XReg := .xmm10
def t3 : XReg := .xmm11
/-- `pshufb` mask: big-endian words. -/
def mBswap : XReg := .xmm12
def tmp : XReg := .xmm13

def vb (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l256 d a b)
def vs (op : XShiftOp) (d a : XReg) (n : BitVec 8) : Instr := .vop (.vshift op .l256 d a n)

/-- `W₂ᵢ` and `W₂ᵢ₊₁` of both blocks into `msg i` (for `i ≥ 8`), from the
previous sixteen words (whose register `msg i` held the oldest two), and
stored. -/
def schedule (i : Nat) : List Instr :=
  let x0 := msg i; let x1 := msg (i + 1); let x4 := msg (i + 4); let x5 := msg (i + 5)
  let x7 := msg (i + 7)
  [ .vop (.vpalignr .l256 t0 x1 x0 8),      -- W₂ᵢ₋₁₅, W₂ᵢ₋₁₄
    .vop (.vpalignr .l256 t1 x5 x4 8),      -- W₂ᵢ₋₇, W₂ᵢ₋₆
    vb .vpaddq x0 x0 t1,                    -- W₂ᵢ₋₁₆ + W₂ᵢ₋₇, …
    -- σ₀(W₂ᵢ₋₁₅, W₂ᵢ₋₁₄): ror 1, ror 8, shr 7
    vs .psrlq t2 t0 1,
    vs .psllq t3 t0 63,
    vb .vpxor t2 t2 t3,
    vs .psrlq t3 t0 8,
    vb .vpxor t2 t2 t3,
    vs .psllq t3 t0 56,
    vb .vpxor t2 t2 t3,
    vs .psrlq t3 t0 7,
    vb .vpxor t2 t2 t3,
    vb .vpaddq x0 x0 t2,
    -- σ₁(W₂ᵢ₋₂, W₂ᵢ₋₁): ror 19, ror 61, shr 6
    vs .psrlq t2 x7 19,
    vs .psllq t3 x7 45,
    vb .vpxor t2 t2 t3,
    vs .psrlq t3 x7 61,
    vb .vpxor t2 t2 t3,
    vs .psllq t3 x7 3,
    vb .vpxor t2 t2 t3,
    vs .psrlq t3 x7 6,
    vb .vpxor t2 t2 t3,
    vb .vpaddq x0 x0 t2,                    -- W₂ᵢ, W₂ᵢ₊₁
    .vmovdquStore .l256 (at_ .rcx (32 * i)) x0]

/-! ## The blocks -/

/-- The 128-bit constant `c` into both lanes of `x`, through `rax` and `tmp`. -/
def const (x : XReg) (c : BitVec 128) : List Instr :=
  [.movImm64 .rax (c.extractLsb' 0 64), .vop (.vmovq x .rax),
   .movImm64 .rax (c.extractLsb' 64 64), .vop (.vmovq tmp .rax),
   .vop (.vbin .vpunpcklqdq .l128 x x tmp), .vop (.vinserti128 x x x 1)]

def bswapMask : BitVec 128 := 0x08090a0b0c0d0e0f0001020304050607#128

/-- Load the hash value at `rdi` into the variables of round 0. -/
def loadState : List Instr := (List.range 8).map fun k => .mov (var 0 k) (.mem (at_ .rdi (8 * k)))

/-- Add the variables into the hash value, whose address is in `T` (`80 % 8 = 0`, so after 80 rounds
they are in the registers of round 0), and leave the sum in them too. -/
def addState : List Instr :=
  (List.range 8).map (fun k => .alu .add (var 0 k) (.mem (at_ T (8 * k)))) ++
  (List.range 8).map (fun k => .store (at_ T (8 * k)) (var 0 k))

end VG.Impl.Sha512.X86_64.Avx2
