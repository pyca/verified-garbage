module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Wots

/-!
# SLH-DSA (SHAKE) on x86-64: the WOTS⁺ chains eight at a time

`wotsLeaves8` computes what `Wots.wotsLeaves4` does, but for its chains: it
advances those of two chain indices, for the four key pairs, at once, one in
each of the eight Keccak states that AVX-512's `permute8R` permutes. A step
of a chain is one permutation, since `PK.seed ‖ ADRS ‖ M` and its padding fit
in SHAKE256's rate.

The states of chain index `i + h` (half `h`) are the 800 bytes at `800 h` of
`scratch`, interleaved as `X4.lean`'s: row `r`, 32 bytes, is lane `r` of the
states of the four key pairs. For each pair of chain indices (`group`),
`prep` writes the row of the key pair addresses (`oKp`), and `SK.seed` to the
rows of the values, the first `n / 8` of each half. `step` runs 16 times: with
the type `WOTS_PRF`, which gives the private key values, and then with
`WOTS_HASH` and the hash addresses 0 to 14. Each time it lays out the states
around the values (`fill`), permutes them, which leaves the new values in the
first rows, and captures those of the half whose digit is the number of steps
done, under a mask, in the messages of the lanes `A` (`cap`). Then `out` takes
the chains one at a time: it puts the captured values in the lanes `A`, for
`Wots.capture` to select the signature's, and then the ends, for `Wots.toB`.
`len` is odd: in the last group the second half computes values that nothing
reads.

Registers: as `Wots.lean`'s, and `r9` = the type and `r10` = the hash address,
as they are in the address's words; `r14` counts the steps. In `out`, `r8` =
the half's states, and `r10` = the chain index after the group.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.WotsShake

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb vbl permute8C)

variable (L : Layout)

/-- The number of words of a value. -/
def nw : Nat := L.n / 8

/-- Row `r` of half `h`. -/
def oRow (h r : Nat) : Nat := 800 * h + 32 * r

/-- The row of the key pair addresses, as the address's third word without its type. -/
def oKp : Nat := 2368

/-- The row of word `w` of the captured values of half `h`: two rows in the
message of each lane `A`. -/
def oCap (h w : Nat) : Nat := Layout.laneA ((nw L * h + w) / 2) + L.msgOff + 32 * ((nw L * h + w) % 2)

def ld (d : XReg) (o : Nat) : Instr := .vmovdquLoad .l256 d (at_ .rbx o)
def sto (o : Nat) (x : XReg) : Instr := .vmovdquStore .l256 (at_ .rbx o) x

/-- `x` to row `r` of both halves. -/
def both (r : Nat) (x : XReg) : List Instr := [sto (oRow 0 r) x, sto (oRow 1 r) x]

/-- `r` in every lane of `d`. -/
def splat (d : XReg) (r : Reg) : List Instr := [.vop (.vmovq d r), .vop (.vpbroadcastq .l256 d d)]

/-! ## A step of the chains -/

/-- The word at `o` in every lane of row `r` of both halves. -/
def share (o r : Nat) : List Instr := .vpbroadcastqLoad .xmm0 (at_ .rbx o) :: both r .xmm0

/-- The states of `PK.seed ‖ ADRS ‖ value`, padded, around the values in the
first rows, which it moves first. -/
def fill : List Instr :=
  ((List.range 2).flatMap fun h => (List.range (nw L)).flatMap fun w =>
    [ld .xmm0 (oRow h w), sto (oRow h (nw L + 4 + w)) .xmm0]) ++
  ((List.range (nw L + 2)).flatMap fun w => share (Layout.laneA 0 + 8 * w) w) ++
  splat .xmm0 .r9 ++ [vbl .vpxor .xmm0 .xmm0 .rbx (oKp / 32)] ++ both (nw L + 2) .xmm0 ++
  ((List.range 2).flatMap fun h =>
    [.mov .rax (.reg .r13), .alu .add .rax (.imm (BitVec.ofNat 32 h)), .shift .shl .rax 24, .alu .or .rax (.reg .r10)] ++
      splat .xmm0 .rax ++ [sto (oRow h (nw L + 3)) .xmm0]) ++
  [.mov32 .rax (.imm 0x1f)] ++ splat .xmm0 .rax ++ both (2 * nw L + 4) .xmm0 ++
  [vb .vpxor .xmm0 .xmm0 .xmm0] ++
  ((List.range (11 - 2 * nw L)).flatMap fun k => both (2 * nw L + 5 + k) .xmm0) ++
  ((List.range 8).flatMap fun k => both (17 + k) .xmm0) ++
  [.movImm64 .rax 0x8000000000000000] ++ splat .xmm0 .rax ++ both 16 .xmm0

/-- `[rbx + r13 + oDigits + h]`: digit `i + h`. -/
def digitOp (h : Nat) : MemOp := { base := .rbx, index := some .r13, scale := 1, disp := ((Layout.oDigits + h : Nat) : Int) }

/-- The values of half `h` to its captured values, if its digit is the number
of steps done: `-((digit ⊕ steps) - 1) ≫ 63)` is the mask. -/
def capture (h : Nat) : List Instr :=
  [.movzx8 .rax (digitOp h), .alu .xor .rax (.reg .r14), .alu .sub .rax (.imm 1), .shift .shr .rax 63,
    .mov32 .rcx (.imm 0), .alu .sub .rcx (.reg .rax)] ++ splat .xmm1 .rcx ++
  (List.range (nw L)).flatMap fun w =>
    [ld .xmm0 (oRow h w), ld .xmm2 (oCap L h w), vb .vpxor .xmm0 .xmm0 .xmm2, vb .vpand .xmm0 .xmm0 .xmm1,
      vb .vpxor .xmm2 .xmm2 .xmm0, sto (oCap L h w) .xmm2]

/-- The type `WOTS_HASH`, the hash address `r14` for the next step, and
`r14 + 1`, setting ZF after the 16th step. -/
def next : List Instr :=
  [.mov32 .r9 (.imm 0), .mov .r10 (.reg .r14), .shift .shl .r10 56, .alu .add .r14 (.imm 1), .alu .cmp .r14 (.imm 16)]

/-- The arguments of `permute8R`: the halves. -/
def permArgs : List Instr := [.mov .rdi (.reg .rbx), .mov .rsi (.reg .rbx), .alu .add .rsi (.imm 800)]

def step : Prog isa :=
  .seq (.block (fill L ++ permArgs)) (.seq permute8C (.block (capture L 0 ++ capture L 1 ++ next)))

/-! ## A pair of chain indices -/

/-- The key pair address `kp + k`, of lane `k`. -/
def prepKp (k : Nat) : List Instr :=
  [.mov .rax (.reg .r12), .alu .add .rax (.imm (BitVec.ofNat 32 k)), .bswap .rax, .store (at_ .rbx (oKp + 8 * k)) .rax]

/-- What the first step reads: the key pair addresses, `SK.seed` as every
value, the type `WOTS_PRF` and the hash address 0; and no steps done. -/
def prep : List Instr :=
  (List.range 4).flatMap prepKp ++ ((List.range (nw L)).flatMap fun w => share (Layout.oSkSeed + 8 * w) w) ++
    [.mov32 .r9 (.imm 0x5000000), .mov32 .r10 (.imm 0), .mov32 .r14 (.imm 0)]

/-- The captured values to rows 8 on of their halves, and `r10 ← min(i + 2, len)`. -/
def bound : List Instr :=
  ((List.range 2).flatMap fun h => (List.range (nw L)).flatMap fun w =>
    [ld .xmm0 (oCap L h w), sto (oRow h (8 + w)) .xmm0]) ++
  [.mov .r8 (.reg .rbx), .mov .r10 (.reg .r13), .alu .add .r10 (.imm 2), .mov32 .rax (.imm (BitVec.ofNat 32 L.len)),
    .alu .cmp .r10 (.reg .rax), .cmov .a .r10 (.reg .rax)]

/-- The four lanes' values in the rows from `r` of the half at `r8`, to the
messages of the lanes `A`. -/
def toA (r : Nat) : List Instr :=
  (List.range 4).flatMap fun k => (List.range (nw L)).flatMap fun w =>
    [.mov .rax (.mem (at_ .r8 (32 * (r + w) + 8 * k))), .store (at_ .rbx (Layout.laneA k + L.msgOff + 8 * w)) .rax]

/-- Chain `i` of the four key pairs: the signature's value, the ends to the
lanes `B`, and `i + 1`, setting ZF after the group. -/
def out : List Instr :=
  [.movzx8 .r14 Wots.digitOp] ++ toA L 8 ++ Wots.capture L ++ toA L 0 ++ Wots.toB L ++
    [.alu .add .r8 (.imm 800), .alu .add .r13 (.imm 1), .alu .cmp .r13 (.reg .r10)]

/-- Two chain indices, setting ZF after the last. The code after it may use
legacy SSE instructions, which are slow while the vector registers' upper
halves hold something. -/
def group : Prog isa :=
  .seq (.block (prep L))
    (.seq (.loop (step L) .ne)
      (.seq (.block (bound L))
        (.seq (.loop (.block (out L)) .ne) (.block [.vop .vzeroupper, .alu .cmp .r13 (.imm (BitVec.ofNat 32 L.len))]))))

/-- `wotsLeaves4`, calling the `thash4` named `t4name`, whose code is `t4`,
for the public keys. -/
def wotsLeaves8 (t4name : String) (t4 : Prog isa) : Prog isa :=
  .seq (.block (Wots.pro ++ Wots.setup L))
    (.seq (.loop (group L) .ne)
      (.seq (Wots.leaves L t4name t4) (.block (restoreRegs 0))))

end VG.Impl.SlhDsa.X86_64.WotsShake
