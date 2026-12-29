module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsSha2
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Verify

/-!
# SLH-DSA (SHA2) on x86-64: a signature's chains in vector registers

`Vec.vchains` computes what `Verify.wotsChains` does, the ends of the chains
of a WOTS⁺ signature, for `n = 16` and SHA2's tweakable hash functions, but
`W = 4·V.G` at a time, one in each lane, a step with the block of SHA-256 that
signing's chains use (`Vec.hash`, whose rows this lays out).

The chains are in the order of their digits (`Verify.permTable`), so that
those of a group have digits close together. A group (`vgroup`) takes the
next `W` places of the table, the last place again in the lanes past it
(`vprepLane`), and runs the steps from the least of its digits to 14: after
each, a lane whose digit is above the step gets its signature value back
(`restore`), so its chain starts at its own digit. `voutLane` puts the ends
in lane 0 of `B`, each at its chain.

Rows as signing's, but 16 to 19 hold the signature's values, and row 22 the
negated digits.

Registers: `rbx` = `scratch`, `r12` = the key pair, `r13` = the signature,
`r8` = the rows, `r9` = the table of SHA-256's constants, `r11` = the first
place of the group, `rsi` = the step (in `vprepLane`, the least digit so far),
`r10` = the lane; `rax`, `rcx` and `rdx` are temporaries.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.WotsSha2

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

variable (V : Vec)

/-- The lanes whose digit is above the step done get the signature's values
back: `(step − digit) ≫ 31`, arithmetic, is the mask. -/
def Vec.restore : List Instr :=
  [V.load .xmm9 (V.row 22), V.bcst .xmm8 (V.shared uStep), V.add .xmm9 .xmm9 .xmm8, V.sar .xmm9 .xmm9 31] ++
  (List.range 4).flatMap fun k =>
    [V.load .xmm8 (V.row (16 + k)), V.xor .xmm8 .xmm8 (var 0 k), V.and .xmm8 .xmm8 .xmm9,
      V.xor (var 0 k) (var 0 k) .xmm8, V.store (V.row k) (var 0 k)]

/-- The hash address `rsi` for the next step, setting ZF if it is 15 and CF
if it is less. -/
def Vec.setStep : List Instr :=
  [.store32 (V.shared uStep) .rsi, .mov .rax (.reg .rsi), .shift .shl .rax 16, .store32 (V.shared uHash) .rax,
    .alu .cmp .rsi (.imm 15)]

/-- Step `rsi` of a group. -/
def Vec.vstep : Prog isa :=
  .seq (.call V.hname V.hash) (.block (V.restore ++ ([.alu .add .rsi (.imm 1)] ++ V.setStep)))

/-- The rows at the first multiple of 64 bytes, and the words that every lane
shares: the layer and tree addresses of lane `A`, compressed; the type
`WOTS_HASH` (0); the padding and length. -/
def Vec.vpro : List Instr :=
  let a := Layout.laneA 0 + 16
  [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm 63), .alu .and .r8 (.imm (BitVec.ofInt 32 (-64))),
    .mov .rax (.mem (at_ .rbx (a + 8))), .bswap .rax, .movzx8 .rcx (at_ .rbx (a + 3)), .shift .shl .rcx 24,
    .mov .rdx (.reg .rax), .shift .shr .rdx 40, .alu .or .rcx (.reg .rdx), .store32 (V.shared uW0) .rcx,
    .mov .rdx (.reg .rax), .shift .shr .rdx 8, .store32 (V.shared uW1) .rdx,
    .shift .shl .rax 24, .store32 (V.shared uW2) .rax,
    .mov32 .rax (.imm 0x8000), .store32 (V.shared uPad) .rax, .mov32 .rax (.imm 816), .store32 (V.shared uLen) .rax,
    .mov32 .r11 (.imm 0)]

/-- `[rbx + rax + oPerm]`: the chain at place `rax`. -/
def permOp : MemOp := { base := .rbx, index := some .rax, scale := 1, disp := (Verify.oPerm : Int) }

/-- Lane `r10`'s chain `c`, at place `min(r11 + r10, 34)`, to `rax`. -/
def vlaneChain : List Instr :=
  [.mov .rax (.reg .r11), .alu .add .rax (.reg .r10), .mov32 .rcx (.imm 34), .alu .cmp .rax (.reg .rcx),
    .cmov .a .rax (.reg .rcx), .movzx8 .rax permOp]

/-- Lane `r10`'s digit, negated, to row 22, and the least digit to `rsi`; the
addresses. -/
def Vec.vlaneAdrs : List Instr :=
  [.movzx8 .rcx digitOp, .alu .cmp .rsi (.reg .rcx), .cmov .a .rsi (.reg .rcx),
    .mov32 .rdx (.imm 0), .alu .sub .rdx (.reg .rcx), .store32 (V.lane 22) .rdx,
    .mov .rcx (.reg .rax), .shift .shl .rcx 16, .store32 (V.lane 21) .rcx,
    .mov .rcx (.reg .r12), .shift .shl .rcx 16, .store32 (V.lane 20) .rcx]

/-- Lane `r10`: its addresses, and its signature value, at `r13 + 16·c`, to
rows 0 to 3 and 16 to 19; then `r10 + 1`, setting ZF after the last lane. -/
def Vec.vprepLane : List Instr :=
  vlaneChain ++ (V.vlaneAdrs ++ ([.shift .shl .rax 4, .alu .add .rax (.reg .r13)] ++
  ((List.range 4).flatMap (fun w => [.mov32 .rcx (.mem (at_ .rax (4 * w))), .bswap32 .rcx,
    .store32 (V.lane w) .rcx, .store32 (V.lane (16 + w)) .rcx]) ++
  [.alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))])))

/-- The end of lane `r10`'s chain `c`, to lane 0 of `B` at `16·c`; then
`r10 + 1`, setting ZF after the last lane. -/
def Vec.voutLane : List Instr :=
  [.mov32 .rax (.mem (V.lane 21))] ++ ([.shift .shr .rax 12, .alu .add .rax (.reg .rbx)] ++
  ((List.range 4).flatMap (fun w => [.mov32 .rcx (.mem (V.lane w)), .bswap32 .rcx,
    .store32 (at_ .rax (Layout.laneB 0 + 48 + 4 * w)) .rcx]) ++
  [.alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))]))

/-- A group of `4·V.G` places, setting CF while there are more. -/
def Vec.vgroup : Prog isa :=
  .seq (.block [.mov32 .rsi (.imm 15), .mov32 .r10 (.imm 0)])
    (.seq (.loop (.block V.vprepLane) .ne)
      (.seq (.block V.setStep)
        (.seq (.ite .b (.loop V.vstep .ne) (.block []))
          (.seq (.block [.mov32 .r10 (.imm 0)])
            (.seq (.loop (.block V.voutLane) .ne)
              (.block [.alu .add .r11 (.imm (BitVec.ofNat 32 (4 * V.G))), .alu .cmp .r11 (.imm 35)]))))))

/-- The chains of a signature. The code after it may use legacy SSE
instructions, which are slow while the vector registers' upper halves hold
something. -/
def Vec.vchains : Prog isa :=
  .seq (Verify.permTable Spec.SlhDsa.sha2_128s)
    (.seq (.block V.vpro) (.seq (.loop V.vgroup .b) (.block [.vop .vzeroupper])))

end VG.Impl.SlhDsa.X86_64.WotsSha2
