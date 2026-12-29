module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fors
public import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsSha2

/-!
# SLH-DSA (SHA2) on x86-64: the leaves of a subtree of FORS in vector registers

`fleaves V` computes what `Fors.leaves` does for `SLH-DSA-SHA2-128s`, the
`2^9` leaves of a subtree and the private key value of the tree's index, but
`W = 4·V.G` leaves at once, one in each 32-bit lane, with the block of SHA-256
of the chains of WOTS⁺ (`Vec.hash`).

The rows and the shared words are as in `WotsSha2.lean`, for an address whose
hash address, the index of the leaf in the sequence of all trees' leaves, is
each lane's own (row 21) and whose type and upper half of the key pair address
are in the third shared word. For each group of leaves, the value of every
lane is `SK.seed`; a hash with the type `FORS_PRF` gives the private key
values, which `Vec.capture` keeps in rows 16 to 19 in the lane whose index
(row 22) is the tree's (in the place of the steps done); and another with the
type `FORS_TREE` gives the leaves. At the end the captured rows of every lane,
zeros but for one, are XORed into the signature's value.

Registers: `rbx` = `scratch`, `r12` = the key pair, `r13` = the tree's index,
`r8` = the rows, `r9` = the table of SHA-256's constants, `rdi` = the tree's
signature, `rsi` = the offset of the next leaf, `r11` = the index of the next
leaf, `r10` = the lane; `rax`, `rcx` and `rdx` are temporaries.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.WotsSha2

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

variable (V : Vec)

/-- The shared words: the type `FORS_PRF`, the padding, the hash address 0
(each lane has its own), and the index whose private key value is captured. -/
def Vec.fshared : List Instr :=
  [.shift .shl .rax 24, .mov .rdx (.reg .r12), .shift .shr .rdx 16, .alu .or .rax (.reg .rdx), .alu .or .rax (.imm 0x60000),
    .store32 (V.shared uW2) .rax,
    .mov .rax (.reg .r13), .alu .add .rax (.mem (Fors.var 4)), .store32 (V.shared uStep) .rax,
    .mov32 .rax (.imm 0x8000), .store32 (V.shared uPad) .rax, .mov32 .rax (.imm 816), .store32 (V.shared uLen) .rax,
    .mov32 .rax (.imm 0xffffffff), .store32 (V.shared uOnes) .rax, .mov32 .rax (.imm 0), .store32 (V.shared uHash) .rax,
    .mov .rax (.reg .r12), .shift .shl .rax 16, .store32 (V.row 20) .rax]

/-- The key pair address in every lane, and nothing captured. -/
def Vec.frows : List Instr :=
  [V.bcst .xmm8 (V.row 20), V.store (V.row 20) .xmm8, V.xor .xmm8 .xmm8 .xmm8] ++
    (List.range 4).map fun k => V.store (V.row (16 + k)) .xmm8

/-- The tree's signature is first, since the addresses of the last loop use it. -/
def Vec.fpro : List Instr :=
  [.mov .rdi (.mem (Fors.var 1))] ++ (V.head ++ (V.fshared ++ (V.frows ++
    [.mov .r11 (.mem (Fors.var 4)), .alu .add .r11 (.mem (Fors.var 2)), .mov32 .rsi (.imm 0)])))

/-- Lane `r10`'s leaf `r11`; then the next, setting ZF after the last lane. -/
def Vec.fprepLane : List Instr :=
  [.store32 (V.lane 21) .r11, .store32 (V.lane 22) .r11, .alu .add .r11 (.imm 1),
    .alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))]

/-- The type `FORS_PRF` to `FORS_TREE`, or back. -/
def Vec.fturn : List Instr :=
  [.mov32 .rax (.mem (V.shared uW2)), .alu32 .xor .rax (.imm 0x50000), .store32 (V.shared uW2) .rax]

/-- `[rbx + rsi + oN + 4 w]`: word `w` of the next leaf. -/
def leafOp (w : Nat) : MemOp := { base := .rbx, index := some .rsi, scale := 1, disp := ((Layout.oN + 4 * w : Nat) : Int) }

/-- Lane `r10`'s leaf to the nodes; then the next, setting ZF after the last
lane. -/
def Vec.foutLane : List Instr :=
  (List.range 4).flatMap (fun w => [.mov32 .rax (.mem (V.lane w)), .bswap32 .rax, .store32 (leafOp w) .rax]) ++
    [.alu .add .rsi (.imm 16), .alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))]

/-- A group of leaves, setting ZF after the last. -/
def Vec.fgroup : Prog isa :=
  .seq (.block ((List.range 4).flatMap V.prepSeed ++ [.mov32 .r10 (.imm 0)]))
    (.seq (.loop (.block V.fprepLane) .ne)
      (.seq (.seq (.call V.hname V.hash) (.block (V.capture ++ V.fturn)))
        (.seq (.seq (.call V.hname V.hash) (.block (V.fturn ++ [.mov32 .r10 (.imm 0)])))
          (.seq (.loop (.block V.foutLane) .ne) (.block [.alu .cmp .rsi (.imm 8192)])))))

/-- Lane `r10`'s captured value XORed into the signature's; then the next,
setting ZF after the last lane. -/
def Vec.fsigLane : List Instr :=
  (List.range 4).flatMap (fun w => [.mov32 .rax (.mem (V.lane (16 + w))), .bswap32 .rax, .mov32 .rcx (.mem (at_ .rdi (4 * w))),
      .alu .xor .rax (.reg .rcx), .store32 (at_ .rdi (4 * w)) .rax]) ++
    [.alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))]

/-- `Fors.leaves` for `SLH-DSA-SHA2-128s`. The code after it may use legacy
SSE instructions, which are slow while the vector registers' upper halves hold
something. -/
def Vec.fleaves : Prog isa :=
  .seq (.block V.fpro)
    (.seq (.loop V.fgroup .ne)
      (.seq (.block [.mov32 .r10 (.imm 0)]) (.seq (.loop (.block V.fsigLane) .ne) (.block [.vop .vzeroupper]))))

end VG.Impl.SlhDsa.X86_64.WotsSha2
