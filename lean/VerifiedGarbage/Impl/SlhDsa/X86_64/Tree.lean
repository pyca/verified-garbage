module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Wots

/-!
# SLH-DSA (SHAKE) on x86-64: the heights of a tree

`levels(scratch = rdi, nodes = rsi, count = rdx, z₀ = rcx, auth = r8, idx = r9)`,
with the variables 5 to 8 of frame 4 set by the caller (`capBase`,
`adrsBase`, `type`, `kp`, `setParams`): from the `count = 2^h` nodes of
height `z₀` at `nodes`, `n` bytes each, it computes those of each height up
to `z₀ + h`, the nodes of each written over the first of those of the height
below (so the node of height `z₀ + h` is the first), and for each height `z`
from `z₀` to `z₀ + h - 1` the authentication path's node of `idx` at height
`z`: the node whose index in its tree is `⌊idx / 2^z⌋ ⊕ 1`, the nodes at
`nodes` having the indices `⌊capBase / 2^z⌋ + i` in their tree: the node of
the height whose index it is, if one is, is XORed into the path's node at
`auth + (z - z₀)·n`, which the caller zeroes first (FORS's subtrees each have
the nodes of some of a path's heights).

Node `j` of height `z + 1` is `H(PK.seed, ADRS, node 2j ‖ node 2j + 1)` for
the address of the caller's layer and tree in the lanes `A`, with the type
`type` (`TREE` for XMSS, `FORS_TREE` for FORS), the key pair address `kp`,
the tree height `z + 1` and the tree index `⌊adrsBase / 2^(z+1)⌋ + j`: for an
XMSS tree, `capBase = adrsBase = 0`; for FORS's tree `t` and the subtree
whose first leaf is leaf `u` of the tree, `capBase = u` and
`adrsBase = t·2^a + u` (the leaves of all `k` trees are numbered in one
sequence, Algorithm 15).

The node of `idx` is selected with masks from all the nodes of the height,
so `idx` (and `kp`, `capBase`, `adrsBase`, `type`) affect no branch and no
address: they are only read from memory into the data of the masks and the
addresses. Everything that does, the pointers, the height, the number of
nodes and the node's index, is kept in callee-saved registers, which
`thash4` keeps. The nodes are computed four at a time, a last group
computing lanes past the height's nodes, which nothing reads (the caller
leaves room for 8 nodes past them).

Registers: `rbx` = `scratch`, `r12` = `nodes`, `r14` = the height `z`,
`r15` = the number of nodes at height `z`, `r13` = the node or group, and
during the scan `r8` = the path's node; variables of frame 4: 0 `idx`, 1 the
path's node, 3 the sibling.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Tree

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- Variable `i` of frame 4. -/
def var (i : Nat) : MemOp := at_ .rbx (Layout.oVar 4 i)

open VG.Impl.SlhDsa.X86_64.Wots (mulN)

def pro : List Instr :=
  saveRegs 4 .rdi ++ [.mov .rbx (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r15 (.reg .rdx), .mov .r14 (.reg .rcx),
    .store (var 1) .r8, .store (var 0) .r9]

/-- The sibling `⌊idx / 2^z⌋ ⊕ 1`, the path's node, and the scan from node 0. -/
def scanInit : List Instr :=
  [.mov .rcx (.reg .r14), .mov .rax (.mem (var 0)), .shiftCl .shr .rax, .alu .xor .rax (.imm 1), .store (var 3) .rax,
    .mov .r8 (.mem (var 1)), .mov32 .r13 (.imm 0)]

/-- Node `i` (`r13`) XORed into the authentication path's node under the
mask of `⌊capBase / 2^z⌋ + i = sibling`; then `i + 1`, setting ZF after the
last. -/
def scanBody : List Instr :=
  [.mov .rax (.mem (var 5)), .mov .rcx (.reg .r14), .shiftCl .shr .rax, .alu .add .rax (.reg .r13),
    .alu .xor .rax (.mem (var 3)), .alu .sub .rax (.imm 1), .shift .shr .rax 63, .mov32 .rdi (.imm 0),
    .alu .sub .rdi (.reg .rax), .mov .rdx (.reg .r13)] ++
  mulN L.n .rdx .rcx ++ [.alu .add .rdx (.reg .r12)] ++
  (List.range (L.n / 8)).flatMap (fun w =>
    [.mov .rax (.mem (at_ .rdx (8 * w))), .alu .and .rax (.reg .rdi), .alu .xor .rax (.mem (at_ .r8 (8 * w))),
      .store (at_ .r8 (8 * w)) .rax]) ++
  [.alu .add .r13 (.imm 1), .alu .cmp .r13 (.reg .r15)]

/-- A lane's address (from `r11`) for node `j + k` (`r9`) of height `z + 1`
(`r10`; `rcx` = `⌊adrsBase / 2^(z+1)⌋`), and its message, nodes `2(j + k)` and
`2(j + k) + 1` (from `rsi`); then the next lane's. -/
def nodeLane : List Instr :=
  [.mov .rdx (.mem (var 7))] ++ setFieldR .r11 (Layout.laneA 0 + L.adrsOff + 16) .rdx ++
    [.mov .rdx (.mem (var 8))] ++ setFieldR .r11 (Layout.laneA 0 + L.adrsOff + 20) .rdx ++
    setFieldR .r11 (Layout.laneA 0 + L.adrsOff + 24) .r10 ++
    [.mov .rdx (.reg .rcx), .alu .add .rdx (.reg .r9)] ++
    setFieldR .r11 (Layout.laneA 0 + L.adrsOff + 28) .rdx ++
    copyWords .r11 (Layout.laneA 0 + L.msgOff) .rsi 0 (2 * L.n / 8) ++
    [.alu .add .rsi (.imm (BitVec.ofNat 32 (2 * L.n))), Wots.nextA .r11]

/-- What the lanes of nodes `j` to `j + 3` (`j` in `r13`) of height `z + 1` start from. -/
def levelInit : List Instr :=
  [.mov .rsi (.reg .r13)] ++ mulN L.n .rsi .rcx ++ [.alu .add .rsi (.reg .rsi), .alu .add .rsi (.reg .r12),
    .mov .r10 (.reg .r14), .alu .add .r10 (.imm 1), .mov .rdx (.mem (var 6)), .mov .rcx (.reg .r10),
    .shiftCl .shr .rdx, .mov .rcx (.reg .rdx), .mov .r9 (.reg .r13), .mov .r11 (.reg .rbx)]

/-- The lanes of nodes `j` to `j + 3` of height `z + 1`. -/
def levelLanes : Prog isa := .seq (.block (levelInit L)) (Wots.laneLoop (nodeLane L))

/-- The outputs of the four `H`s to nodes `j` to `j + 3`; then `j + 4`,
setting CF while it is below the height's number of nodes. -/
def levelOut : Prog isa :=
  .seq (.block ([.mov .rdx (.reg .r13)] ++ mulN L.n .rdx .rcx ++
      [.alu .add .rdx (.reg .r12), .mov .r9 (.reg .r13), .mov .r11 (.reg .rbx)]))
    (.seq (Wots.laneLoop (copyWords .rdx 0 .r11 (Layout.laneA 0 + L.msgOff) (L.n / 8) ++
        [.alu .add .rdx (.imm (BitVec.ofNat 32 L.n)), Wots.nextA .r11]))
      (.block [.mov .r13 (.reg .r9), .alu .cmp .r13 (.reg .r15)]))

/-- Nodes `j` to `j + 3` of height `z + 1`: the lanes, four `H`s, the outputs. -/
def levelBody : Prog isa :=
  .seq (levelLanes L) (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (3 * L.n + 32)) (levelOut L))

/-- After the scan: the number of nodes halved, and the level from node 0. -/
def halve : List Instr := [.shift .shr .r15 1, .mov32 .r13 (.imm 0)]

/-- After the level: the next node of the path and `z + 1`; ZF set once a
single node is left. -/
def nextHeight : List Instr :=
  [.mov .rax (.mem (var 1)), .alu .add .rax (.imm (BitVec.ofNat 32 L.n)), .store (var 1) .rax,
    .alu .add .r14 (.imm 1), .alu .cmp .r15 (.imm 1)]

/-- Height `z`: the scan, then the nodes of height `z + 1`. -/
def heightBody : Prog isa :=
  .seq (.block scanInit)
    (.seq (.loop (.block (scanBody L)) .ne)
      (.seq (.block halve) (.seq (.loop (levelBody L t4name t4) .b) (.block (nextHeight L)))))

/-- `levels`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def levels : Prog isa :=
  .seq (.block pro) (.seq (.loop (heightBody L t4name t4) .ne) (.block (restoreRegs 4)))

/-- The caller's setting of the parameters of `levels` in frame 4:
`capBase`, `adrsBase`, `type` and `kp` from `src`s (each a register, an
immediate or memory), through `rax`. -/
def setParams (capBase adrsBase type kp : Src) : List Instr :=
  [.mov .rax capBase, .store (var 5) .rax, .mov .rax adrsBase, .store (var 6) .rax,
    .mov .rax type, .store (var 7) .rax, .mov .rax kp, .store (var 8) .rax]

end VG.Impl.SlhDsa.X86_64.Tree
