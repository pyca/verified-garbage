module

public import VerifiedGarbage.Impl.SlhDsa.X86.Layout

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): the heights of a tree

`levels(nodes, count, z₀, auth)`, cdecl, with `scratch` in `ebx` and the
variables 0 and 5 to 8 of frame 4 set by the caller (`setParams`): from the
`count = 2^h` nodes of height `z₀` at `nodes`, `n` bytes each, it computes
those of each height up to `z₀ + h`, the nodes of each written over the first
of those of the height below (so the node of height `z₀ + h` is the first),
and for each height `z` from `z₀` to `z₀ + h - 1` XORs into the
authentication path's node at `auth + (z - z₀)·n` the node of the height
whose index in its tree is `⌊idx / 2^z⌋ ⊕ 1`, if one is, the nodes at
`nodes` having the indices `⌊capBase / 2^z⌋ + i`, as x86-64's
(`Impl/SlhDsa/X86_64/Tree.lean`).

Node `j` of height `z + 1` is `H(PK.seed, ADRS, node 2j ‖ node 2j + 1)` for
the address of the caller's layer and tree in the lanes `A`, with the type
`type`, the key pair address `kp`, the tree height `z + 1` and the tree index
`⌊adrsBase / 2^(z+1)⌋ + j`.

The variables hold, at height `z`: 0 `⌊idx / 2^z⌋`, 5 `⌊capBase / 2^z⌋`, 6
`⌊adrsBase / 2^(z+1)⌋` (the caller stores them for `z = z₀`, and each height
halves them), 7 `type` and 8 `kp`; 1 is the height `z`, 3 the sibling's
index, and 10 to 17 the node the scan selects (`sel`), which is then XORed
into the path's node. They are only read into the data of the masks and of
the addresses, so `idx` and the others affect no branch; the height affects
an address, the path's node, which correctness determines from public data.
Everything else that does, the pointers, the number of nodes and the node's
index, is kept in the callee-saved registers, which `thash4` keeps, or read
from the arguments. The nodes are computed four at a time, a last group computing
lanes past the height's nodes, which nothing reads (the caller leaves room
for 8 nodes past them).

Registers: `ebx` = `scratch`, `esi` = the number of nodes at height `z`
(then `z + 1`), `edi` = the node or group.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Tree

open VG.X86

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- Variable `i` of frame 4. -/
def var (i : Nat) : MemOp := at_ .ebx (Layout.oVar 4 i)

/-- The selected node, in variables 10 to 17. -/
def oSel : Nat := Layout.oVar 4 10

/-- The arguments, in the leaf's body. -/
def aNodes : MemOp := argAt 0
def aCount : MemOp := argAt 1
def aZ0 : MemOp := argAt 2
def aAuth : MemOp := argAt 3

/-- The sibling `⌊idx / 2^z⌋ ⊕ 1`, the selected node zeroed, and the scan
from node 0. -/
def scanInit : List Instr :=
  [.mov .eax (.mem (var 0)), .alu .xor .eax (.imm 1), .store (var 3) .eax, .mov .eax (.imm 0)] +++
    (List.range (L.n / 4)).map (fun w => .store (at_ .ebx (oSel + 4 * w)) .eax) +++ [.mov .edi (.imm 0)]

/-- Node `i` (`edi`) XORed into the selected node under the mask of
`⌊capBase / 2^z⌋ + i = sibling`; then `i + 1`, setting ZF after the last. -/
def scanBody : List Instr :=
  [.mov .eax (.mem (var 5)), .alu .add .eax (.reg .edi), .alu .xor .eax (.mem (var 3)), .alu .sub .eax (.imm 1),
    .shift .shr .eax 31, .mov .ecx (.imm 0), .alu .sub .ecx (.reg .eax), .mov .edx (.reg .edi)] +++
  mulN L.n .edx +++ [.alu .add .edx (.mem aNodes)] +++
  (List.range (L.n / 4)).flatMap (fun w =>
    [.mov .eax (.mem (at_ .edx (4 * w))), .alu .and .eax (.reg .ecx), .alu .xor .eax (.mem (at_ .ebx (oSel + 4 * w))),
      .store (at_ .ebx (oSel + 4 * w)) .eax]) +++
  [.alu .add .edi (.imm 1), .alu .cmp .edi (.reg .esi)]

/-- The selected node XORed into the path's node at `auth + (z - z₀)·n`. -/
def toPath : List Instr :=
  [.mov .edx (.mem (var 1)), .alu .sub .edx (.mem aZ0)] +++ mulN L.n .edx +++ [.alu .add .edx (.mem aAuth)] +++
  (List.range (L.n / 4)).flatMap fun w =>
    [.mov .eax (.mem (at_ .ebx (oSel + 4 * w))), .alu .xor .eax (.mem (at_ .edx (4 * w))), .store (at_ .edx (4 * w)) .eax]

/-- Lane `k`'s address for node `j + k` of height `z + 1`, and its message,
nodes `2(j + k)` and `2(j + k) + 1` (from `edx`). -/
def nodeLane (k : Nat) : List Instr :=
  setFieldM .ebx (Layout.laneA k + L.adrsOff + 16) .ebx (Layout.oVar 4 7) +++
    setFieldM .ebx (Layout.laneA k + L.adrsOff + 20) .ebx (Layout.oVar 4 8) +++
    [.mov .ecx (.mem (var 1)), .alu .add .ecx (.imm 1)] +++ setFieldR .ebx (Layout.laneA k + L.adrsOff + 24) .ecx +++
    [.mov .ecx (.mem (var 6)), .alu .add .ecx (.reg .edi), .alu .add .ecx (.imm (BitVec.ofNat 32 k))] +++
    setFieldR .ebx (Layout.laneA k + L.adrsOff + 28) .ecx +++
    copyWords .ebx (Layout.laneA k + L.msgOff) .edx (2 * L.n * k) (2 * L.n / 4)

/-- The lanes of nodes `j` to `j + 3` (`j` in `edi`) of height `z + 1`. -/
def levelLanes : List Instr :=
  [.mov .edx (.reg .edi)] +++ mulN (2 * L.n) .edx +++ [.alu .add .edx (.mem aNodes)] +++
    (List.range 4).flatMap (nodeLane L)

/-- The outputs of the four `H`s to nodes `j` to `j + 3`; then `j + 4`,
setting CF while it is below the height's number of nodes. -/
def levelOut : List Instr :=
  [.mov .edx (.reg .edi)] +++ mulN L.n .edx +++ [.alu .add .edx (.mem aNodes)] +++
    (List.range 4).flatMap (fun k => copyWords .edx (L.n * k) .ebx (Layout.laneA k + L.msgOff) (L.n / 4)) +++
    [.alu .add .edi (.imm 4), .alu .cmp .edi (.reg .esi)]

/-- Nodes `j` to `j + 3` of height `z + 1`: the lanes, four `H`s, the outputs. -/
def levelBody : Prog isa :=
  .seq (.block (levelLanes L)) (.seq (thashCall t4name t4 Layout.oA Layout.strideA (3 * L.n + 32)) (.block (levelOut L)))

/-- After the scan: the selected node to the path, the number of nodes
halved, and the level from node 0. -/
def halve : List Instr := toPath L +++ [.shift .shr .esi 1, .mov .edi (.imm 0)]

/-- Variable `i` halved. -/
def halveVar (i : Nat) : List Instr := [.mov .eax (.mem (var i)), .shift .shr .eax 1, .store (var i) .eax]

/-- After the level: the variables of height `z + 1` and `z + 1`; ZF set
once a single node is left. -/
def nextHeight : List Instr :=
  halveVar 0 +++ halveVar 5 +++ halveVar 6 +++
    [.mov .eax (.mem (var 1)), .alu .add .eax (.imm 1), .store (var 1) .eax, .alu .cmp .esi (.imm 1)]

/-- Height `z`: the scan, then the nodes of height `z + 1`. -/
def heightBody : Prog isa :=
  .seq (.block (scanInit L))
    (.seq (.loop (.block (scanBody L)) .ne)
      (.seq (.block (halve L)) (.seq (.loop (levelBody L t4name t4) .b) (.block nextHeight))))

/-- The number of nodes, and the height `z₀` into variable 1. -/
def levelsInit : List Instr := [.mov .esi (.mem aCount), .mov .eax (.mem aZ0), .store (var 1) .eax]

/-- `levels`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def levels : Prog isa :=
  leaf (.seq (.block levelsInit) (.loop (heightBody L t4name t4) .ne))

/-- The caller's setting of the variables of `levels` in frame 4: `idx`,
`capBase`, `adrsBase` and `type` and `kp` from `src`s (each a register, an
immediate or memory), through `eax`. -/
def setParams (idx capBase adrsBase type kp : Src) : List Instr :=
  [.mov .eax idx, .store (var 0) .eax, .mov .eax capBase, .store (var 5) .eax, .mov .eax adrsBase, .store (var 6) .eax,
    .mov .eax type, .store (var 7) .eax, .mov .eax kp, .store (var 8) .eax]

end VG.Impl.SlhDsa.X86.Tree
