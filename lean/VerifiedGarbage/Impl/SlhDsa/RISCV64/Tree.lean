module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Wots

/-!
# SLH-DSA on RISC-V: the heights of a tree

`levels(scratch = a0, nodes = a1, count = a2, z₀ = a3, auth = a4, idx = a5)`,
with the variables 0 to 3 of frame 3 set by the caller (`capBase`,
`adrsBase`, `type`, `kp`, `setParams`), as on AArch64
(`Impl/SlhDsa/AArch64/Tree.lean`): from the `count = 2^h` nodes of height
`z₀` at `nodes`, `n` bytes each, it computes those of each height up to
`z₀ + h`, the nodes of each written over the first of those of the height
below (so the node of height `z₀ + h` is the first), and for each height `z`
from `z₀` to `z₀ + h - 1` the authentication path's node of `idx` at height
`z`: the node whose index in its tree is `⌊idx / 2^z⌋ ⊕ 1`, the nodes at
`nodes` having the indices `⌊capBase / 2^z⌋ + i` in their tree: the node of
the height whose index it is, if one is, is XORed into the path's node at
`auth + (z - z₀)·n` (at any address), which the caller zeroes first.

Node `j` of height `z + 1` is `H(PK.seed, ADRS, node 2j ‖ node 2j + 1)` for
the address of the caller's layer and tree in the lanes `A`, with the type
`type`, the key pair address `kp`, the tree height `z + 1` and the tree index
`⌊adrsBase / 2^(z+1)⌋ + j`.

The node of `idx` is selected with masks from all the nodes of the height,
so `idx` (and `kp`, `capBase`, `adrsBase`, `type`) affect no branch and no
address. As on AArch64, the code keeps `⌊idx / 2^z⌋`, `⌊capBase / 2^z⌋` and
`⌊adrsBase / 2^(z+1)⌋` in registers, shifted right by `z₀` first (a loop of
`z₀` steps, a public count) and by one at each height. The nodes are
computed four at a time, a last group computing lanes past the height's
nodes, which nothing reads (the caller leaves room for 8 nodes past them).

Registers: `s2` = `scratch`, `s3` = `nodes`, `s4` = the path's node,
`s5` = the height `z`, `s6` = the number of nodes at height `z`, `s7` =
the node or group, `s8` = `⌊idx / 2^z⌋`, `s9` = `⌊capBase / 2^z⌋`, `s10` =
`⌊adrsBase / 2^(z+1)⌋`: callee-saved registers, which `thash4` keeps, saved
in frame 3 with `ra`. The sibling is `t5` during the scan.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Tree

open VG.RISCV64
open VG.Impl.SlhDsa.RISCV64.Thash4 (mov)

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- The offset of variable `i` of frame 3 in `scratch`. -/
def var (i : Nat) : Nat := Layout.oVar 3 i

/-- The registers saved in frame 3. -/
def saved : List Reg := [.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .ra]

def pro : List Instr :=
  saveRegs 3 .a0 saved ++ [mov .s2 .a0, mov .s3 .a1, mov .s6 .a2, mov .s5 .a3, mov .s4 .a4,
    mov .s8 .a5, .load .d .s9 .s2 (var 0), .load .d .s10 .s2 (var 1), .shift .srl .d .s10 .s10 1]

/-- The three shifted values shifted right by `z₀` (`s5`): `z₀` steps of one. -/
def align : Prog isa :=
  .ite (.zero .s5) (.block [])
    (.seq (.block [mov .t0 .s5])
      (.loop (.block [.shift .srl .d .s8 .s8 1, .shift .srl .d .s9 .s9 1, .shift .srl .d .s10 .s10 1,
        .addi .t0 .t0 (-1)]) (.nonzero .t0)))

/-- The sibling `⌊idx / 2^z⌋ ⊕ 1` (in `t5`), and the scan from node 0 (at `t2`). -/
def scanInit : List Instr :=
  [.li .t0 1, .logic .xor .t5 .s8 .t0, .li .s7 0, mov .t2 .s3]

/-- Node `i` (`s7`, at `t2`) XORed into the authentication path's node
under the mask of `⌊capBase / 2^z⌋ + i = sibling`; then `i + 1`, with
`t0 = 0` after the last. -/
def scanBody : List Instr :=
  [.add .t3 .s9 .s7, .logic .xor .t3 .t3 .t5] ++ maskZero .t3 .t4 ++
  (List.range (L.n / 8)).flatMap (fun w =>
    (.load .d .t6 .t2 (8 * w) : Instr) :: xorMaskedU .s4 (8 * w) .t6 .t3) ++
  [.addi .t2 .t2 L.n, .addi .s7 .s7 1, .sub .t0 .s7 .s6]

/-- The lane at `t5`: its address for node `j + k` of height `z + 1` (`t2` =
`z + 1`, `t3` = `⌊adrsBase / 2^(z+1)⌋ + j + k`), and its message, nodes
`2(j + k)` and `2(j + k) + 1` (from `t4`); then the next lane, with `t1 = 0`
after the fourth. -/
def nodeLane : List Instr :=
  [.load .w .t1 .s2 (var 2)] ++ setFieldR .t5 (L.adrsOff + 16) .t1 ++
    [.load .w .t1 .s2 (var 3)] ++ setFieldR .t5 (L.adrsOff + 20) .t1 ++
    setFieldR .t5 (L.adrsOff + 24) .t2 ++ setFieldR .t5 (L.adrsOff + 28) .t3 ++
    copyWords .t5 L.msgOff .t4 0 (2 * L.n / 8) ++
    [.addi .t3 .t3 1, .addi .t4 .t4 (2 * L.n), .addi .t5 .t5 Layout.strideA,
      .addi .t1 .t5 (-(Layout.laneA 4 : Int)), .sub .t1 .t1 .s2]

/-- The lanes of nodes `j` to `j + 3` (`j` in `s7`) of height `z + 1`, in a
loop over the lanes. -/
def levelLanes : Prog isa :=
  .seq (.block ([.addi .t2 .s5 1, .add .t3 .s10 .s7, mov .t4 .s7] ++ mulN L.n .t4 .t5 ++
      [.add .t4 .t4 .t4, .add .t4 .t4 .s3] ++ lea .t5 .s2 (Layout.laneA 0)))
    (.loop (.block (nodeLane L)) (.nonzero .t1))

/-- The outputs of the four `H`s to nodes `j` to `j + 3`; then `j + 4`,
with `t0 = 1` while it is below the height's number of nodes. -/
def levelOut : List Instr :=
  [mov .t2 .s7] ++ mulN L.n .t2 .t3 ++ [.add .t2 .t2 .s3] ++
    (List.range 4).flatMap (fun k => copyWords .t2 (L.n * k) .s2 (Layout.laneA k + L.msgOff) (L.n / 8)) ++
    [.addi .s7 .s7 4, .sub .t0 .s7 .s6, .shift .srl .d .t0 .t0 63]

/-- Nodes `j` to `j + 3` of height `z + 1`: the lanes, four `H`s, the outputs. -/
def levelBody : Prog isa :=
  .seq (levelLanes L) (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (3 * L.n + 32)) (.block (levelOut L)))

/-- After the scan: the number of nodes halved, and the level from node 0. -/
def halve : List Instr := [.shift .srl .d .s6 .s6 1, .li .s7 0]

/-- After the level: the next node of the path, `z + 1` and the shifted
values with it; `t0 = 0` once a single node is left. -/
def nextHeight : List Instr :=
  [.addi .s4 .s4 L.n, .addi .s5 .s5 1, .shift .srl .d .s8 .s8 1, .shift .srl .d .s9 .s9 1,
    .shift .srl .d .s10 .s10 1, .addi .t0 .s6 (-1)]

/-- Height `z`: the scan, then the nodes of height `z + 1`. -/
def heightBody : Prog isa :=
  .seq (.block scanInit)
    (.seq (.loop (.block (scanBody L)) (.nonzero .t0))
      (.seq (.block halve) (.seq (.loop (levelBody L t4name t4) (.nonzero .t0)) (.block (nextHeight L)))))

/-- `levels`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def levels : Prog isa :=
  .seq (.block pro) (.seq align (.seq (.loop (heightBody L t4name t4) (.nonzero .t0)) (.block (restoreRegs 3 saved))))

/-- A parameter of `levels`: a register or an immediate. -/
inductive Src
  | reg (r : Reg)
  | imm (v : Nat)

/-- `t0 ← s`. -/
def Src.mov : Src → List Instr
  | .reg r => [Thash4.mov .t0 r]
  | .imm v => movV .t0 v

/-- The caller's setting of the parameters of `levels` in frame 3:
`capBase`, `adrsBase`, `type` and `kp`, through `t0`. -/
def setParams (capBase adrsBase type kp : Src) : List Instr :=
  capBase.mov ++ [.store .d .t0 .s2 (var 0)] ++ adrsBase.mov ++ [.store .d .t0 .s2 (var 1)] ++
    type.mov ++ [.store .d .t0 .s2 (var 2)] ++ kp.mov ++ [.store .d .t0 .s2 (var 3)]

end VG.Impl.SlhDsa.RISCV64.Tree
