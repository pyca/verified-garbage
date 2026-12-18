module

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Wots

/-!
# SLH-DSA (SHAKE) on PPC64LE: the heights of a tree

`levels(scratch = r3, nodes = r4, count = r5, z₀ = r6, auth = r7, idx = r8)`,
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
`auth + (z - z₀)·n`, which the caller zeroes first.

Node `j` of height `z + 1` is `H(PK.seed, ADRS, node 2j ‖ node 2j + 1)` for
the address of the caller's layer and tree in the lanes `A`, with the type
`type`, the key pair address `kp`, the tree height `z + 1` and the tree
index `⌊adrsBase / 2^(z+1)⌋ + j`.

The node of `idx` is selected with masks from all the nodes of the height,
so `idx` (and `kp`, `capBase`, `adrsBase`, `type`) affect no branch and no
address. The code keeps `⌊idx / 2^z⌋`, `⌊capBase / 2^z⌋` and
`⌊adrsBase / 2^(z+1)⌋` in registers, shifted right by `z₀` first (a loop of
`z₀` steps, a public count) and by one at each height. The nodes are
computed four at a time, a last group computing lanes past the height's
nodes, which nothing reads (the caller leaves room for 8 nodes past them).

Registers: `r19` = `scratch`, `r20` = `nodes`, `r21` = the path's node,
`r22` = the height `z`, `r23` = the number of nodes at height `z`, `r24` =
the node or group, `r25` = `⌊idx / 2^z⌋`, `r26` = `⌊capBase / 2^z⌋`, `r27` =
`⌊adrsBase / 2^(z+1)⌋`: callee-saved registers, which `thash4` keeps, saved
in frame 3 with the return address. The sibling is `r8` during the scan.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Tree

open VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- The offset of variable `i` of frame 3 in `scratch`. -/
def var (i : Nat) : Nat := Layout.oVar 3 i

/-- The registers saved in frame 3. -/
def saved : List Reg := [.r19, .r20, .r21, .r22, .r23, .r24, .r25, .r26, .r27]

def pro : List Instr :=
  saveRegs 3 .r3 saved ++ [mov .r19 .r3, mov .r20 .r4, mov .r23 .r5, mov .r22 .r6, mov .r21 .r7,
    mov .r25 .r8, .load .d .r26 .r19 (var 0), .load .d .r27 .r19 (var 1), .lsr .d .r27 .r27 1]

/-- The three shifted values shifted right by `z₀` (`r22`): `z₀` steps of one. -/
def align : Prog isa :=
  .ite (.zero .d .r22) (.block [])
    (.seq (.block [mov .r9 .r22])
      (.loop (.block [.lsr .d .r25 .r25 1, .lsr .d .r26 .r26 1, .lsr .d .r27 .r27 1, .subi .r9 .r9 1])
        (.nonzero .d .r9)))

/-- The sibling `⌊idx / 2^z⌋ ⊕ 1`, and the scan from node 0 (at `r10`). -/
def scanInit : List Instr :=
  [.xori .r8 .r25 1, .li .r24 0, mov .r10 .r20]

/-- Node `i` (`r24`, at `r10`) XORed into the authentication path's node
under the mask of `⌊capBase / 2^z⌋ + i = sibling`; then `i + 1`, with
`r9 = 0` after the last. -/
def scanBody : List Instr :=
  [.add .r11 .r26 .r24, .logic .xor .r11 .r11 .r8] ++ maskZero .r11 .r12 ++
  (List.range (L.n / 8)).flatMap (fun w =>
    [.load .d .r12 .r10 (8 * w), .logic .and .r12 .r12 .r11, .load .d .r7 .r21 (8 * w),
      .logic .xor .r7 .r7 .r12, .store .d .r7 .r21 (8 * w)]) ++
  [.addi .r10 .r10 L.n, .addi .r24 .r24 1, .sub .r9 .r24 .r23]

/-- Lane `k`'s address for node `j + k` of height `z + 1` (`r10` = `z + 1`,
`r11` = `⌊adrsBase / 2^(z+1)⌋ + j`), and its message, nodes `2(j + k)` and
`2(j + k) + 1` (from `r12`). -/
def nodeLane (k : Nat) : List Instr :=
  [.load .w .r8 .r19 (var 2)] ++ setFieldR .r19 (Layout.laneA k + L.adrsOff + 16) .r8 ++
    [.load .w .r8 .r19 (var 3)] ++ setFieldR .r19 (Layout.laneA k + L.adrsOff + 20) .r8 ++
    setFieldR .r19 (Layout.laneA k + L.adrsOff + 24) .r10 ++
    [.addi .r8 .r11 k] ++ setFieldR .r19 (Layout.laneA k + L.adrsOff + 28) .r8 ++
    copyWords .r19 (Layout.laneA k + L.msgOff) .r12 (2 * L.n * k) (2 * L.n / 8)

/-- The lanes of nodes `j` to `j + 3` (`j` in `r24`) of height `z + 1`. -/
def levelLanes : List Instr :=
  [.addi .r10 .r22 1, .add .r11 .r27 .r24, mov .r12 .r24] ++ mulN L.n .r12 .r8 ++
    [.add .r12 .r12 .r12, .add .r12 .r12 .r20] ++ (List.range 4).flatMap (nodeLane L)

/-- The outputs of the four `H`s to nodes `j` to `j + 3`; then `j + 4`,
with `r9 = 1` while it is below the height's number of nodes. -/
def levelOut : List Instr :=
  [mov .r10 .r24] ++ mulN L.n .r10 .r11 ++ [.add .r10 .r10 .r20] ++
    (List.range 4).flatMap (fun k => copyWords .r10 (L.n * k) .r19 (Layout.laneA k + L.msgOff) (L.n / 8)) ++
    [.addi .r24 .r24 4, .sub .r9 .r24 .r23, .lsr .d .r9 .r9 63]

/-- Nodes `j` to `j + 3` of height `z + 1`: the lanes, four `H`s, the outputs. -/
def levelBody : Prog isa :=
  .seq (.block (levelLanes L)) (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (3 * L.n + 32)) (.block (levelOut L)))

/-- After the scan: the number of nodes halved, and the level from node 0. -/
def halve : List Instr := [.lsr .d .r23 .r23 1, .li .r24 0]

/-- After the level: the next node of the path, `z + 1` and the shifted
values with it; `r9 = 0` once a single node is left. -/
def nextHeight : List Instr :=
  [.addi .r21 .r21 L.n, .addi .r22 .r22 1, .lsr .d .r25 .r25 1, .lsr .d .r26 .r26 1,
    .lsr .d .r27 .r27 1, .subi .r9 .r23 1]

/-- Height `z`: the scan, then the nodes of height `z + 1`. -/
def heightBody : Prog isa :=
  .seq (.block scanInit)
    (.seq (.loop (.block (scanBody L)) (.nonzero .d .r9))
      (.seq (.block halve) (.seq (.loop (levelBody L t4name t4) (.nonzero .d .r9)) (.block (nextHeight L)))))

/-- `levels`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def levels : Prog isa :=
  .seq (.block pro) (.seq align (.seq (.loop (heightBody L t4name t4) (.nonzero .d .r9)) (.block (restoreRegs 3 saved))))

/-- A parameter of `levels`: a register or an immediate. -/
inductive Src
  | reg (r : Reg)
  | imm (v : Nat)

/-- `r9 ← s`. -/
def Src.mov : Src → List Instr
  | .reg r => [Thash4.mov .r9 r]
  | .imm v => movV .r9 v

/-- The caller's setting of the parameters of `levels` in frame 3:
`capBase`, `adrsBase`, `type` and `kp`, through `r9`. -/
def setParams (capBase adrsBase type kp : Src) : List Instr :=
  capBase.mov ++ [.store .d .r9 .r19 (var 0)] ++ adrsBase.mov ++ [.store .d .r9 .r19 (var 1)] ++
    type.mov ++ [.store .d .r9 .r19 (var 2)] ++ kp.mov ++ [.store .d .r9 .r19 (var 3)]

end VG.Impl.SlhDsa.PPC64LE.Tree
