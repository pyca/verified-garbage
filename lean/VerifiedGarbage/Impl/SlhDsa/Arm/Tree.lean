module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Layout

/-!
# SLH-DSA on ARMv7: the heights of a tree

`levels(scratch = r0, count = r1, z₀ = r2, auth = r3)`, with the variables
0 to 4 of frame 3 set by the caller (`capBase`, `adrsBase`, `type`, `kp`,
`idx`: `setParams`), as on AArch64 (`Impl/SlhDsa/AArch64/Tree.lean`): from
the `count = 2^h` nodes of height `z₀` at `nodes = scratch + oN`, `n` bytes
each, it computes those of each height up to `z₀ + h`, the nodes of each
written over the first of those of the height below (so the node of height
`z₀ + h` is the first), and for each height `z` from `z₀` to `z₀ + h - 1` the
authentication path's node of `idx` at height `z`: the node whose index in
its tree is `⌊idx / 2^z⌋ ⊕ 1`, the nodes at `nodes` having the indices
`⌊capBase / 2^z⌋ + i` in their tree: the node of the height whose index it
is, if one is, is XORed into the path's node at `auth + (z - z₀)·n`, which
the caller zeroes first.

Node `j` of height `z + 1` is `H(PK.seed, ADRS, node 2j ‖ node 2j + 1)` for
the address of the caller's layer and tree in the lanes `A`, with the type
`type` (`TREE` for XMSS, `FORS_TREE` for FORS), the key pair address `kp`,
the tree height `z + 1` and the tree index `⌊adrsBase / 2^(z+1)⌋ + j`.

The node of `idx` is selected with masks from all the nodes of the height,
so `idx` (and `kp`, `capBase`, `adrsBase`, `type`) affect no branch and no
address: they are only read into the data of the masks and the addresses.
The model has no shift by a register, so the code keeps `⌊idx / 2^z⌋` and
`⌊capBase / 2^z⌋` in registers, and `⌊adrsBase / 2^(z+1)⌋` in variable 5 of
frame 3, shifted right by `z₀` first (a loop of `z₀` steps, a public count)
and by one at each height. The nodes are computed four at a time, a last
group computing lanes past the height's nodes, which nothing reads (the
caller leaves room for 8 nodes past them).

Registers: `r4` = `scratch`, `r5` = `⌊capBase / 2^z⌋`, `r6` = the path's node, `r7` =
the height `z`, `r8` = the number of nodes at height `z`, `r9` = the node or
group, `r10` = `⌊idx / 2^z⌋`: callee-saved registers, which `thash4` keeps, saved in frame 3 with `lr`. The sibling is
`r3` during the scan.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Tree

open VG.Arm

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- The offset of variable `i` of frame 3 in `scratch`. -/
def var (i : Nat) : Nat := Layout.oVar 3 i

/-- The registers saved in frame 3. -/
def saved : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr]

def pro : List Instr :=
  saveRegs 3 .r0 saved ++ [mov .r4 .r0] ++
    [mov .r8 .r1, mov .r7 .r2, mov .r6 .r3, .ldr .r10 .r4 (var 4), .ldr .r5 .r4 (var 0),
      .ldr .r0 .r4 (var 1), .mov .r0 (.shifted .r0 .lsr 1), .str .r0 .r4 (var 5)]

/-- `⌊adrsBase / 2^(z+1)⌋` shifted right by one more. -/
def shiftVar : List Instr := [.ldr .r1 .r4 (var 5), .mov .r1 (.shifted .r1 .lsr 1), .str .r1 .r4 (var 5)]

/-- The three shifted values shifted right by `z₀` (`r7`): `z₀` steps of one. -/
def align : Prog isa :=
  .seq (.block [.cmp .r7 (.imm 0)])
    (.ite .eq (.block [])
      (.seq (.block [mov .r0 .r7])
        (.loop (.block ([.mov .r10 (.shifted .r10 .lsr 1), .mov .r5 (.shifted .r5 .lsr 1)] ++ shiftVar ++
            [.subs .r0 .r0 (.imm 1)])) .ne)))

/-- The sibling `⌊idx / 2^z⌋ ⊕ 1`, and the scan from node 0 (at `r0`). -/
def scanInit : List Instr :=
  [.dp .eor .r3 .r10 (.imm 1), .mov .r9 (.imm 0)] ++ lea .r0 .r4 Layout.oN

/-- Node `i` (`r9`, at `r0`) XORed into the authentication path's node
under the mask of `⌊capBase / 2^z⌋ + i = sibling`; then `i + 1`, with Z set
after the last. -/
def scanBody : List Instr :=
  [.dp .add .r1 .r5 (.reg .r9), .dp .eor .r1 .r1 (.reg .r3)] ++ maskZero .r1 ++
  (List.range (L.n / 4)).flatMap (fun w =>
    [.ldr .r2 .r0 (4 * w), .dp .and .r2 .r2 (.reg .r1), .ldr .r12 .r6 (4 * w),
      .dp .eor .r12 .r12 (.reg .r2), .str .r12 .r6 (4 * w)]) ++
  [.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 L.n)), .dp .add .r9 .r9 (.imm 1), .cmp .r9 (.reg .r8)]

/-- The lane at `lr` for the node `r1` of height `r0`, its message the `2n`
bytes at `r2`; then the next node, its message, the next lane, and the
count `r3` less one, with Z set after the last. -/
def nodeStep : List Instr :=
  [.ldr .r12 .r4 (var 2)] ++ setFieldR .lr (L.adrsOff + 16) .r12 ++
    [.ldr .r12 .r4 (var 3)] ++ setFieldR .lr (L.adrsOff + 20) .r12 ++
    setFieldR .lr (L.adrsOff + 24) .r0 ++ setFieldR .lr (L.adrsOff + 28) .r1 ++
    copyWords .lr L.msgOff .r2 0 (2 * L.n / 4) ++
    [.dp .add .r1 .r1 (.imm 1), .dp .add .r2 .r2 (.imm (BitVec.ofNat 32 (2 * L.n))),
      .dp .add .lr .lr (.imm (BitVec.ofNat 32 Layout.strideA)), .subs .r3 .r3 (.imm 1)]

/-- The lanes of nodes `j` to `j + 3` (`j` in `r9`) of height `z + 1`, a
lane a step. -/
def levelLanes : Prog isa :=
  .seq (.block ([.dp .add .r0 .r7 (.imm 1), .ldr .r1 .r4 (var 5), .dp .add .r1 .r1 (.reg .r9), mov .r2 .r9] ++
      mulN L.n .r2 ++ [.dp .add .r2 .r4 (.shifted .r2 .lsl 1), .dp .add .r2 .r2 (.imm (BitVec.ofNat 32 Layout.oN))] ++ lea .lr .r4 (Layout.laneA 0) ++
      [.mov .r3 (.imm 4)]))
    (.loop (.block (nodeStep L)) .ne)

/-- The output of the lane at `r1` to the node at `r0`; then both to the
next, and the count `r2` less one, with Z set after the last. -/
def outStep : List Instr :=
  copyWords .r0 0 .r1 0 (L.n / 4) ++
    [.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 L.n)), .dp .add .r1 .r1 (.imm (BitVec.ofNat 32 Layout.strideA)),
      .subs .r2 .r2 (.imm 1)]

/-- The outputs of the four `H`s to nodes `j` to `j + 3`, a lane a step;
then `j + 4`, with Z clear while it is below the height's number of nodes. -/
def levelOut : Prog isa :=
  .seq (.block ([mov .r0 .r9] ++ mulN L.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4), .dp .add .r0 .r0 (.imm (BitVec.ofNat 32 Layout.oN))] ++
      lea .r1 .r4 (Layout.laneA 0 + L.msgOff) ++ [.mov .r2 (.imm 4)]))
    (.seq (.loop (.block (outStep L)) .ne)
      (.block [.dp .add .r9 .r9 (.imm 4), .dp .sub .r0 .r9 (.reg .r8), .mov .r0 (.shifted .r0 .lsr 31),
        .cmp .r0 (.imm 0)]))

/-- Nodes `j` to `j + 3` of height `z + 1`: the lanes, four `H`s, the outputs. -/
def levelBody : Prog isa :=
  .seq (levelLanes L) (.seq (thashCall t4name t4 Layout.oA Layout.strideA (3 * L.n + 32)) (levelOut L))

/-- After the scan: the number of nodes halved, and the level from node 0. -/
def halve : List Instr := [.mov .r8 (.shifted .r8 .lsr 1), .mov .r9 (.imm 0)]

/-- After the level: the next node of the path, `z + 1` and the shifted
values with it; Z set once a single node is left. -/
def nextHeight : List Instr :=
  [.dp .add .r6 .r6 (.imm (BitVec.ofNat 32 L.n)), .dp .add .r7 .r7 (.imm 1), .mov .r10 (.shifted .r10 .lsr 1),
    .mov .r5 (.shifted .r5 .lsr 1)] ++ shiftVar ++ [.cmp .r8 (.imm 1)]

/-- Height `z`: the scan, then the nodes of height `z + 1`. -/
def heightBody : Prog isa :=
  .seq (.block scanInit)
    (.seq (.loop (.block (scanBody L)) .ne)
      (.seq (.block halve) (.seq (.loop (levelBody L t4name t4) .ne) (.block (nextHeight L)))))

/-- `levels`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def levels : Prog isa :=
  .seq (.block pro) (.seq align (.seq (.loop (heightBody L t4name t4) .ne) (.block (restoreRegs 3 saved))))

/-- A parameter of `levels`: a register or an immediate. -/
inductive Src
  | reg (r : Reg)
  | imm (v : Nat)

/-- Store `s` at `scratch + o`, through `r12`. -/
def Src.store (o : Nat) : Src → List Instr
  | .reg r => [.str r .r4 o]
  | .imm v => movI .r12 v ++ [.str .r12 .r4 o]

/-- The caller's setting of the parameters of `levels` in frame 3:
`capBase`, `adrsBase`, `type`, `kp` and `idx`, through `r12`. -/
def setParams (capBase adrsBase type kp idx : Src) : List Instr :=
  capBase.store (var 0) ++ adrsBase.store (var 1) ++ type.store (var 2) ++ kp.store (var 3) ++ idx.store (var 4)

end VG.Impl.SlhDsa.Arm.Tree
