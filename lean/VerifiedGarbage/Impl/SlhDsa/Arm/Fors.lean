module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Tree
public import VerifiedGarbage.Impl.Words.Arm

/-!
# SLH-DSA on ARMv7: FORS

`forsSign(scratch = r0, sig = r1, kp = r2)`, as on AArch64
(`Impl/SlhDsa/AArch64/Fors.lean`): it writes the FORS signature
(`fors_sign`, Algorithm 16) of the message digest `md` at `oDigest` to the
`k(1 + a)·n` bytes at `sig`, and the FORS public key it gives
(`fors_pkFromSig`, Algorithm 17), `T_k` of the `k` roots, to the `n` bytes at
`oMsg`, for the key pair `kp` of the tree whose layer (0) and tree
addresses, and `PK.seed`, the caller has put in the lanes `A` and `B`. It
reads the digest's first 64 bytes at most.

It computes the `k` indices `base_2b(md, a, k)` to `oFidx` (`indices`: index
`t` is bits `t·a` to `t·a + a - 1` of `md`, most significant first, of the
three bytes from byte `⌊t·a / 8⌋`), in a loop of `⌈k / g⌉` steps of
`g = grp a` indices, whose `g·a` bits are whole bytes: the model has no
shift by a register, so each step's shifts are immediates, the same for
every step. The last step may write up to `g - 1` slots past the `k`th,
which nothing reads. Each tree `t` is computed as `U = 2^(a-s)`
subtrees of height `s = min(a, 9)`, so that the nodes of one fit at `oN`:
for each, its leaves four at a time, each `F` of the private key value
`PRF(PK.seed, SK.seed, ADRS)` (`fors_skGen` and `fors_node`, Algorithms 14
and 15), the private key value of the tree's index XORed into the
signature's under a mask; then its heights (`levels`), its root to the
subtree roots at `oRoots`; then, if `U > 1`, the heights of the tree over the
subtree roots, copied to `oN`. Every node of the authentication path is in
one of them, which XORs it into the signature's, zeroed before the tree. The
root goes to lane 0 of the lanes `B`, as the `t`-th string of `T_k`'s
message; after the last tree, its address gets the type `FORS_ROOTS` and
`T_k` gives the public key.

Registers (callee-saved, saved in frame 2 with `lr`): `r4` = `scratch`,
`r5` = `kp`, `r6` = the tree's index (secret: read from `oFidx`, it reaches
only masks), `r7` = the tree `t`, `r8` = its signature, `r9` = the subtree's
first leaf `u·2^s`, `r10` = the leaf `j` of the subtree, `r11` = `t·2^a`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Fors

open VG.Arm

variable (L : Layout) (a k : Nat) (t4name levelsName : String) (t4 : Prog isa)

/-- The height of the subtrees. -/
def s : Nat := min a 9

/-- The registers saved in frame 2. -/
def saved : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr]

def pro : List Instr := saveRegs 2 .r0 saved ++ [mov .r4 .r0, mov .r8 .r1, mov .r5 .r2]

/-- How many indices a step of `indices` computes: the fewest whose
`g·a` bits are whole bytes (4 for `a` 6 or 14, 2 for `a = 12`). -/
def grp : Nat := if a % 8 = 0 then 1 else if a % 4 = 0 then 2 else if a % 2 = 0 then 4 else 8

/-- Index `j` of a step, from the step's first byte of `md` at `r2`, to
slot `j` from `r3`: bits `j·a` to `j·a + a - 1` from `r2`, of the three bytes
from byte `⌊j·a / 8⌋`, as a 24-bit number shifted left to drop the bits
before them, then right to drop those after them. -/
def index (j : Nat) : List Instr :=
  let o := j * a / 8
  [.ldrb .r0 .r2 o, .ldrb .r1 .r2 (o + 1), .mov .r0 (.shifted .r0 .lsl 16),
    .dp .orr .r0 .r0 (.shifted .r1 .lsl 8), .ldrb .r1 .r2 (o + 2), .dp .orr .r0 .r0 (.reg .r1),
    .mov .r0 (.shifted .r0 .lsl (8 + j * a % 8)), .mov .r0 (.shifted .r0 .lsr (32 - a)),
    .str .r0 .r3 (4 * j)]

/-- A step: `grp a` indices; then `r2` past their `grp a · a / 8` bytes,
`r3` past their slots, and the count `r12` less one, with Z set after the
last. -/
def idxStep : List Instr :=
  (List.range (grp a)).flatMap (index a) ++
    [.dp .add .r2 .r2 (.imm (BitVec.ofNat 32 (grp a * a / 8))), .dp .add .r3 .r3 (.imm (BitVec.ofNat 32 (4 * grp a))),
      .subs .r12 .r12 (.imm 1)]

/-- The indices: `⌈k / grp a⌉` steps from the digest and the first slot
(`r2`, `r3`, through `r12`), so up to `grp a - 1` slots past the `k`th, which
nothing reads (`oFidx` has room for 40). -/
def indices : Prog isa :=
  .seq (.block (lea .r2 .r4 Layout.oDigest ++ lea .r3 .r4 Layout.oFidx ++
      [.mov .r12 (.imm (BitVec.ofNat 32 ((k + grp a - 1) / grp a)))]))
    (.loop (.block (idxStep a)) .ne)

/-- The lane at `r2`'s address for leaf `r0` of the sequence of all trees'
leaves, with the type `PRF`, and its message `SK.seed`; then `r0` to the
next leaf, `r2` to the next lane, and the count `r3` less one, with Z set
after the last. -/
def setupStep : List Instr :=
  setField .r2 (L.adrsOff + 16) 6 ++ setFieldR .r2 (L.adrsOff + 20) .r5 ++ setField .r2 (L.adrsOff + 24) 0 ++
    setFieldR .r2 (L.adrsOff + 28) .r0 ++ copyWords .r2 L.msgOff .r4 Layout.oSkSeed (L.n / 4) ++
    [.dp .add .r0 .r0 (.imm 1), .dp .add .r2 .r2 (.imm (BitVec.ofNat 32 Layout.strideA)), .subs .r3 .r3 (.imm 1)]

/-- The private key value of the lane at `lr`, leaf `r1 = u·2^s + j + k'` of
the tree, XORed into the signature's (at `r8`) under the mask of
`r1 = index`, and the lane's type `FORS_TREE`; then the next leaf and lane,
and the count `r0` less one, with Z set after the last. -/
def capStep : List Instr :=
  [.dp .eor .r2 .r1 (.reg .r6)] ++ maskZero .r2 ++
  ((List.range (L.n / 4)).flatMap fun w =>
    [.ldr .r3 .lr (L.msgOff + 4 * w), .dp .and .r3 .r3 (.reg .r2),
      .ldr .r12 .r8 (4 * w), .dp .eor .r12 .r12 (.reg .r3), .str .r12 .r8 (4 * w)]) ++
  setField .lr (L.adrsOff + 16) 3 ++
  [.dp .add .r1 .r1 (.imm 1), .dp .add .lr .lr (.imm (BitVec.ofNat 32 Layout.strideA)), .subs .r0 .r0 (.imm 1)]

/-- The leaf of the lane at `r1` to the node at `r0`; then both to the next,
and the count `r2` less one, with Z set after the last. -/
def outStep : List Instr :=
  copyWords .r0 0 .r1 0 (L.n / 4) ++
    [.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 L.n)), .dp .add .r1 .r1 (.imm (BitVec.ofNat 32 Layout.strideA)),
      .subs .r2 .r2 (.imm 1)]

/-- Four leaves `j` to `j + 3` of the subtree, a lane a step: the private key
values, their capture, the leaves to the nodes; then `j + 4`, with Z set after
the last. -/
def leafBody : Prog isa :=
  .seq (.seq (.block ([.dp .add .r0 .r11 (.reg .r9), .dp .add .r0 .r0 (.reg .r10)] ++ lea .r2 .r4 (Layout.laneA 0) ++
      [.mov .r3 (.imm 4)])) (.loop (.block (setupStep L)) .ne))
    (.seq (thashCall t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.seq (.seq (.block ([.dp .add .r1 .r9 (.reg .r10)] ++ lea .lr .r4 (Layout.laneA 0) ++ [.mov .r0 (.imm 4)]))
          (.loop (.block (capStep L)) .ne))
        (.seq (thashCall t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
          (.seq (.block ([mov .r0 .r10] ++ mulN L.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++ addI .r0 Layout.oN .r1 ++
              lea .r1 .r4 (Layout.laneA 0 + L.msgOff) ++ [.mov .r2 (.imm 4)]))
            (.seq (.loop (.block (outStep L)) .ne)
              (.block ([.dp .add .r10 .r10 (.imm 4)] ++ subsI .r1 .r10 (2 ^ s a) .r2)))))))

/-- The heights of the subtree from `u·2^s` (`levels` from its `2^s` leaves),
its root to the subtree roots. -/
def subtreeHeights : Prog isa :=
  .seq (.block ([.dp .add .r3 .r8 (.imm (BitVec.ofNat 32 L.n)), .dp .add .r0 .r11 (.reg .r9)] ++
      Tree.setParams (.reg .r9) (.reg .r0) (.imm 3) (.reg .r5) (.reg .r6) ++
      [mov .r0 .r4] ++ movI .r1 (2 ^ s a) ++ [.mov .r2 (.imm 0)]))
    (.seq (.call levelsName (Tree.levels L t4name t4))
      (.block ([.mov .r0 (.shifted .r9 .lsr (s a))] ++ mulN L.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++
        addI .r0 Layout.oRoots .r1 ++ lea .r1 .r4 Layout.oN ++ copyWords .r0 0 .r1 0 (L.n / 4))))

/-- A subtree: its leaves, its heights; then the next, with Z set after the
last. -/
def subtreeBody : Prog isa :=
  .seq (.block [.mov .r10 (.imm 0)])
    (.seq (.loop (leafBody L a t4name t4) .ne)
      (.seq (subtreeHeights L a t4name levelsName t4)
        (.block (addI .r9 (2 ^ s a) .r0 ++ subsI .r0 .r9 (2 ^ a) .r1))))

/-- Where the tree's root is after `topHeights`' heights: the first node, or
the first subtree root if there is one subtree. -/
def rootOff : Nat := if s a < a then Layout.oN else Layout.oRoots

/-- A word copied from `r0` to `r1` through `r12`, the pointers moved past
it, and the count `r3` less one, with Z set after the last. -/
def copyStep : List Instr :=
  [.ldr .r12 .r0 0, .str .r12 .r1 0] ++
    [.dp .add .r0 .r0 (.imm 4), .dp .add .r1 .r1 (.imm 4), .subs .r3 .r3 (.imm 1)]

/-- `w > 0` words copied from `r0` to `r1`, a word a step. -/
def copyLoop (w : Nat) : Prog isa :=
  .seq (.block (movI .r3 w)) (.loop (.block copyStep) .ne)

/-- The arguments of `levels` above the subtrees, once their roots are at the
nodes. -/
def topArgs : List Instr :=
  [mov .r3 .r8] ++ addI .r3 (L.n + s a * L.n) .r12 ++
    Tree.setParams (.imm 0) (.reg .r11) (.imm 3) (.reg .r5) (.reg .r6) ++
    [mov .r0 .r4] ++ movI .r1 (2 ^ (a - s a)) ++ movI .r2 (s a)

/-- The subtree roots copied to the nodes (by `copyLoop`, where `levels`
has room for the 8 nodes past them), and `levels`' arguments. -/
def topA : Prog isa :=
  .seq (.block (lea .r0 .r4 Layout.oRoots ++ lea .r1 .r4 Layout.oN))
    (.seq (copyLoop (2 ^ (a - s a) * L.n / 4)) (.block (topArgs L a)))

/-- The heights above the subtrees (`levels` from the `2^(a-s)` subtree
roots, for `a > s`), and the tree's root to lane 0 of the lanes `B`. -/
def topHeights : Prog isa :=
  .seq (if s a < a then .seq (topA L a) (.call levelsName (Tree.levels L t4name t4)) else .block [])
    (.block ([mov .r0 .r7] ++ mulN L.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++
      addI .r0 (Layout.laneB 0 + L.msgOff) .r1 ++ lea .r1 .r4 (rootOff a) ++ copyWords .r0 0 .r1 0 (L.n / 4)))

/-- Tree `t`: its index, its signature zeroed, its subtrees and the heights
above them; then `t + 1`, with Z set after the last. -/
def treeBody : Prog isa :=
  .seq (.seq (.block [.dp .add .r0 .r4 (.shifted .r7 .lsl 2), .ldr .r6 .r0 Layout.oFidx, mov .r0 .r8])
      (.seq (Impl.Words.Arm.zeroLoop .r12 .r0 .r1 (L.n / 4) (a + 1)) (.block [.mov .r9 (.imm 0)])))
    (.seq (.loop (subtreeBody L a t4name levelsName t4) .ne)
      (.seq (topHeights L a t4name levelsName t4)
        (.block (addI .r8 ((a + 1) * L.n) .r0 ++ addI .r11 (2 ^ a) .r0 ++
          [.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm (BitVec.ofNat 32 k))]))))

/-- `T_k` of the roots, with the type `FORS_ROOTS`, in lane 0 of `B` alone, to
`pk` (`oMsg`), through `r1`, lane 0 of `B`'s address. -/
def pkFors : Prog isa :=
  .seq (.block (lea .r1 .r4 (Layout.laneB 0) ++ setField .r1 (L.adrsOff + 16) 4 ++
      setFieldR .r1 (L.adrsOff + 20) .r5 ++ setField .r1 (L.adrsOff + 24) 0 ++ setField .r1 (L.adrsOff + 28) 0))
    (.seq (thashCall t4name t4 Layout.oB Layout.strideB (L.n + 32 + k * L.n) 1)
      (.block (lea .r0 .r4 (Layout.laneB 0 + L.msgOff) ++ copyWords .r4 Layout.oMsg .r0 0 (L.n / 4))))

/-- `forsSign` for the FORS parameters `a` and `k`. -/
def forsSign : Prog isa :=
  .seq (.seq (.block pro) (.seq (indices a k) (.block [.mov .r7 (.imm 0), .mov .r11 (.imm 0)])))
    (.seq (.loop (treeBody L a k t4name levelsName t4) .ne)
      (.seq (pkFors L k t4name t4) (.block (restoreRegs 2 saved))))

end VG.Impl.SlhDsa.Arm.Fors
