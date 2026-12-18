module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Tree

/-!
# SLH-DSA on RISC-V: FORS

`forsSign(scratch = a0, sig = a1, kp = a2)`, as on AArch64
(`Impl/SlhDsa/AArch64/Fors.lean`): it writes the FORS signature
(`fors_sign`, Algorithm 16) of the message digest `md` at `oDigest` to the
`k(1 + a)·n` bytes at `sig` (at any address), and the FORS public key it
gives (`fors_pkFromSig`, Algorithm 17), `T_k` of the `k` roots, to the `n`
bytes at `oMsg`, for the key pair `kp` of the tree whose layer (0) and tree
addresses, and `PK.seed`, the caller has put in the lanes `A` and `B`. It
reads `⌈k·a / 8⌉ + 2` bytes of the digest.

It computes the `k` indices `base_2b(md, a, k)` to `oFidx` (`indices`: index
`t` is bits `t·a` to `t·a + a - 1` of `md`, most significant first, of the
three bytes from byte `⌊t·a / 8⌋`). Each tree `t` is computed as `U = 2^(a-s)`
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

Registers (callee-saved, saved in frame 2 with `ra`): `s2` = `scratch`,
`s3` = `kp`, `s4` = the tree's index (secret: read from `oFidx`, it
reaches only masks), `s5` = the tree `t`, `s6` = its signature, `s7` = the
subtree's first leaf `u·2^s`, `s8` = the leaf `j` of the subtree, `s9` =
`t·2^a`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Fors

open VG.RISCV64
open VG.Impl.SlhDsa.RISCV64.Thash4 (mov)

variable (L : Layout) (a k : Nat) (t4name t1name levelsName : String) (t4 t1 : Prog isa)

/-- The height of the subtrees. -/
def s : Nat := min a 9

/-- The registers saved in frame 2. -/
def saved : List Reg := [.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .ra]

def pro : List Instr := saveRegs 2 .a0 saved ++ [mov .s2 .a0, mov .s6 .a1, mov .s3 .a2]

/-- Index `t` (`t1` = `t·a`, the address of its slot of the indices in `t3`):
bits `t·a` to `t·a + a - 1` of `md`, the three bytes from bit `t·a` read
big-endian and shifted right by `24 - t·a mod 8 - a` (in `t4`); then the
next, with `t5` counting the indices left. -/
def index : List Instr :=
  [.shift .srl .d .t4 .t1 3, .add .t4 .t4 .s2, .load .b .t0 .t4 Layout.oDigest, .shift .sll .d .t0 .t0 16,
    .load .b .t2 .t4 (Layout.oDigest + 1), .shift .sll .d .t2 .t2 8, .logic .or .t0 .t0 .t2,
    .load .b .t2 .t4 (Layout.oDigest + 2), .logic .or .t0 .t0 .t2,
    .logicImm .and .t4 .t1 7, .li .t2 ((24 - a : Nat) : Int), .sub .t4 .t2 .t4, .shiftReg .srl .d .t0 .t0 .t4] ++
  movV .t2 (2 ^ a - 1) ++
  [.logic .and .t0 .t0 .t2, .store .d .t0 .t3 0, .addi .t3 .t3 8, .addi .t1 .t1 a, .addi .t5 .t5 (-1)]

/-- The `k` indices, in a loop (through `t0`–`t5`). -/
def indices : Prog isa :=
  .seq (.block [.li .t1 0, .addi .t3 .s2 Layout.oFidx, .li .t5 k]) (.loop (.block (index a)) (.nonzero .t5))

/-- Lane `k'`'s address for leaf `j + k'` of the subtree (`t2` its index in
the sequence of all trees' leaves) with the type `ty`. -/
def leafAdrs (ty : Nat) (k' : Nat) : List Instr :=
  setField .s2 (Layout.laneA k' + L.adrsOff + 16) ty ++ setFieldR .s2 (Layout.laneA k' + L.adrsOff + 20) .s3 ++
    setField .s2 (Layout.laneA k' + L.adrsOff + 24) 0 ++ [.addi .t3 .t2 k'] ++
    setFieldR .s2 (Layout.laneA k' + L.adrsOff + 28) .t3

/-- A lane's private key value XORed into the signature's (at `s6`) under
the mask of `u·2^s + j + k' = index` (`t1` = `u·2^s + j + k'`), the lane at
`t0`, its value at `t0 + msgOff`; then the next lane's, with `t5 = 0` after
the fourth (`t3` = `u·2^s + j`). -/
def captureSk : List Instr :=
  [.logic .xor .t4 .t1 .s4] ++ maskZero .t4 .t5 ++
  (List.range (L.n / 8)).flatMap (fun w =>
    (.load .d .t6 .t0 (L.msgOff + 8 * w) : Instr) :: xorMaskedU .s6 (8 * w) .t6 .t4) ++
  [.addi .t1 .t1 1, .addi .t0 .t0 Layout.strideA, .sub .t5 .t1 .t3, .addi .t5 .t5 (-4)]

/-- The four lanes' captures, in a loop: `t3 = u·2^s + j`, lane 0's index
`t1 = t3` and its address `t0`. -/
def caps : Prog isa :=
  .seq (.block [.add .t3 .s7 .s8, mov .t1 .t3, .addi .t0 .s2 (Layout.laneA 0)])
    (.loop (.block (captureSk L)) (.nonzero .t5))

/-- Four leaves `j` to `j + 3` of the subtree: the private key values, their
capture, the leaves to the nodes; then `j + 4`, with `t0 = 0` after the
last. -/
def leafBody : Prog isa :=
  .seq (.block ([.add .t2 .s9 .s7, .add .t2 .t2 .s8] ++
      (List.range 4).flatMap (fun k' => leafAdrs L 6 k' ++
        copyWords .s2 (Layout.laneA k' + L.msgOff) .s2 Layout.oSkSeed (L.n / 8))))
    (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.seq (.seq (caps L)
          (.block ((List.range 4).flatMap (fun k' => setField .s2 (Layout.laneA k' + L.adrsOff + 16) 3))))
        (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
          (.block ([mov .t2 .s8] ++ mulN L.n .t2 .t3 ++ [.add .t2 .t2 .s2] ++ lea .t3 .t2 Layout.oN ++
            (List.range 4).flatMap (fun k' =>
              copyWords .t3 (L.n * k') .s2 (Layout.laneA k' + L.msgOff) (L.n / 8)) ++
            [.addi .s8 .s8 4, .addi .t0 .s8 (-((2 ^ s a : Nat) : Int))])))))

/-- The heights of the subtree from `u·2^s` (`levels` from its `2^s` leaves),
its root to the subtree roots. -/
def subtreeHeights : Prog isa :=
  .seq (.block ([.addi .t2 .s6 L.n, .add .t3 .s9 .s7] ++
      Tree.setParams (.reg .s7) (.reg .t3) (.imm 3) (.reg .s3) ++
      [mov .a0 .s2] ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ s a) ++
      [.li .a3 0, mov .a4 .t2, mov .a5 .s4]))
    (.seq (.call levelsName (Tree.levels L t4name t4))
      (.block ([.shift .srl .d .t2 .s7 (s a)] ++ mulN L.n .t2 .t3 ++ [.add .t2 .t2 .s2] ++
        lea .t3 .t2 Layout.oRoots ++ lea .t4 .s2 Layout.oN ++ copyWords .t3 0 .t4 0 (L.n / 8))))

/-- A subtree: its leaves, its heights; then the next, with `t0 = 0` after
the last. -/
def subtreeBody : Prog isa :=
  .seq (.block [.li .s8 0])
    (.seq (.loop (leafBody L a t4name t4) (.nonzero .t0))
      (.seq (subtreeHeights L a t4name levelsName t4)
        (.block ([.addi .s7 .s7 (2 ^ s a)] ++ movV .t2 (2 ^ a) ++ [.sub .t0 .s7 .t2]))))

/-- Where the tree's root is after `topHeights`' heights: the first node, or
the first subtree root if there is one subtree. -/
def rootOff : Nat := if s a < a then Layout.oN else Layout.oRoots

/-- The doublewords from `t4` on copied to `t3` on until `t3 = t5`, in a loop
through `t6` (both 8-byte aligned). -/
def copyLoopW : Prog isa :=
  .loop (.block [.load .d .t6 .t4 0, .store .d .t6 .t3 0, .addi .t4 .t4 8, .addi .t3 .t3 8]) (.ne .t3 .t5)

/-- The heights above the subtrees (`levels` from the `2^(a-s)` subtree
roots, for `a > s`, copied to the nodes, where `levels` has room for the 8
nodes past them), and the tree's root to lane 0 of the lanes `B`. -/
def topHeights : Prog isa :=
  .seq (if s a < a then
      .seq (.seq (.block (lea .t3 .s2 Layout.oN ++ lea .t4 .s2 Layout.oRoots ++ lea .t5 .t3 (2 ^ (a - s a) * L.n)))
          (.seq copyLoopW
            (.block ([.addi .t2 .s6 (L.n + s a * L.n)] ++
              Tree.setParams (.imm 0) (.reg .s9) (.imm 3) (.reg .s3) ++
              [mov .a0 .s2] ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ (a - s a)) ++
              [.li .a3 (s a), mov .a4 .t2, mov .a5 .s4]))))
        (.call levelsName (Tree.levels L t4name t4))
    else .block [])
    (.block ([mov .t2 .s5] ++ mulN L.n .t2 .t3 ++ [.add .t2 .t2 .s2] ++
      lea .t3 .t2 (Layout.laneB 0 + L.msgOff) ++ lea .t4 .s2 (rootOff a) ++ copyWords .t3 0 .t4 0 (L.n / 8)))

/-- Tree `t`'s start: its index to `s4`, its signature zeroed (a byte at a
time in a loop, through `a5` and `t0`), and `s7 ← 0`, for `n`-byte
values. -/
def treeStart (n : Nat) : Prog isa :=
  .seq (.block [.shift .sll .d .t0 .s5 3, .add .t0 .t0 .s2, .load .d .s4 .t0 Layout.oFidx])
    (.seq (zeroBytesL .s6 .a5 .t0 ((a + 1) * n)) (.block [.li .s7 0]))

/-- Tree `t`: its start, its subtrees and the heights above them; then
`t + 1`, with `t0 = 0` after the last. -/
def treeBody : Prog isa :=
  .seq (treeStart a L.n)
    (.seq (.loop (subtreeBody L a t4name levelsName t4) (.nonzero .t0))
      (.seq (topHeights L a t4name levelsName t4)
        (.block (lea .t2 .s6 ((a + 1) * L.n) ++ [mov .s6 .t2] ++ movV .t2 (2 ^ a) ++
          [.add .s9 .s9 .t2, .addi .s5 .s5 1, .addi .t0 .s5 (-(k : Int))]))))

/-- `T_k` of the roots, with the type `FORS_ROOTS`, to `pk` (`oMsg`): one
lane, by the single-lane `thash` (`t1`). -/
def pkFors : Prog isa :=
  .seq (.block (lea .t2 .s2 (Layout.laneB 0 + L.adrsOff) ++ setField .t2 16 4 ++
      setFieldR .t2 20 .s3 ++ setField .t2 24 0 ++ setField .t2 28 0))
    (.seq (thashCall L t1name t1 Layout.oB Layout.strideB (L.n + 32 + k * L.n))
      (.block (lea .t2 .s2 (Layout.laneB 0 + L.msgOff) ++ copyWords .s2 Layout.oMsg .t2 0 (L.n / 8))))

/-- `forsSign` for the FORS parameters `a` and `k`. -/
def forsSign : Prog isa :=
  .seq (.seq (.block pro) (.seq (indices a k) (.block [.li .s5 0, .li .s9 0])))
    (.seq (.loop (treeBody L a k t4name levelsName t4) (.nonzero .t0))
      (.seq (pkFors L k t1name t1) (.block (restoreRegs 2 saved))))

end VG.Impl.SlhDsa.RISCV64.Fors
