module

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Tree

/-!
# SLH-DSA (SHAKE) on PPC64LE: FORS

`forsSign(scratch = r3, sig = r4, kp = r5)`, as on AArch64
(`Impl/SlhDsa/AArch64/Fors.lean`): it writes the FORS signature
(`fors_sign`, Algorithm 16) of the message digest `md` at `oDigest` to the
`k(1 + a)·n` bytes at `sig`, and the FORS public key it gives
(`fors_pkFromSig`, Algorithm 17), `T_k` of the `k` roots, to the `n` bytes at
`oMsg`, for the key pair `kp` of the tree whose layer (0) and tree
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

Registers (callee-saved, saved in frame 2 with the return address): `r19` =
`scratch`, `r20` = `kp`, `r21` = the tree's index (secret: read from
`oFidx`, it reaches only masks), `r23` = the tree `t`, `r24` = its
signature, `r25` = the subtree's first leaf `u·2^s`, `r26` = the leaf `j` of
the subtree, `r27` = `t·2^a`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Fors

open VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)

variable (L : Layout) (a k : Nat) (t4name levelsName : String) (t4 : Prog isa)

/-- The height of the subtrees. -/
def s : Nat := min a 9

/-- The registers saved in frame 2. -/
def saved : List Reg := [.r19, .r20, .r21, .r23, .r24, .r25, .r26, .r27]

def pro : List Instr := saveRegs 2 .r3 saved ++ [mov .r19 .r3, mov .r24 .r4, mov .r20 .r5]

/-- The indices in a group: `c` such that `c` indices span `c·a/8` whole
bytes, 4 for an even `a`, 8 for an odd one. -/
def grp : Nat := if a % 2 = 0 then 4 else 8

/-- Index `cg + j` of a group `g` of `c = grp a`: bits `(cg+j)·a` to
`(cg+j)·a + a - 1` of `md`, from the eight bytes from byte `⌊(cg+j)·a/8⌋`
(`r7` = `scratch + g·c·a/8`) read big-endian (`ldbrx`), shifted and masked
(`r12` = `2^a - 1`), to `r11 + oFidx + 8j` (`r11` = `scratch + 8cg`). -/
def index (j : Nat) : List Instr :=
  [.li .r10 (Layout.oDigest + j * a / 8), .loadRev .d .r9 .r7 .r10, .lsr .d .r9 .r9 (64 - j * a % 8 - a),
    .logic .and .r9 .r9 .r12, .store .d .r9 .r11 (Layout.oFidx + 8 * j)]

/-- A group of indices, then the next group, with `r8` = the groups left. -/
def idxGroup : List Instr :=
  (List.range (grp a)).flatMap (index a) ++
    [.addi .r7 .r7 (grp a * a / 8), .addi .r11 .r11 (8 * grp a), .subi .r8 .r8 1]

/-- The indices: `⌊k/c⌋` groups of `c = grp a`, then the last `k mod c`. -/
def indices : Prog isa :=
  .seq (.block [mov .r7 .r19, mov .r11 .r19, .li .r8 (k / grp a), .li .r12 (2 ^ a - 1)])
    (.seq (.loop (.block (idxGroup a)) (.nonzero .d .r8)) (.block ((List.range (k % grp a)).flatMap (index a))))

/-- Lane `k'`'s address for leaf `j + k'` of the subtree (`r10` its index in
the sequence of all trees' leaves) with the type `ty`. -/
def leafAdrs (ty : Nat) (k' : Nat) : List Instr :=
  setField .r19 (Layout.laneA k' + L.adrsOff + 16) ty ++ setFieldR .r19 (Layout.laneA k' + L.adrsOff + 20) .r20 ++
    setField .r19 (Layout.laneA k' + L.adrsOff + 24) 0 ++ [.addi .r11 .r10 k'] ++
    setFieldR .r19 (Layout.laneA k' + L.adrsOff + 28) .r11

/-- Lane `k'`'s private key value XORed into the signature's (at `r24`)
under the mask of `u·2^s + j + k' = index` (`r11` = `u·2^s + j`). -/
def captureSk (k' : Nat) : List Instr :=
  [.addi .r12 .r11 k', .logic .xor .r12 .r12 .r21] ++ maskZero .r12 .r8 ++
  (List.range (L.n / 8)).flatMap fun w =>
    [.load .d .r8 .r19 (Layout.laneA k' + L.msgOff + 8 * w), .logic .and .r8 .r8 .r12,
      .load .d .r7 .r24 (8 * w), .logic .xor .r7 .r7 .r8, .store .d .r7 .r24 (8 * w)]

/-- Four leaves `j` to `j + 3` of the subtree: the private key values, their
capture, the leaves to the nodes; then `j + 4`, with `r9 = 0` after the
last. -/
def leafBody : Prog isa :=
  .seq (.block ([.add .r10 .r27 .r25, .add .r10 .r10 .r26] ++
      (List.range 4).flatMap (fun k' => leafAdrs L 6 k' ++
        copyWords .r19 (Layout.laneA k' + L.msgOff) .r19 Layout.oSkSeed (L.n / 8))))
    (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.seq (.block ([.add .r11 .r25 .r26] ++ (List.range 4).flatMap (captureSk L) ++
          (List.range 4).flatMap (fun k' => setField .r19 (Layout.laneA k' + L.adrsOff + 16) 3)))
        (.seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
          (.block ([mov .r10 .r26] ++ mulN L.n .r10 .r11 ++ [.add .r10 .r10 .r19] ++
            (List.range 4).flatMap (fun k' =>
              copyWords .r10 (Layout.oN + L.n * k') .r19 (Layout.laneA k' + L.msgOff) (L.n / 8)) ++
            [.addi .r26 .r26 4, .subi .r9 .r26 (2 ^ s a)])))))

/-- The heights of the subtree from `u·2^s` (`levels` from its `2^s` leaves),
its root to the subtree roots. -/
def subtreeHeights : Prog isa :=
  .seq (.block ([.addi .r10 .r24 L.n, .add .r11 .r27 .r25] ++
      Tree.setParams (.reg .r25) (.reg .r11) (.imm 3) (.reg .r20) ++
      [mov .r3 .r19] ++ lea .r4 .r19 Layout.oN ++ movV .r5 (2 ^ s a) ++
      [.li .r6 0, mov .r7 .r10, mov .r8 .r21]))
    (.seq (.call levelsName (Tree.levels L t4name t4))
      (.block ([.lsr .d .r10 .r25 (s a)] ++ mulN L.n .r10 .r11 ++ [.add .r10 .r10 .r19] ++
        copyWords .r10 Layout.oRoots .r19 Layout.oN (L.n / 8))))

/-- A subtree: its leaves, its heights; then the next, with `r9 = 0` after
the last. -/
def subtreeBody : Prog isa :=
  .seq (.block [.li .r26 0])
    (.seq (.loop (leafBody L a t4name t4) (.nonzero .d .r9))
      (.seq (subtreeHeights L a t4name levelsName t4)
        (.block ([.addi .r25 .r25 (2 ^ s a)] ++ movV .r10 (2 ^ a) ++ [.sub .r9 .r25 .r10]))))

/-- Where the tree's root is after `topHeights`' heights: the first node, or
the first subtree root if there is one subtree. -/
def rootOff : Nat := if s a < a then Layout.oN else Layout.oRoots

/-- The heights above the subtrees (`levels` from the `2^(a-s)` subtree
roots, for `a > s`, copied to the nodes, where `levels` has room for the 8
nodes past them), and the tree's root to lane 0 of the lanes `B`. -/
def topHeights : Prog isa :=
  .seq (if s a < a then
      .seq (.block (copyWords .r19 Layout.oN .r19 Layout.oRoots (2 ^ (a - s a) * L.n / 8) ++
          [.addi .r10 .r24 (L.n + s a * L.n)] ++
          Tree.setParams (.imm 0) (.reg .r27) (.imm 3) (.reg .r20) ++
          [mov .r3 .r19] ++ lea .r4 .r19 Layout.oN ++ movV .r5 (2 ^ (a - s a)) ++
          [.li .r6 (s a), mov .r7 .r10, mov .r8 .r21]))
        (.call levelsName (Tree.levels L t4name t4))
    else .block [])
    (.block ([mov .r10 .r23] ++ mulN L.n .r10 .r11 ++ [.add .r10 .r10 .r19] ++
      copyWords .r10 (Layout.laneB 0 + L.msgOff) .r19 (rootOff a) (L.n / 8)))

/-- Tree `t`: its index, its signature zeroed, its subtrees and the heights
above them; then `t + 1`, with `r9 = 0` after the last. -/
def treeBody : Prog isa :=
  .seq (.seq (.block [.lsl .r9 .r23 3, .add .r9 .r9 .r19, .load .d .r21 .r9 Layout.oFidx])
      (.seq (zeroLoop .r24 ((a + 1) * L.n / 8)) (.block [.li .r25 0])))
    (.seq (.loop (subtreeBody L a t4name levelsName t4) (.nonzero .d .r9))
      (.seq (topHeights L a t4name levelsName t4)
        (.block ([.addi .r24 .r24 ((a + 1) * L.n)] ++ movV .r10 (2 ^ a) ++
          [.add .r27 .r27 .r10, .addi .r23 .r23 1, .subi .r9 .r23 k]))))

/-- `T_k` of the roots, with the type `FORS_ROOTS`, to `pk` (`oMsg`). -/
def pkFors : Prog isa :=
  .seq (.block (setField .r19 (Layout.laneB 0 + L.adrsOff + 16) 4 ++
      setFieldR .r19 (Layout.laneB 0 + L.adrsOff + 20) .r20 ++
      setField .r19 (Layout.laneB 0 + L.adrsOff + 24) 0 ++ setField .r19 (Layout.laneB 0 + L.adrsOff + 28) 0))
    (.seq (thashCall L t4name t4 Layout.oB Layout.strideB (L.n + 32 + k * L.n))
      (.block (copyWords .r19 Layout.oMsg .r19 (Layout.laneB 0 + L.msgOff) (L.n / 8))))

/-- `forsSign` for the FORS parameters `a` and `k`. -/
def forsSign : Prog isa :=
  .seq (.seq (.block pro) (.seq (indices a k) (.block [.li .r23 0, .li .r27 0])))
    (.seq (.loop (treeBody L a k t4name levelsName t4) (.nonzero .d .r9))
      (.seq (pkFors L k t4name t4) (.block (restoreRegs 2 saved))))

end VG.Impl.SlhDsa.PPC64LE.Fors
