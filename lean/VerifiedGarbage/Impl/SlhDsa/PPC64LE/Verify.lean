module

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Shake

/-!
# SLH-DSA (SHAKE) on PPC64LE: verification

As on AArch64 (`Impl/SlhDsa/AArch64/Verify.lean`). Every input of
verification is public, so its code may branch on them.

* `forsPk(scratch = r3, sig = r4, kp = r5)` writes the FORS public key the
  FORS signature at `sig` of the message digest `md` at `oDigest` gives
  (`fors_pkFromSig`, Algorithm 17) to the `n` bytes at `oMsg`, for the
  key pair `kp` of the tree whose layer and tree addresses, and `PK.seed`,
  the caller has put in the lanes. It computes the indices (`Fors.indices`),
  then the roots of four trees at a time (a last group repeats the last
  tree): each lane the leaf `F` of its private key value, then `a` `H`s up its
  authentication path, the node first or second as the index's bit says;
  each root to lane 0 of `B`, and `T_k` of them (`Fors.pkFors`).
* `xmssPk(scratch = r3, idx = r4, sig = r5, h′ = r6)` writes the root the XMSS
  signature at `sig` of the `n` bytes at `oMsg` by the key pair `idx` gives
  (`xmss_pkFromSig`, Algorithm 11) to `oMsg`: the digits of
  `msg` (`Xmss.digits`), the chains in the order of their digits
  (`permTable`), the ends of its WOTS⁺ chains four at a time in that order (a
  last group repeats the last chain), each lane running from step `digit` to 14,
  its value put back after every earlier step of the group (`wots_pkFromSig`,
  Algorithm 8); `T_len` of them in lane 0 of `B`; then `h′` `H`s up the
  authentication path, in lane 0 of `A`. These two hash lane 0 alone
  (`Fns.t1`). Its code depends on the parameter set only through `n` and
  `len`, as it takes the tree's height `h′` as an argument, so the parameter
  sets of one `n` share it (`vg_slhdsa_shake_xmsspk_n16`).
* `verify(pk = r3, msg = r4, msg_len = r5, ctx = r6, ctx_len = r7,
  sig = r8, sig_len = r9, scratch = r10) -> r3` (`slh_verify`, Algorithm 24,
  and `slh_verify_internal`, Algorithm 20): 0 at once if `ctx_len ≥ 256` or
  `sig_len` is not the length of a signature; otherwise, as signing, the
  digest, `forsPk`, then `xmssPk` for each layer, and 1 if the last root is
  `PK.root`, 0 if not (computed without a branch).

Each lane's index in its tree, at the height being computed, is kept in a
register and shifted by one at each height: in `forsPk`, `r24`–`r27` for
the four lanes; in `xmssPk`, `r26`.

Registers (callee-saved, saved with the return address): `forsPk` (frame
2): `r19` = `scratch`, `r20` = `kp`, `r21` = `sig`, `r22` = the first tree
of the group, `r23` = the height, `r24`–`r27` the lanes' indices; `xmssPk`
(frame 1): `r19` = `scratch`, `r20` = `idx`, `r21` = `sig`, `r27` = `h′`, `r22` = the
first chain of the group, `r23` = the step, `r24` = the first step of the
group, `r25` = the height, `r26` = `⌊idx / 2^z⌋`; `verify` (at `oTop`): as
signing's, with `sig` in `r24`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Verify

open VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.PPC64LE.Shake (Fns hashM' piece parseIdx treeLanes seedLanes xmssCode layout topSaved)

variable (p : Params) (f : Fns)

/-! ## `forsPk` -/

section Fors

/-- The registers saved in frame 2. -/
def fsaved : List Reg := [.r19, .r20, .r21, .r22, .r23, .r24, .r25, .r26, .r27]

def fpro : List Instr := saveRegs 2 .r3 fsaved ++ [mov .r19 .r3, mov .r21 .r4, mov .r20 .r5]

/-- Lane `k`'s index register. -/
def idxReg (k' : Nat) : Reg := [Reg.r24, .r25, .r26, .r27].getD k' .r24

/-- Lane `k`'s tree `t = min(t₀ + k, k - 1)` in `r10`. -/
def treeT (k' : Nat) : List Instr :=
  [.addi .r10 .r22 k'] ++ movV .r8 (p.k - 1) ++
  -- `r8 = 1` iff `t > k - 1`, i.e. `t ≥ k` (only in a last group); then
  -- `t ← t - r8·(t - (k - 1))`, `t - (k - 1)` being at most 3
  [.sub .r8 .r8 .r10, .lsr .d .r8 .r8 63, .subi .r7 .r10 (p.k - 1), .li .r6 0,
    .sub .r6 .r6 .r8, .logic .and .r7 .r7 .r6, .sub .r10 .r10 .r7]

/-- The signature of lane `k`'s tree in `r12`: `sig + t·(a + 1)·n`. -/
def treeSig : List Instr := movV .r8 ((p.a + 1) * p.n) ++ [.mul .r12 .r10 .r8, .add .r12 .r12 .r21]

/-- The leaves: each lane's index `t·2^a + index` (to its register), its
address (type `FORS_TREE`, `kp`, height 0, tree index its leaf), its
message the private key value, one `F`. -/
def forsLeaves : Prog isa :=
  .seq (.block ((List.range 4).flatMap fun k' => treeT p k' ++
      [.lsl .r11 .r10 3, .add .r11 .r11 .r19, .load .d .r11 .r11 Layout.oFidx, .lsl .r8 .r10 p.a,
        .add (idxReg k') .r11 .r8] ++ treeSig p ++
      setField .r19 (Layout.laneA k' + (layout p).adrsOff + 16) 3 ++
      setFieldR .r19 (Layout.laneA k' + (layout p).adrsOff + 20) .r20 ++
      setField .r19 (Layout.laneA k' + (layout p).adrsOff + 24) 0 ++
      setFieldR .r19 (Layout.laneA k' + (layout p).adrsOff + 28) (idxReg k') ++
      copyWords .r19 (Layout.laneA k' + (layout p).msgOff) .r12 0 (p.n / 8)))
    (thashCall (layout p) f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32))

/-- Lane `k`'s message at height `z` (`r23`): its node, and the
authentication path's node `z` (at `r12 + n + z·n`), in the order the bit of
its index says; and its address's height `z + 1` and tree index, its index
shifted by one. -/
def forsUpLane (k' : Nat) : Prog isa :=
  .seq (.block (treeT p k' ++ treeSig p ++ [mov .r8 .r23] ++ mulN p.n .r8 .r7 ++
      [.add .r12 .r12 .r8, .addi .r12 .r12 p.n, .li .r9 1, .logic .and .r9 (idxReg k') .r9]))
    (.seq (.ite (.zero .d .r9)
        (.block (copyWords .r19 (Layout.laneA k' + (layout p).msgOff + p.n) .r12 0 (p.n / 8)))
        (.block (copyWords .r19 (Layout.laneA k' + (layout p).msgOff + p.n) .r19 (Layout.laneA k' + (layout p).msgOff) (p.n / 8) ++
          copyWords .r19 (Layout.laneA k' + (layout p).msgOff) .r12 0 (p.n / 8))))
      (.block ([.lsr .d (idxReg k') (idxReg k') 1, .addi .r10 .r23 1] ++
        setFieldR .r19 (Layout.laneA k' + (layout p).adrsOff + 24) .r10 ++
        setFieldR .r19 (Layout.laneA k' + (layout p).adrsOff + 28) (idxReg k'))))

/-- Height `z` of the group: the lanes, four `H`s; then `z + 1`, with
`r9 = 0` after the last. -/
def forsUp : Prog isa :=
  .seq (forsUpLane p 0) (.seq (forsUpLane p 1) (.seq (forsUpLane p 2) (.seq (forsUpLane p 3)
    (.seq (thashCall (layout p) f.t4name f.t4 Layout.oA Layout.strideA (3 * p.n + 32))
      (.block [.addi .r23 .r23 1, .subi .r9 .r23 p.a])))))

/-- A group of four trees: the leaves, the heights, each lane's root to lane
0 of `B` at `t·n`; then `t₀ + 4`, with `r9 = 1` while it is below `k`. -/
def forsGroup : Prog isa :=
  .seq (forsLeaves p f)
    (.seq (.block [.li .r23 0])
      (.seq (.loop (forsUp p f) (.nonzero .d .r9))
        (.block ((List.range 4).flatMap (fun k' => treeT p k' ++ [mov .r11 .r10] ++ mulN p.n .r11 .r8 ++
            [.add .r11 .r11 .r19] ++
            copyWords .r11 (Layout.laneB 0 + (layout p).msgOff) .r19 (Layout.laneA k' + (layout p).msgOff) (p.n / 8)) ++
          [.addi .r22 .r22 4, .subi .r9 .r22 p.k, .lsr .d .r9 .r9 63]))))

/-- `forsPk` for `p`. -/
def forsPk : Prog isa :=
  .seq (.seq (.block fpro) (.seq (Fors.indices p.a p.k) (.block [.li .r22 0])))
    (.seq (.loop (forsGroup p f) (.nonzero .d .r9))
      (.seq (Fors.pkFors (layout p) p.k f.t4name f.t4) (.block (restoreRegs 2 fsaved))))

end Fors

/-! ## `xmssPk` -/

section Xmss

/-- The registers saved in frame 1. -/
def xsaved : List Reg := [.r19, .r20, .r21, .r22, .r23, .r24, .r25, .r26, .r27]

def xpro : List Instr := saveRegs 1 .r3 xsaved ++ [mov .r19 .r3, mov .r20 .r4, mov .r21 .r5, mov .r27 .r6]

/-- The chains in the order of their digits, a byte each, in frame 2 (that
of `forsPk`, which is not running). -/
def oPerm : Nat := Layout.oFrame 2

/-- Sixteen byte counters in frame 2, past all 67 possible chain indices. -/
def oCount : Nat := oPerm + 80

/-- The public digit of chain `r10` to `r11`, then its bucket's cursor to
`r7`, the counter's address in `r8`. -/
def key : List Instr := [.add .r11 .r19 .r10, .lbz .r11 .r11 Layout.oDigits]
def cursor : List Instr := [.add .r8 .r19 .r11, .lbz .r7 .r8 oCount]

/-- In the second pass, the chain to its place before the cursor moves on. -/
def emitIndex : List Instr := [.add .r12 .r19 .r7, .stb .r10 .r12 oPerm]

/-- The cursor moves on; then `c + 1`, with `r9 = 0` after the last chain. -/
def advance : List Instr :=
  [.addi .r7 .r7 1, .stb .r7 .r8 oCount, .addi .r10 .r10 1, .subi .r9 .r10 p.len]

def scanStep (scatter : Bool) : Prog isa :=
  .seq (.block key) (.seq (.block cursor) (.seq (.block (if scatter then emitIndex else [])) (.block (advance p))))

/-- Replace the counts with exclusive prefix sums (in `r12`). -/
def prefixStep : List Instr :=
  [.add .r8 .r19 .r10, .lbz .r7 .r8 oCount, .stb .r12 .r8 oCount, .add .r12 .r12 .r7,
    .addi .r10 .r10 1, .subi .r9 .r10 16]

def clearCounts : List Instr :=
  [.li .r10 0, .store .d .r10 .r19 oCount, .store .d .r10 .r19 (oCount + 8)]

/-- Stable counting sort on the sixteen public WOTS⁺ digits: count each
digit's chains, replace the counts by where each digit's chains start, then
write each chain at its digit's cursor. -/
def sortChains : Prog isa :=
  .seq (.block clearCounts)
    (.seq (.loop (scanStep p false) (.nonzero .d .r9))
      (.seq (.block [.li .r10 0, .li .r12 0])
        (.seq (.loop (.block prefixStep) (.nonzero .d .r9))
          (.seq (.block [.li .r10 0]) (.loop (scanStep p true) (.nonzero .d .r9))))))

/-- Every supported chain count is 3 modulo 4: the last index once more, so
that all four lanes of every group, the last too, read at a fixed offset. -/
def repeatLast : List Instr :=
  [.lbz .r11 .r19 (oPerm + (p.len - 1)), .stb .r11 .r19 (oPerm + p.len)]

/-- The table: the chains in the order of their digits, so that the four
chains of a group have digits close together and its steps, from the least
of them, are few. -/
def permTable : Prog isa := .seq (sortChains p) (.block (repeatLast p))

/-- Lane `k`'s chain `c`, the table's entry `c₀ + k`, in `r10`. -/
def chainIdx (k' : Nat) : List Instr :=
  [.add .r10 .r19 .r22, .lbz .r10 .r10 (oPerm + k')]

/-- Chain `c`'s (`r10`) digit in `r11`. -/
def chainDig : List Instr := [.add .r11 .r19 .r10, .lbz .r11 .r11 Layout.oDigits]

/-- Lane `k`'s chain `c` in `r10` and its digit in `r11`. -/
def chainOf (k' : Nat) : List Instr := chainIdx k' ++ chainDig

/-- `r12 ← sig + c·n`, chain `c`'s signature value. -/
def chainSig : List Instr := [mov .r12 .r10] ++ mulN p.n .r12 .r8 ++ [.add .r12 .r12 .r21]

/-- The group's lanes: address (type `WOTS_HASH`, key pair `idx`, chain `c`),
message chain `c`'s signature value; the group's first step, the least of
its digits, to `r24`. -/
def chainLanes : List Instr :=
  [.li .r24 15] ++
  (List.range 4).flatMap fun k' => chainOf k' ++
    setField .r19 (Layout.laneA k' + (layout p).adrsOff + 16) 0 ++
    setFieldR .r19 (Layout.laneA k' + (layout p).adrsOff + 20) .r20 ++
    setFieldR .r19 (Layout.laneA k' + (layout p).adrsOff + 24) .r10 ++ chainSig p ++
    copyWords .r19 (Layout.laneA k' + (layout p).msgOff) .r12 0 (p.n / 8) ++
    -- `r24 ← min(r24, digit)`
    [.sub .r8 .r24 .r11, .lsr .d .r8 .r8 63, .li .r6 0, .sub .r6 .r6 .r8,
      .logic .xor .r8 .r11 .r24, .logic .and .r8 .r8 .r6, .logic .xor .r24 .r8 .r11]

/-- After step `j` (`r23`) of the group, each lane whose digit is above `j`
gets its signature value back. -/
def restoreLane (k' : Nat) : Prog isa :=
  .seq (.block (chainOf k' ++ [.sub .r8 .r23 .r11, .lsr .d .r8 .r8 63]))
    (.ite (.zero .d .r8) (.block [])
      (.block (chainSig p ++ copyWords .r19 (Layout.laneA k' + (layout p).msgOff) .r12 0 (p.n / 8))))

/-- Step `j` of the group: the hash addresses `j`, four `F`s, the lanes not
yet started put back; then `j + 1`, with `r9 = 0` after step 14. -/
def stepBody : Prog isa :=
  .seq (.block ((List.range 4).flatMap fun k' => setFieldR .r19 (Layout.laneA k' + (layout p).adrsOff + 28) .r23))
    (.seq (thashCall (layout p) f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32))
      (.seq (restoreLane p 0) (.seq (restoreLane p 1) (.seq (restoreLane p 2) (.seq (restoreLane p 3)
        (.block [.addi .r23 .r23 1, .subi .r9 .r23 15]))))))

/-- A group of four chains: the lanes, the steps from the least digit, the
ends to lane 0 of `B` at `c·n`; then `c₀ + 4`, with `r9 = 1` while it is
below `len`. -/
def chainGroup : Prog isa :=
  .seq (.block (chainLanes p))
    (.seq (.block [mov .r23 .r24, .subi .r9 .r24 15])
      (.seq (.ite (.zero .d .r9) (.block []) (.loop (stepBody p f) (.nonzero .d .r9)))
        (.block ((List.range 4).flatMap (fun k' => chainOf k' ++ [mov .r12 .r10] ++ mulN p.n .r12 .r8 ++
            [.add .r12 .r12 .r19] ++
            copyWords .r12 (Layout.laneB 0 + (layout p).msgOff) .r19 (Layout.laneA k' + (layout p).msgOff) (p.n / 8)) ++
          [.addi .r22 .r22 4, .subi .r9 .r22 p.len, .lsr .d .r9 .r9 63]))))

/-- The WOTS⁺ public key, `T_len` of the ends in lane 0 of `B` (type
`WOTS_PK`, key pair `idx`), to lane 0 of `A`'s message. -/
def wotsPk : Prog isa :=
  .seq (.block (setField .r19 (Layout.laneB 0 + (layout p).adrsOff + 16) 1 ++
      setFieldR .r19 (Layout.laneB 0 + (layout p).adrsOff + 20) .r20 ++
      setField .r19 (Layout.laneB 0 + (layout p).adrsOff + 24) 0 ++
      setField .r19 (Layout.laneB 0 + (layout p).adrsOff + 28) 0))
    (.seq (thashCall (layout p) f.t1name f.t1 Layout.oB Layout.strideB (p.n + 32 + p.len * p.n))
      (.block (copyWords .r19 (Layout.laneA 0 + (layout p).msgOff) .r19 (Layout.laneB 0 + (layout p).msgOff) (p.n / 8))))

/-- Height `z` (`r25`) of the path, in lane 0 of `A`: the node and the
authentication path's node `z` in the order bit `z` of `idx` (bit 0 of
`r26`) says, the address (type `TREE`, height `z + 1`, index
`⌊idx / 2^(z+1)⌋`), one `H`; then `z + 1`, with `r9 = 0` after the last
(`r27` = `h′`). -/
def pathBody : Prog isa :=
  .seq (.block ([mov .r12 .r25] ++ mulN p.n .r12 .r8 ++
      [.add .r12 .r12 .r21, .addi .r12 .r12 (p.len * p.n), .li .r9 1, .logic .and .r9 .r26 .r9]))
    (.seq (.ite (.zero .d .r9)
        (.block (copyWords .r19 (Layout.laneA 0 + (layout p).msgOff + p.n) .r12 0 (p.n / 8)))
        (.block (copyWords .r19 (Layout.laneA 0 + (layout p).msgOff + p.n) .r19 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
          copyWords .r19 (Layout.laneA 0 + (layout p).msgOff) .r12 0 (p.n / 8))))
      (.seq (.block (setField .r19 (Layout.laneA 0 + (layout p).adrsOff + 16) 2 ++
          setField .r19 (Layout.laneA 0 + (layout p).adrsOff + 20) 0 ++
          [.addi .r10 .r25 1] ++ setFieldR .r19 (Layout.laneA 0 + (layout p).adrsOff + 24) .r10 ++
          [.lsr .d .r26 .r26 1] ++ setFieldR .r19 (Layout.laneA 0 + (layout p).adrsOff + 28) .r26))
        (.seq (thashCall (layout p) f.t1name f.t1 Layout.oA Layout.strideA (3 * p.n + 32))
          (.block [.addi .r25 .r25 1, .sub .r9 .r25 .r27]))))

/-- `xmssPk` for `p`. -/
def xmssPk : Prog isa :=
  .seq (.seq (.block xpro) (.seq (Xmss.digits (layout p)) (.block [.li .r22 0])))
    (.seq (permTable p) (.seq (.loop (chainGroup p f) (.nonzero .d .r9))
      (.seq (wotsPk p f)
        (.seq (.block [.li .r25 0, mov .r26 .r20])
          (.seq (.loop (pathBody p f) (.nonzero .d .r9))
            (.block (copyWords .r19 Layout.oMsg .r19 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
              restoreRegs 1 xsaved)))))))

end Xmss

/-! ## `verify` -/

/-- The internal functions `verify` calls besides `Fns`'s. -/
structure VFns where
  forsPkName : String
  xmssPkName : String

/-- Their names for the SHAKE parameter set named `set` (`128s`, …): `xmssPk`
is the same code for every set of `n`, named by it. -/
def VFns.ofShake (set : String) : VFns where
  forsPkName := s!"vg_slhdsa_shake_forspk_{set}"
  xmssPkName := s!"vg_slhdsa_shake_xmsspk_n{p.n}"

/-- And for the SHA2 one. -/
def VFns.ofSha2 (set : String) : VFns where
  forsPkName := s!"vg_slhdsa_sha2_forspk_{set}"
  xmssPkName := s!"vg_slhdsa_sha2_xmsspk_n{p.n}"

variable (g : VFns)

/-- One layer `j` (`r21`): the lanes' addresses, `xmssPk` of the next
XMSS signature (`r20`) and `oMsg` to `oMsg`; then the next layer's
indices, with `r9 = 0` after the last. -/
def layerBody : Prog isa :=
  .seq (.block (treeLanes p .r21 .r22 ++ [mov .r3 .r19, mov .r4 .r23, mov .r5 .r20, .li .r6 p.hp]))
    (.seq (.call g.xmssPkName (xmssPk p f))
      (.block ([.addi .r20 .r20 p.xmssSigLen] ++ movV .r11 (2 ^ p.hp - 1) ++
        [.logic .and .r23 .r22 .r11, .lsr .d .r22 .r22 p.hp, .addi .r21 .r21 1,
          .subi .r9 .r21 p.d])))

/-- `r9 ← 1` if the root at `oMsg` is `PK.root`, else 0, without a branch:
`r9` the OR of the doublewords' differences, then `1 - ((r9 ∨ -r9) ≫ 63)`. -/
def compareRoot : List Instr :=
  .li .r9 0 :: (List.range (p.n / 8)).flatMap (fun w =>
    [.load .d .r10 .r19 (Layout.oMsg + 8 * w), .load .d .r11 .r19 (Layout.oPkRoot + 8 * w),
      .logic .xor .r10 .r10 .r11, .logic .or .r9 .r9 .r10]) ++
  [.li .r10 0, .sub .r10 .r10 .r9, .logic .or .r10 .r10 .r9, .lsr .d .r10 .r10 63,
    .li .r11 1, .sub .r9 .r11 .r10]

/-- The body, with the digest computed by `hD`: the arguments kept, the
keys, the digest, the lanes, `forsPk`, the hypertree and the comparison. -/
def verifyBodyWith (hD : Prog isa) : Prog isa :=
  .seq (.block (saveRegsAt Layout.oTop .r10 topSaved ++
      [mov .r19 .r10, mov .r20 .r4, mov .r21 .r5, mov .r22 .r6, mov .r23 .r7, mov .r24 .r8,
        .addi .r28 .r19 Layout.oStream, .li .r9 0, .stb .r9 .r19 Layout.oHdr, .stb .r23 .r19 (Layout.oHdr + 1)] ++
      (List.range 2).flatMap (fun c => copyWords .r19 (Layout.oPkSeed + 32 * c) .r3 (p.n * c) (p.n / 8))))
    (.seq hD
      (.seq f.prep
      (.seq (.block (seedLanes p ++ parseIdx p ++ [.li .r10 0] ++ treeLanes p .r10 .r22 ++
          [mov .r3 .r19, .addi .r4 .r24 p.n, mov .r5 .r23]))
        (.seq (.call g.forsPkName (forsPk p f))
          (.seq (.block ([.li .r21 0] ++ lea .r20 .r24 (p.n + p.forsSigLen)))
            (.seq (.loop (layerBody p f g) (.nonzero .d .r9))
              (.block (compareRoot p ++ restoreRegsAt Layout.oTop topSaved ++ [mov .r3 .r9]))))))))

/-- The body, with SHAKE's digest. -/
def verifyBody : Prog isa :=
  verifyBodyWith p f g
    (hashM' [piece p .r24 0, piece p .r19 Layout.oPkSeed, piece p .r19 Layout.oPkRoot] .r19 Layout.oDigest p.m)

/-- `verify` for `p` with the body `b`: 0 if `ctx_len ≥ 256` or
`sig_len ≠ sigLen`, else the body. -/
def verifyWith (b : Prog isa) : Prog isa :=
  .seq (.block ([.lsr .d .r11 .r7 8] ++ movV .r12 p.sigLen ++ [.sub .r12 .r9 .r12, .logic .or .r11 .r11 .r12]))
    (.ite (.nonzero .d .r11) (.block [.li .r3 0]) b)

/-- `verify` for `p`. -/
def verify : Prog isa := verifyWith p (verifyBody p f g)

end VG.Impl.SlhDsa.PPC64LE.Verify
