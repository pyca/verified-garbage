module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake

/-!
# SLH-DSA on RISC-V: verification

As on AArch64 (`Impl/SlhDsa/AArch64/Verify.lean`). Every input of
verification is public, so its code may branch on them. The signature is
read a byte at a time.

* `forsPk(scratch = a0, sig = a1, kp = a2)` writes the FORS public key the
  FORS signature at `sig` of the message digest `md` at `oDigest` gives
  (`fors_pkFromSig`, Algorithm 17) to the `n` bytes at `oMsg`, for the
  key pair `kp` of the tree whose layer and tree addresses, and `PK.seed`,
  the caller has put in the lanes. It computes the indices (`Fors.indices`),
  then the roots of four trees at a time (a last group repeats the last
  tree): each lane the leaf `F` of its private key value, then `a` `H`s up its
  authentication path, the node first or second as the index's bit says;
  each root to lane 0 of `B`, and `T_k` of them (`Fors.pkFors`).
* `xmssPk(scratch = a0, idx = a1, sig = a2)` writes the root the XMSS
  signature at `sig` of the `n` bytes at `oMsg` by the key pair `idx` gives
  (`xmss_pkFromSig`, Algorithm 11) to `oMsg`: the digits of
  `msg` (`Xmss.digits`), the ends of its WOTS⁺ chains one at a time, each
  from step `digit` to 14 in lane 0 of `A` (`wots_pkFromSig`, Algorithm 8),
  by the single-lane `thash`, so that no hash is computed that the chain
  does not take; `T_len` of them in lane 0 of `B`; then `h′` `H`s up the
  authentication path, in lane 0 of `A`. Every hash of one lane is the
  single-lane `thash`'s, here and in `T_k`.
* `verify(pk = a0, msg = a1, msg_len = a2, ctx = a3, ctx_len = a4,
  sig = a5, sig_len = a6, scratch = a7) -> a0` (`slh_verify`, Algorithm 24,
  and `slh_verify_internal`, Algorithm 20): 0 at once if `ctx_len ≥ 256` or
  `sig_len` is not the length of a signature; otherwise, as signing, the
  digest, `forsPk`, then `xmssPk` for each layer, and 1 if the last root is
  `PK.root`, 0 if not (computed without a branch).

As on AArch64, each lane's index in its tree, at the height being computed,
is kept in a register and shifted by one at each height: in `forsPk`,
`s7`–`s10` for the four lanes; in `xmssPk`, `s9`.

Registers (callee-saved, saved with `ra`): `forsPk` (frame 2): `s2` =
`scratch`, `s3` = `kp`, `s4` = `sig`, `s5` = the first tree of the group,
`s6` = the height, `s7`–`s10` the lanes' indices; `xmssPk` (frame 1): `s2`
= `scratch`, `s3` = `idx`, `s4` = `sig`, `s5` = the chain, `s6` = the step, `s8` = the height, `s9` = `⌊idx / 2^z⌋`; `verify` (at `oTop`): as signing's, with
`sig` in `s7`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Verify

open VG.RISCV64
open VG.Impl.SlhDsa.RISCV64.Thash4 (mov)
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.RISCV64.Shake (Fns hashM' parseIdx treeLanes seedLanes xmssCode layout topSaved)

variable (p : Params) (f : Fns)

/-! ## `forsPk` -/

section Fors

/-- The registers saved in frame 2. -/
def fsaved : List Reg := [.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .ra]

def fpro : List Instr := saveRegs 2 .a0 fsaved ++ [mov .s2 .a0, mov .s4 .a1, mov .s3 .a2]

/-- Lane `k`'s index register. -/
def idxReg (k' : Nat) : Reg := [Reg.s7, .s8, .s9, .s10].getD k' .s7

/-- Lane `k`'s tree `t = min(t₀ + k, k - 1)` in `t2`, through `t5`, `t6` and
`a4`. -/
def treeT (k' : Nat) : List Instr :=
  [.addi .t2 .s5 k', .li .t5 (p.k - 1),
  -- `t5 = 1` iff `t > k - 1`, i.e. `t ≥ k` (only in a last group); then
  -- `t ← t - t5·(t - (k - 1))`, `t - (k - 1)` being at most 3
    .sub .t5 .t5 .t2, .shift .srl .d .t5 .t5 63, .addi .t6 .t2 (-((p.k - 1 : Nat) : Int)), .li .a4 0,
    .sub .a4 .a4 .t5, .logic .and .t6 .t6 .a4, .sub .t2 .t2 .t6]

/-- The signature of lane `k`'s tree in `t4`: `sig + t·(a + 1)·n`. -/
def treeSig : List Instr := movV .t5 ((p.a + 1) * p.n) ++ [.mul .t4 .t2 .t5, .add .t4 .t4 .s4]

/-- Lane `k`'s leaf: its index `t·2^a + index` (to its register), its
address (type `FORS_TREE`, `kp`, height 0, tree index its leaf), its
message the private key value (`copyN`). -/
def leafLane (k' : Nat) : Prog isa :=
  .seq (.block (treeT p k' ++
      [.shift .sll .d .t3 .t2 3, .add .t3 .t3 .s2, .load .d .t3 .t3 Layout.oFidx, .shift .sll .d .t5 .t2 p.a,
        .add (idxReg k') .t3 .t5] ++ treeSig p ++
      setField .s2 (Layout.laneA k' + (layout p).adrsOff + 16) 3 ++
      setFieldR .s2 (Layout.laneA k' + (layout p).adrsOff + 20) .s3 ++
      setField .s2 (Layout.laneA k' + (layout p).adrsOff + 24) 0 ++
      setFieldR .s2 (Layout.laneA k' + (layout p).adrsOff + 28) (idxReg k')))
    (copyN .t4 .s2 (Layout.laneA k' + (layout p).msgOff) p.n)

/-- The leaves of lanes `0` to `j - 1`. -/
def leafLanes : Nat → Prog isa
  | 0 => .block []
  | j + 1 => .seq (leafLanes j) (leafLane p j)

/-- The leaves: each lane's leaf, then one `F`. -/
def forsLeaves : Prog isa :=
  .seq (leafLanes p 4) (thashCall (layout p) f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32))

/-- Lane `k`'s message at height `z` (`s6`): its node, and the
authentication path's node `z` (at `t4 + n + z·n`), in the order the bit of
its index says; and its address's height `z + 1` and tree index, its index
shifted by one. -/
def forsUpLane (k' : Nat) : Prog isa :=
  .seq (.block (treeT p k' ++ treeSig p ++ [mov .t5 .s6] ++ mulN p.n .t5 .t6 ++
      [.add .t4 .t4 .t5, .addi .t4 .t4 p.n, .li .t0 1, .logic .and .t0 (idxReg k') .t0]))
    (.seq (.ite (.zero .t0)
        (copyN .t4 .s2 (Layout.laneA k' + (layout p).msgOff + p.n) p.n)
        (.seq (.block (copyWords .s2 (Layout.laneA k' + (layout p).msgOff + p.n) .s2 (Layout.laneA k' + (layout p).msgOff) (p.n / 8)))
          (copyN .t4 .s2 (Layout.laneA k' + (layout p).msgOff) p.n)))
      (.block ([.shift .srl .d (idxReg k') (idxReg k') 1, .addi .t2 .s6 1] ++
        setFieldR .s2 (Layout.laneA k' + (layout p).adrsOff + 24) .t2 ++
        setFieldR .s2 (Layout.laneA k' + (layout p).adrsOff + 28) (idxReg k'))))

/-- Height `z` of the group: the lanes, four `H`s; then `z + 1`, with
`t0 = 0` after the last. -/
def forsUp : Prog isa :=
  .seq (forsUpLane p 0) (.seq (forsUpLane p 1) (.seq (forsUpLane p 2) (.seq (forsUpLane p 3)
    (.seq (thashCall (layout p) f.t4name f.t4 Layout.oA Layout.strideA (3 * p.n + 32))
      (.block [.addi .s6 .s6 1, .addi .t0 .s6 (-(p.a : Int))])))))

/-- A group of four trees: the leaves, the heights, each lane's root to lane
0 of `B` at `t·n`; then `t₀ + 4`, with `t0 = 1` while it is below `k`. -/
def forsGroup : Prog isa :=
  .seq (forsLeaves p f)
    (.seq (.block [.li .s6 0])
      (.seq (.loop (forsUp p f) (.nonzero .t0))
        (.block ((List.range 4).flatMap (fun k' => treeT p k' ++ [mov .t3 .t2] ++ mulN p.n .t3 .t5 ++
            [.add .t3 .t3 .s2] ++ lea .t4 .t3 (Layout.laneB 0 + (layout p).msgOff) ++
            copyWords .t4 0 .s2 (Layout.laneA k' + (layout p).msgOff) (p.n / 8)) ++
          [.addi .s5 .s5 4, .addi .t0 .s5 (-(p.k : Int)), .shift .srl .d .t0 .t0 63]))))

/-- `forsPk` for `p`. -/
def forsPk : Prog isa :=
  .seq (.seq (.block fpro) (.seq (Fors.indices p.a p.k) (.block [.li .s5 0])))
    (.seq (.loop (forsGroup p f) (.nonzero .t0))
      (.seq (Fors.pkFors (layout p) p.k f.t1name f.t1) (.block (restoreRegs 2 fsaved))))

end Fors

/-! ## `xmssPk` -/

section Xmss

/-- The registers saved in frame 1. -/
def xsaved : List Reg := [.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .ra]

def xpro : List Instr := saveRegs 1 .a0 xsaved ++ [mov .s2 .a0, mov .s3 .a1, mov .s4 .a2]

/-- Chain `c` (`s5`): its digit, the first step, to `s6`; lane 0's address
(type `WOTS_HASH`, key pair `idx`, chain `c`), its message chain `c`'s
signature value (from `t4 = sig + c·n`); `t0 = 0` if the chain takes no
step (its digit is 15). -/
def chainStart : Prog isa :=
  .seq (.block ([.add .t3 .s2 .s5, .load .b .s6 .t3 Layout.oDigits] ++
    setField .s2 (Layout.laneA 0 + (layout p).adrsOff + 16) 0 ++
    setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 20) .s3 ++
    setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 24) .s5 ++
    [mov .t4 .s5] ++ mulN p.n .t4 .t5 ++ [.add .t4 .t4 .s4]))
    (.seq (copyN .t4 .s2 (Layout.laneA 0 + (layout p).msgOff) p.n) (.block [.addi .t0 .s6 (-15)]))

/-- Step `j` (`s6`) of the chain: the hash address `j`, one `F`; then
`j + 1`, with `t0 = 0` after step 14. -/
def stepBody : Prog isa :=
  .seq (.block (setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 28) .s6))
    (.seq (thashCall (layout p) f.t1name f.t1 Layout.oA Layout.strideA (2 * p.n + 32))
      (.block [.addi .s6 .s6 1, .addi .t0 .s6 (-15)]))

/-- Chain `c`: from step `digit` to 14, then its end to lane 0 of `B` at
`c·n`; then `c + 1`, with `t0 = 0` after the last. -/
def chainBody : Prog isa :=
  .seq (chainStart p)
    (.seq (.ite (.zero .t0) (.block []) (.loop (stepBody p f) (.nonzero .t0)))
      (.block ([mov .t4 .s5] ++ mulN p.n .t4 .t5 ++ [.add .t4 .t4 .s2] ++
        lea .a4 .t4 (Layout.laneB 0 + (layout p).msgOff) ++
        copyWords .a4 0 .s2 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
        [.addi .s5 .s5 1, .addi .t0 .s5 (-(p.len : Int))])))

/-- The WOTS⁺ public key, `T_len` of the ends in lane 0 of `B` (type
`WOTS_PK`, key pair `idx`), to lane 0 of `A`'s message. -/
def wotsPk : Prog isa :=
  .seq (.block (lea .t2 .s2 (Layout.laneB 0 + (layout p).adrsOff) ++ setField .t2 16 1 ++
      setFieldR .t2 20 .s3 ++ setField .t2 24 0 ++ setField .t2 28 0))
    (.seq (thashCall (layout p) f.t1name f.t1 Layout.oB Layout.strideB (p.n + 32 + p.len * p.n))
      (.block (lea .t2 .s2 (Layout.laneB 0 + (layout p).msgOff) ++
        copyWords .s2 (Layout.laneA 0 + (layout p).msgOff) .t2 0 (p.n / 8))))

/-- Height `z` (`s8`) of the path, in lane 0 of `A`: the node and the
authentication path's node `z` in the order bit `z` of `idx` (bit 0 of
`s9`) says, the address (type `TREE`, height `z + 1`, index
`⌊idx / 2^(z+1)⌋`), one `H`; then `z + 1`, with `t0 = 0` after the last. -/
def pathBody : Prog isa :=
  .seq (.block ([mov .t4 .s8] ++ mulN p.n .t4 .t5 ++
      [.add .t4 .t4 .s4] ++ movV .t5 (p.len * p.n) ++ [.add .t4 .t4 .t5, .li .t0 1, .logic .and .t0 .s9 .t0]))
    (.seq (.ite (.zero .t0)
        (copyN .t4 .s2 (Layout.laneA 0 + (layout p).msgOff + p.n) p.n)
        (.seq (.block (copyWords .s2 (Layout.laneA 0 + (layout p).msgOff + p.n) .s2 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8)))
          (copyN .t4 .s2 (Layout.laneA 0 + (layout p).msgOff) p.n)))
      (.seq (.block (setField .s2 (Layout.laneA 0 + (layout p).adrsOff + 16) 2 ++
          setField .s2 (Layout.laneA 0 + (layout p).adrsOff + 20) 0 ++
          [.addi .t2 .s8 1] ++ setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 24) .t2 ++
          [.shift .srl .d .s9 .s9 1] ++ setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 28) .s9))
        (.seq (thashCall (layout p) f.t1name f.t1 Layout.oA Layout.strideA (3 * p.n + 32))
          (.block [.addi .s8 .s8 1, .addi .t0 .s8 (-(p.hp : Int))]))))

/-- `xmssPk` for `p`. -/
def xmssPk : Prog isa :=
  .seq (.seq (.block xpro) (.seq (Xmss.digits (layout p)) (.block [.li .s5 0])))
    (.seq (.loop (chainBody p f) (.nonzero .t0))
      (.seq (wotsPk p f)
        (.seq (.block [.li .s8 0, mov .s9 .s3])
          (.seq (.loop (pathBody p f) (.nonzero .t0))
            (.block (copyWords .s2 Layout.oMsg .s2 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
              restoreRegs 1 xsaved))))))

end Xmss

/-! ## `verify` -/

/-- The internal functions `verify` calls besides `Fns`'s. -/
structure VFns where
  forsPkName : String
  xmssPkName : String

/-- Their names for the SHAKE parameter set named `set` (`128s`, …). -/
def VFns.ofShake (set : String) : VFns where
  forsPkName := s!"vg_slhdsa_shake_forspk_{set}"
  xmssPkName := s!"vg_slhdsa_shake_xmsspk_{set}"

/-- Their names for the SHA2 parameter set named `set`. -/
def VFns.ofSha2 (set : String) : VFns where
  forsPkName := s!"vg_slhdsa_sha2_forspk_{set}"
  xmssPkName := s!"vg_slhdsa_sha2_xmsspk_{set}"

variable (g : VFns)

/-- One layer `j` (`s4`): the lanes' addresses, `xmssPk` of the next
XMSS signature (`s3`) and `oMsg` to `oMsg`; then the next layer's
indices, with `t0 = 0` after the last. -/
def layerBody : Prog isa :=
  .seq (.block (treeLanes p .s4 .s5 ++ [mov .a0 .s2, mov .a1 .s6, mov .a2 .s3]))
    (.seq (.call g.xmssPkName (xmssPk p f))
      (.block (movV .t2 p.xmssSigLen ++ [.add .s3 .s3 .t2] ++ movV .t3 (2 ^ p.hp - 1) ++
        [.logic .and .s6 .s5 .t3, .shift .srl .d .s5 .s5 p.hp, .addi .s4 .s4 1,
          .addi .t0 .s4 (-(p.d : Int))])))

/-- `t0 ← 1` if the root at `oMsg` is `PK.root`, else 0, without a branch:
`t0` the OR of the doublewords' differences, then `1 - ((t0 ∨ -t0) ≫ 63)`. -/
def compareRoot : List Instr :=
  .li .t0 0 :: (List.range (p.n / 8)).flatMap (fun w =>
    [.load .d .t2 .s2 (Layout.oMsg + 8 * w), .load .d .t3 .s2 (Layout.oPkRoot + 8 * w),
      .logic .xor .t2 .t2 .t3, .logic .or .t0 .t0 .t2]) ++
  [.li .t2 0, .sub .t2 .t2 .t0, .logic .or .t2 .t2 .t0, .shift .srl .d .t2 .t2 63,
    .li .t3 1, .sub .t0 .t3 .t2]

/-- The body, with the digest computed by `hD`: the arguments kept, the
keys, the digest, the lanes, `forsPk`, the hypertree and the comparison. -/
def verifyBodyWith (hD : Prog isa) : Prog isa :=
  .seq (.seq (.block (saveRegsAt Layout.oTop .a7 topSaved ++
      [mov .s2 .a7, mov .s3 .a1, mov .s4 .a2, mov .s5 .a3, mov .s6 .a4, mov .s7 .a5,
        .li .t0 0, .store .b .t0 .s2 Layout.oHdr, .store .b .s6 .s2 (Layout.oHdr + 1)]))
      (Shake.keysIn p Layout.oPkSeed 2))
    (.seq hD
      (.seq (Shake.prepCall f)
      (.seq (.block (seedLanes p ++ parseIdx p ++ [.li .t3 0] ++ treeLanes p .t3 .s5 ++
          [mov .a0 .s2, .addi .a1 .s7 p.n, mov .a2 .s6]))
        (.seq (.call g.forsPkName (forsPk p f))
          (.seq (.block ([.li .s4 0] ++ lea .s3 .s7 (p.n + p.forsSigLen)))
            (.seq (.loop (layerBody p f g) (.nonzero .t0))
              (.block (compareRoot p ++ restoreRegsAt Layout.oTop topSaved ++ [mov .a0 .t0]))))))))

/-- The body, with SHAKE's digest. -/
def verifyBody : Prog isa :=
  verifyBodyWith p f g (hashM' p [.reg .s7, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)

/-- `verify` for `p` with the body `b`: 0 if `ctx_len ≥ 256` or
`sig_len ≠ sigLen`, else the body. -/
def verifyWith (b : Prog isa) : Prog isa :=
  .seq (.block ([.shift .srl .d .t0 .a4 8] ++ movV .t2 p.sigLen ++ [.sub .t2 .a6 .t2, .logic .or .t0 .t0 .t2]))
    (.ite (.nonzero .t0) (.block [.li .a0 0]) b)

/-- `verify` for `p`. -/
def verify : Prog isa := verifyWith p (verifyBody p f g)

end VG.Impl.SlhDsa.RISCV64.Verify
