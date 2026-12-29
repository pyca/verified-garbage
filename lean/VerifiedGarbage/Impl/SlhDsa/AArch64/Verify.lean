module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Shake

/-!
# SLH-DSA (SHAKE) on AArch64: verification

As on x86-64 (`Impl/SlhDsa/X86_64/Verify.lean`). Every input of
verification is public, so its code may branch on them.

* `forsPk(scratch = x0, sig = x1, kp = x2)` writes the FORS public key the
  FORS signature at `sig` of the message digest `md` at `oDigest` gives
  (`fors_pkFromSig`, Algorithm 17) to the `n` bytes at `oMsg`, for the
  key pair `kp` of the tree whose layer and tree addresses, and `PK.seed`,
  the caller has put in the lanes. It computes the indices (`Fors.indices`),
  then the roots of four trees at a time (a last group repeats the last
  tree): each lane the leaf `F` of its private key value, then `a` `H`s up its
  authentication path, the node first or second as the index's bit says;
  each root to lane 0 of `B`, and `T_k` of them (`Fors.pkFors`).
* `xmssPk(scratch = x0, idx = x1, sig = x2, h′ = x3)` writes the root the XMSS
  signature at `sig` of the `n` bytes at `oMsg` by the key pair `idx` gives
  (`xmss_pkFromSig`, Algorithm 11) to `oMsg`: the digits of
  `msg` (`Xmss.digits`), the chains in the order of their digits
  (`permTable`), the ends of its WOTS⁺ chains four at a time in that order (a
  last group repeats the last chain), each lane running from step `digit` to 14,
  its value put back after every earlier step of the group (`wots_pkFromSig`,
  Algorithm 8); `T_len` of them in lane 0 of `B`; then `h′` `H`s up the
  authentication path, in lane 0 of `A`. These two hash lane 0 alone
  (`Fns.t1`).
* `verify(pk = x0, msg = x1, msg_len = x2, ctx = x3, ctx_len = x4,
  sig = x5, sig_len = x6, scratch = x7) -> w0` (`slh_verify`, Algorithm 24,
  and `slh_verify_internal`, Algorithm 20): 0 at once if `ctx_len ≥ 256` or
  `sig_len` is not the length of a signature; otherwise, as signing, the
  digest, `forsPk`, then `xmssPk` for each layer, and 1 if the last root is
  `PK.root`, 0 if not (computed without a branch).

The model has no shift by a register, so the index of a node, at the height
being computed, is kept and shifted by one at each height: in `forsPk`, in
each lane's address; in `xmssPk`, in `x26`. What the four lanes need one by
one, both do in a loop over them (`overLanes`).

Registers (callee-saved, saved with `x30`): `forsPk` (frame 2): `x19` =
`scratch`, `x20` = `kp`, `x21` = `sig`, `x22` = the first tree of the group,
`x23` = the height, `x24` and `x25` a loop's lane and tree (`overLanes`); `xmssPk` (frame 1): `x19`
= `scratch`, `x20` = `idx`, `x21` = `sig`, `x22` = the first chain of the
group, `x23` = the step, `x24` and `x25` a loop's lane and place in the order of the
chains (`overLanes`), then `h′` and the height, `x26` = `⌊idx / 2^z⌋`; `verify` (at `oTop`): as signing's, with
`sig` in `x24`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Verify

open VG.AArch64
open VG.Impl.SlhDsa.AArch64.Thash4 (mov)
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.AArch64.Shake (Fns hashM' parseIdx lanesCall xmssCode layout topSaved)

variable (p : Params) (f : Fns)

/-! ## A loop over the lanes -/

/-- The code `c` for each of a group's four lanes in turn, with `x24` at
`scratch` moved on by the lane's number of lanes, so that lane 0's offsets
from it are the lane's, and `x22 + k` in `x25`: the lane's tree `t₀ + k`, or
its place in the order of the chains. -/
def overLanes (c : Prog isa) : Prog isa :=
  .seq (.block [mov .x24 .x19, mov .x25 .x22])
    (.loop (.seq c (.block [.addImm .x .x24 .x24 Layout.strideA, .addImm .x .x25 .x25 1, .sub .x .x9 .x25 .x22,
      .subImm .x .x9 .x9 4])) (.nonzero .x .x9))

/-! ## `forsPk` -/

section Fors

/-- The registers saved in frame 2. -/
def fsaved : List Reg := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x30]

def fpro : List Instr := saveRegs 2 .x0 fsaved ++ [mov .x19 .x0, mov .x21 .x1, mov .x20 .x2]

/-- The next group's first tree, `t₀ ← max(t₀ - 4, 0)`, with `x9` the last
one's, zero if that was the last group: `x13` is all ones unless `t₀ < 4`. The
groups run down from the last four trees, so that none goes past the last tree:
if `k` is not a multiple of four, the last group computes some of the
trees of the one before it again. -/
def nextGroup : List Instr :=
  [mov .x9 .x22, .subImm .x .x22 .x22 4, .lsr .x .x13 .x22 63, .subImm .x .x13 .x13 1,
    .logic .and .x .x22 .x22 .x13]

/-- The signature of the lane's tree `t` in `x12`: `sig + t·(a + 1)·n`. -/
def treeSig : List Instr := movV .x13 ((p.a + 1) * p.n) ++ [.mul .x .x12 .x25 .x13, .add .x .x12 .x12 .x21]

/-- A lane's leaf: its index `t·2^a + index`, its address (type `FORS_TREE`,
`kp`, height 0, tree index its leaf), its message the private key value. -/
def leafLane : List Instr :=
  [.lsl .x .x11 .x25 3, .add .x .x11 .x11 .x19, .ldr .x .x11 .x11 Layout.oFidx, .lsl .x .x13 .x25 p.a,
    .add .x .x10 .x11 .x13] ++ treeSig p ++
  setField .x24 (Layout.laneA 0 + (layout p).adrsOff + 16) 3 ++
  setFieldR .x24 (Layout.laneA 0 + (layout p).adrsOff + 20) .x20 ++
  setField .x24 (Layout.laneA 0 + (layout p).adrsOff + 24) 0 ++
  setFieldR .x24 (Layout.laneA 0 + (layout p).adrsOff + 28) .x10 ++
  copyWords .x24 (Layout.laneA 0 + (layout p).msgOff) .x12 0 (p.n / 8)

/-- The leaves: each lane's address and message, one `F`. -/
def forsLeaves : Prog isa :=
  .seq (overLanes (.block (leafLane p)))
    (thashCall (layout p) f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32))

/-- A lane's message at height `z` (`x23`): its node, and the authentication
path's node `z` (at `x12 + n + z·n`), in the order the bit of its index says
(at the height `z`, from its address); and its address's height `z + 1` and
tree index, its index shifted by one. -/
def forsUpLane : Prog isa :=
  .seq (.block [.ldr .w .x10 .x24 (Layout.laneA 0 + (layout p).adrsOff + 28), .rev32 .x10 .x10])
    (.seq (.block (treeSig p ++ [mov .x13 .x23] ++ mulN p.n .x13 .x14 ++
        [.add .x .x12 .x12 .x13, .addImm .x .x12 .x12 p.n, .movz .x .x9 1 0, .logic .and .x .x9 .x10 .x9]))
      (.seq (.ite (.zero .x .x9)
          (.block (copyWords .x24 (Layout.laneA 0 + (layout p).msgOff + p.n) .x12 0 (p.n / 8)))
          (.block (copyWords .x24 (Layout.laneA 0 + (layout p).msgOff + p.n) .x24 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
            copyWords .x24 (Layout.laneA 0 + (layout p).msgOff) .x12 0 (p.n / 8))))
        (.block ([.lsr .x .x10 .x10 1, .addImm .x .x11 .x23 1] ++
          setFieldR .x24 (Layout.laneA 0 + (layout p).adrsOff + 24) .x11 ++
          setFieldR .x24 (Layout.laneA 0 + (layout p).adrsOff + 28) .x10))))

/-- Height `z` of the group: the lanes, four `H`s; then `z + 1`, with
`x9 = 0` after the last. -/
def forsUp : Prog isa :=
  .seq (overLanes (forsUpLane p))
    (.seq (thashCall (layout p) f.t4name f.t4 Layout.oA Layout.strideA (3 * p.n + 32))
      (.block [.addImm .x .x23 .x23 1, .subImm .x .x9 .x23 p.a]))

/-- A lane's root to lane 0 of `B` at `t·n`. -/
def rootLane : List Instr :=
  [mov .x11 .x25] ++ mulN p.n .x11 .x13 ++ [.add .x .x11 .x11 .x19] ++
    copyWords .x11 (Layout.laneB 0 + (layout p).msgOff) .x24 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8)

/-- A group of four trees: the leaves, the heights, each lane's root to lane
0 of `B`; then the next group's first tree (`nextGroup`). -/
def forsGroup : Prog isa :=
  .seq (forsLeaves p f)
    (.seq (.block [.movz .x .x23 0 0])
      (.seq (.loop (forsUp p f) (.nonzero .x .x9))
        (.seq (overLanes (.block (rootLane p))) (.block nextGroup))))

/-- `forsPk` for `p`. -/
def forsPk : Prog isa :=
  .seq (.seq (.block fpro) (.seq (Fors.indices p.a p.k) (.block (movV .x22 (p.k - 4)))))
    (.seq (.loop (forsGroup p f) (.nonzero .x .x9))
      (.seq (Fors.pkFors (layout p) p.k f.t4name f.t4) (.block (restoreRegs 2 fsaved))))

end Fors

/-! ## `xmssPk` -/

section Xmss

/-- The registers saved in frame 1. -/
def xsaved : List Reg := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x30]

/-- `h′` is saved with them, in the next slot: an argument, so that parameter
sets with the same `n` share the code. -/
def xpro : List Instr := saveRegs 1 .x0 (xsaved ++ [.x3]) ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2]

/-- The chains in the order of their digits, a byte each, in frame 2 (that
of `forsPk`, which is not running). -/
def oPerm : Nat := Layout.oFrame 2

/-- Sixteen byte counters in frame 2, past all 67 possible chain indices. -/
def oCount : Nat := oPerm + 80

/-- Load the public digit of chain x10 and then its bucket's cursor. -/
def key : List Instr := [.add .x .x11 .x19 .x10, .ldrb .x11 .x11 Layout.oDigits]
def cursor : List Instr := [.add .x .x13 .x19 .x11, .ldrb .x14 .x13 oCount]

/-- In the second pass store the index before advancing the cursor. -/
def emitIndex : List Instr := [.add .x .x12 .x19 .x14, .strb .x10 .x12 oPerm]

def advance : List Instr :=
  [.addImm .x .x14 .x14 1, .strb .x14 .x13 oCount, .addImm .x .x10 .x10 1, .subImm .x .x9 .x10 p.len]

def scanStep (scatter : Bool) : Prog isa :=
  .seq (.block key) (.seq (.block cursor) (.seq (.block (if scatter then emitIndex else [])) (.block (advance p))))

/-- Replace the counts with exclusive prefix sums. -/
def prefixStep : List Instr :=
  [.add .x .x13 .x19 .x10, .ldrb .x14 .x13 oCount, .strb .x12 .x13 oCount, .add .x .x12 .x12 .x14,
    .addImm .x .x10 .x10 1, .subImm .x .x9 .x10 16]

def clearCounts : List Instr :=
  [.movz .x .x10 0 0, .str .x .x10 .x19 oCount, .str .x .x10 .x19 (oCount + 8)]

/-- Stable counting sort on the sixteen public WOTS digits. -/
def sortChains : Prog isa :=
  .seq (.block clearCounts)
    (.seq (.loop (scanStep p false) (.nonzero .x .x9))
      (.seq (.block [.movz .x .x10 0 0, .movz .x .x12 0 0])
        (.seq (.loop (.block prefixStep) (.nonzero .x .x9))
          (.seq (.block [.movz .x .x10 0 0]) (.loop (scanStep p true) (.nonzero .x .x9))))))

/-- Every supported chain count is 3 modulo 4. Repeat the last index
once so that all four lookups use a fixed offset, even in the last group. -/
def repeatLast : List Instr :=
  [.ldrb .x11 .x19 (oPerm + (p.len - 1)), .strb .x11 .x19 (oPerm + p.len)]

def permTable : Prog isa := .seq (sortChains p) (.block (repeatLast p))

/-- The chain at the table's place `r + k` to `x10`. -/
def chainIdx (r : Reg) (k : Nat) : List Instr :=
  [.add .x .x10 .x19 r, .ldrb .x10 .x10 (oPerm + k)]

/-- Chain `c`'s (`x10`) digit in `x11`. -/
def chainDig : List Instr := [.add .x .x11 .x19 .x10, .ldrb .x11 .x11 Layout.oDigits]

/-- The chain `c` at the table's place `r + k` in `x10` and its digit in `x11`. -/
def chainOf (r : Reg) (k : Nat) : List Instr := chainIdx r k ++ chainDig

/-- `x12 ← sig + c·n`, chain `c`'s signature value. -/
def chainSig : List Instr := [mov .x12 .x10] ++ mulN p.n .x12 .x13 ++ [.add .x .x12 .x12 .x21]

/-- A lane (of `overLanes`): its address (type `WOTS_HASH`, key pair `idx`,
chain `c`), its message chain `c`'s signature value. -/
def chainLane : List Instr :=
  chainIdx .x25 0 ++ (
    setField .x24 (Layout.laneA 0 + (layout p).adrsOff + 16) 0 ++
    setFieldR .x24 (Layout.laneA 0 + (layout p).adrsOff + 20) .x20 ++
    setFieldR .x24 (Layout.laneA 0 + (layout p).adrsOff + 24) .x10 ++ chainSig p ++
    copyWords .x24 (Layout.laneA 0 + (layout p).msgOff) .x12 0 (p.n / 8))

/-- The chain at the table's place `r + k`, and `x13 ← 1` if its digit is
above the step `x23`, 0 if not. -/
def digitTest (r : Reg) (k : Nat) : List Instr :=
  chainOf r k ++ [.sub .x .x13 .x23 .x11, .lsr .x .x13 .x13 63]

/-- After step `j` (`x23`) of the group, a lane whose digit is above `j`
gets its signature value back. -/
def restoreLane : Prog isa :=
  .seq (.block (digitTest .x25 0))
    (.ite (.zero .x .x13) (.block [])
      (.block (chainSig p ++ copyWords .x24 (Layout.laneA 0 + (layout p).msgOff) .x12 0 (p.n / 8))))

/-- The lanes are sorted by their public starting digits: lane 2 decides
if the second pair is needed, lane 3 if any value needs restoring. -/
def stepHash : Prog isa :=
  let all := thashCall (layout p) f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32)
  .seq (.block (digitTest .x22 2)) (.ite (.zero .x .x13) all
    (thashCall (layout p) f.t1name f.t1 Layout.oA Layout.strideA (2 * p.n + 32)))

/-- Step `j` of the group: the hash addresses `j`, four `F`s, the lanes not
yet started put back; then `j + 1`, with `x9 = 0` after step 14. -/
def stepBody : Prog isa :=
  .seq (.block ((List.range 4).flatMap fun k' => setFieldR .x19 (Layout.laneA k' + (layout p).adrsOff + 28) .x23))
    (.seq (stepHash p f)
      (.seq (.block (digitTest .x22 3))
        (.seq (.ite (.zero .x .x13) (.block []) (overLanes (restoreLane p)))
          (.block [.addImm .x .x23 .x23 1, .subImm .x .x9 .x23 15]))))

/-- A lane's end to lane 0 of `B` at `c·n`. -/
def endLane : List Instr :=
  chainIdx .x25 0 ++ ([mov .x12 .x10] ++ mulN p.n .x12 .x13 ++ [.add .x .x12 .x12 .x19] ++
    copyWords .x12 (Layout.laneB 0 + (layout p).msgOff) .x24 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8))

/-- A group of four chains: the lanes, the steps from the least digit (lane
0's, as the chains are sorted by digit), the ends to lane 0 of `B`; then
`c₀ + 4`, with `x9 = 1` while it is below `len`. -/
def chainGroup : Prog isa :=
  .seq (overLanes (.block (chainLane p)))
    (.seq (.block (chainOf .x22 0 ++ [mov .x23 .x11, .subImm .x .x9 .x11 15]))
      (.seq (.ite (.zero .x .x9) (.block []) (.loop (stepBody p f) (.nonzero .x .x9)))
        (.seq (overLanes (.block (endLane p)))
          (.block [.addImm .x .x22 .x22 4, .subImm .x .x9 .x22 p.len, .lsr .x .x9 .x9 63]))))

/-- The WOTS⁺ public key, `T_len` of the ends in lane 0 of `B` (type
`WOTS_PK`, key pair `idx`), to lane 0 of `A`'s message. -/
def wotsPk : Prog isa :=
  .seq (.block (setField .x19 (Layout.laneB 0 + (layout p).adrsOff + 16) 1 ++
      setFieldR .x19 (Layout.laneB 0 + (layout p).adrsOff + 20) .x20 ++
      setField .x19 (Layout.laneB 0 + (layout p).adrsOff + 24) 0 ++
      setField .x19 (Layout.laneB 0 + (layout p).adrsOff + 28) 0))
    (.seq (thashCall (layout p) f.t1name f.t1 Layout.oB Layout.strideB (p.n + 32 + p.len * p.n))
      (.block (copyWords .x19 (Layout.laneA 0 + (layout p).msgOff) .x19 (Layout.laneB 0 + (layout p).msgOff) (p.n / 8))))

/-- Height `z` (`x25`) of the path, in lane 0 of `A`: the node and the
authentication path's node `z` in the order bit `z` of `idx` (bit 0 of
`x26`) says, the address (type `TREE`, height `z + 1`, index
`⌊idx / 2^(z+1)⌋`), one `H`; then `z + 1`, with `x9 = 0` after the last (`x24` is `h′`). -/
def pathBody : Prog isa :=
  .seq (.block ([mov .x12 .x25] ++ mulN p.n .x12 .x13 ++
      [.add .x .x12 .x12 .x21, .addImm .x .x12 .x12 (p.len * p.n), .movz .x .x9 1 0, .logic .and .x .x9 .x26 .x9]))
    (.seq (.ite (.zero .x .x9)
        (.block (copyWords .x19 (Layout.laneA 0 + (layout p).msgOff + p.n) .x12 0 (p.n / 8)))
        (.block (copyWords .x19 (Layout.laneA 0 + (layout p).msgOff + p.n) .x19 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
          copyWords .x19 (Layout.laneA 0 + (layout p).msgOff) .x12 0 (p.n / 8))))
      (.seq (.block (setField .x19 (Layout.laneA 0 + (layout p).adrsOff + 16) 2 ++
          setField .x19 (Layout.laneA 0 + (layout p).adrsOff + 20) 0 ++
          [.addImm .x .x10 .x25 1] ++ setFieldR .x19 (Layout.laneA 0 + (layout p).adrsOff + 24) .x10 ++
          [.lsr .x .x26 .x26 1] ++ setFieldR .x19 (Layout.laneA 0 + (layout p).adrsOff + 28) .x26))
        (.seq (thashCall (layout p) f.t1name f.t1 Layout.oA Layout.strideA (3 * p.n + 32))
          (.block [.addImm .x .x25 .x25 1, .sub .x .x9 .x25 .x24]))))

/-- `xmssPk` for `p`. -/
def xmssPk : Prog isa :=
  .seq (.seq (.block xpro) (.seq (Xmss.digits (layout p)) (.block [.movz .x .x22 0 0])))
    (.seq (permTable p) (.seq (.loop (chainGroup p f) (.nonzero .x .x9))
      (.seq (wotsPk p f)
        (.seq (.block [.movz .x .x25 0 0, mov .x26 .x20, .ldr .x .x24 .x19 (Layout.oSave 1 9)])
          (.seq (.loop (pathBody p f) (.nonzero .x .x9))
            (.block (copyWords .x19 Layout.oMsg .x19 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
              restoreRegs 1 xsaved)))))))

end Xmss

/-! ## `verify` -/

/-- The internal functions `verify` calls besides `Fns`'s. -/
structure VFns where
  forsPkName : String
  xmssPkName : String

/-- The verification trees are shared by all hash variants of `set`, of both
hash families: their code is the same. `xmssPk`'s depends only on `n`. -/
def VFns.ofVariant (n : Nat) (set _sfx : String) : VFns where
  forsPkName := s!"vg_slhdsa_forspk_{set}_shared"
  xmssPkName := s!"vg_slhdsa_xmsspk_n{n}_shared"

variable (g : VFns)

/-- One layer `j` (`x21`): the lanes' addresses, `xmssPk` of the next
XMSS signature (`x20`) and `oMsg` to `oMsg`; then the next layer's
indices, with `x9 = 0` after the last. -/
def layerBody : Prog isa :=
  .seq (.seq (.block [mov .x10 .x21, mov .x11 .x22])
      (.seq (lanesCall p) (.block [mov .x0 .x19, mov .x1 .x23, mov .x2 .x20, .movz .x .x3 (BitVec.ofNat 16 p.hp) 0])))
    (.seq (.call g.xmssPkName (xmssPk p f))
      (.block ([.addImm .x .x20 .x20 p.xmssSigLen] ++ movV .x11 (2 ^ p.hp - 1) ++
        [.logic .and .x .x23 .x22 .x11, .lsr .x .x22 .x22 p.hp, .addImm .x .x21 .x21 1,
          .subImm .x .x9 .x21 p.d])))

/-- `w0 ← 1` if the root at `oMsg` is `PK.root`, else 0, without a branch:
`x9` the OR of the words' differences, `x0 = 1 - ((x9 ∨ -x9) ≫ 63)`. -/
def compareRoot : List Instr :=
  .movz .x .x9 0 0 :: (List.range (p.n / 8)).flatMap (fun w =>
    [.ldr .x .x10 .x19 (Layout.oMsg + 8 * w), .ldr .x .x11 .x19 (Layout.oPkRoot + 8 * w),
      .logic .eor .x .x10 .x10 .x11, .logic .orr .x .x9 .x9 .x10]) ++
  [.movz .x .x10 0 0, .sub .x .x10 .x10 .x9, .logic .orr .x .x10 .x10 .x9, .lsr .x .x10 .x10 63,
    .movz .x .x11 1 0, .sub .x .x9 .x11 .x10]

/-- The body, with the digest computed by `hD`: the arguments kept, the
keys, the digest, the lanes (after the digest, as the hash functions may
write the working space past their state up to lane 0 of `A`), `forsPk`, the
hypertree and the comparison. -/
def verifyBodyWith (hD : Prog isa) : Prog isa :=
  .seq (.block (saveRegsAt Layout.oTop .x7 topSaved ++
      [mov .x19 .x7, mov .x20 .x1, mov .x21 .x2, mov .x22 .x3, mov .x23 .x4, mov .x24 .x5,
        .movz .x .x9 0 0, .strb .x9 .x19 Layout.oHdr, .strb .x23 .x19 (Layout.oHdr + 1)] ++
      (List.range 2).flatMap (fun c => copyWords .x19 (Layout.oPkSeed + 32 * c) .x0 (p.n * c) (p.n / 8))))
    (.seq hD
      (.seq f.prep
      (.seq (.seq (.block (parseIdx p ++ [.movz .x .x10 0 0, mov .x11 .x22]))
          (.seq (lanesCall p) (.block [mov .x0 .x19, .addImm .x .x1 .x24 p.n, mov .x2 .x23])))
        (.seq (.call g.forsPkName (forsPk p f))
          (.seq (.block ([.movz .x .x21 0 0] ++ lea .x20 .x24 (p.n + p.forsSigLen)))
            (.seq (.loop (layerBody p f g) (.nonzero .x .x9))
              (.block (compareRoot p ++ restoreRegsAt Layout.oTop topSaved ++ [mov .x0 .x9]))))))))

/-- The body, with SHAKE's digest. -/
def verifyBody : Prog isa :=
  verifyBodyWith p f g (hashM' p f [.reg .x24, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)

/-- `verify` for `p` with the body `b`: 0 if `ctx_len ≥ 256` or
`sig_len ≠ sigLen`, else the body. -/
def verifyWith (b : Prog isa) : Prog isa :=
  .seq (.block ([.lsr .x .x9 .x4 8] ++ movV .x10 p.sigLen ++ [.sub .x .x10 .x6 .x10, .logic .orr .x .x9 .x9 .x10]))
    (.ite (.nonzero .x .x9) (.block [.movz .x .x0 0 0]) b)

/-- `verify` for `p`. -/
def verify : Prog isa := verifyWith p (verifyBody p f g)

end VG.Impl.SlhDsa.AArch64.Verify
