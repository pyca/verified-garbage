module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Shake

/-!
# SLH-DSA (SHAKE) on ARMv7: verification

As on AArch64 (`Impl/SlhDsa/AArch64/Verify.lean`). Every input of
verification is public, so its code may branch on them.

* `forsPk(scratch = r0, sig = r1, kp = r2)` writes the FORS public key the
  FORS signature at `sig` of the message digest `md` at `oDigest` gives
  (`fors_pkFromSig`, Algorithm 17) to the `n` bytes at `oMsg`, for the
  key pair `kp` of the tree whose layer and tree addresses, and `PK.seed`,
  the caller has put in the lanes. It computes the indices (`Fors.indices`),
  then the root of each tree, in lane 0 of `A`: the leaf `F` of its private
  key value, then `a` `H`s up its authentication path, the node first or
  second as the index's bit says; each root to lane 0 of `B`, and `T_k` of
  them (`Fors.pkFors`).
* `xmssPk(scratch = r0, idx = r1, sig = r2)` writes the root the XMSS
  signature at `sig` of the `n` bytes at `oMsg` by the key pair `idx` gives
  (`xmss_pkFromSig`, Algorithm 11) to `oMsg`: the digits of
  `msg` (`Xmss.digits`), the end of each of its WOTS⁺ chains, in lane 0 of
  `A`, from step `digit` to 14 (`wots_pkFromSig`, Algorithm 8); `T_len` of
  them in lane 0 of `B`; then `h′` `H`s up the authentication path, in lane
  0 of `A`.
* `verify(pk = r0, msg = r1, msg_len = r2, ctx = r3, ctx_len = [sp],
  sig = [sp, #4], sig_len = [sp, #8], scratch = [sp, #12]) -> r0`
  (`slh_verify`, Algorithm 24, and `slh_verify_internal`, Algorithm 20): 0
  at once if `ctx_len ≥ 256` or `sig_len` is not the length of a signature;
  otherwise, as signing, the digest, `forsPk`, then `xmssPk` for each layer,
  and 1 if the last root is `PK.root`, 0 if not (computed without a branch).

Unlike AArch64's, whose four lanes are one vector, these hash one lane at a
time (`thash4` with a count of 1), so no chain or tree is computed with
another's steps, and no lane runs steps it does not need. The model has no
shift by a register, so the index of the node in its tree, at the height
being computed, is kept in a register and shifted by one at each height.
Registers (callee-saved, saved with `lr`): `forsPk` (frame 2): `r4` =
`scratch`, `r5` = `kp`, `r6` = the tree's signature, `r7` = the tree `t`,
`r8` = the height, `r9` = the node's index, `r10` = `t·2^a`; `xmssPk`
(frame 1): `r4` = `scratch`, `r5` = `idx`, `r6` = `sig`, `r7` = the chain,
`r8` = the step, `r9` = the chain's signature value, `r10` = the height,
`r11` = `⌊idx / 2^z⌋`; `verify` (at `oTop`): as signing's.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Verify

open VG.Arm
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.Arm.Shake (Fns hashM' parseIdx treeLanes seedLanes xmssCode layout topSaved keysIn)

variable (p : Params) (f : Fns)

/-! ## `forsPk` -/

section Fors

/-- The registers saved in frame 2. -/
def fsaved : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .lr]

def fpro : List Instr :=
  saveRegs 2 .r0 fsaved ++ [mov .r4 .r0, mov .r6 .r1, mov .r5 .r2]

/-- Lane 0 of `A`'s field at `d` of its address, and its message. -/
def adrsA (d : Nat) : Nat := Layout.laneA 0 + (layout p).adrsOff + d
def msgA : Nat := Layout.laneA 0 + (layout p).msgOff

/-- The leaf of tree `t` (`r7`, at `r6`, with `t·2^a` in `r10`): its index
`t·2^a + index` to `r9`, the address (type `FORS_TREE`, `kp`, height 0,
tree index the leaf), the message the private key value, one `F`. -/
def forsLeaf : Prog isa :=
  .seq (.block ([.dp .add .r0 .r4 (.shifted .r7 .lsl 2), .ldr .r9 .r0 Layout.oFidx,
      .dp .add .r9 .r9 (.reg .r10)] ++
      setField .r4 (adrsA p 16) 3 ++ setFieldR .r4 (adrsA p 20) .r5 ++ setField .r4 (adrsA p 24) 0 ++
      setFieldR .r4 (adrsA p 28) .r9 ++ copyWords .r4 (msgA p) .r6 0 (p.n / 4)))
    (thashCall f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32) 1)

/-- The message at height `z` (`r8`): the node, and the authentication
path's node `z` (at `r6 + n + z·n`), in the order bit `z` of the index
says; the address's height `z + 1` and tree index, the index shifted by
one; one `H`; then `z + 1`, with Z set after the last. -/
def forsUp : Prog isa :=
  .seq (.block ([mov .r2 .r8] ++ mulN p.n .r2 ++
      [.dp .add .r2 .r2 (.reg .r6), .dp .add .r2 .r2 (.imm (BitVec.ofNat 32 p.n)),
        .dp .and .r0 .r9 (.imm 1), .cmp .r0 (.imm 0)]))
    (.seq (.ite .eq
        (.block (copyWords .r4 (msgA p + p.n) .r2 0 (p.n / 4)))
        (.block (copyWords .r4 (msgA p + p.n) .r4 (msgA p) (p.n / 4) ++ copyWords .r4 (msgA p) .r2 0 (p.n / 4))))
      (.seq (.block ([.mov .r9 (.shifted .r9 .lsr 1), .dp .add .r0 .r8 (.imm 1)] ++
          setFieldR .r4 (adrsA p 24) .r0 ++ setFieldR .r4 (adrsA p 28) .r9))
        (.seq (thashCall f.t4name f.t4 Layout.oA Layout.strideA (3 * p.n + 32) 1)
          (.block [.dp .add .r8 .r8 (.imm 1), .cmp .r8 (.imm (BitVec.ofNat 32 p.a))]))))

/-- Tree `t`: its leaf, its heights, its root to lane 0 of `B` at `t·n`; then
the next tree's signature, `t + 1` and `(t + 1)·2^a`, with Z set after the
last. -/
def forsTree : Prog isa :=
  .seq (forsLeaf p f)
    (.seq (.block [.mov .r8 (.imm 0)])
      (.seq (.loop (forsUp p f) .ne)
        (.block ([mov .r0 .r7] ++ mulN p.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++
          addI .r0 (Layout.laneB 0 + (layout p).msgOff) .r1 ++ copyWords .r0 0 .r4 (msgA p) (p.n / 4) ++
          addI .r6 ((p.a + 1) * p.n) .r0 ++ addI .r10 (2 ^ p.a) .r0 ++
          [.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm (BitVec.ofNat 32 p.k))]))))

/-- `forsPk` for `p`. -/
def forsPk : Prog isa :=
  .seq (.seq (.block fpro) (.seq (Fors.indices p.a p.k) (.block [.mov .r7 (.imm 0), .mov .r10 (.imm 0)])))
    (.seq (.loop (forsTree p f) .ne)
      (.seq (Fors.pkFors (layout p) p.k f.t4name f.t4) (.block (restoreRegs 2 fsaved))))

end Fors

/-! ## `xmssPk` -/

section Xmss

/-- The registers saved in frame 1. -/
def xsaved : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr]

def xpro : List Instr := saveRegs 1 .r0 xsaved ++ [mov .r4 .r0, mov .r5 .r1, mov .r6 .r2]

/-- Step `j` (`r8`) of the chain: the hash address `j`, one `F`; then
`j + 1`, with Z set after step 14. -/
def stepBody : Prog isa :=
  .seq (.block (setFieldR .r4 (adrsA p 28) .r8))
    (.seq (thashCall f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32) 1)
      (.block [.dp .add .r8 .r8 (.imm 1), .cmp .r8 (.imm 15)]))

/-- Chain `c` (`r7`, its signature value at `r9`): the address (type
`WOTS_HASH`, key pair `idx`, chain `c`), the message its signature value,
the steps from its digit to 14, its end to lane 0 of `B` at `c·n`; then
`c + 1`, with Z set after the last. -/
def chainBody : Prog isa :=
  .seq (.block (setField .r4 (adrsA p 16) 0 ++ setFieldR .r4 (adrsA p 20) .r5 ++
      setFieldR .r4 (adrsA p 24) .r7 ++ copyWords .r4 (msgA p) .r9 0 (p.n / 4) ++
      [.dp .add .r0 .r4 (.reg .r7), .ldrb .r8 .r0 Layout.oDigits, .cmp .r8 (.imm 15)]))
    (.seq (.ite .eq (.block []) (.loop (stepBody p f) .ne))
      (.block ([mov .r0 .r7] ++ mulN p.n .r0 ++ [.dp .add .r0 .r0 (.reg .r4)] ++
        addI .r0 (Layout.laneB 0 + (layout p).msgOff) .r1 ++ copyWords .r0 0 .r4 (msgA p) (p.n / 4) ++
        [.dp .add .r9 .r9 (.imm (BitVec.ofNat 32 p.n)), .dp .add .r7 .r7 (.imm 1),
          .cmp .r7 (.imm (BitVec.ofNat 32 p.len))])))

/-- The WOTS⁺ public key, `T_len` of the ends in lane 0 of `B` (type
`WOTS_PK`, key pair `idx`), to lane 0 of `A`'s message. -/
def wotsPk : Prog isa :=
  .seq (.block (lea .r1 .r4 (Layout.laneB 0) ++ setField .r1 ((layout p).adrsOff + 16) 1 ++
      setFieldR .r1 ((layout p).adrsOff + 20) .r5 ++
      setField .r1 ((layout p).adrsOff + 24) 0 ++ setField .r1 ((layout p).adrsOff + 28) 0))
    (.seq (thashCall f.t4name f.t4 Layout.oB Layout.strideB (p.n + 32 + p.len * p.n) 1)
      (.block (lea .r0 .r4 (Layout.laneB 0 + (layout p).msgOff) ++ copyWords .r4 (msgA p) .r0 0 (p.n / 4))))

/-- Height `z` (`r10`) of the path, in lane 0 of `A`: the node and the
authentication path's node `z` in the order bit `z` of `idx` (bit 0 of
`r11`) says, the address (type `TREE`, height `z + 1`, index
`⌊idx / 2^(z+1)⌋`), one `H`; then `z + 1`, with Z set after the last. -/
def pathBody : Prog isa :=
  .seq (.block ([mov .r2 .r10] ++ mulN p.n .r2 ++
      [.dp .add .r2 .r2 (.reg .r6)] ++ addI .r2 (p.len * p.n) .r3 ++
      [.dp .and .r0 .r11 (.imm 1), .cmp .r0 (.imm 0)]))
    (.seq (.ite .eq
        (.block (copyWords .r4 (msgA p + p.n) .r2 0 (p.n / 4)))
        (.block (copyWords .r4 (msgA p + p.n) .r4 (msgA p) (p.n / 4) ++ copyWords .r4 (msgA p) .r2 0 (p.n / 4))))
      (.seq (.block (setField .r4 (adrsA p 16) 2 ++ setField .r4 (adrsA p 20) 0 ++
          [.dp .add .r0 .r10 (.imm 1)] ++ setFieldR .r4 (adrsA p 24) .r0 ++
          [.mov .r11 (.shifted .r11 .lsr 1)] ++ setFieldR .r4 (adrsA p 28) .r11))
        (.seq (thashCall f.t4name f.t4 Layout.oA Layout.strideA (3 * p.n + 32) 1)
          (.block [.dp .add .r10 .r10 (.imm 1), .cmp .r10 (.imm (BitVec.ofNat 32 p.hp))]))))

/-- `xmssPk` for `p`. -/
def xmssPk : Prog isa :=
  .seq (.seq (.block xpro) (.seq (Xmss.digits (layout p)) (.block [.mov .r7 (.imm 0), mov .r9 .r6])))
    (.seq (.loop (chainBody p f) .ne)
      (.seq (wotsPk p f)
        (.seq (.block [.mov .r10 (.imm 0), mov .r11 .r5])
          (.seq (.loop (pathBody p f) .ne)
            (.block (copyWords .r4 Layout.oMsg .r4 (msgA p) (p.n / 4) ++ restoreRegs 1 xsaved))))))

end Xmss

/-! ## `verify` -/

/-- The internal functions `verify` calls besides `Fns`'s. -/
structure VFns where
  forsPkName : String
  xmssPkName : String

/-- Their names for the SHAKE parameter set named `set` (`128s`, …), as
`Shake.Fns.ofSet`'s. -/
def VFns.ofSet (set : String) : VFns where
  forsPkName := s!"vg_slhdsa_shake_forspk_{set}"
  xmssPkName := s!"vg_slhdsa_shake_xmsspk_{set}"

variable (g : VFns)

/-- One layer `j` (`r6`): the lanes' addresses, `xmssPk` of the next
XMSS signature (`r5`) and `oMsg` to `oMsg`; then the next layer's
indices, with Z set after the last. -/
def layerBody : Prog isa :=
  .seq (.block (treeLanes p .r6 .r8 .r7 ++ [mov .r0 .r4, mov .r1 .r9, mov .r2 .r5]))
    (.seq (.call g.xmssPkName (xmssPk p f))
      (.block (addI .r5 p.xmssSigLen .r0 ++
        [.mov .r9 (.shifted .r7 .lsl (32 - p.hp)), .mov .r9 (.shifted .r9 .lsr (32 - p.hp)),
          .mov .r7 (.shifted .r7 .lsr p.hp), .dp .orr .r7 .r7 (.shifted .r8 .lsl (32 - p.hp)),
          .mov .r8 (.shifted .r8 .lsr p.hp), .dp .add .r6 .r6 (.imm 1),
          .cmp .r6 (.imm (BitVec.ofNat 32 p.d))])))

/-- `r0 ← 1` if the root at `oMsg` is `PK.root`, else 0, without a branch:
`r1` the OR of the words' differences, `r0 = 1 - ((r1 ∨ -r1) ≫ 31)`. -/
def compareRoot : List Instr :=
  .mov .r1 (.imm 0) :: (List.range (p.n / 4)).flatMap (fun w =>
    [.ldr .r2 .r4 (Layout.oMsg + 4 * w), .ldr .r3 .r4 (Layout.oPkRoot + 4 * w),
      .dp .eor .r2 .r2 (.reg .r3), .dp .orr .r1 .r1 (.reg .r2)]) ++
  [.mov .r2 (.imm 0), .dp .sub .r2 .r2 (.reg .r1), .dp .orr .r2 .r2 (.reg .r1), .mov .r2 (.shifted .r2 .lsr 31),
    .mov .r3 (.imm 1), .dp .sub .r1 .r3 (.reg .r2)]

/-- The arguments kept and the keys: `scratch` to `r4`, `msg`, `msg_len`,
`ctx` and `ctx_len` to `r5`–`r8` and `sig` to `r10` (`ctx_len` and `sig`
from the stack), `M′`'s header, and the public key to `PK.seed` and
`PK.root`. -/
def verifyPro : List Instr :=
  [.ldrSp .r12 12] ++ saveRegsAt Layout.oTop .r12 topSaved ++
    [mov .r4 .r12, mov .r5 .r1, mov .r6 .r2, mov .r7 .r3, .ldrSp .r8 0, .ldrSp .r10 4,
      .mov .r12 (.imm 0), .strb .r12 .r4 Layout.oHdr, .strb .r8 .r4 (Layout.oHdr + 1)] ++
    (List.range 2).flatMap (fun c => copyWords .r4 (Layout.oPkSeed + 32 * c) .r0 (p.n * c) (p.n / 4))

/-- The body, with the digest computed by `hD`: the arguments kept, the
keys, the digest, the lanes (after the digest, as the hash functions may
write all of their working space), `forsPk`, the hypertree and the
comparison. -/
def verifyBodyWith (hD : Prog isa) : Prog isa :=
  .seq (.block (verifyPro p))
    (.seq hD
      (.seq (.block (seedLanes p ++ parseIdx p ++ [.mov .r6 (.imm 0)] ++ treeLanes p .r6 .r8 .r7 ++
          [mov .r0 .r4, .dp .add .r1 .r10 (.imm (BitVec.ofNat 32 p.n)), mov .r2 .r9]))
        (.seq (.call g.forsPkName (forsPk p f))
          (.seq (.block ([.mov .r6 (.imm 0), mov .r5 .r10] ++ addI .r5 (p.n + p.forsSigLen) .r0))
            (.seq (.loop (layerBody p f g) .ne)
              (.block (compareRoot p ++ restoreRegsAt Layout.oTop topSaved ++ [mov .r0 .r1])))))))

/-- The body, with SHAKE's digest. -/
def verifyBody : Prog isa :=
  verifyBodyWith p f g (hashM' p [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)

/-- `verify` for `p` with the body `b`: 0 if `ctx_len ≥ 256` or
`sig_len ≠ sigLen`, else the body. Only `r12` is written before the body,
which needs the arguments and saves `lr`. -/
def verifyWith (b : Prog isa) : Prog isa :=
  .seq (.block [.ldrSp .r12 0, .mov .r12 (.shifted .r12 .lsr 8), .cmp .r12 (.imm 0)])
    (.ite .ne (.block [.mov .r0 (.imm 0)])
      (.seq (.block ([.ldrSp .r12 8] ++ subChunks .r12 p.sigLen ++ [.cmp .r12 (.imm 0)]))
        (.ite .ne (.block [.mov .r0 (.imm 0)]) b)))

/-- `verify` for `p`. -/
def verify : Prog isa := verifyWith p (verifyBody p f g)

end VG.Impl.SlhDsa.Arm.Verify
