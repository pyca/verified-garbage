module

public import VerifiedGarbage.Impl.SlhDsa.X86.Shake

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): verification

Every input of verification is public, so its code may branch on them, as
x86-64's (`Impl/SlhDsa/X86_64/Verify.lean`).

* `forsPk(sig, kp)` writes the FORS public key the FORS signature at `sig`
  of the message digest `md` at `oDigest` gives (`fors_pkFromSig`,
  Algorithm 17) to the `n` bytes at `oMsg`, for the key pair `kp` of the tree
  whose layer and tree addresses, and `PK.seed`, the caller has put in the
  lanes. It computes the indices (`Fors.indices`), then the roots of four
  trees at a time (a last group repeats the last tree): each lane the leaf
  `F` of its private key value, then `a` `H`s up its authentication path, the
  node first or second as the index's bit says; each root to lane 0 of `B`,
  and `T_k` of them (`Fors.pkFors`, by `thash1`: one lane).
* `xmssPk(sig, idx)` writes the root the XMSS signature at `sig` of the `n`
  bytes at `oMsg` by the key pair `idx` gives (`xmss_pkFromSig`, Algorithm
  11) to `oMsg`: the digits of `msg` (`Xmss.digits`), the ends of its WOTS⁺
  chains four at a time (a last group repeats the last chain), each lane
  running from step `digit` to 14, its value put back after every earlier
  step of the group (`wots_pkFromSig`, Algorithm 8); `T_len` of them in lane 0
  of `B`; then `h′` `H`s up the authentication path, in lane 0 of `A`: these
  by `thash1`, which hashes lane 0 alone.
* `verify(pk, msg, msg_len, ctx, ctx_len, sig, sig_len, scratch) -> eax`
  (`slh_verify`, Algorithm 24, and `slh_verify_internal`, Algorithm 20): 0
  at once if `ctx_len ≥ 256` or `sig_len` is not the length of a signature;
  otherwise the digest, `forsPk`, then `xmssPk` for each layer, and 1 if the
  last root is `PK.root`, 0 if not.

With no variable shift, the bits of an index are read from a variable that
each height halves. Variables: `forsPk` frame 2 (0 the first tree of the
group, 1 the height, 2 to 5 each lane's leaf, halved at each height),
`xmssPk` frame 1 (0 the first chain of the group, 1 the step, 2 the first
step of the group, 3 the height, 4 to 7 each lane's chain, 8 `idx`, halved
at each height).
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Verify

open VG.X86
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.X86.Shake (Fns hashM' parseIdx treeLanes seedLanes xmssCode layout nextIdx oHdr)

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

variable (p : Params) (f : Fns)

/-! ## `forsPk` -/

section Fors
open VG.Impl.SlhDsa.X86.Fors (var aSig aKp)

/-- Lane `k'`'s tree `t = min(t₀ + k', k - 1)` in `ecx`, and its
signature's address `sig + t·(a + 1)·n` in `esi`. -/
def treeOf (k' : Nat) : Prog isa :=
  .seq (.block [.mov .ecx (.mem (var 0)), .alu .add .ecx (.imm (BitVec.ofNat 32 k')),
      .alu .cmp .ecx (.imm (BitVec.ofNat 32 p.k))])
    (.seq (.ite .ae (.block [.mov .ecx (.imm (BitVec.ofNat 32 (p.k - 1)))]) (.block []))
      (.block ([.mov .esi (.reg .ecx)] +++ mulN ((p.a + 1) * p.n) .esi +++ [.alu .add .esi (.mem aSig)])))

/-- The leaves: each lane's leaf `t·2^a + index` to variable `2 + k'`, its
address (type `FORS_TREE`, `kp`, height 0, tree index its leaf), its
message the private key value; one `F`. -/
def leafLane (k' : Nat) : Prog isa :=
  .seq (treeOf p k')
    (.block ([.mov .eax (.reg .ecx), .imul3 .eax .eax 8, .alu .add .eax (.reg .ebx),
        .mov .edx (.mem (at_ .eax Layout.oFidx)), .mov .eax (.reg .ecx),
        .imul3 .eax .eax (BitVec.ofNat 32 (2 ^ p.a)), .alu .add .edx (.reg .eax), .store (var (2 + k')) .edx] +++
      setField .ebx (Layout.laneA k' + (layout p).adrsOff + 16) 3 +++
      setFieldM .ebx (Layout.laneA k' + (layout p).adrsOff + 20) .esp (20 + 4 * 1) +++
      setField .ebx (Layout.laneA k' + (layout p).adrsOff + 24) 0 +++
      setFieldR .ebx (Layout.laneA k' + (layout p).adrsOff + 28) .edx +++
      copyWords .ebx (Layout.laneA k' + (layout p).msgOff) .esi 0 (p.n / 4)))

def forsLeaves : Prog isa :=
  .seq (leafLane p 0) (.seq (leafLane p 1) (.seq (leafLane p 2) (.seq (leafLane p 3)
    (thashCall f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32)))))

/-- Lane `k'`'s message at height `z` (variable 1): its node, and the
authentication path's node `z` (at `esi + n + z·n`), in the order the low
bit of variable `2 + k'` says; and its address's height `z + 1` and tree
index the variable halved. -/
def forsUpLane (k' : Nat) : Prog isa :=
  .seq (treeOf p k')
    (.seq (.block ([.mov .edx (.mem (var 1)), .alu .add .edx (.imm 1)] +++ mulN p.n .edx +++
        [.alu .add .esi (.reg .edx), .mov .eax (.mem (var (2 + k'))), .alu .and .eax (.imm 1)]))
      (.seq (.ite .e
          (.block (copyWords .ebx (Layout.laneA k' + (layout p).msgOff + p.n) .esi 0 (p.n / 4)))
          (.block (copyWords .ebx (Layout.laneA k' + (layout p).msgOff + p.n) .ebx (Layout.laneA k' + (layout p).msgOff)
              (p.n / 4) +++
            copyWords .ebx (Layout.laneA k' + (layout p).msgOff) .esi 0 (p.n / 4))))
        (.block ([.mov .ecx (.mem (var 1)), .alu .add .ecx (.imm 1)] +++
          setFieldR .ebx (Layout.laneA k' + (layout p).adrsOff + 24) .ecx +++
          [.mov .edx (.mem (var (2 + k'))), .shift .shr .edx 1, .store (var (2 + k')) .edx] +++
          setFieldR .ebx (Layout.laneA k' + (layout p).adrsOff + 28) .edx))))

/-- Height `z` of the group: the lanes, four `H`s; then `z + 1`, setting ZF
after the last. -/
def forsUp : Prog isa :=
  .seq (forsUpLane p 0) (.seq (forsUpLane p 1) (.seq (forsUpLane p 2) (.seq (forsUpLane p 3)
    (.seq (thashCall f.t4name f.t4 Layout.oA Layout.strideA (3 * p.n + 32))
      (.block [.mov .eax (.mem (var 1)), .alu .add .eax (.imm 1), .store (var 1) .eax,
        .alu .cmp .eax (.imm (BitVec.ofNat 32 p.a))])))))

/-- Lane `k'`'s root to lane 0 of `B` at `t·n`. -/
def rootOut (k' : Nat) : Prog isa :=
  .seq (treeOf p k')
    (.block ([.mov .edx (.reg .ecx)] +++ mulN p.n .edx +++ [.alu .add .edx (.reg .ebx)] +++
      copyWords .edx (Layout.laneB 0 + (layout p).msgOff) .ebx (Layout.laneA k' + (layout p).msgOff) (p.n / 4)))

/-- A group of four trees: the leaves, the heights, each lane's root to lane
0 of `B` at `t·n`; then `t₀ + 4`, setting CF while below `k`. -/
def forsGroup : Prog isa :=
  .seq (forsLeaves p f)
    (.seq (.block [.mov .eax (.imm 0), .store (var 1) .eax])
      (.seq (.loop (forsUp p f) .ne)
        (.seq (rootOut p 0) (.seq (rootOut p 1) (.seq (rootOut p 2) (.seq (rootOut p 3)
          (.block [.mov .eax (.mem (var 0)), .alu .add .eax (.imm 4), .store (var 0) .eax,
            .alu .cmp .eax (.imm (BitVec.ofNat 32 p.k))])))))))

/-- `forsPk(sig, kp)` for `p`. -/
def forsPk : Prog isa :=
  leaf (.seq (.block (Fors.indices p.a p.k +++ [.mov .eax (.imm 0), .store (var 0) .eax]))
    (.seq (.loop (forsGroup p f) .b) (Fors.pkFors (layout p) p.k f.t1name f.t1)))

end Fors

/-! ## `xmssPk` -/

section Xmss

/-- Variable `i` of frame 1. -/
def xv (i : Nat) : MemOp := at_ .ebx (Layout.oVar 1 i)

/-- The arguments, in the leaf's body. -/
def xSig : MemOp := argAt 0
def xIdx : MemOp := argAt 1

/-- The chains in the order of their digits, a byte each, in frame 5. -/
def oPerm : Nat := Layout.oFrame 5

/-- Chain `c` (`edx`) to the next place (`esi`) of the table, which moves
on if its digit is `d` (`ecx`); then `c + 1`, setting ZF after the last
chain. -/
def permStep : List Instr :=
  [.mov .eax (.reg .ebx), .alu .add .eax (.reg .edx), .movzx8 .eax (at_ .eax Layout.oDigits),
    .alu .xor .eax (.reg .ecx), .alu .sub .eax (.imm 1), .shift .shr .eax 31,
    .mov .edi (.reg .ebx), .alu .add .edi (.reg .esi), .store8 (at_ .edi oPerm) .dl,
    .alu .add .esi (.reg .eax), .alu .add .edx (.imm 1), .alu .cmp .edx (.imm (BitVec.ofNat 32 p.len))]

/-- The chains whose digit is `d` (`ecx`), in order; then `d + 1`, setting
ZF after digit 15. -/
def permDigit : Prog isa :=
  .seq (.block [.mov .edx (.imm 0)])
    (.seq (.loop (.block (permStep p)) .ne) (.block [.alu .add .ecx (.imm 1), .alu .cmp .ecx (.imm 16)]))

/-- The table: the chains in the order of their digits, so that the four
chains of a group have digits close together and its steps, from the least
of them, are few. -/
def permTable : Prog isa :=
  .seq (.block [.mov .ecx (.imm 0), .mov .esi (.imm 0)]) (.loop (permDigit p) .ne)

/-- Lane `k'`'s chain, the table's entry at its place `min(c₀ + k', len - 1)`,
to variable `4 + k'`. -/
def groupChain (k' : Nat) : Prog isa :=
  .seq (.block [.mov .ecx (.mem (xv 0)), .alu .add .ecx (.imm (BitVec.ofNat 32 k')),
      .alu .cmp .ecx (.imm (BitVec.ofNat 32 p.len))])
    (.seq (.ite .ae (.block [.mov .ecx (.imm (BitVec.ofNat 32 (p.len - 1)))]) (.block []))
      (.block [.alu .add .ecx (.reg .ebx), .movzx8 .ecx (at_ .ecx oPerm), .store (xv (4 + k')) .ecx]))

/-- Lane `k'`'s chain `c` (variable `4 + k'`) in `ecx` and its digit in `edx`. -/
def chainOf (k' : Nat) : List Instr :=
  [.mov .ecx (.mem (xv (4 + k'))), .mov .edx (.reg .ecx), .alu .add .edx (.reg .ebx),
    .movzx8 .edx (at_ .edx Layout.oDigits)]

/-- `esi ← sig + c·n`, chain `c`'s signature value. -/
def chainSig : List Instr := [.mov .esi (.reg .ecx)] +++ mulN p.n .esi +++ [.alu .add .esi (.mem xSig)]

/-- Lane `k'`: its address (type `WOTS_HASH`, key pair `idx`, chain `c`),
its message chain `c`'s signature value; variable 2 ← the least of it and
the digit. -/
def chainLane (k' : Nat) : Prog isa :=
  .seq (.block (chainOf k' +++
      setField .ebx (Layout.laneA k' + (layout p).adrsOff + 16) 0 +++
      setFieldM .ebx (Layout.laneA k' + (layout p).adrsOff + 20) .esp (20 + 4 * 1) +++
      setFieldR .ebx (Layout.laneA k' + (layout p).adrsOff + 24) .ecx +++ chainSig p +++
      copyWords .ebx (Layout.laneA k' + (layout p).msgOff) .esi 0 (p.n / 4) +++
      [.alu .cmp .edx (.mem (xv 2))]))
    (.ite .b (.block [.store (xv 2) .edx]) (.block []))

/-- After step `j` (variable 1) of the group, each lane whose digit is above
`j` gets its signature value back. -/
def restoreLane (k' : Nat) : Prog isa :=
  .seq (.block (chainOf k' +++ [.alu .cmp .edx (.mem (xv 1))]))
    (.ite .e (.block []) (.ite .b (.block [])
      (.block (chainSig p +++ copyWords .ebx (Layout.laneA k' + (layout p).msgOff) .esi 0 (p.n / 4)))))

/-- Step `j` of the group: the hash addresses `j`, four `F`s, the lanes not
yet started put back; then `j + 1`, setting ZF after step 14. -/
def stepBody : Prog isa :=
  .seq (.block (.mov .ecx (.mem (xv 1)) :: (List.range 4).flatMap fun k' =>
      setFieldR .ebx (Layout.laneA k' + (layout p).adrsOff + 28) .ecx))
    (.seq (thashCall f.t4name f.t4 Layout.oA Layout.strideA (2 * p.n + 32))
      (.seq (restoreLane p 0) (.seq (restoreLane p 1) (.seq (restoreLane p 2) (.seq (restoreLane p 3)
        (.block [.mov .eax (.mem (xv 1)), .alu .add .eax (.imm 1), .store (xv 1) .eax, .alu .cmp .eax (.imm 15)]))))))

/-- Lane `k'`'s end to lane 0 of `B` at `c·n`. -/
def endOut (k' : Nat) : List Instr :=
  chainOf k' +++ [.mov .edx (.reg .ecx)] +++ mulN p.n .edx +++ [.alu .add .edx (.reg .ebx)] +++
    copyWords .edx (Layout.laneB 0 + (layout p).msgOff) .ebx (Layout.laneA k' + (layout p).msgOff) (p.n / 4)

/-- A group of four chains: each lane's chain from the table, the lanes,
the steps from the least digit, the ends to lane 0 of `B` at `c·n`; then
`c₀ + 4`, setting CF while below `len`. -/
def chainGroup : Prog isa :=
  .seq (groupChain p 0) (.seq (groupChain p 1) (.seq (groupChain p 2) (.seq (groupChain p 3)
    (.seq (.block [.mov .eax (.imm 15), .store (xv 2) .eax])
      (.seq (chainLane p 0) (.seq (chainLane p 1) (.seq (chainLane p 2) (.seq (chainLane p 3)
        (.seq (.block [.mov .eax (.mem (xv 2)), .store (xv 1) .eax, .alu .cmp .eax (.imm 15)])
          (.seq (.ite .b (.loop (stepBody p f) .ne) (.block []))
            (.block ((List.range 4).flatMap (endOut p) +++
              [.mov .eax (.mem (xv 0)), .alu .add .eax (.imm 4), .store (xv 0) .eax,
                .alu .cmp .eax (.imm (BitVec.ofNat 32 p.len))]))))))))))))

/-- The WOTS⁺ public key, `T_len` of the ends in lane 0 of `B` (type
`WOTS_PK`, key pair `idx`), to lane 0 of `A`'s message. -/
def wotsPk : Prog isa :=
  .seq (.block (setField .ebx (Layout.laneB 0 + (layout p).adrsOff + 16) 1 +++
      setFieldM .ebx (Layout.laneB 0 + (layout p).adrsOff + 20) .esp (20 + 4 * 1) +++
      setField .ebx (Layout.laneB 0 + (layout p).adrsOff + 24) 0 +++ setField .ebx (Layout.laneB 0 + (layout p).adrsOff + 28) 0))
    (.seq (thashCall f.t1name f.t1 Layout.oB Layout.strideB (p.n + 32 + p.len * p.n))
      (.block (copyWords .ebx (Layout.laneA 0 + (layout p).msgOff) .ebx (Layout.laneB 0 + (layout p).msgOff) (p.n / 4))))

/-- Height `z` (variable 3) of the path, in lane 0 of `A`: the node and the
authentication path's node `z` in the order the low bit of variable 8
(`⌊idx / 2^z⌋`) says, the address (type `TREE`, height `z + 1`, index the
variable halved), one `H`; then `z + 1`, setting ZF after the last. -/
def pathBody : Prog isa :=
  .seq (.block ([.mov .esi (.mem (xv 3))] +++ mulN p.n .esi +++
      [.alu .add .esi (.mem xSig), .alu .add .esi (.imm (BitVec.ofNat 32 (p.len * p.n))),
        .mov .eax (.mem (xv 8)), .alu .and .eax (.imm 1)]))
    (.seq (.ite .e
        (.block (copyWords .ebx (Layout.laneA 0 + (layout p).msgOff + p.n) .esi 0 (p.n / 4)))
        (.block (copyWords .ebx (Layout.laneA 0 + (layout p).msgOff + p.n) .ebx (Layout.laneA 0 + (layout p).msgOff)
            (p.n / 4) +++
          copyWords .ebx (Layout.laneA 0 + (layout p).msgOff) .esi 0 (p.n / 4))))
      (.seq (.block (setField .ebx (Layout.laneA 0 + (layout p).adrsOff + 16) 2 +++
          setField .ebx (Layout.laneA 0 + (layout p).adrsOff + 20) 0 +++
          [.mov .ecx (.mem (xv 3)), .alu .add .ecx (.imm 1)] +++
          setFieldR .ebx (Layout.laneA 0 + (layout p).adrsOff + 24) .ecx +++
          [.mov .edx (.mem (xv 8)), .shift .shr .edx 1, .store (xv 8) .edx] +++
          setFieldR .ebx (Layout.laneA 0 + (layout p).adrsOff + 28) .edx))
        (.seq (thashCall f.t1name f.t1 Layout.oA Layout.strideA (3 * p.n + 32))
          (.block [.mov .eax (.mem (xv 3)), .alu .add .eax (.imm 1), .store (xv 3) .eax,
            .alu .cmp .eax (.imm (BitVec.ofNat 32 p.hp))]))))

/-- `xmssPk(sig, idx)` for `p`. -/
def xmssPk : Prog isa :=
  leaf (.seq (.block (Xmss.digits (layout p) +++ [.mov .eax (.imm 0), .store (xv 0) .eax]))
    (.seq (permTable p) (.seq (.loop (chainGroup p f) .b)
      (.seq (wotsPk p f)
        (.seq (.block [.mov .eax (.imm 0), .store (xv 3) .eax, .mov .eax (.mem xIdx), .store (xv 8) .eax])
          (.seq (.loop (pathBody p f) .ne)
            (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneA 0 + (layout p).msgOff) (p.n / 4)))))))))

end Xmss

/-! ## `verify` -/

/-- The internal functions `verify` calls besides `Fns`'s. -/
structure VFns where
  forsPkName : String
  xmssPkName : String

/-- Their names for the parameter set named `set` (`128s`, …) and the
variant of `thash4` whose suffix is `sfx`, as `Shake.Fns.ofVariant`'s. -/
def VFns.ofVariant (set sfx : String) : VFns where
  forsPkName := s!"vg_slhdsa_shake_forspk_{set}{sfx}"
  xmssPkName := s!"vg_slhdsa_shake_xmsspk_{set}{sfx}"

variable (g : VFns)

open VG.Impl.SlhDsa.X86.Shake (var)

/-- The arguments of verification, in the leaf's body. -/
def vPk : MemOp := argAt 0
def vSig : MemOp := argAt 5
def vSigLen : MemOp := argAt 6
def vScr : MemOp := argAt 7

/-- One layer `j` (`esi`): the lanes' addresses, `xmssPk` of the next XMSS
signature (`edi`) and `oMsg` to `oMsg`; then the next layer's indices,
setting ZF after the last. -/
def layerBody : Prog isa :=
  .seq (.block (treeLanes p .esi +++ [.mov .eax (.reg .edi), .mov .ecx (.mem (var 2))]))
    (.seq (callWith [.ecx, .eax] g.xmssPkName (xmssPk p f))
      (.block (nextIdx p +++ [.alu .add .edi (.imm (BitVec.ofNat 32 p.xmssSigLen)), .alu .add .esi (.imm 1),
        .alu .cmp .esi (.imm (BitVec.ofNat 32 p.d))])))

/-- What follows the digest, in every family's verification: FORS's public
key, the hypertree, and the comparison with `PK.root`: 1 if equal, 0 if
not. -/
def verifyTail : Prog isa :=
  .seq (.block (parseIdx p +++ [.mov .esi (.imm 0)] +++ treeLanes p .esi +++
      [.mov .eax (.mem vSig), .alu .add .eax (.imm (BitVec.ofNat 32 p.n)), .mov .ecx (.mem (var 2))]))
    (.seq (callWith [.ecx, .eax] g.forsPkName (forsPk p f))
      (.seq (.block [.mov .esi (.imm 0), .mov .edi (.mem vSig),
          .alu .add .edi (.imm (BitVec.ofNat 32 (p.n + p.forsSigLen)))])
        (.seq (.loop (layerBody p f g) .ne)
          (.seq (.block (.mov .eax (.imm 0) :: (List.range (p.n / 4)).flatMap (fun w =>
                [.mov .ecx (.mem (at_ .ebx (Layout.oMsg + 4 * w))), .alu .xor .ecx (.mem (at_ .ebx (Layout.oPkRoot + 4 * w))),
                  .alu .or .eax (.reg .ecx)]) +++ [.alu .test .eax (.reg .eax)]))
            (.ite .e (.block [.mov .eax (.imm 1)]) (.block [.mov .eax (.imm 0)]))))))

/-- The keys, the lanes and the two bytes `0 ‖ ctx_len`. -/
def verifyPro : List Instr :=
  [.mov .ebx (.mem vScr), .mov .esi (.mem vPk)] +++
    (List.range 2).flatMap (fun c => copyWords .ebx (Layout.oPkSeed + 32 * c) .esi (p.n * c) (p.n / 4)) +++
    seedLanes p +++ [.mov .eax (.mem Shake.aCtxLen), .imul3 .eax .eax 256, .store (at_ .ebx oHdr) .eax]

/-- The body of verification for `ctx_len < 256` and a signature of its
length. -/
def verifyBody : Prog isa :=
  .seq (.block (verifyPro p))
    (.seq (hashM' p [.mem vSig, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)
      (verifyTail p f g))

/-- `verify` with the body `body`: 0 unless `ctx_len < 256` and `sig_len`
is the signature's length; then the body. -/
def verifyWith (body : Prog isa) : Prog isa :=
  leaf (.seq (.block [.mov .eax (.mem Shake.aCtxLen), .alu .cmp .eax (.imm 256)])
    (.ite .b
      (.seq (.block [.mov .eax (.mem vSigLen), .alu .cmp .eax (.imm (BitVec.ofNat 32 p.sigLen))])
        (.ite .e body (.block [.mov .eax (.imm 0)])))
      (.block [.mov .eax (.imm 0)])))

/-- `verify` for `p`. -/
def verify : Prog isa := verifyWith p (verifyBody p f g)

end VG.Impl.SlhDsa.X86.Verify
