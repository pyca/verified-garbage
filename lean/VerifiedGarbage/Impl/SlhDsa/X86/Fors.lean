module

public import VerifiedGarbage.Impl.SlhDsa.X86.Tree

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): FORS

`forsSign(sig, kp)`, cdecl, with `scratch` in `ebx`, writes the FORS
signature (`fors_sign`, Algorithm 16) of the message digest `md` at
`oDigest` to the `k(1 + a)·n` bytes at `sig`, and the FORS public key it
gives (`fors_pkFromSig`, Algorithm 17), `T_k` of the `k` roots, to the `n`
bytes at `oMsg`, for the key pair `kp` of the tree whose layer (0) and tree
addresses, and `PK.seed`, the caller has put in the lanes `A` and `B`, as
x86-64's (`Impl/SlhDsa/X86_64/Fors.lean`). It reads `⌈k·a / 8⌉ + 3` bytes of
the digest.

It computes the `k` indices `base_2b(md, a, k)` to `oFidx` (`indices`:
index `t` is bits `t·a` to `t·a + a - 1` of `md`, most significant first, of
the four bytes from byte `⌊t·a / 8⌋`). Each tree `t` is computed as
`U = 2^(a-s)` subtrees of height `s = min(a, 9)`, so that the nodes of one
fit at `oN`: for each, its leaves four at a time, each `F` of the private key
value `PRF(PK.seed, SK.seed, ADRS)` (`fors_skGen` and `fors_node`,
Algorithms 14 and 15), the private key value of the tree's index XORed into
the signature's under a mask; then its heights (`levels`), its root to the
subtree roots at `oRoots`; then, if `U > 1`, the heights of the tree over the
subtree roots, copied to `oN`. Every node of the authentication path is in
one of them, which XORs it into the signature's, zeroed before the tree. The
root goes to lane 0 of the lanes `B`, as the `t`-th string of `T_k`'s
message; after the last tree, its address gets the type `FORS_ROOTS` and
`T_k` gives the public key.

Registers: `ebx` = `scratch`, `esi` = the tree `t`, `edi` = the subtree's
first leaf `u·2^s`, plus the leaf `j` of the subtree in the leaves' loop
(`j = edi mod 2^s`); variable 0 of frame 2: the tree's index (secret),
variable 1: `u·2^s` across the subtree's `levels`, whose path pointer goes
in `edi`; `sig` and `kp` are read from the stack.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Fors

open VG.X86

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

variable (L : Layout) (a k : Nat) (t4name levelsName : String) (t4 : Prog isa)

/-- The height of the subtrees. -/
def s : Nat := min a 9

/-- Variable `i` of frame 2. -/
def var (i : Nat) : MemOp := at_ .ebx (Layout.oVar 2 i)

/-- The arguments, in the leaf's body. -/
def aSig : MemOp := argAt 0
def aKp : MemOp := argAt 1

/-- Index `t`: bits `t·a` to `t·a + a - 1` of `md`. -/
def index (t : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .ebx (Layout.oDigest + t * a / 8))), .bswap .eax,
    .shift .shr .eax (32 - t * a % 8 - a), .alu .and .eax (.imm (BitVec.ofNat 32 (2 ^ a - 1))),
    .store (at_ .ebx (Layout.oFidx + 8 * t)) .eax]

/-- The indices, then tree 0. -/
def indices : List Instr := (List.range k).flatMap (index a) +++ [.mov .esi (.imm 0)]

/-- `edx ← sig + t·(a + 1)·n`, the tree's signature. -/
def treeSig : List Instr :=
  [.mov .edx (.reg .esi)] +++ mulN ((a + 1) * L.n) .edx +++ [.alu .add .edx (.mem aSig)]

/-- Lane `k'`'s address for leaf `j + k'` of the subtree (`ecx` its index in
the sequence of all trees' leaves) with the type `ty`. -/
def leafAdrs (ty : Nat) (k' : Nat) : List Instr :=
  setField .ebx (Layout.laneA k' + L.adrsOff + 16) ty +++
    setFieldM .ebx (Layout.laneA k' + L.adrsOff + 20) .esp (20 + 4 * 1) +++
    setField .ebx (Layout.laneA k' + L.adrsOff + 24) 0 +++
    [.mov .edx (.reg .ecx), .alu .add .edx (.imm (BitVec.ofNat 32 k'))] +++
    setFieldR .ebx (Layout.laneA k' + L.adrsOff + 28) .edx

/-- Lane `k'`'s private key value XORed into the signature's (at `edx`)
under the mask of `u·2^s + j + k' = index` (in `ecx`). -/
def captureSk (k' : Nat) : List Instr :=
  [.mov .eax (.reg .edi), .alu .add .eax (.imm (BitVec.ofNat 32 k')),
    .alu .xor .eax (.mem (var 0)), .alu .sub .eax (.imm 1), .shift .shr .eax 31, .mov .ecx (.imm 0),
    .alu .sub .ecx (.reg .eax)] +++
  (List.range (L.n / 4)).flatMap fun w =>
    [.mov .eax (.mem (at_ .ebx (Layout.laneA k' + L.msgOff + 4 * w))), .alu .and .eax (.reg .ecx),
      .alu .xor .eax (.mem (at_ .edx (4 * w))), .store (at_ .edx (4 * w)) .eax]

/-- `ecx ← t·2^a + u·2^s + j`, the first leaf's index in the sequence of all
trees' leaves. -/
def leafIdx : List Instr :=
  [.mov .ecx (.reg .esi), .imul3 .ecx .ecx (BitVec.ofNat 32 (2 ^ a)), .alu .add .ecx (.reg .edi)]

/-- Four leaves `j` to `j + 3` of the subtree: the private key values, their
capture, the leaves to the nodes; then `j + 4`, clearing ZF while below `2^s`. -/
def leafBody : Prog isa :=
  .seq (.block (leafIdx a +++
      (List.range 4).flatMap (fun k' => leafAdrs L 6 k' +++
        copyWords .ebx (Layout.laneA k' + L.msgOff) .ebx Layout.oSkSeed (L.n / 4))))
    (.seq (thashCall t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
      (.seq (.block (treeSig L a +++ (List.range 4).flatMap (captureSk L) +++
          (List.range 4).flatMap (fun k' => setField .ebx (Layout.laneA k' + L.adrsOff + 16) 3)))
        (.seq (thashCall t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
          (.block ([.mov .edx (.reg .edi), .alu .and .edx (.imm (BitVec.ofNat 32 (2 ^ s a - 1)))] +++ mulN L.n .edx +++
            [.alu .add .edx (.reg .ebx)] +++
            (List.range 4).flatMap (fun k' =>
              copyWords .edx (Layout.oN + L.n * k') .ebx (Layout.laneA k' + L.msgOff) (L.n / 4)) +++
            [.alu .add .edi (.imm 4), .mov .eax (.reg .edi), .alu .and .eax (.imm (BitVec.ofNat 32 (2 ^ s a - 1))), .alu .cmp .eax (.imm 0)])))))

/-- The heights of the subtree from `u·2^s` (`levels` from its `2^s` leaves,
the path's nodes from the tree's signature's second), its root to the
subtree roots. The leaves leave `edi` at the next subtree's first leaf;
`u·2^s` waits in variable 1 across `levels`. -/
def subtreeHeights : Prog isa :=
  .seq (.block ([.alu .sub .edi (.imm (BitVec.ofNat 32 (2 ^ s a))), .store (var 1) .edi, .mov .ecx (.reg .esi),
      .imul3 .ecx .ecx (BitVec.ofNat 32 (2 ^ a)), .alu .add .ecx (.reg .edi), .shift .shr .ecx 1] +++
      Tree.setParams (.mem (var 0)) (.reg .edi) (.reg .ecx) (.imm 3) (.mem aKp) +++
      treeSig L a +++ [.mov .edi (.reg .edx), .alu .add .edi (.imm (BitVec.ofNat 32 L.n))] +++
      scr .eax Layout.oN +++ [.mov .ecx (.imm (BitVec.ofNat 32 (2 ^ s a))), .mov .edx (.imm 0)]))
    (.seq (callWith [.edi, .edx, .ecx, .eax] levelsName (Tree.levels L t4name t4))
      (.seq (.block [.mov .edi (.mem (var 1))]) (.block ([.mov .edx (.reg .edi)] +++
        (if s a = 0 then [] else [.shift .shr .edx (s a)]) +++ mulN L.n .edx +++
        [.alu .add .edx (.reg .ebx)] +++ copyWords .edx Layout.oRoots .ebx Layout.oN (L.n / 4)))))

/-- A subtree: its leaves, its heights; then the next, setting ZF after the
last. -/
def subtreeBody : Prog isa :=
  .seq (.loop (leafBody L a t4name t4) .ne)
    (.seq (subtreeHeights L a t4name levelsName t4)
      (.block [.alu .add .edi (.imm (BitVec.ofNat 32 (2 ^ s a))), .alu .cmp .edi (.imm (BitVec.ofNat 32 (2 ^ a)))]))

/-- Where the tree's root is after `topHeights`' heights: the first node, or
the first subtree root if there is one subtree. -/
def rootOff : Nat := if s a < a then Layout.oN else Layout.oRoots

/-- The heights above the subtrees (`levels` from the `2^(a-s)` subtree
roots, for `a > s`, copied to the nodes, where `levels` has room for the 8
nodes past them), and the tree's root to lane 0 of the lanes `B`. -/
def topHeights : Prog isa :=
  .seq (if s a < a then
      .seq (.block (copyWords .ebx Layout.oN .ebx Layout.oRoots (2 ^ (a - s a) * L.n / 4) +++
          [.mov .eax (.mem (var 0)), .shift .shr .eax (s a), .mov .ecx (.reg .esi)] +++
          (if a - s a - 1 = 0 then [] else [.imul3 .ecx .ecx (BitVec.ofNat 32 (2 ^ (a - s a - 1)))]) +++
          Tree.setParams (.reg .eax) (.imm 0) (.reg .ecx) (.imm 3) (.mem aKp) +++
          treeSig L a +++ [.mov .edi (.reg .edx), .alu .add .edi (.imm (BitVec.ofNat 32 (L.n + s a * L.n)))] +++
          scr .eax Layout.oN +++
          [.mov .ecx (.imm (BitVec.ofNat 32 (2 ^ (a - s a)))), .mov .edx (.imm (BitVec.ofNat 32 (s a)))]))
        (callWith [.edi, .edx, .ecx, .eax] levelsName (Tree.levels L t4name t4))
    else .block [])
    (.block ([.mov .edx (.reg .esi)] +++ mulN L.n .edx +++ [.alu .add .edx (.reg .ebx)] +++
      copyWords .edx (Layout.laneB 0 + L.msgOff) .ebx (rootOff a) (L.n / 4)))

/-- Tree `t`: its index, its signature zeroed, its subtrees and the heights
above them; then `t + 1`, setting ZF after the last. -/
def treeBody : Prog isa :=
  .seq (.block ([.mov .eax (.reg .esi), .imul3 .eax .eax 8, .alu .add .eax (.reg .ebx),
      .mov .eax (.mem (at_ .eax Layout.oFidx)), .store (var 0) .eax] +++ treeSig L a +++ zeroWords .edx 0 ((a + 1) * L.n / 4) +++
      [.mov .edi (.imm 0)]))
    (.seq (.loop (subtreeBody L a t4name levelsName t4) .ne)
      (.seq (topHeights L a t4name levelsName t4)
        (.block [.alu .add .esi (.imm 1), .alu .cmp .esi (.imm (BitVec.ofNat 32 k))])))

/-- `T_k` of the roots, with the type `FORS_ROOTS`, to `oMsg`. -/
def pkFors : Prog isa :=
  .seq (.block (setField .ebx (Layout.laneB 0 + L.adrsOff + 16) 4 +++
      setFieldM .ebx (Layout.laneB 0 + L.adrsOff + 20) .esp (20 + 4 * 1) +++
      setField .ebx (Layout.laneB 0 + L.adrsOff + 24) 0 +++ setField .ebx (Layout.laneB 0 + L.adrsOff + 28) 0))
    (.seq (thashCall t4name t4 Layout.oB Layout.strideB (L.n + 32 + k * L.n))
      (.block (copyWords .ebx Layout.oMsg .ebx (Layout.laneB 0 + L.msgOff) (L.n / 4))))

/-- `forsSign` for the FORS parameters `a` and `k`. -/
def forsSign : Prog isa :=
  leaf (.seq (.block (indices a k))
    (.seq (.loop (treeBody L a k t4name levelsName t4) .ne) (pkFors L k t4name t4)))

end VG.Impl.SlhDsa.X86.Fors
