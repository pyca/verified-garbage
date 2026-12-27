module

public import VerifiedGarbage.Impl.SlhDsa.X86.Xmss
public import VerifiedGarbage.Impl.SlhDsa.X86.Fors
public import VerifiedGarbage.Impl.Sha3.X86.Stream
public import VerifiedGarbage.Spec.SlhDsa

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): key generation and signing

* `keygen(seeds, sk, pk, scratch)` (`slh_keygen_internal`, Algorithm 18):
  the root of the top layer's XMSS tree (`xmssTree`, with no key pair to
  sign with, its signature to `oSigTmp`), then the keys.
* `sign(sk, msg, msg_len, ctx, ctx_len, addrnd, sig, scratch) -> eax`
  (`slh_sign`, Algorithm 22, and `slh_sign_internal`, Algorithm 19): if
  `ctx_len ≥ 256` it returns 2 at once. Otherwise it stores the two bytes
  `0 ‖ ctx_len` of the formatted message `M′` in `scratch` (`oHdr`), and
  computes `R = PRF_msg(SK.prf, addrnd, M′)` to the signature's first `n`
  bytes and the digest `H_msg(R, PK.seed, PK.root, M′)` to `oDigest`, each
  by absorbing the pieces of its message into a Keccak state at `oStream`
  with the sponge functions (`vg_keccak_absorb_scratch`, `_pad_scratch`,
  `_squeeze_scratch`, with their working space at `oSigTmp`); then the FORS
  signature of the digest and its public key (`forsSign`), and the `d` XMSS
  signatures of the hypertree (`xmssTree` for each layer, each signing the
  root of the one below, the first the FORS public key, at `oMsg`).

All arguments are on the stack (cdecl); both functions are leaves, which
keep their working space in `scratch` (`ebx`). In signing, the layer is in
`esi` and the next XMSS signature's address in `edi`; the indices
`idx_tree` (two words: it has up to 63 bits) and `idx_leaf` (the variables
0, 1 and 2 of frame 3) and the digits of every layer reach only the data of
the addresses and the masks of `xmssTree`, `forsSign` and `levels`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Shake

open VG.X86
open VG.Spec.SlhDsa (Params)

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

/-- The internal functions a parameter set's code calls: the `thash4` of its
variant and the functions above it, with their names, and the `thash1` that
verification calls where it needs lane 0's output alone (`T_len`, `T_k`
and the `H`s up an authentication path): SHAKE's is its `thash4`. -/
structure Fns where
  t4name : String
  t4 : Prog isa
  wotsName : String
  levelsName : String
  xmssName : String
  forsName : String
  t1name : String := t4name
  t1 : Prog isa := t4

variable (p : Params) (f : Fns)

/-- The functions of the parameter set `p`, named `set` (`"128s"`, …),
over the `thash4` `t4` whose names end with `sfx`. -/
def Fns.ofVariant (sfx : String) (t4 : Prog isa) (set : String) : Fns where
  t4name := s!"vg_slhdsa_shake_thash4_n{p.n}{sfx}"
  t4 := t4
  wotsName := s!"vg_slhdsa_shake_wots4_n{p.n}{sfx}"
  levelsName := s!"vg_slhdsa_shake_levels_n{p.n}{sfx}"
  xmssName := s!"vg_slhdsa_shake_xmss_{set}{sfx}"
  forsName := s!"vg_slhdsa_shake_fors_{set}{sfx}"

/-- The layout for `p`. -/
def layout : Layout := ⟨p.n, p.len⟩

/-- The code of `wotsLeaves4`, `levels`, `xmssTree` and `forsSign` for `p`. -/
def levelsCode : Prog isa := Tree.levels (layout p) f.t4name f.t4
def xmssCode : Prog isa := Xmss.xmssTree (layout p) p.hp f.t4name f.wotsName f.levelsName f.t4
def forsCode : Prog isa := Fors.forsSign (layout p) p.a p.k f.t4name f.levelsName f.t4

/-- Variable `i` of frame 3: 0 and 1 the low and high words of `idx_tree`, 2
`idx_leaf`, 3 the two bytes `0 ‖ ctx_len`. -/
def var (i : Nat) : MemOp := at_ .ebx (Layout.oVar 3 i)
def oHdr : Nat := Layout.oVar 3 3

/-- The sponge functions' working space. -/
def oKs : Nat := Layout.oSigTmp

/-- `PK.seed` (at `oPkSeed`) to every lane of `A` and `B`. -/
def seedLanes : List Instr :=
  (List.range 4).flatMap fun k =>
    copyWords .ebx (Layout.laneA k) .ebx Layout.oPkSeed (p.n / 4) +++
      copyWords .ebx (Layout.laneB k) .ebx Layout.oPkSeed (p.n / 4)

/-- Every lane's layer address `layer` (a register) and tree address (the
64-bit integer in variables 0 and 1: bytes 4–7 are 0 and 8–15 its big-endian
bytes), through `eax`. -/
def treeLanes (layer : Reg) : List Instr :=
  (List.range 4).flatMap fun k => (List.range 2).flatMap fun b =>
    let o := (if b = 0 then Layout.laneA k else Layout.laneB k) + (layout p).adrsOff
    setFieldR .ebx o layer +++ setField .ebx (o + 4) 0 +++ setFieldM .ebx (o + 8) .ebx (Layout.oVar 3 1) +++
      setFieldM .ebx (o + 12) .ebx (Layout.oVar 3 0)

/-! ## Key generation -/

/-- The arguments of key generation, in the leaf's body. -/
def kSeeds : MemOp := argAt 0
def kSk : MemOp := argAt 1
def kPk : MemOp := argAt 2
def kScr : MemOp := argAt 3

/-- The keys: `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root` to `sk` and
`PK.seed ‖ PK.root` to `pk`. -/
def writeKeys : List Instr :=
  [.mov .esi (.mem kSk)] +++
    (List.range 4).flatMap (fun c => copyWords .esi (p.n * c) .ebx (Layout.oKeys + 32 * c) (p.n / 4)) +++
    [.mov .esi (.mem kPk)] +++
    (List.range 2).flatMap (fun c => copyWords .esi (p.n * c) .ebx (Layout.oKeys + 64 + 32 * c) (p.n / 4))

/-- `keygen` for `p`. -/
def keyGen : Prog isa :=
  leaf (.seq (.block ([.mov .ebx (.mem kScr), .mov .esi (.mem kSeeds)] +++
      (List.range 3).flatMap (fun c => copyWords .ebx (Layout.oKeys + 32 * c) .esi (p.n * c) (p.n / 4)) +++
      seedLanes p +++ [.mov .eax (.imm 0), .store (var 0) .eax, .store (var 1) .eax,
        .mov .esi (.imm (BitVec.ofNat 32 (p.d - 1)))] +++ treeLanes p .esi +++
      scr .eax Layout.oSigTmp +++ [.mov .ecx (.imm 0x40000000)]))
    (.seq (callWith [.ecx, .eax] f.xmssName (xmssCode p f))
      (.block (copyWords .ebx Layout.oPkRoot .ebx Layout.oMsg (p.n / 4) +++ writeKeys p))))

/-! ## Signing -/

/-- The arguments of signing, in the leaf's body. -/
def aSk : MemOp := argAt 0
def aMsg : MemOp := argAt 1
def aLen : MemOp := argAt 2
def aCtx : MemOp := argAt 3
def aCtxLen : MemOp := argAt 4
def aRnd : MemOp := argAt 5
def aSig : MemOp := argAt 6
def aScr : MemOp := argAt 7

/-- An argument of a call of a sponge function. -/
inductive Arg
  /-- A word in memory (an argument of the function, or a variable). -/
  | mem (m : MemOp)
  /-- `scratch + o`. -/
  | scr (o : Nat)
  /-- An immediate. -/
  | imm (v : Nat)
  /-- `eax`, the position the previous `vg_keccak_absorb_scratch` returned. -/
  | ret

/-- Set `d` to the argument `a` (`ebx + o`, into `ebx` itself, by one add). -/
def Arg.set (d : Reg) : Arg → List Instr
  | .mem m => [.mov d (.mem m)]
  | .scr o => if d = .ebx then [.alu .add .ebx (.imm (BitVec.ofNat 32 o))] else VG.Impl.SlhDsa.X86.scr d o
  | .imm v => [.mov d (.imm (BitVec.ofNat 32 v))]
  | .ret => [.mov d (.reg .eax)]

/-- Set the arguments' registers, in order. -/
def setArgs (as : List (Reg × Arg)) : List Instr := as.flatMap fun (d, a) => a.set d

/-- The registers of a call's six and five arguments, in the order pushed.
The sixth, the sponge's working space at `scratch + oKs`, is in `ebx`, which
the callee keeps, so `ebx` is `scratch` again after `unKs`. -/
abbrev rs6 : List Reg := [.ebx, .edi, .esi, .edx, .ecx, .eax]

/-- `ebx` back to `scratch`, from the working space a call took in it. -/
def unKs : List Instr := [.alu .sub .ebx (.imm (BitVec.ofNat 32 oKs))]
abbrev rs5 : List Reg := [.edi, .esi, .edx, .ecx, .eax]

/-- Absorb `len` bytes at `src` at the position `pos` (SHAKE256's rate),
keeping the position it returns in `eax`. -/
def kabs (src len pos : Arg) : Prog isa :=
  .seq (.seq (.block (setArgs [(.edx, pos), (.eax, .scr Layout.oStream), (.ecx, .imm 136), (.esi, src), (.edi, len),
      (.ebx, .scr oKs)]))
    (.frame (.push rs6) (.call "vg_keccak_absorb_scratch" Impl.Sha3.X86.Stream.absorb) (.pop .ecx 6)))
    (.block unKs)

/-- Pad at the position `pos`, with SHAKE's suffix. -/
def kpad (pos : Arg) : Prog isa :=
  .seq (.block (setArgs [(.edx, pos), (.eax, .scr Layout.oStream), (.ecx, .imm 136), (.esi, .imm 0x1f),
      (.edi, .scr oKs)]))
    (callWith rs5 "vg_keccak_pad_scratch" Impl.Sha3.X86.Stream.pad)

/-- Squeeze `len` bytes from position 0 to `dst`. -/
def ksqz (dst : Arg) (len : Nat) : Prog isa :=
  .seq (.seq (.block (setArgs [(.eax, .scr Layout.oStream), (.ecx, .imm 136), (.edx, .imm 0), (.esi, dst),
      (.edi, .imm len), (.ebx, .scr oKs)]))
    (callWith rs6 "vg_keccak_squeeze_scratch" Impl.Sha3.X86.Stream.squeeze))
    (.block unKs)

/-- The Keccak state of the sponge, zeroed (`eax` too). -/
def zeroState : List Instr := zeroWords .ebx Layout.oStream 50

/-- `SHAKE256(x₁ ‖ … ‖ xᵢ ‖ M′, len)` to `dst`, for the strings `x` of `n`
bytes each at the arguments `xs`, `M′` the two bytes at `oHdr`, the context
string and the message. -/
def hashM' (xs : List Arg) (dst : Arg) (len : Nat) : Prog isa :=
  let pre := xs.zipIdx.foldr (fun (x, i) c => .seq (kabs x (.imm p.n) (.imm (p.n * i))) c)
    (.seq (kabs (.scr oHdr) (.imm 2) (.imm (p.n * xs.length)))
      (.seq (kabs (.mem aCtx) (.mem aCtxLen) .ret)
        (.seq (kabs (.mem aMsg) (.mem aLen) .ret) (.seq (kpad .ret) (ksqz dst len)))))
  .seq (.block zeroState) pre

/-- `idx_tree` (the `⌈(h - h/d)/8⌉` bytes after `md`, mod `2^(h - h/d)`) to
variables 0 and 1 from 8 bytes read big-endian, and `idx_leaf` (the
`⌈h/8d⌉` bytes after them, mod `2^(h/d)`) to variable 2 from 4. -/
def parseIdx : List Instr :=
  let tb := p.h - p.h / p.d
  let o := Layout.oDigest + p.mdLen
  [.mov .eax (.mem (at_ .ebx o)), .bswap .eax, .mov .ecx (.mem (at_ .ebx (o + 4))), .bswap .ecx] +++
    -- `eax:ecx`, shifted right by `64 - 8·treeIdxLen` (8 or 0) and masked to `tb` bits
    (if p.treeIdxLen < 8 then
      [.shift .shr .ecx 8, .mov .edx (.reg .eax), .imul3 .edx .edx (BitVec.ofNat 32 (2 ^ 24)), .alu .or .ecx (.reg .edx),
        .shift .shr .eax 8]
    else []) +++
    [.alu .and .eax (.imm (BitVec.ofNat 32 (2 ^ (tb - 32) - 1))), .store (var 1) .eax, .store (var 0) .ecx,
      .mov .eax (.mem (at_ .ebx (o + p.treeIdxLen))), .bswap .eax,
      .shift .shr .eax (32 - 8 * p.leafIdxLen), .alu .and .eax (.imm (BitVec.ofNat 32 (2 ^ p.hp - 1))),
      .store (var 2) .eax]

/-- The next layer's indices: `idx_leaf ← idx_tree mod 2^h′`,
`idx_tree ← idx_tree ≫ h′`. -/
def nextIdx : List Instr :=
  [.mov .eax (.mem (var 0)), .mov .ecx (.reg .eax), .alu .and .ecx (.imm (BitVec.ofNat 32 (2 ^ p.hp - 1))),
    .store (var 2) .ecx, .shift .shr .eax p.hp, .mov .ecx (.mem (var 1)), .mov .edx (.reg .ecx),
    .imul3 .edx .edx (BitVec.ofNat 32 (2 ^ (32 - p.hp))), .alu .or .eax (.reg .edx), .store (var 0) .eax,
    .shift .shr .ecx p.hp, .store (var 1) .ecx]

/-- One layer `j` (`esi`) of the hypertree: the lanes' layer and tree
addresses, `xmssTree` signing `oMsg` by `idx_leaf` to the next XMSS
signature (`edi`), its root to `oMsg`; then the next layer's indices,
setting ZF after the last. -/
def layerBody : Prog isa :=
  .seq (.block (treeLanes p .esi +++ [.mov .eax (.reg .edi), .mov .ecx (.mem (var 2))]))
    (.seq (callWith [.ecx, .eax] f.xmssName (xmssCode p f))
      (.block (nextIdx p +++ [.alu .add .edi (.imm (BitVec.ofNat 32 p.xmssSigLen)), .alu .add .esi (.imm 1),
        .alu .cmp .esi (.imm (BitVec.ofNat 32 p.d))])))

/-- What follows the digest, in every family's signing: FORS and the
hypertree, and 1 returned. -/
def signTail : Prog isa :=
  .seq (.block (parseIdx p +++ [.mov .esi (.imm 0)] +++ treeLanes p .esi +++
      [.mov .eax (.mem aSig), .alu .add .eax (.imm (BitVec.ofNat 32 p.n)), .mov .ecx (.mem (var 2))]))
    (.seq (callWith [.ecx, .eax] f.forsName (forsCode p f))
      (.seq (.block [.mov .esi (.imm 0), .mov .edi (.mem aSig),
          .alu .add .edi (.imm (BitVec.ofNat 32 (p.n + p.forsSigLen)))])
        (.seq (.loop (layerBody p f) .ne) (.block [.mov .eax (.imm 1)]))))

/-- The keys and the lanes, and the two bytes `0 ‖ ctx_len`. -/
def signPro : List Instr :=
  [.mov .ebx (.mem aScr), .mov .esi (.mem aSk)] +++
    (List.range 4).flatMap (fun c => copyWords .ebx (Layout.oKeys + 32 * c) .esi (p.n * c) (p.n / 4)) +++
    seedLanes p +++ [.mov .eax (.mem aCtxLen), .imul3 .eax .eax 256, .store (at_ .ebx oHdr) .eax]

/-- The body of signing for `ctx_len < 256`: the keys and the lanes, `R`,
the digest, FORS and the hypertree. -/
def signBody : Prog isa :=
  .seq (.block (signPro p))
    (.seq (hashM' p [.scr Layout.oSkPrf, .mem aRnd] (.mem aSig) p.n)
      (.seq (hashM' p [.mem aSig, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)
        (signTail p f)))

/-- `sign` with the body `body`: if `ctx_len < 256`, the body; otherwise 2. -/
def signWith (body : Prog isa) : Prog isa :=
  leaf (.seq (.block [.mov .eax (.mem aCtxLen), .alu .cmp .eax (.imm 256)])
    (.ite .b body (.block [.mov .eax (.imm 2)])))

/-- `sign` for `p`. -/
def sign : Prog isa := signWith (signBody p f)

end VG.Impl.SlhDsa.X86.Shake
