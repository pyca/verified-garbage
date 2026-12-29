module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Wots
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Xmss
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Fors
public import VerifiedGarbage.Impl.Sha3.AArch64.Stream
public import VerifiedGarbage.Impl.Sha3.AArch64.Scalar.Core
public import VerifiedGarbage.Impl.Sha3.AArch64.Sha3.Vector
public import VerifiedGarbage.Spec.SlhDsa

/-!
# SLH-DSA (SHAKE) on AArch64: key generation and signing

As on x86-64 (`Impl/SlhDsa/X86_64/Shake.lean`), in AAPCS64's registers:

* `keygen(seeds = x0, sk = x1, pk = x2, scratch = x3)`
  (`slh_keygen_internal`, Algorithm 18): the root of the top layer's XMSS
  tree (`xmssTree`, with no key pair to sign with, its signature to
  `oSigTmp`), then the keys.
* `sign(sk = x0, msg = x1, msg_len = x2, ctx = x3, ctx_len = x4,
  addrnd = x5, sig = x6, scratch = x7) -> w0` (`slh_sign`, Algorithm 22,
  and `slh_sign_internal`, Algorithm 19): if `ctx_len ≥ 256` it returns 2 at
  once. Otherwise it writes the two bytes `0 ‖ ctx_len` of the formatted
  message `M′` to `oHdr`, and computes `R = PRF_msg(SK.prf, addrnd, M′)` to
  the signature's first `n` bytes and the digest
  `H_msg(R, PK.seed, PK.root, M′)` to `oDigest`, each by absorbing the
  pieces of its message into a Keccak state at `oStream` with the sponge
  functions (`vg_keccak_absorb_scratch`, `_pad_scratch`,
  `_squeeze_scratch`, over the single-state permutation of the variant,
  `Fns.keccak`); then the FORS signature of the digest and its public key
  (`forsSign`), and the `d` XMSS signatures of the hypertree (`xmssTree` for
  each layer, each signing the root of the one below, the first the FORS
  public key, at `oMsg`).

All eight arguments are in registers, so there is no stack frame: the
functions save their caller's callee-saved registers and return address in
`oTop`, which no function they call changes, and keep their own values in
callee-saved registers. In signing, `x19` = `scratch`, and while it hashes
`x20`–`x25` = `msg`, `msg_len`, `ctx`, `ctx_len`, `addrnd`, `sig`; then
`x20` = the next XMSS signature, `x21` = the layer `j`, `x22` = `idx_tree`
and `x23` = `idx_leaf`. The indices and the digits of every layer are secret
(they are read from the digest): they reach only the data of the addresses
and the masks of `xmssTree`, `forsSign` and `levels`. The only stack the
functions use is the sponge functions' frame of 16 bytes.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Shake

open VG.AArch64
open VG.Impl.SlhDsa.AArch64.Thash4 (mov)
open VG.Spec.SlhDsa (Params)

/-- The internal functions a parameter set's code calls: the `thash4` of its
variant and the functions above it, with their names, and the single-state
Keccak of the sponge functions. -/
structure Fns where
  t4name : String
  t4 : Prog isa
  /-- `thash1`, lane 0 of `thash4` alone, for the hashes whose other lanes no
  one reads: for SHAKE, the first pair. -/
  t1name : String
  t1 : Prog isa
  wotsName : String
  /-- `wotsLeaves4`, which a variant may have its own code for. -/
  wots : Prog isa
  levelsName : String
  xmssName : String
  forsName : String
  keccak : Impl.Sha3.AArch64.Callee
  /-- What `thash4` needs of `PK.seed` besides the lanes, computed once by
  the functions the Rust code calls before the trees (with `scratch` in
  `x19` and `PK.seed` at `oPkSeed`): nothing for SHAKE, the hash value
  after `PK.seed`'s block for SHA2 (`Thash4Sha2.prep`). -/
  prep : Prog isa

variable (p : Params) (f : Fns)

/-- The single-state Keccak of the variant: FEAT_SHA3's with `sha3`, as the
two-way permutation's, and otherwise the one in general registers. Its
suffix is the two-way permutation's (`X2Permutation.suffix`). -/
def keccakOf (sha3 : Bool) : Impl.Sha3.AArch64.Callee :=
  if sha3 then Impl.Sha3.AArch64.Sha3.Vector.callee else Impl.Sha3.AArch64.Scalar.callee

/-- The hash for the parameter set named `set` carries the implementation's
suffix. The tree functions call this hash through the entry frame in the
emitted code, so their names are independent of the implementation.
WOTS and the tree levels are shared across parameter sets of the same `n`.
The code of `levels` and `forsSign` is also the same for both hash families, so
their names do not say which one. -/
def Fns.ofVariant (sha3 apple : Bool) (sfx : String) (set : String) : Fns where
  t4name := s!"vg_slhdsa_shake_thash4_n{p.n}{sfx}"
  t4 := Thash4.thash4 p.n sha3 apple
  t1name := s!"vg_slhdsa_shake_thash2_n{p.n}{sfx}"
  t1 := Thash4.thash4 p.n sha3 apple true
  wotsName := s!"vg_slhdsa_shake_wots4_n{p.n}_shared"
  wots := Wots.wotsLeaves4 ⟨p.n, p.len⟩ s!"vg_slhdsa_shake_thash4_n{p.n}{sfx}" (Thash4.thash4 p.n sha3 apple)
  levelsName := s!"vg_slhdsa_levels_n{p.n}_shared"
  xmssName := s!"vg_slhdsa_shake_xmss_{set}_shared"
  forsName := s!"vg_slhdsa_fors_{set}_shared"
  keccak := keccakOf sha3
  prep := .block []

/-- The functions of the SHA2 parameter set `p`, named `set`, over the
`thash4` `t4`, `thash1` `t1` and `wotsLeaves4` `wots` whose names end with
`sfx`: `vg_slhdsa_sha2_thash4_n16{sfx}`, `vg_slhdsa_sha2_thash1_n16{sfx}`,
`vg_slhdsa_sha2_wots4_n16{sfx}`; the tree functions call them, and the
functions the Rust code calls the variant's SHA-256 functions, through the
entry frame in the emitted code (`Fn.lean`), so the tree functions' names are
independent of the variant, and those of `levels` and `forsSign` are
`Fns.ofVariant`'s, whose code they share. The message hashes' code hashes nothing with
Keccak, so `keccak` is the general registers' (which nothing calls); `prep`
computes `thash4`'s table. -/
def Fns.ofSha2 (t4 t1 wots prep : Prog isa) (sfx : String) (set : String) : Fns where
  t4name := s!"vg_slhdsa_sha2_thash4_n{p.n}{sfx}"
  t4 := t4
  t1name := s!"vg_slhdsa_sha2_thash1_n{p.n}{sfx}"
  t1 := t1
  wotsName := s!"vg_slhdsa_sha2_wots4_n{p.n}{sfx}"
  wots := wots
  levelsName := s!"vg_slhdsa_levels_n{p.n}_shared"
  xmssName := s!"vg_slhdsa_sha2_xmss_{set}_shared"
  forsName := s!"vg_slhdsa_fors_{set}_shared"
  keccak := keccakOf false
  prep := prep

/-- The layout for `p`. -/
def layout : Layout := ⟨p.n, p.len⟩

/-- The code of `levels`, `xmssTree` and `forsSign` for `p`. -/
def levelsCode : Prog isa := Tree.levels (layout p) f.t4name f.t4
def xmssCode : Prog isa := Xmss.xmssTree (layout p) p.hp f.t4name f.wotsName f.levelsName f.t4 f.wots
def forsCode : Prog isa := Fors.forsSign (layout p) p.a p.k f.t4name f.levelsName f.t4

/-- `PK.seed` (at `oPkSeed`) to every lane of `A` and `B`. -/
def seedLanes : List Instr :=
  (List.range 4).flatMap fun k =>
    copyWords .x19 (Layout.laneA k) .x19 Layout.oPkSeed (p.n / 8) ++
      copyWords .x19 (Layout.laneB k) .x19 Layout.oPkSeed (p.n / 8)

/-- Every lane's layer address `layer` (a register) and tree address
`tree` (a register, a 64-bit integer: bytes 4–7 are 0 and 8–15 its
big-endian bytes), through `x12` and `x13`, whose high half is 0. -/
def treeLanes (layer tree : Reg) : List Instr :=
  [.rev .x12 tree, .rev32 .x13 layer] ++
  (List.range 4).flatMap fun k => (List.range 2).flatMap fun b =>
    let o := (if b = 0 then Layout.laneA k else Layout.laneB k) + (layout p).adrsOff
    [.str .x .x13 .x19 o, .str .x .x12 .x19 (o + 8)]

/-- The layer address in `x10` and the tree address in `x11`, and `PK.seed`,
to every lane: a function that the parameter sets of the same `n` share, of
both hash families. -/
def lanes : Prog isa := .block (treeLanes p .x10 .x11 ++ seedLanes p)

/-- A call of `lanes`. -/
def lanesCall : Prog isa := .call s!"vg_slhdsa_lanes_n{p.n}" (lanes p)

/-- The Keccak state of the sponge, zeroed, through `x9`. -/
def zeroState : List Instr :=
  [.addImm .x .x9 .x19 Layout.oStream] ++ zeroWords .x9 0 25

/-- The registers the functions the Rust code calls save at `oTop`. -/
def topSaved : List Reg := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x30]

/-! ## Key generation -/

/-- The keys: `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root` to `sk` (`x20`) and
`PK.seed ‖ PK.root` to `pk` (`x21`). -/
def writeKeys : List Instr :=
  (List.range 4).flatMap (fun c => copyWords .x20 (p.n * c) .x19 (Layout.oKeys + 32 * c) (p.n / 8)) ++
    (List.range 2).flatMap (fun c => copyWords .x21 (p.n * c) .x19 (Layout.oKeys + 64 + 32 * c) (p.n / 8))

/-- `keygen` for `p`. -/
def keyGen : Prog isa :=
  .seq (.seq (.block (saveRegsAt Layout.oTop .x3 topSaved ++ [mov .x19 .x3, mov .x20 .x1, mov .x21 .x2] ++
        (List.range 3).flatMap (fun c => copyWords .x19 (Layout.oKeys + 32 * c) .x0 (p.n * c) (p.n / 8)) ++
        [.movz .x .x10 (BitVec.ofNat 16 (p.d - 1)) 0, .movz .x .x11 0 0]))
      (.seq (lanesCall p) (.block ([mov .x0 .x19] ++ movV .x1 0xffffffff ++ lea .x2 .x19 Layout.oSigTmp))))
    (.seq f.prep (.seq (.call f.xmssName (xmssCode p f))
      (.block (copyWords .x19 Layout.oPkRoot .x19 Layout.oMsg (p.n / 8) ++ writeKeys p ++
        restoreRegsAt Layout.oTop topSaved))))

/-! ## Signing -/

/-- An argument of a call. -/
inductive Arg
  /-- A register. -/
  | reg (r : Reg)
  /-- `scratch + o`. -/
  | scr (o : Nat)
  /-- An immediate. -/
  | imm (v : Nat)
  /-- `x0`, the previous call's result. -/
  | ret

/-- Move the argument `a` into `d`. -/
def Arg.mov (d : Reg) : Arg → List Instr
  | .reg r => [Thash4.mov d r]
  | .scr o => lea d .x19 o
  | .imm v => movV d v
  | .ret => [Thash4.mov d .x0]

/-- A call of `c`, named `n`, with the arguments `as` in `x0`, `x1`, …,
after `x2 ← pos` (first, as it may be `x0`, the previous call's result). -/
def callA (n : String) (c : Prog isa) (pos : Arg) (as : List (Reg × Arg)) : Prog isa :=
  .seq (.block (pos.mov .x2 ++ as.flatMap fun (d, a) => a.mov d)) (.call n c)

/-- Absorb `len` bytes at `src` at the position `pos` (SHAKE256's rate). -/
def kabs (src len pos : Arg) : Prog isa :=
  callA ("vg_keccak_absorb_scratch" ++ f.keccak.suffix) (Impl.Sha3.AArch64.Stream.absorbWith f.keccak) pos
    [(.x0, .scr Layout.oStream), (.x1, .imm 136), (.x3, src), (.x4, len), (.x5, .scr (Layout.oStream + 200))]

/-- Pad at the position `pos`, with SHAKE's suffix. -/
def kpad (pos : Arg) : Prog isa :=
  callA ("vg_keccak_pad_scratch" ++ f.keccak.suffix) (Impl.Sha3.AArch64.Stream.padWith f.keccak) pos
    [(.x0, .scr Layout.oStream), (.x1, .imm 136), (.x3, .imm 0x1f), (.x4, .scr (Layout.oStream + 200))]

/-- Where the strings a hash absorbs before `M′` are put together, at most 96
bytes, and after them the return address of `msgHash`: past the sponge's
working space, in the lanes, which are written after the hashes. -/
def oBuf : Nat := Layout.oStream + 848
def oLr : Nat := oBuf + 96

/-- The Keccak state of `SHAKE256(B ‖ M′)` to `oStream`, for the `x10` bytes `B`
at `oBuf` and `M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (its header at `oHdr`, `ctx` and its
length in `x22` and `x23`, `M` and its length in `x20` and `x21`): a function
that signing and verification of every parameter set share. -/
def msgHash : Prog isa :=
  .seq (.block (.str .x .x30 .x19 oLr :: zeroState))
    (.seq (kabs f (.scr oBuf) (.reg .x10) (.imm 0))
      (.seq (kabs f (.scr Layout.oHdr) (.imm 2) .ret)
        (.seq (kabs f (.reg .x22) (.reg .x23) .ret)
          (.seq (kabs f (.reg .x20) (.reg .x21) .ret)
            (.seq (kpad f .ret) (.block [.ldr .x .x30 .x19 oLr]))))))

/-- The register and the offset of the memory an argument names. -/
def Arg.loc : Arg → Reg × Nat
  | .reg r => (r, 0)
  | .scr o => (.x19, o)
  | _ => (.x19, 0)

/-- `SHAKE256(x₁ ‖ … ‖ xᵢ ‖ M′, len)` to `dst` (whole words of it), for the
strings `x` of `n` bytes each at the arguments `xs`, `M′` as `msgHash` has it,
and `len` at most the rate: the state's first bytes. -/
def hashM' (xs : List Arg) (dst : Arg) (len : Nat) : Prog isa :=
  .seq (.block (xs.zipIdx.flatMap (fun (x, i) => copyWords .x19 (oBuf + p.n * i) x.loc.1 x.loc.2 (p.n / 8)) ++
      movV .x10 (p.n * xs.length)))
    (.seq (.call "vg_slhdsa_shake_msg_shared" (msgHash f))
      (.block (copyWords dst.loc.1 dst.loc.2 .x19 Layout.oStream ((len + 7) / 8))))

/-- `idx_tree` (the `⌈(h - h/d)/8⌉` bytes after `md`, mod `2^(h - h/d)`) to
`x22` and `idx_leaf` (the `⌈h/8d⌉` bytes after them, mod `2^(h/d)`) to `x23`,
from 8 bytes read big-endian. -/
def parseIdx : List Instr :=
  let tb := p.h - p.h / p.d
  lea .x9 .x19 (Layout.oDigest + p.mdLen) ++ [.ldr .x .x10 .x9 0, .rev .x10 .x10] ++
    (if p.treeIdxLen < 8 then [.lsr .x .x10 .x10 (64 - 8 * p.treeIdxLen)] else []) ++
    (if tb < 64 then [.lsl .x .x10 .x10 (64 - tb), .lsr .x .x10 .x10 (64 - tb)] else []) ++
    [mov .x22 .x10] ++
    lea .x9 .x19 (Layout.oDigest + p.mdLen + p.treeIdxLen) ++ [.ldr .x .x10 .x9 0, .rev .x10 .x10,
      .lsr .x .x10 .x10 (64 - 8 * p.leafIdxLen)] ++ movV .x11 (2 ^ p.hp - 1) ++ [.logic .and .x .x23 .x10 .x11]

/-- One layer `j` (`x21`) of the hypertree: the lanes' layer and tree
addresses (and `PK.seed` again), `xmssTree` signing `oMsg` by `idx_leaf` to the next XMSS
signature (`x20`), its root to `oMsg`; then the next layer's indices, with
`x9 = 0` after the last. -/
def layerBody : Prog isa :=
  .seq (.seq (.block [mov .x10 .x21, mov .x11 .x22])
      (.seq (lanesCall p) (.block [mov .x0 .x19, mov .x1 .x23, mov .x2 .x20])))
    (.seq (.call f.xmssName (xmssCode p f))
      (.block ([.addImm .x .x20 .x20 p.xmssSigLen] ++ movV .x11 (2 ^ p.hp - 1) ++
        [.logic .and .x .x23 .x22 .x11, .lsr .x .x22 .x22 p.hp, .addImm .x .x21 .x21 1,
          .subImm .x .x9 .x21 p.d])))

/-- The body, with `R` computed by `hR` and the digest by `hD`: the
arguments kept and the keys, `R`, the digest, then `PK.seed` in the lanes
(after the hashes, whose functions may write all of their working space,
which ends past `oA`), FORS and the hypertree. -/
def signBodyWith (hR hD : Prog isa) : Prog isa :=
  .seq (.block (saveRegsAt Layout.oTop .x7 topSaved ++
      [mov .x19 .x7, mov .x20 .x1, mov .x21 .x2, mov .x22 .x3, mov .x23 .x4, mov .x24 .x5, mov .x25 .x6,
        .movz .x .x9 0 0, .strb .x9 .x19 Layout.oHdr, .strb .x23 .x19 (Layout.oHdr + 1)] ++
      (List.range 4).flatMap (fun c => copyWords .x19 (Layout.oKeys + 32 * c) .x0 (p.n * c) (p.n / 8))))
    (.seq hR
      (.seq hD
        (.seq f.prep
        (.seq (.seq (.block (parseIdx p ++ [.movz .x .x10 0 0, mov .x11 .x22]))
            (.seq (lanesCall p) (.block [mov .x0 .x19, .addImm .x .x1 .x25 p.n, mov .x2 .x23])))
          (.seq (.call f.forsName (forsCode p f))
            (.seq (.block ([.movz .x .x21 0 0] ++ lea .x20 .x25 (p.n + p.forsSigLen)))
              (.seq (.loop (layerBody p f) (.nonzero .x .x9))
                (.block (restoreRegsAt Layout.oTop topSaved ++ [.movz .x .x0 1 0])))))))))

/-- The body, with SHAKE's hashes. -/
def signBody : Prog isa :=
  signBodyWith p f (hashM' p f [.scr Layout.oSkPrf, .reg .x24] (.reg .x25) p.n)
    (hashM' p f [.reg .x25, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)

/-- `sign` for `p` with the body `b`: 2 if `ctx_len ≥ 256`, else the body. -/
def signWith (b : Prog isa) : Prog isa :=
  .seq (.block [.lsr .x .x9 .x4 8]) (.ite (.nonzero .x .x9) (.block [.movz .x .x0 2 0]) b)

/-- `sign` for `p`. -/
def sign : Prog isa := signWith (signBody p f)

end VG.Impl.SlhDsa.AArch64.Shake
