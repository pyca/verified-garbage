module

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Xmss
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Fors
public import VerifiedGarbage.Impl.Sha3.PPC64LE.Pieces
public import VerifiedGarbage.Spec.SlhDsa

/-!
# SLH-DSA (SHAKE) on PPC64LE: key generation and signing

As on AArch64 (`Impl/SlhDsa/AArch64/Shake.lean`), in the ELFv2 ABI's
registers:

* `keygen(seeds = r3, sk = r4, pk = r5, scratch = r6)`
  (`slh_keygen_internal`, Algorithm 18): what `thash4` needs of `PK.seed`
  (`Fns.prep`), the root of the top layer's XMSS tree (`xmssTree`, with no
  key pair to sign with, its signature to `oSigTmp`), then the keys.
* `sign(sk = r3, msg = r4, msg_len = r5, ctx = r6, ctx_len = r7,
  addrnd = r8, sig = r9, scratch = r10) -> r3` (`slh_sign`, Algorithm 22,
  and `slh_sign_internal`, Algorithm 19): if `ctx_len ≥ 256` it returns 2 at
  once. Otherwise it writes the two bytes `0 ‖ ctx_len` of the formatted
  message `M′` to `oHdr`, and computes `R = PRF_msg(SK.prf, addrnd, M′)` to
  the signature's first `n` bytes and the digest
  `H_msg(R, PK.seed, PK.root, M′)` to `oDigest`, each `SHAKE256` of the
  pieces of its message (`Impl/Sha3/PPC64LE/Pieces.lean`, over the sponge
  functions, with the Keccak state and their working space at `oStream`,
  whose address `r28` keeps); then what `thash4` needs of `PK.seed`
  (`Fns.prep`), the FORS signature of the digest and its
  public key (`forsSign`), and the `d` XMSS signatures of the hypertree
  (`xmssTree` for each layer, each signing the root of the one below, the
  first the FORS public key, at `oMsg`).

All eight arguments are in registers, so there is no stack frame: the
functions save their caller's callee-saved registers and return address in
`oTop`, which no function they call changes, and keep their own values in
callee-saved registers. In signing, `r19` = `scratch`, and while it hashes
`r20`–`r25` = `msg`, `msg_len`, `ctx`, `ctx_len`, `addrnd`, `sig`; then
`r20` = the next XMSS signature, `r21` = the layer `j`, `r22` = `idx_tree`
and `r23` = `idx_leaf`. The indices and the digits of every layer are secret
(they are read from the digest): they reach only the data of the addresses
and the masks of `xmssTree`, `forsSign` and `levels`. The only stack the
functions use is the sponge functions' frame of 48 bytes.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Shake

open VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)
open VG.Impl.Sha3.PPC64LE.Pieces (Piece Len)
open VG.Spec.SlhDsa (Params)

/-- The internal functions a parameter set's code calls: its `thash4` and
the functions above it, with their names. -/
structure Fns where
  t4name : String
  t4 : Prog isa
  /-- `thash1`, lane 0 of `thash4` alone, for the hashes whose other lanes no
  one reads: for SHAKE, `thash2`, lanes 0 and 1 alone. -/
  t1name : String
  t1 : Prog isa
  wotsName : String
  levelsName : String
  xmssName : String
  forsName : String
  /-- What `thash4` needs of `PK.seed` besides the lanes, computed once by
  the functions the Rust code calls before the trees (with `scratch` in
  `r19` and `PK.seed` at `oPkSeed`): nothing for SHAKE, the hash value
  after `PK.seed`'s block for SHA2 (`Thash4Sha2.prep`). -/
  prep : Prog isa

variable (p : Params) (f : Fns)

/-- The functions of the SHAKE parameter set `p`, named `set` (`"128s"`,
…): `vg_slhdsa_shake_thash4_n16`, `…_wots4_n16` and `…_levels_n16` for
`n = 16`, which every parameter set of that `n` shares,
`vg_slhdsa_shake_thash2_n16`, its first pair alone (`thash1`), and
`vg_slhdsa_shake_xmss_{set}` and `vg_slhdsa_shake_fors_{set}`. -/
def Fns.ofShake (set : String) : Fns where
  t4name := s!"vg_slhdsa_shake_thash4_n{p.n}"
  t4 := Thash4.thash4 p.n
  t1name := s!"vg_slhdsa_shake_thash2_n{p.n}"
  t1 := Thash4.thash2 p.n
  wotsName := s!"vg_slhdsa_shake_wots4_n{p.n}"
  levelsName := s!"vg_slhdsa_shake_levels_n{p.n}"
  xmssName := s!"vg_slhdsa_shake_xmss_{set}"
  forsName := s!"vg_slhdsa_shake_fors_{set}"
  prep := .block []

/-- The functions of the SHA2 parameter set `p`, named `set`, over the
`thash4` `t4` and `thash1` `t1`: `vg_slhdsa_sha2_thash4_n16`,
`vg_slhdsa_sha2_thash1_n16`, … as `Fns.ofShake` names them for SHAKE; `prep`
computes `thash4`'s table. -/
def Fns.ofSha2 (t4 t1 prep : Prog isa) (set : String) : Fns where
  t4name := s!"vg_slhdsa_sha2_thash4_n{p.n}"
  t4 := t4
  t1name := s!"vg_slhdsa_sha2_thash1_n{p.n}"
  t1 := t1
  wotsName := s!"vg_slhdsa_sha2_wots4_n{p.n}"
  levelsName := s!"vg_slhdsa_sha2_levels_n{p.n}"
  xmssName := s!"vg_slhdsa_sha2_xmss_{set}"
  forsName := s!"vg_slhdsa_sha2_fors_{set}"
  prep := prep

/-- The layout for `p`. -/
def layout : Layout := ⟨p.n, p.len⟩

/-- The code of `levels`, `xmssTree` and `forsSign` for `p`. -/
def levelsCode : Prog isa := Tree.levels (layout p) f.t4name f.t4
def xmssCode : Prog isa := Xmss.xmssTree (layout p) p.hp f.t4name f.wotsName f.levelsName f.t4
def forsCode : Prog isa := Fors.forsSign (layout p) p.a p.k f.t4name f.levelsName f.t4

/-- Lane `c` in `scratch`: lanes `A` and `B` of key pair `c / 2`, `A` first. -/
def laneOff (c : Nat) : Nat := if c % 2 = 0 then Layout.laneA (c / 2) else Layout.laneB (c / 2)

/-- `PK.seed` (at `oPkSeed`) to every lane of `A` and `B`: each doubleword
loaded once to `r7`, then stored to the eight lanes. -/
def seedLanes : List Instr :=
  (List.range (p.n / 8)).flatMap fun w =>
    .load .d .r7 .r19 (Layout.oPkSeed + 8 * w) :: (List.range 8).flatMap fun c => [.store .d .r7 .r19 (laneOff c + 8 * w)]

/-- Where lane `c`'s address is in `scratch`: lanes `A` and `B` of key
pair `c / 2`, `A` first. -/
def adrsAt (c : Nat) : Nat :=
  (if c % 2 = 0 then Layout.laneA (c / 2) else Layout.laneB (c / 2)) + (layout p).adrsOff

/-- Every lane's layer address `layer` (a register) and tree address
`tree` (a register, a 64-bit integer: bytes 4–7 are 0 and 8–15 its
big-endian bytes), through `r7` and `r9`: stored byte-reversed in the first
lane, whose two doublewords are then copied to the other seven. -/
def treeLanes (layer tree : Reg) : List Instr :=
  [.li .r7 0, .li .r9 (adrsAt p 0), .storeRev .w layer .r19 .r9, .store .w .r7 .r19 (adrsAt p 0 + 4),
    .li .r9 (adrsAt p 0 + 8), .storeRev .d tree .r19 .r9,
    .load .d .r7 .r19 (adrsAt p 0), .load .d .r9 .r19 (adrsAt p 0 + 8)] ++
  (List.range 7).flatMap fun c => [.store .d .r7 .r19 (adrsAt p (c + 1)), .store .d .r9 .r19 (adrsAt p (c + 1) + 8)]

/-- The registers the functions the Rust code calls save at `oTop`. -/
def topSaved : List Reg := [.r19, .r20, .r21, .r22, .r23, .r24, .r25, .r28]

/-! ## Key generation -/

/-- The keys: `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root` to `sk` (`r20`) and
`PK.seed ‖ PK.root` to `pk` (`r21`). -/
def writeKeys : List Instr :=
  (List.range 4).flatMap (fun c => copyWords .r20 (p.n * c) .r19 (Layout.oKeys + 32 * c) (p.n / 8)) ++
    (List.range 2).flatMap (fun c => copyWords .r21 (p.n * c) .r19 (Layout.oKeys + 64 + 32 * c) (p.n / 8))

/-- `keygen` for `p`. -/
def keyGen : Prog isa :=
  .seq (.block (saveRegsAt Layout.oTop .r6 topSaved ++ [mov .r19 .r6, mov .r20 .r4, mov .r21 .r5] ++
      (List.range 3).flatMap (fun c => copyWords .r19 (Layout.oKeys + 32 * c) .r3 (p.n * c) (p.n / 8)) ++
      seedLanes p ++ [.li .r10 (p.d - 1), .li .r11 0] ++ treeLanes p .r10 .r11 ++
      [mov .r3 .r19] ++ movV .r4 0xffffffff ++ lea .r5 .r19 Layout.oSigTmp))
    (.seq f.prep (.seq (.call f.xmssName (xmssCode p f))
      (.block (copyWords .r19 Layout.oPkRoot .r19 Layout.oMsg (p.n / 8) ++ writeKeys p ++
        restoreRegsAt Layout.oTop topSaved))))

/-! ## Signing -/

/-- `SHAKE256(x₁ ‖ … ‖ xᵢ ‖ M′, len)` to `o(dst)`, for the pieces `xs` of
`n` bytes each, and `M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (its header at `oHdr`,
`ctx` and its length in `r22` and `r23`, `M` and its length in `r20` and
`r21`), with the Keccak state at `r28`. -/
def hashM' (xs : List Piece) (dst : Reg) (o len : Nat) : Prog isa :=
  Impl.Sha3.PPC64LE.Pieces.hash .r28
    (xs ++ [⟨.r19, Layout.oHdr, .imm 2⟩, ⟨.r22, 0, .reg .r23⟩, ⟨.r20, 0, .reg .r21⟩]) dst o len

/-- A piece of `n` bytes at `b + o`. -/
def piece (b : Reg) (o : Nat) : Piece := ⟨b, o, .imm p.n⟩

/-- `idx_tree` (the `⌈(h - h/d)/8⌉` bytes after `md`, mod `2^(h - h/d)`) to
`r22` and `idx_leaf` (the `⌈h/8d⌉` bytes after them, mod `2^(h/d)`) to `r23`,
from 8 bytes read big-endian (`ldbrx`). -/
def parseIdx : List Instr :=
  let tb := p.h - p.h / p.d
  [.li .r9 (Layout.oDigest + p.mdLen), .loadRev .d .r10 .r19 .r9] ++
    (if p.treeIdxLen < 8 then [.lsr .d .r10 .r10 (64 - 8 * p.treeIdxLen)] else []) ++
    (if tb < 64 then [.lsl .r10 .r10 (64 - tb), .lsr .d .r10 .r10 (64 - tb)] else []) ++
    [mov .r22 .r10] ++
    [.li .r9 (Layout.oDigest + p.mdLen + p.treeIdxLen), .loadRev .d .r10 .r19 .r9,
      .lsr .d .r10 .r10 (64 - 8 * p.leafIdxLen)] ++ movV .r11 (2 ^ p.hp - 1) ++ [.logic .and .r23 .r10 .r11]

/-- One layer `j` (`r21`) of the hypertree: the lanes' layer and tree
addresses, `xmssTree` signing `oMsg` by `idx_leaf` to the next XMSS
signature (`r20`), its root to `oMsg`; then the next layer's indices, with
`r9 = 0` after the last. -/
def layerBody : Prog isa :=
  .seq (.block (treeLanes p .r21 .r22 ++ [mov .r3 .r19, mov .r4 .r23, mov .r5 .r20]))
    (.seq (.call f.xmssName (xmssCode p f))
      (.block ([.addi .r20 .r20 p.xmssSigLen] ++ movV .r11 (2 ^ p.hp - 1) ++
        [.logic .and .r23 .r22 .r11, .lsr .d .r22 .r22 p.hp, .addi .r21 .r21 1,
          .subi .r9 .r21 p.d])))

/-- The body, with `R` computed by `hR` and the digest by `hD`: the
arguments kept and the keys, `R`, the digest, then `PK.seed` in the lanes,
FORS and the hypertree. -/
def signBodyWith (hR hD : Prog isa) : Prog isa :=
  .seq (.block (saveRegsAt Layout.oTop .r10 topSaved ++
      [mov .r19 .r10, mov .r20 .r4, mov .r21 .r5, mov .r22 .r6, mov .r23 .r7, mov .r24 .r8, mov .r25 .r9,
        .addi .r28 .r19 Layout.oStream, .li .r9 0, .stb .r9 .r19 Layout.oHdr, .stb .r23 .r19 (Layout.oHdr + 1)] ++
      (List.range 4).flatMap (fun c => copyWords .r19 (Layout.oKeys + 32 * c) .r3 (p.n * c) (p.n / 8))))
    (.seq hR
      (.seq hD
        (.seq f.prep
        (.seq (.block (seedLanes p ++ parseIdx p ++ [.li .r10 0] ++ treeLanes p .r10 .r22 ++
            [mov .r3 .r19, .addi .r4 .r25 p.n, mov .r5 .r23]))
          (.seq (.call f.forsName (forsCode p f))
            (.seq (.block ([.li .r21 0] ++ lea .r20 .r25 (p.n + p.forsSigLen)))
              (.seq (.loop (layerBody p f) (.nonzero .d .r9))
                (.block (restoreRegsAt Layout.oTop topSaved ++ [.li .r3 1])))))))))

/-- The body, with SHAKE's hashes. -/
def signBody : Prog isa :=
  signBodyWith p f (hashM' [piece p .r19 Layout.oSkPrf, piece p .r24 0] .r25 0 p.n)
    (hashM' [piece p .r25 0, piece p .r19 Layout.oPkSeed, piece p .r19 Layout.oPkRoot] .r19 Layout.oDigest p.m)

/-- `sign` for `p` with the body `b`: 2 if `ctx_len ≥ 256`, else the body. -/
def signWith (b : Prog isa) : Prog isa :=
  .seq (.block [.lsr .d .r11 .r7 8]) (.ite (.nonzero .d .r11) (.block [.li .r3 2]) b)

/-- `sign` for `p`. -/
def sign : Prog isa := signWith (signBody p f)

end VG.Impl.SlhDsa.PPC64LE.Shake
