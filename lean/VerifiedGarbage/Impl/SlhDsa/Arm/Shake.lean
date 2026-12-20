module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Xmss
public import VerifiedGarbage.Impl.SlhDsa.Arm.Fors
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
public import VerifiedGarbage.Impl.Sha3.Arm.Stream
public import VerifiedGarbage.Impl.MlKem.Arm.Sample
public import VerifiedGarbage.Spec.SlhDsa
public import VerifiedGarbage.Impl.Words.Arm

/-!
# SLH-DSA (SHAKE) on ARMv7: key generation and signing

As on AArch64 (`Impl/SlhDsa/AArch64/Shake.lean`), in AAPCS's registers:

* `keygen(seeds = r0, sk = r1, pk = r2, scratch = r3)`
  (`slh_keygen_internal`, Algorithm 18): the root of the top layer's XMSS
  tree (`xmssTree`, with no key pair to sign with, its signature to
  `oSigTmp`), then the keys.
* `sign(sk = r0, msg = r1, msg_len = r2, ctx = r3, ctx_len = [sp],
  addrnd = [sp, #4], sig = [sp, #8], scratch = [sp, #12]) -> r0`
  (`slh_sign`, Algorithm 22, and `slh_sign_internal`, Algorithm 19): if
  `ctx_len ≥ 256` it returns 2 at once. Otherwise it writes the two bytes
  `0 ‖ ctx_len` of the formatted message `M′` to `oHdr`, and computes
  `R = PRF_msg(SK.prf, addrnd, M′)` to the signature's first `n` bytes and
  the digest `H_msg(R, PK.seed, PK.root, M′)` to `oDigest`, each by
  absorbing the pieces of its message into a Keccak state at `oStream` with
  the sponge functions (`vg_keccak_absorb_scratch`, `_pad_scratch`,
  `_squeeze_scratch`), each called as ML-KEM calls them
  (`Impl.MlKem.Arm.absorbCall`, …): its stack arguments in `r12` and `lr`,
  pushed in a frame of 8 bytes around the call; then the FORS signature of the digest and its
  public key (`forsSign`), and the `d` XMSS signatures of the hypertree
  (`xmssTree` for each layer, each signing the root of the one below, the
  first the FORS public key, at `oMsg`).

The functions save their caller's callee-saved registers and return address
in `oTop`, which no function they call changes, and keep their own values in
callee-saved registers. In signing, `r4` = `scratch`, and while it hashes
`r5`–`r10` = `msg`, `msg_len`, `ctx`, `ctx_len`, `addrnd`, `sig`; then
`r5` = the next XMSS signature, `r6` = the layer `j`, `r7` and `r8` = the low
and high words of `idx_tree`, and `r9` = `idx_leaf`, with `r10` = `sig`.
The indices and the digits of every layer are secret (they are read from the
digest): they reach only the data of the addresses and the masks of
`xmssTree`, `forsSign` and `levels`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Shake

open VG.Arm
open VG.Spec.SlhDsa (Params)

/-- The internal functions a parameter set's code calls: its `thash4` and
the functions above it, with their names. -/
structure Fns where
  t4name : String
  t4 : Prog isa
  wotsName : String
  levelsName : String
  xmssName : String
  forsName : String

variable (p : Params) (f : Fns)

/-- The functions of the SHAKE parameter set `p`, named `set` (`"128s"`, …):
`vg_slhdsa_shake_thash4_n16`, `…_wots4_n16` and `…_levels_n16` for
`n = 16`, which every parameter set of that `n` shares, and
`vg_slhdsa_shake_xmss_{set}` and `vg_slhdsa_shake_fors_{set}`. -/
def Fns.ofSet (set : String) : Fns where
  t4name := s!"vg_slhdsa_shake_thash4_n{p.n}"
  t4 := Thash4.thash4 p.n
  wotsName := s!"vg_slhdsa_shake_wots4_n{p.n}"
  levelsName := s!"vg_slhdsa_shake_levels_n{p.n}"
  xmssName := s!"vg_slhdsa_shake_xmss_{set}"
  forsName := s!"vg_slhdsa_shake_fors_{set}"

/-- The functions of the SHA2 parameter set `p`, named `set`, over the
`thash4` `t4`: `vg_slhdsa_sha2_thash4_n16`, … as `Fns.ofSet` names them for
SHAKE. -/
def Fns.ofSha2 (t4 : Prog isa) (set : String) : Fns where
  t4name := s!"vg_slhdsa_sha2_thash4_n{p.n}"
  t4 := t4
  wotsName := s!"vg_slhdsa_sha2_wots4_n{p.n}"
  levelsName := s!"vg_slhdsa_sha2_levels_n{p.n}"
  xmssName := s!"vg_slhdsa_sha2_xmss_{set}"
  forsName := s!"vg_slhdsa_sha2_fors_{set}"

/-- The layout for `p`. -/
def layout : Layout := ⟨p.n, p.len⟩

/-- The code of `levels`, `xmssTree` and `forsSign` for `p`. -/
def levelsCode : Prog isa := Tree.levels (layout p) f.t4name f.t4
def xmssCode : Prog isa := Xmss.xmssTree (layout p) p.hp f.t4name f.wotsName f.levelsName f.t4
def forsCode : Prog isa := Fors.forsSign (layout p) p.a p.k f.t4name f.levelsName f.t4

/-- `PK.seed` (at `oPkSeed`) to the lane of `A` at `r0` and the lane of `B` at
`r1`, through `r12`; then the next lanes, and the count `r2` less one, with Z
set after the last. -/
def seedStep : List Instr :=
  copyWords .r0 0 .r4 Layout.oPkSeed (p.n / 4) ++ copyWords .r1 0 .r4 Layout.oPkSeed (p.n / 4) ++
    [.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 Layout.strideA)), .dp .add .r1 .r1 (.imm (BitVec.ofNat 32 Layout.strideB)),
      .subs .r2 .r2 (.imm 1)]

/-- `PK.seed` to every lane of `A` and `B`, a lane of each a step (`r0`,
`r1`, `r2`, `r12`). -/
def seedLanes : Prog isa :=
  .seq (.block (lea .r0 .r4 (Layout.laneA 0) ++ lea .r1 .r4 (Layout.laneB 0) ++ [.mov .r2 (.imm 4)]))
    (.loop (.block (seedStep p)) .ne)

/-- The 16 bytes of `r1`, `lr`, `r2` and `r3` to `r0`; then the next lane,
`stride` bytes on, and the count `r12` less one, with Z set after the last. -/
def adrsStep (stride : Nat) : List Instr :=
  [.str .r1 .r0 0, .str .lr .r0 4, .str .r2 .r0 8, .str .r3 .r0 12] ++
    [.dp .add .r0 .r0 (.imm (BitVec.ofNat 32 stride)), .subs .r12 .r12 (.imm 1)]

/-- The 16 bytes to the four lanes from `scratch + o`, `stride` apart. -/
def adrsLoop (o stride : Nat) : Prog isa :=
  .seq (.block (lea .r0 .r4 o ++ [.mov .r12 (.imm 4)])) (.loop (.block (adrsStep stride)) .ne)

/-- Every lane's layer address `layer` and tree address (bytes 4–7 zero,
8–15 the big-endian `hi ‖ lo`): the lanes `A`, then the lanes `B`, through
`r0`–`r3`, `r12` and `lr`. -/
def treeLanes (layer hi lo : Reg) : Prog isa :=
  .seq (.block [.rev .r1 layer, .rev .r2 hi, .rev .r3 lo, .mov .lr (.imm 0)])
    (.seq (adrsLoop (Layout.laneA 0 + (layout p).adrsOff) Layout.strideA)
      (adrsLoop (Layout.laneB 0 + (layout p).adrsOff) Layout.strideB))

/-- The registers the functions the Rust code calls save at `oTop`. -/
def topSaved : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr]

/-- The private key's `c` pieces of `n` bytes from `src`, to `oKeys`. -/
def keysIn (c : Nat) (src : Reg) : List Instr :=
  (List.range c).flatMap fun i => copyWords .r4 (Layout.oKeys + 32 * i) src (p.n * i) (p.n / 4)

/-! ## Key generation -/

/-- The keys: `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root` to `sk` (`r5`) and
`PK.seed ‖ PK.root` to `pk` (`r6`). -/
def writeKeys : List Instr :=
  (List.range 4).flatMap (fun c => copyWords .r5 (p.n * c) .r4 (Layout.oKeys + 32 * c) (p.n / 4)) ++
    (List.range 2).flatMap (fun c => copyWords .r6 (p.n * c) .r4 (Layout.oKeys + 64 + 32 * c) (p.n / 4))

/-- `PK.seed` and the top layer's address in the lanes, and `xmssTree`'s
arguments. -/
def keyArgs : Prog isa :=
  .seq (seedLanes p) (.seq (.block [.mov .r7 (.imm (BitVec.ofNat 32 (p.d - 1))), .mov .r8 (.imm 0)])
    (.seq (treeLanes p .r7 .r8 .r8) (.block ([mov .r0 .r4] ++ movI .r1 (2 ^ 31 - 1) ++ lea .r2 .r4 Layout.oSigTmp))))

/-- `keygen` for `p`, with `m` run once the keys are at `oKeys` (SHA2's
hash value after `PK.seed`'s block, `Thash4Sha2.midInit`; nothing for
SHAKE's). -/
def keyGenWith (m : Prog isa) : Prog isa :=
  .seq (.block (saveRegsAt Layout.oTop .r3 topSaved ++ [mov .r4 .r3, mov .r5 .r1, mov .r6 .r2] ++ keysIn p 3 .r0))
    (.seq m
      (.seq (keyArgs p)
        (.seq (.call f.xmssName (xmssCode p f))
          (.block (copyWords .r4 Layout.oPkRoot .r4 Layout.oMsg (p.n / 4) ++ writeKeys p ++
            restoreRegsAt Layout.oTop topSaved)))))

/-- `keygen` for `p`. -/
def keyGen : Prog isa := keyGenWith p f (.block [])

/-! ## Signing -/

/-- An argument of a call. -/
inductive Arg
  /-- A register. -/
  | reg (r : Reg)
  /-- `scratch + o`. -/
  | scr (o : Nat)
  /-- An immediate. -/
  | imm (v : Nat)
  /-- `r0`, the previous call's result. -/
  | ret
  /-- `r + v`, for an encodable `v`. -/
  | regImm (r : Reg) (v : Nat)
  /-- `a + b + v`, for an encodable `v`. -/
  | sum (a b : Reg) (v : Nat)

/-- Move the argument `a` into `d`. -/
def Arg.mov (d : Reg) : Arg → List Instr
  | .reg r => [Impl.SlhDsa.Arm.mov d r]
  | .scr o => lea d .r4 o
  | .imm v => movI d v
  | .ret => [Impl.SlhDsa.Arm.mov d .r0]
  | .regImm r v => [.dp .add d r (.imm (BitVec.ofNat 32 v))]
  | .sum a b v => [.dp .add d a (.reg b), .dp .add d d (.imm (BitVec.ofNat 32 v))]

/-- A call of `c`, named `n`, with the arguments `as` in `r0`, `r1`, … and
the stack arguments `ss` in a frame of `8·⌈|ss|/2⌉` bytes (through `lr`),
after `r2 ← pos` (first, as it may be `r0`, the previous call's result). -/
def callA (n : String) (c : Prog isa) (pos : Arg) (as : List (Reg × Arg)) (ss : List Arg) : Prog isa :=
  .frame (.alloc (8 * ((ss.length + 1) / 2)))
    (.seq (.block (pos.mov .r2 ++ as.flatMap (fun (d, a) => a.mov d) ++
        ss.zipIdx.flatMap fun (a, i) => a.mov .lr ++ [.addSp .r12 0, .str .lr .r12 (4 * i)]))
      (.call n c))
    (.free (8 * ((ss.length + 1) / 2)))

/-- The registers of a call of a sponge function: `r2 ← pos` (first, as it
may be `r0`, the previous call's result), then the others. -/
def spongeArgs (pos : Arg) (as : List (Reg × Arg)) : List Instr :=
  pos.mov .r2 ++ as.flatMap fun (d, a) => a.mov d

/-- Absorb `len` bytes at `src` at the position `pos` (SHAKE256's rate):
`vg_keccak_absorb(state = r0, rate = r1, pos = r2, data = r3, len = r12,
scratch = lr)`, its stack arguments pushed around the call
(`Impl.MlKem.Arm.absorbCall`). -/
def kabs (src len pos : Arg) : Prog isa :=
  .seq (.block (spongeArgs pos [(.r0, .scr Layout.oStream), (.r1, .imm 136), (.r3, src), (.r12, len),
    (.lr, .scr (Layout.oStream + 200))])) Impl.MlKem.Arm.absorbCall

/-- Pad at the position `pos`, with SHAKE's suffix
(`Impl.MlKem.Arm.padCall`, `scratch = lr`). -/
def kpad (pos : Arg) : Prog isa :=
  .seq (.block (spongeArgs pos [(.r0, .scr Layout.oStream), (.r1, .imm 136), (.r3, .imm 0x1f),
    (.lr, .scr (Layout.oStream + 200))])) Impl.MlKem.Arm.padCall

/-- Squeeze `len` bytes from position 0 to `dst`
(`Impl.MlKem.Arm.squeezeCall`, `outlen = r12`, `scratch = lr`). -/
def ksqz (dst : Arg) (len : Nat) : Prog isa :=
  .seq (.block (spongeArgs (.imm 0) [(.r0, .scr Layout.oStream), (.r1, .imm 136), (.r3, dst), (.r12, .imm len),
    (.lr, .scr (Layout.oStream + 200))])) Impl.MlKem.Arm.squeezeCall

/-- The Keccak state of the sponge, zeroed, 5 words a step (`r0`, `r1` and
`r12`). -/
def zeroState : Prog isa := .seq (.block (lea .r0 .r4 Layout.oStream)) (Impl.Words.Arm.zeroLoop .r12 .r0 .r1 5 10)

/-- `SHAKE256(x₁ ‖ … ‖ xᵢ ‖ M′, len)` to `dst`, for the strings `x` of `n`
bytes each at the arguments `xs`, and `M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (its
header at `oHdr`, `ctx` and its length in `r7` and `r8`, `M` and its length
in `r5` and `r6`). -/
def hashM' (xs : List Arg) (dst : Arg) (len : Nat) : Prog isa :=
  let pre := xs.zipIdx.foldr (fun (x, i) c => .seq (kabs x (.imm p.n) (.imm (p.n * i))) c)
    (.seq (kabs (.scr Layout.oHdr) (.imm 2) (.imm (p.n * xs.length)))
      (.seq (kabs (.reg .r7) (.reg .r8) .ret)
        (.seq (kabs (.reg .r5) (.reg .r6) .ret) (.seq (kpad .ret) (ksqz dst len)))))
  .seq zeroState pre

/-- `idx_tree` (the `⌈(h - h/d)/8⌉` bytes after `md`, mod `2^(h - h/d)`) to
`r8:r7` and `idx_leaf` (the `⌈h/8d⌉` bytes after them, mod `2^(h/d)`) to
`r9`: the 8 bytes from `md + mdLen` read big-endian, shifted right by the
bytes past `idx_tree`, the high word's bits above `h - h/d - 32` shifted
out; the leaf's bytes read one at a time. -/
def parseIdx : List Instr :=
  let tb := p.h - p.h / p.d
  let o := Layout.oDigest + p.mdLen
  [.ldr .r8 .r4 o, .ldr .r7 .r4 (o + 4), .rev .r8 .r8, .rev .r7 .r7] ++
    (if p.treeIdxLen < 8 then
      let sh := 64 - 8 * p.treeIdxLen
      [.mov .r7 (.shifted .r7 .lsr sh), .dp .orr .r7 .r7 (.shifted .r8 .lsl (32 - sh)),
        .mov .r8 (.shifted .r8 .lsr sh)]
    else []) ++
    (if tb < 64 then [.mov .r8 (.shifted .r8 .lsl (64 - tb)), .mov .r8 (.shifted .r8 .lsr (64 - tb))] else []) ++
    (let ol := o + p.treeIdxLen
     if p.leafIdxLen = 2 then
       [.ldrb .r9 .r4 ol, .ldrb .r0 .r4 (ol + 1), .dp .orr .r9 .r0 (.shifted .r9 .lsl 8)]
     else [.ldrb .r9 .r4 ol]) ++
    [.mov .r9 (.shifted .r9 .lsl (32 - p.hp)), .mov .r9 (.shifted .r9 .lsr (32 - p.hp))]

/-- A layer's addresses in the lanes, and `xmssTree`'s (or `xmssPk`'s)
arguments. -/
def layerArgs : Prog isa := .seq (treeLanes p .r6 .r8 .r7) (.block [mov .r0 .r4, mov .r1 .r9, mov .r2 .r5])

/-- `PK.seed` and layer 0's address in the lanes, the indices, and
`forsSign`'s (or `forsPk`'s) arguments. -/
def forsArgs : Prog isa :=
  .seq (seedLanes p) (.seq (.block (parseIdx p ++ [.mov .r6 (.imm 0)]))
    (.seq (treeLanes p .r6 .r8 .r7) (.block [mov .r0 .r4, .dp .add .r1 .r10 (.imm (BitVec.ofNat 32 p.n)), mov .r2 .r9])))

/-- One layer `j` (`r6`) of the hypertree: the lanes' layer and tree
addresses, `xmssTree` signing `oMsg` by `idx_leaf` to the next XMSS
signature (`r5`), its root to `oMsg`; then the next layer's indices, with Z
set after the last. -/
def layerBody : Prog isa :=
  .seq (layerArgs p)
    (.seq (.call f.xmssName (xmssCode p f))
      (.block (addI .r5 p.xmssSigLen .r0 ++
        [.mov .r9 (.shifted .r7 .lsl (32 - p.hp)), .mov .r9 (.shifted .r9 .lsr (32 - p.hp)),
          .mov .r7 (.shifted .r7 .lsr p.hp), .dp .orr .r7 .r7 (.shifted .r8 .lsl (32 - p.hp)),
          .mov .r8 (.shifted .r8 .lsr p.hp), .dp .add .r6 .r6 (.imm 1),
          .cmp .r6 (.imm (BitVec.ofNat 32 p.d))])))

/-- The arguments kept and the keys: `scratch` to `r4`, `msg`, `msg_len`,
`ctx`, `ctx_len`, `addrnd` and `sig` to `r5`–`r10` (`ctx_len`, `addrnd` and
`sig` from the stack), `M′`'s header, and the private key's `c` pieces. -/
def signPro (c : Nat) : List Instr :=
  [.ldrSp .r12 12] ++ saveRegsAt Layout.oTop .r12 topSaved ++
    [mov .r4 .r12, mov .r5 .r1, mov .r6 .r2, mov .r7 .r3, .ldrSp .r8 0, .ldrSp .r9 4, .ldrSp .r10 8,
      .mov .r12 (.imm 0), .strb .r12 .r4 Layout.oHdr, .strb .r8 .r4 (Layout.oHdr + 1)] ++
    keysIn p c .r0

/-- The body, with `R` computed by `hR` and the digest by `hD`: the
arguments kept and the keys, `R`, the digest, then `PK.seed` in the lanes
(after the hashes, whose functions may write all of their working space),
FORS and the hypertree. -/
def signBodyWith (hR hD : Prog isa) : Prog isa :=
  .seq (.block (signPro p 4))
    (.seq hR
      (.seq hD
        (.seq (forsArgs p)
          (.seq (.call f.forsName (forsCode p f))
            (.seq (.block ([.mov .r6 (.imm 0), mov .r5 .r10] ++ addI .r5 (p.n + p.forsSigLen) .r0))
              (.seq (.loop (layerBody p f) .ne)
                (.block (restoreRegsAt Layout.oTop topSaved ++ [.mov .r0 (.imm 1)]))))))))

/-- The body, with SHAKE's hashes. -/
def signBody : Prog isa :=
  signBodyWith p f (hashM' p [.scr Layout.oSkPrf, .reg .r9] (.reg .r10) p.n)
    (hashM' p [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)

/-- `sign` for `p` with the body `b`: 2 if `ctx_len ≥ 256`, else the body. -/
def signWith (b : Prog isa) : Prog isa :=
  .seq (.block [.ldrSp .r12 0, .mov .r12 (.shifted .r12 .lsr 8), .cmp .r12 (.imm 0)])
    (.ite .ne (.block [.mov .r0 (.imm 2)]) b)

/-- `sign` for `p`. -/
def sign : Prog isa := signWith (signBody p f)

end VG.Impl.SlhDsa.Arm.Shake
