module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Xmss
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fors
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4Sha2
public import VerifiedGarbage.Impl.Sha3.RISCV64.Stream
public import VerifiedGarbage.Spec.SlhDsa

/-!
# SLH-DSA (SHAKE) on RISC-V: key generation and signing

As on AArch64 (`Impl/SlhDsa/AArch64/Shake.lean`), in the psABI's registers:

* `keygen(seeds = a0, sk = a1, pk = a2, scratch = a3)`
  (`slh_keygen_internal`, Algorithm 18): the root of the top layer's XMSS
  tree (`xmssTree`, with no key pair to sign with, its signature to
  `oSigTmp`), then the keys.
* `sign(sk = a0, msg = a1, msg_len = a2, ctx = a3, ctx_len = a4,
  addrnd = a5, sig = a6, scratch = a7) -> a0` (`slh_sign`, Algorithm 22,
  and `slh_sign_internal`, Algorithm 19): if `ctx_len ≥ 256` it returns 2 at
  once. Otherwise it writes the two bytes `0 ‖ ctx_len` of the formatted
  message `M′` to `oHdr`, and computes `R = PRF_msg(SK.prf, addrnd, M′)` to
  the signature's first `n` bytes and the digest
  `H_msg(R, PK.seed, PK.root, M′)` to `oDigest`, each by absorbing the
  pieces of its message into a Keccak state at `oStream` with the sponge
  functions (`vg_keccak_absorb`, `_pad`, `_squeeze`, which take their frames
  on the stack); then the FORS signature of the digest and its public key
  (`forsSign`), and the `d` XMSS signatures of the hypertree (`xmssTree` for
  each layer, each signing the root of the one below, the first the FORS
  public key, at `oMsg`).

All eight arguments are in registers, so there is no stack frame: the
functions save their caller's callee-saved registers and return address in
`oTop`, which no function they call changes, and keep their own values in
callee-saved registers. In signing, `s2` = `scratch`, and while it hashes
`s3`–`s8` = `msg`, `msg_len`, `ctx`, `ctx_len`, `addrnd`, `sig`; then
`s3` = the next XMSS signature, `s4` = the layer `j`, `s5` = `idx_tree`
and `s6` = `idx_leaf`. The indices and the digits of every layer are secret
(they are read from the digest): they reach only the data of the addresses
and the masks of `xmssTree`, `forsSign` and `levels`. The Rust code's
buffers are read and written a byte at a time. The only stack the functions
use is the frames of the sponge functions and of the permutation.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Shake

open VG.RISCV64
open VG.Impl.SlhDsa.RISCV64.Thash4 (mov)
open VG.Impl.Words.RISCV64 (storeBE)
open VG.Spec.SlhDsa (Params)

/-- The internal functions a parameter set's code calls: its `thash4` and
the functions above it, with their names. -/
structure Fns where
  t4name : String
  t4 : Prog isa
  /-- The single-lane `thash`. -/
  t1name : String
  t1 : Prog isa
  /-- What the functions the Rust code calls run once `PK.seed` is at
  `oPkSeed`, before any `thash`: the SHA2 `thash`'s hash value after
  `PK.seed`'s block (`Thash4Sha2.prep`), nothing for SHAKE. -/
  prep : Prog isa
  wotsName : String
  levelsName : String
  xmssName : String
  forsName : String
  /-- Signing without its cleanup, which signing and deterministic signing call. -/
  signName : String

variable (p : Params) (f : Fns)

/-- The functions of the SHAKE parameter set `p`, named `set` (`"128s"`, …):
`vg_slhdsa_shake_thash4_n16`, `…_wots4_n16` and `…_levels_n16` for
`n = 16`, which every parameter set of that `n` shares, and
`vg_slhdsa_shake_xmss_{set}` and `vg_slhdsa_shake_fors_{set}`. -/
def Fns.ofShake (set : String) : Fns where
  t4name := s!"vg_slhdsa_shake_thash4_n{p.n}"
  t4 := Thash4.thash 4 p.n
  t1name := s!"vg_slhdsa_shake_thash1_n{p.n}"
  t1 := Thash4.thash 1 p.n
  prep := .block []
  wotsName := s!"vg_slhdsa_shake_wots4_n{p.n}"
  levelsName := s!"vg_slhdsa_shake_levels_n{p.n}"
  xmssName := s!"vg_slhdsa_shake_xmss_{set}"
  forsName := s!"vg_slhdsa_shake_fors_{set}"
  signName := s!"vg_slhdsa_shake_{set}_sign_body"

/-- The functions of the SHA2 parameter set `p`, named `set`:
`vg_slhdsa_sha2_thash4_n16`, … as `Fns.ofShake` names them for SHAKE, with
the hash value after `PK.seed`'s block computed by `prep` (`work` in `t3`,
`PK.seed` in `t4`). -/
def Fns.ofSha2 (set : String) : Fns where
  t4name := s!"vg_slhdsa_sha2_thash4_n{p.n}"
  t4 := Thash4Sha2.thash 4
  t1name := s!"vg_slhdsa_sha2_thash1_n{p.n}"
  t1 := Thash4Sha2.thash 1
  prep := Thash4Sha2.prep .t3 .t4
  wotsName := s!"vg_slhdsa_sha2_wots4_n{p.n}"
  levelsName := s!"vg_slhdsa_sha2_levels_n{p.n}"
  xmssName := s!"vg_slhdsa_sha2_xmss_{set}"
  forsName := s!"vg_slhdsa_sha2_fors_{set}"
  signName := s!"vg_slhdsa_sha2_{set}_sign_body"

/-- The layout for `p`. -/
def layout : Layout := ⟨p.n, p.len⟩

/-- The code of `levels`, `xmssTree` and `forsSign` for `p`. -/
def levelsCode : Prog isa := Tree.levels (layout p) f.t4name f.t4
def xmssCode : Prog isa := Xmss.xmssTree (layout p) p.hp f.t4name f.wotsName f.levelsName f.t4
def forsCode : Prog isa := Fors.forsSign (layout p) p.a p.k f.t4name f.t1name f.levelsName f.t4 f.t1

/-- `prep`, with `work` in `t3` and `PK.seed` in `t4`. -/
def prepCall : Prog isa :=
  .seq (.block (lea .t3 .s2 Layout.oW ++ [.addi .t4 .s2 Layout.oPkSeed])) f.prep

/-- `PK.seed` (at `oPkSeed`) to every lane of `A` and `B` (through `t2`). -/
def seedLanes : List Instr :=
  (List.range 4).flatMap fun k =>
    copyWords .s2 (Layout.laneA k) .s2 Layout.oPkSeed (p.n / 8) ++
      lea .t2 .s2 (Layout.laneB k) ++ copyWords .t2 0 .s2 Layout.oPkSeed (p.n / 8)

/-- The 16 bytes in `t0` and `t1` (doublewords) stored at `b + d` (8-byte
aligned). -/
def store16 (b : Reg) (d : Nat) : List Instr := [.store .d .t0 b d, .store .d .t1 b (d + 8)]

/-- Every lane's layer address `layer` (a register) and tree address
`tree` (a register, a 64-bit integer: bytes 4–7 are 0 and 8–15 its
big-endian bytes): written to lane `A` 0 big-endian a byte at a time through
`t0`, with the zeroed `t1`, then loaded to `t0` and `t1` as two doublewords
and stored to the other lanes (lane `B`'s address in `t2`). `layer` and
`tree` are neither. -/
def treeLanes (layer tree : Reg) : List Instr :=
  let o := Layout.laneA 0 + (layout p).adrsOff
  .li .t1 0 :: storeBE 4 layer .t0 .s2 o ++ [.store .w .t1 .s2 (o + 4)] ++ storeBE 8 tree .t0 .s2 (o + 8) ++
    [.load .d .t0 .s2 o, .load .d .t1 .s2 (o + 8)] ++
    (List.range 3).flatMap (fun k => store16 .s2 (Layout.laneA (k + 1) + (layout p).adrsOff)) ++
    (List.range 4).flatMap fun k => lea .t2 .s2 (Layout.laneB k + (layout p).adrsOff) ++ store16 .t2 0

/-- The Keccak state of the sponge, zeroed five doublewords at a time (through
`t1`, `t2` and `t6`). -/
def zeroState : Prog isa :=
  .seq (.block [.addi .t1 .s2 Layout.oStream, .addi .t2 .s2 (Layout.oStream + 200)])
    (.loop (.block (zeroWords .t1 0 5 ++ [.addi .t1 .t1 40])) (.ne .t1 .t2))

/-- The registers the functions the Rust code calls save at `oTop`. -/
def topSaved : List Reg := [.s2, .s3, .s4, .s5, .s6, .s7, .s8, .ra]

/-! ## Key generation -/

/-- `K` strings of `n` bytes from `a0` on (at any address) to
`scratch + o + 32c`, a byte at a time in loops (through `a5`–`a7`, `a0`
advanced): the seeds, the private key, or the public key. -/
def keysIn (o K : Nat) : Prog isa := copyIn .a0 .a6 .a7 .a5 .s2 o p.n K

/-- The keys: `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root` to `sk` (`s3`) and
`PK.seed ‖ PK.root` to `pk` (`s4`), a byte at a time in loops (through `a0`
and `a5`–`a7`). -/
def writeKeys : Prog isa :=
  .seq (.block [mov .a0 .s3]) (.seq (copyOut .a6 .a0 .a7 .a5 .s2 Layout.oKeys p.n 4)
    (.seq (.block [mov .a0 .s4]) (copyOut .a6 .a0 .a7 .a5 .s2 (Layout.oKeys + 64) p.n 2)))

/-- `keygen` for `p`. -/
def keyGen : Prog isa :=
  .seq (.seq (.block (saveRegsAt Layout.oTop .a3 topSaved ++ [mov .s2 .a3, mov .s3 .a1, mov .s4 .a2]))
      (keysIn p Layout.oKeys 3))
    (.seq (prepCall f)
    (.seq (.block (seedLanes p ++ [.li .t3 (p.d - 1), .li .t4 0] ++ treeLanes p .t3 .t4 ++
      [mov .a0 .s2] ++ movOnes32 .a1 ++ lea .a2 .s2 Layout.oSigTmp))
    (.seq (.call f.xmssName (xmssCode p f))
      (.seq (.block (copyWords .s2 Layout.oPkRoot .s2 Layout.oMsg (p.n / 8)))
        (.seq (writeKeys p) (.block (restoreRegsAt Layout.oTop topSaved)))))))

/-! ## Signing -/

/-- An argument of a call. -/
inductive Arg
  /-- A register. -/
  | reg (r : Reg)
  /-- `scratch + o`. -/
  | scr (o : Nat)
  /-- An immediate. -/
  | imm (v : Nat)
  /-- `a0`, the previous call's result. -/
  | ret

/-- Move the argument `a` into `d`. -/
def Arg.mov (d : Reg) : Arg → List Instr
  | .reg r => [Thash4.mov d r]
  | .scr o => lea d .s2 o
  | .imm v => movV d v
  | .ret => [Thash4.mov d .a0]

/-- A call of `c`, named `n`, with the arguments `as` in `a0`, `a1`, …,
after `a2 ← pos` (first, as it may be `a0`, the previous call's result). -/
def callA (n : String) (c : Prog isa) (pos : Arg) (as : List (Reg × Arg)) : Prog isa :=
  .seq (.block (pos.mov .a2 ++ as.flatMap fun (d, a) => a.mov d)) (.call n c)

/-- Absorb `len` bytes at `src` at the position `pos` (SHAKE256's rate). -/
def kabs (src len pos : Arg) : Prog isa :=
  callA "vg_keccak_absorb" Impl.Sha3.RISCV64.Stream.absorb pos
    [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, src), (.a4, len)]

/-- Pad at the position `pos`, with SHAKE's suffix. -/
def kpad (pos : Arg) : Prog isa :=
  callA "vg_keccak_pad" Impl.Sha3.RISCV64.Stream.pad pos
    [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, .imm 0x1f)]

/-- Squeeze `len` bytes from position 0 to `dst`. -/
def ksqz (dst : Arg) (len : Nat) : Prog isa :=
  callA "vg_keccak_squeeze" Impl.Sha3.RISCV64.Stream.squeeze (.imm 0)
    [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, dst), (.a4, .imm len)]

/-- `SHAKE256(x₁ ‖ … ‖ xᵢ ‖ M′, len)` to `dst`, for the strings `x` of `n`
bytes each at the arguments `xs`, and `M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (its
header at `oHdr`, `ctx` and its length in `s5` and `s6`, `M` and its length
in `s3` and `s4`). -/
def hashM' (xs : List Arg) (dst : Arg) (len : Nat) : Prog isa :=
  let pre := xs.zipIdx.foldr (fun (x, i) c => .seq (kabs x (.imm p.n) (.imm (p.n * i))) c)
    (.seq (kabs (.scr Layout.oHdr) (.imm 2) (.imm (p.n * xs.length)))
      (.seq (kabs (.reg .s5) (.reg .s6) .ret)
        (.seq (kabs (.reg .s3) (.reg .s4) .ret) (.seq (kpad .ret) (ksqz dst len)))))
  .seq zeroState pre

/-- The `w` bytes at `scratch + o`, big-endian, to `d` (through `t0`). -/
def loadBE (d : Reg) (o w : Nat) : List Instr :=
  .li d 0 :: (List.range w).flatMap fun j =>
    [.shift .sll .d d d 8, .load .b .t0 .s2 (o + j), .logic .or d d .t0]

/-- `idx_tree` (the `⌈(h - h/d)/8⌉` bytes after `md`, mod `2^(h - h/d)`) to
`s5` and `idx_leaf` (the `⌈h/8d⌉` bytes after them, mod `2^(h/d)`) to `s6`,
read big-endian. -/
def parseIdx : List Instr :=
  let tb := p.h - p.h / p.d
  loadBE .t2 (Layout.oDigest + p.mdLen) p.treeIdxLen ++
    (if tb < 64 then [.shift .sll .d .t2 .t2 (64 - tb), .shift .srl .d .t2 .t2 (64 - tb)] else []) ++
    [mov .s5 .t2] ++
    loadBE .t2 (Layout.oDigest + p.mdLen + p.treeIdxLen) p.leafIdxLen ++ movV .t3 (2 ^ p.hp - 1) ++
    [.logic .and .s6 .t2 .t3]

/-- One layer `j` (`s4`) of the hypertree: the lanes' layer and tree
addresses, `xmssTree` signing `oMsg` by `idx_leaf` to the next XMSS
signature (`s3`), its root to `oMsg`; then the next layer's indices, with
`t0 = 0` after the last. -/
def layerBody : Prog isa :=
  .seq (.block (treeLanes p .s4 .s5 ++ [mov .a0 .s2, mov .a1 .s6, mov .a2 .s3]))
    (.seq (.call f.xmssName (xmssCode p f))
      (.block (movV .t2 p.xmssSigLen ++ [.add .s3 .s3 .t2] ++ movV .t3 (2 ^ p.hp - 1) ++
        [.logic .and .s6 .s5 .t3, .shift .srl .d .s5 .s5 p.hp, .addi .s4 .s4 1,
          .addi .t0 .s4 (-(p.d : Int))])))

/-- The body, with `R` computed by `hR` and the digest by `hD`: the
arguments kept and the keys, `R`, the digest, then `PK.seed` in the lanes,
FORS and the hypertree. -/
def signBodyWith (hR hD : Prog isa) : Prog isa :=
  .seq (.seq (.block (saveRegsAt Layout.oTop .a7 topSaved ++
      [mov .s2 .a7, mov .s3 .a1, mov .s4 .a2, mov .s5 .a3, mov .s6 .a4, mov .s7 .a5, mov .s8 .a6,
        .li .t0 0, .store .b .t0 .s2 Layout.oHdr, .store .b .s6 .s2 (Layout.oHdr + 1)]))
      (keysIn p Layout.oKeys 4))
    (.seq hR
      (.seq hD
        (.seq (prepCall f)
        (.seq (.block (seedLanes p ++ parseIdx p ++ [.li .t3 0] ++ treeLanes p .t3 .s5 ++
            [mov .a0 .s2, .addi .a1 .s8 p.n, mov .a2 .s6]))
          (.seq (.call f.forsName (forsCode p f))
            (.seq (.block ([.li .s4 0] ++ lea .s3 .s8 (p.n + p.forsSigLen)))
              (.seq (.loop (layerBody p f) (.nonzero .t0))
                (.block (restoreRegsAt Layout.oTop topSaved ++ [.li .a0 1])))))))))

/-- The body, with SHAKE's hashes. -/
def signBody : Prog isa :=
  signBodyWith p f (hashM' p [.scr Layout.oSkPrf, .reg .s7] (.reg .s8) p.n)
    (hashM' p [.reg .s8, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)

/-- `sign` for `p` with the body `b`: 2 if `ctx_len ≥ 256`, else the body. -/
def signWith (b : Prog isa) : Prog isa :=
  .seq (.block [.shift .srl .d .t0 .a4 8]) (.ite (.nonzero .t0) (.block [.li .a0 2]) b)

/-- `sign` for `p`. -/
def sign : Prog isa := signWith (signBody p f)

end VG.Impl.SlhDsa.RISCV64.Shake
