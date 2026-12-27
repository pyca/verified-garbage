module

public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
public import VerifiedGarbage.Impl.Pbkdf2.Stream.X86
public import VerifiedGarbage.Spec.Sha256

/-!
# SLH-DSA (SHA2) on x86 (32-bit): the hash value after `PK.seed`, and the hashes of the message

The SHA2 parameter sets of security category 1 (`n = 16`) use the SHAKE
ones' code (`Shake.lean`) but for what `thash4` needs in `work[1600, 2368)`
and the hashes of the message, which this file builds, as on x86-64
(`Impl/SlhDsa/X86_64/Sha2.lean`):

* `midState`: the hash value of SHA-256 after the block
  `PK.seed ‖ toByte(0, 64 − n)` at `work + 1600` (`MidTable`), which the SHA2
  `thash4` reads (`Thash4Sha2.lean`): SHA-256's initial hash value stored
  there, the block at `oBlk`, and one call of the compression function of the
  variant, with its scratch space after the block.
* `hashR`: `R = PRF_msg(SK.prf, addrnd, M′)`, HMAC-SHA-256 truncated to `n`
  bytes, from SHA-256's streaming functions (`init`, `update`, `finalize`;
  those HMAC and PBKDF2 call on x86, `Impl/Pbkdf2/Stream/X86.lean`): the
  padded key's block `K₀ ⊕ ipad`, `addrnd` and `M′` for the inner hash; the
  block `K₀ ⊕ opad` and the inner hash for the outer one, whose 32 bytes are
  written over the signature's first ones.
* `hashD`: the digest `H_msg(R, PK.seed, PK.root, M′)`, MGF1-SHA-256 of
  `R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, whose `m ≤ 32` bytes
  are the first block's: SHA-256 of the seed and the counter 0, to `oDigest`.

`M′ = 0 ‖ ctx_len ‖ ctx ‖ M` is the two bytes at `oHdr` (which `Shake.signPro`
and `Verify.verifyPro` store) and the context string and the message, the
arguments 3, 4, 1 and 2 of `sign` and `verify` (`Shake.aCtx`, …). The
streaming state, the working space of `update` and `finalize` and the
buffers are in `scratch`, past everything the other functions use
(`oHs`, …).

Each call of a streaming function passes its arguments in a frame of their
own, as HMAC's code does: `init(state)` from `esi`; `update(state, count,
data, len, scratch)` from `esi`, `edi` (the count's low word), `eax` (its
high word, 0), `edx`, `ecx` and `ebx`; `finalize(state, count, out,
scratch)` from `esi`, `eax` and `ecx` (the count), `edx` and `ebx`. With the
return address and the 20 bytes `update` and `finalize` use, the calls use
48 bytes of stack. `ebx` is `scratch` but for the calls, which take their
working space in it (`scratch + oHw`, which they keep) and subtract `oHw`
after (`unHw`); the count and the lengths are public, so every address and
branch depends only on the pointers, `ctx_len` and `msg_len`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Sha2

open VG.X86
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.X86.Shake (Arg aCtx aCtxLen aMsg aLen aRnd aSig oHdr)

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

/-- The internal functions of a SHA2 parameter set's code: the SHAKE code's
(`thash4` and the functions above it), the compression function of SHA-256
(`cName`, `cCode`), and SHA-256's streaming functions (`hs`), for the hashes
of the message. -/
structure Fns extends Shake.Fns where
  cName : String
  cCode : Prog isa
  hs : Impl.Pbkdf2.Stream.X86.Hash

variable (p : Params) (f : Fns)

/-- The SHAKE code's functions of the parameter set `p`, named `set`, over
the `thash4` `t4` and the `thash1` `t1` whose names end with `sfx`:
`vg_slhdsa_sha2_thash4_n16{sfx}`, `vg_slhdsa_sha2_thash1_n16{sfx}`, … as
`Shake.Fns.ofVariant` names them for SHAKE. -/
def shakeFnsOf (sfx : String) (t4 t1 : Prog isa) (set : String) : Shake.Fns where
  t4name := s!"vg_slhdsa_sha2_thash4_n{p.n}{sfx}"
  t4 := t4
  wotsName := s!"vg_slhdsa_sha2_wots4_n{p.n}{sfx}"
  levelsName := s!"vg_slhdsa_sha2_levels_n{p.n}{sfx}"
  xmssName := s!"vg_slhdsa_sha2_xmss_{set}{sfx}"
  forsName := s!"vg_slhdsa_sha2_fors_{set}{sfx}"
  t1name := s!"vg_slhdsa_sha2_thash1_n{p.n}{sfx}"
  t1 := t1

/-- The functions of the parameter set `p`, named `set`, over the `thash4`
`t4` and the `thash1` `t1` whose names end with `sfx` (`shakeFnsOf`), the
compression function `cCode` named `cName` and the streaming functions
`hs`. -/
def Fns.ofVariant (sfx : String) (t4 t1 : Prog isa) (set : String) (cName : String) (cCode : Prog isa)
    (hs : Impl.Pbkdf2.Stream.X86.Hash) : Fns where
  toFns := shakeFnsOf p sfx t4 t1 set
  cName := cName
  cCode := cCode
  hs := hs

/-! ## The hash value after `PK.seed`'s block -/

/-- Where the hash value after the key's block goes (`Thash4Sha2.oMid`). -/
def oMid : Nat := 1600

/-- The block `PK.seed ‖ toByte(0, 64 − n)`. -/
def oBlk : Nat := Layout.oStream

/-- The compression function's scratch space (112 bytes), after the block. -/
def oCScr : Nat := Layout.oStream + 64

/-- SHA-256's initial hash value to `work[oMid]`, the block (`PK.seed`, then
zeros) to `work[oBlk]`, through `eax` (`PK.seed` by `copyWords`, through
`xmm1`), and the arguments of the compression function: `eax` = the hash
value, `ecx` = the block, `edx` = one block, `edi` = its scratch space. -/
def midPrep : List Instr :=
  (List.range 8).flatMap (fun k => [.mov .eax (.imm Spec.Sha256.H0[k]!), .store (at_ .ebx (oMid + 4 * k)) .eax]) +++
    copyWords .ebx oBlk .ebx Layout.oPkSeed (p.n / 4) +++
    zeroWords .ebx (oBlk + p.n) ((64 - p.n) / 4) +++
    scr .eax oMid +++ scr .ecx oBlk +++ [.mov .edx (.imm 1)] +++ scr .edi oCScr

/-- The hash value after `PK.seed`'s block, to `work[oMid]`. -/
def midState : Prog isa :=
  .seq (.block (midPrep p)) (callWith [.edi, .edx, .ecx, .eax] f.cName f.cCode)

/-! ## The streaming functions' calls -/

/-- SHA-256's streaming state (96 bytes). -/
def oHs : Nat := 36864
/-- The working space of `update` and `finalize` (160 bytes). -/
def oHw : Nat := oHs + 96
/-- A padded key's block, `K₀ ⊕ ipad` or `K₀ ⊕ opad`. -/
def oKp : Nat := oHw + 160
/-- The inner hash of HMAC. -/
def oIh : Nat := oKp + 64
/-- MGF1's input: `R ‖ PK.seed ‖ SHA-256(…) ‖ toByte(0, 4)`. -/
def oMb : Nat := oIh + 32

/-- `init` of the streaming state. -/
def sInit : Prog isa := .seq (.block (scr .esi oHs)) (f.hs.callInit .esi)

/-- The six words `update`'s frame pushes, last to first: the state (`esi`),
the count (`edi`, then 0 in `eax`), the data (`edx`), its length (`ecx`) and
the working space (`ebx`). -/
abbrev updRegs : List Reg := [.ebx, .ecx, .edx, .eax, .edi, .esi]

/-- The working space of `update` and `finalize`, in `ebx` for their call,
in a block of its own after their argument blocks (whose immediates that
depend on the parameters must come last, see `updBlk`). -/
def toHw : List Instr := [.alu .add .ebx (.imm (BitVec.ofNat 32 oHw))]

/-- `ebx` back to `scratch` after a call. -/
def unHw : List Instr := [.alu .sub .ebx (.imm (BitVec.ofNat 32 oHw))]

/-- The arguments of `update`: the state, the working space, the data set by
`src` (in `edx`), its length by `len` (in `ecx`), the count's low word by
`cnt` (in `edi`), and the count's high word 0. (The immediates that depend
on the parameters come last, after every load and every `add` of an
immediate to an address: so the taint analysis checks the block for any of
them.) -/
def updBlk (cnt src len : List Instr) : List Instr :=
  scr .esi oHs +++ src +++ len +++ cnt +++ [.mov .eax (.imm 0)]

/-- `update` of the streaming state with the count's low word set by `cnt`
(in `edi`), the data by `src` (in `edx`) and its length by `len` (in `ecx`). -/
def sUpd (cnt src len : List Instr) : Prog isa :=
  .seq (.block (updBlk cnt src len))
    (.seq (.block toHw) (.seq (.frame (.push updRegs) (.call f.hs.updN f.hs.updC) (.pop .eax 6)) (.block unHw)))

/-- The five words `finalize`'s frame pushes, last to first: the state
(`esi`), the count (`eax`, then 0 in `ecx`), the output (`edx`) and the
working space (`ebx`). -/
abbrev finRegs : List Reg := [.ebx, .edx, .ecx, .eax, .esi]

/-- The arguments of `finalize`: the state, the working space, the output
set by `dst` (in `edx`), the count's low word by `cnt` (in `eax`) and its
high word 0. -/
def finBlk (cnt dst : List Instr) : List Instr :=
  scr .esi oHs +++ dst +++ cnt +++ [.mov .ecx (.imm 0)]

/-- `finalize` of the streaming state with the count's low word set by
`cnt` (in `eax`), to the address set by `dst` (in `edx`). -/
def sFin (cnt dst : List Instr) : Prog isa :=
  .seq (.block (finBlk cnt dst))
    (.seq (.block toHw) (.seq (.frame (.push finRegs) (.call f.hs.finN f.hs.finC) (.pop .eax 5)) (.block unHw)))

/-- `update` with the pieces `ps` (each an argument and its length), the
first after `c` bytes, then `k`. -/
def sPieces : Nat → List (Arg × Nat) → Prog isa → Prog isa
  | _, [], k => k
  | c, (a, l) :: ps, k =>
    .seq (sUpd f [.mov .edi (.imm (BitVec.ofNat 32 c))] (a.set .edx) [.mov .ecx (.imm (BitVec.ofNat 32 l))])
      (sPieces (c + l) ps k)

/-- SHA-256 of the pieces `ps` and then `M′` to `dst`: the two bytes at
`oHdr`, the context string and the message. -/
def hashM (ps : List (Arg × Nat)) (dst : Arg) : Prog isa :=
  let c := (ps.map Prod.snd).sum
  .seq (sInit f) (sPieces f 0 ps
    (.seq (sUpd f [.mov .edi (.imm (BitVec.ofNat 32 c))] (Arg.set .edx (.scr oHdr)) [.mov .ecx (.imm 2)])
    (.seq (sUpd f [.mov .edi (.imm (BitVec.ofNat 32 (c + 2)))] [.mov .edx (.mem aCtx)] [.mov .ecx (.mem aCtxLen)])
    (.seq (sUpd f [.mov .edi (.mem aCtxLen), .alu .add .edi (.imm (BitVec.ofNat 32 (c + 2)))] [.mov .edx (.mem aMsg)]
        [.mov .ecx (.mem aLen)])
      (sFin f [.mov .eax (.mem aCtxLen), .alu .add .eax (.mem aLen), .alu .add .eax (.imm (BitVec.ofNat 32 (c + 2)))]
        (dst.set .edx))))))

/-! ## `R = PRF_msg(SK.prf, addrnd, M′)` -/

/-- `SK.prf` padded to a block and XORed with the byte of which `pad` is
four, to `oKp`, through `eax` and `ecx`. -/
def padKey (pad : BitVec 32) : List Instr :=
  .mov .ecx (.imm pad) :: ((List.range (p.n / 4)).flatMap fun i =>
    [.mov .eax (.mem (at_ .ebx (Layout.oSkPrf + 4 * i))), .alu .xor .eax (.reg .ecx),
      .store (at_ .ebx (oKp + 4 * i)) .eax]) +++
    (List.range (16 - p.n / 4)).map fun i => .store (at_ .ebx (oKp + p.n + 4 * i)) .ecx

/-- `R`, HMAC-SHA-256(`SK.prf`, `addrnd ‖ M′`), over the signature's first
32 bytes. -/
def hashR : Prog isa :=
  .seq (.block (padKey p 0x36363636)) (.seq (hashM f [(.scr oKp, 64), (.mem aRnd, p.n)] (.scr oIh))
    (.seq (.block (padKey p 0x5c5c5c5c)) (.seq (sInit f)
      (.seq (sUpd f [.mov .edi (.imm 0)] (scr .edx oKp) [.mov .ecx (.imm 64)])
      (.seq (sUpd f [.mov .edi (.imm 64)] (scr .edx oIh) [.mov .ecx (.imm 32)])
        (sFin f [.mov .eax (.imm 96)] [.mov .edx (.mem aSig)]))))))

/-! ## The digest -/

/-- MGF1's seed around its hash: `R` (at the address in `esi`) and
`PK.seed` before it, the counter 0 after it. -/
def mgfPrep : List Instr :=
  copyWords .ebx oMb .esi 0 (p.n / 4) +++ copyWords .ebx (oMb + p.n) .ebx Layout.oPkSeed (p.n / 4) +++
    [.mov .eax (.imm 0), .store (at_ .ebx (oMb + 2 * p.n + 32)) .eax]

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`, with `R` at
the address in the argument word `rA`. -/
def hashD (rA : MemOp) : Prog isa :=
  .seq (hashM f [(.mem rA, p.n), (.scr Layout.oPkSeed, p.n), (.scr Layout.oPkRoot, p.n)] (.scr (oMb + 2 * p.n)))
    (.seq (.block [.mov .esi (.mem rA)]) (.seq (.block (mgfPrep p)) (.seq (sInit f)
      (.seq (sUpd f [.mov .edi (.imm 0)] (scr .edx oMb) [.mov .ecx (.imm (BitVec.ofNat 32 (2 * p.n + 36)))])
        (sFin f [.mov .eax (.imm (BitVec.ofNat 32 (2 * p.n + 36)))] (scr .edx Layout.oDigest))))))

end VG.Impl.SlhDsa.X86.Sha2
