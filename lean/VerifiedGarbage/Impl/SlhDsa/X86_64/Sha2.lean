module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Shake
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Verify
public import VerifiedGarbage.Spec.Sha256
public import VerifiedGarbage.Impl.Pbkdf2.Md.X86_64

/-!
# SLH-DSA (SHA2) on x86-64: key generation

The SHA2 parameter sets' functions are the SHAKE ones' (`Shake.lean`) but
for what `thash4` needs in `work[1600, 2368)` and the hashes of the message:
the hash value of SHA-256 after the block `PK.seed ‖ toByte(0, 64 − n)`, at
`work + 1600`. Key generation computes it (`midState`) after copying the
keys: it stores SHA-256's initial hash value there, the block at `oStream`,
and calls the compression function of its variant on them, with its
scratch space after the block. The rest is the SHAKE code's.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Sha2

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.X86_64.Shake (kgSave kgRestore seedLanes treeLanes seedCall treeCall writeKeys xmssCode)

/-- The internal functions of a SHA2 parameter set's code: the SHAKE code's
(`thash4` and the functions above it) and the compression function of
SHA-256 (`cName`, `cCode`). -/
structure Fns extends Shake.Fns where
  cName : String
  cCode : Prog isa
  /-- SHA-256's streaming `init`, `update` and `finalize` (`update` and
  `finalize` made with the same compression function), for the hashes of
  the message. -/
  hs : Impl.Pbkdf2.Md.X86_64.Stream

variable (p : Params) (f : Fns)

/-- The functions of the parameter set `p`, named `set`, over the `thash4`
`t4` whose name ends with `t4sfx`, the code `wots` that computes four leaves
with the `thash4` of a name, whose name ends with `wsfx`, the code `leaves`
that computes the leaves of a subtree of FORS with it, whose name ends with
`lsfx`, and the compression
function `cCode` named `cName`: `vg_slhdsa_sha2_thash4_n16{t4sfx}`,
`vg_slhdsa_sha2_wots4_n16{wsfx}`, `vg_slhdsa_sha2_forsleaves_{set}{lsfx}`, and, as `Shake.Fns.ofVariant` names them for
SHAKE, whose code they share, `vg_slhdsa_levels_n16{sfx}`, … and, with `wsfx`
`""`, `vg_slhdsa_wots4_n16`, and with `lsfx` `""`, `vg_slhdsa_forsleaves_{set}`. -/
def Fns.ofVariant (sfx t4sfx wsfx lsfx : String) (t4 : Prog isa) (wots leaves : String → Prog isa) (set : String) (cName : String) (cCode : Prog isa)
    (hs : Impl.Pbkdf2.Md.X86_64.Stream) : Fns where
  t4name := s!"vg_slhdsa_sha2_thash4_n{p.n}{t4sfx}"
  t4 := t4
  wotsName := if wsfx = "" then s!"vg_slhdsa_wots4_n{p.n}" else s!"vg_slhdsa_sha2_wots4_n{p.n}{wsfx}"
  wots := wots s!"vg_slhdsa_sha2_thash4_n{p.n}{t4sfx}"
  leavesName := if lsfx = "" then s!"vg_slhdsa_forsleaves_{set}" else s!"vg_slhdsa_sha2_forsleaves_{set}{lsfx}"
  leaves := leaves s!"vg_slhdsa_sha2_thash4_n{p.n}{t4sfx}"
  levelsName := s!"vg_slhdsa_levels_n{p.n}{sfx}"
  xmssName := s!"vg_slhdsa_xmss_{set}{sfx}"
  forsName := s!"vg_slhdsa_fors_{set}{sfx}"
  cName := cName
  cCode := cCode
  hs := hs

/-- Where the hash value after the key's block goes. -/
def oMid : Nat := 1600

/-- The block `PK.seed ‖ toByte(0, 64 − n)`. -/
def oBlk : Nat := Layout.oStream

/-- The compression function's scratch space, after the block. -/
def oCScr : Nat := Layout.oStream + 64

/-- Quadword `k` of SHA-256's initial hash value as `[u32; 8]`. -/
def h0Word (k : Nat) : BitVec 64 := Spec.Sha256.H0[2 * k + 1]! ++ Spec.Sha256.H0[2 * k]!

/-- The initial hash value to `work[oMid]`, the block (`PK.seed`, then zeros)
to `work[oBlk]`, and the arguments of the compression function: the hash
value, the block, one block, its scratch space. -/
def midPrep : List Instr :=
  (List.range 4).flatMap (fun k => [.movImm64 .rax (h0Word k), .store (at_ .rbx (oMid + 8 * k)) .rax]) ++
    copyWords .rbx oBlk .rbx Layout.oPkSeed (p.n / 8) ++
    .mov32 .rax (.imm 0) :: (List.range ((64 - p.n) / 8)).map (fun i => .store (at_ .rbx (oBlk + p.n + 8 * i)) .rax) ++
    [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 oMid)), .mov .rsi (.reg .rbx),
      .alu .add .rsi (.imm (BitVec.ofNat 32 oBlk)), .mov32 .rdx (.imm 1), .mov .rcx (.reg .rbx),
      .alu .add .rcx (.imm (BitVec.ofNat 32 oCScr))]

/-- `midPrep` as a function, which key generation, signing and verification call. -/
def midCall : Prog isa := .call s!"vg_slhdsa_sha2_mid_prep_n{p.n}" (.block (midPrep p))

/-! ## Key generation -/

/-- The prologue: the registers saved, the keys and the lanes' `PK.seed`,
and the mid-state's arguments. -/
def kgPro : Prog isa :=
  .seq (.block (kgSave .rcx ++ [.mov .rbx (.reg .rcx), .mov .r12 (.reg .rsi), .mov .r13 (.reg .rdx)] ++
    (List.range 3).flatMap (fun c => copyWords .rbx (Layout.oKeys + 32 * c) .rdi (p.n * c) (p.n / 8))))
    (.seq (seedCall p) (midCall p))

/-- After the mid-state: the lanes' addresses and the arguments of `xmssTree`. -/
def kgTree : Prog isa :=
  .seq (.block [.mov32 .r10 (.imm (BitVec.ofNat 32 (p.d - 1))), .mov32 .r9 (.imm 0)]) (.seq (treeCall p)
    (.block [.mov .rdi (.reg .rbx), .mov32 .rsi (.imm 0xffffffff), .mov .rdx (.reg .rbx),
      .alu .add .rdx (.imm (BitVec.ofNat 32 Layout.oSigTmp))]))

/-- `keygen` for `p`. -/
def keyGen : Prog isa :=
  .seq (kgPro p) (.seq (.call f.cName f.cCode)
    (.seq (kgTree p) (.seq (.call f.xmssName (xmssCode p f.toFns))
      (.block (copyWords .rbx Layout.oPkRoot .rbx Layout.oMsg (p.n / 8) ++ writeKeys p ++ kgRestore)))))

/-! ## Signing

The frame is SHAKE's (`Shake.signWith`), and so is its body after the
digest (`Shake.signTail`). Before it: the prologue, which saves the
callee-saved registers and copies the keys and the lanes' `PK.seed` as
SHAKE's does and then computes the hash value after `PK.seed`'s block as key
generation does; `R = PRF_msg(SK.prf, addrnd, M′)`, HMAC-SHA-256 truncated
to `n` bytes, from SHA-256's streaming functions (the padded key's block,
then the text, for the inner hash; the other padded key's block and the
inner hash for the outer one), the outer hash's 32 bytes written over the
signature's first ones; and `H_msg`, MGF1-SHA-256 of
`R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, whose `m ≤ 32` bytes
are the first block's: SHA-256 of the seed and the counter 0. The
streaming state and the buffers are in `scratch`, past everything the other
functions use. -/

open VG.Impl.SlhDsa.X86_64.Shake (Arg stk fHdr fScr fRnd fSig fCtxLen fCtx fLen fMsg fKey signTail signWith)

/-- SHA-256's streaming state. -/
def oHs : Nat := 36864
/-- The working space of `update` and `finalize`. -/
def oHw : Nat := oHs + 128
/-- A padded key's block, `K₀ ⊕ ipad` or `K₀ ⊕ opad`. -/
def oKp : Nat := oHw + 1024
/-- The inner hash of HMAC. -/
def oIh : Nat := oKp + 64
/-- MGF1's input: `R ‖ PK.seed ‖ SHA-256(…) ‖ toByte(0, 4)`. -/
def oMb : Nat := oIh + 32

/-- `d ← rbx + o`. -/
def scrA (d : Reg) (o : Nat) : List Instr := [.mov d (.reg .rbx), .alu .add d (.imm (BitVec.ofNat 32 o))]

/-- `init` of the streaming state. -/
def sInit : Prog isa := .seq (.block (scrA .rdi oHs)) (.call f.hs.initN f.hs.initC)

/-- `update` of the streaming state with the count set by `count` (in
`rsi`), the data by `src` (in `rdx`) and its length by `len` (in `rcx`). -/
def sUpd (count src len : List Instr) : Prog isa :=
  .seq (.block (scrA .rdi oHs ++ count ++ src ++ len ++ scrA .r8 oHw)) (.call f.hs.updN f.hs.updC)

/-- `finalize` of the streaming state with the count set by `count`, to
the address set by `dst` (in `rdx`). -/
def sFin (count dst : List Instr) : Prog isa :=
  .seq (.block (scrA .rdi oHs ++ count ++ dst ++ scrA .rcx oHw)) (.call f.hs.finN f.hs.finC)

/-- `update` with the pieces `ps` (each an argument and its length), the
first after `c` bytes. -/
def sPieces : Nat → List (Arg × Nat) → Prog isa → Prog isa
  | _, [], k => k
  | c, (a, l) :: ps, k =>
    .seq (sUpd f [.mov32 .rsi (.imm (BitVec.ofNat 32 c))] (a.mov .rdx) [.mov32 .rcx (.imm (BitVec.ofNat 32 l))])
      (sPieces (c + l) ps k)

/-- SHA-256 of the pieces `ps` and then `M′` to `dst`: the frame's two
bytes, the context string and the message. -/
def hashM (ps : List (Arg × Nat)) (dst : Arg) : Prog isa :=
  let c := (ps.map Prod.snd).sum
  .seq (sInit f) (sPieces f 0 ps
    (.seq (sUpd f [.mov32 .rsi (.imm (BitVec.ofNat 32 c))] [.mov .rdx (.reg .rsp)] [.mov32 .rcx (.imm 2)])
    (.seq (sUpd f [.mov32 .rsi (.imm (BitVec.ofNat 32 (c + 2)))] (Arg.mov .rdx (.slot fCtx))
        (Arg.mov .rcx (.slot fCtxLen)))
    (.seq (sUpd f (Arg.mov .rsi (.slotOff fCtxLen (c + 2))) (Arg.mov .rdx (.slot fMsg)) (Arg.mov .rcx (.slot fLen)))
      (sFin f [.mov .rsi (.mem (stk fCtxLen)), .alu .add .rsi (.mem (stk fLen)),
          .alu .add .rsi (.imm (BitVec.ofNat 32 (c + 2)))] (dst.mov .rdx))))))

/-- `SK.prf` padded to a block and XORed with the byte of which `pad` is
eight, to `oKp`, through `rax` and `rcx`. -/
def padKey (pad : BitVec 64) : List Instr :=
  .movImm64 .rcx pad :: ((List.range (p.n / 8)).flatMap fun i =>
    [.mov .rax (.mem (at_ .rbx (Layout.oSkPrf + 8 * i))), .alu .xor .rax (.reg .rcx), .store (at_ .rbx (oKp + 8 * i)) .rax]) ++
    (List.range (8 - p.n / 8)).map fun i => .store (at_ .rbx (oKp + p.n + 8 * i)) .rcx

/-- `R`, HMAC-SHA-256(`SK.prf`, `addrnd ‖ M′`), over the signature's first
32 bytes. -/
def hashR : Prog isa :=
  .seq (.block (padKey p 0x3636363636363636)) (.seq (hashM f [(.scr oKp, 64), (.slot fRnd, p.n)] (.scr oIh))
    (.seq (.block (padKey p 0x5c5c5c5c5c5c5c5c)) (.seq (sInit f)
      (.seq (sUpd f [.mov32 .rsi (.imm 0)] (scrA .rdx oKp) [.mov32 .rcx (.imm 64)])
      (.seq (sUpd f [.mov32 .rsi (.imm 64)] (scrA .rdx oIh) [.mov32 .rcx (.imm 32)])
        (sFin f [.mov32 .rsi (.imm 96)] [.mov .rdx (.mem (stk fSig))]))))))

/-- MGF1's seed after its hash: `R` (at the frame's slot `fR`) and
`PK.seed` before it, the counter 0 after it. -/
def mgfPrep (fR : Nat) : List Instr :=
  [.mov .rsi (.mem (stk fR))] ++ copyWords .rbx oMb .rsi 0 (p.n / 8) ++
    copyWords .rbx (oMb + p.n) .rbx Layout.oPkSeed (p.n / 8) ++
    [.mov32 .rax (.imm 0), .store32 (at_ .rbx (oMb + 2 * p.n + 32)) .rax]

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`, with `R`
at the frame's slot `fR`. -/
def hashD (fR : Nat) : Prog isa :=
  .seq (hashM f [(.slot fR, p.n), (.scr Layout.oPkSeed, p.n), (.scr Layout.oPkRoot, p.n)] (.scr (oMb + 2 * p.n)))
    (.seq (.block (mgfPrep p fR)) (.seq (sInit f)
      (.seq (sUpd f [.mov32 .rsi (.imm 0)] (scrA .rdx oMb) [.mov32 .rcx (.imm (BitVec.ofNat 32 (2 * p.n + 36)))])
        (sFin f [.mov32 .rsi (.imm (BitVec.ofNat 32 (2 * p.n + 36)))] (scrA .rdx Layout.oDigest)))))

/-- The frame's prologue: SHAKE's but for the round constants, then the
mid-state's arguments. -/
def signPro : Prog isa :=
  .seq (.block ([.store8 (stk (fHdr + 1)) .r8, .mov .rdi (.mem (stk fScr))] ++ kgSave .rdi ++
    [.mov .rbx (.reg .rdi), .mov .rsi (.mem (stk fKey))] ++
    (List.range 4).flatMap (fun c => copyWords .rbx (Layout.oKeys + 32 * c) .rsi (p.n * c) (p.n / 8))))
    (.seq (seedCall p) (midCall p))

/-- The body of the frame. -/
def signBody : Prog isa :=
  .seq (signPro p) (.seq (.call f.cName f.cCode)
    (.seq (hashR p f) (.seq (hashD p f fSig) (signTail p f.toFns))))

/-- `sign` for `p`. -/
def sign : Prog isa := signWith (signBody p f)

/-! ## Verification

As SHAKE's (`Verify.verifyWith`, `Verify.verifyTail`), but for the
prologue, which computes the hash value after `PK.seed`'s block as key
generation does, and the digest, `hashD` with `R` the signature's first
bytes. -/

open VG.Impl.SlhDsa.X86_64.Verify (fVSig verifyTail verifyWith)

/-- The functions verification calls besides `Fns`'s, with the name of the
one that computes the chains of a WOTS⁺ signature. -/
structure VFns extends Verify.VFns where
  chainsName : String

/-- The name of the function of the chains whose name ends with `chsfx`: with
`""`, SHAKE's (`Verify.VFns.ofVariant`), whose code it shares. -/
def chainsNameOf (chsfx : String) : String :=
  if chsfx = "" then s!"vg_slhdsa_chains_n{p.n}" else s!"vg_slhdsa_sha2_chains_n{p.n}{chsfx}"

/-- Those for the parameter set `p`, named `set`, and the variant whose suffix
is `sfx`: `thash1`, whose name ends with `t1sfx`, and the function of the
chains, the code `chains` makes over the `thash4` of a name, whose name ends
with `chsfx`. -/
def vfnsOf (set sfx t1sfx chsfx : String) (t1 : Prog isa) (chains : String → Prog isa) : VFns where
  forsPkName := s!"vg_slhdsa_forspk_{set}{sfx}"
  xmssPkName := s!"vg_slhdsa_sha2_xmsspk_{set}{sfx}"
  t1name := s!"vg_slhdsa_sha2_thash1_n{p.n}{t1sfx}"
  t1 := t1
  chains := .call (chainsNameOf p chsfx) (chains f.t4name)
  chainsName := chainsNameOf p chsfx

/-- The chains of a signature, four at a time, over the `thash4` named
`t4name`, whose code is `t4`. -/
def chains4 (t4name : String) (t4 : Prog isa) : Prog isa :=
  Verify.wotsChains p ⟨t4name, t4, "", .block [], "", .block [], "", "", ""⟩

/-- The frame's prologue: SHAKE's but for the round constants, then the
mid-state's arguments. -/
def verifyPro : Prog isa :=
  .seq (.block ([.store8 (stk (fHdr + 1)) .r8, .mov .rdi (.mem (stk fScr)), .mov .rsi (.mem (stk fKey))] ++
    kgSave .rdi ++ [.mov .rbx (.reg .rdi)] ++
    (List.range 2).flatMap (fun c => copyWords .rbx (Layout.oPkSeed + 32 * c) .rsi (p.n * c) (p.n / 8))))
    (.seq (seedCall p) (midCall p))

/-- The body of verification's frame. -/
def verifyBody (g : Verify.VFns) : Prog isa :=
  .seq (verifyPro p) (.seq (.call f.cName f.cCode) (.seq (hashD p f fVSig) (verifyTail p f.toFns g)))

/-- `verify` for `p`. -/
def verify (g : Verify.VFns) : Prog isa := verifyWith p (verifyBody p f g)

end VG.Impl.SlhDsa.X86_64.Sha2
