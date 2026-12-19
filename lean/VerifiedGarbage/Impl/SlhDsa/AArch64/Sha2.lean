module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Shake
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Verify
public import VerifiedGarbage.Impl.Pbkdf2.Md.AArch64

/-!
# SLH-DSA (SHA2) on AArch64: the hashes of the message

The SHA2 parameter sets' functions are the SHAKE ones' (`Shake.lean`,
`Verify.lean`), over SHA2's `thash4` (`Thash4Sha2.lean`), but for the hashes
of the message, which are SHA-256's, from its streaming functions (`init`,
`update`, `finalize`, `Fns.hs`, over the variant's compression function):

* `R = PRF_msg(SK.prf, addrnd, M′)`, HMAC-SHA-256 truncated to `n` bytes
  (`hashR`): the inner hash, of the block `SK.prf ⊕ ipad` (`SK.prf` padded
  with zeros) and the text, to `oIh`; then the outer one, of the block
  `SK.prf ⊕ opad` and the inner hash, whose 32 bytes are written over the
  signature's first ones.
* `H_msg(R, PK.seed, PK.root, M′)`, MGF1-SHA-256 of
  `R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, whose `m ≤ 32` bytes
  are the first block's (`hashD`): SHA-256 of that seed and the counter 0,
  written to `oDigest` (32 bytes, before `oDigits`).

`M′ = 0 ‖ ctx_len ‖ ctx ‖ M` is hashed in three pieces: its header at
`oHdr`, `ctx` and `M`, with `ctx` and its length in `x22` and `x23`, `M` and
its length in `x20` and `x21`, as SHAKE's code has them. The padded key, the
inner hash, MGF1's seed, the streaming state and the working space of
`update` and `finalize` are in `scratch` after everything the other
functions use (`oKp`, `oIh`, `oMb`, `oHs`, `oHw`).
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Sha2

open VG.AArch64
open VG.Spec.SlhDsa (Params)

/-- The internal functions of a SHA2 parameter set's code: the SHAKE code's
(`thash4` and the functions above it) and SHA-256's streaming functions. -/
structure Fns extends Shake.Fns where
  hs : Impl.Pbkdf2.Md.AArch64.Stream

variable (p : Params) (f : Fns)

/-- A padded key's block, `SK.prf ⊕ ipad` or `SK.prf ⊕ opad`. -/
def oKp : Nat := Layout.oEnd
/-- The inner hash of HMAC. -/
def oIh : Nat := oKp + 64
/-- MGF1's seed: `R ‖ PK.seed ‖ SHA-256(…) ‖ toByte(0, 4)`. -/
def oMb : Nat := oIh + 32
/-- SHA-256's streaming state. -/
def oHs : Nat := oMb + 72
/-- The working space of `update` and `finalize`. -/
def oHw : Nat := oHs + 96

/-- `init` of the streaming state. -/
def sInit : Prog isa := .seq (.block (lea .x0 .x19 oHs)) (.call f.hs.initN f.hs.initC)

/-- `update` of the streaming state with the count set by `count` (in
`x1`), the data by `src` (in `x2`) and its length by `len` (in `x3`). -/
def sUpd (count src len : List Instr) : Prog isa :=
  .seq (.block (lea .x0 .x19 oHs ++ count ++ src ++ len ++ lea .x4 .x19 oHw)) (.call f.hs.updN f.hs.updC)

/-- `finalize` of the streaming state with the count set by `count`, to
the address set by `dst` (in `x2`). -/
def sFin (count dst : List Instr) : Prog isa :=
  .seq (.block (lea .x0 .x19 oHs ++ count ++ dst ++ lea .x3 .x19 oHw)) (.call f.hs.finN f.hs.finC)

/-- `d ← v`. -/
def imm (d : Reg) (v : Nat) : List Instr := movV d v

/-- `update` with the pieces `ps` (each its address, set in `x2`, and its
length), the first after `c` bytes. -/
def sPieces : Nat → List (List Instr × Nat) → Prog isa → Prog isa
  | _, [], k => k
  | c, (a, l) :: ps, k => .seq (sUpd f (imm .x1 c) a (imm .x3 l)) (sPieces (c + l) ps k)

/-- SHA-256 of the pieces `ps` and then `M′` to `dst` (set in `x2`). -/
def hashM (ps : List (List Instr × Nat)) (dst : List Instr) : Prog isa :=
  let c := (ps.map Prod.snd).sum
  .seq (sInit f) (sPieces f 0 ps
    (.seq (sUpd f (imm .x1 c) (lea .x2 .x19 Layout.oHdr) (imm .x3 2))
    (.seq (sUpd f (imm .x1 (c + 2)) [.addImm .x .x2 .x22 0] [.addImm .x .x3 .x23 0])
    (.seq (sUpd f [.addImm .x .x1 .x23 (c + 2)] [.addImm .x .x2 .x20 0] [.addImm .x .x3 .x21 0])
      (sFin f [.addImm .x .x1 .x23 (c + 2), .add .x .x1 .x1 .x21] dst)))))

/-- `w` in each of the four 16-bit parts of `d`. -/
def rep16 (d : Reg) (w : BitVec 16) : List Instr :=
  [.movz .x d w 0, .movk .x d w 1, .movk .x d w 2, .movk .x d w 3]

/-- `SK.prf` padded to a block and XORed with the byte of which `pad` is
twice, to `oKp`, through `x9` and `x15`. -/
def padKey (pad : BitVec 16) : List Instr :=
  rep16 .x15 pad ++ (List.range (p.n / 8)).flatMap (fun i =>
    [.ldr .x .x9 .x19 (Layout.oSkPrf + 8 * i), .logic .eor .x .x9 .x9 .x15, .str .x .x9 .x19 (oKp + 8 * i)]) ++
    (List.range (8 - p.n / 8)).map fun i => .str .x .x15 .x19 (oKp + p.n + 8 * i)

/-- `R`, HMAC-SHA-256(`SK.prf`, `addrnd ‖ M′`), over the signature's first
32 bytes (`sig` in `x25`, `addrnd` in `x24`). -/
def hashR : Prog isa :=
  .seq (.block (padKey p 0x3636)) (.seq (hashM f [(lea .x2 .x19 oKp, 64), ([.addImm .x .x2 .x24 0], p.n)]
      (lea .x2 .x19 oIh))
    (.seq (.block (padKey p 0x5c5c)) (.seq (sInit f)
      (.seq (sUpd f (imm .x1 0) (lea .x2 .x19 oKp) (imm .x3 64))
      (.seq (sUpd f (imm .x1 64) (lea .x2 .x19 oIh) (imm .x3 32))
        (sFin f (imm .x1 96) [.addImm .x .x2 .x25 0]))))))

/-- MGF1's seed after its hash: `R` (at `r`) and `PK.seed` before it, the
counter 0 after it. -/
def mgfPrep (r : Reg) : List Instr :=
  copyWords .x19 oMb r 0 (p.n / 8) ++ copyWords .x19 (oMb + p.n) .x19 Layout.oPkSeed (p.n / 8) ++
    lea .x10 .x19 oMb ++ [.movz .x .x9 0 0, .str .w .x9 .x10 (2 * p.n + 32)]

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`, with `R`
at `r`. -/
def hashD (r : Reg) : Prog isa :=
  .seq (hashM f [([.addImm .x .x2 r 0], p.n), (lea .x2 .x19 Layout.oPkSeed, p.n), (lea .x2 .x19 Layout.oPkRoot, p.n)]
      (lea .x2 .x19 (oMb + 2 * p.n)))
    (.seq (.block (mgfPrep p r)) (.seq (sInit f)
      (.seq (sUpd f (imm .x1 0) (lea .x2 .x19 oMb) (imm .x3 (2 * p.n + 36)))
        (sFin f (imm .x1 (2 * p.n + 36)) (lea .x2 .x19 Layout.oDigest)))))

/-- `sign` for `p`: SHAKE's, with these hashes. -/
def sign : Prog isa := Shake.signWith (Shake.signBodyWith p f.toFns (hashR p f) (hashD p f .x25))

/-- The names of the functions verification calls besides `Fns`'s, for the
parameter set named `set`: the same for every variant, as `Fns.ofSha2`'s. -/
def vfnsOf (set : String) : Verify.VFns where
  forsPkName := s!"vg_slhdsa_sha2_forspk_{set}_shared"
  xmssPkName := s!"vg_slhdsa_sha2_xmsspk_{set}_shared"

/-- `verify` for `p`: SHAKE's, with the digest `hashD`, `R` the signature's first bytes. -/
def verify (g : Verify.VFns) : Prog isa :=
  Verify.verifyWith p (Verify.verifyBodyWith p f.toFns g (hashD p f .x24))

end VG.Impl.SlhDsa.AArch64.Sha2
