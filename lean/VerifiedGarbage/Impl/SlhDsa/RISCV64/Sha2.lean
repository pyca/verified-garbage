module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Verify
public import VerifiedGarbage.Impl.Sha256.RISCV64.Fn

/-!
# SLH-DSA (SHA2) on RISC-V: the hashes of the message

The SHA2 parameter sets' functions are the SHAKE ones' (`Shake.lean`,
`Verify.lean`), over SHA2's `thash4` (`Thash4Sha2.lean`), but for the hashes
of the message, which are SHA-256's, from its streaming functions
(`vg_sha256_init_core`, `_update_core`, `_finalize_core`,
`Impl.Sha256.RISCV64.Fn.hash256`, the internal instances the one-shot digest
and HMAC call, which take their frames on the stack), as on AArch64
(`Impl/SlhDsa/AArch64/Sha2.lean`):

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
`oHdr`, `ctx` and `M`, with `ctx` and its length in `s5` and `s6`, `M` and
its length in `s3` and `s4`, as SHAKE's code has them. The padded key, the
inner hash, MGF1's seed and the streaming state are in `scratch` after
everything the other functions use (`oKp`, `oIh`, `oMb`, `oHs`).
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Sha2

open VG.RISCV64
open VG.Spec.SlhDsa (Params)
open VG.Impl.Words64.RISCV64 (movImm64)

variable (p : Params) (f : Shake.Fns)

/-- A padded key's block, `SK.prf ⊕ ipad` or `SK.prf ⊕ opad`. -/
def oKp : Nat := Layout.oEnd
/-- The inner hash of HMAC. -/
def oIh : Nat := oKp + 64
/-- MGF1's seed: `R ‖ PK.seed ‖ SHA-256(…) ‖ toByte(0, 4)`. -/
def oMb : Nat := oIh + 32
/-- SHA-256's streaming state. -/
def oHs : Nat := oMb + 72

/-- `init` of the streaming state. -/
def sInit : Prog isa := .seq (.block (lea .a0 .s2 oHs)) Impl.Sha256.RISCV64.Fn.hash256.callInit

/-- `update` of the streaming state with the count set by `count` (in
`a1`), the data by `src` (in `a2`) and its length by `len` (in `a3`). -/
def sUpd (count src len : List Instr) : Prog isa :=
  .seq (.block (lea .a0 .s2 oHs ++ count ++ src ++ len)) Impl.Sha256.RISCV64.Fn.hash256.callUpd

/-- `finalize` of the streaming state with the count set by `count`, to
the address set by `dst` (in `a2`). -/
def sFin (count dst : List Instr) : Prog isa :=
  .seq (.block (lea .a0 .s2 oHs ++ count ++ dst)) Impl.Sha256.RISCV64.Fn.hash256.callFin

/-- `d ← v`. -/
def imm (d : Reg) (v : Nat) : List Instr := movV d v

/-- `update` with the pieces `ps` (each its address, set in `a2`, and its
length), the first after `c` bytes. -/
def sPieces : Nat → List (List Instr × Nat) → Prog isa → Prog isa
  | _, [], k => k
  | c, (a, l) :: ps, k => .seq (sUpd (imm .a1 c) a (imm .a3 l)) (sPieces (c + l) ps k)

/-- SHA-256 of the pieces `ps` and then `M′` to `dst` (set in `a2`). -/
def hashM (ps : List (List Instr × Nat)) (dst : List Instr) : Prog isa :=
  let c := (ps.map Prod.snd).sum
  .seq sInit (sPieces 0 ps
    (.seq (sUpd (imm .a1 c) (lea .a2 .s2 Layout.oHdr) (imm .a3 2))
    (.seq (sUpd (imm .a1 (c + 2)) [.addi .a2 .s5 0] [.addi .a3 .s6 0])
    (.seq (sUpd [.addi .a1 .s6 (c + 2)] [.addi .a2 .s3 0] [.addi .a3 .s4 0])
      (sFin [.addi .a1 .s6 (c + 2), .add .a1 .a1 .s4] dst)))))

/-- `SK.prf` padded to a block and XORed with the byte `pad` repeated, to
`oKp` (at `t3`), through `t2`, `t5` and `t6`. -/
def padKey (pad : Nat) : List Instr :=
  movImm64 .t5 .t6 (BitVec.ofNat 64 (pad * 0x0101010101010101)) ++ lea .t3 .s2 oKp ++
    (List.range (p.n / 8)).flatMap (fun i =>
      [.load .d .t2 .s2 (Layout.oSkPrf + 8 * i), .logic .xor .t2 .t2 .t5, .store .d .t2 .t3 (8 * i)]) ++
    (List.range (8 - p.n / 8)).map fun i => .store .d .t5 .t3 (p.n + 8 * i)

/-- `R`, HMAC-SHA-256(`SK.prf`, `addrnd ‖ M′`), over the signature's first
32 bytes (`sig` in `s8`, `addrnd` in `s7`). -/
def hashR : Prog isa :=
  .seq (.block (padKey p 0x36)) (.seq (hashM [(lea .a2 .s2 oKp, 64), ([.addi .a2 .s7 0], p.n)]
      (lea .a2 .s2 oIh))
    (.seq (.block (padKey p 0x5c)) (.seq sInit
      (.seq (sUpd (imm .a1 0) (lea .a2 .s2 oKp) (imm .a3 64))
      (.seq (sUpd (imm .a1 64) (lea .a2 .s2 oIh) (imm .a3 32))
        (sFin (imm .a1 96) [.addi .a2 .s8 0]))))))

/-- MGF1's seed after its hash: `R` (at `r`, at any address) and `PK.seed`
before it, the counter 0 after it (through `t3`). -/
def mgfPrep (r : Reg) : List Instr :=
  lea .t3 .s2 oMb ++ copyWordsU .t3 0 r 0 (p.n / 8) ++ copyWords .t3 p.n .s2 Layout.oPkSeed (p.n / 8) ++
    [.li .t2 0, .store .w .t2 .t3 (2 * p.n + 32)]

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`, with `R`
at `r`. -/
def hashD (r : Reg) : Prog isa :=
  .seq (hashM [([.addi .a2 r 0], p.n), (lea .a2 .s2 Layout.oPkSeed, p.n), (lea .a2 .s2 Layout.oPkRoot, p.n)]
      (lea .a2 .s2 (oMb + 2 * p.n)))
    (.seq (.block (mgfPrep p r)) (.seq sInit
      (.seq (sUpd (imm .a1 0) (lea .a2 .s2 oMb) (imm .a3 (2 * p.n + 36)))
        (sFin (imm .a1 (2 * p.n + 36)) (lea .a2 .s2 Layout.oDigest)))))

/-- `sign` for `p`: SHAKE's, with these hashes. -/
def sign : Prog isa := Shake.signWith (Shake.signBodyWith p f (hashR p) (hashD p .s8))

/-- `verify` for `p`: SHAKE's, with the digest `hashD`, `R` the signature's first bytes. -/
def verify (g : Verify.VFns) : Prog isa :=
  Verify.verifyWith p (Verify.verifyBodyWith p f g (hashD p .s7))

end VG.Impl.SlhDsa.RISCV64.Sha2
