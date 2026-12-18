module

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Shake
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Verify
public import VerifiedGarbage.Impl.Sha256.PPC64LE.Stream
public import VerifiedGarbage.Spec.Sha256.Contract

/-!
# SLH-DSA (SHA2) on PPC64LE: the hashes of the message

As on AArch64 (`Impl/SlhDsa/AArch64/Sha2.lean`): the SHA2 parameter sets'
functions are the SHAKE ones' (`Shake.lean`, `Verify.lean`), over SHA2's
`thash4` (`Thash4Sha2.lean`), but for the hashes of the message, which are
SHA-256's, from its streaming functions (`vg_sha256_init`,
`vg_sha256_update_scratch` and `vg_sha256_finalize_scratch`,
`Impl/Sha256/PPC64LE/Stream.lean`):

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
`oHdr`, `ctx` and `M`, with `ctx` and its length in `r22` and `r23`, `M` and
its length in `r20` and `r21`, as SHAKE's code has them. The padded key, the
inner hash, MGF1's seed, the streaming state and the working space of
`update` and `finalize` are in the room the SHAKE code's sponge takes
(`oStream`), which nothing else uses before the hashes are done.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Sha2

open VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.PPC64LE.Shake (Fns)

variable (p : Params) (f : Fns)

/-- A padded key's block, `SK.prf ⊕ ipad` or `SK.prf ⊕ opad`. -/
def oKp : Nat := Layout.oStream
/-- The inner hash of HMAC. -/
def oIh : Nat := oKp + 64
/-- MGF1's seed: `R ‖ PK.seed ‖ SHA-256(…) ‖ toByte(0, 4)`. -/
def oMb : Nat := oIh + 32
/-- SHA-256's streaming state. -/
def oHs : Nat := oMb + 72
/-- The working space of `update` and `finalize`. -/
def oHw : Nat := oHs + 96

/-- `init` of the streaming state. -/
def sInit : Prog isa :=
  .seq (.block [.addi .r3 .r19 oHs]) (.call Spec.Sha256.initApi.name Impl.Sha256.PPC64LE.Stream.init)

/-- `update` of the streaming state with the count set by `count` (in
`r4`), the data by `src` (in `r5`) and its length by `len` (in `r6`). -/
def sUpd (count src len : List Instr) : Prog isa :=
  .seq (.block ([.addi .r3 .r19 oHs] ++ count ++ src ++ len ++ [.addi .r7 .r19 oHw]))
    (.call "vg_sha256_update_scratch" Impl.Sha256.PPC64LE.Stream.update)

/-- `finalize` of the streaming state with the count set by `count`, to
the address set by `dst` (in `r5`). -/
def sFin (count dst : List Instr) : Prog isa :=
  .seq (.block ([.addi .r3 .r19 oHs] ++ count ++ dst ++ [.addi .r6 .r19 oHw]))
    (.call "vg_sha256_finalize_scratch" Impl.Sha256.PPC64LE.Stream.finalize)

/-- `d ← v`. -/
def imm (d : Reg) (v : Nat) : List Instr := movV d v

/-- `update` with the pieces `ps` (each its address, set in `r5`, and its
length), the first after `c` bytes. -/
def sPieces : Nat → List (List Instr × Nat) → Prog isa → Prog isa
  | _, [], k => k
  | c, (a, l) :: ps, k => .seq (sUpd (imm .r4 c) a (imm .r6 l)) (sPieces (c + l) ps k)

/-- SHA-256 of the pieces `ps` and then `M′` to `dst` (set in `r5`). -/
def hashM (ps : List (List Instr × Nat)) (dst : List Instr) : Prog isa :=
  let c := (ps.map Prod.snd).sum
  .seq sInit (sPieces 0 ps
    (.seq (sUpd (imm .r4 c) [.addi .r5 .r19 Layout.oHdr] (imm .r6 2))
    (.seq (sUpd (imm .r4 (c + 2)) [mov .r5 .r22] [mov .r6 .r23])
    (.seq (sUpd [.addi .r4 .r23 (c + 2)] [mov .r5 .r20] [mov .r6 .r21])
      (sFin [.addi .r4 .r23 (c + 2), .add .r4 .r4 .r21] dst)))))

/-- The byte of which `w` is twice in each of the eight bytes of `d`. -/
def rep16 (d : Reg) (w : BitVec 16) : List Instr :=
  [.li d 0, .oris d d w, .ori d d w, .lsl d d 32, .oris d d w, .ori d d w]

/-- `SK.prf` padded to a block and XORed with the byte of which `pad` is
twice, to `oKp`, through `r9` and `r6`. -/
def padKey (pad : BitVec 16) : List Instr :=
  rep16 .r6 pad ++ (List.range (p.n / 8)).flatMap (fun i =>
    [.load .d .r9 .r19 (Layout.oSkPrf + 8 * i), .logic .xor .r9 .r9 .r6, .store .d .r9 .r19 (oKp + 8 * i)]) ++
    (List.range (8 - p.n / 8)).map fun i => .store .d .r6 .r19 (oKp + p.n + 8 * i)

/-- `R`, HMAC-SHA-256(`SK.prf`, `addrnd ‖ M′`), over the signature's first
32 bytes (`sig` in `r25`, `addrnd` in `r24`). -/
def hashR : Prog isa :=
  .seq (.block (padKey p 0x3636)) (.seq (hashM [([.addi .r5 .r19 oKp], 64), ([mov .r5 .r24], p.n)]
      [.addi .r5 .r19 oIh])
    (.seq (.block (padKey p 0x5c5c)) (.seq sInit
      (.seq (sUpd (imm .r4 0) [.addi .r5 .r19 oKp] (imm .r6 64))
      (.seq (sUpd (imm .r4 64) [.addi .r5 .r19 oIh] (imm .r6 32))
        (sFin (imm .r4 96) [mov .r5 .r25]))))))

/-- MGF1's seed after its hash: `R` (at `r`) and `PK.seed` before it, the
counter 0 after it. -/
def mgfPrep (r : Reg) : List Instr :=
  copyWords .r19 oMb r 0 (p.n / 8) ++ copyWords .r19 (oMb + p.n) .r19 Layout.oPkSeed (p.n / 8) ++
    [.li .r9 0, .store .w .r9 .r19 (oMb + 2 * p.n + 32)]

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`, with `R`
at `r`. -/
def hashD (r : Reg) : Prog isa :=
  .seq (hashM [([mov .r5 r], p.n), ([.addi .r5 .r19 Layout.oPkSeed], p.n), ([.addi .r5 .r19 Layout.oPkRoot], p.n)]
      [.addi .r5 .r19 (oMb + 2 * p.n)])
    (.seq (.block (mgfPrep p r)) (.seq sInit
      (.seq (sUpd (imm .r4 0) [.addi .r5 .r19 oMb] (imm .r6 (2 * p.n + 36)))
        (sFin (imm .r4 (2 * p.n + 36)) [.addi .r5 .r19 Layout.oDigest]))))

/-- `sign` for `p`: SHAKE's, with these hashes. -/
def sign : Prog isa := Shake.signWith (Shake.signBodyWith p f (hashR p) (hashD p .r25))

/-- `verify` for `p`: SHAKE's, with the digest `hashD`, `R` the signature's first bytes. -/
def verify (g : Verify.VFns) : Prog isa :=
  Verify.verifyWith p (Verify.verifyBodyWith p f g (hashD p .r24))

end VG.Impl.SlhDsa.PPC64LE.Sha2
