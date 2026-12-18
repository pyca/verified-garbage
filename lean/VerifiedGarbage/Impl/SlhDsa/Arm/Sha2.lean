module

public import VerifiedGarbage.Impl.SlhDsa.Arm.Verify
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4Sha2
public import VerifiedGarbage.Impl.Sha256.Arm.Stream

/-!
# SLH-DSA (SHA2) on ARMv7: the hashes of the message

The SHA2 parameter sets' functions are the SHAKE ones' (`Shake.lean`,
`Verify.lean`), over SHA2's `thash4` (`Thash4Sha2.lean`), but for the hashes
of the message, which are SHA-256's, from its streaming functions
(`vg_sha256_init_core`, `vg_sha256_update_scratch`,
`vg_sha256_finalize_scratch`, `Impl.Sha256.Arm.Stream.streamFns`), as on
AArch64 (`Impl/SlhDsa/AArch64/Sha2.lean`):

* `R = PRF_msg(SK.prf, addrnd, M′)`, HMAC-SHA-256 truncated to `n` bytes
  (`hashR`): the inner hash, of the block `SK.prf ⊕ ipad` (`SK.prf` padded
  with zeros) and the text, to `oIh`; then the outer one, of the block
  `SK.prf ⊕ opad` and the inner hash, whose 32 bytes are written over the
  signature's first ones.
* `H_msg(R, PK.seed, PK.root, M′)`, MGF1-SHA-256 of
  `R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, whose `m ≤ 32` bytes
  are the first block's (`hashD`): SHA-256 of that seed and the counter 0,
  written to `oDigest` (32 bytes, before `oDigits`).

After the digest (`hashDMid`), and in key generation once the keys are in
`scratch` (`keyGen`), the functions compute the hash value of SHA-256 after
`PK.seed`'s block, which SHA2's `thash4` reads (`Thash4Sha2.midInit`).

`M′ = 0 ‖ ctx_len ‖ ctx ‖ M` is hashed in three pieces: its header at
`oHdr`, `ctx` and `M`, with `ctx` and its length in `r7` and `r8`, `M` and
its length in `r5` and `r6`, as SHAKE's code has them. `update` and
`finalize` take some of their arguments on the stack, in a frame of 16 and
8 bytes (`Shake.callA`); the counts, below `2³²`, are `r2`, with `r3` zero.
The padded key, the inner hash, MGF1's seed, the streaming state and the
working space of `update` and `finalize` are in `scratch` after everything
the other functions use (`oKp`, `oIh`, `oMb`, `oHs`, `oHw`).
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Sha2

open VG.Arm
open VG.Spec.SlhDsa (Params)
open VG.Impl.SlhDsa.Arm.Shake (Arg callA)

variable (p : Params) (f : Shake.Fns)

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
def sInit : Prog isa :=
  .seq (.block (lea .r0 .r4 oHs)) (.call "vg_sha256_init_core" Impl.Sha256.Arm.Stream.init)

/-- `update` of the streaming state with the count `count`, the data `src`
and its length `len`. -/
def sUpd (count src len : Arg) : Prog isa :=
  callA "vg_sha256_update_scratch" Impl.Sha256.Arm.Stream.update count
    [(.r0, .scr oHs), (.r3, .imm 0)] [src, len, .scr oHw]

/-- `finalize` of the streaming state with the count `count`, to `dst`. -/
def sFin (count dst : Arg) : Prog isa :=
  callA "vg_sha256_finalize_scratch" Impl.Sha256.Arm.Stream.finalize count
    [(.r0, .scr oHs), (.r3, .imm 0)] [dst, .scr oHw]

/-- `update` with the pieces `ps` (each its address and its length), the
first after `c` bytes. -/
def sPieces : Nat → List (Arg × Nat) → Prog isa → Prog isa
  | _, [], k => k
  | c, (a, l) :: ps, k => .seq (sUpd (.imm c) a (.imm l)) (sPieces (c + l) ps k)

/-- SHA-256 of the pieces `ps` and then `M′` to `dst`. -/
def hashM (ps : List (Arg × Nat)) (dst : Arg) : Prog isa :=
  let c := (ps.map Prod.snd).sum
  .seq sInit (sPieces 0 ps
    (.seq (sUpd (.imm c) (.scr Layout.oHdr) (.imm 2))
    (.seq (sUpd (.imm (c + 2)) (.reg .r7) (.reg .r8))
    (.seq (sUpd (.regImm .r8 (c + 2)) (.reg .r5) (.reg .r6))
      (sFin (.sum .r8 .r6 (c + 2)) dst)))))

/-- `SK.prf` padded to a block and XORed with the byte `pad` in each of its
bytes, to `oKp`, through `r0`–`r2`. -/
def padKey (pad : Nat) : List Instr :=
  movI .r1 (pad * 0x01010101) ++ lea .r2 .r4 oKp ++ (List.range (p.n / 4)).flatMap (fun i =>
    [.ldr .r0 .r4 (Layout.oSkPrf + 4 * i), .dp .eor .r0 .r0 (.reg .r1), .str .r0 .r2 (4 * i)]) ++
    (List.range (16 - p.n / 4)).map fun i => .str .r1 .r2 (p.n + 4 * i)

/-- `R`, HMAC-SHA-256(`SK.prf`, `addrnd ‖ M′`), over the signature's first
32 bytes (`sig` in `r10`, `addrnd` in `r9`). -/
def hashR : Prog isa :=
  .seq (.block (padKey p 0x36)) (.seq (hashM [(.scr oKp, 64), (.reg .r9, p.n)] (.scr oIh))
    (.seq (.block (padKey p 0x5c)) (.seq sInit
      (.seq (sUpd (.imm 0) (.scr oKp) (.imm 64))
      (.seq (sUpd (.imm 64) (.scr oIh) (.imm 32))
        (sFin (.imm 96) (.reg .r10)))))))

/-- MGF1's seed after its hash: `R` (at `r`) and `PK.seed` before it, the
counter 0 after it, through `r0`. -/
def mgfPrep (r : Reg) : List Instr :=
  lea .r0 .r4 oMb ++ copyWords .r0 0 r 0 (p.n / 4) ++ copyWords .r0 p.n .r4 Layout.oPkSeed (p.n / 4) ++
    [.mov .r12 (.imm 0), .str .r12 .r0 (2 * p.n + 32)]

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`, with `R`
at `r`. -/
def hashD (r : Reg) : Prog isa :=
  .seq (hashM [(.reg r, p.n), (.scr Layout.oPkSeed, p.n), (.scr Layout.oPkRoot, p.n)] (.scr (oMb + 2 * p.n)))
    (.seq (.block (mgfPrep p r)) (.seq sInit
      (.seq (sUpd (.imm 0) (.scr oMb) (.imm (2 * p.n + 36)))
        (sFin (.imm (2 * p.n + 36)) (.scr Layout.oDigest)))))

/-- The digest, then the hash value after `PK.seed`'s block, which
`thash4` reads (`Thash4Sha2.midInit`). -/
def hashDMid : Prog isa := .seq (hashD p .r10) Thash4Sha2.midInit

/-- `keygen` for `p`: SHAKE's, with the hash value after `PK.seed`'s block
computed once the keys are at `oKeys`. -/
def keyGen : Prog isa := Shake.keyGenWith p f Thash4Sha2.midInit

/-- `sign` for `p`: SHAKE's, with these hashes. -/
def sign : Prog isa := Shake.signWith (Shake.signBodyWith p f (hashR p) (hashDMid p))

/-- The names of the functions verification calls besides `Fns`'s, for the
parameter set named `set`. -/
def vfnsOf (set : String) : Verify.VFns where
  forsPkName := s!"vg_slhdsa_sha2_forspk_{set}"
  xmssPkName := s!"vg_slhdsa_sha2_xmsspk_{set}"

/-- `verify` for `p`: SHAKE's, with the digest `hashD`, `R` the signature's
first bytes. -/
def verify (g : Verify.VFns) : Prog isa :=
  Verify.verifyWith p (Verify.verifyBodyWith p f g (hashDMid p))

end VG.Impl.SlhDsa.Arm.Sha2
