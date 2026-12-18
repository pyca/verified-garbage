module

public import VerifiedGarbage.Impl.SlhDsa.X86.Fn
public import VerifiedGarbage.Impl.SlhDsa.X86.Sha2

/-! # SLH-DSA (SHA2) on x86 (32-bit): the functions as emitted

The SHA2 parameter sets' functions are the SHAKE ones' (`Shake.lean`,
`Verify.lean`, `Fn.lean`) but for the hash value after `PK.seed`'s block,
which `thash4` reads at `work + 1600` (`Sha2.midState`), and the hashes of
the message (`Sha2.hashR`, `Sha2.hashD`):

* `keyGenSha2`: SHAKE's `keyGen` with `midState` after the keys and the
  lanes' `PK.seed` are copied, before the tree addresses and the call of
  `xmssTree`;
* `signSha2`: SHAKE's frame (`Shake.signWith`) around its prologue
  (`Shake.signPro`), `midState`, `R` (`hashR`), the digest (`hashD`) and
  SHAKE's tail (`Shake.signTail`);
* `signDeterministicSha2`: SHAKE's (`Fn.signDetBody`), calling
  `vg_slhdsa_sha2_{set}_sign{sfx}`;
* `verifySha2`: SHAKE's frame (`Verify.verifyWith`) around its prologue
  (`Verify.verifyPro`), `midState`, the digest of the signature's `R` and
  SHAKE's tail (`Verify.verifyTail`).

Each is cleaned up as SHAKE's (`Impl.Scrub.X86.scrubAll`), with the bytes
below the stack pointer its frames and calls use (`stackKgSha2`, …): the
leaf's 16 bytes, then the deepest call. SHA2's `thash4` uses 36 bytes of
stack (SHAKE's 28), `update` and `finalize` 48 with their arguments and
return address, and the compression function 20, so that:

* key generation: the leaf (16), `xmssTree`'s arguments and return
  address (12) and its 108 bytes, through `levels` and `wots4` down to
  `thash4`'s 36: 136;
* signing: the same, through `xmssTree` or `forsSign`: 136;
* verification: the leaf (16), `xmssPk`'s or `forsPk`'s arguments and
  return address (12), their leaf (16), `thash4`'s call (16 for its
  arguments and return address, 4 for its frame) and 36: 100;
* deterministic signing: its frame of 32 bytes, the call's return address
  and `sign`'s 136: 172.

The streaming calls (48 below the leaf's 16) and the compression function's
(20 below it) are within these.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.FnSha2

open VG.X86
open VG.Spec.SlhDsa (Params)
open VG.Impl.Scrub.X86 (scrubAll)
open VG.Impl.SlhDsa.X86.Shake (kSeeds kScr var seedLanes treeLanes writeKeys xmssCode aSig)

/-- `++`, grouping to the right. -/
local infixr:65 " +++ " => HAppend.hAppend

variable (p : Params) (f : Sha2.Fns)

/-- The bytes of stack below the stack pointer that key generation, signing,
verification and deterministic signing use (see the module documentation). -/
def stackKgSha2 : Nat := 136
def stackSSha2 : Nat := 136
def stackVSha2 : Nat := 100
def stackSdSha2 : Nat := 36 + stackSSha2

/-! ## Key generation -/

/-- The keys from the seeds, and `PK.seed` to every lane (as SHAKE's
`keyGen`). -/
def kgPro : List Instr :=
  [.mov .ebx (.mem kScr), .mov .esi (.mem kSeeds)] +++
    (List.range 3).flatMap (fun c => copyWords .ebx (Layout.oKeys + 32 * c) .esi (p.n * c) (p.n / 4)) +++
    seedLanes p

/-- After the hash value: the top layer's tree address (0), the lanes'
addresses and `xmssTree`'s arguments (as SHAKE's `keyGen`). -/
def kgTree : List Instr :=
  [.mov .eax (.imm 0), .store (var 0) .eax, .store (var 1) .eax,
    .mov .esi (.imm (BitVec.ofNat 32 (p.d - 1)))] +++ treeLanes p .esi +++
    scr .eax Layout.oSigTmp +++ [.mov .ecx (.imm 0x40000000)]

/-- `keygen` for `p`: SHAKE's, with the hash value after `PK.seed`'s block
computed after the keys. -/
def keyGenBody : Prog isa :=
  leaf (.seq (.block (kgPro p)) (.seq (Sha2.midState p f) (.seq (.block (kgTree p))
    (.seq (callWith [.ecx, .eax] f.xmssName (xmssCode p f.toFns))
      (.block (copyWords .ebx Layout.oPkRoot .ebx Layout.oMsg (p.n / 4) +++ writeKeys p))))))

/-! ## Signing -/

/-- The body of signing for `ctx_len < 256`: the keys and the lanes, the hash
value after `PK.seed`'s block, `R`, the digest, FORS and the hypertree. -/
def signBody : Prog isa :=
  .seq (.block (Shake.signPro p)) (.seq (Sha2.midState p f) (.seq (Sha2.hashR p f)
    (.seq (Sha2.hashD p f aSig) (Shake.signTail p f.toFns))))

/-- `sign` for `p`. -/
def signCode : Prog isa := Shake.signWith (signBody p f)

/-! ## Verification -/

/-- The names of the functions verification calls besides `Fns`'s, for the
parameter set named `set` and the variant whose suffix is `sfx`. -/
def vfnsOf (set sfx : String) : Verify.VFns where
  forsPkName := s!"vg_slhdsa_sha2_forspk_{set}{sfx}"
  xmssPkName := s!"vg_slhdsa_sha2_xmsspk_{set}{sfx}"

/-- The body of verification for `ctx_len < 256` and a signature of its
length: the keys and the lanes, the hash value after `PK.seed`'s block, the
digest of the signature's `R`, FORS's public key, the hypertree and the
comparison. -/
def verifyBody (g : Verify.VFns) : Prog isa :=
  .seq (.block (Verify.verifyPro p)) (.seq (Sha2.midState p f)
    (.seq (Sha2.hashD p f Verify.vSig) (Verify.verifyTail p f.toFns g)))

/-- `verify` for `p`. -/
def verifyCode (g : Verify.VFns) : Prog isa := Verify.verifyWith p (verifyBody p f g)

/-! ## As emitted -/

/-- `vg_slhdsa_sha2_*_keygen`, as emitted. -/
def keyGenSha2 : Prog isa := scrubAll 0 stackKgSha2 (keyGenBody p f)

/-- `vg_slhdsa_sha2_*_sign`, as emitted. -/
def signSha2 : Prog isa := scrubAll 32 stackSSha2 (signCode p f)

/-- `vg_slhdsa_sha2_*_verify`, as emitted. -/
def verifySha2 (g : Verify.VFns) : Prog isa := scrubAll 32 stackVSha2 (verifyCode p f g)

/-- `vg_slhdsa_sha2_{set}_sign_deterministic{sfx}`, as emitted: it calls
`vg_slhdsa_sha2_{set}_sign{sfx}`, as emitted. -/
def signDeterministicSha2 (set sfx : String) : Prog isa :=
  scrubAll 32 stackSdSha2 (Fn.signDetBody p s!"vg_slhdsa_sha2_{set}_sign{sfx}" (signSha2 p f))

end VG.Impl.SlhDsa.X86.FnSha2
