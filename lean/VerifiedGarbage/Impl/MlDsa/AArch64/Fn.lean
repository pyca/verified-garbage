module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedPrims
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Prepare
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Message
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.CachedVerify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentMask
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejThree
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.W1
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.KeygenPack
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ball
public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Neon.Ntt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.AArch64.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.RejNtt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.ExpandMask
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Frame.AArch64.Go
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Impl.CallWipe.AArch64
public import VerifiedGarbage.Impl.Zeroize.AArch64Wide
public import VerifiedGarbage.Spec.MlDsa.Contract

-- separate module: the functions as emitted name code of the modules above, which do not import one another

/-!
# ML-DSA on AArch64: the functions as emitted

Key generation, signing and verification of ML-DSA with the parameters `p`,
over the Keccak-f[1600] implementation `c` they call: each is its code, then
its cleanup (`scrubAll`), which clears every register the calling convention
does not preserve (`Clear.all`) and zeroes its stack, so that it returns
without secret residue; Go's functions (`.go`) have Go's frames (`goEntry`) instead. `module` is the name of the parameter set's module
(`mldsa44`), which names the functions; `key` is the form of the key (`KeyForm`):
its encoding, or a matrix key.

The functions that take a message (`signMessage`, `verifyMessage`) hash it
and call the function that takes its representative (`sign`, `verify`) as
emitted, cleanup included.

The signing functions call their code, then `vg_zeroize` on their whole
`scratch` (`wiped`), which then holds nothing secret.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubAll Clear)
open VG.Spec.MlDsa (Params)
open VG.Impl.Sha3.AArch64 (entryS viaSAt)
open VG.Impl.Frame.AArch64 (framed goEntry goBody)

/-- The primitives signing calls, over `c`. -/
def signPrims (c : Impl.Sha3.AArch64.Callee) : Impl.MlDsa.AArch64.Sign.Prims where
  suffix := c.suffix
  pairSuffix := c.pairSuffix
  ntt := Impl.MlDsa.AArch64.Arith.Neon.ntt
  rej3 := Impl.MlDsa.AArch64.Optimized.ResidentRej.rejNTT3 c.pairedSha3
  rejNTT := Impl.MlDsa.AArch64.Sample.rejNTTWith c
  expandMask := Impl.MlDsa.AArch64.Sample.expandMaskWith c
  pairedMask := c.pairedSha3
  expandMaskPair := Impl.MlDsa.AArch64.Optimized.ResidentMask.raw
  ball := Impl.MlDsa.AArch64.Optimized.Ball.codeWith c
  highPack := Impl.MlDsa.AArch64.Optimized.W1.highPack
  bitPack := Impl.MlDsa.AArch64.Optimized.KeygenPack.signed
  bitUnpack := Impl.MlDsa.AArch64.Pack.bitUnpack
  hintBitPack := Impl.MlDsa.AArch64.Pack.hintBitPack

/-- `c`, which uses `W` bytes of stack with its frame record, as emitted: with the record and its cleanup,
or, with Go's frames, as Go's functions. It returns `ret` bits. -/
def emitted (frames : Impl.Frame.AArch64.Frames) (W : Nat) (c : Prog isa) (ret : Nat := 32) : Prog isa := match frames with
  | .rust => scrubAll W ret Clear.all (framed c)
  | .go => goEntry ret Clear.all c

/-- The functions key preparation calls by their addresses in its frame (`viaSAt`): the sampler of three
of the matrix's entries and, if entries are left after the groups of three, their sampler. -/
def prepareAddrs (c : Impl.Sha3.AArch64.Callee) (p : Params) : List String :=
  ("vg_mldsa_rej_ntt_poly3" ++ c.pairSuffix) ::
    if p.k * p.ℓ % 3 = 0 then [] else ["vg_mldsa_rej_ntt_poly" ++ c.suffix]

/-- `vg_<module>_prepare_verifying_key_matrix` or `vg_<module>_prepare_signing_key_matrix`: its code is the
same for every implementation of the permutation. -/
def prepare (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (kind : KeyKind)
    (frames : Impl.Frame.AArch64.Frames := .rust) : Prog isa :=
  emitted frames 144 (ret := 0) (entryS (prepareAddrs c p) []
    (match kind with
      | .verifying => s!"vg_{module}_prepare_verifying_key_matrix_core"
      | .signing => s!"vg_{module}_prepare_signing_key_matrix_core")
    (viaSAt (prepareAddrs c p) 0 (framed (PreparedKey.prepare (KeyGen.primsWith c) p kind))))

/-- `emitted` in the code of a function that calls it, before that is given Go's frames (`goEntry`): with
two frame records if it keeps `data` on the stack. -/
def callee (frames : Impl.Frame.AArch64.Frames) (W : Nat) (c : Prog isa) (data : Bool) : Prog isa := match frames with
  | .rust => emitted .rust W c
  | .go => if data then framed (framed (goBody 32 Clear.all c)) else framed (goBody 32 Clear.all c)

/-- The code of the function on `μ` that the signing functions call (`signName`), `c`: with Rust's frames
in a frame record alone, since the functions that call it clear what it leaves (it is called, never
exported); with Go's, as `callee`. -/
def body (frames : Impl.Frame.AArch64.Frames) (c : Prog isa) : Prog isa := match frames with
  | .rust => framed c
  | .go => callee .go 144 c false

/-- The functions key generation calls by their addresses in its frame
(`viaSAt`): the streams of three of the secrets, the sampler of three of the
matrix's entries, the sponge's functions, and the sampler of two entries
beside the public key's hash. -/
def keyGenAddrs (c : Impl.Sha3.AArch64.Callee) : List String :=
  [Optimized.MaskThree.name c.pairedSha3, "vg_mldsa_rej_ntt_poly3" ++ c.pairSuffix,
    "vg_keccak_absorb_scratch" ++ c.suffix, "vg_keccak_pad_scratch" ++ c.suffix,
    "vg_keccak_squeeze_scratch" ++ c.suffix, "vg_mldsa_rej_ntt_poly2_absorb" ++ c.pairSuffix]

/-- `vg_mldsa<n>_keygen`: its code is the same for every implementation of the
permutation. -/
def keyGen (c : Impl.Sha3.AArch64.Callee) (p : Params) (frames : Impl.Frame.AArch64.Frames := .rust) : Prog isa :=
  emitted frames 176 (entryS (keyGenAddrs c) [] s!"vg_mldsa{10 * p.k + p.ℓ}_keygen_core"
    (viaSAt (keyGenAddrs c) 0 (framed (KeyGen.Optimized.keyGenWith c p))))

/-- A call of the code `body`, as the function `name`, then of `vg_zeroize` on the first `n` bytes of the buffer
whose address is in `r` (`callWipe`). -/
def wiped (r : Reg) (n : Nat) (name : String) (body : Prog isa) : Prog isa :=
  Impl.CallWipe.AArch64.callWipe r n name body "vg_zeroize" Impl.Zeroize.AArch64.zeroizeWide

/-- The name of the code of a signing function that `wiped` calls: `base` for an encoded key. -/
def bodyName (c : Impl.Sha3.AArch64.Callee) (base : String) (key : KeyForm) : String :=
  (match key with
    | .encoded => base
    | .matrix => base ++ "_prepared_matrix") ++ "_body" ++ c.fnSuffix

/-- The bytes of `scratch` that signing a representative takes. -/
def signScratch (p : Params) (key : KeyForm) : Nat :=
  match key with
  | .encoded => 8 * Spec.MlDsa.scratchWords p
  | .matrix => 8 * Spec.MlDsa.matrixScratchWords p

/-- The bytes of `scratch` that signing a message takes. -/
def messageScratch (p : Params) (key : KeyForm) : Nat :=
  match key with
  | .encoded => 8 * Spec.MlDsa.messageScratchWords p
  | .matrix => 8 * Spec.MlDsa.matrixMessageScratchWords p

/-- `sign`, but for its frame record and cleanup. -/
def signEntry (frames : Impl.Frame.AArch64.Frames) (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) : Prog isa :=
  PreparedKey.Sign.entry (s!"vg_{module}_sign_with_cache" ++ c.fnSuffix)
    (PreparedKey.Sign.withCache frames c (signPrims c) p) p key

/-- The name of the function on `μ` that `vg_<module>_sign` and `vg_<module>_sign_message` call. -/
def signName (c : Impl.Sha3.AArch64.Callee) (module : String) (key : KeyForm) : String :=
  bodyName c s!"vg_{module}_sign" key

/-- `vg_<module>_sign`, or `vg_<module>_sign_prepared_matrix`: signing a message
representative, with an encoded or a matrix key. It calls the function on `μ` that
`vg_<module>_sign_message` calls too, then wipes `scratch`. -/
def sign (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) (frames : Impl.Frame.AArch64.Frames := .rust) : Prog isa :=
  emitted frames 192 (wiped .x4 (signScratch p key) (signName c module key)
    (body frames (signEntry frames c p module key)))

/-- The functions the message wrappers call by their addresses in their frame
(`viaSAt`): the sponge's, and the function on `μ`, `f`. -/
def messageAddrs (c : Impl.Sha3.AArch64.Callee) (f : String) : List String :=
  ["vg_keccak_absorb_scratch" ++ c.suffix, "vg_keccak_pad_scratch" ++ c.suffix,
    "vg_keccak_squeeze_scratch" ++ c.suffix, f]

/-- The name of the function on `μ` that `vg_<module>_verify_message_cached` calls. -/
def verifyName (c : Impl.Sha3.AArch64.Callee) (module : String) (key : KeyForm) : String :=
  (match key with
    | .encoded => s!"vg_{module}_verify"
    | .matrix => s!"vg_{module}_verify_prepared_matrix") ++ c.fnSuffix

/-- `signMessage`, but for its frame record and cleanup. -/
def signMessageEntry (frames : Impl.Frame.AArch64.Frames) (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) : Prog isa :=
  let S := messageAddrs c (signName c module key)
  entryS S [] s!"vg_{module}_sign_message_core"
    (viaSAt S 0 (framed (Message.signMessage c (signName c module key)
      (body frames (signEntry frames c p module key)))))

/-- `vg_<module>_sign_message`, or `vg_<module>_sign_message_prepared_matrix`:
their code is the same for every implementation of the permutation, and for
matrix keys. -/
def signMessage (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) (frames : Impl.Frame.AArch64.Frames := .rust) :
    Prog isa :=
  emitted frames 272 (wiped .x7 (messageScratch p key) (bodyName c s!"vg_{module}_sign_message" key)
    (Impl.Frame.AArch64.framedData frames (signMessageEntry frames c p module key)))

/-- The function that samples the entries of `Â` left after those sampled three at a time, if any. -/
def lastAddrs (c : Impl.Sha3.AArch64.Callee) (p : Params) : List String :=
  if p.k * p.ℓ % 3 = 0 then [] else if PreparedKey.Verify.Beside p then ["vg_mldsa_rej_ntt_poly2_absorb" ++ c.pairSuffix]
  else ["vg_mldsa_rej_ntt_poly" ++ c.suffix]

/-- The functions verification calls by their addresses
(`viaSAt`), where `sp + 8 * i` holds the `i`th: in the places key generation's are (`keyGenAddrs`), but the first. -/
def verifyAddrs (c : Impl.Sha3.AArch64.Callee) (p : Params) : List String :=
  ["vg_mldsa_sample_in_ball" ++ c.suffix, "vg_mldsa_rej_ntt_poly3" ++ c.pairSuffix,
    "vg_keccak_absorb_scratch" ++ c.suffix, "vg_keccak_pad_scratch" ++ c.suffix,
    "vg_keccak_squeeze_scratch" ++ c.suffix] ++
    lastAddrs c p

/-- `verify`, but for its frame record and cleanup. -/
def verifyEntry (frames : Impl.Frame.AArch64.Frames) (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) : Prog isa :=
  entryS (verifyAddrs c p) []
    (match key with
    | .encoded => s!"vg_{module}_verify_core"
    | .matrix => s!"vg_{module}_verify_prepared_matrix_core")
    (viaSAt (verifyAddrs c p) 0 (framed (PreparedKey.Verify.entry s!"vg_{module}_verify_with_cache"
      (PreparedKey.Verify.withCache frames c (KeyGen.primsWith c) p) p key)))

/-- `vg_<module>_verify`, or `vg_<module>_verify_prepared_matrix`: verifying a
signature of a message representative, with an encoded or a matrix
key. The functions it calls, `vg_<module>_verify_core` (or
`_verify_prepared_matrix_core`) and the verification itself,
`vg_<module>_verify_with_cache`, are the same code for every implementation
of the permutation. -/
def verify (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) (frames : Impl.Frame.AArch64.Frames := .rust) : Prog isa :=
  emitted frames 224 (verifyEntry frames c p module key)

/-- The functions `verifyMessage` calls by their addresses: `messageAddrs`,
then those of `verifyAddrs` that are not among them, which the function it
calls (`verify`) calls by theirs, so that its contract has their addresses
public. -/
def verifyMessageAddrs (c : Impl.Sha3.AArch64.Callee) (f : String) (p : Params) : List String :=
  messageAddrs c f ++ ["vg_mldsa_sample_in_ball" ++ c.suffix, "vg_mldsa_rej_ntt_poly3" ++ c.pairSuffix] ++
    lastAddrs c p

/-- The stack `verifyMessage` uses: `verify`'s, below a frame that holds
`verifyMessageAddrs`, and its two frame records. -/
def verifyMessageStack (p : Params) : Nat :=
  256 + if p.k * p.ℓ % 3 = 0 then 64 else 80

/-- `verifyMessage`, but for its frame record and cleanup. -/
def verifyMessageEntry (frames : Impl.Frame.AArch64.Frames) (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) :
    Prog isa :=
  let S := verifyMessageAddrs c (verifyName c module key) p
  entryS S [] s!"vg_{module}_verify_message_core"
    (viaSAt S 0 (framed (Optimized.verifyMessageCached c (verifyName c module key)
      (callee frames 224 (verifyEntry frames c p module key) true))))

/-- `vg_<module>_verify_message_cached`, or
`vg_<module>_verify_message_prepared_matrix`: as `signMessage`. -/
def verifyMessage (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) (frames : Impl.Frame.AArch64.Frames := .rust) :
    Prog isa :=
  emitted frames (verifyMessageStack p) (verifyMessageEntry frames c p module key)

end VG.Impl.MlDsa.AArch64.Fn
