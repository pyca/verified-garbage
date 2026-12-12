module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedPrims
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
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
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS

-- separate module: the functions as emitted name code of the modules above, which do not import one another

/-!
# ML-DSA on AArch64: the functions as emitted

Key generation, signing and verification of ML-DSA with the parameters `p`,
over the Keccak-f[1600] implementation `c` they call: each is its code, then
its cleanup (`scrubAllC`), which clears every register the calling convention
does not preserve (`Clear.all`) and zeroes its stack, so that it returns
without secret residue. `module` is the name of the parameter set's module
(`mldsa44`), which names the functions; `prepared` is whether the key is a
prepared one.

The functions that take a message (`signMessage`, `verifyMessage`) hash it
and call the function that takes its representative (`sign`, `verify`) as
emitted, cleanup included.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubAllC Clear)
open VG.Spec.MlDsa (Params)
open VG.Impl.Sha3.AArch64 (entryS)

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

/-- The functions key generation calls by their addresses in its frame
(`callAs`): the streams of three of the secrets, the sampler of three of the
matrix's entries, the sponge's functions, and, if entries are left after the
groups of three, their sampler. -/
def keyGenAddrs (c : Impl.Sha3.AArch64.Callee) (p : Params) : List String :=
  [Optimized.MaskThree.name c.pairedSha3, "vg_mldsa_rej_ntt_poly3" ++ c.pairSuffix,
    "vg_keccak_absorb_scratch" ++ c.suffix, "vg_keccak_pad_scratch" ++ c.suffix,
    "vg_keccak_squeeze_scratch" ++ c.suffix] ++
    if p.k * p.ℓ % 3 = 0 then [] else ["vg_mldsa_rej_ntt_poly" ++ c.suffix]

/-- `vg_mldsa<n>_keygen`: its code is the same for every implementation of the
permutation. -/
def keyGen (c : Impl.Sha3.AArch64.Callee) (p : Params) : Prog isa :=
  scrubAllC 112 32 Clear.all
    (entryS (keyGenAddrs c p) [] s!"vg_mldsa{10 * p.k + p.ℓ}_keygen_core"
      (KeyGen.Optimized.keyGenWith c p (via := true)))

/-- `vg_<module>_sign`, or `vg_<module>_sign_prepared`: signing a message
representative, with the key's bytes or a prepared key. -/
def sign (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (prepared : Bool) : Prog isa :=
  scrubAllC 96 32 Clear.all
    (PreparedKey.Sign.entry (s!"vg_{module}_sign_with_cache" ++ c.fnSuffix)
      (PreparedKey.Sign.withCache c (signPrims c) p) p prepared)

/-- The functions the message wrappers call by their addresses in their frame
(`callAs`): the sponge's, and the function on `μ`, `f`. -/
def messageAddrs (c : Impl.Sha3.AArch64.Callee) (f : String) : List String :=
  ["vg_keccak_absorb_scratch" ++ c.suffix, "vg_keccak_pad_scratch" ++ c.suffix,
    "vg_keccak_squeeze_scratch" ++ c.suffix, f]

/-- The name of the function on `μ` that `vg_<module>_sign_message` calls. -/
def signName (c : Impl.Sha3.AArch64.Callee) (module : String) (prepared : Bool) : String :=
  (if prepared then s!"vg_{module}_sign_prepared" else s!"vg_{module}_sign") ++ c.fnSuffix

/-- The name of the function on `μ` that `vg_<module>_verify_message_cached` calls. -/
def verifyName (c : Impl.Sha3.AArch64.Callee) (module : String) (prepared : Bool) : String :=
  (if prepared then s!"vg_{module}_verify_prepared" else s!"vg_{module}_verify") ++ c.fnSuffix

/-- `vg_<module>_sign_message`, or `vg_<module>_sign_message_prepared`:
their code is the same for every implementation of the permutation, and for
prepared keys. -/
def signMessage (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (prepared : Bool) : Prog isa :=
  scrubAllC 144 32 Clear.all
    (entryS (messageAddrs c (signName c module prepared)) [] s!"vg_{module}_sign_message_core"
      (Message.signMessage c (signName c module prepared) (sign c p module prepared) p (via := true)))

/-- The functions verification calls by their addresses
(`PreparedKey.Verify.withCacheS`), where `sp + 8 * i` holds the `i`th: in
the places key generation's are (`keyGenAddrs`), but the first. -/
def verifyAddrs (c : Impl.Sha3.AArch64.Callee) (p : Params) : List String :=
  ["vg_mldsa_sample_in_ball" ++ c.suffix, "vg_mldsa_rej_ntt_poly3" ++ c.pairSuffix,
    "vg_keccak_absorb_scratch" ++ c.suffix, "vg_keccak_pad_scratch" ++ c.suffix,
    "vg_keccak_squeeze_scratch" ++ c.suffix] ++
    if p.k * p.ℓ % 3 = 0 then [] else ["vg_mldsa_rej_ntt_poly" ++ c.suffix]

/-- `vg_<module>_verify`, or `vg_<module>_verify_prepared`: verifying a
signature of a message representative, with the key's bytes or a prepared
key. The functions it calls, `vg_<module>_verify_core` (or
`_verify_prepared_core`) and the verification itself,
`vg_<module>_verify_with_cache`, are the same code for every implementation
of the permutation. -/
def verify (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (prepared : Bool) : Prog isa :=
  scrubAllC 160 32 Clear.all
    (entryS (verifyAddrs c p) []
      (if prepared then s!"vg_{module}_verify_prepared_core" else s!"vg_{module}_verify_core")
      (PreparedKey.Verify.entry s!"vg_{module}_verify_with_cache"
        (PreparedKey.Verify.withCacheS c (KeyGen.primsWith c) p) p prepared))

/-- The functions `verifyMessage` calls by their addresses: `messageAddrs`,
then those of `verifyAddrs` that are not among them, which the function it
calls (`verify`) calls by theirs, so that its contract has their addresses
public. -/
def verifyMessageAddrs (c : Impl.Sha3.AArch64.Callee) (f : String) (p : Params) : List String :=
  messageAddrs c f ++ ["vg_mldsa_sample_in_ball" ++ c.suffix, "vg_mldsa_rej_ntt_poly3" ++ c.pairSuffix] ++
    if p.k * p.ℓ % 3 = 0 then [] else ["vg_mldsa_rej_ntt_poly" ++ c.suffix]

/-- The stack `verifyMessage` uses: `verify`'s 128 bytes, below a frame that
holds `verifyMessageAddrs`. -/
def verifyMessageStack (p : Params) : Nat :=
  if p.k * p.ℓ % 3 = 0 then 224 else 240

/-- `vg_<module>_verify_message_cached`, or
`vg_<module>_verify_message_prepared`: as `signMessage`. -/
def verifyMessage (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (prepared : Bool) :
    Prog isa :=
  scrubAllC (verifyMessageStack p) 32 Clear.all
    (entryS (verifyMessageAddrs c (verifyName c module prepared) p) [] s!"vg_{module}_verify_message_core"
      (Optimized.verifyMessageCached c (verifyName c module prepared) (verify c p module prepared) p (via := true)))

end VG.Impl.MlDsa.AArch64.Fn
