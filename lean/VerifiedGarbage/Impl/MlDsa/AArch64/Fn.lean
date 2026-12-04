module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedPrims
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Message
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.CachedVerify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentMask
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejSelected
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.HighPack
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
  rej4 := Impl.MlDsa.AArch64.Optimized.ResidentRej.selected c.pairedSha3
  rejNTT := Impl.MlDsa.AArch64.Sample.rejNTTWith c
  expandMask := Impl.MlDsa.AArch64.Sample.expandMaskWith c
  pairedMask := c.pairedSha3
  expandMaskPair := Impl.MlDsa.AArch64.Optimized.ResidentMask.raw
  ball := Impl.MlDsa.AArch64.Optimized.Ball.codeWith c
  highPack := Impl.MlDsa.AArch64.Optimized.HighPack.code
  bitPack := Impl.MlDsa.AArch64.Optimized.KeygenPack.signed
  bitUnpack := Impl.MlDsa.AArch64.Pack.bitUnpack
  hintBitPack := Impl.MlDsa.AArch64.Pack.hintBitPack

/-- The functions key generation calls by their addresses in its frame
(`callAs`): the two-state permutation, which the samplers of the secrets
share, and those of which each implementation of the permutation has its own. -/
def keyGenAddrs (c : Impl.Sha3.AArch64.Callee) (p : Params) : List String :=
  [Impl.Sha3.AArch64.Neon.X2.name c.pairedSha3, "vg_mldsa_rej_ntt_poly4" ++ c.pairSuffix] ++
    if KeyGen.Optimized.twoLeft p then
      [if c.pairedSha3 then "vg_mldsa_rej_ntt_poly2_sha3" else "vg_mldsa_rej_ntt_poly" ++ c.suffix]
    else
      ["vg_keccak_absorb_scratch" ++ c.suffix, "vg_keccak_pad_scratch" ++ c.suffix,
        "vg_keccak_squeeze_scratch" ++ c.suffix]

/-- The stack `vg_mldsa<n>_keygen` uses: its code's 16 bytes and its frame. -/
def keyGenStack (p : Params) : Nat := if KeyGen.Optimized.twoLeft p then 64 else 80

/-- `vg_mldsa<n>_keygen`: its code is the same for every implementation of the
permutation (of ML-DSA-65's, for each kind of paired sampler). -/
def keyGen (c : Impl.Sha3.AArch64.Callee) (p : Params) : Prog isa :=
  scrubAllC (keyGenStack p) 32 Clear.all
    (entryS (keyGenAddrs c p) [] (s!"vg_mldsa{10 * p.k + p.ℓ}_keygen_core" ++ if KeyGen.Optimized.twoLeft p then c.fnSuffix else "")
      (KeyGen.Optimized.keyGenWith c p (via := true)))

/-- `vg_<module>_sign`, or `vg_<module>_sign_prepared`: signing a message
representative, with the key's bytes or a prepared key. -/
def sign (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (prepared : Bool) : Prog isa :=
  scrubAllC 64 32 Clear.all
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
  scrubAllC 112 32 Clear.all
    (entryS (messageAddrs c (signName c module prepared)) [] s!"vg_{module}_sign_message_core"
      (Message.signMessage c (signName c module prepared) (sign c p module prepared) p (via := true)))

/-- `vg_<module>_verify`, or `vg_<module>_verify_prepared`: verifying a
signature of a message representative, with the key's bytes or a prepared
key. -/
def verify (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (prepared : Bool) : Prog isa :=
  scrubAllC 64 32 Clear.all
    (PreparedKey.Verify.entry (s!"vg_{module}_verify_with_cache" ++ c.fnSuffix)
      (PreparedKey.Verify.withCache c (KeyGen.primsWith c) p) p prepared)

/-- `vg_<module>_verify_message_cached`, or
`vg_<module>_verify_message_prepared`: as `signMessage`. -/
def verifyMessage (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (prepared : Bool) :
    Prog isa :=
  scrubAllC 112 32 Clear.all
    (entryS (messageAddrs c (verifyName c module prepared)) [] s!"vg_{module}_verify_message_core"
      (Optimized.verifyMessageCached c (verifyName c module prepared) (verify c p module prepared) p (via := true)))

end VG.Impl.MlDsa.AArch64.Fn
