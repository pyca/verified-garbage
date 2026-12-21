module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.AArch64
public import VerifiedGarbage.Impl.Pbkdf2.Md.AnyKey.AArch64
public import VerifiedGarbage.Impl.P256.HCombW
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.AArch64.Comb
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.AArch64.Comb
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.AArch64.Comb
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.AArch64.Comb
public import VerifiedGarbage.Impl.Ecdsa.P192.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P224.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64.Cfg
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

/-! # Deterministic ECDSA (RFC 6979) on AArch64: the functions as emitted

`vg_ecdsa_<curve>_sign`: its code, which calls HMAC through its table and the
curve's `vg_ecdsa_<curve>_sign_k`, then its cleanup: the registers the code
may write cleared, and its stack zeroed (`scrubOfC`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Rfc6979.AArch64.Fn

open VG VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubOfC)
open VG.Impl.Pbkdf2.Md.AArch64 (Hash)
open VG.Impl.RsaOaep.AArch64.Mgf1.Table (Fns)

/-- For each of the HMAC functions the code calls through its table, that
function of each of the hash functions `hs`: what an indirect call may
reach. -/
def fnsOf (hs : List Hash) : Fns :=
  ⟨hs.map fun h => (h.hmacInitAnyN, h.hmacInitAny), hs.map fun h => (h.updN, h.updC),
    hs.map fun h => (h.hmacFinN, h.hmacFin)⟩

/-- The code's parameters on the curve `E`: whether its scalars are longer
than every digest (`big`, with the shift `sh`), at most `tries` candidates,
and the signature with a given `k` (`coreC`, named `coreN`). -/
def cfg (E : Impl.Ecdsa.AArch64.Cfg) (big : Bool) (sh tries : Nat) (coreN : String) (coreC : Prog isa)
    (hs : List Hash) : Cfg :=
  ⟨fnsOf hs, E.n, E.C.len, big, sh, E.C.n, tries, coreN, coreC⟩

/-- The code of `sign`, cleanup included, before its frame: a frame of 256
bytes and the 48 words it pushes. -/
def sign.body (E : Impl.Ecdsa.AArch64.Cfg) (big : Bool) (sh tries : Nat) (coreN : String)
    (coreC : Prog isa) (hs : List Hash) : Prog isa :=
  scrubOfC 640 32 (signCode (cfg E big sh tries coreN coreC hs))

/-- HMAC's `init_scratch` functions, which save no frame record yet: every function
that calls one has to call the same code. -/
def hmacInits : List String :=
  ["md5", "sha1", "sha224", "sha256", "sha384", "sha512", "sha512_224", "sha512_256"].flatMap fun h =>
    ["", "_sha2", "_sha512"].map fun v => s!"vg_hmac_{h}_init_scratch{v}"

/-- `vg_ecdsa_<curve>_sign` as emitted, with its frame record and those of
the functions it calls, `d` nested in one another. -/
def sign (E : Impl.Ecdsa.AArch64.Cfg) (big : Bool) (sh tries : Nat) (coreN : String)
    (coreC : Prog isa) (hs : List Hash) (d : Nat := 3) : Prog isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls d (sign.body E big sh tries coreN coreC hs) (skip := hmacInits))

/-- `vg_ecdsa_p256_sign`, with the tables of `hs`. -/
def p256 (hs : List Hash) : Prog isa :=
  sign Impl.P256.HCombW.combCfg false 0 8
    "vg_ecdsa_p256_sign_k" Impl.P256.HCombW.sign hs

/-- `vg_ecdsa_p384_sign`, with the tables of `hs`. The functions it calls
save no record, as Go's functions call them too. -/
def p384 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.p384 false 0 8
    "vg_ecdsa_p384_sign_k" Impl.Ecdsa.AArch64.signP384 hs

/-- `vg_ecdsa_p521_sign`, with the tables of `hs`. The functions it calls
save no record, as Go's functions call them too. -/
def p521 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.p521 true 7 8
    "vg_ecdsa_p521_sign_k" Impl.Ecdsa.AArch64.signP521 hs

/-- `vg_ecdsa_p224_sign`, with the tables of `hs`. -/
def p224 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.p224 false 0 8
    "vg_ecdsa_p224_sign_k" Impl.Ecdsa.AArch64.signP224 hs

/-- `vg_ecdsa_p192_sign`, with the tables of `hs`. -/
def p192 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.p192 false 0 8
    "vg_ecdsa_p192_sign_k" Impl.Ecdsa.AArch64.signP192 hs

/-- `vg_ecdsa_secp256k1_sign`, with the tables of `hs`. -/
def secp256k1 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.secp256k1 false 0 8
    "vg_ecdsa_secp256k1_sign_k" Impl.Ecdsa.AArch64.signSecp256k1 hs

/-- `vg_ecdsa_brainpoolp256r1_sign`, with the tables of `hs`. -/
def brainpoolp256r1 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.BrainpoolP256r1.combCfg false 0 128
    "vg_ecdsa_brainpoolp256r1_sign_k" Impl.Ecdsa.AArch64.BrainpoolP256r1.signComb hs

/-- `vg_ecdsa_brainpoolp320r1_sign`, with the tables of `hs`. -/
def brainpoolp320r1 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.BrainpoolP320r1.combCfg false 0 128
    "vg_ecdsa_brainpoolp320r1_sign_k" Impl.Ecdsa.AArch64.BrainpoolP320r1.signComb hs

/-- `vg_ecdsa_brainpoolp384r1_sign`, with the tables of `hs`. The functions it
calls save no record, as P-384's share one of them (`vg_inv6`). -/
def brainpoolp384r1 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.BrainpoolP384r1.combCfg false 0 128
    "vg_ecdsa_brainpoolp384r1_sign_k" Impl.Ecdsa.AArch64.BrainpoolP384r1.signComb hs

/-- `vg_ecdsa_brainpoolp512r1_sign`, with the tables of `hs`. -/
def brainpoolp512r1 (hs : List Hash) : Prog isa :=
  sign Impl.Ecdsa.AArch64.BrainpoolP512r1.combCfg false 0 128
    "vg_ecdsa_brainpoolp512r1_sign_k" Impl.Ecdsa.AArch64.BrainpoolP512r1.signComb hs

end VG.Impl.Ecdsa.Rfc6979.AArch64.Fn
