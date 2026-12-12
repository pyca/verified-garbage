import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Impl.Ecdsa.AArch64.CombZ
import VerifiedGarbage.Impl.P256.HComb7Table
import VerifiedGarbage.Impl.Weierstrass.AArch64.Forward
import VerifiedGarbage.Artifacts.Aes.AArch64
import VerifiedGarbage.Artifacts.AesCbc.AArch64
import VerifiedGarbage.Artifacts.AesCcm.AArch64
import VerifiedGarbage.Artifacts.AesCfb.AArch64
import VerifiedGarbage.Artifacts.AesCfb8.AArch64
import VerifiedGarbage.Artifacts.AesCtr.AArch64
import VerifiedGarbage.Artifacts.AesEcb.AArch64
import VerifiedGarbage.Artifacts.AesGcm.AArch64
import VerifiedGarbage.Artifacts.AesGcmSiv.AArch64
import VerifiedGarbage.Artifacts.AesOcb.AArch64
import VerifiedGarbage.Artifacts.AesOfb.AArch64
import VerifiedGarbage.Artifacts.AesSiv.AArch64
import VerifiedGarbage.Artifacts.AesXts.AArch64
import VerifiedGarbage.Artifacts.Argon2.AArch64
import VerifiedGarbage.Artifacts.Blake2b.AArch64
import VerifiedGarbage.Artifacts.Blake2s.AArch64
import VerifiedGarbage.Artifacts.Blowfish.AArch64
import VerifiedGarbage.Artifacts.BlowfishCbc.AArch64
import VerifiedGarbage.Artifacts.BlowfishCfb.AArch64
import VerifiedGarbage.Artifacts.BlowfishOfb.AArch64
import VerifiedGarbage.Artifacts.Camellia.AArch64
import VerifiedGarbage.Artifacts.CamelliaCbc.AArch64
import VerifiedGarbage.Artifacts.CamelliaCfb.AArch64
import VerifiedGarbage.Artifacts.CamelliaCtr.AArch64
import VerifiedGarbage.Artifacts.CamelliaOfb.AArch64
import VerifiedGarbage.Artifacts.Cast5.AArch64
import VerifiedGarbage.Artifacts.Cast5Cbc.AArch64
import VerifiedGarbage.Artifacts.Cast5Cfb.AArch64
import VerifiedGarbage.Artifacts.Cast5Ofb.AArch64
import VerifiedGarbage.Artifacts.ChaCha20.AArch64
import VerifiedGarbage.Artifacts.ChaCha20Poly1305.AArch64
import VerifiedGarbage.Artifacts.CmacAes.AArch64
import VerifiedGarbage.Artifacts.CmacTripleDes.AArch64
import VerifiedGarbage.Artifacts.Ct.AArch64
import VerifiedGarbage.Artifacts.Dit.AArch64
import VerifiedGarbage.Artifacts.Dsa.AArch64
import VerifiedGarbage.Artifacts.EcBrainpoolP224r1.AArch64
import VerifiedGarbage.Artifacts.EcBrainpoolP256r1.AArch64
import VerifiedGarbage.Artifacts.EcBrainpoolP320r1.AArch64
import VerifiedGarbage.Artifacts.EcBrainpoolP384r1.AArch64
import VerifiedGarbage.Artifacts.EcBrainpoolP512r1.AArch64
import VerifiedGarbage.Artifacts.EcP192.AArch64
import VerifiedGarbage.Artifacts.EcP224.AArch64
import VerifiedGarbage.Artifacts.EcP256.AArch64
import VerifiedGarbage.Artifacts.EcP384.AArch64
import VerifiedGarbage.Artifacts.EcP521.AArch64
import VerifiedGarbage.Artifacts.EcSecp256k1.AArch64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP224r1.AArch64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP256r1.AArch64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP320r1.AArch64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP384r1.AArch64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP512r1.AArch64
import VerifiedGarbage.Artifacts.EcdhP192.AArch64
import VerifiedGarbage.Artifacts.EcdhP224.AArch64
import VerifiedGarbage.Artifacts.EcdhP256.AArch64
import VerifiedGarbage.Artifacts.EcdhP384.AArch64
import VerifiedGarbage.Artifacts.EcdhP521.AArch64
import VerifiedGarbage.Artifacts.EcdhSecp256k1.AArch64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP224r1.AArch64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP256r1.AArch64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP320r1.AArch64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP384r1.AArch64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP512r1.AArch64
import VerifiedGarbage.Artifacts.EcdsaP192.AArch64
import VerifiedGarbage.Artifacts.EcdsaP224.AArch64
import VerifiedGarbage.Artifacts.EcdsaP256.AArch64
import VerifiedGarbage.Artifacts.EcdsaP384.AArch64
import VerifiedGarbage.Artifacts.EcdsaP521.AArch64
import VerifiedGarbage.Artifacts.EcdsaSecp256k1.AArch64
import VerifiedGarbage.Artifacts.Ed25519.AArch64
import VerifiedGarbage.Artifacts.Ed448.AArch64
import VerifiedGarbage.Artifacts.Ffdh.AArch64
import VerifiedGarbage.Artifacts.Hkdf.AArch64
import VerifiedGarbage.Artifacts.HmacMd5.AArch64
import VerifiedGarbage.Artifacts.HmacSha1.AArch64
import VerifiedGarbage.Artifacts.HmacSha224.AArch64
import VerifiedGarbage.Artifacts.HmacSha256.AArch64
import VerifiedGarbage.Artifacts.HmacSha384.AArch64
import VerifiedGarbage.Artifacts.HmacSha512.AArch64
import VerifiedGarbage.Artifacts.HmacSha512_224.AArch64
import VerifiedGarbage.Artifacts.HmacSha512_256.AArch64
import VerifiedGarbage.Artifacts.Idea.AArch64
import VerifiedGarbage.Artifacts.IdeaCbc.AArch64
import VerifiedGarbage.Artifacts.IdeaCfb.AArch64
import VerifiedGarbage.Artifacts.IdeaOfb.AArch64
import VerifiedGarbage.Artifacts.Md5.AArch64
import VerifiedGarbage.Artifacts.MlDsa.AArch64
import VerifiedGarbage.Artifacts.MlKem.AArch64
import VerifiedGarbage.Artifacts.Pbkdf2Md5.AArch64
import VerifiedGarbage.Artifacts.Pbkdf2Sha1.AArch64
import VerifiedGarbage.Artifacts.Pbkdf2Sha224.AArch64
import VerifiedGarbage.Artifacts.Pbkdf2Sha256.AArch64
import VerifiedGarbage.Artifacts.Pbkdf2Sha384.AArch64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512.AArch64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512_224.AArch64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512_256.AArch64
import VerifiedGarbage.Artifacts.Poly1305.AArch64
import VerifiedGarbage.Artifacts.Rc2.AArch64
import VerifiedGarbage.Artifacts.Rc4.AArch64
import VerifiedGarbage.Artifacts.Rsa.AArch64
import VerifiedGarbage.Artifacts.RsaKeyGen.AArch64
import VerifiedGarbage.Artifacts.RsaOaep.AArch64
import VerifiedGarbage.Artifacts.RsaPkcs1Enc.AArch64
import VerifiedGarbage.Artifacts.RsaPkcs1Sig.AArch64
import VerifiedGarbage.Artifacts.RsaPss.AArch64
import VerifiedGarbage.Artifacts.Scrypt.AArch64
import VerifiedGarbage.Artifacts.Seed.AArch64
import VerifiedGarbage.Artifacts.SeedCbc.AArch64
import VerifiedGarbage.Artifacts.SeedCfb.AArch64
import VerifiedGarbage.Artifacts.SeedOfb.AArch64
import VerifiedGarbage.Artifacts.Sha1.AArch64
import VerifiedGarbage.Artifacts.Sha256.AArch64
import VerifiedGarbage.Artifacts.Sha3.AArch64
import VerifiedGarbage.Artifacts.Sha512.AArch64
import VerifiedGarbage.Artifacts.Sm3.AArch64
import VerifiedGarbage.Artifacts.Sm4.AArch64
import VerifiedGarbage.Artifacts.Sm4Cbc.AArch64
import VerifiedGarbage.Artifacts.Sm4Cfb.AArch64
import VerifiedGarbage.Artifacts.Sm4Ctr.AArch64
import VerifiedGarbage.Artifacts.Sm4Gcm.AArch64
import VerifiedGarbage.Artifacts.Sm4Ofb.AArch64
import VerifiedGarbage.Artifacts.TripleDes.AArch64
import VerifiedGarbage.Artifacts.TripleDesCbc.AArch64
import VerifiedGarbage.Artifacts.TripleDesCfb.AArch64
import VerifiedGarbage.Artifacts.TripleDesCfb8.AArch64
import VerifiedGarbage.Artifacts.TripleDesOfb.AArch64
import VerifiedGarbage.Artifacts.X25519.AArch64
import VerifiedGarbage.Artifacts.X448.AArch64
import VerifiedGarbage.Artifacts.Zeroize.AArch64

/-! Bench-only prototype emitter: every AArch64 artifact, with `vg_p256_comb`'s body replaced
by the XYZZ comb of 18×7+2 over `hcomb7` (no `[2731]G` fix). Unverified; never merged. -/

namespace VG.BenchEmit
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def p256z : Cfg := { p256 with tbl := VG.Impl.P256.hcomb7, start := (0, 0) }

/-- Field programs as one forwarded block, as the Booth comb's `CombArithmetic`. -/
def fwd (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa := .block (Forward.optimize (fprog M ops))

section
variable (K : TCombCfg)
def stepF (s i : Nat) : Prog isa :=
  .seq (.block (decCounter :: K.hdigit s i)) <| .seq K.selectL <| .seq (.block (K.hnegY s i))
    (fwd K.M (maddZIP K.S K.A K.E K.zzz))
def fullF (s i : Nat) : Prog isa :=
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 (K.J / s)) 0]) (.loop (stepF K s i) (.nonzero .x .x19))
def roundsF (s t : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (fwd K.M (dblZAIP K.S K.A K.zzz)) <| .seq (K.topEntry s t i) <|
      .seq (fwd K.M (maddZIP K.S K.A K.E K.zzz)) <| .seq (fullF K s i) (roundsF s t i)
def combF (s t : Nat) : Prog isa :=
  .seq (K.topEntry s t (s - 1)) <|
  .seq (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.zzz K.E.z)) <|
  .seq (fullF K s (s - 1)) <|
  .seq (roundsF K s t (s - 1)) <|
  .seq (fwd K.M (ztohIP K.A K.zzz)) (.block K.outFix)
end

def cfg7 (c : Cfg) (nf : Nat) : TCombCfg :=
  { Impl.Ecdsa.Verify.AArch64.GeneralSum.combCfg c with w := 7, J := 2 * nf, kbytes := 14 * nf }

/-- Generic field programs (the first prototype's), seven teeth. -/
def combZ7 (c : Cfg) (nf t : Nat) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n (c.sl K) (c.sl T0) ((2 ^ (2 * (nf * 7 + t)) - 1 - c.C.n) / 2))) <|
  .seq (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) <|
  TCombCfg.combHJT (cfg7 c nf) 2 t

def newBody : Prog isa := Impl.Ecdsa.AArch64.combFn (.lane .v29) (combZ7 p256z 18 2)

def subst : Prog isa → Prog isa
  | .call f b => if f == "vg_p256_comb" then .call f newBody else .call f (subst b)
  | .seq a b => .seq (subst a) (subst b)
  | .loop b c => .loop (subst b) c
  | .ite c a b => .ite c (subst a) (subst b)
  | .frame u b o => .frame u (subst b) o
  | p => p

def hasComb : Prog isa → Bool
  | .call f b => f == "vg_p256_comb" || hasComb b
  | .seq a b => hasComb a || hasComb b
  | .loop b _ => hasComb b
  | .ite _ a b => hasComb a || hasComb b
  | .frame _ b _ => hasComb b
  | _ => false

def newConsts (cs : List (String × List (BitVec 64))) : List (String × List (BitVec 64)) :=
  cs.map fun (n, ws) => if n == "VG_P256_COMB" then (n, p256z.combWords) else (n, ws)

def patch (a : Artifact AArch64.target) : Artifact AArch64.target :=
  if hasComb a.code then
    { a with
      code := subst a.code
      consts := newConsts a.consts
      verified := sorry
      ofSig := sorry
      ofApi := sorry
      spSafe := sorry
      writtenOk := sorry
      modeOk := sorry
      publicOutOk := sorry }
  else a

def patchList (l : List (Artifact AArch64.target)) : List (Artifact AArch64.target) := l.map patch

def all : List TargetArtifacts := [
  TargetArtifacts.of _root_.VG.AArch64.target _root_.VG.AArch64.emitter [
    ("VerifiedGarbage.Artifacts.Aes.AArch64", patchList VG.Artifacts.Aes.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCbc.AArch64", patchList VG.Artifacts.AesCbc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCcm.AArch64", patchList VG.Artifacts.AesCcm.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCfb.AArch64", patchList VG.Artifacts.AesCfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCfb8.AArch64", patchList VG.Artifacts.AesCfb8.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCtr.AArch64", patchList VG.Artifacts.AesCtr.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesEcb.AArch64", patchList VG.Artifacts.AesEcb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesGcm.AArch64", patchList VG.Artifacts.AesGcm.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesGcmSiv.AArch64", patchList VG.Artifacts.AesGcmSiv.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesOcb.AArch64", patchList VG.Artifacts.AesOcb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesOfb.AArch64", patchList VG.Artifacts.AesOfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesSiv.AArch64", patchList VG.Artifacts.AesSiv.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.AesXts.AArch64", patchList VG.Artifacts.AesXts.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Argon2.AArch64", patchList VG.Artifacts.Argon2.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Blake2b.AArch64", patchList VG.Artifacts.Blake2b.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Blake2s.AArch64", patchList VG.Artifacts.Blake2s.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Blowfish.AArch64", patchList VG.Artifacts.Blowfish.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishCbc.AArch64", patchList VG.Artifacts.BlowfishCbc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishCfb.AArch64", patchList VG.Artifacts.BlowfishCfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishOfb.AArch64", patchList VG.Artifacts.BlowfishOfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Camellia.AArch64", patchList VG.Artifacts.Camellia.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCbc.AArch64", patchList VG.Artifacts.CamelliaCbc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCfb.AArch64", patchList VG.Artifacts.CamelliaCfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCtr.AArch64", patchList VG.Artifacts.CamelliaCtr.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaOfb.AArch64", patchList VG.Artifacts.CamelliaOfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5.AArch64", patchList VG.Artifacts.Cast5.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Cbc.AArch64", patchList VG.Artifacts.Cast5Cbc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Cfb.AArch64", patchList VG.Artifacts.Cast5Cfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Ofb.AArch64", patchList VG.Artifacts.Cast5Ofb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.ChaCha20.AArch64", patchList VG.Artifacts.ChaCha20.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.ChaCha20Poly1305.AArch64", patchList VG.Artifacts.ChaCha20Poly1305.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.CmacAes.AArch64", patchList VG.Artifacts.CmacAes.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.CmacTripleDes.AArch64", patchList VG.Artifacts.CmacTripleDes.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Ct.AArch64", patchList VG.Artifacts.Ct.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Dit.AArch64", patchList VG.Artifacts.Dit.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Dsa.AArch64", patchList VG.Artifacts.Dsa.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP224r1.AArch64", patchList VG.Artifacts.EcBrainpoolP224r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP256r1.AArch64", patchList VG.Artifacts.EcBrainpoolP256r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP320r1.AArch64", patchList VG.Artifacts.EcBrainpoolP320r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP384r1.AArch64", patchList VG.Artifacts.EcBrainpoolP384r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP512r1.AArch64", patchList VG.Artifacts.EcBrainpoolP512r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP192.AArch64", patchList VG.Artifacts.EcP192.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP224.AArch64", patchList VG.Artifacts.EcP224.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP256.AArch64", patchList VG.Artifacts.EcP256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP384.AArch64", patchList VG.Artifacts.EcP384.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP521.AArch64", patchList VG.Artifacts.EcP521.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcSecp256k1.AArch64", patchList VG.Artifacts.EcSecp256k1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP224r1.AArch64", patchList VG.Artifacts.EcdhBrainpoolP224r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP256r1.AArch64", patchList VG.Artifacts.EcdhBrainpoolP256r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP320r1.AArch64", patchList VG.Artifacts.EcdhBrainpoolP320r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP384r1.AArch64", patchList VG.Artifacts.EcdhBrainpoolP384r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP512r1.AArch64", patchList VG.Artifacts.EcdhBrainpoolP512r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP192.AArch64", patchList VG.Artifacts.EcdhP192.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP224.AArch64", patchList VG.Artifacts.EcdhP224.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP256.AArch64", patchList VG.Artifacts.EcdhP256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP384.AArch64", patchList VG.Artifacts.EcdhP384.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP521.AArch64", patchList VG.Artifacts.EcdhP521.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhSecp256k1.AArch64", patchList VG.Artifacts.EcdhSecp256k1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP224r1.AArch64", patchList VG.Artifacts.EcdsaBrainpoolP224r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP256r1.AArch64", patchList VG.Artifacts.EcdsaBrainpoolP256r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP320r1.AArch64", patchList VG.Artifacts.EcdsaBrainpoolP320r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP384r1.AArch64", patchList VG.Artifacts.EcdsaBrainpoolP384r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP512r1.AArch64", patchList VG.Artifacts.EcdsaBrainpoolP512r1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP192.AArch64", patchList VG.Artifacts.EcdsaP192.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP224.AArch64", patchList VG.Artifacts.EcdsaP224.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP256.AArch64", patchList VG.Artifacts.EcdsaP256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP384.AArch64", patchList VG.Artifacts.EcdsaP384.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP521.AArch64", patchList VG.Artifacts.EcdsaP521.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaSecp256k1.AArch64", patchList VG.Artifacts.EcdsaSecp256k1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Ed25519.AArch64", patchList VG.Artifacts.Ed25519.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Ed448.AArch64", patchList VG.Artifacts.Ed448.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Ffdh.AArch64", patchList VG.Artifacts.Ffdh.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Hkdf.AArch64", patchList VG.Artifacts.Hkdf.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacMd5.AArch64", patchList VG.Artifacts.HmacMd5.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha1.AArch64", patchList VG.Artifacts.HmacSha1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha224.AArch64", patchList VG.Artifacts.HmacSha224.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha256.AArch64", patchList VG.Artifacts.HmacSha256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha384.AArch64", patchList VG.Artifacts.HmacSha384.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512.AArch64", patchList VG.Artifacts.HmacSha512.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512_224.AArch64", patchList VG.Artifacts.HmacSha512_224.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512_256.AArch64", patchList VG.Artifacts.HmacSha512_256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Idea.AArch64", patchList VG.Artifacts.Idea.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaCbc.AArch64", patchList VG.Artifacts.IdeaCbc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaCfb.AArch64", patchList VG.Artifacts.IdeaCfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaOfb.AArch64", patchList VG.Artifacts.IdeaOfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Md5.AArch64", patchList VG.Artifacts.Md5.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.MlDsa.AArch64", patchList VG.Artifacts.MlDsa.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.MlKem.AArch64", patchList VG.Artifacts.MlKem.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Md5.AArch64", patchList VG.Artifacts.Pbkdf2Md5.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha1.AArch64", patchList VG.Artifacts.Pbkdf2Sha1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha224.AArch64", patchList VG.Artifacts.Pbkdf2Sha224.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha256.AArch64", patchList VG.Artifacts.Pbkdf2Sha256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha384.AArch64", patchList VG.Artifacts.Pbkdf2Sha384.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512.AArch64", patchList VG.Artifacts.Pbkdf2Sha512.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512_224.AArch64", patchList VG.Artifacts.Pbkdf2Sha512_224.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512_256.AArch64", patchList VG.Artifacts.Pbkdf2Sha512_256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Poly1305.AArch64", patchList VG.Artifacts.Poly1305.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Rc2.AArch64", patchList VG.Artifacts.Rc2.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Rc4.AArch64", patchList VG.Artifacts.Rc4.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Rsa.AArch64", patchList VG.Artifacts.Rsa.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaKeyGen.AArch64", patchList VG.Artifacts.RsaKeyGen.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaOaep.AArch64", patchList VG.Artifacts.RsaOaep.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPkcs1Enc.AArch64", patchList VG.Artifacts.RsaPkcs1Enc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPkcs1Sig.AArch64", patchList VG.Artifacts.RsaPkcs1Sig.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPss.AArch64", patchList VG.Artifacts.RsaPss.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Scrypt.AArch64", patchList VG.Artifacts.Scrypt.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Seed.AArch64", patchList VG.Artifacts.Seed.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedCbc.AArch64", patchList VG.Artifacts.SeedCbc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedCfb.AArch64", patchList VG.Artifacts.SeedCfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedOfb.AArch64", patchList VG.Artifacts.SeedOfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha1.AArch64", patchList VG.Artifacts.Sha1.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha256.AArch64", patchList VG.Artifacts.Sha256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha3.AArch64", patchList VG.Artifacts.Sha3.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha512.AArch64", patchList VG.Artifacts.Sha512.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm3.AArch64", patchList VG.Artifacts.Sm3.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4.AArch64", patchList VG.Artifacts.Sm4.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Cbc.AArch64", patchList VG.Artifacts.Sm4Cbc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Cfb.AArch64", patchList VG.Artifacts.Sm4Cfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Ctr.AArch64", patchList VG.Artifacts.Sm4Ctr.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Gcm.AArch64", patchList VG.Artifacts.Sm4Gcm.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Ofb.AArch64", patchList VG.Artifacts.Sm4Ofb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDes.AArch64", patchList VG.Artifacts.TripleDes.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCbc.AArch64", patchList VG.Artifacts.TripleDesCbc.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCfb.AArch64", patchList VG.Artifacts.TripleDesCfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCfb8.AArch64", patchList VG.Artifacts.TripleDesCfb8.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesOfb.AArch64", patchList VG.Artifacts.TripleDesOfb.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.X25519.AArch64", patchList VG.Artifacts.X25519.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.X448.AArch64", patchList VG.Artifacts.X448.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.Zeroize.AArch64", patchList VG.Artifacts.Zeroize.AArch64.artifacts)]]

end VG.BenchEmit

def main (args : List String) : IO UInt32 := VG.Emit.run VG.BenchEmit.all [] args
