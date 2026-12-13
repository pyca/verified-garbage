import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.RISCV64.Print
import VerifiedGarbage.Impl.Bignum.RISCV64.MontMul
import VerifiedGarbage.Artifacts.Aes.RISCV64
import VerifiedGarbage.Artifacts.AesCbc.RISCV64
import VerifiedGarbage.Artifacts.AesCcm.RISCV64
import VerifiedGarbage.Artifacts.AesCfb.RISCV64
import VerifiedGarbage.Artifacts.AesCfb8.RISCV64
import VerifiedGarbage.Artifacts.AesCtr.RISCV64
import VerifiedGarbage.Artifacts.AesEcb.RISCV64
import VerifiedGarbage.Artifacts.AesGcm.RISCV64
import VerifiedGarbage.Artifacts.AesGcmSiv.RISCV64
import VerifiedGarbage.Artifacts.AesOcb.RISCV64
import VerifiedGarbage.Artifacts.AesOfb.RISCV64
import VerifiedGarbage.Artifacts.AesSiv.RISCV64
import VerifiedGarbage.Artifacts.AesXts.RISCV64
import VerifiedGarbage.Artifacts.Argon2.RISCV64
import VerifiedGarbage.Artifacts.Blake2b.RISCV64
import VerifiedGarbage.Artifacts.Blake2s.RISCV64
import VerifiedGarbage.Artifacts.Blowfish.RISCV64
import VerifiedGarbage.Artifacts.BlowfishCbc.RISCV64
import VerifiedGarbage.Artifacts.BlowfishCfb.RISCV64
import VerifiedGarbage.Artifacts.BlowfishOfb.RISCV64
import VerifiedGarbage.Artifacts.Camellia.RISCV64
import VerifiedGarbage.Artifacts.CamelliaCbc.RISCV64
import VerifiedGarbage.Artifacts.CamelliaCfb.RISCV64
import VerifiedGarbage.Artifacts.CamelliaCtr.RISCV64
import VerifiedGarbage.Artifacts.CamelliaOfb.RISCV64
import VerifiedGarbage.Artifacts.Cast5.RISCV64
import VerifiedGarbage.Artifacts.Cast5Cbc.RISCV64
import VerifiedGarbage.Artifacts.Cast5Cfb.RISCV64
import VerifiedGarbage.Artifacts.Cast5Ofb.RISCV64
import VerifiedGarbage.Artifacts.ChaCha20.RISCV64
import VerifiedGarbage.Artifacts.ChaCha20Poly1305.RISCV64
import VerifiedGarbage.Artifacts.CmacAes.RISCV64
import VerifiedGarbage.Artifacts.CmacTripleDes.RISCV64
import VerifiedGarbage.Artifacts.Ct.RISCV64
import VerifiedGarbage.Artifacts.Dsa.RISCV64
import VerifiedGarbage.Artifacts.EcBrainpoolP224r1.RISCV64
import VerifiedGarbage.Artifacts.EcBrainpoolP256r1.RISCV64
import VerifiedGarbage.Artifacts.EcBrainpoolP320r1.RISCV64
import VerifiedGarbage.Artifacts.EcBrainpoolP384r1.RISCV64
import VerifiedGarbage.Artifacts.EcBrainpoolP512r1.RISCV64
import VerifiedGarbage.Artifacts.EcP192.RISCV64
import VerifiedGarbage.Artifacts.EcP224.RISCV64
import VerifiedGarbage.Artifacts.EcP256.RISCV64
import VerifiedGarbage.Artifacts.EcP384.RISCV64
import VerifiedGarbage.Artifacts.EcP521.RISCV64
import VerifiedGarbage.Artifacts.EcSecp256k1.RISCV64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP224r1.RISCV64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP256r1.RISCV64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP320r1.RISCV64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP384r1.RISCV64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP512r1.RISCV64
import VerifiedGarbage.Artifacts.EcdhP192.RISCV64
import VerifiedGarbage.Artifacts.EcdhP224.RISCV64
import VerifiedGarbage.Artifacts.EcdhP256.RISCV64
import VerifiedGarbage.Artifacts.EcdhP384.RISCV64
import VerifiedGarbage.Artifacts.EcdhP521.RISCV64
import VerifiedGarbage.Artifacts.EcdhSecp256k1.RISCV64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP224r1.RISCV64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP256r1.RISCV64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP320r1.RISCV64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP384r1.RISCV64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP512r1.RISCV64
import VerifiedGarbage.Artifacts.EcdsaP192.RISCV64
import VerifiedGarbage.Artifacts.EcdsaP224.RISCV64
import VerifiedGarbage.Artifacts.EcdsaP256.RISCV64
import VerifiedGarbage.Artifacts.EcdsaP384.RISCV64
import VerifiedGarbage.Artifacts.EcdsaP521.RISCV64
import VerifiedGarbage.Artifacts.EcdsaSecp256k1.RISCV64
import VerifiedGarbage.Artifacts.Ed25519.RISCV64
import VerifiedGarbage.Artifacts.Ed448.RISCV64
import VerifiedGarbage.Artifacts.Ffdh.RISCV64
import VerifiedGarbage.Artifacts.Hkdf.RISCV64
import VerifiedGarbage.Artifacts.HmacMd5.RISCV64
import VerifiedGarbage.Artifacts.HmacSha1.RISCV64
import VerifiedGarbage.Artifacts.HmacSha224.RISCV64
import VerifiedGarbage.Artifacts.HmacSha256.RISCV64
import VerifiedGarbage.Artifacts.HmacSha384.RISCV64
import VerifiedGarbage.Artifacts.HmacSha512.RISCV64
import VerifiedGarbage.Artifacts.HmacSha512_224.RISCV64
import VerifiedGarbage.Artifacts.HmacSha512_256.RISCV64
import VerifiedGarbage.Artifacts.Idea.RISCV64
import VerifiedGarbage.Artifacts.IdeaCbc.RISCV64
import VerifiedGarbage.Artifacts.IdeaCfb.RISCV64
import VerifiedGarbage.Artifacts.IdeaOfb.RISCV64
import VerifiedGarbage.Artifacts.Md5.RISCV64
import VerifiedGarbage.Artifacts.MlDsa.RISCV64
import VerifiedGarbage.Artifacts.MlKem.RISCV64
import VerifiedGarbage.Artifacts.Pbkdf2Md5.RISCV64
import VerifiedGarbage.Artifacts.Pbkdf2Sha1.RISCV64
import VerifiedGarbage.Artifacts.Pbkdf2Sha224.RISCV64
import VerifiedGarbage.Artifacts.Pbkdf2Sha256.RISCV64
import VerifiedGarbage.Artifacts.Pbkdf2Sha384.RISCV64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512.RISCV64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512_224.RISCV64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512_256.RISCV64
import VerifiedGarbage.Artifacts.Poly1305.RISCV64
import VerifiedGarbage.Artifacts.Rc2.RISCV64
import VerifiedGarbage.Artifacts.Rc4.RISCV64
import VerifiedGarbage.Artifacts.Rsa.RISCV64
import VerifiedGarbage.Artifacts.RsaKeyGen.RISCV64
import VerifiedGarbage.Artifacts.RsaOaep.RISCV64
import VerifiedGarbage.Artifacts.RsaPkcs1Enc.RISCV64
import VerifiedGarbage.Artifacts.RsaPkcs1Sig.RISCV64
import VerifiedGarbage.Artifacts.RsaPss.RISCV64
import VerifiedGarbage.Artifacts.Scrypt.RISCV64
import VerifiedGarbage.Artifacts.Seed.RISCV64
import VerifiedGarbage.Artifacts.SeedCbc.RISCV64
import VerifiedGarbage.Artifacts.SeedCfb.RISCV64
import VerifiedGarbage.Artifacts.SeedOfb.RISCV64
import VerifiedGarbage.Artifacts.Sha1.RISCV64
import VerifiedGarbage.Artifacts.Sha256.RISCV64
import VerifiedGarbage.Artifacts.Sha3.RISCV64
import VerifiedGarbage.Artifacts.Sha512.RISCV64
import VerifiedGarbage.Artifacts.Sm3.RISCV64
import VerifiedGarbage.Artifacts.Sm4.RISCV64
import VerifiedGarbage.Artifacts.Sm4Cbc.RISCV64
import VerifiedGarbage.Artifacts.Sm4Cfb.RISCV64
import VerifiedGarbage.Artifacts.Sm4Ctr.RISCV64
import VerifiedGarbage.Artifacts.Sm4Gcm.RISCV64
import VerifiedGarbage.Artifacts.Sm4Ofb.RISCV64
import VerifiedGarbage.Artifacts.TripleDes.RISCV64
import VerifiedGarbage.Artifacts.TripleDesCbc.RISCV64
import VerifiedGarbage.Artifacts.TripleDesCfb.RISCV64
import VerifiedGarbage.Artifacts.TripleDesCfb8.RISCV64
import VerifiedGarbage.Artifacts.TripleDesOfb.RISCV64
import VerifiedGarbage.Artifacts.X25519.RISCV64
import VerifiedGarbage.Artifacts.X448.RISCV64
import VerifiedGarbage.Artifacts.Zeroize.RISCV64

/-! Bench prototype (unverified): RISC-V `MontMul.tail` as one internal function,
`vg_bignum_mont_tail`, called with `ra` pushed around the call. Never merged. -/

namespace VG.BenchEmit
open VG VG.RISCV64

abbrev P := Prog RISCV64.isa

def ceq : P → P → Bool
  | .block a, .block b => decide (a = b)
  | .seq a b, .seq c d => ceq a c && ceq b d
  | .ite c a b, .ite c' a' b' => decide (c = c') && ceq a a' && ceq b b'
  | .loop a c, .loop b c' => decide (c = c') && ceq a b
  | .call f a, .call g b => f == g && ceq a b
  | .frame i a j, .frame i' b j' => decide (i = i') && decide (j = j') && ceq a b
  | .icall i f a n, .icall i' g b m => decide (i = i') && f == g && ceq a b && ceq n m
  | _, _ => false

def T : P := VG.Impl.Bignum.RISCV64.tail

def wrapped : P := .frame (.push .ra) (.call "vg_bignum_mont_tail" T) (.pop .ra)

partial def subst : P → P × Nat
  | p =>
    if ceq p T then (wrapped, 1) else
    match p with
    | .seq a b => let (a', m) := subst a; let (b', n) := subst b; (.seq a' b', m + n)
    | .ite c a b => let (a', m) := subst a; let (b', n) := subst b; (.ite c a' b', m + n)
    | .loop a c => let (a', m) := subst a; (.loop a' c, m)
    | .call f a => let (a', m) := subst a; (.call f a', m)
    | .frame i a j => let (a', m) := subst a; (.frame i a' j, m)
    | .icall i f a n => let (a', m) := subst a; let (n', k) := subst n; (.icall i f a' n', m + k)
    | p => (p, 0)

def patch (a : Artifact RISCV64.target) : Artifact RISCV64.target :=
  let (c, n) := subst a.code
  if n == 0 then a else
    { a with
      code := c
      stack := a.stack + 32
      features := Code.requiresDedup RISCV64.isa c (FnTable.tablesFns a.tables).contains
      verified := sorry
      ofSig := sorry
      ofApi := sorry
      spSafe := sorry
      writtenOk := sorry
      modeOk := sorry
      publicOutOk := sorry }

def patchList (l : List (Artifact RISCV64.target)) : List (Artifact RISCV64.target) := l.map patch

def all : List TargetArtifacts := [
  TargetArtifacts.of _root_.VG.RISCV64.target _root_.VG.RISCV64.emitter [
    ("VerifiedGarbage.Artifacts.Aes.RISCV64", patchList VG.Artifacts.Aes.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCbc.RISCV64", patchList VG.Artifacts.AesCbc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCcm.RISCV64", patchList VG.Artifacts.AesCcm.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCfb.RISCV64", patchList VG.Artifacts.AesCfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCfb8.RISCV64", patchList VG.Artifacts.AesCfb8.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCtr.RISCV64", patchList VG.Artifacts.AesCtr.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesEcb.RISCV64", patchList VG.Artifacts.AesEcb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesGcm.RISCV64", patchList VG.Artifacts.AesGcm.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesGcmSiv.RISCV64", patchList VG.Artifacts.AesGcmSiv.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesOcb.RISCV64", patchList VG.Artifacts.AesOcb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesOfb.RISCV64", patchList VG.Artifacts.AesOfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesSiv.RISCV64", patchList VG.Artifacts.AesSiv.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.AesXts.RISCV64", patchList VG.Artifacts.AesXts.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Argon2.RISCV64", patchList VG.Artifacts.Argon2.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Blake2b.RISCV64", patchList VG.Artifacts.Blake2b.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Blake2s.RISCV64", patchList VG.Artifacts.Blake2s.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Blowfish.RISCV64", patchList VG.Artifacts.Blowfish.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishCbc.RISCV64", patchList VG.Artifacts.BlowfishCbc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishCfb.RISCV64", patchList VG.Artifacts.BlowfishCfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishOfb.RISCV64", patchList VG.Artifacts.BlowfishOfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Camellia.RISCV64", patchList VG.Artifacts.Camellia.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCbc.RISCV64", patchList VG.Artifacts.CamelliaCbc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCfb.RISCV64", patchList VG.Artifacts.CamelliaCfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCtr.RISCV64", patchList VG.Artifacts.CamelliaCtr.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaOfb.RISCV64", patchList VG.Artifacts.CamelliaOfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5.RISCV64", patchList VG.Artifacts.Cast5.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Cbc.RISCV64", patchList VG.Artifacts.Cast5Cbc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Cfb.RISCV64", patchList VG.Artifacts.Cast5Cfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Ofb.RISCV64", patchList VG.Artifacts.Cast5Ofb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.ChaCha20.RISCV64", patchList VG.Artifacts.ChaCha20.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.ChaCha20Poly1305.RISCV64", patchList VG.Artifacts.ChaCha20Poly1305.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.CmacAes.RISCV64", patchList VG.Artifacts.CmacAes.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.CmacTripleDes.RISCV64", patchList VG.Artifacts.CmacTripleDes.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Ct.RISCV64", patchList VG.Artifacts.Ct.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Dsa.RISCV64", patchList VG.Artifacts.Dsa.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP224r1.RISCV64", patchList VG.Artifacts.EcBrainpoolP224r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP256r1.RISCV64", patchList VG.Artifacts.EcBrainpoolP256r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP320r1.RISCV64", patchList VG.Artifacts.EcBrainpoolP320r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP384r1.RISCV64", patchList VG.Artifacts.EcBrainpoolP384r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP512r1.RISCV64", patchList VG.Artifacts.EcBrainpoolP512r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP192.RISCV64", patchList VG.Artifacts.EcP192.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP224.RISCV64", patchList VG.Artifacts.EcP224.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP256.RISCV64", patchList VG.Artifacts.EcP256.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP384.RISCV64", patchList VG.Artifacts.EcP384.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP521.RISCV64", patchList VG.Artifacts.EcP521.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcSecp256k1.RISCV64", patchList VG.Artifacts.EcSecp256k1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP224r1.RISCV64", patchList VG.Artifacts.EcdhBrainpoolP224r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP256r1.RISCV64", patchList VG.Artifacts.EcdhBrainpoolP256r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP320r1.RISCV64", patchList VG.Artifacts.EcdhBrainpoolP320r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP384r1.RISCV64", patchList VG.Artifacts.EcdhBrainpoolP384r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP512r1.RISCV64", patchList VG.Artifacts.EcdhBrainpoolP512r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP192.RISCV64", patchList VG.Artifacts.EcdhP192.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP224.RISCV64", patchList VG.Artifacts.EcdhP224.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP256.RISCV64", patchList VG.Artifacts.EcdhP256.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP384.RISCV64", patchList VG.Artifacts.EcdhP384.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP521.RISCV64", patchList VG.Artifacts.EcdhP521.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhSecp256k1.RISCV64", patchList VG.Artifacts.EcdhSecp256k1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP224r1.RISCV64", patchList VG.Artifacts.EcdsaBrainpoolP224r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP256r1.RISCV64", patchList VG.Artifacts.EcdsaBrainpoolP256r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP320r1.RISCV64", patchList VG.Artifacts.EcdsaBrainpoolP320r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP384r1.RISCV64", patchList VG.Artifacts.EcdsaBrainpoolP384r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP512r1.RISCV64", patchList VG.Artifacts.EcdsaBrainpoolP512r1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP192.RISCV64", patchList VG.Artifacts.EcdsaP192.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP224.RISCV64", patchList VG.Artifacts.EcdsaP224.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP256.RISCV64", patchList VG.Artifacts.EcdsaP256.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP384.RISCV64", patchList VG.Artifacts.EcdsaP384.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP521.RISCV64", patchList VG.Artifacts.EcdsaP521.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaSecp256k1.RISCV64", patchList VG.Artifacts.EcdsaSecp256k1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Ed25519.RISCV64", patchList VG.Artifacts.Ed25519.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Ed448.RISCV64", patchList VG.Artifacts.Ed448.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Ffdh.RISCV64", patchList VG.Artifacts.Ffdh.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Hkdf.RISCV64", patchList VG.Artifacts.Hkdf.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacMd5.RISCV64", patchList VG.Artifacts.HmacMd5.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha1.RISCV64", patchList VG.Artifacts.HmacSha1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha224.RISCV64", patchList VG.Artifacts.HmacSha224.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha256.RISCV64", patchList VG.Artifacts.HmacSha256.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha384.RISCV64", patchList VG.Artifacts.HmacSha384.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512.RISCV64", patchList VG.Artifacts.HmacSha512.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512_224.RISCV64", patchList VG.Artifacts.HmacSha512_224.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512_256.RISCV64", patchList VG.Artifacts.HmacSha512_256.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Idea.RISCV64", patchList VG.Artifacts.Idea.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaCbc.RISCV64", patchList VG.Artifacts.IdeaCbc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaCfb.RISCV64", patchList VG.Artifacts.IdeaCfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaOfb.RISCV64", patchList VG.Artifacts.IdeaOfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Md5.RISCV64", patchList VG.Artifacts.Md5.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.MlDsa.RISCV64", patchList VG.Artifacts.MlDsa.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.MlKem.RISCV64", patchList VG.Artifacts.MlKem.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Md5.RISCV64", patchList VG.Artifacts.Pbkdf2Md5.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha1.RISCV64", patchList VG.Artifacts.Pbkdf2Sha1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha224.RISCV64", patchList VG.Artifacts.Pbkdf2Sha224.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha256.RISCV64", patchList VG.Artifacts.Pbkdf2Sha256.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha384.RISCV64", patchList VG.Artifacts.Pbkdf2Sha384.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512.RISCV64", patchList VG.Artifacts.Pbkdf2Sha512.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512_224.RISCV64", patchList VG.Artifacts.Pbkdf2Sha512_224.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512_256.RISCV64", patchList VG.Artifacts.Pbkdf2Sha512_256.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Poly1305.RISCV64", patchList VG.Artifacts.Poly1305.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Rc2.RISCV64", patchList VG.Artifacts.Rc2.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Rc4.RISCV64", patchList VG.Artifacts.Rc4.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Rsa.RISCV64", patchList VG.Artifacts.Rsa.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaKeyGen.RISCV64", patchList VG.Artifacts.RsaKeyGen.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaOaep.RISCV64", patchList VG.Artifacts.RsaOaep.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPkcs1Enc.RISCV64", patchList VG.Artifacts.RsaPkcs1Enc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPkcs1Sig.RISCV64", patchList VG.Artifacts.RsaPkcs1Sig.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPss.RISCV64", patchList VG.Artifacts.RsaPss.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Scrypt.RISCV64", patchList VG.Artifacts.Scrypt.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Seed.RISCV64", patchList VG.Artifacts.Seed.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedCbc.RISCV64", patchList VG.Artifacts.SeedCbc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedCfb.RISCV64", patchList VG.Artifacts.SeedCfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedOfb.RISCV64", patchList VG.Artifacts.SeedOfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha1.RISCV64", patchList VG.Artifacts.Sha1.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha256.RISCV64", patchList VG.Artifacts.Sha256.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha3.RISCV64", patchList VG.Artifacts.Sha3.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha512.RISCV64", patchList VG.Artifacts.Sha512.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm3.RISCV64", patchList VG.Artifacts.Sm3.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4.RISCV64", patchList VG.Artifacts.Sm4.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Cbc.RISCV64", patchList VG.Artifacts.Sm4Cbc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Cfb.RISCV64", patchList VG.Artifacts.Sm4Cfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Ctr.RISCV64", patchList VG.Artifacts.Sm4Ctr.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Gcm.RISCV64", patchList VG.Artifacts.Sm4Gcm.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Ofb.RISCV64", patchList VG.Artifacts.Sm4Ofb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDes.RISCV64", patchList VG.Artifacts.TripleDes.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCbc.RISCV64", patchList VG.Artifacts.TripleDesCbc.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCfb.RISCV64", patchList VG.Artifacts.TripleDesCfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCfb8.RISCV64", patchList VG.Artifacts.TripleDesCfb8.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesOfb.RISCV64", patchList VG.Artifacts.TripleDesOfb.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.X25519.RISCV64", patchList VG.Artifacts.X25519.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.X448.RISCV64", patchList VG.Artifacts.X448.RISCV64.artifacts),
    ("VerifiedGarbage.Artifacts.Zeroize.RISCV64", patchList VG.Artifacts.Zeroize.RISCV64.artifacts)]]

end VG.BenchEmit

def main (args : List String) : IO UInt32 := VG.Emit.run VG.BenchEmit.all [] args
