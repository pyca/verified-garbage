import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86_64
import VerifiedGarbage.Impl.Weierstrass.X86_64.WindowGeneral
import VerifiedGarbage.Impl.Weierstrass.Rcb0
import VerifiedGarbage.Artifacts.Aes.X86_64
import VerifiedGarbage.Artifacts.AesCbc.X86_64
import VerifiedGarbage.Artifacts.AesCcm.X86_64
import VerifiedGarbage.Artifacts.AesCfb.X86_64
import VerifiedGarbage.Artifacts.AesCfb8.X86_64
import VerifiedGarbage.Artifacts.AesCtr.X86_64
import VerifiedGarbage.Artifacts.AesEcb.X86_64
import VerifiedGarbage.Artifacts.AesGcm.X86_64
import VerifiedGarbage.Artifacts.AesGcmSiv.X86_64
import VerifiedGarbage.Artifacts.AesOcb.X86_64
import VerifiedGarbage.Artifacts.AesOfb.X86_64
import VerifiedGarbage.Artifacts.AesSiv.X86_64
import VerifiedGarbage.Artifacts.AesXts.X86_64
import VerifiedGarbage.Artifacts.Argon2.X86_64
import VerifiedGarbage.Artifacts.Blake2b.X86_64
import VerifiedGarbage.Artifacts.Blake2s.X86_64
import VerifiedGarbage.Artifacts.Blowfish.X86_64
import VerifiedGarbage.Artifacts.BlowfishCbc.X86_64
import VerifiedGarbage.Artifacts.BlowfishCfb.X86_64
import VerifiedGarbage.Artifacts.BlowfishOfb.X86_64
import VerifiedGarbage.Artifacts.Camellia.X86_64
import VerifiedGarbage.Artifacts.CamelliaCbc.X86_64
import VerifiedGarbage.Artifacts.CamelliaCfb.X86_64
import VerifiedGarbage.Artifacts.CamelliaCtr.X86_64
import VerifiedGarbage.Artifacts.CamelliaOfb.X86_64
import VerifiedGarbage.Artifacts.Cast5.X86_64
import VerifiedGarbage.Artifacts.Cast5Cbc.X86_64
import VerifiedGarbage.Artifacts.Cast5Cfb.X86_64
import VerifiedGarbage.Artifacts.Cast5Ofb.X86_64
import VerifiedGarbage.Artifacts.ChaCha20.X86_64
import VerifiedGarbage.Artifacts.ChaCha20Poly1305.X86_64
import VerifiedGarbage.Artifacts.CmacAes.X86_64
import VerifiedGarbage.Artifacts.CmacTripleDes.X86_64
import VerifiedGarbage.Artifacts.Ct.X86_64
import VerifiedGarbage.Artifacts.Dsa.X86_64
import VerifiedGarbage.Artifacts.EcBrainpoolP224r1.X86_64
import VerifiedGarbage.Artifacts.EcBrainpoolP256r1.X86_64
import VerifiedGarbage.Artifacts.EcBrainpoolP320r1.X86_64
import VerifiedGarbage.Artifacts.EcBrainpoolP384r1.X86_64
import VerifiedGarbage.Artifacts.EcBrainpoolP512r1.X86_64
import VerifiedGarbage.Artifacts.EcP192.X86_64
import VerifiedGarbage.Artifacts.EcP224.X86_64
import VerifiedGarbage.Artifacts.EcP256.X86_64
import VerifiedGarbage.Artifacts.EcP384.X86_64
import VerifiedGarbage.Artifacts.EcP521.X86_64
import VerifiedGarbage.Artifacts.EcSecp256k1.X86_64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP224r1.X86_64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP256r1.X86_64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP320r1.X86_64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP384r1.X86_64
import VerifiedGarbage.Artifacts.EcdhBrainpoolP512r1.X86_64
import VerifiedGarbage.Artifacts.EcdhP192.X86_64
import VerifiedGarbage.Artifacts.EcdhP224.X86_64
import VerifiedGarbage.Artifacts.EcdhP256.X86_64
import VerifiedGarbage.Artifacts.EcdhP384.X86_64
import VerifiedGarbage.Artifacts.EcdhP521.X86_64
import VerifiedGarbage.Artifacts.EcdhSecp256k1.X86_64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP224r1.X86_64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP256r1.X86_64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP320r1.X86_64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP384r1.X86_64
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP512r1.X86_64
import VerifiedGarbage.Artifacts.EcdsaP192.X86_64
import VerifiedGarbage.Artifacts.EcdsaP224.X86_64
import VerifiedGarbage.Artifacts.EcdsaP256.X86_64
import VerifiedGarbage.Artifacts.EcdsaP384.X86_64
import VerifiedGarbage.Artifacts.EcdsaP521.X86_64
import VerifiedGarbage.Artifacts.EcdsaSecp256k1.X86_64
import VerifiedGarbage.Artifacts.Ed25519.X86_64
import VerifiedGarbage.Artifacts.Ed448.X86_64
import VerifiedGarbage.Artifacts.Ffdh.X86_64
import VerifiedGarbage.Artifacts.Hkdf.X86_64
import VerifiedGarbage.Artifacts.HmacMd5.X86_64
import VerifiedGarbage.Artifacts.HmacSha1.X86_64
import VerifiedGarbage.Artifacts.HmacSha224.X86_64
import VerifiedGarbage.Artifacts.HmacSha256.X86_64
import VerifiedGarbage.Artifacts.HmacSha384.X86_64
import VerifiedGarbage.Artifacts.HmacSha512.X86_64
import VerifiedGarbage.Artifacts.HmacSha512_224.X86_64
import VerifiedGarbage.Artifacts.HmacSha512_256.X86_64
import VerifiedGarbage.Artifacts.Idea.X86_64
import VerifiedGarbage.Artifacts.IdeaCbc.X86_64
import VerifiedGarbage.Artifacts.IdeaCfb.X86_64
import VerifiedGarbage.Artifacts.IdeaOfb.X86_64
import VerifiedGarbage.Artifacts.Mcdt.X86_64
import VerifiedGarbage.Artifacts.Md5.X86_64
import VerifiedGarbage.Artifacts.MlDsa.X86_64
import VerifiedGarbage.Artifacts.MlKem.X86_64
import VerifiedGarbage.Artifacts.Pbkdf2Md5.X86_64
import VerifiedGarbage.Artifacts.Pbkdf2Sha1.X86_64
import VerifiedGarbage.Artifacts.Pbkdf2Sha224.X86_64
import VerifiedGarbage.Artifacts.Pbkdf2Sha256.X86_64
import VerifiedGarbage.Artifacts.Pbkdf2Sha384.X86_64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512.X86_64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512_224.X86_64
import VerifiedGarbage.Artifacts.Pbkdf2Sha512_256.X86_64
import VerifiedGarbage.Artifacts.Poly1305.X86_64
import VerifiedGarbage.Artifacts.Rc2.X86_64
import VerifiedGarbage.Artifacts.Rc4.X86_64
import VerifiedGarbage.Artifacts.Rsa.X86_64
import VerifiedGarbage.Artifacts.RsaKeyGen.X86_64
import VerifiedGarbage.Artifacts.RsaOaep.X86_64
import VerifiedGarbage.Artifacts.RsaPkcs1Enc.X86_64
import VerifiedGarbage.Artifacts.RsaPkcs1Sig.X86_64
import VerifiedGarbage.Artifacts.RsaPss.X86_64
import VerifiedGarbage.Artifacts.Scrypt.X86_64
import VerifiedGarbage.Artifacts.Seed.X86_64
import VerifiedGarbage.Artifacts.SeedCbc.X86_64
import VerifiedGarbage.Artifacts.SeedCfb.X86_64
import VerifiedGarbage.Artifacts.SeedOfb.X86_64
import VerifiedGarbage.Artifacts.Selftest.X86_64
import VerifiedGarbage.Artifacts.Sha1.X86_64
import VerifiedGarbage.Artifacts.Sha256.X86_64
import VerifiedGarbage.Artifacts.Sha3.X86_64
import VerifiedGarbage.Artifacts.Sha512.X86_64
import VerifiedGarbage.Artifacts.Sm3.X86_64
import VerifiedGarbage.Artifacts.Sm4.X86_64
import VerifiedGarbage.Artifacts.Sm4Cbc.X86_64
import VerifiedGarbage.Artifacts.Sm4Cfb.X86_64
import VerifiedGarbage.Artifacts.Sm4Ctr.X86_64
import VerifiedGarbage.Artifacts.Sm4Gcm.X86_64
import VerifiedGarbage.Artifacts.Sm4Ofb.X86_64
import VerifiedGarbage.Artifacts.TripleDes.X86_64
import VerifiedGarbage.Artifacts.TripleDesCbc.X86_64
import VerifiedGarbage.Artifacts.TripleDesCfb.X86_64
import VerifiedGarbage.Artifacts.TripleDesCfb8.X86_64
import VerifiedGarbage.Artifacts.TripleDesOfb.X86_64
import VerifiedGarbage.Artifacts.X25519.X86_64
import VerifiedGarbage.Artifacts.X448.X86_64
import VerifiedGarbage.Artifacts.Zeroize.X86_64

/-! Bench prototype (unverified): secp256k1 on x86-64 with `vg_secp256k1_mul`'s
ladder replaced by signed 4-bit windows (`WinCfg.windowA`), whose additions are
calls of `vg_secp256k1_add_complete`. Never merged. -/

namespace VG.BenchEmit
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont

def c : Cfg := secp256k1

/-- Which prototype: false = `windowA` (any `a`), true = windows with the `a = 0`
formulas (`dbl0`, `rcb0`), both calls. -/
def A0 : Bool := true

/-- The formulas' products: calls of `vg_secp256k1_mul_p` (`FNS`), else inline. -/
def FNS : Bool := true

def K0 : WinCfg := c.winCfg ACC EM B3P

def MF : Mod := if FNS then coldMod "vg_secp256k1_mul_p" K0.M else K0.M

/-- `D = R + E` by Algorithm 7, a call. -/
def add0 : Prog isa := .call "vg_secp256k1_add0" (fprogB MF (rcb0 K0.S K0.R K0.E K0.D))

/-- `R = 2R` by Algorithm 9 (a call into `D`, then copied). -/
def dbl0R : Prog isa :=
  .seq (.call "vg_secp256k1_dbl0" (fprogB MF (dbl0 K0.S K0.R K0.D))) (.block (copyPt K0.M.n K0.R K0.D))

def build0Step : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <| .seq (.block (copyPt K0.M.n K0.R K0.P)) <|
  .seq add0 <|
  .seq (.block (copyPt K0.M.n K0.E K0.D)) <| .seq (WinCfg.storeEntry K0) (.block [.alu .test .rbx (.reg .rbx)])

def build0 : Prog isa :=
  .seq (.block (copyPt K0.M.n (K0.tblPt 1) K0.P ++ copyPt K0.M.n K0.E K0.P ++ [.mov32 .rbx (.imm 7)]))
    (.loop build0Step .ne)

/-- `R = 16 R`: four doublings, counted in the bits of `rbx` above `4096`. -/
def quad0 : Prog isa :=
  .seq (.block [.alu .add .rbx (.imm 16384)]) <|
  .loop (.seq dbl0R (.block [.alu .sub .rbx (.imm 4096), .alu .cmp .rbx (.imm 4096)])) .ae

def step0 : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq quad0 <|
  .seq (.block ((WinCfg.tc K0).digit ++ WinCfg.select K0)) <|
  .seq (.block (WinCfg.tc K0).negY) <|
  .seq (.seq add0 (.block (copyPt K0.M.n K0.R K0.D))) <|
  .block [.alu .test .rbx (.reg .rbx)]

def window0 : Prog isa :=
  .seq (.block (setConst c.n (c.sl B3P) (c.mont (3 * c.C.b)))) <|
  .seq build0 (.seq (.block (WinCfg.init K0)) (.loop step0 .ne))

/-- `[k]Q` into `R` for `k` at `K` and `Q` in `R`'s first two slots: `Q` to `ACC`, `EM`,
then the windows. -/
def mulBodyW : Prog isa :=
  .seq (.block (copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl EM) (c.sl RY))) <|
  .seq (c.winPrep (c.sl K)) <|
  if A0 then window0 else
  WinCfg.windowA (c.winCfg ACC EM B3P) (c.mont (3 * c.C.b)) c.addCompleteFn

/-- The callee-saved registers, kept in the third table of bits (the window's
selection writes `xmm0`–`xmm5`, where `invFnX` keeps them). -/
def keep : List (Reg × Nat) := Cfg.saved.map fun (r, d) => (r, bitsAt c.n 2 + d)

def mulFnW : Prog isa :=
  .seq (.block (keep.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq mulBodyW <|
  .block (keep.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

def subst : Prog isa → Prog isa
  | .call f b => if f == "vg_secp256k1_mul" then .call f mulFnW else .call f (subst b)
  | .seq a b => .seq (subst a) (subst b)
  | .loop b c => .loop (subst b) c
  | .ite c a b => .ite c (subst a) (subst b)
  | .frame u b o => .frame u (subst b) o
  | p => p

def hasMB : Prog isa → Bool
  | .call f b => f == "vg_secp256k1_mul" || hasMB b
  | .seq a b => hasMB a || hasMB b
  | .loop b _ => hasMB b
  | .ite _ a b => hasMB a || hasMB b
  | .frame _ b _ => hasMB b
  | _ => false

def patch (a : Artifact X86_64.target) : Artifact X86_64.target :=
  if hasMB a.code then
    { a with
      code := subst a.code
      stack := a.stack + 32
      features := Code.requiresDedup X86_64.isa (subst a.code) (FnTable.tablesFns a.tables).contains
      verified := sorry
      ofSig := sorry
      ofApi := sorry
      spSafe := sorry
      writtenOk := sorry
      modeOk := sorry
      publicOutOk := sorry }
  else a

def patchList (l : List (Artifact X86_64.target)) : List (Artifact X86_64.target) := l.map patch

def all : List TargetArtifacts := [
  TargetArtifacts.of _root_.VG.X86_64.target _root_.VG.X86_64.emitter [
    ("VerifiedGarbage.Artifacts.Aes.X86_64", patchList VG.Artifacts.Aes.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCbc.X86_64", patchList VG.Artifacts.AesCbc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCcm.X86_64", patchList VG.Artifacts.AesCcm.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCfb.X86_64", patchList VG.Artifacts.AesCfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCfb8.X86_64", patchList VG.Artifacts.AesCfb8.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesCtr.X86_64", patchList VG.Artifacts.AesCtr.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesEcb.X86_64", patchList VG.Artifacts.AesEcb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesGcm.X86_64", patchList VG.Artifacts.AesGcm.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesGcmSiv.X86_64", patchList VG.Artifacts.AesGcmSiv.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesOcb.X86_64", patchList VG.Artifacts.AesOcb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesOfb.X86_64", patchList VG.Artifacts.AesOfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesSiv.X86_64", patchList VG.Artifacts.AesSiv.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.AesXts.X86_64", patchList VG.Artifacts.AesXts.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Argon2.X86_64", patchList VG.Artifacts.Argon2.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Blake2b.X86_64", patchList VG.Artifacts.Blake2b.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Blake2s.X86_64", patchList VG.Artifacts.Blake2s.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Blowfish.X86_64", patchList VG.Artifacts.Blowfish.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishCbc.X86_64", patchList VG.Artifacts.BlowfishCbc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishCfb.X86_64", patchList VG.Artifacts.BlowfishCfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishOfb.X86_64", patchList VG.Artifacts.BlowfishOfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Camellia.X86_64", patchList VG.Artifacts.Camellia.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCbc.X86_64", patchList VG.Artifacts.CamelliaCbc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCfb.X86_64", patchList VG.Artifacts.CamelliaCfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCtr.X86_64", patchList VG.Artifacts.CamelliaCtr.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaOfb.X86_64", patchList VG.Artifacts.CamelliaOfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5.X86_64", patchList VG.Artifacts.Cast5.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Cbc.X86_64", patchList VG.Artifacts.Cast5Cbc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Cfb.X86_64", patchList VG.Artifacts.Cast5Cfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Ofb.X86_64", patchList VG.Artifacts.Cast5Ofb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.ChaCha20.X86_64", patchList VG.Artifacts.ChaCha20.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.ChaCha20Poly1305.X86_64", patchList VG.Artifacts.ChaCha20Poly1305.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.CmacAes.X86_64", patchList VG.Artifacts.CmacAes.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.CmacTripleDes.X86_64", patchList VG.Artifacts.CmacTripleDes.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Ct.X86_64", patchList VG.Artifacts.Ct.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Dsa.X86_64", patchList VG.Artifacts.Dsa.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP224r1.X86_64", patchList VG.Artifacts.EcBrainpoolP224r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP256r1.X86_64", patchList VG.Artifacts.EcBrainpoolP256r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP320r1.X86_64", patchList VG.Artifacts.EcBrainpoolP320r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP384r1.X86_64", patchList VG.Artifacts.EcBrainpoolP384r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP512r1.X86_64", patchList VG.Artifacts.EcBrainpoolP512r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP192.X86_64", patchList VG.Artifacts.EcP192.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP224.X86_64", patchList VG.Artifacts.EcP224.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP256.X86_64", patchList VG.Artifacts.EcP256.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP384.X86_64", patchList VG.Artifacts.EcP384.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcP521.X86_64", patchList VG.Artifacts.EcP521.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcSecp256k1.X86_64", patchList VG.Artifacts.EcSecp256k1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP224r1.X86_64", patchList VG.Artifacts.EcdhBrainpoolP224r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP256r1.X86_64", patchList VG.Artifacts.EcdhBrainpoolP256r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP320r1.X86_64", patchList VG.Artifacts.EcdhBrainpoolP320r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP384r1.X86_64", patchList VG.Artifacts.EcdhBrainpoolP384r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP512r1.X86_64", patchList VG.Artifacts.EcdhBrainpoolP512r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP192.X86_64", patchList VG.Artifacts.EcdhP192.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP224.X86_64", patchList VG.Artifacts.EcdhP224.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP256.X86_64", patchList VG.Artifacts.EcdhP256.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP384.X86_64", patchList VG.Artifacts.EcdhP384.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP521.X86_64", patchList VG.Artifacts.EcdhP521.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhSecp256k1.X86_64", patchList VG.Artifacts.EcdhSecp256k1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP224r1.X86_64", patchList VG.Artifacts.EcdsaBrainpoolP224r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP256r1.X86_64", patchList VG.Artifacts.EcdsaBrainpoolP256r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP320r1.X86_64", patchList VG.Artifacts.EcdsaBrainpoolP320r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP384r1.X86_64", patchList VG.Artifacts.EcdsaBrainpoolP384r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP512r1.X86_64", patchList VG.Artifacts.EcdsaBrainpoolP512r1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP192.X86_64", patchList VG.Artifacts.EcdsaP192.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP224.X86_64", patchList VG.Artifacts.EcdsaP224.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP256.X86_64", patchList VG.Artifacts.EcdsaP256.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP384.X86_64", patchList VG.Artifacts.EcdsaP384.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP521.X86_64", patchList VG.Artifacts.EcdsaP521.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaSecp256k1.X86_64", patchList VG.Artifacts.EcdsaSecp256k1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Ed25519.X86_64", patchList VG.Artifacts.Ed25519.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Ed448.X86_64", patchList VG.Artifacts.Ed448.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Ffdh.X86_64", patchList VG.Artifacts.Ffdh.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Hkdf.X86_64", patchList VG.Artifacts.Hkdf.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacMd5.X86_64", patchList VG.Artifacts.HmacMd5.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha1.X86_64", patchList VG.Artifacts.HmacSha1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha224.X86_64", patchList VG.Artifacts.HmacSha224.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha256.X86_64", patchList VG.Artifacts.HmacSha256.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha384.X86_64", patchList VG.Artifacts.HmacSha384.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512.X86_64", patchList VG.Artifacts.HmacSha512.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512_224.X86_64", patchList VG.Artifacts.HmacSha512_224.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512_256.X86_64", patchList VG.Artifacts.HmacSha512_256.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Idea.X86_64", patchList VG.Artifacts.Idea.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaCbc.X86_64", patchList VG.Artifacts.IdeaCbc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaCfb.X86_64", patchList VG.Artifacts.IdeaCfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaOfb.X86_64", patchList VG.Artifacts.IdeaOfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Mcdt.X86_64", patchList VG.Artifacts.Mcdt.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Md5.X86_64", patchList VG.Artifacts.Md5.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.MlDsa.X86_64", patchList VG.Artifacts.MlDsa.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.MlKem.X86_64", patchList VG.Artifacts.MlKem.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Md5.X86_64", patchList VG.Artifacts.Pbkdf2Md5.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha1.X86_64", patchList VG.Artifacts.Pbkdf2Sha1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha224.X86_64", patchList VG.Artifacts.Pbkdf2Sha224.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha256.X86_64", patchList VG.Artifacts.Pbkdf2Sha256.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha384.X86_64", patchList VG.Artifacts.Pbkdf2Sha384.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512.X86_64", patchList VG.Artifacts.Pbkdf2Sha512.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512_224.X86_64", patchList VG.Artifacts.Pbkdf2Sha512_224.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512_256.X86_64", patchList VG.Artifacts.Pbkdf2Sha512_256.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Poly1305.X86_64", patchList VG.Artifacts.Poly1305.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Rc2.X86_64", patchList VG.Artifacts.Rc2.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Rc4.X86_64", patchList VG.Artifacts.Rc4.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Rsa.X86_64", patchList VG.Artifacts.Rsa.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaKeyGen.X86_64", patchList VG.Artifacts.RsaKeyGen.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaOaep.X86_64", patchList VG.Artifacts.RsaOaep.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPkcs1Enc.X86_64", patchList VG.Artifacts.RsaPkcs1Enc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPkcs1Sig.X86_64", patchList VG.Artifacts.RsaPkcs1Sig.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPss.X86_64", patchList VG.Artifacts.RsaPss.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Scrypt.X86_64", patchList VG.Artifacts.Scrypt.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Seed.X86_64", patchList VG.Artifacts.Seed.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedCbc.X86_64", patchList VG.Artifacts.SeedCbc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedCfb.X86_64", patchList VG.Artifacts.SeedCfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.SeedOfb.X86_64", patchList VG.Artifacts.SeedOfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Selftest.X86_64", patchList VG.Artifacts.Selftest.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha1.X86_64", patchList VG.Artifacts.Sha1.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha256.X86_64", patchList VG.Artifacts.Sha256.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha3.X86_64", patchList VG.Artifacts.Sha3.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sha512.X86_64", patchList VG.Artifacts.Sha512.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm3.X86_64", patchList VG.Artifacts.Sm3.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4.X86_64", patchList VG.Artifacts.Sm4.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Cbc.X86_64", patchList VG.Artifacts.Sm4Cbc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Cfb.X86_64", patchList VG.Artifacts.Sm4Cfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Ctr.X86_64", patchList VG.Artifacts.Sm4Ctr.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Gcm.X86_64", patchList VG.Artifacts.Sm4Gcm.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Ofb.X86_64", patchList VG.Artifacts.Sm4Ofb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDes.X86_64", patchList VG.Artifacts.TripleDes.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCbc.X86_64", patchList VG.Artifacts.TripleDesCbc.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCfb.X86_64", patchList VG.Artifacts.TripleDesCfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCfb8.X86_64", patchList VG.Artifacts.TripleDesCfb8.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesOfb.X86_64", patchList VG.Artifacts.TripleDesOfb.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.X25519.X86_64", patchList VG.Artifacts.X25519.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.X448.X86_64", patchList VG.Artifacts.X448.X86_64.artifacts),
    ("VerifiedGarbage.Artifacts.Zeroize.X86_64", patchList VG.Artifacts.Zeroize.X86_64.artifacts)]]

end VG.BenchEmit

def main (args : List String) : IO UInt32 := VG.Emit.run VG.BenchEmit.all [] args
