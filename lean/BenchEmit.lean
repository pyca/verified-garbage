import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Impl.Ecdsa.AArch64.CombZ
import VerifiedGarbage.Impl.P224.HComb2Table
import VerifiedGarbage.Impl.Weierstrass.AArch64.Forward
import VerifiedGarbage.Impl.Ecdsa.Verify.P224.AArch64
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

/-! Bench-only prototype emitter: every AArch64 artifact, with P-224's `[k]G` replaced by the
XYZZ comb of 18×6+4 over `hcomb2` with the `[1235]G` fix. Unverified; never merged. -/

namespace VG.BenchEmit
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Mont.AArch64

/-- 0: plain field programs (`fprogB`, as `CombZ`); 1: forwarded blocks. -/
def CALLED : Nat := 1
/-- 0: verify calls the comb function (constant time); 1: verify's own comb, public selection. -/
def VPUB : Nat := 0

def p224z : Cfg := { p224 with tbl := VG.Impl.P224.hcomb2, start := (0, 0) }



def fwdL (M : VG.Impl.Mont.Mod) (ops : List FOp) : List Instr := Forward.optimize (fprog M ops)
/-- Products by calls of `vg_p224_mul4_mod_p`, link in lane 0 of `v29`. -/
def called (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa :=
  if CALLED = 1 then fprogL paddP224.mul M ops .v29 0 else .block (fwdL M ops)

section
variable (K : TCombCfg)

def selSetupAt (r : Reg) : List Instr :=
  [.adrSym r K.tsym, .movz .x .x17 (BitVec.ofNat 16 K.tblBytes) 0, .mul .x .x17 .x19 .x17, .add .x r r .x17]

/-- The shared function: `A += E` woven with the selection from the table at `x21`. -/
def maddFn : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30)]) <|
  .seq (.call "vg_p224_comb_madd"
    (.block (Impl.Weave.weave (fwdL K.M (maddZIP K.S K.A K.E K.zzz)) (K.selPass 0 K.M.n .x21))))
    (.block [.umov .x .x30 .v29 0])

def storeAt (o : Nat) : List Instr :=
  selStore K.M.n 0 (K.M.n / 2) o ++ selStore K.M.n (K.M.n / 2) (K.M.n / 2) (o + 8 * K.M.n)

/-- With comb `x19`'s entry in `E`: `x19 -= 1`, its digit, selection woven with `A += E`,
then stored to `E` and negated. -/
def stepW (s i : Nat) : Prog isa :=
  .seq (.block ([.subImm .x .x19 .x19 1] ++ K.hdigit s i ++ selSetupAt K .x21 ++ [.movz .x .x5 1 0] ++
    selBcast)) <|
  .seq (maddFn K) <|
  .block (storeAt K K.E.x ++ K.hnegY s i)

/-- Round `i`'s full combs: comb `J/s - 1`'s entry already in `E` (negated), the loop down to
comb 0's entry in `E`, then comb 0's addition (its woven selection unused). -/
def fullW (s i : Nat) : Prog isa :=
  .seq (.loop (stepW K s i) (.nonzero .x .x19)) (maddFn K)

/-- Top entry of round `i` in `E`, then `A += E` woven with comb `J/s - 1`'s selection. -/
def topW (s t i : Nat) : Prog isa :=
  .seq (K.topEntry s t i) <|
  .seq (.block ([.movz .x .x19 (BitVec.ofNat 16 (K.J / s - 1)) 0] ++ K.hdigit s i ++ selSetupAt K .x21 ++
    [.movz .x .x5 1 0] ++ selBcast)) <|
  .seq (maddFn K) <|
  .block (storeAt K K.E.x ++ K.hnegY s i)

def roundsW (s t : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (called K.M (dblZAIP K.S K.A K.zzz)) <| .seq (topW K s t i) <|
      .seq (fullW K s i) (roundsW s t i)

def combW (s t : Nat) : Prog isa :=
  .seq (K.topEntry s t (s - 1)) <|
  .seq (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.zzz K.E.z)) <|
  .seq (.block ([.movz .x .x19 (BitVec.ofNat 16 (K.J / s - 1)) 0] ++ K.hdigit s (s - 1))) <|
  .seq K.selectL <| .seq (.block (K.hnegY s (s - 1))) <|
  .seq (fullW K s (s - 1)) <|
  .seq (roundsW K s t (s - 1)) <|
  .seq (called K.M (ztohIP K.A K.zzz)) (.block K.outFix)
end

/-- `d` all ones iff the `n` words at `src` are `v`. -/
def eqMask (c : Cfg) (src v : Nat) (d : Reg) : List Instr :=
  [.movz .x .x5 0 0] ++ (List.range c.n).flatMap (fun j =>
    [ld .x2 (c.sl src + 8 * j)] ++ const64 .x4 (wordOf v j) ++
      [.logic .eor .x .x2 .x2 .x4, .logic .orr .x .x5 .x5 .x2]) ++
  [zero7, .subs .x .x16 .x7 .x5, .sbc .x .x3 .x7 .x7, .subImm .x .x4 .x7 1, .logic .eor .x d .x3 .x4]

def fix (c : Cfg) (src e x y : Nat) : List Instr :=
  eqMask c src e .x8 ++ eqMask c src (c.C.n - e) .x9 ++
  setConst c.n (c.sl DX) (c.mont x) ++ setConst c.n (c.sl DY) (c.mont y) ++
  setConst c.n (c.sl DZ) (c.mont (c.C.p - y)) ++ setConst c.n (c.sl TX) (c.mont 1) ++
  [.addImm .x .x3 .x9 0] ++ sel c.n (c.sl DY) (c.sl DY) (c.sl DZ) ++
  [.logic .orr .x .x3 .x8 .x9] ++
  sel c.n (c.sl RX) (c.sl RX) (c.sl DX) ++ sel c.n (c.sl RY) (c.sl RY) (c.sl DY) ++
  sel c.n (c.sl RZ) (c.sl RZ) (c.sl TX)

def combZF (c : Cfg) (src : Nat) (pub : Bool) (nf t : Nat) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n (c.sl src) (c.sl T0) (Impl.Ecdsa.AArch64.CombZ.c0 c nf t))) <|
  .seq (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) <|
  .seq (combW (Impl.Ecdsa.AArch64.CombZ.cfgZ c nf) 2 t) <|
  .block (fix c src 1235 VG.Impl.P224.hcomb2G1235.1 VG.Impl.P224.hcomb2G1235.2)

def newBody : Prog isa := Impl.Ecdsa.AArch64.combFn (.lane .v29) (combZF p224z XM false 18 4)

def callNew : Prog isa :=
  .seq (.block (copy 4 (p224z.sl XM) (p224z.sl K))) (.call "vg_p224_comb" newBody)

def gMulV : Prog isa :=
  if VPUB = 1 then combZF p224z XM true 18 4 else .call "vg_p224_comb" newBody

def verifyNew : Prog isa :=
  Impl.Scrub.AArch64.scrubAll 80 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
      .x16, .x17],
     [.v28, .v29, .v31],
     []⟩
    (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P224.inst.curve.len false
      (Impl.Ecdsa.Verify.AArch64.Cfg.verifyWithWindow Impl.Ecdsa.AArch64.p224 gMulV
        Impl.Ecdsa.AArch64.windowCallP224))

def subst : Prog isa → Prog isa
  | .call f b => if f == "vg_p224_comb" then callNew else .call f (subst b)
  | .seq a b => .seq (subst a) (subst b)
  | .loop b c => .loop (subst b) c
  | .ite c a b => .ite c (subst a) (subst b)
  | .frame u b o => .frame u (subst b) o
  | p => p

def hasComb : Prog isa → Bool
  | .call f b => f == "vg_p224_comb" || hasComb b
  | .seq a b => hasComb a || hasComb b
  | .loop b _ => hasComb b
  | .ite _ a b => hasComb a || hasComb b
  | .frame _ b _ => hasComb b
  | _ => false

def newConsts (cs : List (String × List (BitVec 64))) : List (String × List (BitVec 64)) :=
  cs.map fun (n, ws) => if n == "VG_P224_HCOMB" then (n, p224z.combWords) else (n, ws)

def isVerify (a : Artifact AArch64.target) : Bool := a.name == "vg_ecdsa_p224_verify"

def patch (a : Artifact AArch64.target) : Artifact AArch64.target :=
  if hasComb a.code || isVerify a then
    { a with
      code := if isVerify a then verifyNew else subst a.code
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

