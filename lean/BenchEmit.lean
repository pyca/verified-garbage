import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralMul
import VerifiedGarbage.Impl.Ecdsa.P192.AArch64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.AArch64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.AArch64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.AArch64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.AArch64
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.AArch64
import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
import VerifiedGarbage.Impl.Weierstrass.AArch64.Window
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

/-! Bench prototype (unverified): AArch64 `vg_<curve>_mul` of the general complete
ladder (`GeneralMul`: P-192 and the Brainpool curves) by signed 4-bit windows whose
additions and doublings are all calls of the curve's `vg_<curve>_verify_add`. Never merged. -/

namespace VG.BenchEmit
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64

/-! ## Shared helpers: `x3 = n` words, leaf, never touch `x19`. -/

/-- `d = x0 + 64 + 8 n i` (slot `i`), through `x9`. -/
def slotA (d : Reg) (i : Nat) : List Instr :=
  [.movz .x .x9 (BitVec.ofNat 16 (8 * i)) 0, .mul .x .x9 .x3 .x9, .add .x d .x0 .x9, .addImm .x d d 64]
/-- `x10 = (3n+1)/2` 16-byte pieces of a point, `x12 = 16 x10` the table's stride. -/
def nqS : List Instr :=
  [.movz .x .x10 3 0, .mul .x .x10 .x3 .x10, .addImm .x .x10 .x10 1, .lsr .x .x10 .x10 1, .lsl .x .x12 .x10 4]
/-- `x13 = x0 + align16 (64 + 360 n)`: the table, past the 45 slots. -/
def tbA : List Instr :=
  [.movz .x .x13 360 0, .mul .x .x13 .x3 .x13, .addImm .x .x13 .x13 79, .lsr .x .x13 .x13 4,
   .lsl .x .x13 .x13 4, .add .x .x13 .x0 .x13]
/-- `[x1] = [x2]`, `x4 ≥ 1` pieces. -/
def qcopy : Prog isa :=
  .loop (.block [.ldrq .v0 .x2 0, .strq .v0 .x1 0, .addImm .x .x1 .x1 16, .addImm .x .x2 .x2 16,
    .subImm .x .x4 .x4 1]) (.nonzero .x .x4)
/-- Copy `x4 ← cnt` pieces from `src` (register) to `dst` (register). -/
def cp (dst src cnt : Reg) : Prog isa :=
  .seq (.block [.addImm .x .x1 dst 0, .addImm .x .x2 src 0, .addImm .x .x4 cnt 0]) qcopy

/-- Entry 0 = O = (0 : 1 : 0), entry 1 = P = (RX : RY : 1), T = R = P. -/
def initB : Prog isa :=
  .seq (.block (nqS ++ tbA ++ [.addImm .x .x11 .x3 1, .lsr .x .x11 .x11 1, .lsl .x .x14 .x3 3] ++
    slotA .x5 ZERO ++ slotA .x6 ONEP ++ slotA .x7 RX ++ slotA .x8 RY ++
    [.add .x .x15 .x13 .x14, .add .x .x16 .x15 .x14])) <|
  .seq (cp .x13 .x5 .x11) <| .seq (cp .x15 .x6 .x11) <| .seq (cp .x16 .x5 .x11) <|
  .seq (.block [.add .x .x13 .x13 .x12, .add .x .x15 .x15 .x12, .add .x .x16 .x16 .x12]) <|
  .seq (cp .x13 .x7 .x11) <| .seq (cp .x15 .x8 .x11) <| .seq (cp .x16 .x6 .x11) <|
  .seq (.block (slotA .x5 TX ++ slotA .x6 RX)) <|
  .seq (cp .x5 .x13 .x10) (cp .x6 .x13 .x10)

/-- Entry `16 - x19` = R. -/
def storeB : Prog isa :=
  .seq (.block (nqS ++ tbA ++ slotA .x6 RX ++
    [.movz .x .x5 16 0, .sub .x .x5 .x5 .x19, .mul .x .x5 .x5 .x12, .add .x .x13 .x13 .x5])) (cp .x13 .x6 .x10)

/-- T = R. -/
def dblB : Prog isa := .seq (.block (nqS ++ slotA .x5 TX ++ slotA .x6 RX)) (cp .x5 .x6 .x10)

/-- R = O (entry 0). -/
def setOB : Prog isa := .seq (.block (nqS ++ tbA ++ slotA .x6 RX)) (cp .x6 .x13 .x10)

/-- T = entry `nibble j` (j in `x2`) of `K`, in constant time over the 16 entries. -/
def selectB : Prog isa :=
  .seq (.block (slotA .x5 K ++
    [.lsr .x .x6 .x2 1, .add .x .x5 .x5 .x6, .ldrb .x7 .x5 0,
     .movz .x .x9 15 0, .logic .and .x .x6 .x7 .x9, .lsr .x .x7 .x7 4,
     .lsl .x .x8 .x2 63, .lsr .x .x8 .x8 63, .movz .x .x9 0 0, .sub .x .x8 .x9 .x8,
     .logic .eor .x .x7 .x7 .x6, .logic .and .x .x7 .x7 .x8, .logic .eor .x .x6 .x6 .x7,
     .vop (.dup .d2 .v19 .x6), .movz .x .x9 1 0, .vop (.dup .d2 .v28 .x9)] ++
    nqS ++ tbA ++ slotA .x14 TX)) <|
  .loop (.seq (.block [.vop (.movi0 .v16), .vop (.movi0 .v0), .addImm .x .x8 .x13 0, .movz .x .x17 16 0])
      (.seq (.loop (.block [.vop (.cmeq .d2 .v17 .v16 .v19), .ldrq .v1 .x8 0, .vop (.bsel .bit .v0 .v1 .v17),
          .add .x .x8 .x8 .x12, .vop (.add .d2 .v16 .v16 .v28), .subImm .x .x17 .x17 1]) (.nonzero .x .x17))
        (.block [.strq .v0 .x14 0, .addImm .x .x14 .x14 16, .addImm .x .x13 .x13 16, .subImm .x .x10 .x10 1])))
    (.nonzero .x .x10)

def hInit : Prog isa := .call "vg_ecw_init" initB
def hStore : Prog isa := .call "vg_ecw_store" storeB
def hDbl : Prog isa := .call "vg_ecw_dbl" dblB
def hSetO : Prog isa := .call "vg_ecw_set_o" setOB
def hSelect : Prog isa := .call "vg_ecw_select" selectB

section
variable (c : Cfg)

def addRT : Prog isa := VG.Impl.Ecdsa.Verify.AArch64.GeneralSum.sum c
def setN : Instr := .movz .x .x3 (BitVec.ofNat 16 c.n) 0

def mulBodyW : Prog isa :=
  .seq (.block [setN c]) <| .seq hInit <|
  .seq (.block [.movz .x .x19 14 0]) <|
  .seq (.loop (.seq (addRT c) (.seq (.block [setN c]) (.seq hStore (.block [decCounter])))) (.nonzero .x .x19)) <|
  .seq (.block [setN c]) <| .seq hSetO <|
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 (16 * c.n)) 0]) <|
  .loop (.seq (.block [decCounter, .movz .x .x2 4 2, .add .x .x19 .x19 .x2]) <|
      .seq (.loop (.seq (.block [setN c]) (.seq hDbl (.seq (addRT c)
          (.block [.movz .x .x2 1 2, .sub .x .x19 .x19 .x2, .lsr .x .x2 .x19 32])))) (.nonzero .x .x2)) <|
      .seq (.block [setN c, .addImm .x .x2 .x19 0]) (.seq hSelect (addRT c)))
    (.nonzero .x .x19)

def mulFnW : Prog isa :=
  let kept := VG.Impl.Ecdsa.Verify.AArch64.GeneralMul.kept c
  .seq (.block (stAll kept (c.sl EXPN))) (.seq (mulBodyW c) (.block (ldAll kept (c.sl EXPN))))
end

def curves : List (String × Cfg) :=
  [("vg_p192_mul", p192), ("vg_brainpoolp224r1_mul", brainpoolp224r1),
   ("vg_brainpoolp256r1_mul", brainpoolp256r1), ("vg_brainpoolp320r1_mul", brainpoolp320r1),
   ("vg_brainpoolp384r1_mul", brainpoolp384r1), ("vg_brainpoolp512r1_mul", brainpoolp512r1)]

def lookup (f : String) : Option Cfg := (curves.find? (·.1 == f)).map (·.2)

def subst : Prog isa → Prog isa
  | .call f b => match lookup f with | some c => .call f (mulFnW c) | none => .call f (subst b)
  | .seq a b => .seq (subst a) (subst b)
  | .loop b c => .loop (subst b) c
  | .ite c a b => .ite c (subst a) (subst b)
  | .frame u b o => .frame u (subst b) o
  | p => p

def hasMB : Prog isa → Bool
  | .call f b => (lookup f).isSome || hasMB b
  | .seq a b => hasMB a || hasMB b
  | .loop b _ => hasMB b
  | .ite _ a b => hasMB a || hasMB b
  | .frame _ b _ => hasMB b
  | _ => false

def patch (a : Artifact AArch64.target) : Artifact AArch64.target :=
  if hasMB a.code then
    { a with
      code := subst a.code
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
