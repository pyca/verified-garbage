import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Impl.Ed25519.AArch64.FixedBase
import VerifiedGarbage.Impl.Ed25519.AArch64.VerifyWindow
import VerifiedGarbage.Impl.Ed25519.X86_64.CombTable
import VerifiedGarbage.Impl.CallLink.AArch64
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

/-! Bench-only prototype emitter: every AArch64 artifact, with `vg_ed25519_comb` replaced by
x86-64's comb shape (26 tables of 16 entries, five-bit digits, odd digits, five doublings, even
digits). Unverified; never merged. -/

namespace VG.BenchEmit
open VG VG.AArch64 VG.Impl.Ed25519.AArch64

/-- Byte of the workspace from which on the scalar's bits are, one to a byte. -/
def BIT : Nat := 1024

/-- The bits of the 64 nibbles at `NIB` to bytes `BIT …`, with 1 in `x11`. -/
def bitsBody : List Instr :=
  [.add .x .x4 .x0 .x2, .ldrb .x3 .x4 NIB, .lsl .x .x6 .x2 2, .add .x .x5 .x0 .x6] ++
  (List.range 4).flatMap (fun k =>
    [.lsr .x .x7 .x3 k, .logic .and .x .x7 .x7 .x11, .strb .x7 .x5 (BIT + k)]) ++
  [.addImm .x .x2 .x2 1, .subImm .x .x8 .x2 64]

/-- The chunk of five bits from bit `x19` into `x8` (magnitude of `n - 16`), its sign's mask
into `x9`; zero in `x10`. -/
def digit5 : List Instr :=
  [.add .x .x8 .x0 .x19, .ldrb .x9 .x8 (BIT + 4)] ++
  ([3, 2, 1, 0].flatMap fun k => [.ldrb .x2 .x8 (BIT + k), .add .x .x9 .x9 .x9, .add .x .x9 .x9 .x2]) ++
  [mov .x8 .x9, .subImm .x .x8 .x8 16, .lsr .x .x9 .x8 63,
    .sub .x .x9 .x10 .x9, .logic .eor .x .x8 .x8 .x9, .sub .x .x8 .x8 .x9]

/-- The entry of the magnitude in `x8` of the table at `x1` (16 candidates), x1 moved on. -/
def select16 : List Instr := selectInit ++ (List.range 16).flatMap fun _ => selectEntry

/-- One step, a function: digit at bit `x19`, its entry of the table at `x1`, added. -/
def stepFn : Prog isa :=
  .block (digit5 ++ select16 ++ negT ++ negateRegs ++ entryStore ++ addEntry.flatten ++ [.movz .w .x10 0 0])

def step : Prog isa := VG.Impl.CallLink.AArch64.viaVec .v1 "vg_ed25519_comb_step" stepFn

/-- Slots 0–3 = `combStart b` for bit 255 `b` (its byte at `BIT + 255`); slots 17–20 temporary. -/
def startSel : List Instr :=
  constPoint (VG.Impl.Ed25519.X86_64.combStart false) ++
  fieldCode [.const 17 (VG.Impl.Ed25519.X86_64.combStart true).X, .const 18 (VG.Impl.Ed25519.X86_64.combStart true).Y,
    .const 19 (VG.Impl.Ed25519.X86_64.combStart true).Z, .const 20 (VG.Impl.Ed25519.X86_64.combStart true).T] ++
  [.ldrb .x2 .x0 (BIT + 255), .tst .x .x2 .x2] ++
  (List.range 4).flatMap fun i => (List.range 4).flatMap fun w =>
    [.ldr .x .x4 .x0 (64 + 32 * i + 8 * w), .ldr .x .x5 .x0 (64 + 32 * (17 + i) + 8 * w),
      .cselc .x .x4 .x5 .x4 .ne, .str .x .x4 .x0 (64 + 32 * i + 8 * w)]

def combFn' : Prog isa :=
  .seq (.block [.movz .w .x11 1 0, .movz .w .x2 0 0]) <|
  .seq (.loop (.block bitsBody) (.nonzero .x .x8)) <|
  .seq (.block (startSel ++ [.movz .w .x10 0 0, .adrSym .x1 "VG_ED25519_COMB", .movz .w .x19 5 0])) <|
  .seq (.loop (.seq step (.block [.addImm .x .x19 .x19 10, .subImm .x .x8 .x19 255])) (.nonzero .x .x8)) <|
  .seq (.block [.movz .w .x19 5 0]) <|
  .seq (.loop (.block (fieldCode (dblOps true) ++ [.subImm .x .x19 .x19 1])) (.nonzero .x .x19)) <|
  .seq (.block [.movz .w .x10 0 0, .adrSym .x1 "VG_ED25519_COMB", .movz .w .x19 0 0]) <|
  .loop (.seq step (.block [.addImm .x .x19 .x19 10, .subImm .x .x8 .x19 260])) (.nonzero .x .x8)

def subst : Prog isa → Prog isa
  | .call f b => if f == "vg_ed25519_comb" then .call f combFn' else .call f (subst b)
  | .seq a b => .seq (subst a) (subst b)
  | .loop b c => .loop (subst b) c
  | .ite c a b => .ite c (subst a) (subst b)
  | .frame u b o => .frame u (subst b) o
  | p => p

def hasMB : Prog isa → Bool
  | .call f b => f == "vg_ed25519_comb" || hasMB b
  | .seq a b => hasMB a || hasMB b
  | .loop b _ => hasMB b
  | .ite _ a b => hasMB a || hasMB b
  | .frame _ b _ => hasMB b
  | _ => false

def newConsts (cs : List (String × List (BitVec 64))) : List (String × List (BitVec 64)) :=
  cs.map fun (n, ws) => if n == "VG_ED25519_COMB" then (n, VG.Impl.Ed25519.X86_64.combTblWords) else (n, ws)

def patch (a : Artifact AArch64.target) : Artifact AArch64.target :=
  if hasMB a.code then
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
