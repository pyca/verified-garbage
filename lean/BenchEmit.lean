import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.PPC64LE.Print
import VerifiedGarbage.Impl.Ecdsa.P192.PPC64LE
import VerifiedGarbage.Impl.Ecdsa.PPC64LE.Window
import VerifiedGarbage.Impl.Weierstrass.PPC64LE.LadderP
import VerifiedGarbage.Artifacts.Aes.PPC64LE
import VerifiedGarbage.Artifacts.AesCbc.PPC64LE
import VerifiedGarbage.Artifacts.AesCcm.PPC64LE
import VerifiedGarbage.Artifacts.AesCfb.PPC64LE
import VerifiedGarbage.Artifacts.AesCfb8.PPC64LE
import VerifiedGarbage.Artifacts.AesCtr.PPC64LE
import VerifiedGarbage.Artifacts.AesEcb.PPC64LE
import VerifiedGarbage.Artifacts.AesGcm.PPC64LE
import VerifiedGarbage.Artifacts.AesGcmSiv.PPC64LE
import VerifiedGarbage.Artifacts.AesOcb.PPC64LE
import VerifiedGarbage.Artifacts.AesOfb.PPC64LE
import VerifiedGarbage.Artifacts.AesSiv.PPC64LE
import VerifiedGarbage.Artifacts.AesXts.PPC64LE
import VerifiedGarbage.Artifacts.Argon2.PPC64LE
import VerifiedGarbage.Artifacts.Blake2b.PPC64LE
import VerifiedGarbage.Artifacts.Blake2s.PPC64LE
import VerifiedGarbage.Artifacts.Blowfish.PPC64LE
import VerifiedGarbage.Artifacts.BlowfishCbc.PPC64LE
import VerifiedGarbage.Artifacts.BlowfishCfb.PPC64LE
import VerifiedGarbage.Artifacts.BlowfishOfb.PPC64LE
import VerifiedGarbage.Artifacts.Camellia.PPC64LE
import VerifiedGarbage.Artifacts.CamelliaCbc.PPC64LE
import VerifiedGarbage.Artifacts.CamelliaCfb.PPC64LE
import VerifiedGarbage.Artifacts.CamelliaCtr.PPC64LE
import VerifiedGarbage.Artifacts.CamelliaOfb.PPC64LE
import VerifiedGarbage.Artifacts.Cast5.PPC64LE
import VerifiedGarbage.Artifacts.Cast5Cbc.PPC64LE
import VerifiedGarbage.Artifacts.Cast5Cfb.PPC64LE
import VerifiedGarbage.Artifacts.Cast5Ofb.PPC64LE
import VerifiedGarbage.Artifacts.ChaCha20.PPC64LE
import VerifiedGarbage.Artifacts.ChaCha20Poly1305.PPC64LE
import VerifiedGarbage.Artifacts.CmacAes.PPC64LE
import VerifiedGarbage.Artifacts.CmacTripleDes.PPC64LE
import VerifiedGarbage.Artifacts.Ct.PPC64LE
import VerifiedGarbage.Artifacts.Dsa.PPC64LE
import VerifiedGarbage.Artifacts.EcBrainpoolP224r1.PPC64LE
import VerifiedGarbage.Artifacts.EcBrainpoolP256r1.PPC64LE
import VerifiedGarbage.Artifacts.EcBrainpoolP320r1.PPC64LE
import VerifiedGarbage.Artifacts.EcBrainpoolP384r1.PPC64LE
import VerifiedGarbage.Artifacts.EcBrainpoolP512r1.PPC64LE
import VerifiedGarbage.Artifacts.EcP192.PPC64LE
import VerifiedGarbage.Artifacts.EcP224.PPC64LE
import VerifiedGarbage.Artifacts.EcP256.PPC64LE
import VerifiedGarbage.Artifacts.EcP384.PPC64LE
import VerifiedGarbage.Artifacts.EcP521.PPC64LE
import VerifiedGarbage.Artifacts.EcSecp256k1.PPC64LE
import VerifiedGarbage.Artifacts.EcdhBrainpoolP224r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdhBrainpoolP256r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdhBrainpoolP320r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdhBrainpoolP384r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdhBrainpoolP512r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdhP192.PPC64LE
import VerifiedGarbage.Artifacts.EcdhP224.PPC64LE
import VerifiedGarbage.Artifacts.EcdhP256.PPC64LE
import VerifiedGarbage.Artifacts.EcdhP384.PPC64LE
import VerifiedGarbage.Artifacts.EcdhP521.PPC64LE
import VerifiedGarbage.Artifacts.EcdhSecp256k1.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP224r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP256r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP320r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP384r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaBrainpoolP512r1.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaP192.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaP224.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaP256.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaP384.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaP521.PPC64LE
import VerifiedGarbage.Artifacts.EcdsaSecp256k1.PPC64LE
import VerifiedGarbage.Artifacts.Ed25519.PPC64LE
import VerifiedGarbage.Artifacts.Ed448.PPC64LE
import VerifiedGarbage.Artifacts.Ffdh.PPC64LE
import VerifiedGarbage.Artifacts.Hkdf.PPC64LE
import VerifiedGarbage.Artifacts.HmacMd5.PPC64LE
import VerifiedGarbage.Artifacts.HmacSha1.PPC64LE
import VerifiedGarbage.Artifacts.HmacSha224.PPC64LE
import VerifiedGarbage.Artifacts.HmacSha256.PPC64LE
import VerifiedGarbage.Artifacts.HmacSha384.PPC64LE
import VerifiedGarbage.Artifacts.HmacSha512.PPC64LE
import VerifiedGarbage.Artifacts.HmacSha512_224.PPC64LE
import VerifiedGarbage.Artifacts.HmacSha512_256.PPC64LE
import VerifiedGarbage.Artifacts.Idea.PPC64LE
import VerifiedGarbage.Artifacts.IdeaCbc.PPC64LE
import VerifiedGarbage.Artifacts.IdeaCfb.PPC64LE
import VerifiedGarbage.Artifacts.IdeaOfb.PPC64LE
import VerifiedGarbage.Artifacts.Md5.PPC64LE
import VerifiedGarbage.Artifacts.MlDsa.PPC64LE
import VerifiedGarbage.Artifacts.MlKem.PPC64LE
import VerifiedGarbage.Artifacts.Pbkdf2Md5.PPC64LE
import VerifiedGarbage.Artifacts.Pbkdf2Sha1.PPC64LE
import VerifiedGarbage.Artifacts.Pbkdf2Sha224.PPC64LE
import VerifiedGarbage.Artifacts.Pbkdf2Sha256.PPC64LE
import VerifiedGarbage.Artifacts.Pbkdf2Sha384.PPC64LE
import VerifiedGarbage.Artifacts.Pbkdf2Sha512.PPC64LE
import VerifiedGarbage.Artifacts.Pbkdf2Sha512_224.PPC64LE
import VerifiedGarbage.Artifacts.Pbkdf2Sha512_256.PPC64LE
import VerifiedGarbage.Artifacts.Poly1305.PPC64LE
import VerifiedGarbage.Artifacts.Rc2.PPC64LE
import VerifiedGarbage.Artifacts.Rc4.PPC64LE
import VerifiedGarbage.Artifacts.Rsa.PPC64LE
import VerifiedGarbage.Artifacts.RsaKeyGen.PPC64LE
import VerifiedGarbage.Artifacts.RsaOaep.PPC64LE
import VerifiedGarbage.Artifacts.RsaPkcs1Enc.PPC64LE
import VerifiedGarbage.Artifacts.RsaPkcs1Sig.PPC64LE
import VerifiedGarbage.Artifacts.RsaPss.PPC64LE
import VerifiedGarbage.Artifacts.Scrypt.PPC64LE
import VerifiedGarbage.Artifacts.Seed.PPC64LE
import VerifiedGarbage.Artifacts.SeedCbc.PPC64LE
import VerifiedGarbage.Artifacts.SeedCfb.PPC64LE
import VerifiedGarbage.Artifacts.SeedOfb.PPC64LE
import VerifiedGarbage.Artifacts.Sha1.PPC64LE
import VerifiedGarbage.Artifacts.Sha256.PPC64LE
import VerifiedGarbage.Artifacts.Sha3.PPC64LE
import VerifiedGarbage.Artifacts.Sha512.PPC64LE
import VerifiedGarbage.Artifacts.Sm3.PPC64LE
import VerifiedGarbage.Artifacts.Sm4.PPC64LE
import VerifiedGarbage.Artifacts.Sm4Cbc.PPC64LE
import VerifiedGarbage.Artifacts.Sm4Cfb.PPC64LE
import VerifiedGarbage.Artifacts.Sm4Ctr.PPC64LE
import VerifiedGarbage.Artifacts.Sm4Gcm.PPC64LE
import VerifiedGarbage.Artifacts.Sm4Ofb.PPC64LE
import VerifiedGarbage.Artifacts.TripleDes.PPC64LE
import VerifiedGarbage.Artifacts.TripleDesCbc.PPC64LE
import VerifiedGarbage.Artifacts.TripleDesCfb.PPC64LE
import VerifiedGarbage.Artifacts.TripleDesCfb8.PPC64LE
import VerifiedGarbage.Artifacts.TripleDesOfb.PPC64LE
import VerifiedGarbage.Artifacts.X25519.PPC64LE
import VerifiedGarbage.Artifacts.X448.PPC64LE
import VerifiedGarbage.Artifacts.Zeroize.PPC64LE

/-! Bench prototype (unverified): P-192 on PPC64LE with the inline ladder of ECDH,
the public key and signing replaced by calls of one `vg_p192_windows`: four-bit
windows over a table of `[e]P`, `e < 16`, its additions and doublings calls of the
existing `vg_p192_point_add`/`_double`, the entry selected by a loop over the table.
Verification (the joint ladder) is unchanged. Never merged. -/

namespace VG.BenchEmit
open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Ecdsa.PPC64LE

def c : Cfg := p192
def nn : Nat := 3
def Pp : Pt := Point.ptAt nn (Impl.Weierstrass.Point.pAt nn)
def Qp : Pt := Point.ptAt nn (Impl.Weierstrass.Point.qAt nn)
def Op : Pt := Point.ptAt nn (Impl.Weierstrass.Point.oAt nn)
def Rp : Pt := c.pt RX RY RZ
def tblAt : Nat := bitsAt nn 3
def eb : Nat := 24 * nn
def entry (e : Nat) : Pt := ⟨tblAt + eb * e, tblAt + eb * e + 8 * nn, tblAt + eb * e + 16 * nn⟩
def cp (o a : Pt) : List Instr := Point.copyPt nn o a
def dbl : Prog isa := Point.ptCall c.SP true
def add : Prog isa := Point.ptCall c.SP false

/-- `O` to the entry at `r5`. -/
def stO : List Instr := (List.range (3 * nn)).flatMap fun i =>
  [.load .d .r4 wb (Op.x + 8 * i), .store .d .r4 .r5 (8 * i)]

def buildBody : Prog isa :=
  .seq (.block [decCounter]) <| .seq add <|
  .block ([.li .r6 eb, .mul .r6 .r6 .r31, .addi .r5 wb (tblAt + eb * 15), .sub .r5 .r5 .r6] ++ stO ++ cp Pp Op)

def build : Prog isa :=
  .seq (.block (cp (entry 0) (c.pt ZERO ONEP ZERO) ++ cp (entry 1) Qp ++ cp Pp Qp ++ [.li .r31 14]))
    (.loop buildBody more)

/-- `Q` = entry `r9`, by a loop over the 16 entries (counter `r8`). -/
def scanBody : List Instr :=
  [.subi .r8 .r8 1, .logic .xor .r10 .r9 .r8, .subi .r10 .r10 1, .lsr .d .r10 .r10 63, .li .r5 0,
    .sub .r10 .r5 .r10, .li .r6 eb, .mul .r6 .r6 .r8, .addi .r5 wb tblAt, .add .r5 .r5 .r6] ++
  (List.range (3 * nn)).flatMap fun i =>
    [.load .d .r4 wb (Qp.x + 8 * i), .load .d .r6 .r5 (8 * i), .logic .xor .r6 .r6 .r4,
      .logic .and .r6 .r6 .r10, .logic .xor .r4 .r4 .r6, .store .d .r4 wb (Qp.x + 8 * i)]

def scan : Prog isa := .seq (.block [.li .r8 16]) (.loop (.block scanBody) (.nonzero .d .r8))

/-- Where `r30` is kept, past `r31`'s and `lr`'s. -/
def at30 : Nat := c.mulAtLr + 8

/-- Four doublings, `P = O` after each (counter `r30`). -/
def quad : Prog isa :=
  .seq (.block [.li .r30 4]) (.loop (.seq (.block [.subi .r30 .r30 1]) (.seq dbl (.block (cp Pp Op)))) (.nonzero .d .r30))

/-- One window, with `R` held in `O`: `P = O`, four doublings, the entry, `O = P + Q`. -/
def step : Prog isa :=
  .seq (.block (decCounter :: cp Pp Op)) <| .seq quad <|
  .seq (.block (Window.Cfg.nibble c)) <| .seq scan add

def body : Prog isa :=
  .seq (.block (copy nn (Impl.Weierstrass.Point.aAt nn) (c.sl AP) ++
    copy nn (Impl.Weierstrass.Point.b3At nn) (c.sl B3P) ++ [.store .d .r30 wb at30])) <|
  .seq build <| .seq (.block (cp Op (c.pt ZERO ONEP ZERO) ++ [.li .r31 (16 * nn)])) <|
  .seq (.loop step more) (.block (cp Rp Op ++ [.load .d .r30 wb at30]))

def win : Prog isa := .call "vg_p192_windows" (c.winFn body)

def callsDbl : Prog isa → Bool
  | .call f _ => f == "vg_p192_point_double"
  | .seq a b => callsDbl a || callsDbl b
  | .ite _ a b => callsDbl a || callsDbl b
  | _ => false

def subst : Prog isa → Prog isa
  | .seq (.block is) (.loop b cnd) =>
      if callsDbl b then .seq (.block (is.take (6 * nn))) win else .seq (.block is) (.loop (subst b) cnd)
  | .loop b cnd => .loop (subst b) cnd
  | .call f b => .call f (subst b)
  | .seq a b => .seq (subst a) (subst b)
  | .ite cnd a b => .ite cnd (subst a) (subst b)
  | .frame u b o => .frame u (subst b) o
  | p => p

def target (a : Artifact PPC64LE.target) : Bool :=
  let nm := a.name
  (nm.startsWith "vg_ecdh_p192" || nm.startsWith "vg_ec_p192" || nm.startsWith "vg_ecdsa_p192") &&
    !((nm.splitOn "verify").length > 1)

def patch (a : Artifact PPC64LE.target) : Artifact PPC64LE.target :=
  if target a then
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

def patchList (l : List (Artifact PPC64LE.target)) : List (Artifact PPC64LE.target) := l.map patch

def all : List TargetArtifacts := [
  TargetArtifacts.of _root_.VG.PPC64LE.target _root_.VG.PPC64LE.emitter [
    ("VerifiedGarbage.Artifacts.Aes.PPC64LE", patchList VG.Artifacts.Aes.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesCbc.PPC64LE", patchList VG.Artifacts.AesCbc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesCcm.PPC64LE", patchList VG.Artifacts.AesCcm.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesCfb.PPC64LE", patchList VG.Artifacts.AesCfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesCfb8.PPC64LE", patchList VG.Artifacts.AesCfb8.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesCtr.PPC64LE", patchList VG.Artifacts.AesCtr.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesEcb.PPC64LE", patchList VG.Artifacts.AesEcb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesGcm.PPC64LE", patchList VG.Artifacts.AesGcm.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesGcmSiv.PPC64LE", patchList VG.Artifacts.AesGcmSiv.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesOcb.PPC64LE", patchList VG.Artifacts.AesOcb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesOfb.PPC64LE", patchList VG.Artifacts.AesOfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesSiv.PPC64LE", patchList VG.Artifacts.AesSiv.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.AesXts.PPC64LE", patchList VG.Artifacts.AesXts.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Argon2.PPC64LE", patchList VG.Artifacts.Argon2.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Blake2b.PPC64LE", patchList VG.Artifacts.Blake2b.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Blake2s.PPC64LE", patchList VG.Artifacts.Blake2s.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Blowfish.PPC64LE", patchList VG.Artifacts.Blowfish.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishCbc.PPC64LE", patchList VG.Artifacts.BlowfishCbc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishCfb.PPC64LE", patchList VG.Artifacts.BlowfishCfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.BlowfishOfb.PPC64LE", patchList VG.Artifacts.BlowfishOfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Camellia.PPC64LE", patchList VG.Artifacts.Camellia.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCbc.PPC64LE", patchList VG.Artifacts.CamelliaCbc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCfb.PPC64LE", patchList VG.Artifacts.CamelliaCfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaCtr.PPC64LE", patchList VG.Artifacts.CamelliaCtr.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.CamelliaOfb.PPC64LE", patchList VG.Artifacts.CamelliaOfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5.PPC64LE", patchList VG.Artifacts.Cast5.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Cbc.PPC64LE", patchList VG.Artifacts.Cast5Cbc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Cfb.PPC64LE", patchList VG.Artifacts.Cast5Cfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Cast5Ofb.PPC64LE", patchList VG.Artifacts.Cast5Ofb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.ChaCha20.PPC64LE", patchList VG.Artifacts.ChaCha20.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.ChaCha20Poly1305.PPC64LE", patchList VG.Artifacts.ChaCha20Poly1305.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.CmacAes.PPC64LE", patchList VG.Artifacts.CmacAes.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.CmacTripleDes.PPC64LE", patchList VG.Artifacts.CmacTripleDes.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Ct.PPC64LE", patchList VG.Artifacts.Ct.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Dsa.PPC64LE", patchList VG.Artifacts.Dsa.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP224r1.PPC64LE", patchList VG.Artifacts.EcBrainpoolP224r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP256r1.PPC64LE", patchList VG.Artifacts.EcBrainpoolP256r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP320r1.PPC64LE", patchList VG.Artifacts.EcBrainpoolP320r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP384r1.PPC64LE", patchList VG.Artifacts.EcBrainpoolP384r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcBrainpoolP512r1.PPC64LE", patchList VG.Artifacts.EcBrainpoolP512r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcP192.PPC64LE", patchList VG.Artifacts.EcP192.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcP224.PPC64LE", patchList VG.Artifacts.EcP224.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcP256.PPC64LE", patchList VG.Artifacts.EcP256.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcP384.PPC64LE", patchList VG.Artifacts.EcP384.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcP521.PPC64LE", patchList VG.Artifacts.EcP521.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcSecp256k1.PPC64LE", patchList VG.Artifacts.EcSecp256k1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP224r1.PPC64LE", patchList VG.Artifacts.EcdhBrainpoolP224r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP256r1.PPC64LE", patchList VG.Artifacts.EcdhBrainpoolP256r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP320r1.PPC64LE", patchList VG.Artifacts.EcdhBrainpoolP320r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP384r1.PPC64LE", patchList VG.Artifacts.EcdhBrainpoolP384r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhBrainpoolP512r1.PPC64LE", patchList VG.Artifacts.EcdhBrainpoolP512r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP192.PPC64LE", patchList VG.Artifacts.EcdhP192.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP224.PPC64LE", patchList VG.Artifacts.EcdhP224.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP256.PPC64LE", patchList VG.Artifacts.EcdhP256.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP384.PPC64LE", patchList VG.Artifacts.EcdhP384.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhP521.PPC64LE", patchList VG.Artifacts.EcdhP521.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdhSecp256k1.PPC64LE", patchList VG.Artifacts.EcdhSecp256k1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP224r1.PPC64LE", patchList VG.Artifacts.EcdsaBrainpoolP224r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP256r1.PPC64LE", patchList VG.Artifacts.EcdsaBrainpoolP256r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP320r1.PPC64LE", patchList VG.Artifacts.EcdsaBrainpoolP320r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP384r1.PPC64LE", patchList VG.Artifacts.EcdsaBrainpoolP384r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaBrainpoolP512r1.PPC64LE", patchList VG.Artifacts.EcdsaBrainpoolP512r1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP192.PPC64LE", patchList VG.Artifacts.EcdsaP192.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP224.PPC64LE", patchList VG.Artifacts.EcdsaP224.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP256.PPC64LE", patchList VG.Artifacts.EcdsaP256.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP384.PPC64LE", patchList VG.Artifacts.EcdsaP384.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP521.PPC64LE", patchList VG.Artifacts.EcdsaP521.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaSecp256k1.PPC64LE", patchList VG.Artifacts.EcdsaSecp256k1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Ed25519.PPC64LE", patchList VG.Artifacts.Ed25519.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Ed448.PPC64LE", patchList VG.Artifacts.Ed448.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Ffdh.PPC64LE", patchList VG.Artifacts.Ffdh.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Hkdf.PPC64LE", patchList VG.Artifacts.Hkdf.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.HmacMd5.PPC64LE", patchList VG.Artifacts.HmacMd5.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha1.PPC64LE", patchList VG.Artifacts.HmacSha1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha224.PPC64LE", patchList VG.Artifacts.HmacSha224.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha256.PPC64LE", patchList VG.Artifacts.HmacSha256.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha384.PPC64LE", patchList VG.Artifacts.HmacSha384.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512.PPC64LE", patchList VG.Artifacts.HmacSha512.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512_224.PPC64LE", patchList VG.Artifacts.HmacSha512_224.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.HmacSha512_256.PPC64LE", patchList VG.Artifacts.HmacSha512_256.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Idea.PPC64LE", patchList VG.Artifacts.Idea.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaCbc.PPC64LE", patchList VG.Artifacts.IdeaCbc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaCfb.PPC64LE", patchList VG.Artifacts.IdeaCfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.IdeaOfb.PPC64LE", patchList VG.Artifacts.IdeaOfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Md5.PPC64LE", patchList VG.Artifacts.Md5.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.MlDsa.PPC64LE", patchList VG.Artifacts.MlDsa.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.MlKem.PPC64LE", patchList VG.Artifacts.MlKem.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Md5.PPC64LE", patchList VG.Artifacts.Pbkdf2Md5.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha1.PPC64LE", patchList VG.Artifacts.Pbkdf2Sha1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha224.PPC64LE", patchList VG.Artifacts.Pbkdf2Sha224.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha256.PPC64LE", patchList VG.Artifacts.Pbkdf2Sha256.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha384.PPC64LE", patchList VG.Artifacts.Pbkdf2Sha384.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512.PPC64LE", patchList VG.Artifacts.Pbkdf2Sha512.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512_224.PPC64LE", patchList VG.Artifacts.Pbkdf2Sha512_224.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Pbkdf2Sha512_256.PPC64LE", patchList VG.Artifacts.Pbkdf2Sha512_256.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Poly1305.PPC64LE", patchList VG.Artifacts.Poly1305.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Rc2.PPC64LE", patchList VG.Artifacts.Rc2.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Rc4.PPC64LE", patchList VG.Artifacts.Rc4.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Rsa.PPC64LE", patchList VG.Artifacts.Rsa.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.RsaKeyGen.PPC64LE", patchList VG.Artifacts.RsaKeyGen.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.RsaOaep.PPC64LE", patchList VG.Artifacts.RsaOaep.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPkcs1Enc.PPC64LE", patchList VG.Artifacts.RsaPkcs1Enc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPkcs1Sig.PPC64LE", patchList VG.Artifacts.RsaPkcs1Sig.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.RsaPss.PPC64LE", patchList VG.Artifacts.RsaPss.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Scrypt.PPC64LE", patchList VG.Artifacts.Scrypt.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Seed.PPC64LE", patchList VG.Artifacts.Seed.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.SeedCbc.PPC64LE", patchList VG.Artifacts.SeedCbc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.SeedCfb.PPC64LE", patchList VG.Artifacts.SeedCfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.SeedOfb.PPC64LE", patchList VG.Artifacts.SeedOfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sha1.PPC64LE", patchList VG.Artifacts.Sha1.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sha256.PPC64LE", patchList VG.Artifacts.Sha256.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sha3.PPC64LE", patchList VG.Artifacts.Sha3.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sha512.PPC64LE", patchList VG.Artifacts.Sha512.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sm3.PPC64LE", patchList VG.Artifacts.Sm3.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4.PPC64LE", patchList VG.Artifacts.Sm4.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Cbc.PPC64LE", patchList VG.Artifacts.Sm4Cbc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Cfb.PPC64LE", patchList VG.Artifacts.Sm4Cfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Ctr.PPC64LE", patchList VG.Artifacts.Sm4Ctr.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Gcm.PPC64LE", patchList VG.Artifacts.Sm4Gcm.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Sm4Ofb.PPC64LE", patchList VG.Artifacts.Sm4Ofb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDes.PPC64LE", patchList VG.Artifacts.TripleDes.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCbc.PPC64LE", patchList VG.Artifacts.TripleDesCbc.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCfb.PPC64LE", patchList VG.Artifacts.TripleDesCfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesCfb8.PPC64LE", patchList VG.Artifacts.TripleDesCfb8.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.TripleDesOfb.PPC64LE", patchList VG.Artifacts.TripleDesOfb.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.X25519.PPC64LE", patchList VG.Artifacts.X25519.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.X448.PPC64LE", patchList VG.Artifacts.X448.PPC64LE.artifacts),
    ("VerifiedGarbage.Artifacts.Zeroize.PPC64LE", patchList VG.Artifacts.Zeroize.PPC64LE.artifacts)]]

end VG.BenchEmit

def main (args : List String) : IO UInt32 := VG.Emit.run VG.BenchEmit.all [] args
