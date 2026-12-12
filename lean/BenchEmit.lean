import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.Impl.Ecdsa.P256.X86_64
import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
import VerifiedGarbage.Impl.P256.HComb7Table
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

/-! Bench-only prototype emitter: every x86-64 artifact, with `vg_p256_mul_base` and
`vg_p256_mul_base_adx` replaced by the XYZZ comb of 18×7+2 over `hcomb7`, its additions and doublings called; the ADX variant's next entry selected during each addition. Unverified; never merged. -/

namespace VG.BenchEmit
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Mont.X86_64 (sc)

def d6 : CombData := { w := 7, tbl := VG.Impl.P256.hcomb7.take 18, start := (0, 0), tsym := "VG_P256_COMB" }
def top6 : String × List (Nat × Nat) := ("VG_P256_COMB_TOP", VG.Impl.P256.hcomb7.getD 18 [])

section
variable (K : TCombCfg) (sel : TCombCfg → Prog isa) (sfx : String)
def maddC : Prog isa := .call ("vg_p256_comb_madd" ++ sfx) (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))
def dblC : Prog isa := .call ("vg_p256_comb_dbl" ++ sfx) K.dblHJ
def stepS (s i : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit s i)) <|
  .seq (sel K) <|
  .seq (.block (K.hnegY s i)) <|
  .seq (maddC K sfx) <|
  .block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])
def stepTopS (Kt : TCombCfg) (s i : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigit s i)) <|
  .seq (sel Kt) <|
  .seq (.block (Kt.hnegY s i)) <|
  .seq (maddC K sfx) <|
  .block K.copyZ
def roundsS (Kt : TCombCfg) (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (dblC K sfx) <| .seq (stepTopS K sel sfx Kt s i) <|
      .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (stepS K sel sfx s i) .ne) (roundsS Kt s i)
def combS (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigit s (s - 1))) <|
  .seq (sel Kt) <|
  .seq (.block (Kt.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z ++
    [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))])) <|
  .seq (.loop (stepS K sel sfx s (s - 1)) .ne) <|
  .seq (roundsS K sel sfx Kt s (s - 1)) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)
end

section
variable (K : TCombCfg) (sfx : String)
/-- The XYZZ madd's field operations. -/
def nOpsZ : Nat := (maddZ K.SZ K.A K.EZ K.D).length
def chunkLoZ (i : Nat) : Nat := K.H * i / nOpsZ K
/-- `rdx` = table `rbx - 1`'s address. -/
def selSetupPrev : List Instr :=
  [.mov .rax (.reg .rbx), .alu .sub .rax (.imm 1), .mov32 .rcx (.imm (BitVec.ofNat 32 K.tblBytes)), .mul .rcx,
    .leaSym .rdx K.tsym, .alu .add .rdx (.reg .rax)]
def selChunkZ (i : Nat) : List Instr :=
  if chunkLoZ K (i + 1) = chunkLoZ K i then [] else
  selSetupPrev K ++ (List.range (chunkLoZ K (i + 1) - chunkLoZ K i)).flatMap fun e =>
    selEntryY (16 * K.M.n) ((K.M.n + 1) / 2) (qY K.M.n) (chunkLoZ K i + e + 1)
/-- The madd with comb `rbx - 1`'s selection spread through it (a function). -/
def maddP : Prog isa := .call ("vg_p256_comb_maddp" ++ sfx) (fprogBI K.M (maddZ K.SZ K.A K.EZ K.D) (selChunkZ K) 0)
/-- Before comb `rbx`'s addition: comb `rbx - 1`'s magnitude broadcast, the accumulators cleared. -/
def prepNextZ (s r : Nat) : List Instr :=
  [.alu .sub .rbx (.imm 1)] ++ K.hdigit s r ++ [.alu .add .rbx (.imm 1)] ++
  [.vop (.vmovq .xmm13 .r8), .vop (.vpbroadcastd .l256 .xmm13 .xmm13), .mov32 .rcx (.imm 1),
    .vop (.vmovq .xmm12 .rcx), .vop (.vpbroadcastd .l256 .xmm12 .xmm12), .vop (.vmovdqa .l256 .xmm14 .xmm12)] ++
  ((List.range ((K.M.n + 1) / 2)).map (fun c => .vop (.vbin .vpxor .l256 (selAcc c) (selAcc c) (selAcc c))) :
    List Instr)
/-- After it: `A = D`, the next entry to `E` (negated), `rbx - 1`, and `ZF` for `rbx = 0`. -/
def finNextZ (s r : Nat) : List Instr :=
  K.copyZ ++
  ((List.range ((K.M.n + 1) / 2)).map (fun c => .vmovdquStore .l256 (sc (K.E.x + 16 * qY K.M.n c)) (selAcc c)) :
    List Instr) ++
  [.vop .vzeroupper, .alu .sub .rbx (.imm 1)] ++ K.hdigit s r ++ K.selOne ++ K.hnegY s r ++
  [.alu .test .rbx (.reg .rbx)]
def stepP (s r : Nat) : Prog isa := .seq (.block (prepNextZ K s r)) (.seq (maddP K sfx) (.block (finNextZ K s r)))
/-- The full combs of round `r`, from the last (`rbx = J/s - 1`): its entry selected, then the
pipelined steps down to comb 1, then comb 0's addition. -/
def fullsP (s r : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s - 1)))] ++ K.hdigit s r)) <|
  .seq (.block K.select) <|
  .seq (.block (K.hnegY s r)) <|
  .seq (.loop (stepP K sfx s r) .ne) <|
  .seq (maddC K sfx) (.block K.copyZ)
def roundsP (Kt : TCombCfg) (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (dblC K sfx) <| .seq (stepTopS K (fun K => .block K.select) sfx Kt s i) <|
      .seq (fullsP K sfx s i) (roundsP Kt s i)
def combP (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigit s (s - 1))) <|
  .seq (.block Kt.select) <|
  .seq (.block (Kt.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z)) <|
  .seq (fullsP K sfx s (s - 1)) <|
  .seq (roundsP K sfx Kt s (s - 1)) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)
end

def bodyOf (c0 : Cfg) (avx : Bool) : Prog isa :=
  let c : Cfg := { c0 with gtab := some d6, gtop := some top6 }
  let KK : TCombCfg := { c.combCfgGT d6 2 with avx2 := avx }
  .seq (.block (c.mulBaseSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq (.block (setConst c.n (c.sl AP) (c.mont c.C.a))) <|
  .seq (c.hPrepT d6 2 2 (c.sl K)) <|
  .seq (if avx then combP KK "_adx" (KK.topCfg 2 2 top6.1) 2
    else combS KK (fun K => K.selectL) "" (KK.topCfg 2 2 top6.1) 2) <|
  .seq (.block (c.hfixOne (2731, VG.Impl.P256.hcomb7G2731.1, VG.Impl.P256.hcomb7G2731.2) ++
    c.hfixOne (c.C.n - 2731, VG.Impl.P256.hcomb7G2731.1, c.C.p - VG.Impl.P256.hcomb7G2731.2))) <|
  .block (c.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

def subst : Prog isa → Prog isa
  | .call f b => if f == "vg_p256_mul_base" then .call f (bodyOf p256 false)
      else if f == "vg_p256_mul_base_adx" then .call f (bodyOf p256x true) else .call f (subst b)
  | .seq a b => .seq (subst a) (subst b)
  | .loop b c => .loop (subst b) c
  | .ite c a b => .ite c (subst a) (subst b)
  | .frame u b o => .frame u (subst b) o
  | p => p

def hasMB : Prog isa → Bool
  | .call f b => f == "vg_p256_mul_base" || f == "vg_p256_mul_base_adx" || hasMB b
  | .seq a b => hasMB a || hasMB b
  | .loop b _ => hasMB b
  | .ite _ a b => hasMB a || hasMB b
  | .frame _ b _ => hasMB b
  | _ => false

def fullWords : List (BitVec 64) := tcombWords 4 (2 ^ 256) Spec.P256.curve.p d6.tbl
def topWords : List (BitVec 64) := tcombWords 4 (2 ^ 256) Spec.P256.curve.p [top6.2]

def newConsts (cs : List (String × List (BitVec 64))) : List (String × List (BitVec 64)) :=
  (cs.map fun (n, ws) => if n == "VG_P256_COMB" then (n, fullWords) else (n, ws)) ++
    (if cs.any (·.1 == "VG_P256_COMB") then [("VG_P256_COMB_TOP", topWords)] else [])

def patch (a : Artifact X86_64.target) : Artifact X86_64.target :=
  if hasMB a.code then
    { a with
      code := subst a.code
      consts := newConsts a.consts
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
