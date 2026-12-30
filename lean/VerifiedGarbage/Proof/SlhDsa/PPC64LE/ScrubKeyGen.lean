module

-- separate module: key generation's and the public key's cleanup, which the registration files import

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenCT
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.PublicKey
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Shake
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Fn
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubShared
import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.XmssCT
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.LevelsCT
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sha2Mid
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Lit
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# SLH-DSA on PPC64LE: key generation and the public key without secret residue

The internal functions of each parameter set, instantiated: `thash4` of the
family (`T16`, `T32`, `Tsha2`), and `xmssTree` over it with its callees'
proofs (`xmssV`, `xmssN`). Key generation as emitted
(`Impl.SlhDsa.PPC64LE.Fn.keyGen`): its code with every volatile register
cleared (`scrubAll 0 0 Clear.all`), as it uses no stack; the public key's
(`Fn.publicKey`), which writes only `r7`, with `r7` cleared. What the
cleanup needs of the code (`scrubSide`) the kernel evaluates for each
parameter set, whole (`lit_decide`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Scrub

open VG VG.PPC64LE VG.PPC64LE.Scrub
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE
open VG.Impl.Scrub.PPC64LE (Clear)

/-- The `thash4`s. -/
def T16 : Thash4Impl .shake 16 := Thash4Impl.shake 16 (.inl rfl)
def T32 : Thash4Impl .shake 32 := Thash4Impl.shake 32 (.inr (.inr rfl))
def Tsha2 : Thash4Impl .sha2 16 := Thash4Impl.sha2

/-- The functions each parameter set's code calls. -/
abbrev fns128s : Shake.Fns := Shake.Fns.ofShake shake_128s "128s"
abbrev fns128f : Shake.Fns := Shake.Fns.ofShake shake_128f "128f"
abbrev fns256s : Shake.Fns := Shake.Fns.ofShake shake_256s "256s"
abbrev fnsSha2 : Shake.Fns := Shake.Fns.ofSha2 sha2_128s Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4 Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1
  (Impl.SlhDsa.PPC64LE.Thash4Sha2.prep Impl.SlhDsa.PPC64LE.Layout.oPkSeed) "128s"

/-- `xmssTree` of `p` over `T`, with `f`'s `thash4` its code. -/
theorem xmssV {p : Params} (hz : Sz p) (hh : Xmss.Hps p.hp) (T : Thash4Impl p.family p.n) (f : Shake.Fns)
    (ht : f.t4 = T.code) :
    Verified PPC64LE.target (Shake.xmssCode p f) (xmssContract p) := by
  have e : Shake.xmssCode p f = Impl.SlhDsa.PPC64LE.Xmss.xmssTree ⟨p.n, p.len⟩ p.hp f.t4name f.wotsName
      f.levelsName T.code := by
    rw [← ht]; rfl
  rw [e]
  exact Xmss.xmss_verified hz hh T _ _ _ (Levels.levels_verified hz T _)

theorem xmssN {p : Params} (T : Thash4Impl p.family p.n) (f : Shake.Fns) (ht : f.t4 = T.code) :
    (Shake.xmssCode p f).noFrames = true := by
  have e : Shake.xmssCode p f = Impl.SlhDsa.PPC64LE.Xmss.xmssTree ⟨p.n, p.len⟩ p.hp f.t4name f.wotsName
      f.levelsName T.code := by
    rw [← ht]; rfl
  rw [e]
  exact Xmss.xmss_noFrames _ _ _ _ _ T.noFrames

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [this, hi, hn]

theorem keyGenPostOut (p : Params) : PostOut (keyGenContract p PPC64LE.abi 0) 0 :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [seeds, sk, pk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show (Spec.Sha3.bytesAt m₂ sk p.skLen, Spec.Sha3.bytesAt m₂ pk p.pkLen) = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem publicKeyPostOut (p : Params) : PostOut (publicKeyContract p PPC64LE.abi 0) 0 :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, pk], _ =>
      simp only [publicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ pk p.pkLen = _
      rw [bytesAt_of (Nat.le_refl _) hb.2]
      exact h

/-! ## Key generation -/

theorem keyGen128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.keyGen shake_128s fns128s) (keyGenShake_128sApi.contract PPC64LE.abi (0 + 56)) 0 :=
  sharedScrubbedAll (api := keyGenShake_128sApi)
    { code := Shake.keyGen shake_128s fns128s
      verified := KeyGen.keyGen_verified (.inl (.inl rfl)) (xmssV (KeyGen.Shake6.sz (.inl rfl)) (by decide) T16 _ rfl) (xmssN T16 _ rfl)
        (TreeBase.prepOk_shake rfl) KeyGen.prepCT_shake }
    0 (keyGenPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem keyGen128f_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.keyGen shake_128f fns128f) (keyGenShake_128fApi.contract PPC64LE.abi (0 + 56)) 0 :=
  sharedScrubbedAll (api := keyGenShake_128fApi)
    { code := Shake.keyGen shake_128f fns128f
      verified := KeyGen.keyGen_verified (.inl (.inr (.inl rfl))) (xmssV (KeyGen.Shake6.sz (.inr (.inl rfl))) (by decide) T16 _ rfl)
        (xmssN T16 _ rfl)
        (TreeBase.prepOk_shake rfl) KeyGen.prepCT_shake }
    0 (keyGenPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem keyGen256s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.keyGen shake_256s fns256s) (keyGenShake_256sApi.contract PPC64LE.abi (0 + 56)) 0 :=
  sharedScrubbedAll (api := keyGenShake_256sApi)
    { code := Shake.keyGen shake_256s fns256s
      verified := KeyGen.keyGen_verified (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
        (xmssV (KeyGen.Shake6.sz (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide) T32 _ rfl) (xmssN T32 _ rfl)
        (TreeBase.prepOk_shake rfl) KeyGen.prepCT_shake }
    0 (keyGenPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

theorem keyGenSha2_128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.keyGen sha2_128s fnsSha2) (keyGenSha2_128sApi.contract PPC64LE.abi (0 + 56)) 0 :=
  sharedScrubbedAll (api := keyGenSha2_128sApi)
    { code := Shake.keyGen sha2_128s fnsSha2
      verified := KeyGen.keyGen_verified (.inr rfl) (xmssV ⟨by decide, by decide, by decide, .inr rfl⟩ (by decide) Tsha2 _ rfl)
        (xmssN Tsha2 _ rfl) (Sha2Mid.prep_ok rfl rfl) Sha2Mid.prep_ct }
    0 (keyGenPostOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-! ## The public key -/

theorem publicKey128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.publicKey shake_128s) (publicKeyShake_128sApi.contract PPC64LE.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_128sApi)
    { code := Fn.publicKeyBody shake_128s, verified := PublicKey.publicKey_verified (.inl (.inl rfl)) }
    0 ⟨false, false, [.r7], false, [], []⟩ (publicKeyPostOut _) (by dsimp only; lit_decide)

theorem publicKey128f_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.publicKey shake_128f) (publicKeyShake_128fApi.contract PPC64LE.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_128fApi)
    { code := Fn.publicKeyBody shake_128f, verified := PublicKey.publicKey_verified (.inl (.inr (.inl rfl))) }
    0 ⟨false, false, [.r7], false, [], []⟩ (publicKeyPostOut _) (by dsimp only; lit_decide)

theorem publicKey256s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.publicKey shake_256s) (publicKeyShake_256sApi.contract PPC64LE.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_256sApi)
    { code := Fn.publicKeyBody shake_256s
      verified := PublicKey.publicKey_verified (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) }
    0 ⟨false, false, [.r7], false, [], []⟩ (publicKeyPostOut _) (by dsimp only; lit_decide)

theorem publicKeySha2_128s_scrubbed :
    VerifiedScrubbed PPC64LE.target (Fn.publicKey sha2_128s) (publicKeySha2_128sApi.contract PPC64LE.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeySha2_128sApi)
    { code := Fn.publicKeyBody sha2_128s, verified := PublicKey.publicKey_verified (.inr rfl) }
    0 ⟨false, false, [.r7], false, [], []⟩ (publicKeyPostOut _) (by dsimp only; lit_decide)

end VG.Proof.SlhDsa.PPC64LE.Scrub
