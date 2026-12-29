module

-- separate module: the public key of a private key, which only its registration file uses

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGen
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsBlocks
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCT
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGen
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsBlocks
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCT

/-!
# SLH-DSA on x86-64: the public key of a private key

`vg_slhdsa_*_public_key(sk = rdi, pk = rsi)`
(`Impl.SlhDsa.X86_64.Fn.publicKeyBody`) copies the last `2n` bytes of the
private key to `pk`, `n / 4` quadwords through `rax` (`copyWords`), which
`publicKeyContract` says (`publicKey_verified`); as emitted, with `rax`
cleared, it returns without secret residue (`publicKey128s_scrubbed`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.PublicKey

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa.X86_64.KeyGen (Shake6 Sets7)
open VG.Impl.SlhDsa.X86_64.Fn (publicKeyBody)
open VG.Impl.Scrub.X86_64 (VecLevel)

/-- `publicKeyContract`'s precondition, a fact at a time. -/
structure PK (p : Params) (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .rdi, p.skLen⟩]
  wr : s.wr = [⟨s.gpr .rsi, p.pkLen⟩]
  sk_pk : Region.Disjoint ⟨s.gpr .rdi, p.skLen⟩ ⟨s.gpr .rsi, p.pkLen⟩
  ret_sk : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, p.skLen⟩
  ret_pk : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rsi, p.pkLen⟩
  f_sk : (s.gpr .rdi).toNat + p.skLen ≤ 2 ^ 64
  f_pk : (s.gpr .rsi).toNat + p.pkLen ≤ 2 ^ 64

def pkK (p : Params) : Contract isa where
  pre s := PK p s
  post s s' := bytesAt s'.mem (s.gpr .rsi) p.pkLen = (bytesAt s.mem (s.gpr .rdi) p.skLen).drop (2 * p.n)
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi

/-- A state of `publicKeyContract`'s precondition. -/
def pkSat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rsp => BitVec.ofNat 64 (2 ^ 64 - 16)
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩]
  wr := [⟨0x2000, p.pkLen⟩]

theorem pk_implies {p : Params} (hp : Sets7 p) :
    (pkK p).Implies (Spec.SlhDsa.publicKeyContract p X86_64.abi 0) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨pkSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, X86_64.abi, VG.X86_64.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6, h⟩
  · sig_post [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, X86_64.abi, VG.X86_64.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, X86_64.abi, VG.X86_64.argRegs] at h
    exact h
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide
    have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide
    sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, X86_64.abi, VG.X86_64.argRegs, pkSat]
    have e1 : (0x1000 : Addr).toNat = 0x1000 := rfl
    have e2 : (0x2000 : Addr).toNat = 0x2000 := rfl
    have e5 : (BitVec.ofNat 64 (2 ^ 64 - 16)).toNat = 2 ^ 64 - 16 := rfl
    sig_and_intros
    all_goals first
      | omega
      | (apply Offset.disjoint_of_le <;> dsimp only <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;> omega)
      | rfl

theorem n4 {p : Params} (hp : Sets7 p) : 8 * (p.n / 4) = 2 * p.n ∧ p.n ≤ 32 := by
  rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide

theorem noMx {p : Params} (hp : Sets7 p) :
    (publicKeyBody p : Prog isa).allInstrs (fun i => !loadsMxcsr i) = true := by
  rcases hp with h | h | h | h | h | h | h <;> subst h <;> rfl

theorem publicKey_wp {p : Params} (hp : Sets7 p) {σ : State} (h : PK p σ) :
    WP isa (publicKeyBody p) σ fun s' => abiPreserved σ s' ∧ (pkK p).post σ s' := by
  obtain ⟨hw, hn⟩ := n4 hp
  have hsk : p.skLen = 4 * p.n := rfl
  have hpk : p.pkLen = 2 * p.n := rfl
  have hfsk := h.f_sk
  have hfpk := h.f_pk
  rw [hsk] at hfsk
  rw [hpk] at hfpk
  have hdst : Region.Sub ⟨σ.gpr .rsi + BitVec.ofNat 64 0, 8 * (p.n / 4)⟩ ⟨σ.gpr .rsi, p.pkLen⟩ :=
    Offset.sub_base _ (by omega)
  have hsrc : Region.Sub ⟨σ.gpr .rdi + BitVec.ofNat 64 (2 * p.n), 8 * (p.n / 4)⟩ ⟨σ.gpr .rdi, p.skLen⟩ :=
    Offset.sub_base _ (by omega)
  refine WP.mono_mx (noMx hp) (copyWords_ok (s := σ) (t := .rsi) (src := .rdi) (d₂ := 0) (d₁ := 2 * p.n)
    (w := p.n / 4) (by decide) (by decide)
    (fun j hj => ⟨_, by rw [h.wr]; exact List.mem_singleton_self _,
      Offset.contains_base _ (by omega) (by omega)⟩)
    (fun j hj => ⟨_, List.mem_append_left _ (by rw [h.rd]; exact List.mem_singleton_self _),
      Offset.contains_base _ (by omega) (by omega)⟩)
    ((h.sk_pk.symm.sub_left hdst).sub_right hsrc) (by omega) (by omega)) fun s' c hmx => ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · have : r ≠ .rax := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact c.gpr r this
  · refine c.frame.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    exact h.ret_pk.sub_right hdst
  · rw [hmx]
  · show bytesAt s'.mem (σ.gpr .rsi) p.pkLen = (bytesAt σ.mem (σ.gpr .rdi) p.skLen).drop (2 * p.n)
    rw [hsk, show 4 * p.n = 2 * p.n + 2 * p.n by omega, KeyGen.bytesAt_add,
      List.drop_left' (bytesAt_length' _ _ _), hpk]
    refine KeyGen.bytesAt_eq_of fun i hi => ?_
    have := c.bytes i (by omega)
    rwa [BitVec.add_zero] at this

theorem publicKey_ct {p : Params} (hp : Sets7 p) :
    ConstantTime isa (pkK p).pre (pkK p).pub (publicKeyBody p) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  have hr : ∀ x y, ((pkK p).pre x ∧ (pkK p).pre y ∧ (pkK p).pub x y) → ∀ r ∈ [Reg.rdi, .rsi], x.gpr r = y.gpr r :=
    fun x y ⟨_, _, _, hdi, hsi⟩ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdi
      · exact hsi
  rcases hp with h | h | h | h | h | h | h <;> subst h <;> exact Levels.taintR _ hr (by taint_decide)

theorem publicKey_verified {p : Params} (hp : Sets7 p) :
    Verified X86_64.target (publicKeyBody p) (Spec.SlhDsa.publicKeyContract p X86_64.abi 0) :=
  Verified.of_correct (k := pkK p) (fun s h => by
    obtain ⟨t, s', e, ha, hq⟩ := publicKey_wp hp h
    exact ⟨t, s', e, ha, hq⟩) (publicKey_ct hp) (pk_implies hp)

theorem publicKeyOut (p : Params) (stack : Nat) :
    PostOut (publicKeyContract p X86_64.abi stack) ((publicKeySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, pk], _ =>
      simp only [publicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (Nat.le_refl _) hb.2
      revert h
      show Spec.Sha3.bytesAt m₁ pk p.pkLen = _ → Spec.Sha3.bytesAt m₂ pk p.pkLen = _
      rw [e]
      exact id

theorem publicKey_spSafe (p : Params) : (publicKeyBody p : Prog isa).all (fun i => !isa.writesSp i) = true := by
  simp only [publicKeyBody, Code.all, Impl.SlhDsa.X86_64.copyWords, List.all_flatMap, List.all_eq_true]
  intro _ _ x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

/-! The parameter sets, as their registrations name them. -/

theorem publicKey128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Fn.publicKey shake_128s) (publicKeyShake_128sApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_128sApi)
    { code := publicKeyBody shake_128s
      verified := publicKey_verified (.inl rfl)
      spSafe := publicKey_spSafe _ }
    .sse (publicKeyOut _ 0)

theorem publicKey128s_spSafe :
    (Impl.SlhDsa.X86_64.Fn.publicKey shake_128s).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (publicKey_spSafe _)

theorem publicKey128f_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Fn.publicKey shake_128f) (publicKeyShake_128fApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_128fApi)
    { code := publicKeyBody shake_128f
      verified := publicKey_verified (.inr (.inl rfl))
      spSafe := publicKey_spSafe _ }
    .sse (publicKeyOut _ 0)

theorem publicKey128f_spSafe :
    (Impl.SlhDsa.X86_64.Fn.publicKey shake_128f).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (publicKey_spSafe _)

theorem publicKey256s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Fn.publicKey shake_256s) (publicKeyShake_256sApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeyShake_256sApi)
    { code := publicKeyBody shake_256s
      verified := publicKey_verified (.inr (.inr (.inr (.inr (.inl rfl)))))
      spSafe := publicKey_spSafe _ }
    .sse (publicKeyOut _ 0)

theorem publicKey256s_spSafe :
    (Impl.SlhDsa.X86_64.Fn.publicKey shake_256s).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (publicKey_spSafe _)

theorem publicKeySha2_128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Fn.publicKey sha2_128s) (publicKeySha2_128sApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedAll (api := publicKeySha2_128sApi)
    { code := publicKeyBody sha2_128s
      verified := publicKey_verified (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      spSafe := publicKey_spSafe _ }
    .sse (publicKeyOut _ 0)

theorem publicKeySha2_128s_spSafe :
    (Impl.SlhDsa.X86_64.Fn.publicKey sha2_128s).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (publicKey_spSafe _)

end VG.Proof.SlhDsa.X86_64.PublicKey
