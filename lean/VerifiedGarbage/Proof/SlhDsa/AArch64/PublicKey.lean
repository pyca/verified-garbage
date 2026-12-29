module

-- separate module: the public key of a private key, which only its registration file uses

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubKeyGen
import VerifiedGarbage.Proof.SlhDsa.AArch64.TopShared
import VerifiedGarbage.Proof.SlhDsa.AArch64.TopLanes
import VerifiedGarbage.Proof.SlhDsa.AArch64.SignTop
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubKeyGen
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.TopShared
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.TopLanes
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.SignTop
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# SLH-DSA (SHAKE) on AArch64: the public key of a private key

`vg_slhdsa_shake_*_public_key(sk = x0, pk = x1)`
(`Impl.SlhDsa.AArch64.Fn.publicKeyBody`) copies the private key's last `2n`
bytes, `PK.seed ‖ PK.root`, to `pk`, 16 bytes at a time through `v16`
(`copyWords`). Its timing depends only on the pointers, and with the
registers it writes cleared (`scrubOf 0`), it returns without secret residue
(`publicKey128s_scrubbed`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.PublicKey

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa.AArch64.KeyGen (Shake6 Set7 taintR)
open VG.Impl.SlhDsa.AArch64.Fn (publicKeyBody)

/-- `publicKeyContract`'s precondition, a fact at a time. -/
structure PK (p : Params) (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .x0, p.skLen⟩]
  wr : s.wr = [⟨s.gpr .x1, p.pkLen⟩]
  sk_pk : Region.Disjoint ⟨s.gpr .x0, p.skLen⟩ ⟨s.gpr .x1, p.pkLen⟩
  f_sk : (s.gpr .x0).toNat + p.skLen ≤ 2 ^ 64
  f_pk : (s.gpr .x1).toNat + p.pkLen ≤ 2 ^ 64

def pkK (p : Params) : Contract isa where
  pre s := PK p s
  post s s' := bytesAt s'.mem (s.gpr .x1) p.pkLen = (bytesAt s.mem (s.gpr .x0) p.skLen).drop (2 * p.n)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1

/-- A state of `publicKeyContract`'s precondition. -/
def pkSat (p : Params) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩]
  wr := [⟨0x2000, p.pkLen⟩]

theorem pk_implies {p : Params} (hp : Set7 p) :
    (pkK p).Implies (Spec.SlhDsa.publicKeyContract p AArch64.abi 0) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨pkSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, AArch64.abi, VG.AArch64.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4, h⟩
  · sig_post [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, AArch64.abi, VG.AArch64.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, AArch64.abi, VG.AArch64.argRegs] at h
    obtain ⟨hsp, h0, h1⟩ := h
    exact ⟨hsp, h0, h1⟩
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> decide
    have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> decide
    sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, AArch64.abi, VG.AArch64.argRegs, pkSat]
    have e1 : (0x1000 : Addr).toNat = 0x1000 := rfl
    have e2 : (0x2000 : Addr).toNat = 0x2000 := rfl
    sig_and_intros
    all_goals first
      | omega
      | (apply Offset.disjoint_of_le <;> dsimp only <;> omega)
      | rfl

theorem n4 {p : Params} (hp : Set7 p) : 8 * (p.n / 4) = 2 * p.n ∧ p.n ≤ 32 ∧ (2 * p.n) % 8 = 0 := by
  rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> decide

theorem publicKey_wp {p : Params} (hp : Set7 p) {σ : State} (h : PK p σ) :
    WP isa (publicKeyBody p) σ fun s' => abiPreserved σ s' ∧ (pkK p).post σ s' := by
  obtain ⟨hw, hn, h8⟩ := n4 hp
  have hsk : p.skLen = 4 * p.n := rfl
  have hpk : p.pkLen = 2 * p.n := rfl
  have hfsk := h.f_sk
  have hfpk := h.f_pk
  rw [hsk] at hfsk
  rw [hpk] at hfpk
  have hdst : Region.Sub ⟨σ.gpr .x1 + BitVec.ofNat 64 0, 8 * (p.n / 4)⟩ ⟨σ.gpr .x1, p.pkLen⟩ :=
    Offset.sub_base _ (by omega)
  have hsrc : Region.Sub ⟨σ.gpr .x0 + BitVec.ofNat 64 (2 * p.n), 8 * (p.n / 4)⟩ ⟨σ.gpr .x0, p.skLen⟩ :=
    Offset.sub_base _ (by omega)
  have c : CopyOk σ .x1 .x0 0 (2 * p.n) (p.n / 4) :=
    { ht := by decide
      hs := by decide
      h₁ := ⟨h8, by omega⟩
      h₂ := ⟨rfl, by omega⟩
      hin := ⟨_, List.mem_append_left _ (by rw [h.rd]; exact List.mem_singleton_self _),
        Offset.contains_base _ (by omega) (by omega)⟩
      hout := ⟨_, by rw [h.wr]; exact List.mem_singleton_self _,
        Offset.contains_base _ (by omega) (by omega)⟩
      hdis := (h.sk_pk.symm.sub_left hdst).sub_right hsrc }
  unfold publicKeyBody
  rw [← List.append_nil (Impl.SlhDsa.AArch64.copyWords _ _ _ _ _)]
  refine copyWords_ok c fun s' k _ hb => WP.block_nil ⟨⟨fun r hr => k.gpr r ?_, k.sp, k.vcs⟩, ?_⟩
  · intro hx
    simp only [List.mem_singleton] at hx
    subst hx
    revert hr; decide
  · show bytesAt s'.mem (σ.gpr .x1) p.pkLen = (bytesAt σ.mem (σ.gpr .x0) p.skLen).drop (2 * p.n)
    rw [hsk, show 4 * p.n = 2 * p.n + 2 * p.n by omega, bytesAt_add,
      List.drop_left' (Sign.bytesAt_length' _ _ _), hpk]
    rw [hw, BitVec.add_zero] at hb
    exact hb

theorem publicKey_ct {p : Params} (hp : Set7 p) :
    ConstantTime isa (pkK p).pre (pkK p).pub (publicKeyBody p) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  have hr : ∀ x y, ((pkK p).pre x ∧ (pkK p).pre y ∧ (pkK p).pub x y) →
      x.sp = y.sp ∧ ∀ r ∈ [Reg.x0, .x1], x.gpr r = y.gpr r :=
    fun x y ⟨_, _, hsp, h0, h1⟩ => ⟨hsp, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h0
      · exact h1⟩
  rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> exact taintR _ hr (by taint_decide)

theorem publicKey_verified {p : Params} (hp : Set7 p) :
    Verified AArch64.target (publicKeyBody p) (Spec.SlhDsa.publicKeyContract p AArch64.abi 0) :=
  Verified.of_correct (k := pkK p) (fun s h => by
    obtain ⟨t, s', e, ha, hq⟩ := publicKey_wp hp h
    exact ⟨t, s', e, ha, hq⟩) (publicKey_ct hp) (pk_implies hp)

theorem publicKeyOk (p : Params) :
    ScrubAllOk (publicKeyContract p AArch64.abi 0) 0 ((publicKeySig p).retBits AArch64.abi.ptrBits) :=
  scrubAllOk_regs0 (sig := publicKeySig p) (Nat.le_of_ble_eq_true rfl) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, pk], _ =>
      simp only [publicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (Nat.le_refl _) hb.2
      revert h
      show Spec.Sha3.bytesAt m₁ pk p.pkLen = _ → Spec.Sha3.bytesAt m₂ pk p.pkLen = _
      rw [e]
      exact id

theorem publicKey_scrubbed {p : Params} (hp : Set7 p) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.publicKey p) (publicKeyContract p AArch64.abi 0) 0 :=
  verifiedScrubbedOf0 (publicKey_verified hp) (publicKeyOk p) rfl
    (by rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> rfl) (.inl rfl)

theorem publicKey_spSafe (p : Params) :
    (Impl.SlhDsa.AArch64.Fn.publicKey p).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_forall (fun _ => rfl) _

/-! The parameter sets, as their registrations name them. -/

theorem publicKey128s_scrubbed :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.publicKey shake_128s)
      (publicKeyShake_128sApi.contract AArch64.abi 0) 0 :=
  publicKey_scrubbed (.inl (.inl rfl))

theorem publicKey128s_spSafe :
    (Impl.SlhDsa.AArch64.Fn.publicKey shake_128s).all (fun i => !isa.writesSp i) = true :=
  publicKey_spSafe _

theorem publicKey128f_scrubbed :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.publicKey shake_128f)
      (publicKeyShake_128fApi.contract AArch64.abi 0) 0 :=
  publicKey_scrubbed (.inl (.inr (.inl rfl)))

theorem publicKey128f_spSafe :
    (Impl.SlhDsa.AArch64.Fn.publicKey shake_128f).all (fun i => !isa.writesSp i) = true :=
  publicKey_spSafe _

theorem publicKey256s_scrubbed :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.publicKey shake_256s)
      (publicKeyShake_256sApi.contract AArch64.abi 0) 0 :=
  publicKey_scrubbed (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))

theorem publicKey256s_spSafe :
    (Impl.SlhDsa.AArch64.Fn.publicKey shake_256s).all (fun i => !isa.writesSp i) = true :=
  publicKey_spSafe _

theorem publicKeySha2_128s_scrubbed :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.publicKey sha2_128s)
      (publicKeySha2_128sApi.contract AArch64.abi 0) 0 :=
  publicKey_scrubbed (.inr rfl)

theorem publicKeySha2_128s_spSafe :
    (Impl.SlhDsa.AArch64.Fn.publicKey sha2_128s).all (fun i => !isa.writesSp i) = true :=
  publicKey_spSafe _

end VG.Proof.SlhDsa.AArch64.PublicKey
