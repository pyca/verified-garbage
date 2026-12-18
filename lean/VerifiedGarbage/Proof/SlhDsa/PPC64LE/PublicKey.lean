module

-- separate module: the public key of a private key, which only its registration file uses

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenCT
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Fn
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopLanes
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignTop
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Fn
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenCT
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

/-!
# SLH-DSA on PPC64LE: the public key of a private key

`vg_slhdsa_*_public_key(sk = r3, pk = r4)`
(`Impl.SlhDsa.PPC64LE.Fn.publicKeyBody`) copies the private key's last `2n`
bytes, `PK.seed ‖ PK.root`, to `pk`, a doubleword at a time through `r7`
(`copyWords`); it writes no other register, nor the link register, and its
timing depends only on the pointers (`publicKey_verified`). As AArch64's
(`Proof/SlhDsa/AArch64/PublicKey.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.PublicKey

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (Shake6 Set7)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (taintR)
open VG.Impl.SlhDsa.PPC64LE.Fn (publicKeyBody)

/-- `publicKeyContract`'s precondition, a fact at a time. -/
structure PK (p : Params) (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .r3, p.skLen⟩]
  wr : s.wr = [⟨s.gpr .r4, p.pkLen⟩]
  sk_pk : Region.Disjoint ⟨s.gpr .r3, p.skLen⟩ ⟨s.gpr .r4, p.pkLen⟩
  f_sk : (s.gpr .r3).toNat + p.skLen ≤ 2 ^ 64
  f_pk : (s.gpr .r4).toNat + p.pkLen ≤ 2 ^ 64

def pkK (p : Params) : Contract isa where
  pre s := PK p s
  post s s' := bytesAt s'.mem (s.gpr .r4) p.pkLen = (bytesAt s.mem (s.gpr .r3) p.skLen).drop (2 * p.n)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4

/-- A state of `publicKeyContract`'s precondition. -/
def pkSat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | _ => 0
  lr := 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩]
  wr := [⟨0x2000, p.pkLen⟩]

theorem pk_implies {p : Params} (hz : Sz p) :
    (pkK p).Implies (Spec.SlhDsa.publicKeyContract p PPC64LE.abi 0) := by
  have hn := hz.n32
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨pkSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, PPC64LE.abi, VG.PPC64LE.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4, h⟩
  · sig_post [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, PPC64LE.abi, VG.PPC64LE.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, PPC64LE.abi, VG.PPC64LE.argRegs] at h
    obtain ⟨hsp, h3, h4⟩ := h
    exact ⟨hsp, h3, h4⟩
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; omega
    have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; omega
    sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, PPC64LE.abi, VG.PPC64LE.argRegs, pkSat]
    have e1 : (0x1000 : Addr).toNat = 0x1000 := rfl
    have e2 : (0x2000 : Addr).toNat = 0x2000 := rfl
    sig_and_intros
    all_goals first
      | omega
      | (apply Offset.disjoint_of_le <;> dsimp only <;> omega)
      | rfl

theorem n4 {p : Params} (hz : Sz p) : 8 * (p.n / 4) = 2 * p.n ∧ p.n ≤ 32 ∧ (2 * p.n) % 8 = 0 := by
  rcases hz.nv with h | h | h <;> rw [h] <;> decide

private theorem copyWords_lr (t s : Reg) (d₂ d₁ w : Nat) :
    (Impl.SlhDsa.PPC64LE.copyWords t d₂ s d₁ w).all (fun i => !i.writesLr) = true := by
  simp [Impl.SlhDsa.PPC64LE.copyWords, List.all_flatMap, Instr.writesLr]

theorem publicKey_wp {p : Params} (hz : Sz p) {σ : State} (h : PK p σ) :
    WP isa (publicKeyBody p) σ fun s' => abiPreserved σ s' ∧ (pkK p).post σ s' := by
  obtain ⟨hw, hn, h8⟩ := n4 hz
  have hsk : p.skLen = 4 * p.n := rfl
  have hpk : p.pkLen = 2 * p.n := rfl
  have hfsk := h.f_sk
  have hfpk := h.f_pk
  rw [hsk] at hfsk
  rw [hpk] at hfpk
  have hdst : Region.Sub ⟨σ.gpr .r4 + BitVec.ofNat 64 0, 8 * (p.n / 4)⟩ ⟨σ.gpr .r4, p.pkLen⟩ :=
    Offset.sub_base _ (by omega)
  have hsrc : Region.Sub ⟨σ.gpr .r3 + BitVec.ofNat 64 (2 * p.n), 8 * (p.n / 4)⟩ ⟨σ.gpr .r3, p.skLen⟩ :=
    Offset.sub_base _ (by omega)
  obtain ⟨t, s', he, hc⟩ := Blocks.copyWords_ok (s := σ) (t := .r4) (sr := .r3) (d₂ := 0) (d₁ := 2 * p.n)
    (w := p.n / 4) (by decide) (by decide) h8 rfl
    ⟨_, List.mem_append_left _ (by rw [h.rd]; exact List.mem_singleton_self _),
      Offset.contains_base _ (by omega) (by omega)⟩
    ⟨_, by rw [h.wr]; exact List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩
    ((h.sk_pk.symm.sub_left hdst).sub_right hsrc) (by omega) (by omega)
  refine ⟨t, s', he, ⟨fun r hr => hc.gpr r ?_, hc.sp, Exec.lr he rfl (copyWords_lr _ _ _ _ _)⟩, ?_⟩
  · intro hx
    subst hx
    revert hr; decide
  · show bytesAt s'.mem (σ.gpr .r4) p.pkLen = (bytesAt σ.mem (σ.gpr .r3) p.skLen).drop (2 * p.n)
    have hb := Top.cpBytes hc
    rw [hsk, show 4 * p.n = 2 * p.n + 2 * p.n by omega, Top.bytesAt_add,
      List.drop_left' (Sign.bytesAt_length' _ _ _), hpk]
    rw [hw, BitVec.add_zero] at hb
    exact hb

theorem publicKey_ct {p : Params} (hp : Set7 p) :
    ConstantTime isa (pkK p).pre (pkK p).pub (publicKeyBody p) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  have hr : ∀ x y, ((pkK p).pre x ∧ (pkK p).pre y ∧ (pkK p).pub x y) →
      x.sp = y.sp ∧ ∀ r ∈ [Reg.r3, .r4], x.gpr r = y.gpr r :=
    fun x y ⟨_, _, hsp, h3, h4⟩ => ⟨hsp, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h3
      · exact h4⟩
  rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> exact taintR _ hr (by taint_decide)

/-- `vg_slhdsa_*_public_key`'s body meets `publicKeyContract` in constant time. -/
theorem publicKey_verified {p : Params} (hp : Set7 p) :
    Verified PPC64LE.target (publicKeyBody p) (Spec.SlhDsa.publicKeyContract p PPC64LE.abi 0) :=
  Verified.of_correct (k := pkK p) (fun s h => by
    obtain ⟨t, s', e, ha, hq⟩ := publicKey_wp hp.sz h
    exact ⟨t, s', e, ha, hq⟩) (publicKey_ct hp) (pk_implies hp.sz)

end VG.Proof.SlhDsa.PPC64LE.PublicKey
