module

-- separate module: the public key of a private key, which only its registration files use

public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.SlhDsa.Arm.Blocks
import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# SLH-DSA on ARMv7: the public key of a private key

`vg_slhdsa_*_public_key(sk = r0, pk = r1)` (`Impl.SlhDsa.Arm.Fn.publicKeyBody`)
copies the private key's last `2n` bytes, `PK.seed ‖ PK.root`, to `pk`, a
word at a time through `r12` (`copyWords`). Its timing depends only on the
pointers, and with the registers a callee may change cleared (`scrub 0`), it
returns without secret residue (`publicKey128s_scrubbed`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.PublicKey

open VG VG.Arm VG.Arm.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm.Fn (publicKeyBody)

/-- The parameter sets. -/
abbrev Set4 (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

/-- `publicKeyContract`'s precondition, a fact at a time. -/
structure PK (p : Params) (s : State) : Prop where
  rd : s.rd = [⟨State.addr (s.gpr .r0), p.skLen⟩]
  wr : s.wr = [⟨State.addr (s.gpr .r1), p.pkLen⟩]
  sk_pk : Region.Disjoint ⟨State.addr (s.gpr .r0), p.skLen⟩ ⟨State.addr (s.gpr .r1), p.pkLen⟩
  f_sk : (s.gpr .r0).toNat + p.skLen ≤ 2 ^ 32
  f_pk : (s.gpr .r1).toNat + p.pkLen ≤ 2 ^ 32

def pkK (p : Params) : Contract isa where
  pre s := PK p s
  post s s' := bytesAt s'.mem (State.addr (s.gpr .r1)) p.pkLen =
    (bytesAt s.mem (State.addr (s.gpr .r0)) p.skLen).drop (2 * p.n)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1

/-- A state of `publicKeyContract`'s precondition. -/
def pkSat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨State.addr 0x1000, p.skLen⟩]
  wr := [⟨State.addr 0x2000, p.pkLen⟩]

theorem set4_n {p : Params} (hp : Set4 p) : (p.n = 16 ∨ p.n = 32) ∧ p.skLen = 4 * p.n ∧ p.pkLen = 2 * p.n := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem pk_implies {p : Params} (hp : Set4 p) :
    (pkK p).Implies (Spec.SlhDsa.publicKeyContract p Arm.abi 0) := by
  obtain ⟨hn, hsk, hpk⟩ := set4_n hp
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨pkSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, Arm.abi, argRegs, reduceClassify,
      Loc.val] at h
    sig_split h
    rename_i _ a2 a3 a4 a5
    exact ⟨a2, a3, a4, a5, h⟩
  · sig_post [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, Arm.abi, argRegs, reduceClassify,
      Loc.val]
    exact h
  · sig_pub [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, Arm.abi, argRegs, reduceClassify,
      Loc.val] at h
    exact h
  · sig_pre [Spec.SlhDsa.publicKeyContract, Spec.SlhDsa.publicKeySig, Arm.abi, argRegs, reduceClassify,
      Loc.val, pkSat]
    rw [hsk, hpk]
    have e1 : (BitVec.setWidth 64 (4096 : BitVec 32)).toNat = 4096 := rfl
    have e2 : (BitVec.setWidth 64 (8192 : BitVec 32)).toNat = 8192 := rfl
    refine ⟨by decide, rfl, rfl, Offset.disjoint_of_le (by rw [e1, e2]; show 4096 + 4 * p.n ≤ 8192; omega)
      (by rw [e2]; show 8192 + 2 * p.n ≤ 2 ^ 64; omega), ?_, ?_⟩ <;>
      rcases hn with h | h <;> rw [h] <;> decide

/-- The copy of the last `2n` bytes. -/
theorem publicKey_wp {p : Params} (hp : Set4 p) {σ : State} (h : PK p σ) :
    WP isa (publicKeyBody p) σ fun s' => abiPreserved σ s' ∧ (pkK p).post σ s' := by
  obtain ⟨hn, hsk, hpk⟩ := set4_n hp
  have hfsk := h.f_sk
  have hfpk := h.f_pk
  rw [hsk] at hfsk
  rw [hpk] at hfpk
  have hw : 4 * (p.n / 2) = 2 * p.n := by rcases hn with e | e <;> rw [e]
  have hsrc : Region.Sub ⟨at' (σ.gpr .r0) (2 * p.n), 4 * (p.n / 2)⟩ ⟨State.addr (σ.gpr .r0), p.skLen⟩ := by
    rw [hw, hsk]; exact Offset.sub_base _ (by omega)
  have hdst : Region.Sub ⟨at' (σ.gpr .r1) 0, 4 * (p.n / 2)⟩ ⟨State.addr (σ.gpr .r1), p.pkLen⟩ := by
    rw [hw, hpk]; exact Offset.sub_base _ (by omega)
  unfold publicKeyBody
  refine WP.mono (Blocks.copyWords_ok (by decide) (by decide) (by rw [hw]; rcases hn with e | e <;> rw [e] <;> decide)
    (by rw [hw]; rcases hn with e | e <;> rw [e] <;> decide) (by omega) (by omega)
    ⟨_, List.mem_append_left _ (by rw [h.rd]; exact List.mem_singleton_self _),
      Offset.contains_base _ (by rw [hw, hsk]; omega) (by omega)⟩
    ⟨_, by rw [h.wr]; exact List.mem_singleton_self _, Offset.contains_base _ (by rw [hw, hpk]; omega) (by omega)⟩
    ((h.sk_pk.symm.sub_left hdst).sub_right hsrc)) fun s' c => ⟨⟨fun r hr => c.gpr r ?_ ?_, c.keep.sp⟩, ?_⟩
  · intro e; subst e; revert hr; decide
  · intro e; subst e; revert hr; decide
  · show bytesAt s'.mem (State.addr (σ.gpr .r1)) p.pkLen =
      (bytesAt σ.mem (State.addr (σ.gpr .r0)) p.skLen).drop (2 * p.n)
    rw [hsk, hpk, show 4 * p.n = 2 * p.n + 2 * p.n by omega]
    apply List.ext_getElem (by simp [bytesAt])
    intro i h₁ _
    simp only [bytesAt, List.length_map, List.length_range] at h₁
    simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_drop]
    have := c.bytes i (by omega)
    have e : at' (σ.gpr .r1) 0 = State.addr (σ.gpr .r1) := by exact BitVec.add_zero _
    rw [e, Blocks.ofNat_add'] at this
    exact this

theorem publicKey_ct {p : Params} (hp : Set4 p) :
    ConstantTime isa (pkK p).pre (pkK p).pub (publicKeyBody p) := by
  have ag : ∀ s t, (pkK p).pre s → (pkK p).pre t → (pkK p).pub s t →
      VG.Taint.Agree taint (Taint.ofRegs [.r0, .r1]) s t := fun s t _ _ h =>
    Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h.2.1
      · exact h.2.2
  rcases hp with rfl | rfl | rfl | rfl <;>
    exact VG.Taint.constantTime_of_exists (A := taint) (Taint.ofRegs [.r0, .r1]) ag ⟨_, by taint_decide⟩

theorem publicKey_verified {p : Params} (hp : Set4 p) :
    Verified Arm.target (publicKeyBody p) (Spec.SlhDsa.publicKeyContract p Arm.abi 0) :=
  Verified.of_correct (k := pkK p) (fun s h => by
    obtain ⟨t, s', e, ha, hq⟩ := publicKey_wp hp h
    exact ⟨t, s', e, ha, hq⟩) (publicKey_ct hp) (pk_implies hp)

theorem publicKey_noFrames (p : Params) : (publicKeyBody p).noFrames = true := rfl

/-! The parameter sets, as their registrations name them. -/

theorem publicKey128s_scrubbed :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.publicKey shake_128s)
      (publicKeyShake_128sApi.contract Arm.abi 0) 0 :=
  verifiedScrubbed (api := publicKeyShake_128sApi)
    { code := publicKeyBody shake_128s, verified := publicKey_verified (.inl rfl) } rfl

theorem publicKey128f_scrubbed :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.publicKey shake_128f)
      (publicKeyShake_128fApi.contract Arm.abi 0) 0 :=
  verifiedScrubbed (api := publicKeyShake_128fApi)
    { code := publicKeyBody shake_128f, verified := publicKey_verified (.inr (.inl rfl)) } rfl

theorem publicKey256s_scrubbed :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.publicKey shake_256s)
      (publicKeyShake_256sApi.contract Arm.abi 0) 0 :=
  verifiedScrubbed (api := publicKeyShake_256sApi)
    { code := publicKeyBody shake_256s, verified := publicKey_verified (.inr (.inr (.inl rfl))) } rfl

theorem publicKeySha2_128s_scrubbed :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.publicKey sha2_128s)
      (publicKeySha2_128sApi.contract Arm.abi 0) 0 :=
  verifiedScrubbed (api := publicKeySha2_128sApi)
    { code := publicKeyBody sha2_128s, verified := publicKey_verified (.inr (.inr (.inr rfl))) } rfl

end VG.Proof.SlhDsa.Arm.PublicKey
