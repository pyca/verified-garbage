module

-- separate module: the proofs, which need none of the variants' instances (`Instances.lean`), so that a change to them does not rebuild them
public import VerifiedGarbage.Proof.AesGcm.Flag
public import VerifiedGarbage.Impl.AesGcm.X86_64
public import VerifiedGarbage.Proof.AesGcm.X86_64.Flag
public import VerifiedGarbage.Proof.Gcm.PreparedContract
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.Verified
import VerifiedGarbage.Proof.AesGcm.ScratchGather
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.BlkCall
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.FrontFast
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Callee
public import VerifiedGarbage.Proof.Gcm.X86_64.Prepared.Context
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import Mathlib.Data.List.Basic
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Verified
public import VerifiedGarbage.Impl.StackScratch.X86_64
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
import VerifiedGarbage.Proof.AesSiv.X86_64.Verified
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Mid
public import VerifiedGarbage.Proof.Gcm.SealGather
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Proof.AesGcm.Rounds

/-!
# AES-GCM x86-64: `seal_gather` on a prepared key context whose powers are present

`vg_aes_gcm_seal_gather_prepared` tests the flag of its prepared key
context: where the powers are present, its code reads them (`DirectGather`),
sealing whole blocks with the variant's internal
`vg_aes_gcm_seal_blocks_prepared<suffix>` where it has one. This is the
contract of that code, on the 1032-byte prepared key context whose count is
at least `t` and which holds the powers (`Proof.AesGcm.Flag.FlaggedPowers`),
that its pre- and postconditions read the memory only within the buffers,
a state that meets it, and the function by the flag (`sealGather_onFlagF`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.Flag

open VG.Spec.Gcm

/-! ## The contracts -/

def sealGatherFlaggedPre (t pb : Nat) : Curry (sealGatherPreparedSig.words pb) (Mem → Prop) :=
  fun ctx rounds _nonce _nonceLen _aad _aadLen src srcCount _dst len _tag m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      gatheredLen pb m src srcCount.toNat = len.toNat ∧ FlaggedPowers t m ctx

def sealGatherFlaggedRoundsContract (t : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  sealGatherPreparedSig.contract A (pre := sealGatherFlaggedPre t A.ptrBits)
    (post := AesGcm.sealGatherRoundsPost A.ptrBits)
    (writeArgs := true) (stack := stack)

/-! ## Their pre- and postconditions read the memory only within the buffers -/

variable (pb : Nat) (t : Nat)

theorem sealGatherFlaggedPre_local : ∀ vs m₁ m₂, vs.length = (sealGatherPreparedSig.words pb).length →
    (∀ b ∈ Sig.bufs sealGatherPreparedSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    (∀ r ∈ Sig.lists pb m₁ sealGatherPreparedSig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sealGatherPreparedSig.words pb) (sealGatherFlaggedPre t pb) vs m₁ →
      Curry.apply (sealGatherPreparedSig.words pb) (sealGatherFlaggedPre t pb) vs m₂ := by
  intro vs m₁ m₂ hlen hb hl h
  obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 10) hlen
  replace hlen := Nat.succ.inj hlen
  iterate 5
    obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
  obtain ⟨src, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨cnt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  iterate 3
    obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [sealGatherPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  simp only [sealGatherPreparedSig, Sig.lists, List.append_nil] at hl
  have hc := AesGcm.agree_of hb.1
  change Curry.apply [ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr,
    ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr]
    (sealGatherFlaggedPre t pb) _ m₁ at h
  change Curry.apply [ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr,
    ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr]
    (sealGatherFlaggedPre t pb) _ m₂
  dsimp only [Curry.apply, sealGatherFlaggedPre, ArgWord.ofRaw] at h ⊢
  have := Nat.mod_le cnt.toNat (2 ^ pb)
  rw [AesGcm.gatheredLen_congr_le (by rw [BitVec.toNat_setWidth]; exact this) hl]
  exact ⟨h.1, h.2.1, flaggedPowers_congr hc h.2.2⟩

theorem sealGatherFlaggedPost_local : ∀ vs m₁ m₂ m' r,
    vs.length = (sealGatherPreparedSig.words pb).length →
    (∀ b ∈ Sig.bufs sealGatherPreparedSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    (∀ r ∈ Sig.lists pb m₁ sealGatherPreparedSig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sealGatherPreparedSig.words pb) (AesGcm.sealGatherRoundsPost pb) vs m₁ m' r →
      Curry.apply (sealGatherPreparedSig.words pb) (AesGcm.sealGatherRoundsPost pb) vs m₂ m' r := by
  intro vs m₁ m₂ m' r hlen hb hl h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 10) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨rd, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nonce, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨nl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨aad, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨al, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨src, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨cnt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨dst, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tag, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [sealGatherPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  simp only [sealGatherPreparedSig, Sig.lists, List.append_nil] at hl
  change Curry.apply [ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr,
    ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr]
    (AesGcm.sealGatherRoundsPost pb) _ m₁ m' r at h
  change Curry.apply [ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr,
    ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr]
    (AesGcm.sealGatherRoundsPost pb) _ m₂ m' r
  dsimp only [Curry.apply, AesGcm.sealGatherRoundsPost, ArgWord.ofRaw] at h ⊢
  exact AesGcm.post_local pb (by decide) (AesGcm.agree_of hb.1) (AesGcm.agree_of hb.2.1) (AesGcm.agree_of hb.2.2.1) hl h

/-- `sealGatherRoundsPost` reads the memory on return only within the buffers. -/
theorem sealGatherFlaggedPostOut_local : ∀ vs m m₁ m₂ r, vs.length = (sealGatherPreparedSig.words pb).length →
    (∀ b ∈ Sig.bufs sealGatherPreparedSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sealGatherPreparedSig.words pb) (AesGcm.sealGatherRoundsPost pb) vs m m₁ r →
      Curry.apply (sealGatherPreparedSig.words pb) (AesGcm.sealGatherRoundsPost pb) vs m m₂ r := by
  intro vs m m₁ m₂ r hlen hb h
  obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 10) hlen
  replace hlen := Nat.succ.inj hlen
  iterate 7
    obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
  obtain ⟨dst, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨len, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨tag, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [sealGatherPreparedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  change Curry.apply [ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr,
    ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr]
    (AesGcm.sealGatherRoundsPost pb) _ m m₁ r at h
  change Curry.apply [ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr,
    ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr]
    (AesGcm.sealGatherRoundsPost pb) _ m m₂ r
  dsimp only [Curry.apply, AesGcm.sealGatherRoundsPost, ArgWord.ofRaw] at h ⊢
  intro hr hle
  have := Nat.mod_le len.toNat (2 ^ pb)
  rw [AesGcm.bytesAt_congr (m₁ := m₁) (m₂ := m₂) (p := dst) (n := (len.setWidth pb).toNat) fun i hi =>
      AesGcm.agree_of hb.2.2.2.1 i (by rw [BitVec.toNat_setWidth] at hi; omega_using [this, hi]),
    AesGcm.bytesAt_congr (m₁ := m₁) (m₂ := m₂) (p := tag) (n := 16) fun i hi =>
      AesGcm.agree_of hb.2.2.2.2 i (by omega_using [hi])]
  exact h hr hle


end VG.Proof.AesGcm.Flag

/-! ## `vg_aes_gcm_seal_gather_prepared` on a context whose powers are present -/

namespace VG.Proof.AesGcm.X86_64.Gather
open VG.Proof.AesSiv.X86_64 (filter_true' filter_false' filterMap_some' filterMap_none' pairFacts_ro)
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm (arg args rounds)
open VG.Impl.AesGcm.X86_64.SealGather

theorem ctx_lowF {i : Nat} (hi : i < 129 * 8) : ¬ (0x9000 ≤ (0x1000 + BitVec.ofNat 64 i : Addr).toNat) := by
  have h : (0x1000 : Addr).toNat = 4096 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]), h]
  omega_using [hi]

def gatherSatF : State :=
  { gatherSat with
    mem := fun a => if a = 0x1400 then 48 else gatherSat.mem a
    rd := [⟨0x1000, 1032⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x9008, 48⟩] }

def gatherFrameSatF : State :=
  { gatherFrameSat with
    mem := fun a => if a = 0x1400 then 48 else gatherFrameSat.mem a
    rd := [⟨0x1000, 1032⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x9008, 40⟩] }

theorem gatherFrameSatFlagged_pre {t : Nat} (ht : t ≤ 48) : ∃ s, (Proof.AesGcm.Flag.sealGatherFlaggedRoundsContract t X86_64.abi 5128).pre s := by
  refine ⟨gatherFrameSatF, ?_⟩
  sig_pre [Proof.AesGcm.Flag.sealGatherFlaggedRoundsContract, Spec.Gcm.sealGatherPreparedSig,
    Proof.AesGcm.Flag.sealGatherFlaggedPre, X86_64.abi, X86_64.argRegs, stackArgs_five, List.append_eq,
    gatherFrameSatF, gatherFrameSat, gatherSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact Proof.AesGcm.Flag.flaggedPowers_of_zeroMem ht
        (fun _ hi => by simp only [Proof.AesGcm.Flag.ctx_ne1024 hi, ctx_lowF (Nat.lt_of_lt_of_le hi (by decide)), ite_false])
        (by decide)

end VG.Proof.AesGcm.X86_64.Gather

/-! ## By the flag -/

namespace VG.Proof.AesGcm.X86_64.Flag

open VG VG.X86_64

/-- By the flag: `c₁` on a context whose powers are present, `c₂` on the key
context. -/
theorem sealGather_onFlagF {t : Nat} (ht : t = 16 ∨ t = 48) {c₁ c₂ : Prog isa} {stack : Nat}
    (h₁ : Verified target c₁ (AesGcm.Flag.sealGatherFlaggedRoundsContract t abi stack))
    (h₂ : Verified target c₂ (Proof.AesGcm.sealGatherRoundsContract abi stack)) (bound : stack ≤ 5128 := by decide) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag t c₁ c₂) (AesGcm.Flag.sealGatherRoundsContract abi stack) :=
  Verified.of_onFlagCtx (.inr ht) (by decide) h₁
    (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h₂
      (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h) (frameSat_of_le (sig := Spec.Gcm.sealGatherPreparedSig) (by decide) bound (by decide) sealGather_satbase))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h hf => ⟨h.1, h.2.1, hf, h.2.2⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h _ => ⟨h.1, h.2.1⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (frameSat_of_le (sig := Spec.Gcm.sealGatherPreparedSig) (by decide) bound (by decide) sealGather_satF)

end VG.Proof.AesGcm.X86_64.Flag
