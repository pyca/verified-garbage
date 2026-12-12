module

public import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
public import VerifiedGarbage.Proof.Ffdh.Contract
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.EntryCTData
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PrepareCall
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.StageCTData
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Kernel
import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.Body
import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.CandidateCT
import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.EntryCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.MillerRabin.X86_64.StageFrame
meta import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.CandidateCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.EntryCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.EntryCTData
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.MillerRabin.X86_64.Kernel

/-! # FFDH parameter generation on x86-64: timing of the callable body -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64 (hdr)
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64 VG.Proof.RsaKeyGen.X86_64

def EntryGuard (p : CandidateP) (s : State) : Prop := Entered p s ∧ s.cf = some (decide (p.rand.length < p.k))

private theorem guard_after (p : CandidateP) (s : State) (h : Entered p s) :
    WP isa (.block [.mov .rax (.mem (hdr oRandLeft)), .alu .cmp .rax (.mem (hdr oLen))]) s (EntryGuard p) := by
  obtain ⟨ht, hd, hw, hk⟩ := h
  have hlen := ht.base.hdr (oLen, BitVec.ofNat 64 p.k) (by simp [CandidateP.headers])
  have hleft : word s.mem p.B (8 * oRandLeft) = BitVec.ofNat 64 p.rand.length := by simpa using ht.left
  have hrd : ∀ j < 32, InRegions (s.rd ++ s.wr) (off p.B (8 * j)) 8 :=
    fun j hj => ht.base.scr.ld (by omega_using [hj, ht.base.header_room])
  refine WP.mono (WP.keep [.rax] (Q := fun t => t.cf = some (decide (p.rand.length < p.k)) ∧ t.mem = s.mem)
    (by
      xrun [State.ea, hdr, hdrOff, hd, hlen, hleft, hrd oRandLeft (by decide), hrd oLen (by decide)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht.base.randLen,
        Nat.mod_eq_of_lt (show p.k < 2 ^ 64 by omega_using [ht.base.widths.2])]) rfl)
    fun t ⟨⟨hz, hm⟩, k⟩ => ?_
  exact ⟨⟨(ht.same_mem hm k (by decide)).1, (k.gpr (by decide)).trans hd, k.2.2.trans hw, hk⟩, hz⟩

private theorem guard_full {s₁ s₂ : State}
    (h : Two (fun p s => EntryGuard p s ∧ isa.eval .b s = some false) s₁ s₂) :
    Two (fun d s => OuterState d s ∧ d.used = 0) s₁ s₂ := by
  refine two_bind (fun p t₁ t₂ h₁ h₂ => ?_) h
  have ha : p.k ≤ p.rand.length := by
    have hx : decide (p.rand.length < p.k) = false := by simpa only [eval, h₁.1.2, Option.some.injEq] using h₁.2
    omega_using [of_decide_eq_false hx]
  let d : CandidatePublic := ⟨p, 0, candidateWr p, ha⟩
  exact ⟨d, ⟨⟨⟨h₁.1.1.1, h₁.1.1.2.2.1, h₁.1.1.2.2.2⟩, h₁.1.1.2.1⟩, rfl⟩,
    ⟨⟨⟨h₂.1.1.1, h₂.1.1.2.2.1, h₂.1.1.2.2.2⟩, h₂.1.1.2.1⟩, rfl⟩⟩

theorem body_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two CR) (body U.mm R.code K.run) fun _ _ => True := by
  unfold body
  refine RelCT.seq (RelCT.block_append (RelCT.seq entry_ct
    (two_piece [.rdi] (fun _ _ _ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst r; exact h₁.2.1.trans h₂.2.1.symm)
      (by taint_decide) guard_after))) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.2, h₂.2])
    (two_taint [] (pins_nil _) (by taint_decide)) ?_
  exact (testCandidate_ct U R K).mono (fun _ _ h => guard_full h) (fun _ _ h => h)

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

/-! # FFDH parameter generation on x86-64: constant time under the public tape contract -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64

def finishPublic (p : CandidateP) : OuterPublic :=
  ⟨p.B, candidateWr p, p.op, p.k, p.up, p.bits,
    Proof.Ffdh.candidateStatus (Spec.Ffdh.sievedParameterCandidate p.bits p.gen p.rand), p.rp⟩

private theorem body_finish (U : Muls) (R : Preparation) (K : Kernel) (p : CandidateP) (s : State) (h : CR p s) :
    WP isa (body U.mm R.code K.run) s (FinishHeader (finishPublic p)) := by
  have hk := pc_kw h.1
  have hw := pc_wr h.1
  cases h.2
  refine WP.mono (body_ok U R K (pcCtx_of h.1)) fun t ⟨used, ht, hd, hr, _, _, k⟩ => ?_
  refine ⟨hk.kw, hd, k.2.2.trans hw, ?_⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · simp only [finishPublic, outerSlots, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    all_goals exact ht.base.hdr _ (by simp [CandidateP.headers])
  · simp only [List.mem_singleton] at he; subst e
    exact hr.1

theorem code_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two CR) (VG.Impl.Ffdh.X86_64.ParameterCandidate.code U.mm R.code K.run) fun _ _ => True := by
  unfold VG.Impl.Ffdh.X86_64.ParameterCandidate.code
  exact RelCT.seq (two_post (body_ct U R K) (body_finish U R K))
    (two_map finishPublic (fun _ _ h => h) finish_ct)

theorem pc_constantTime (U : Muls) (R : Preparation) (K : Kernel) :
    ConstantTime isa pcContract.pre pcContract.pub
      (VG.Impl.Ffdh.X86_64.ParameterCandidate.code U.mm R.code K.run) := by
  refine RelCT.constantTime ((code_ct U R K).mono
    (fun s₁ s₂ ⟨h₁, h₂, hp⟩ => ⟨candidateOfState s₁, ⟨h₁, rfl⟩, h₂, ?_⟩) fun _ _ h => h)
  obtain ⟨hsp, hbytes, r0, r1, r2, r3, r4, r5, a1, a2⟩ := hp
  have hrand := ((List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hbytes)
  simp only [candidateOfState, r0, r1, r2, r3, r4, r5, a2, hsp, hrand]

end VG.Proof.Ffdh.X86_64.ParameterCandidate
