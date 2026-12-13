module

public import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.CheckCall
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.ModulusPolicyCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PhaseReturnCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PrepareCall
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.Screen
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.StageCTData
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Kernel
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Ffdh.ParameterCandidate.Shape
import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.LeavePhase
import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PhaseSetup
import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.StageCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Ffdh.ParameterCandidate.Shape
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.ModulusPolicyCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PhaseReturnCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.StageCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Call

/-! # FFDH parameter generation on x86-64: timing of a witness phase

`phaseTest_ct`: one modulus's witnesses and what follows them leak the same
in runs that agree on the public data; `testP_ct`: p's other witnesses.
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64 VG.Proof.RsaKeyGen.X86_64

/-- The public data after phase `q`: the octets it read. -/
def CandidatePublic.after (d : CandidatePublic) (q : Bool) (c : Checks) : CandidatePublic := { d with
  used := match d.decision q c with | none => d.used | some (_, rest) => d.p.rand.length - rest.length }

private theorem status_pass {r : Option (Bool × List Byte)} (h : policyStatus r = 1) :
    ∃ rest, r = some (true, rest) := by
  cases r with
  | none => contradiction
  | some ar =>
    obtain ⟨pass, rest⟩ := ar
    cases pass
    · simp [policyStatus] at h
    · exact ⟨rest, rfl⟩

theorem returned_next {q : Bool} {c : Checks} (d : CandidatePublic) (s : State)
    (h : PhaseReturned q c d s ∧ isa.eval .e s = some true) : OuterState (d.after q c) s := by
  have hs : policyStatus (d.decision q c) = 1 := of_decide_eq_true (by
    simpa only [eval, h.1.2.2.2, Option.some.injEq] using h.2)
  obtain ⟨rest, he⟩ := status_pass hs
  obtain ⟨n, ht, hd, hr⟩ := h.1.1
  have hrest : rest = d.p.rand.drop (d.used + n) := by
    change (match d.decision q c with
      | none => _ | some (pass, r) => _ ∧ r = d.p.rand.drop (d.used + n)) at hr
    rw [he] at hr
    exact hr.2
  have hcount : d.used + n = d.p.rand.length - rest.length := by
    rw [hrest, List.length_drop]
    omega_using [ht.bound]
  refine ⟨⟨?_, h.1.2.1, h.1.2.2.1⟩, hd⟩
  change CandidateTape d.p (match d.decision q c with | none => d.used | some (_, r) => d.p.rand.length - r.length) s
  rw [he]
  change CandidateTape d.p (d.p.rand.length - rest.length) s
  rw [← hcount]
  exact ht

theorem phaseTest_ct (U : Muls) (R : Preparation) (K : Kernel) {Φ : CandidatePublic → State → Prop}
    {prep next : Prog isa} (q : Bool) (c : Checks) (I : CandidateP → Prop)
    (hodd : ∀ d s, OuterValue q d s → I d.p → d.p.phaseValue q % 2 = 1)
    (hprep : RelCT isa (Two Φ) prep (Two fun d s => OuterValue q d s ∧ I d.p))
    (hnext : RelCT isa (Two fun d s => OuterState d s ∧ I d.p) next fun _ _ => True) :
    RelCT isa (Two Φ) (phaseTest U.mm R.code K.run prep q c next) fun _ _ => True := by
  unfold phaseTest
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine RelCT.seq hprep ?_
  refine RelCT.seq (R := Two fun d s => PhaseSet q c d s ∧ d.p.phaseValue q % 2 = 1 ∧ I d.p) (two_post
    (two_map CandidatePublic.outer (fun _ _ h => h.1.1.header) (phaseSetup_ct q c))
    (fun d s h => WP.mono (setup_phase q c d s h.1) fun _ ht => ⟨ht, hodd d s h.1 h.2, h.2⟩)) ?_
  refine RelCT.seq (R := Two fun d s => PhaseLoaded q c d s ∧ d.p.phaseValue q % 2 = 1 ∧ I d.p) (two_post
    (two_map (fun d : CandidatePublic => d) (fun _ _ h => h.1) (loadOutput_ct q c))
    (fun d s h => WP.mono (load_phase q c d s h.1) fun _ ht => ⟨ht, h.2⟩)) ?_
  refine RelCT.seq (R := Two fun d s => PhaseDone q c d s ∧ I d.p) (two_post
    (two_map (fun d : CandidatePublic => d) (fun _ _ h => ⟨h.1, h.2.1⟩) (modulusPolicy_ct U R K q c))
    (fun d s h => WP.mono (modulusPolicy_done U R K q c d s ⟨h.1, h.2.1⟩) fun _ ht => ⟨ht, h.2.2⟩)) ?_
  refine RelCT.seq (R := Two fun d s => PhaseReturned q c d s ∧ I d.p) (two_post
    (two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic)) (fun _ _ h => h.1.link) leaveStatus_ct)
    (fun d s h => WP.mono (phaseReturned q c d s h.1) fun _ ht => ⟨ht, h.2⟩)) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.1.2.2.2, h₂.1.2.2.2]) ?_
    (two_taint [] (pins_nil _) (by taint_decide))
  exact two_map (fun d : CandidatePublic => d.after q c) (fun d s h => ⟨returned_next d s ⟨h.1.1, h.2⟩, h.1.2⟩) hnext

theorem testP_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two OuterState) (testP U.mm R.code K.run) fun _ _ => True := by
  unfold testP
  refine (phaseTest_ct U R K false .rest (fun _ => True)
    (fun d _ h _ => (VG.Proof.Ffdh.ParameterCandidate.candidate_shape (bits := d.p.bits)
      (by omega_using [h.1.1.1.base.bits1]) _).1) ?_ ?_)
  · exact two_post (two_map CandidatePublic.outer (fun _ _ h => h.header) shapeOriginal_ct)
      (fun d s h => WP.mono (shape_outer d s h) fun _ ht => ⟨ht, trivial⟩)
  · exact two_map CandidatePublic.outer (fun _ _ h => h.1.header) shapeOriginal_ct

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

/-! # FFDH parameter generation on x86-64: timing of q's trial division and the witnesses -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64 VG.Proof.RsaKeyGen.X86_64

/-- q is odd: it passed its trial division. -/
def QOdd (p : CandidateP) : Prop := p.Q % 2 = 1

theorem testQ_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two fun d s => OuterState d s ∧ QOdd d.p) (testQ U.mm R.code K.run) fun _ _ => True := by
  unfold testQ
  refine phaseTest_ct U R K true .all QOdd (fun _ _ _ h => h) ?_
    (two_map (fun d : CandidatePublic => d) (fun _ _ h => h.1) (testP_ct U R K))
  refine RelCT.seq (R := Two fun d s => OuterValue false d s ∧ QOdd d.p) (two_post
    (two_map CandidatePublic.outer (fun _ _ h => h.1.header) shapeOriginal_ct)
    (fun d s h => WP.mono (shape_outer d s h.1) fun _ ht => ⟨ht, h.2⟩)) ?_
  exact two_post (two_map CandidatePublic.outer (fun _ _ h => h.1.1.header) halveOutput_ct)
    (fun d s h => WP.mono (halve_outer d s h.1) fun _ ht => ⟨ht, h.2⟩)

theorem testFirst_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two fun d s => OuterState d s ∧ QOdd d.p) (testFirst U.mm R.code K.run) fun _ _ => True := by
  unfold testFirst
  refine phaseTest_ct U R K false .first QOdd
    (fun d _ h _ => (VG.Proof.Ffdh.ParameterCandidate.candidate_shape (bits := d.p.bits)
      (by omega_using [h.1.1.1.base.bits1]) _).1) ?_ (testQ_ct U R K)
  exact two_post (two_map CandidatePublic.outer (fun _ _ h => h.1.header) shapeOriginal_ct)
    (fun d s h => WP.mono (shape_outer d s h.1) fun _ ht => ⟨ht, h.2⟩)

private theorem p_leave (d : CandidatePublic) (s : State)
    (h : (PhaseChecked false .all d s ∧ QOdd d.p) ∧ isa.eval .e s = some true) :
    WP isa (.block [VG.Impl.Rsa.X86_64.Crt.leave]) s (fun t => OuterState d t ∧ QOdd d.p) := by
  obtain ⟨_, hg, hp, _⟩ := h.1.1.1.2
  exact WP.mono (leavePhase_ok h.1.1.1.1.1 hg.rdi hp.link)
    fun _ ⟨ht, hd, _, _, _, k⟩ => ⟨⟨⟨ht, k.2.2.trans h.1.1.1.1.2.1, h.1.1.1.1.2.2⟩, hd⟩, h.1.2⟩

/-- p's whole trial division, once q has passed its own. -/
theorem sieveP_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two fun d s => OuterState d s ∧ QOdd d.p) (sieveP U.mm R.code K.run) fun _ _ => True := by
  unfold sieveP
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine RelCT.seq (R := Two fun d s => OuterValue false d s ∧ QOdd d.p)
    (two_post (two_map CandidatePublic.outer (fun _ _ h => h.1.header) shapeOriginal_ct)
    (fun d s h => WP.mono (shape_outer d s h.1) fun _ ht => ⟨ht, h.2⟩)) ?_
  refine RelCT.seq (R := Two fun d s => PhaseSet false .all d s ∧ QOdd d.p) (two_post
    (two_map CandidatePublic.outer (fun _ _ h => h.1.1.header) (phaseSetup_ct false .all))
    (fun d s h => WP.mono (setup_phase false .all d s h.1) fun _ ht => ⟨ht, h.2⟩)) ?_
  refine RelCT.seq (R := Two fun d s => PhaseLoaded false .all d s ∧ QOdd d.p)
    (two_post (two_map (fun d : CandidatePublic => d) (fun _ _ h => h.1) (loadOutput_ct false .all))
    (fun d s h => WP.mono (load_phase false .all d s h.1) fun _ ht => ⟨ht, h.2⟩)) ?_
  refine RelCT.seq (R := Two fun d s => PhaseChecked false .all d s ∧ QOdd d.p)
    (two_post (two_map (fun d : CandidatePublic => d) (fun _ _ h => h.1) (primeCheck_ct false .all))
    (fun d s h => WP.mono (prime_checked false .all d s h.1) fun _ ht => ⟨ht, h.2⟩)) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.1.2, h₂.1.2]) ?_ ?_
  · exact RelCT.seq (two_post
      (two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic)) (fun _ _ h => h.1.1.1.link) leave_ct)
      p_leave) (testFirst_ct U R K)
  · exact two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic))
      (fun _ _ h => h.1.1.1.link) innerReject_ct

private theorem q_leave (d : CandidatePublic) (s : State)
    (h : PhaseChecked true .all d s ∧ isa.eval .e s = some true) :
    WP isa (.block [VG.Impl.Rsa.X86_64.Crt.leave]) s (fun t => OuterState d t ∧ QOdd d.p) := by
  have hs : d.p.sieved (d.p.phaseValue true) = true := by
    simpa only [eval, h.1.2, Option.some.injEq] using h.2
  obtain ⟨_, hg, hp, _⟩ := h.1.1.2
  exact WP.mono (leavePhase_ok h.1.1.1.1 hg.rdi hp.link)
    fun _ ⟨ht, hd, _, _, _, k⟩ => ⟨⟨⟨ht, k.2.2.trans h.1.1.1.2.1, h.1.1.1.2.2⟩, hd⟩, odd_of_sieved hs⟩

theorem sieveQ_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two (OuterValue false)) (sieveQ U.mm R.code K.run) fun _ _ => True := by
  unfold sieveQ
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine RelCT.seq (two_post
    (two_map CandidatePublic.outer (fun _ _ h => h.1.header) halveOutput_ct) halve_outer) ?_
  refine RelCT.seq (two_post
    (two_map CandidatePublic.outer (fun _ _ h => h.1.header) (phaseSetup_ct true .all)) (setup_phase true .all)) ?_
  refine RelCT.seq (two_post (loadOutput_ct true .all) (load_phase true .all)) ?_
  refine RelCT.seq (two_post (primeCheck_ct true .all) (prime_checked true .all)) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.2, h₂.2]) ?_ ?_
  · exact RelCT.seq (two_post
      (two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic)) (fun _ _ h => h.1.1.link) leave_ct)
      q_leave) (sieveP_ct U R K)
  · exact two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic))
      (fun _ _ h => h.1.1.link) innerReject_ct

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

/-! ### `Ffdh.X86_64.ParameterCandidate.GeneratorCT`, which only this module used -/

section

/-! # FFDH parameter generation on x86-64: timing of the requested generator policy -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Rsa.X86_64.Crt (sLink ws)
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.MlKem.X86_64 VG.Proof.RsaKeyGen.X86_64

private theorem generator_header (d : CandidatePublic) (s : State) (h : PhaseLoaded false .all d s) :
    WP isa (.block [.mov .rax (.mem (hdr sLink)), .mov .rdx (.mem (ws .rax oGen))]) s
      (fun t => InnerHeader (d.inner false) t ∧ t.gpr .rdx = (d.inner false).gen) := by
  obtain ⟨mi, hg, hp, _⟩ := h.2
  have hb := h.1.1.base
  have hgen := hb.hdr (oGen, BitVec.ofNat 64 d.p.gen) (by simp [CandidateP.headers])
  have hrd := hb.scr.ld (show 8 * oGen + 8 ≤ d.p.Z by change 88 ≤ d.p.Z; omega_using [hb.header_room])
  have hlinkrd := hg.scr.ld (show 8 * sLink + 8 ≤ d.p.Z - 256 by
    have hz := (hb.phase_dims false).z
    change 136 ≤ d.p.Z - 256; unfold slot hdrBytes at hz; omega_using [hz])
  refine WP.mono (WP.keep [.rax, .rdx] (Q := fun t => t.gpr .rdx = BitVec.ofNat 64 d.p.gen ∧ t.mem = s.mem)
    (by xrun [State.ea, hdr, ws, hdrOff, hg.rdi, hp.link, hgen, hrd, hlinkrd]) rfl)
    fun t ⟨⟨hdx, hm⟩, k⟩ => ?_
  have hgt : Good t (off d.p.B 256) (d.p.Z - 256) (d.p.phaseWords false) mi :=
    ⟨hg.scr.congr k.2.2, (k.gpr (by decide)).trans hg.rdi, by rw [hm]; exact hg.hdr⟩
  exact ⟨⟨h.1.2.2, good_hp hgt (k.2.2.trans h.1.2.1)⟩, hdx⟩

theorem generatorPolicy_ct : RelCT isa (Two (PhaseLoaded false .all)) generatorPolicy fun _ _ => True := by
  unfold generatorPolicy
  exact RelCT.seq (two_post
    (two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic)) (fun _ _ h => h.link) generatorHead_ct)
    generator_header) (two_map (fun d : CandidatePublic => d.inner false) (fun _ _ h => h) inner_generator_ct)

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! ### `Ffdh.X86_64.ParameterCandidate.InitialStages`, which only this module used -/

section

/-! # FFDH parameter generation on x86-64: retain the initial candidate through trial checks -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.MlKem.X86_64

def CandidatePublic.afterCandidate (d : CandidatePublic) : CandidatePublic := { d with used := d.p.k }

theorem consume_initial (d : CandidatePublic) (s : State) (h : OuterValue false d s ∧ d.used = 0) :
    WP isa (.block consumeCandidate) s (OuterValue false d.afterCandidate) := by
  have ht : CandidateTape d.p 0 s := by simpa only [h.2] using h.1.1.1.1
  exact WP.mono (consumeCandidate_ok ht h.1.1.2 d.available)
    fun t ⟨ht', _, _, k, hv⟩ => ⟨⟨⟨ht', k.2.2.trans h.1.1.1.2.1, h.1.1.1.2.2⟩,
      (k.gpr (by decide)).trans h.1.1.2⟩, by
        change Spec.Rsa.os2ip (Spec.Rsa.bytesAt t.mem d.p.op d.p.k) = d.p.P
        rw [hv]; exact h.1.2⟩

def InitialLoaded (d : CandidatePublic) (s : State) : Prop :=
  PhaseLoaded false .all d s ∧ Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem d.p.op d.p.k) = d.p.P

theorem load_initial (d : CandidatePublic) (s : State) (h : PhaseSet false .all d s) :
    WP isa loadOutput s (InitialLoaded d) := by
  obtain ⟨mi, hg, hp, hv⟩ := h.2
  exact WP.mono (loadOutput_ok h.1.1 hg hp hv)
    fun _ ⟨ht, hgt, hpt, hnt, _, _, k, hbytes⟩ =>
      ⟨⟨⟨ht, k.2.2.trans h.1.2.1, h.1.2.2⟩, mi, hgt, hpt, hnt⟩, by rw [hbytes]; exact hv⟩

def InitialGenerator (d : CandidatePublic) (s : State) : Prop :=
  InitialLoaded d s ∧ s.zf = some d.p.congruent

theorem generator_initial (d : CandidatePublic) (s : State) (h : InitialLoaded d s) :
    WP isa generatorPolicy s (InitialGenerator d) := by
  obtain ⟨mi, hg, hp, hn⟩ := h.1.2
  exact WP.mono (generatorCheck_state_ok h.1.1.1 hg hp hn)
    fun _ ⟨ht, hgt, hpt, hnt, hz, hm, k⟩ =>
      ⟨⟨⟨⟨ht, k.2.2.trans h.1.1.2.1, h.1.1.2.2⟩, mi, hgt, hpt, hnt⟩,
        by rw [hm]; exact h.2⟩, hz⟩

def InitialEarly (d : CandidatePublic) (s : State) : Prop :=
  InitialLoaded d s ∧ s.zf = some (earlyOk d.p.P)

theorem early_initial (d : CandidatePublic) (s : State) (h : InitialLoaded d s) :
    WP isa earlyCheck s (InitialEarly d) := by
  obtain ⟨mi, hg, hp, hn⟩ := h.1.2
  exact WP.mono (earlyCheck_state_ok h.1.1.1 hg hp hn)
    fun _ ⟨ht, hgt, hpt, hnt, hz, _, _, k, hbytes⟩ =>
      ⟨⟨⟨⟨ht, k.2.2.trans h.1.1.2.1, h.1.1.2.2⟩, mi, hgt, hpt, hnt⟩,
        by rw [hbytes]; exact h.2⟩, hz⟩

theorem leave_initial (d : CandidatePublic) (s : State) (h : InitialLoaded d s) :
    WP isa (.block [VG.Impl.Rsa.X86_64.Crt.leave]) s (OuterValue false d) := by
  obtain ⟨_, hg, hp, _⟩ := h.1.2
  exact WP.mono (leavePhase_ok h.1.1.1 hg.rdi hp.link)
    fun _ ⟨ht, hd, hm, _, _, k⟩ => ⟨⟨⟨ht, k.2.2.trans h.1.1.2.1, h.1.1.2.2⟩, hd⟩,
      by rw [hm]; exact h.2⟩

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! # FFDH parameter generation on x86-64: timing of the complete candidate flow -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64

theorem candidateFilter_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two (OuterValue false)) (candidateFilter U.mm R.code K.run) fun _ _ => True := by
  unfold candidateFilter
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine RelCT.seq (two_post
    (two_map CandidatePublic.outer (fun _ _ h => h.1.header) (phaseSetup_ct false .all)) (setup_phase false .all)) ?_
  refine RelCT.seq (two_post (loadOutput_ct false .all) load_initial) ?_
  refine RelCT.seq (two_post
    (two_map (fun d : CandidatePublic => d) (fun _ _ h => h.1) generatorPolicy_ct) generator_initial) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.2, h₂.2]) ?_ ?_
  · refine RelCT.seq (two_post
      (two_map (fun d : CandidatePublic => d) (fun _ _ h => h.1.1.1) (earlyCheck_ct false .all))
      (fun d s h => early_initial d s h.1.1)) ?_
    refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.2, h₂.2]) ?_ ?_
    · exact RelCT.seq (two_post
        (two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic)) (fun _ _ h => h.1.1.1.link) leave_ct)
        (fun d s h => leave_initial d s h.1.1)) (sieveQ_ct U R K)
    · exact two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic)) (fun _ _ h => h.1.1.1.link) innerReject_ct
  · exact two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic)) (fun _ _ h => h.1.1.1.link) innerReject_ct

/-- The candidate's state after the generator's comparison. -/
private theorem screen_head (d : CandidatePublic) (s : State) (h : OuterValue false d s) :
    WP isa (.block [.mov .rdx (.mem (VG.Impl.Bignum.X86_64.hdr oGen)), .alu .cmp .rdx (.imm 2)]) s
      fun t => OuterValue false d t ∧ t.zf = some (decide (d.p.gen = 2)) := by
  have ht := h.1.1.1
  have hrdh : ∀ j < 32, InRegions (s.rd ++ s.wr) (VG.Proof.Bignum.off d.p.B (8 * j)) 8 :=
    fun j hj => ht.base.scr.ld (by omega_using [hj, ht.base.header_room])
  have hGen := ht.base.hdr (oGen, BitVec.ofNat 64 d.p.gen) (by simp [CandidateP.headers])
  refine WP.mono (WP.keep [.rdx] (Q := fun u => u.zf = some (decide (d.p.gen = 2)) ∧ u.mem = s.mem)
    (by
      xrun [State.ea, VG.Impl.Bignum.X86_64.hdr, h.1.2, hdrOff, hGen, hrdh oGen (by decide)]
      exact ofNat_sub_beq (N := 2) (by rcases ht.base.gen with h | h <;> rw [h] <;> decide) (by decide)) rfl)
    fun u ⟨⟨hz, hm⟩, k⟩ => ⟨⟨⟨⟨(ht.same_mem hm k (by decide)).1, k.2.2.trans h.1.1.2.1, h.1.1.2.2⟩,
      (k.gpr (by decide)).trans h.1.2⟩, by rw [hm]; exact h.2⟩, hz⟩

/-- The screen's flag, for the public candidate. -/
private theorem screen_value (d : CandidatePublic) (s : State) (h : OuterValue false d s) :
    WP isa outerScreen s fun t => OuterValue false d t ∧ t.zf = some (screen d.p.gen d.p.P) := by
  have ht := h.1.1.1
  refine WP.mono (outerScreen_ok ht h.1.2) fun u ⟨hz, hm, k⟩ => ⟨⟨⟨⟨(ht.same_mem hm k (by decide)).1,
    k.2.2.trans h.1.1.2.1, h.1.1.2.2⟩, (k.gpr (by decide)).trans h.1.2⟩, by rw [hm]; exact h.2⟩, ?_⟩
  rw [hz]; congr 2; exact h.2

theorem outerScreen_ct : RelCT isa (Two (OuterValue false)) outerScreen fun _ _ => True := by
  unfold outerScreen
  refine RelCT.seq (two_post (two_map CandidatePublic.outer (fun _ _ h => h.1.header) screenHead_ct)
    screen_head) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.2, h₂.2]) ?_ ?_
  · exact two_map CandidatePublic.outer (fun _ _ h => h.1.1.1.header) byteScreen2_ct
  · exact two_map CandidatePublic.outer (fun _ _ h => h.1.1.1.header) byteScreen5_ct

private theorem shape_initial (d : CandidatePublic) (s : State) (h : OuterState d s ∧ d.used = 0) :
    WP isa shapeOriginal s (fun t => OuterValue false d t ∧ d.used = 0) :=
  WP.mono (shape_outer d s h.1) fun _ ht => ⟨ht, h.2⟩

theorem testCandidate_ct (U : Muls) (R : Preparation) (K : Kernel) :
    RelCT isa (Two fun d s => OuterState d s ∧ d.used = 0) (testCandidate U.mm R.code K.run) fun _ _ => True := by
  unfold testCandidate
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine RelCT.seq (two_post
    (two_map CandidatePublic.outer (fun _ _ h => h.1.header) shapeOriginal_ct)
    shape_initial) ?_
  refine RelCT.seq (two_post
    (two_map CandidatePublic.outer (fun _ _ h => h.1.1.header) consumeCandidate_ct) consume_initial) ?_
  refine two_map CandidatePublic.afterCandidate (fun _ _ h => h) ?_
  refine RelCT.seq (two_post outerScreen_ct screen_value) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.2, h₂.2]) ?_ ?_
  · exact two_map id (fun _ _ h => h.1.1) (candidateFilter_ct U R K)
  · exact two_map CandidatePublic.outer (fun _ _ h => h.1.1.1.header) screenReject_ct

end VG.Proof.Ffdh.X86_64.ParameterCandidate
