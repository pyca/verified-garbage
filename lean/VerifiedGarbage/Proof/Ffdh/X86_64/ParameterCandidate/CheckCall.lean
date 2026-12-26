module

public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.CheckPrime
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.LinkCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PrepareCall
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.StageCTData
import VerifiedGarbage.Proof.Bignum.X86_64.PcCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.CheckPrime
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.StageCTData
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-! # FFDH parameter generation on x86-64: timing of either modulus's sieve -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Proof.MlKem.X86_64 VG.Proof.RsaKeyGen.X86_64
open VG.Impl.Bignum.X86_64.Public VG.Impl.RsaKeyGen.X86_64.Candidate

theorem PhaseLoaded.header {q : Bool} {c : Checks} {d : CandidatePublic} {s : State} (h : PhaseLoaded q c d s) :
    InnerHeader (d.inner q) s := by
  obtain ⟨_, hg, _, _⟩ := h.2
  exact ⟨h.1.2.2, good_hp hg h.1.2.1⟩

def OddChecked (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) : Prop :=
  PhaseLoaded q c d s ∧ s.zf = some (decide (d.p.phaseValue q % 2 = 1))

private theorem odd_checked (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) (h : PhaseLoaded q c d s) :
    WP isa (.block oddTest) s (OddChecked q c d) := by
  obtain ⟨mi, hg, hp, hn⟩ := h.2
  refine WP.mono (oddTest_ok hg (h.1.1.base.phase_dims q).z
    (by omega_using [(h.1.1.base.phase_room q).1])) fun t ⟨hz, hm, k⟩ => ?_
  have ht := (h.1.1.same_mem hm k (by decide)).1
  have hgt : Good t (off d.p.B 256) (d.p.Z - 256) (d.p.phaseWords q) mi :=
    ⟨hg.scr.congr k.2.2, (k.gpr (by decide)).trans hg.rdi, by rw [hm]; exact hg.hdr⟩
  exact ⟨⟨⟨ht, k.2.2.trans h.1.2.1, h.1.2.2⟩, mi, hgt,
    ⟨by rw [hm]; exact hp.bits, by rw [hm]; exact hp.len,
      by rw [hm]; exact hp.checks, by rw [hm]; exact hp.link⟩,
    by rw [hm]; exact hn⟩, by simpa only [hn] using hz⟩

theorem PhaseLoaded.link {q : Bool} {c : Checks} {d : CandidatePublic} {s : State} (h : PhaseLoaded q c d s) :
    LinkHeader ⟨d.p.B, d.wr⟩ s := by
  obtain ⟨_, hg, hp, _⟩ := h.2
  exact ⟨h.1.2.2, hg.rdi, h.1.2.1, fun e he => by
    simp only [List.mem_singleton] at he; subst e; exact hp.link⟩

/-- The sieve's state: the phase, and the requested width in RDX. -/
def SieveIn (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) : Prop :=
  PhaseLoaded q c d s ∧ s.gpr .rdx = BitVec.ofNat 64 d.p.bits

/-- The requested width, for the sieve's count, through the link. -/
private theorem bits_header (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) (h : PhaseLoaded q c d s) :
    WP isa (.block sieveBits) s (SieveIn q c d) := by
  obtain ⟨mi, hg, hp, hn⟩ := h.2
  have hb := h.1.1.base
  have hbits := hb.hdr (oBits, BitVec.ofNat 64 d.p.bits) (by simp [CandidateP.headers])
  have hrd := hb.scr.ld (show 8 * oBits + 8 ≤ d.p.Z by change 80 ≤ d.p.Z; omega_using [hb.header_room])
  have hlinkrd := hg.scr.ld (show 8 * VG.Impl.Rsa.X86_64.Crt.sLink + 8 ≤ d.p.Z - 256 by
    have hz := (hb.phase_dims q).z
    change 136 ≤ d.p.Z - 256; unfold slot VG.Impl.Bignum.hdrBytes at hz; omega_using [hz])
  refine WP.mono (WP.keep [.rax, .rdx] (Q := fun t => t.gpr .rdx = BitVec.ofNat 64 d.p.bits ∧ t.mem = s.mem)
    (by xrun [sieveBits, State.ea, VG.Impl.Bignum.X86_64.hdr, VG.Impl.Rsa.X86_64.Crt.ws, hdrOff, hg.rdi,
      hp.link, hbits, hrd, hlinkrd]) rfl)
    fun t ⟨⟨hdx, hm⟩, k⟩ => ?_
  have ht := (h.1.1.same_mem hm k (by decide)).1
  have hgt : Good t (off d.p.B 256) (d.p.Z - 256) (d.p.phaseWords q) mi :=
    ⟨hg.scr.congr k.2.2, (k.gpr (by decide)).trans hg.rdi, by rw [hm]; exact hg.hdr⟩
  exact ⟨⟨⟨ht, k.2.2.trans h.1.2.1, h.1.2.2⟩, mi, hgt,
    ⟨by rw [hm]; exact hp.bits, by rw [hm]; exact hp.len,
      by rw [hm]; exact hp.checks, by rw [hm]; exact hp.link⟩, by rw [hm]; exact hn⟩, hdx⟩

/-! ## The sieve, which stops at the candidate's first divisor

The candidate is the tape's, which the contract makes public, so both runs
divide by the same number of the table's words (`firstHit`). -/

/-- The sizes the sieve's lemmas need, for phase `q`. -/
def SieveRoom (q : Bool) (d : CandidatePublic) : Prop :=
  slot (d.p.phaseWords q) 8 ≤ d.p.Z - 256 ∧ slot (d.p.phaseWords q) aTab + 2048 ≤ d.p.Z - 256 ∧
    1 ≤ d.p.phaseWords q ∧ d.p.phaseWords q < 2 ^ 31 ∧ d.p.bits < 2 ^ 32

/-- The sieve's loop after `j` of its `N` words of the table, for the public candidate. -/
def SieveAt (q : Bool) (d : CandidatePublic) (N j : Nat) (s : State) : Prop :=
  SieveRoom q d ∧ InnerHeader (d.inner q) s ∧ s.wr = d.wr ∧ ∃ mi,
    TLInv s (off d.p.B 256) (d.p.Z - 256) (d.p.phaseWords q) (slot (d.p.phaseWords q) aTab)
      N mi j s ∧
    VG.Proof.Bignum.word s.mem (off d.p.B 256) (8 * kT2) = mask (anyPre (d.p.phaseValue q) (4 * j)) ∧
    wv s.mem (off d.p.B 256) (slot (d.p.phaseWords q) aN) (d.p.phaseWords q) = d.p.phaseValue q

/-- The words a sieve of `N` words divides by. -/
noncomputable def sieveWords (q : Bool) (d : CandidatePublic) (N : Nat) : Nat :=
  firstHit (d.p.phaseValue q) N

private theorem sieveCount_le (bits : Nat) : sieveCount bits ≤ 256 ∧ 1 ≤ sieveCount bits := by
  unfold sieveCount; split <;> omega_using []

private theorem prefix_at (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) (h : SieveIn q c d s) :
    WP isa sievePrefix s fun t => 0 < sieveWords q d (sieveCount d.p.bits) ∧
      SieveAt q d (sieveCount d.p.bits) 0 t := by
  obtain ⟨mi, hg, _, hn⟩ := h.1.2
  have hb := h.1.1.1.base
  have room : SieveRoom q d := ⟨(hb.phase_dims q).z, hb.phase_table_room q,
    by omega_using [(hb.phase_room q).1], by omega_using [(hb.phase_room q).2.1],
    by omega_using [hb.bits2]⟩
  refine WP.mono (sievePrefix_ok hg room.1 room.2.1 room.2.2.2.1 room.2.2.2.2 h.2) fun t hS => ?_
  have hwr : t.wr = d.wr := hS.keep.2.2.trans h.1.1.2.1
  have hpos := firstHit_pos (c := d.p.phaseValue q) (sieveCount_le d.p.bits).2
  refine ⟨by unfold sieveWords; omega_using [hpos], room, ⟨h.1.1.2.2, good_hp hS.inv.good hwr⟩, hwr, mi, hS.inv, ?_, ?_⟩
  · rw [hS.flag, hS.c, hn]
  · rw [hS.c, hn]

private theorem word_at (q : Bool) (d : CandidatePublic) {N : Nat} (hN : N ≤ 256 ∧ 1 ≤ N) (j : Nat)
    (s : State) (hj : j < sieveWords q d N) (h : SieveAt q d N j s) :
    WP isa (VG.Impl.Bignum.X86_64.seqs sieveWord) s fun t =>
      isa.eval .ne t = some (decide (j + 1 < sieveWords q d N)) ∧
      (j + 1 < sieveWords q d N → SieveAt q d N (j + 1) t) ∧
      (j + 1 = sieveWords q d N → InnerHeader (d.inner q) t) := by
  obtain ⟨room, hh, hwr, mi, hI, hf, hc⟩ := h
  have hle := firstHit_le (d.p.phaseValue q) N
  refine WP.mono (eeIter_ok room.1 room.2.2.1 room.2.2.2.1 room.2.1 hN.1 (by unfold sieveWords at hj; omega_using [hj, hle])
    hI (by rw [hf, hc])) fun t ⟨hz, hI', hf'⟩ => ?_
  have hz' : t.zf = some (decide (j + 1 = sieveWords q d N)) := by
    rw [hz, hc]; unfold sieveWords; rw [firstHit_exit hj]
  have hwr' : t.wr = d.wr := hI'.keep.2.2.trans hwr
  have hht : InnerHeader (d.inner q) t := ⟨hh.1, good_hp hI'.good hwr'⟩
  refine ⟨?_, fun hlt => ⟨room, hht, hwr', mi, ⟨hI'.good, hI'.r13, hI'.n, hI'.tab, rfl, Frm.refl _ _ _,
    Keep.refl _ _⟩, by rw [hf', hc], by rw [hI'.c, hc]⟩, fun _ => hht⟩
  simp only [eval, hz', Option.map_some]
  congr 1
  by_cases h1 : j + 1 = sieveWords q d N
  · simp [h1]
  · have : j + 1 < sieveWords q d N := by omega_using [hj, h1]
    simp [h1, this]

/-- The sieve takes the same time in both runs: its loop stops at the same
word of the table, the public candidate's first divisor's. -/
theorem sieve_ct (q : Bool) (c : Checks) : RelCT isa (Two (SieveIn q c)) sieve fun _ _ => True := by
  unfold sieve
  refine RelCT.seq (two_post (two_map (fun d : CandidatePublic => (d.inner q, BitVec.ofNat 64 d.p.bits))
    (fun _ _ h => ⟨h.1.header, h.2⟩) inner_sievePrefix_ct) (prefix_at q c)) ?_
  refine RelCT.seq ((two_loop (Φ := fun d j s => SieveAt q d (sieveCount d.p.bits) j s)
    (Ψ := fun d s => InnerHeader (d.inner q) s)
    (fun d => sieveWords q d (sieveCount d.p.bits)) (two_map (fun p : CandidatePublic × Nat => (p.1.inner q, p.2))
      (fun _ _ h => by obtain ⟨_, hh, _, _, hI, _⟩ := h.2; exact ⟨hh, hI.r13⟩) inner_sieveWord_ct)
    (fun d j s hj h => word_at q d (sieveCount_le d.p.bits) j s hj h)).mono (fun _ _ ⟨d, h₁, h₂⟩ => ⟨d, h₁, h₂⟩) fun _ _ h => h) ?_
  exact two_map (fun d : CandidatePublic => d.inner q) (fun _ _ h => h) inner_sieveTail_ct

theorem primeCheck_ct_inline (q : Bool) (c : Checks) : RelCT isa (Two (PhaseLoaded q c)) primeCheckInline fun _ _ => True := by
  unfold primeCheckInline
  refine RelCT.seq (two_post
    (two_map (fun d : CandidatePublic => d.inner q) (fun _ _ h => h.header) inner_oddTest_ct)
    (odd_checked q c)) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.2, h₂.2]) ?_
    (two_taint [] (pins_nil _) (by taint_decide))
  refine RelCT.seq (two_post
    (two_map (fun d : CandidatePublic => (⟨d.p.B, d.wr⟩ : LinkPublic)) (fun _ _ h => h.1.1.link) sieveBits_ct)
    (fun d s h => bits_header q c d s h.1.1)) ?_
  exact sieve_ct q c

/-- The table, and `firstWords` of its words. -/
private theorem prefixN_at (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) (h : PhaseLoaded q c d s) :
    WP isa (sievePrefixN firstWords) s fun t => 0 < sieveWords q d firstWords ∧
      SieveAt q d firstWords 0 t := by
  obtain ⟨mi, hg, _, hn⟩ := h.2
  have hb := h.1.1.base
  have room : SieveRoom q d := ⟨(hb.phase_dims q).z, hb.phase_table_room q,
    by omega_using [(hb.phase_room q).1], by omega_using [(hb.phase_room q).2.1],
    by omega_using [hb.bits2]⟩
  refine WP.mono (sievePrefixN_ok hg room.1 room.2.1 room.2.2.2.1 (by decide)) fun t hS => ?_
  have hwr : t.wr = d.wr := hS.keep.2.2.trans h.1.2.1
  have hpos := firstHit_pos (c := d.p.phaseValue q) (N := firstWords) (by decide)
  refine ⟨by unfold sieveWords; omega_using [hpos], room, ⟨h.1.2.2, good_hp hS.inv.good hwr⟩, hwr, mi, hS.inv, ?_, ?_⟩
  · rw [hS.flag, hS.c, hn]
  · rw [hS.c, hn]

/-- The sieve by the table's first words takes the same time in both runs,
as the whole sieve does. -/
theorem sieveFirst_ct (q : Bool) (c : Checks) : RelCT isa (Two (PhaseLoaded q c)) sieveFirst fun _ _ => True := by
  unfold sieveFirst
  refine RelCT.seq (two_post (two_map (fun d : CandidatePublic => d.inner q)
    (fun _ _ h => h.header) inner_sievePrefixN_ct) (prefixN_at q c)) ?_
  refine RelCT.seq ((two_loop (Φ := fun d j s => SieveAt q d firstWords j s)
    (Ψ := fun d s => InnerHeader (d.inner q) s)
    (fun d => sieveWords q d firstWords) (two_map (fun p : CandidatePublic × Nat => (p.1.inner q, p.2))
      (fun _ _ h => by obtain ⟨_, hh, _, _, hI, _⟩ := h.2; exact ⟨hh, hI.r13⟩) inner_sieveWord_ct)
    (fun d j s hj h => word_at q d (by decide) j s hj h)).mono
      (fun _ _ ⟨d, h₁, h₂⟩ => ⟨d, h₁, h₂⟩) fun _ _ h => h) ?_
  exact two_map (fun d : CandidatePublic => d.inner q) (fun _ _ h => h) inner_sieveTail_ct

theorem earlyCheck_ct_inline (q : Bool) (c : Checks) : RelCT isa (Two (PhaseLoaded q c)) earlyCheckInline fun _ _ => True := by
  unfold earlyCheckInline
  refine RelCT.seq (two_post
    (two_map (fun d : CandidatePublic => d.inner q) (fun _ _ h => h.header) inner_oddTest_ct)
    (odd_checked q c)) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => by simp [eval, h₁.2, h₂.2]) ?_
    (two_taint [] (pins_nil _) (by taint_decide))
  exact two_map (fun d : CandidatePublic => d) (fun _ _ h => h.1.1) (sieveFirst_ct q c)

def PhaseChecked (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) : Prop :=
  PhaseLoaded q c d s ∧ s.zf = some (d.p.sieved (d.p.phaseValue q))

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

/-! # Shared FFDH candidate checks

The leaf checks do not use RSP. Their caller's existing stack allowance
holds the return address; the workspace-only frame preserves it.
-/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.ParameterCandidate
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Impl.Bignum.X86_64.Public VG.Impl.MillerRabin.X86_64 VG.Impl.RsaKeyGen.X86_64.Candidate

private theorem exec_set_rsp {code : Prog isa} (hc : code.noCalls = true)
    (hi : ∀ i ∈ instrs code, i.rspFree = true) {s t : State} {trace : List Leak}
    (h : Exec isa code s trace t) (sp : Addr) :
    Exec isa code (s.setReg .rsp sp) trace (t.setReg .rsp sp) := by
  apply VG.X86_64.Exec.F (H := ⟨0, 0⟩) hc
    (fun i hm s _ => ⟨exec_setRsp (hi i hm), fun _ _ => addrs_setRsp (hi i hm)⟩)
    (fun k s => eval_setRsp k) h
  intro r hr x hx hx0
  have hx : (x - (0 : Addr)).toNat + 1 ≤ 0 := hx0
  omega_using [hx]

private def normalized (s : State) : State := s.callEntry.setReg .rsp (s.gpr .rsp)

private theorem entry_phase {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s) (hg : Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi)
    (hp : PhaseHeader p q c s)
    (hn : wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q) :
    CandidateTape p used (normalized s) ∧
      Good (normalized s) (off p.B 256) (p.Z - 256) (p.phaseWords q) mi ∧
      PhaseHeader p q c (normalized s) ∧
      wv (normalized s).mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q := by
  have hb := h.base
  have he := call_entry_root hb
  have hi := call_entry_inner hb
  have hz := (hb.phase_dims q).z
  have hw (j : Nat) (hj : j < 32) :
      word (normalized s).mem p.B (8 * j) = word s.mem p.B (8 * j) :=
    call_root_word hb.size64 he (by omega_using [hb.header_room, hj])
  have k : Keep ([] : List Reg) s (normalized s) := by
    refine ⟨fun r _ => ?_, rfl, rfl⟩
    by_cases hr : r = .rsp
    · subst r; rfl
    · simpa only [normalized, State.setReg, ite_eq_right hr] using State.callEntry_gpr s hr
  have hf : CandidateFrame p s.mem (normalized s).mem := by
    intro a ha ho hs
    exact call_entry_frame hb a (by simpa only [List.forall_mem_singleton] using hs)
  have ht := h.keep hf (fun j hj => hw j (by omega_using [hj])) k (by exact hb.sp)
  have hg' : Good (normalized s) (off p.B 256) (p.Z - 256) (p.phaseWords q) mi :=
    Good.of_inScr hg hz hi rfl (k.gpr (by decide) |>.trans hg.rdi)
  have hp' : PhaseHeader p q c (normalized s) := by
    refine ⟨(hw _ (by decide)).trans hp.bits, (hw _ (by decide)).trans hp.len,
      (hw _ (by decide)).trans hp.checks, ?_⟩
    change word s.callEntry.mem (off p.B 256) 128 = p.B
    rw [call_root_word (Nat.le_trans (Nat.sub_le _ _) hb.size64) hi (by
      change 136 ≤ p.Z - 256
      unfold slot VG.Impl.Bignum.hdrBytes at hz; omega_using [hz])]
    exact hp.link
  refine ⟨ht, hg', hp', ?_⟩
  change wv s.callEntry.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = _
  rw [call_root_wv (Nat.le_trans (Nat.sub_le _ _) hb.size64) hi (by
    have hh := slot_le (w := p.phaseWords q) (show aN < 8 by decide)
    omega_using [hh, hz])]
  exact hn

private def CheckPost (p : CandidateP) (used : Nat) (q : Bool) (c : Checks) (mi : BitVec 64)
    (accept : Bool) (s t : State) : Prop :=
  CandidateTape p used t ∧ Good t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi ∧
  PhaseHeader p q c t ∧ wv t.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q ∧
  t.zf = some accept ∧ CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧
  Keep mmRegs s t ∧ Spec.Rsa.bytesAt t.mem p.op p.k = Spec.Rsa.bytesAt s.mem p.op p.k

private def checkRanges (w : Nat) : List (Nat × Nat) :=
  [(slot w aTab, 2048), (8 * kT0, 8), (8 * kT1, 8), (8 * kT2, 8)]

private theorem check_call_ok (name : String) (code : Prog isa)
    (hc : code.noCalls = true) (hi : ∀ i ∈ instrs code, i.rspFree = true)
    {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64} (accept : Bool)
    (body_ok : ∀ {s : State}, CandidateTape p used s →
      Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi → PhaseHeader p q c s →
      wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q →
      WP isa code s fun t => CheckPost p used q c mi accept s t ∧
        Frm (off p.B 256) (checkRanges (p.phaseWords q)) s.mem t.mem)
    (h : CandidateTape p used s) (hg : Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi)
    (hp : PhaseHeader p q c s)
    (hn : wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q) :
    WP isa (.call name code) s (CheckPost p used q c mi accept s) := by
  obtain ⟨ht, hgt, hpt, hnt⟩ := entry_phase h hg hp hn
  obtain ⟨trace, t, he, ⟨hT, hG, hP, hN, hZ, hSaved, hFrame, k, hOut⟩, hf⟩ := body_ok ht hgt hpt hnt
  have hrs : ∀ r ∈ checkRanges (p.phaseWords q), r.1 + r.2 ≤ p.Z - 256 := by
    intro r hr
    simp only [checkRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h.base.phase_table_room q
    all_goals
      have hd := (h.base.phase_dims q).z
      change _ ≤ p.Z - 256
      unfold slot VG.Impl.Bignum.hdrBytes at hd
      simp only [kT0, kT1, kT2, VG.Impl.Bignum.sFn]
      omega_using [hd]
  have hfroot := call_inner_frame h.base hf hrs
  have hentry : CandidateFrame p s.mem (normalized s).mem := by
    intro a ha ho hs
    exact call_entry_frame h.base a (by simpa only [List.forall_mem_singleton] using hs)
  have hsaved : CandidateSaved p s.mem (normalized s).mem := by
    intro j hj
    exact call_root_word h.base.size64 (call_entry_root h.base) (by omega_using [hj, h.base.header_room])
  have ke : Keep mmRegs s (normalized s) := by
    refine ⟨fun r _ => ?_, rfl, rfl⟩
    by_cases hr : r = .rsp
    · subst r; rfl
    · simpa only [normalized, State.setReg, ite_eq_right hr] using State.callEntry_gpr s hr
  have kt : Keep mmRegs s t := ⟨fun r hr => (k.gpr hr).trans (ke.gpr hr),
    k.2.1.trans ke.2.1, k.2.2.trans ke.2.2⟩
  have hm : t.mem.readW (s.gpr .rsp - 8) 64 = s.unknowns 0 := by
    have hm' : t.mem.readW (s.gpr .rsp - 8) 64 = s.callEntry.mem.readW (s.gpr .rsp - 8) 64 := by
      apply Mem.readW_congr
      intro i hi8
      apply hfroot
      by_contra hn
      have hs : (below p.sp 128).Contains (s.gpr .rsp - 8 + BitVec.ofNat 64 i) 1 :=
        (show (below p.sp 128).Contains (s.gpr .rsp - 8) 8 by
          rw [h.base.sp]; exact below_call _ (by decide) (by decide)).byte
            (by rw [Mem.sub_ofNat_toNat _ (by omega_using [hi8])]; exact hi8)
      exact h.base.stackRoot _ (by change ofs p.B _ + 1 ≤ p.Z; omega_using [hn]) hs
    rw [hm', State.callEntry_mem, Mem.readW_writeW_self64]
  apply WP.callBody
  have he' := exec_set_rsp hc hi he (s.gpr .rsp - 8)
  have hin : (normalized s).setReg .rsp (s.gpr .rsp - 8) = s.callEntry := by
    rw [normalized, setReg_setReg, ← State.callEntry_rsp s, setReg_self]
  rw [hin] at he'
  refine ⟨trace, _, he', rfl, hm, ?_⟩
  have hout : (t.setReg .rsp (s.gpr .rsp - 8)).setReg .rsp (s.gpr .rsp) = t := by
    rw [setReg_setReg, ← kt.gpr (by decide), setReg_self]
  rw [hout]
  exact ⟨hT, hG, hP, hN, hZ, hsaved.trans hSaved, hentry.trans hFrame, kt,
    hOut.trans (by
      unfold Spec.Rsa.bytesAt
      apply List.map_congr_left
      intro i hi
      apply call_entry_frame h.base
      intro r hr
      simp only [List.mem_singleton] at hr; subst r
      exact h.base.stackOut i (List.mem_range.mp hi))⟩

theorem primeCheck_state_ok {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s)
    (hg : Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi)
    (hp : PhaseHeader p q c s)
    (hn : wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q) :
    WP isa primeCheck s fun t => CandidateTape p used t ∧
      Good t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi ∧ PhaseHeader p q c t ∧
      wv t.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q ∧
      t.zf = some (Spec.Ffdh.primeShape (p.phaseValue q) &&
        !Spec.RsaKeyGen.obviouslyComposite p.bits (p.phaseValue q)) ∧
      CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧ Keep mmRegs s t ∧
      Spec.Rsa.bytesAt t.mem p.op p.k = Spec.Rsa.bytesAt s.mem p.op p.k := by
  apply check_call_ok _ primeCheckInline (by lit_decide) (by lit_decide)
    (Spec.Ffdh.primeShape (p.phaseValue q) && !Spec.RsaKeyGen.obviouslyComposite p.bits (p.phaseValue q)) ?_ h hg hp hn
  intro s h hg hp hn
  simpa only [CheckPost, checkRanges, and_assoc] using primeCheck_state_ok_inline h hg hp hn

theorem earlyCheck_state_ok {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s)
    (hg : Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi)
    (hp : PhaseHeader p q c s)
    (hn : wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q) :
    WP isa earlyCheck s fun t => CandidateTape p used t ∧
      Good t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi ∧ PhaseHeader p q c t ∧
      wv t.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q ∧
      t.zf = some (earlyOk (p.phaseValue q)) ∧
      CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧ Keep mmRegs s t ∧
      Spec.Rsa.bytesAt t.mem p.op p.k = Spec.Rsa.bytesAt s.mem p.op p.k := by
  apply check_call_ok _ earlyCheckInline (by lit_decide) (by lit_decide)
    (earlyOk (p.phaseValue q)) ?_ h hg hp hn
  intro s h hg hp hn
  simpa only [CheckPost, checkRanges, and_assoc] using earlyCheck_state_ok_inline h hg hp hn

private theorem check_call_ct (name : String) (code : Prog isa)
    (hc : code.noCalls = true) (hi : ∀ i ∈ instrs code, i.rspFree = true)
    (q : Bool) (c : Checks)
    (hct : RelCT isa (Two (PhaseLoaded q c)) code fun _ _ => True) :
    RelCT isa (Two (PhaseLoaded q c)) (.call name code) fun _ _ => True := by
  apply RelCT.callBody (R := fun s t => ∃ d : CandidatePublic,
    PhaseLoaded q c d (s.setReg .rsp d.p.sp) ∧ PhaseLoaded q c d (t.setReg .rsp d.p.sp))
  · rintro s t ts tt s' t' ⟨d, hs, ht⟩ es et
    exact hct _ _ _ _ _ _ ⟨d, hs, ht⟩ (exec_set_rsp hc hi es d.p.sp) (exec_set_rsp hc hi et d.p.sp)
  · rintro s t ⟨d, hs, ht⟩
    have hs' := entry_phase hs.1.1 hs.2.choose_spec.1 hs.2.choose_spec.2.1 hs.2.choose_spec.2.2
    have ht' := entry_phase ht.1.1 ht.2.choose_spec.1 ht.2.choose_spec.2.1 ht.2.choose_spec.2.2
    refine ⟨d, ?_, ?_⟩
    · have hn : s.callEntry.setReg .rsp d.p.sp = normalized s := by rw [← hs.1.1.base.sp]; rfl
      rw [hn]
      exact ⟨⟨hs'.1, hs.1.2.1, hs.1.2.2⟩, hs.2.choose, hs'.2⟩
    · have hn : t.callEntry.setReg .rsp d.p.sp = normalized t := by rw [← ht.1.1.base.sp]; rfl
      rw [hn]
      exact ⟨⟨ht'.1, ht.1.2.1, ht.1.2.2⟩, ht.2.choose, ht'.2⟩
  · rintro s t ⟨d, hs, ht⟩
    exact hs.1.1.base.sp.trans ht.1.1.base.sp.symm

theorem primeCheck_ct (q : Bool) (c : Checks) : RelCT isa (Two (PhaseLoaded q c)) primeCheck fun _ _ => True :=
  check_call_ct _ primeCheckInline (by lit_decide) (by lit_decide) q c (primeCheck_ct_inline q c)

theorem earlyCheck_ct (q : Bool) (c : Checks) : RelCT isa (Two (PhaseLoaded q c)) earlyCheck fun _ _ => True :=
  check_call_ct _ earlyCheckInline (by lit_decide) (by lit_decide) q c (earlyCheck_ct_inline q c)

theorem prime_checked (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) (h : PhaseLoaded q c d s) :
    WP isa primeCheck s (PhaseChecked q c d) := by
  obtain ⟨mi, hg, hp, hn⟩ := h.2
  exact WP.mono (primeCheck_state_ok h.1.1 hg hp hn)
    fun t ⟨ht, hgt, hpt, hnt, hz, _, _, k, _⟩ =>
      ⟨⟨⟨ht, k.2.2.trans h.1.2.1, h.1.2.2⟩, mi, hgt, hpt, hnt⟩, hz⟩

end VG.Proof.Ffdh.X86_64.ParameterCandidate
