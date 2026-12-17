module

public import VerifiedGarbage.Proof.Ffdh.ParameterCandidate.Stream
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PhaseData
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PrepareCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.Prepared
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.RoundCall
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.StageCTData
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Kernel
import VerifiedGarbage.Proof.Bignum.X86_64.PcCT
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.WitnessState
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.MillerRabin.X86_64.CallerStages


/-! ### `Ffdh.X86_64.ParameterCandidate.RoundBody`, which this module and modules that import it used -/

section

/-! ### `Ffdh.X86_64.ParameterCandidate.RoundRun`, which this module and modules that import it used -/

section

/-! # FFDH parameter generation on x86-64: run only an accepted witness -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Impl.Bignum.X86_64.Public
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64

def runStatus (p : WitnessParams) (i checks : Nat) : Option Nat → Nat
  | none => 0
  | some a => if Spec.Ffdh.mrRound p.N a then passStatus i checks else 2

def runIndex (p : WitnessParams) (i : Nat) : Option Nat → Nat
  | none => i
  | some a => if Spec.Ffdh.mrRound p.N a then i + 1 else i

theorem runStatus_bound (p : WitnessParams) (i checks : Nat) (sample : Option Nat) :
    runStatus p i checks sample ≤ 4 := by
  cases sample with
  | none => change 0 ≤ 4; omega_using []
  | some a =>
    change (if Spec.Ffdh.mrRound p.N a then (if i + 1 < checks then 4 else 1) else 2) ≤ 4
    split
    · split <;> omega_using []
    · omega_using []

theorem roundRun_ok (U : Muls) (K : Kernel)
    {p : WitnessParams} {rp : Addr} {used i checks : Nat} {sample : Option Nat} {bs : List Byte} {s : State}
    (h : DrawState p rp used bs s) (hroom : RoundRoom p rp bs s)
    (hi : word s.mem p.O (8 * oIndex) = BitVec.ofNat 64 i)
    (hc : word s.mem p.O (8 * oChecks) = BitVec.ofNat 64 checks)
    (hi32 : i < 2 ^ 31) (hc32 : checks < 2 ^ 31)
    (hsample : match sample with
      | none => word s.mem p.O (8 * oStatus) = 0
      | some a => word s.mem p.O (8 * oStatus) = 1 ∧ wv s.mem p.I (slot p.w aXm) p.w = a) :
    WP isa (roundRun U.mm K.run) s fun t => DrawState p rp used bs t ∧
      word t.mem p.O (8 * oStatus) = BitVec.ofNat 64 (runStatus p i checks sample) ∧
      word t.mem p.O (8 * oIndex) = BitVec.ofNat 64 (runIndex p i sample) ∧
      RoundSaved p s.mem t.mem ∧ RoundFrame p (s.gpr .rsp) s.mem t.mem ∧ Keep mmRegs s t := by
  have houter : Scr s p.O 256 := by
    simpa [off] using h.scr.sub (o := 0) (n := 256) p.space_bounds.1 (by decide)
  unfold roundRun
  cases sample with
  | none =>
    refine WP.seq (WP.mono (statusTest_ok h.ready.good.scr p.space_bounds.2.1 houter h.ready.good.rdi
      h.link hsample (by decide : 0 < 2 ^ 64)) fun u ⟨hz, hm, k⟩ => ?_)
    have hu := h.same_mem hm k ((k.gpr (by decide)).trans h.ready.good.rdi)
    refine WP.ite true (by simp only [eval, hz, decide_true]) (fun _ => WP.block_nil ?_) (by simp)
    refine ⟨hu, ?_, ?_, ?_, ?_, k.mono (by decide)⟩
    · rw [hm]; exact hsample
    · rw [hm]; exact hi
    · rw [hm]; exact RoundSaved.refl _ _
    · rw [hm]; exact RoundFrame.refl _ _ _
  | some a =>
    refine WP.seq (WP.mono (statusTest_ok h.ready.good.scr p.space_bounds.2.1 houter h.ready.good.rdi
      h.link hsample.1 (by decide : 1 < 2 ^ 64)) fun u ⟨hz, hm, k⟩ => ?_)
    have hu := h.same_mem hm k ((k.gpr (by decide)).trans h.ready.good.rdi)
    have hsp : u.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
    refine WP.ite false (by simp only [eval, hz, show ¬(1 : Nat) = 0 by decide, decide_false]) (by simp) (fun _ => ?_)
    refine WP.seq (WP.mono (witnessRound_state_ok U K (a := a) hu (hroom.congr hsp)
      (by rw [hm]; exact hsample.2)) fun v ⟨hv, hflag, hh, hf, kv⟩ => ?_)
    have hiv : word v.mem p.O (8 * oIndex) = BitVec.ofNat 64 i := by
      rw [hh _ (by decide), hm]; exact hi
    have hcv : word v.mem p.O (8 * oChecks) = BitVec.ofNat 64 checks := by
      rw [hh _ (by decide), hm]; exact hc
    refine WP.mono (roundResult_ok hv hflag hiv hcv hi32 hc32) fun t ⟨ht, hstatus, hindex, hsaved, hframe, kt⟩ => ?_
    refine ⟨ht, hstatus, hindex, ?_, ?_, ((k.trans kv).trans kt).mono (by decide)⟩
    · intro j hj h12 h13 h14 h18 h19
      rw [hsaved j hj h12 h13 h14 h18 h19, hh j hj, hm]
    · simpa only [hm, hsp] using hf.trans hframe.round

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! # FFDH parameter generation on x86-64: one complete uniform primality round -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Impl.Bignum.X86_64.Public
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64

def RoundStep (p : WitnessParams) (rp : Addr) (used : Nat) (bs : List Byte) (i checks : Nat) (s t : State) : Prop :=
  let sample := (Spec.Ffdh.drawWitness p.N bs).map Prod.fst
  ∃ n, n ≤ bs.length ∧ DrawState p (off rp n) (used + n) (bs.drop n) t ∧
    word t.mem p.O (8 * oStatus) = BitVec.ofNat 64 (runStatus p i checks sample) ∧
    word t.mem p.O (8 * oIndex) = BitVec.ofNat 64 (runIndex p i sample) ∧
    (∀ a rest, Spec.Ffdh.drawWitness p.N bs = some (a, rest) → rest = bs.drop n) ∧
    t.zf = some (decide (runStatus p i checks sample = 4)) ∧
    RoundSaved p s.mem t.mem ∧ RoundFrame p (s.gpr .rsp) s.mem t.mem ∧ Keep mmRegs s t

theorem roundBody_ok (U : Muls) (K : Kernel)
    {p : WitnessParams} {rp : Addr} {used i checks : Nat} {bs : List Byte} {s : State}
    (h : DrawState p rp used bs s) (hroom : RoundRoom p rp bs s)
    (hi : word s.mem p.O (8 * oIndex) = BitVec.ofNat 64 i)
    (hc : word s.mem p.O (8 * oChecks) = BitVec.ofNat 64 checks)
    (hi32 : i < 2 ^ 31) (hc32 : checks < 2 ^ 31) :
    WP isa (roundBody U.mm K.run) s (RoundStep p rp used bs i checks s) := by
  unfold roundBody
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine WP.seq (WP.mono (drawWitness_ok h hroom) fun u ⟨n, hn, hu, hres, _, hs, hf, k⟩ => ?_)
  let sample := (Spec.Ffdh.drawWitness p.N bs).map Prod.fst
  have hsample : match sample with
      | none => word u.mem p.O (8 * oStatus) = 0
      | some a => word u.mem p.O (8 * oStatus) = 1 ∧ wv u.mem p.I (slot p.w aXm) p.w = a := by
    cases he : Spec.Ffdh.drawWitness p.N bs with
    | none => simpa only [sample, he, Option.map_none] using hres
    | some ar =>
      obtain ⟨a, rest⟩ := ar
      rw [he] at hres
      simp only [sample, he, Option.map_some]
      exact ⟨hres.1, hres.2.2⟩
  have hrest : ∀ a rest, Spec.Ffdh.drawWitness p.N bs = some (a, rest) → rest = bs.drop n := by
    intro a rest he
    rw [he] at hres
    exact hres.2.1
  have hiu : word u.mem p.O (8 * oIndex) = BitVec.ofNat 64 i :=
    (hs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi
  have hcu : word u.mem p.O (8 * oChecks) = BitVec.ofNat 64 checks :=
    (hs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc
  have hsp : u.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  refine WP.seq (WP.mono (roundRun_ok U K hu (hroom.after_draw k (by decide) n) hiu hcu hi32 hc32 hsample)
    fun v ⟨hv, hstatus, hindex, hs', hf', kv⟩ => ?_)
  have houter : Scr v p.O 256 := by
    simpa [off] using hv.scr.sub (o := 0) (n := 256) p.space_bounds.1 (by decide)
  refine WP.mono (statusMore_ok hv.ready.good.scr p.space_bounds.2.1 houter hv.ready.good.rdi hv.link hstatus
    (by omega_using [runStatus_bound p i checks sample])) fun t ⟨hz, hm, kt⟩ => ?_
  refine ⟨n, hn, hv.same_mem hm kt ((kt.gpr (by decide)).trans hv.ready.good.rdi), ?_, ?_, hrest, hz,
    ?_, ?_, ((k.trans kv).trans kt).mono (by decide)⟩
  · rw [hm]; exact hstatus
  · rw [hm]; exact hindex
  · rw [hm]; exact hs.round.trans hs'
  · rw [hm]
    rw [hsp] at hf'
    exact hf.trans hf'

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! ### `Ffdh.X86_64.ParameterCandidate.PrepareState`, which the modules that import this one used -/

section

/-! # FFDH parameter generation on x86-64: prepare the shared primality modulus -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64 VG.Proof.MlKem.X86_64

theorem CandidateBase.modulus_ranges {p : CandidateP} {s : State} (h : CandidateBase p s) (q : Bool) :
    ∀ r ∈ modulusRanges (p.phaseWords q),
      r.1 + r.2 ≤ p.Z - 256 ∧ (136 ≤ r.1 ∨ r.1 + r.2 ≤ 128) := by
  intro r hr
  simp only [modulusRanges, prepareRanges, constantRanges, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  have hz := (h.phase_dims q).z
  have hx := (h.phase_dims q).x
  rcases hr with (((rfl | rfl) | hr) | (rfl | rfl | rfl | rfl | rfl)) | rfl
  · constructor
    · change 64 ≤ p.Z - 256
      unfold slot hdrBytes at hz; omega_using [hz]
    · right; decide
  · constructor
    · have hs := slot_le (w := p.phaseWords q) (show aOne < 8 by decide)
      omega_using [hs, hz]
    · left; unfold slot hdrBytes; omega_using []
  · refine ⟨Nat.le_trans (r2Ranges_le _ r hr) hz, Or.inl ?_⟩
    simp only [r2Ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [slot, hdrBytes, aAcc, aTmp, aR2, sCnt, sFn] <;> omega_using []
  all_goals refine ⟨?_, Or.inl (by simp only [slot, hdrBytes]; omega_using [])⟩
  all_goals
    simp only [slot, hdrBytes, aAcc, aTmp, aY, aR1, aRm1, aE] at hz hx ⊢
    omega_using [hz, hx]

theorem prepareModulus_state_ok (M : Mont) (R : R2Impl M)
    {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s)
    (hg : Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi)
    (hp : PhaseHeader p q c s)
    (hn : wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q)
    (ho : p.phaseValue q % 2 = 1) :
    WP isa (prepareModulus M.mm R.code) s fun t => ∃ mi', CandidateTape p used t ∧
      ModulusReady t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) ∧
      PhaseHeader p q c t ∧ CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧ Keep mmRegs s t := by
  refine WP.mono (prepareModulus_ok M R hg (h.base.phase_dims q) hn ho
    (by omega_using [h.base.phase_large q]) (h.base.phase_wordshape q).1)
    fun t ⟨mi', ht, hf, k⟩ => ?_
  have hrs := fun r hr => (h.base.modulus_ranges q r hr).1
  exact ⟨mi', h.keep_inner hf hrs k (by decide), ht,
    hp.of_inner h.base hf hrs (fun r hr => (h.base.modulus_ranges q r hr).2),
    fun j hj => h.base.inner_header hf hrs j (by omega_using [hj]),
    CandidateFrame.of_scr (h.base.inner_changes hf hrs), k⟩

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! ### `Ffdh.X86_64.ParameterCandidate.Rounds`, which the modules that import this one used -/

section

/-! ### `Ffdh.X86_64.ParameterCandidate.RoundLoop`, which only this module used -/

section

/-! # FFDH parameter generation on x86-64: the uniform Miller–Rabin policy loop -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Impl.Bignum.X86_64.Public
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Proof.Ffdh.ParameterCandidate (checkWitnesses)

def RoundsPost (p : WitnessParams) (rp : Addr) (used : Nat) (bs : List Byte) (n : Nat) (s t : State) : Prop :=
  ∃ consumed, consumed ≤ bs.length ∧ DrawState p (off rp consumed) (used + consumed) (bs.drop consumed) t ∧
    (match checkWitnesses p.N n bs with
      | none => word t.mem p.O (8 * oStatus) = 0
      | some (pass, rest) => word t.mem p.O (8 * oStatus) = BitVec.ofNat 64 (if pass then 1 else 2) ∧
          rest = bs.drop consumed) ∧
    RoundSaved p s.mem t.mem ∧ RoundFrame p (s.gpr .rsp) s.mem t.mem ∧ Keep mmRegs s t

/-- The counter advances only on accepted passing witnesses, and the first
composite witness or exhausted tape terminates the policy immediately. -/
theorem roundsLoop_ok (U : Muls) (K : Kernel)
    {p : WitnessParams} {rp : Addr} {used i checks n : Nat} {bs : List Byte} {s : State}
    (h : DrawState p rp used bs s) (hroom : RoundRoom p rp bs s)
    (hi : word s.mem p.O (8 * oIndex) = BitVec.ofNat 64 i)
    (hc : word s.mem p.O (8 * oChecks) = BitVec.ofNat 64 checks)
    (hpos : 0 < n) (hcount : i + n = checks) (hc32 : checks < 2 ^ 31) :
    WP isa (.loop (roundBody U.mm K.run) .e) s (RoundsPost p rp used bs n s) := by
  induction n generalizing i rp used bs s with
  | zero => omega
  | succ n ih =>
    obtain ⟨trace, u, he, consumed, hcons, hu, hstatus, hindex, hrest, hz, hs, hf, k⟩ :=
      roundBody_ok U K h hroom hi hc (by omega_using [hcount, hc32]) hc32
    have hcu : word u.mem p.O (8 * oChecks) = BitVec.ofNat 64 checks :=
      (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc
    cases hdraw : Spec.Ffdh.drawWitness p.N bs with
    | none =>
      simp only [hdraw, Option.map_none, runStatus, runIndex] at hstatus hindex hz
      have hz' : isa.eval .e u = some false := by simpa [eval] using hz
      refine ⟨_, u, Exec.loopExit he hz', consumed, hcons, hu, ?_, hs, hf, k⟩
      simpa [checkWitnesses, hdraw] using hstatus
    | some ar =>
      obtain ⟨a, rest⟩ := ar
      have htail := hrest a rest hdraw
      simp only [hdraw, Option.map_some, runStatus, runIndex] at hstatus hindex hz
      by_cases hm : Spec.Ffdh.mrRound p.N a = true
      · simp only [hm, ↓reduceIte] at hstatus hindex hz
        by_cases hn : 0 < n
        · have hmore : i + 1 < checks := by omega_using [hcount, hn]
          have hstatus4 : passStatus i checks = 4 := by simp only [passStatus, ite_eq_left hmore]
          have hz' : isa.eval .e u = some true := by
            simpa only [eval, hstatus4, decide_true] using hz
          obtain ⟨trace', t, he', consumed', hcons', ht, hr, hs', hf', k'⟩ :=
            ih hu (hroom.after_draw k (by decide) consumed) hindex hcu hn (by omega_using [hcount])
          have hsp : u.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
          rw [hsp] at hf'
          refine ⟨_, t, Exec.loopNext he hz' he', consumed + consumed', ?_, ?_, ?_, hs.trans hs', hf.trans hf',
            (k.trans k').mono (by decide)⟩
          · rw [List.length_drop] at hcons'
            omega_using [hcons, hcons']
          · simpa only [off_off, Nat.add_assoc, List.drop_drop] using ht
          · have hcheck : checkWitnesses p.N (n + 1) bs = checkWitnesses p.N n (bs.drop consumed) := by
              simp [checkWitnesses, hdraw, hm, htail]
            rw [hcheck]
            simpa only [List.drop_drop] using hr
        · have hn0 : n = 0 := by omega_using [hn]
          subst hn0
          have hlast : ¬i + 1 < checks := by omega_using [hcount]
          have hstatus1 : passStatus i checks = 1 := by simp only [passStatus, ite_eq_right hlast]
          have hz' : isa.eval .e u = some false := by simpa [eval, hstatus1] using hz
          refine ⟨_, u, Exec.loopExit he hz', consumed, hcons, hu, ?_, hs, hf, k⟩
          have hcheck : checkWitnesses p.N 1 bs = some (true, rest) := by simp [checkWitnesses, hdraw, hm]
          rw [hcheck]
          exact ⟨by simpa only [hstatus1, ite_true] using hstatus, htail⟩
      · have hmf : Spec.Ffdh.mrRound p.N a = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hstatus hindex hz
        have hz' : isa.eval .e u = some false := by simpa [eval] using hz
        refine ⟨_, u, Exec.loopExit he hz', consumed, hcons, hu, ?_, hs, hf, k⟩
        have hcheck : checkWitnesses p.N (n + 1) bs = some (false, rest) := by simp [checkWitnesses, hdraw, hmf]
        rw [hcheck]
        exact ⟨hstatus, htail⟩

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! # FFDH parameter generation on x86-64: the complete uniform primality policy -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64
open VG.Impl.Bignum.X86_64 (hdr)
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64.Crt
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64

theorem roundInit_ok {p : WitnessParams} {rp : Addr} {used : Nat} {bs : List Byte} {s : State}
    (h : DrawState p rp used bs s) :
    WP isa (.block roundInit) s fun t => t.mem = s.mem.writeW (off p.O (8 * oIndex)) (0#64) ∧
      Keep [.rax, .rcx] s t := by
  have houter : Scr s p.O 256 := by
    simpa [off] using h.scr.sub (o := 0) (n := 256) p.space_bounds.1 (by decide)
  refine WP.mono (WP.keep [.rax, .rcx] (Q := fun t => t.mem = s.mem.writeW (off p.O (8 * oIndex)) (0#64))
    ?_ rfl) fun t ⟨hm, k⟩ => ⟨hm, k⟩
  xrun [roundInit, State.ea, hdr, h.ready.good.rdi, hdrOff, ws, h.link,
    h.ready.good.scr.ld (d := 8 * sLink) p.space_bounds.2.1, houter.st (d := 8 * oIndex) (by decide)]
  rfl

theorem rounds_ok (U : Muls) (K : Kernel)
    {p : WitnessParams} {rp : Addr} {used checks : Nat} {bs : List Byte} {s : State}
    (h : DrawState p rp used bs s) (hroom : RoundRoom p rp bs s)
    (hc : word s.mem p.O (8 * oChecks) = BitVec.ofNat 64 checks)
    (hpos : 0 < checks) (hc32 : checks < 2 ^ 31) :
    WP isa (rounds U.mm K.run) s (RoundsPost p rp used bs checks s) := by
  unfold rounds
  refine WP.seq (WP.mono (roundInit_ok h) fun u ⟨hm, k⟩ => ?_)
  have hf : Frm p.O [(8 * oIndex, 8)] s.mem u.mem := by
    rw [hm]
    exact Frm.of_outside (writeW_outside _ _ _ (by decide)) (by simp)
  have hlo : ∀ r ∈ [(8 * oIndex, 8)], 136 ≤ r.1 := by simp [oIndex]
  have hhi : ∀ r ∈ [(8 * oIndex, 8)], r.1 + r.2 ≤ 256 := by simp [oIndex]
  have hu := h.outer_frame hf hlo hhi k ((k.gpr (by decide)).trans h.ready.good.rdi)
  have hi : word u.mem p.O (8 * oIndex) = BitVec.ofNat 64 0 := by
    rw [hm]; exact word_writeW_self _ _ _ _
  have hcu : word u.mem p.O (8 * oChecks) = BitVec.ofNat 64 checks := by
    rw [hm, hdrStore_hdr _ _ _ (by decide) (by decide) (by decide)]
    exact hc
  have hsp : u.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  have hs : RoundSaved p s.mem u.mem := by
    intro j hj _ _ _ h18 _
    rw [hm]
    exact hdrStore_hdr _ _ _ (by decide) hj (Ne.symm h18)
  have hfr : RoundFrame p (s.gpr .rsp) s.mem u.mem :=
    (DrawFrame.of_scr (InScr.of_frm hf (fun r hr => Nat.le_trans (hhi r hr) p.space_bounds.1))).round
  refine WP.mono (roundsLoop_ok U K hu (hroom.congr hsp) hi hcu hpos (by omega_using []) hc32)
    fun t ⟨consumed, hcons, ht, hr, hs', hf', kt⟩ => ?_
  rw [hsp] at hf'
  exact ⟨consumed, hcons, ht, hr, hs.trans hs', hfr.trans hf', (k.trans kt).mono (by decide)⟩

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! # FFDH parameter generation on x86-64: instantiate the shared witness policy -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Impl.Bignum.X86_64.Public
open VG.Proof.MlKem.X86_64 VG.Proof.Ffdh.X86_64

def CandidateBase.witnessParams {p : CandidateP} {s : State} (h : CandidateBase p s)
    (q : Bool) (mi : BitVec 64) (ho : p.phaseValue q % 2 = 1) : WitnessParams where
  O := p.B
  Z := p.Z
  op := p.op
  bits := p.phaseBits q
  w := p.phaseWords q
  N := p.phaseValue q
  mi := mi
  bits1 := by cases q <;> simp only [CandidateP.phaseBits] <;> simp <;> omega_using [h.bits1]
  bits2 := by cases q <;> simp only [CandidateP.phaseBits] <;> simp <;> omega_using [h.bits2]
  width := rfl
  room := (h.phase_room q).2.2
  predBits := (h.phase_bitLength q ho).2
  odd := ho
  n3 := by omega_using [h.phase_large q]

theorem CandidateTape.drawState {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s) (hp : PhaseHeader p q c s) (ho : p.phaseValue q % 2 = 1)
    (hr : ModulusReady s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi (p.phaseValue q)) :
    DrawState (h.base.witnessParams q mi ho) (off p.rp used) used (p.rand.drop used) s := by
  refine ⟨h.base.scr, hr, hp.link,
    h.base.hdr (oOut, p.op) (by simp [CandidateP.headers]), hp.bits, hp.len,
    h.ptr, ?_, h.usedWord, ?_, source_drop h.base.rand used, ?_, ?_⟩
  · change word s.mem p.B (8 * oRandLeft) = BitVec.ofNat 64 (p.rand.drop used).length
    simpa only [List.length_drop] using h.left
  · simp only [List.length_drop]
    omega_using [h.bound, h.base.randLen]
  · exact ⟨fun i hi => h.base.out.wr i (Nat.lt_of_lt_of_le hi (h.base.phase_load_widths q).2.2),
      fun i hi => h.base.out.sep i (Nat.lt_of_lt_of_le hi (h.base.phase_load_widths q).2.2)⟩
  · intro i hi j hj he
    have hij : i < p.k := Nat.lt_of_lt_of_le hi (h.base.phase_load_widths q).2.2
    change off p.op i = off (off p.rp used) j at he
    rw [off_off] at he
    exact h.base.outRand i hij (used + j) (by rw [List.length_drop] at hj; omega_using [hj]) he

theorem CandidateTape.roundRoom {p : CandidateP} {used : Nat} {q : Bool} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s) (ho : p.phaseValue q % 2 = 1) :
    RoundRoom (h.base.witnessParams q mi ho) (off p.rp used) (p.rand.drop used) s := by
  refine ⟨by rw [h.base.sp]; exact h.base.stackSize, by rw [h.base.sp]; exact h.base.stackRoot, ?_,
    fun i hi => by rw [h.base.sp]; exact h.base.stackOut i (Nat.lt_of_lt_of_le hi (h.base.phase_load_widths q).2.2)⟩
  intro i hi
  rw [h.base.sp, off_off]
  exact h.base.stackRand (used + i) (by rw [List.length_drop] at hi; omega_using [hi])

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

/-! # Sharing FFDH's modulus preparation across witness phases

The return address is below the candidate's stack pointer, disjoint from
its entire workspace. Preparation preserves that slot and the existing
128-byte stack allowance includes it.
-/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Impl.Bignum.X86_64.Public

theorem call_entry_frame {p : CandidateP} {s : State} (h : CandidateBase p s) :
    Frame [below p.sp 128] s.mem s.callEntry.mem := by
  exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _
    (by rw [h.sp]; exact below_call _ (by decide) (by decide))

theorem call_entry_root {p : CandidateP} {s : State} (h : CandidateBase p s) :
    ∀ x, ofs p.B x < p.Z → s.callEntry.mem x = s.mem x := by
  intro x hx
  exact call_entry_frame h x (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact h.stackRoot x (by change ofs p.B x + 1 ≤ p.Z; omega_using [hx]))

theorem call_root_wv {B : Addr} {Z d w : Nat} {m m' : Mem}
    (hZ : Z ≤ 2 ^ 64) (he : ∀ x, ofs B x < Z → m' x = m x) (hd : d + 8 * w ≤ Z) :
    wv m' B d w = wv m B d w :=
  wv_congr fun i hi => call_root_word hZ he (by omega_using [hd, hi])

theorem call_entry_inner {p : CandidateP} {s : State} (h : CandidateBase p s) :
    ∀ x, ofs (off p.B 256) x < p.Z - 256 → s.callEntry.mem x = s.mem x := by
  intro x hx
  apply call_entry_root h
  rcases ofs_rebase p.B x (o := 256) (by decide) with ⟨_, he⟩ | ⟨_, he⟩
  · omega_using [hx, he]
  · omega_using [hx, he, h.size64]

theorem call_inner_frame {p : CandidateP} {s : State} {m m' : Mem} {rs : List (Nat × Nat)}
    (h : CandidateBase p s) (hf : Frm (off p.B 256) rs m m')
    (hrs : ∀ r ∈ rs, r.1 + r.2 ≤ p.Z - 256) : InScr p.B p.Z m m' := by
  apply InScr.of_frm (hf.rebase (by decide : 256 < 2 ^ 64) (fun r hr => by
    have hb := hrs r hr
    omega_using [hb, h.size64]))
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  have hb := hrs r' hr'
  dsimp only
  omega_using [hb, h.header_room]

theorem inner_root {p : CandidateP} {s : State} (h : CandidateBase p s) {x : Addr}
    (hx : (⟨off p.B 256, p.Z - 256⟩ : Region).Contains x 1) : (⟨p.B, p.Z⟩ : Region).Contains x 1 := by
  change ofs (off p.B 256) x + 1 ≤ p.Z - 256 at hx
  change ofs p.B x + 1 ≤ p.Z
  rcases ofs_rebase p.B x (o := 256) (by decide) with ⟨_, he⟩ | ⟨_, he⟩
  · omega_using [hx, he]
  · omega_using [hx, he, h.size64]

theorem callee_hole {p : CandidateP} {s : State} (h : CandidateBase p s) (x : Addr)
    (hx : (⟨p.B, p.Z⟩ : Region).Contains x 1) : ¬ (hole (p.sp - 8)).Contains x 1 := fun hc =>
  h.stackRoot x hx (callee_below x hc)

/-- Calling preparation preserves the candidate's tape and header, and
changes only its modulus data and the existing stack allowance. -/
theorem prepareCall_state_ok (name : String) (M : Mont) (R : R2Impl M) {c₀ : Prog isa} (hc : c₀.InlineOk = true)
    (hi₀ : c₀.inline = prepareModulus M.mm R.code)
    {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s)
    (hg : Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi)
    (hp : PhaseHeader p q c s)
    (hn : wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q)
    (ho : p.phaseValue q % 2 = 1) :
    WP isa (.call name c₀) s fun t => ∃ mi', CandidateTape p used t ∧
      ModulusReady t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) ∧
      PhaseHeader p q c t ∧ CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧ Keep mmRegs s t := by
  have hd := h.base.phase_dims q
  have hz : slot (p.phaseWords q) 8 ≤ p.Z - 256 := hd.z
  have hi := call_entry_inner h.base
  have he := call_entry_root h.base
  have hw (d : Nat) (hd : d + 8 ≤ p.Z) := call_root_word h.base.size64 he hd
  have hg' := Good.of_inScr hg hz hi rfl (by rw [State.callEntry_gpr _ (by decide)]; exact hg.rdi)
  have hn' : wv s.callEntry.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q := by
    rw [call_root_wv (Nat.le_trans (Nat.sub_le _ _) h.base.size64) hi (by
      have hh := slot_le (w := p.phaseWords q) (show aN < 8 by decide)
      omega_using [hh, hz])]
    exact hn
  apply WP.callBody
  have hdis : Region.Disjoint ⟨off p.B 256, p.Z - 256⟩ (hole (s.callEntry.gpr .rsp)) := by
    rw [State.callEntry_rsp, h.base.sp]
    intro x hx
    exact callee_hole h.base x (inner_root h.base hx)
  refine WP.mono (WP.of_inline_scr hc hg'.scr (dims_pos hd) hdis (by
    rw [hi₀]
    exact prepareModulus_ok M R (good_narrow hg') hd hn' ho
      (by omega_using [h.base.phase_large q]) (h.base.phase_wordshape q).1)) ?_
  rintro u ⟨b, ⟨mi', hb, hf, kb⟩, hgu, hrdu, hwru, hmu, -⟩
  have hb_root : ∀ x, ofs p.B x < p.Z → u.mem x = b.mem x := fun x hx => hmu x (by
    rw [State.callEntry_rsp, h.base.sp]
    exact callee_hole h.base x (by change ofs p.B x + 1 ≤ p.Z; omega_using [hx]))
  have hb_inner : ∀ x, ofs (off p.B 256) x < p.Z - 256 → u.mem x = b.mem x := fun x hx =>
    hb_root x (by
      have hc := inner_root h.base (x := x) (by change ofs (off p.B 256) x + 1 ≤ p.Z - 256; omega_using [hx])
      change ofs p.B x + 1 ≤ p.Z at hc
      omega_using [hc])
  have ku : Keep mmRegs s.callEntry u := keep_widen kb hgu hrdu hwru
  have hu : ModulusReady u (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) :=
    hb.widen hd hg'.scr hb_inner hwru (by rw [hgu]; exact hb.good.rdi)
  have hrs := fun r hr => (h.base.modulus_ranges q r hr).1
  have hfroot := call_inner_frame h.base hf hrs
  have hfu : ∀ x, p.Z ≤ ofs p.B x → ¬ (hole (s.callEntry.gpr .rsp)).Contains x 1 →
      u.mem x = s.callEntry.mem x := fun x hx hho => (hmu x hho).trans (hfroot x hx)
  have hh : ∀ j < 32, word u.mem p.B (8 * j) = word s.mem p.B (8 * j) := by
    intro j hj
    rw [call_root_word h.base.size64 hb_root (by omega_using [hj, h.base.header_room]),
      hf.word_below hrs (by omega_using [h.base.header_room, h.base.size64]) (by decide) (by omega_using [hj])]
    exact hw _ (by omega_using [hj, h.base.header_room])
  let t := u.setReg .rsp (s.gpr .rsp)
  have kt : Keep mmRegs s t := by
    refine ⟨fun r hr => ?_, ku.2.1, ku.2.2⟩
    by_cases hrsp : r = .rsp
    · subst r; simp [t, State.setReg]
    · rw [show t.gpr r = u.gpr r by simp [t, State.setReg, hrsp], ku.gpr hr, State.callEntry_gpr _ hrsp]
  have hfr : CandidateFrame p s.mem t.mem := by
    intro a ha hout hstack
    refine (hfu a ha fun hc => ?_).trans (call_entry_frame h.base a (by simpa only [List.forall_mem_singleton] using hstack))
    rw [State.callEntry_rsp, h.base.sp] at hc
    exact hstack (callee_below a hc)
  have ht := h.keep hfr (fun j hj => hh j (by omega_using [hj])) kt
    (by simp [t, State.setReg, h.base.sp])
  have hu' : ModulusReady t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) := by
    refine ⟨⟨hu.good.scr.congr rfl, ?_, hu.good.hdr⟩, hu.inv, hu.n, hu.one, hu.r2, hu.r1, hu.rm1, hu.exponent⟩
    simpa [t, State.setReg] using hu.good.rdi
  have hp' : PhaseHeader p q c t := by
    refine ⟨(hh _ (by decide)).trans hp.bits, (hh _ (by decide)).trans hp.len,
      (hh _ (by decide)).trans hp.checks, ?_⟩
    change word u.mem (off p.B 256) (8 * VG.Impl.Rsa.X86_64.Crt.sLink) = p.B
    rw [call_root_word (Nat.le_trans (Nat.sub_le _ _) h.base.size64) hb_inner (by
        change 136 ≤ p.Z - 256
        have hh := hdr_lt_slot (p.phaseWords q) 8 (i := 31) (by decide)
        omega_using [hz, hh]),
      hf.word_eq (d := 8 * VG.Impl.Rsa.X86_64.Crt.sLink)
      (fun r hr => (h.base.modulus_ranges q r hr).2) (by decide)]
    have hl : word s.callEntry.mem (off p.B 256) (8 * VG.Impl.Rsa.X86_64.Crt.sLink) =
        word s.mem (off p.B 256) (8 * VG.Impl.Rsa.X86_64.Crt.sLink) :=
      call_root_word (Nat.le_trans (Nat.sub_le _ _) h.base.size64) hi (by
        change 136 ≤ p.Z - 256
        have hh := hdr_lt_slot (p.phaseWords q) 8 (i := 31) (by decide)
        omega_using [hz, hh])
    exact hl.trans hp.link
  refine ⟨(ku.gpr (by decide)).trans (State.callEntry_rsp s), ?_, mi', ht, hu', hp',
    fun j hj => hh j (by omega_using [hj]), hfr, kt⟩
  have hfout : u.mem.readW (s.gpr .rsp - 8) 64 = s.callEntry.mem.readW (s.gpr .rsp - 8) 64 := by
    apply Mem.readW_congr
    intro i hi8
    apply hfu
    swap
    · rw [State.callEntry_rsp]
      exact hole_byte (by omega_using [hi8])
    by_contra hn
    have hs : (below p.sp 128).Contains (s.gpr .rsp - 8 + BitVec.ofNat 64 i) 1 :=
      (show (below p.sp 128).Contains (s.gpr .rsp - 8) 8 by
        rw [h.base.sp]; exact below_call _ (by decide) (by decide)).byte
          (by rw [Mem.sub_ofNat_toNat _ (by omega_using [hi8])]; exact hi8)
    exact h.base.stackRoot _ (by change ofs p.B _ + 1 ≤ p.Z; omega_using [hn]) hs
  rw [hfout, State.callEntry_mem, Mem.readW_writeW_self64]

def PhasePrime (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) : Prop :=
  PhaseLoaded q c d s ∧ d.p.phaseValue q % 2 = 1

private theorem output_root {B x : Addr} {Z o : Nat} (hZ : Z ≤ 2 ^ 64) (ho : o + 8 ≤ Z)
    (hx : (⟨off B o, 8⟩ : Region).Contains x 1) : (⟨B, Z⟩ : Region).Contains x 1 := by
  change ofs (off B o) x + 1 ≤ 8 at hx
  change ofs B x + 1 ≤ Z
  rcases ofs_rebase B x (o := o) (by omega_using [hZ, ho]) with ⟨_, he⟩ | ⟨_, he⟩
  · omega_using [hx, he, ho]
  · omega_using [hx, he, ho, hZ]

private theorem outputs_apart {B : Addr} {Z : Nat} (hZ : Z ≤ 2 ^ 64) (h16 : 16 ≤ Z) :
    [(⟨off B (Z - 16), 8⟩ : Region), ⟨off B (Z - 8), 8⟩, ⟨B, Z - 16⟩].Pairwise Region.Disjoint := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, false_implies, implies_true,
    List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
  refine ⟨⟨fun x hx hy => ?_, fun x hx hy => ?_⟩, fun x hx hy => ?_⟩
  · change ofs (off B (Z - 16)) x + 1 ≤ 8 at hx
    change ofs (off B (Z - 8)) x + 1 ≤ 8 at hy
    rcases ofs_rebase B x (o := Z - 16) (by omega_using [hZ, h16]) with ⟨h₀, he⟩ | ⟨h₀, he⟩ <;>
      rcases ofs_rebase B x (o := Z - 8) (by omega_using [hZ, h16]) with ⟨h₁, hf⟩ | ⟨h₁, hf⟩ <;>
      omega_using [h₀, h₁, hx, hy, he, hf, hZ, h16]
  · change ofs (off B (Z - 16)) x + 1 ≤ 8 at hx
    change ofs B x + 1 ≤ Z - 16 at hy
    rcases ofs_rebase B x (o := Z - 16) (by omega_using [hZ, h16]) with ⟨h₀, he⟩ | ⟨h₀, he⟩ <;>
      omega_using [h₀, hx, hy, he, hZ, h16]
  · change ofs (off B (Z - 8)) x + 1 ≤ 8 at hx
    change ofs B x + 1 ≤ Z - 16 at hy
    rcases ofs_rebase B x (o := Z - 8) (by omega_using [hZ, h16]) with ⟨h₀, he⟩ | ⟨h₀, he⟩ <;>
      omega_using [h₀, hx, hy, he, hZ, h16]

/-- The preparation's timing state, within the workspace alone: its last
two words stand for the caller's other outputs, which the preparation never reaches. -/
private def prepareIn (d : PreparePublic) : PreparePublic :=
  ⟨d.B, d.Z - 16, d.w, d.N, [⟨off d.B (d.Z - 16), 8⟩, ⟨off d.B (d.Z - 8), 8⟩, ⟨d.B, d.Z - 16⟩]⟩

private theorem entry_prepare {q : Bool} {c : Checks} {d : CandidatePublic} {s : State} (M : Mont) (R : R2Impl M)
    (h : PhasePrime q c d s) :
    Covers (prepareIn (d.prep q)).wr s.callEntry.wr ∧
    (∀ r ∈ (prepareIn (d.prep q)).wr, r.Disjoint (hole (s.callEntry.gpr .rsp))) ∧
    (∃ t s', Exec isa (prepareModulus M.mm R.code) (s.callEntry.withRegions [] (prepareIn (d.prep q)).wr) t s') ∧
    PrepareBefore (prepareIn (d.prep q)) (s.callEntry.withRegions [] (prepareIn (d.prep q)).wr) := by
  have hb := h.1.1.1.base
  have hp := h.1.prepare h.2
  obtain ⟨mi, hg, hd, hz, hw, hk⟩ := hp.1
  have hi := call_entry_inner hb
  have hn := hb.scr.nowrap
  have hz8 : slot (d.prep q).w 8 ≤ (d.prep q).IZ := hd.z
  have hg' := Good.of_inScr hg hz8 hi rfl (by rw [State.callEntry_gpr _ (by decide)]; exact hg.rdi)
  have hroom : 256 + (256 + 28 * (8 * (d.p.phaseWords q + 2))) + 16 ≤ d.p.Z := by
    have hw : d.p.phaseWords q ≤ (d.p.bits + 63) / 64 := by
      rw [phase_width64]
      cases q
      · exact Nat.le_refl _
      · change (d.p.bits - 1 + 63) / 64 ≤ _
        omega_using []
    omega_using [hw, hb.room, hb.len, hb.bits1]
  have hin : (prepareIn (d.prep q)).IZ = d.p.Z - 16 - 256 := rfl
  have hI : (prepareIn (d.prep q)).I = off d.p.B 256 := rfl
  have hsB : Covers [⟨d.p.B, d.p.Z - 16⟩] s.callEntry.wr := by
    have hc := hb.scr.region (d := 0) (n := d.p.Z - 16) (by omega_using [hroom]) (by omega_using [hroom])
    rw [show off d.p.B 0 = d.p.B by simp [off]] at hc
    exact Covers.one hc
  have hsU : Covers [⟨off d.p.B (d.p.Z - 8), 8⟩] s.callEntry.wr :=
    Covers.one (hb.scr.region (d := d.p.Z - 8) (n := 8) (by omega_using [hroom]) (by decide))
  have hsO : Covers [⟨off d.p.B (d.p.Z - 16), 8⟩] s.callEntry.wr :=
    Covers.one (hb.scr.region (d := d.p.Z - 16) (n := 8) (by omega_using [hroom]) (by decide))
  have hwr : (prepareIn (d.prep q)).wr = [⟨off d.p.B (d.p.Z - 16), 8⟩, ⟨off d.p.B (d.p.Z - 8), 8⟩, ⟨d.p.B, d.p.Z - 16⟩] := rfl
  have hctx : PrepareBefore (prepareIn (d.prep q)) (s.callEntry.withRegions [] (prepareIn (d.prep q)).wr) := by
    refine ⟨⟨mi, ⟨⟨⟨d.p.B, 256, d.p.Z - 16, by rw [hwr]; simp, rfl, by omega_using [hin, hroom], by omega_using [hn]⟩, ?_⟩,
      hg'.rdi, hg'.hdr⟩, ⟨?_, ?_, hd.w4, hd.w128⟩, ?_, rfl, ?_⟩, ?_, hp.2.2⟩
    · have := hg.scr.nowrap
      change (off d.p.B 256).toNat + (d.p.Z - 256) ≤ 2 ^ 64 at this
      change (off d.p.B 256).toNat + (d.p.Z - 16 - 256) ≤ 2 ^ 64
      omega_using [this]
    · change 256 + 8 * (8 * (d.p.phaseWords q + 2)) ≤ d.p.Z - 16 - 256
      omega_using [hroom]
    · change 256 + 26 * (8 * (d.p.phaseWords q + 2)) + 8 * (d.p.phaseWords q + 2) ≤ d.p.Z - 16 - 256
      omega_using [hroom]
    · change 256 + 28 * (8 * (d.p.phaseWords q + 2)) ≤ d.p.Z - 16 - 256
      omega_using [hroom]
    · refine ⟨_, _, _, rfl, Nat.le_refl 8, ?_, ?_, ?_⟩
      · change 512 ≤ d.p.Z - 16
        omega_using [hroom]
      · exact outputs_apart hb.size64 (by change 16 ≤ d.p.Z; omega_using [hroom])
      · rw [hwr]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨by decide, by decide, by omega_using [hn]⟩
    · change wv s.callEntry.mem (off d.p.B 256) (slot (d.p.phaseWords q) aN) (d.p.phaseWords q) = d.p.phaseValue q
      change slot (d.p.phaseWords q) 8 ≤ d.p.Z - 256 at hz8
      rw [call_root_wv (Nat.le_trans (Nat.sub_le _ _) hb.size64) hi (by
        have hh := slot_le (w := d.p.phaseWords q) (show aN < 8 by decide)
        omega_using [hh, hz8])]
      exact hp.2.1
  refine ⟨?_, ?_, ?_, hctx⟩
  · rw [hwr]
    exact hsO.cons (Covers.pair hsU hsB)
  · rw [hwr, State.callEntry_rsp, hb.sp]
    intro r hr x hx hc
    refine hb.stackRoot x ?_ (callee_below x hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact output_root hb.size64 (by omega_using [hroom]) hx
    · exact output_root hb.size64 (by omega_using [hroom]) hx
    · change ofs d.p.B x + 1 ≤ d.p.Z - 16 at hx
      change ofs d.p.B x + 1 ≤ d.p.Z
      omega_using [hx]
  · obtain ⟨⟨mi', hg₂, hd₂, _⟩, hn₂, ho₂, h1₂, hl₂⟩ := hctx
    obtain ⟨t, s', he, -⟩ := prepareModulus_ok M R hg₂ hd₂ hn₂ ho₂ h1₂ hl₂
    exact ⟨t, s', he⟩

theorem prepareCall_ct (name : String) (M : Mont) (R : R2Impl M) {c₀ : Prog isa} (hc : c₀.InlineOk = true)
    (hi₀ : c₀.inline = prepareModulus M.mm R.code) (q : Bool) (c : Checks) :
    RelCT isa (Two (PhasePrime q c)) (.call name c₀) fun _ _ => True := by
  have hct : RelCT isa (Two fun d s => ∃ s₀, PhasePrime q c d s₀ ∧ s = s₀.callEntry) c₀ fun _ _ => True := by
    refine RelCT.of_inline_in (N := Two PrepareBefore) hc ?_ (by rw [hi₀]; exact prepareModulus_ct M R)
    rintro _ _ ⟨d, ⟨s₁, h₁, rfl⟩, ⟨s₂, h₂, rfl⟩⟩
    obtain ⟨c₁, d₁, e₁, p₁⟩ := entry_prepare M R h₁
    obtain ⟨c₂, d₂, e₂, p₂⟩ := entry_prepare M R h₂
    rw [← hi₀] at e₁ e₂
    refine ⟨_, _, c₁, c₂, d₁, d₂, e₁, e₂, ?_, prepareIn (d.prep q), p₁, p₂⟩
    rw [State.callEntry_rsp, State.callEntry_rsp, h₁.1.1.1.base.sp, h₂.1.1.1.base.sp]
  apply RelCT.callBody hct
  · rintro s t ⟨d, hs, ht⟩
    exact ⟨d, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
  · rintro s t ⟨d, hs, ht⟩
    exact hs.1.1.1.base.sp.trans ht.1.1.1.base.sp.symm

/-- The modulus preparation used by all witness phases. Its contract
includes the caller's tape, headers, memory frame and timing policy. -/
structure Preparation where
  code : Prog isa
  ok : ∀ {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64},
    CandidateTape p used s → Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi →
    PhaseHeader p q c s →
    wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q →
    p.phaseValue q % 2 = 1 →
    WP isa code s fun t => ∃ mi', CandidateTape p used t ∧
      ModulusReady t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) ∧
      PhaseHeader p q c t ∧ CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧ Keep mmRegs s t
  ct : ∀ q c, RelCT isa (Two (PhasePrime q c)) code fun _ _ => True

def Preparation.called (name : String) (M : Mont) (R : R2Impl M) (c₀ : Prog isa) (hc : c₀.InlineOk = true)
    (hi₀ : c₀.inline = prepareModulus M.mm R.code) : Preparation where
  code := .call name c₀
  ok := prepareCall_state_ok name M R hc hi₀
  ct := prepareCall_ct name M R hc hi₀

theorem prepare_inlineOk (mul : Nat → Nat → Nat → Prog isa) (hm : ∀ o a b, (mul o a b).InlineOk = true) :
    (prepareModulus mul (VG.Impl.Bignum.X86_64.R2Words.choice mul)).InlineOk = true := by
  have hp : (prepareModulus (fun _ _ _ => .block []) (VG.Impl.Bignum.X86_64.R2Words.choice fun _ _ _ => .block [])).InlineOk = true := by
    decide +kernel
  unfold prepareModulus prepareR2 prepareConstants VG.Impl.Bignum.X86_64.R2Words.choice VG.Impl.Bignum.X86_64.R2Words.fast VG.Impl.Bignum.X86_64.R2Words.old R2Squares.run at hp ⊢
  simp only [inlineOk_seqs, Code.InlineOk, List.all_cons, hm] at hp ⊢
  exact hp

theorem prepare_inline (mul : Nat → Nat → Nat → Prog isa) :
    (prepareModulus mul (VG.Impl.Bignum.X86_64.R2Words.choice mul)).inline =
      prepareModulus (fun o a b => (mul o a b).inline) (VG.Impl.Bignum.X86_64.R2Words.choice fun o a b => (mul o a b).inline) := by
  unfold prepareModulus prepareR2 prepareConstants VG.Impl.Bignum.X86_64.R2Words.choice VG.Impl.Bignum.X86_64.R2Words.fast VG.Impl.Bignum.X86_64.R2Words.old R2Squares.run
  simp only [Code.inline, inline_seqs, List.map_cons, List.map_nil]
  simp (disch := decide) only [inline_of_noCalls, map_inline_of_noCalls]

/-- The preparation, called, with the backend's multiplication. -/
def Preparation.shared (name : String) (U : Muls) : Preparation :=
  .called name U.mont (R2Impl.words U.mont) (prepareModulus U.mm (VG.Impl.Bignum.X86_64.R2Words.choice U.mm)) (prepare_inlineOk U.mm U.ok) (by
    rw [prepare_inline]
    simp only [U.inline]
    rfl)

end VG.Proof.Ffdh.X86_64.ParameterCandidate
