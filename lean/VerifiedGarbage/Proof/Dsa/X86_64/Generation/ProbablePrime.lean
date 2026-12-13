module

public import VerifiedGarbage.Impl.Dsa.X86_64.Generation.ProbablePrime
public import VerifiedGarbage.Impl.RsaKeyGen.X86_64.SharedCandidate
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.DrawRound
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.PrimeFrame
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.PrimeTrial
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.WitnessMont
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Backend
import VerifiedGarbage.Proof.Bignum.X86_64.PcCT
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Dsa.Generation.Primality
import VerifiedGarbage.Proof.Dsa.X86_64.Generation.LoopInit
import VerifiedGarbage.Proof.Dsa.X86_64.Generation.LoopState
import VerifiedGarbage.Proof.Dsa.X86_64.Generation.LoopStep
import VerifiedGarbage.Proof.Dsa.X86_64.Generation.SourceFrame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.MillerRabin.X86_64.CallerStages
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MontAll


/-! # Shared preparation for DSA's probable-prime operation

Preparation may be inline or called. Its memory frame includes the existing
stack allowance, while its candidate, tape and immutable arguments retain
the same contracts.
-/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Proof.Ffdh.X86_64.ParameterCandidate
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.RsaKeyGen.X86_64.Candidate

private theorem modulus_fits (P : PrimeParams) :
    ∀ r ∈ modulusRanges P.w, r.1 + r.2 ≤ P.Z := by
  have hroom := P.room
  simp only [modulusRanges, prepareRanges, constantRanges, r2Ranges, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;>
    simp only [slot, hdrBytes, aAcc, aTmp, aOne, aR2, aY, aR1, aRm1, aE,
      sMinv, sCnt, sFn] at hroom ⊢ <;> omega_using [hroom]

private theorem modulus_headers (w : Nat) :
    ∀ k ∈ [kOut, kUsedP, kLen, kRand, kRandLen, kUsed, kChecks], ∀ r ∈ modulusRanges w,
      8 * k + 8 ≤ r.1 ∨ r.1 + r.2 ≤ 8 * k := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [modulusRanges, prepareRanges, constantRanges, r2Ranges,
      List.cons_append, List.nil_append, sCnt] <;> rng_disj

private theorem entry_frame (P : PrimeParams) {s : State} (hsp : s.gpr .rsp = P.sp) :
    Frame [below P.sp 128] s.mem s.callEntry.mem :=
  Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _
    (by rw [hsp]; exact below_call _ (by decide) (by decide))

/-- A call's return slot is disjoint from the primality workspace. -/
theorem PrimeParams.callEntry_root (P : PrimeParams) {s : State} (hsp : s.gpr .rsp = P.sp) :
    ∀ x, ofs P.B x < P.Z → s.callEntry.mem x = s.mem x := by
  intro x hx
  exact entry_frame P hsp x (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact P.stackSeparate x (by change ofs P.B x + 1 ≤ P.Z; omega_using [hx]))

private theorem root_wv {B : Addr} {Z d w : Nat} {m m' : Mem}
    (hZ : Z ≤ 2 ^ 64) (he : ∀ x, ofs B x < Z → m' x = m x) (hd : d + 8 * w ≤ Z) :
    wv m' B d w = wv m B d w :=
  wv_congr fun i hi => call_root_word hZ he (by omega_using [hd, hi])

/-- The workspace is clear of a nested call's return address. -/
theorem PrimeParams.callee_hole (P : PrimeParams) : Region.Disjoint ⟨P.B, P.Z⟩ (hole (P.sp - 8)) :=
  fun x hx hc => P.stackSeparate x hx (callee_below x hc)

/-- The workspace header is not changed by a call's return address. -/
theorem PrimeParams.callEntry_good (P : PrimeParams) {s : State} {mi : BitVec 64}
    (hg : Good s P.B P.Z P.w mi) (hsp : s.gpr .rsp = P.sp) :
    Good s.callEntry P.B P.Z P.w mi :=
  Good.of_inScr hg P.dims.z (P.callEntry_root hsp) rfl
    (by rw [State.callEntry_gpr _ (by decide)]; exact hg.rdi)

/-- The candidate is not changed by a call's return address. -/
theorem PrimeParams.callEntry_value (P : PrimeParams) {s : State} {mi : BitVec 64}
    (hg : Good s P.B P.Z P.w mi) (hsp : s.gpr .rsp = P.sp)
    (hn : wv s.mem P.B (slot P.w aN) P.w = P.N) :
    wv s.callEntry.mem P.B (slot P.w aN) P.w = P.N := by
  rw [root_wv (Nat.le_trans (Nat.le_add_left _ _) hg.scr.nowrap) (P.callEntry_root hsp) (by
    have hs := slot_le (w := P.w) (show aN < 8 by decide)
    have hz := P.dims.z
    omega_using [hz, hs])]
  exact hn

/-- Calling preparation preserves the input's immutable headers and random
tape, and stores its return address only in the existing stack allowance. -/
theorem primeSetup_call_ok (name : String) (M : Mont) {c₀ : Prog isa} (hc : c₀.InlineOk = true)
    (hi₀ : c₀.inline = Impl.Dsa.X86_64.Generation.primeSetup M.mm)
    {P : PrimeParams} {mi : BitVec 64} {used : Nat} {s : State}
    (h : PrimeInput P mi used s) (hw : P.w ≤ 48) :
    WP isa (.call name c₀) s fun t =>
      ∃ mi', PrimeState P mi' used t ∧
        WorkFrame P.B (modulusRanges P.w) (primeExtras P) s.mem t.mem ∧ Keep mmRegs s t := by
  have hg := P.callEntry_good h.good h.stack
  have hn := P.callEntry_value h.good h.stack h.n
  apply WP.callBody
  have hdis : Region.Disjoint ⟨P.B, P.Z⟩ (hole (s.callEntry.gpr .rsp)) := by
    rw [State.callEntry_rsp, h.stack]; exact P.callee_hole
  refine WP.mono (WP.of_inline_scr hc hg.scr (dims_pos P.dims) hdis (by
    rw [hi₀]
    exact primeSetup_ok M (good_narrow hg) P.dims hn P.odd (by omega_using [P.n3]) hw)) ?_
  rintro u ⟨b, ⟨mi', hb, hf, kb⟩, hgu, hrdu, hwru, hmu, hin⟩
  have ku : Keep mmRegs s.callEntry u := keep_widen kb hgu hrdu hwru
  have hu : ModulusReady u P.B P.Z P.w mi' P.N :=
    hb.widen P.dims hg.scr hin hwru (by rw [hgu]; exact hb.good.rdi)
  let t := u.setReg .rsp (s.gpr .rsp)
  have kt : Keep mmRegs s t := by
    refine ⟨fun r hr => ?_, ku.2.1, ku.2.2⟩
    by_cases hrs : r = .rsp
    · subst r; simp [t, State.setReg]
    · rw [show t.gpr r = u.gpr r by simp [t, State.setReg, hrs],
        ku.gpr hr, State.callEntry_gpr _ hrs]
  have ft : WorkFrame P.B (modulusRanges P.w) (primeExtras P) s.mem t.mem := by
    intro x hx hr
    have hst : ¬(below P.sp 128).Contains x 1 := hx _ (by simp [primeExtras])
    refine ((hmu x fun hc => hst ?_).trans (hf x hr)).trans (entry_frame P h.stack x (by
      intro r hmem; simp only [List.mem_singleton] at hmem; subst r
      exact hst))
    rw [State.callEntry_rsp, h.stack] at hc
    exact callee_below x hc
  have ready : ModulusReady t P.B P.Z P.w mi' P.N :=
    hu.of_words P.dims (fun _ _ => rfl) rfl (by
      simpa [t, State.setReg] using hu.good.rdi)
  have headers : ∀ k ∈ [kOut, kUsedP, kLen, kRand, kRandLen, kUsed, kChecks],
      word t.mem P.B (8 * k) = word s.mem P.B (8 * k) := by
    intro k hk
    have hk32 : k < 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact prime_frame_word h.good.scr.nowrap ft hk32 (modulus_headers P.w k hk)
  have ht : PrimeState P mi' used t :=
    ⟨ready, (headers _ (by simp)).trans h.ptr, (headers _ (by simp)).trans h.len,
      (headers _ (by simp)).trans h.draw, (headers _ (by simp)).trans h.rand,
      (headers _ (by simp)).trans h.randLen, (headers _ (by simp)).trans h.used,
      (headers _ (by simp)).trans h.checks,
      source_of_work h.source ft (modulus_fits P) P.tape_extras P.randMax kt,
      fun i hi => by rw [kt.2.2]; exact h.writable i hi,
      by simp [t, State.setReg, h.stack]⟩
  refine ⟨(ku.gpr (by decide)).trans (State.callEntry_rsp s), ?_, mi', ht, ft, kt⟩
  have fm := InScr.of_frm hf (modulus_fits P)
  have fret : u.mem.readW (s.gpr .rsp - 8) 64 = s.callEntry.mem.readW (s.gpr .rsp - 8) 64 := by
    apply Mem.readW_congr
    intro i hi
    rw [hmu _ (by rw [State.callEntry_rsp]; exact hole_byte (by omega_using [hi]))]
    apply fm
    by_contra hout
    have hs : (below P.sp 128).Contains (s.gpr .rsp - 8 + BitVec.ofNat 64 i) 1 :=
      (show (below P.sp 128).Contains (s.gpr .rsp - 8) 8 by
        rw [h.stack]; exact below_call _ (by decide) (by decide)).byte
          (by rw [Mem.sub_ofNat_toNat _ (by omega_using [hi])]; exact hi)
    exact P.stackSeparate _ (by change ofs P.B _ + 1 ≤ P.Z; omega_using [hout]) hs
  rw [fret, State.callEntry_mem, Mem.readW_writeW_self64]

/-- Calling trial division preserves the input, and stores its return address
only in the existing stack allowance. -/
theorem primeTrial_call_ok {P : PrimeParams} {mi : BitVec 64} {used : Nat} {s : State}
    (h : PrimeInput P mi used s) (hw : P.w ≤ 48) (hz : slot P.w aTab + 2048 ≤ P.Z)
    (hn : 8161 < P.N) (hpolicy : 1024 < Spec.Dsa.bitLength P.N ↔ 16 < P.w) :
    WP isa trialCall s fun t =>
      t.zf = some (!Spec.RsaKeyGen.obviouslyComposite (Spec.Dsa.bitLength P.N) P.N) ∧ PrimeInput P mi used t ∧
        WorkFrame P.B (primeTrialRanges P.w) (primeExtras P) s.mem t.mem ∧ Keep mmRegs s t := by
  have hg := P.callEntry_good h.good h.stack
  have hc := P.callEntry_value h.good h.stack h.n
  have hfit := primeTrial_fits hz
  apply WP.callBody
  refine WP.mono (primeTrial_ok P hg hc hw hz hn hpolicy) fun u ⟨hzf, hgu, hnu, hf, ku⟩ => ?_
  let t := u.setReg .rsp (s.gpr .rsp)
  have kt : Keep mmRegs s t := by
    refine ⟨fun r hr => ?_, ku.2.1, ku.2.2⟩
    by_cases hrs : r = .rsp
    · subst r; simp [t, State.setReg]
    · rw [show t.gpr r = u.gpr r by simp [t, State.setReg, hrs],
        ku.gpr hr, State.callEntry_gpr _ hrs]
  have ft : WorkFrame P.B (primeTrialRanges P.w) (primeExtras P) s.mem t.mem := by
    intro x hx hr
    exact (hf x hr).trans (entry_frame P h.stack x (by
      intro r hmem; simp only [List.mem_singleton] at hmem; subst r
      exact hx _ (by simp [primeExtras])))
  have headers : ∀ k ∈ [kOut, kUsedP, kLen, kRand, kRandLen, kUsed, kChecks],
      word t.mem P.B (8 * k) = word s.mem P.B (8 * k) := by
    intro k hk
    have hk32 : k < 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact prime_frame_word h.good.scr.nowrap ft hk32 (primeTrial_headers P.w k hk)
  have ht : PrimeInput P mi used t :=
    ⟨⟨hgu.scr.congr rfl, by simpa [t, State.setReg] using hgu.rdi, hgu.hdr⟩, hnu,
      (headers _ (by simp)).trans h.ptr, (headers _ (by simp)).trans h.len,
      (headers _ (by simp)).trans h.draw, (headers _ (by simp)).trans h.rand,
      (headers _ (by simp)).trans h.randLen, (headers _ (by simp)).trans h.used,
      (headers _ (by simp)).trans h.checks,
      source_of_work h.source ft hfit P.tape_extras P.randMax kt,
      fun i hi => by rw [kt.2.2]; exact h.writable i hi,
      by simp [t, State.setReg, h.stack]⟩
  refine ⟨(ku.gpr (by decide)).trans (State.callEntry_rsp s), ?_, hzf, ht, ft, kt⟩
  have fm := InScr.of_frm hf hfit
  have fret : u.mem.readW (s.gpr .rsp - 8) 64 = s.callEntry.mem.readW (s.gpr .rsp - 8) 64 := by
    apply Mem.readW_congr
    intro i hi
    apply fm
    by_contra hout
    have hs : (below P.sp 128).Contains (s.gpr .rsp - 8 + BitVec.ofNat 64 i) 1 :=
      (show (below P.sp 128).Contains (s.gpr .rsp - 8) 8 by
        rw [h.stack]; exact below_call _ (by decide) (by decide)).byte
          (by rw [Mem.sub_ofNat_toNat _ (by omega_using [hi])]; exact hi)
    exact P.stackSeparate _ (by change ofs P.B _ + 1 ≤ P.Z; omega_using [hout]) hs
  rw [fret, State.callEntry_mem, Mem.readW_writeW_self64]

/-- A preparation implementation with the same candidate, tape and memory
contract whatever its code. -/
structure Preparation where
  code : Prog isa
  ok : ∀ {P : PrimeParams} {mi : BitVec 64} {used : Nat} {s : State},
    PrimeInput P mi used s → P.w ≤ 48 → WP isa code s fun t =>
      ∃ mi', PrimeState P mi' used t ∧
        WorkFrame P.B (modulusRanges P.w) (primeExtras P) s.mem t.mem ∧ Keep mmRegs s t

theorem primeSetup_inlineOk (mul : Nat → Nat → Nat → Prog isa) (hm : ∀ o a b, (mul o a b).InlineOk = true) :
    (Impl.Dsa.X86_64.Generation.primeSetup mul).InlineOk = true := by
  have hp : (Impl.Dsa.X86_64.Generation.primeSetup fun _ _ _ => .block []).InlineOk = true := by decide +kernel
  unfold Impl.Dsa.X86_64.Generation.primeSetup Impl.Dsa.X86_64.Generation.primeR2 Impl.Dsa.X86_64.Arithmetic.constants
    Impl.Ffdh.X86_64.ParameterCandidate.prepareConstants Impl.Bignum.X86_64.R2Words.choice
    Impl.Bignum.X86_64.R2Words.fast Impl.Bignum.X86_64.R2Words.old R2Squares.run at hp ⊢
  simp only [inlineOk_seqs, Code.InlineOk, List.all_cons, hm] at hp ⊢
  exact hp

theorem primeSetup_inline (U : Muls) : (Impl.Dsa.X86_64.Generation.primeSetup U.mm).inline =
    Impl.Dsa.X86_64.Generation.primeSetup U.mont.mm := by
  unfold Impl.Dsa.X86_64.Generation.primeSetup Impl.Dsa.X86_64.Generation.primeR2 Impl.Dsa.X86_64.Arithmetic.constants
    Impl.Ffdh.X86_64.ParameterCandidate.prepareConstants Impl.Bignum.X86_64.R2Words.choice
    Impl.Bignum.X86_64.R2Words.fast Impl.Bignum.X86_64.R2Words.old R2Squares.run
  simp only [Code.inline, inline_seqs, List.map_cons, List.map_nil, U.inline]
  simp (disch := decide) only [inline_of_noCalls, map_inline_of_noCalls]

def Preparation.called (name : String) (U : Muls) : Preparation where
  code := .call name (Impl.Dsa.X86_64.Generation.primeSetup U.mm)
  ok := primeSetup_call_ok name U.mont (primeSetup_inlineOk U.mm U.ok) (primeSetup_inline U)

/-- Share preparation by arithmetic identity. -/
def Preparation.forRound (v : RoundImpl) : Preparation :=
  .called ("vg_dsa_prime_setup" ++ v.arithSuffix) (.of v)

end VG.Proof.Dsa.X86_64.Generation

end

/-! # The complete native primality operation matches DSA's specification -/

-- Formerly `VerifiedGarbage/Proof/Dsa/X86_64/Generation/PrimeReject.lean`, which only this module imported.
section

/-! # Trial-division rejection preserves the tape without consuming a witness -/

section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.RsaKeyGen.X86_64

theorem primeReject_ok {P : PrimeParams} {mi : BitVec 64} {used : Nat} {s : State}
    (h : PrimeInput P mi used s) :
    WP isa (.block [.mov32 .rax (.imm 3), .store (hdr kStat) .rax]) s fun t =>
      PrimeInput P mi used t ∧ word t.mem P.B (8 * kStat) = BitVec.ofNat 64 3 ∧
      Frm P.B [(8 * kStat, 8)] s.mem t.mem ∧ Keep mmRegs s t := by
  have hz := P.z256
  have hst := h.good.scr.st (d := 8 * kStat) (by change 240 ≤ P.Z; omega)
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
    t.mem = s.mem.writeW (off P.B (8 * kStat)) (BitVec.ofNat 64 3))
    (by xrun [State.ea, hdr, hdrOff, h.good.rdi, hst]; rfl) rfl) fun t ⟨hm, hk⟩ => ?_
  have hf : Frm P.B [(8 * kStat, 8)] s.mem t.mem := by
    rw [hm]; exact Frm.of_outside (writeW_outside _ P.B _ (d := 8 * kStat) (by decide)) (by simp)
  have hg : Good t P.B P.Z P.w mi :=
    ⟨h.good.scr.congr hk.2.2, (hk.gpr (by decide)).trans h.good.rdi,
      by rw [hm]; exact h.good.hdr.store (by decide) (by decide) _⟩
  have hn : wv t.mem P.B (slot P.w aN) P.w = P.N := by
    rw [hf.wv_eq (by rng_disj)
      (by have := P.dims.z; have := h.good.scr.nowrap; simp only [slot, hdrBytes, aN] at *; omega)]
    exact h.n
  have k : Keep mmRegs s t := hk.mono (by decide)
  have ht := h.advance hg hn hf k
    (by simp only [List.mem_singleton, forall_eq]; change 240 ≤ P.Z; omega)
    (by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rng_disj)
  exact ⟨ht, by rw [hm, word_writeW_self], hf, k⟩

end VG.Proof.Dsa.X86_64.Generation
end

end

-- Formerly `VerifiedGarbage/Proof/Dsa/X86_64/Generation/PrimeLoop.lean`, which only this module imported.
section

/-! # The complete DSA witness loop implements RSA's blinded primality loop -/

section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.MillerRabin.X86_64

theorem millerRabin_ok (U : VG.Proof.Ffdh.X86_64.ParameterCandidate.Muls) (K : Kernel) {P : PrimeParams} {mi : BitVec 64} {used : Nat} {s : State}
    (h : PrimeState P mi used s) (hu : used ≤ P.rand.length) :
    WP isa (Impl.Dsa.X86_64.Generation.millerRabin U.mm K.run) s
      (PrimeLoopEnd P mi s (primeRest P 1 0 used)) := by
  unfold Impl.Dsa.X86_64.Generation.millerRabin
  refine WP.seq (WP.mono (primeLoopInit_ok h hu) fun u hI => ?_)
  exact WP.loop
    (fun n t => ∃ i uni used', n = P.rand.length - used' ∧
      PrimeLoopState P mi s (primeRest P 1 0 used) i uni used' t)
    (fun n t ⟨i, uni, used', hn, hstate⟩ =>
      WP.mono (primeIteration_ok U K hstate) fun t' ht => ht.imp (fun ht => ht)
        fun ⟨he, uni', hnext⟩ =>
          ⟨he, P.rand.length - (used' + P.drawBytes),
            by have := hnext.usedBound; have := P.drawMin; omega,
            i + 1, uni', used' + P.drawBytes, rfl, hnext⟩)
    (P.rand.length - used) u ⟨1, 0, used, rfl, hI⟩

end VG.Proof.Dsa.X86_64.Generation
end

end

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.Ffdh.X86_64.ParameterCandidate VG.Proof.MillerRabin.X86_64

def primeRanges (w : Nat) : List (Nat × Nat) :=
  primeTrialRanges w ++ modulusRanges w ++ drawRoundRanges w ++ [(8 * kStat, 8)]

def PrimeEnd (P : PrimeParams) (s₀ : State) (res : Option (Bool × List Byte)) (s : State) : Prop :=
  ∃ mi used, PrimeInput P mi used s ∧ used ≤ P.rand.length ∧
    (res = none → word s.mem P.B (8 * kStat) = BitVec.ofNat 64 0) ∧
    (∀ b rest, res = some (b, rest) →
      word s.mem P.B (8 * kStat) = BitVec.ofNat 64 (if b then 1 else 3) ∧
      used = P.rand.length - rest.length) ∧
    WorkFrame P.B (primeRanges P.w) (primeExtras P) s₀.mem s.mem ∧ Keep mmRegs s₀ s

theorem probablePrime_ok (U : VG.Proof.Ffdh.X86_64.ParameterCandidate.Muls) (K : Kernel) (S : Preparation) {P : PrimeParams} {mi : BitVec 64} {used : Nat} {s : State}
    (h : PrimeInput P mi used s) (hu : used ≤ P.rand.length)
    (hw : P.w ≤ 48) (hz : slot P.w aTab + 2048 ≤ P.Z) (hn : 8161 < P.N)
    (hpolicy : 1024 < Spec.Dsa.bitLength P.N ↔ 16 < P.w)
    (hchecks : P.checks = Spec.Dsa.primeChecks (Spec.Dsa.bitLength P.N)) :
    WP isa (Impl.Dsa.X86_64.Generation.probablePrime U.mm K.run S.code) s
      (PrimeEnd P s (Spec.Dsa.probablePrime P.N (P.rand.drop used))) := by
  have hspec := VG.Proof.Dsa.Generation.probablePrime_large (by omega_using [hn] : 3 < P.N) P.odd (P.rand.drop used)
  unfold Impl.Dsa.X86_64.Generation.probablePrime
  refine WP.seq (WP.mono (primeTrial_call_ok h hw hz hn hpolicy) fun u ⟨hflag, hi, hf, hk⟩ => ?_)
  have fu : WorkFrame P.B (primeRanges P.w) (primeExtras P) s.mem u.mem :=
    hf.mono (by intro r hr; simp only [primeRanges, List.mem_append]; exact Or.inl (Or.inl (Or.inl hr)))
  refine WP.ite (!Spec.RsaKeyGen.obviouslyComposite (Spec.Dsa.bitLength P.N) P.N)
    (by simp [eval, hflag]) (fun hpass => ?_) (fun hfail => ?_)
  · have hnot : Spec.RsaKeyGen.obviouslyComposite (Spec.Dsa.bitLength P.N) P.N = false := by
      simpa only [Bool.not_eq_true'] using hpass
    have hres : Spec.Dsa.probablePrime P.N (P.rand.drop used) = primeRest P 1 0 used := by
      rw [hspec, hnot]
      simp only [Bool.false_eq_true, ite_false, primeRest, hchecks]
    refine WP.seq (WP.mono (S.ok hi hw) fun v ⟨mi', hv, fv, kv⟩ => ?_)
    have fuv : WorkFrame P.B (primeRanges P.w) (primeExtras P) u.mem v.mem :=
      fv.mono (by intro r hr; simp only [primeRanges, List.mem_append]; exact Or.inl (Or.inl (Or.inr hr)))
    refine WP.mono (millerRabin_ok U K hv hu) fun t ⟨used', ht, hut, he, hr, ft, kt⟩ => ?_
    refine ⟨mi', used', ht.input, hut, ?_, ?_, ?_, ((hk.trans kv).trans kt).mono (by decide)⟩
    · intro hnone; exact he (hres ▸ hnone)
    · intro b rest hs; exact hr b rest (hres ▸ hs)
    · exact (fu.trans fuv).trans (ft.mono (by
        intro r hr; simp only [primeRanges, List.mem_append]; exact Or.inl (Or.inr hr)))
  · have hyes : Spec.RsaKeyGen.obviouslyComposite (Spec.Dsa.bitLength P.N) P.N = true := by
      simpa only [Bool.not_eq_false'] using hfail
    have hres : Spec.Dsa.probablePrime P.N (P.rand.drop used) = some (false, P.rand.drop used) := by
      rw [hspec, hyes]; rfl
    refine WP.mono (primeReject_ok hi) fun t ⟨ht, hstat, ft, kt⟩ => ?_
    refine ⟨mi, used, ht, hu, ?_, ?_, ?_, (hk.trans kt).mono (by decide)⟩
    · intro hnone; rw [hres] at hnone; cases hnone
    · intro b rest hs
      obtain ⟨hb, hr⟩ := Prod.mk.inj (Option.some.inj (hres.symm.trans hs))
      subst b rest
      exact ⟨hstat, by rw [List.length_drop]; omega_using [hu]⟩
    · exact fu.trans (ft.work.mono (by
        intro r hr; simp only [primeRanges, List.mem_append]; exact Or.inr hr))

end VG.Proof.Dsa.X86_64.Generation
