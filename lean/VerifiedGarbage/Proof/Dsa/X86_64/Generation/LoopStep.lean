module

public import VerifiedGarbage.Impl.Dsa.X86_64.Generation.PrimeLoop
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.LoopState
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.PrimeState
import Mathlib.Tactic.Conv
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MillerRabin.X86_64.CallerStages
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MontAll
import VerifiedGarbage.Proof.RsaKeyGen.X86_64.MrMain


/-! # Refuse an incomplete draw without advancing the random tape -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

theorem tapeCheck_ok {P : PrimeParams} {mi : BitVec 64} {used : Nat} {s : State}
    (h : PrimeState P mi used s) (hu : used ≤ P.rand.length) :
    WP isa (.block Impl.Dsa.X86_64.Generation.tapeCheck) s fun t =>
      t.cf = some (decide (P.rand.length < used + P.drawBytes)) ∧ t.mem = s.mem ∧ Keep [.rcx, .rax] s t := by
  have hld : ∀ i < 32, InRegions (s.rd ++ s.wr) (off P.B (8 * i)) 8 := fun i hi =>
    h.ready.good.scr.ld (by have := hdr_lt_slot P.w 8 hi; have := P.dims.z; omega_arith)
  have hsub : BitVec.ofNat 64 P.rand.length - BitVec.ofNat 64 used = BitVec.ofNat 64 (P.rand.length - used) :=
    Offset.ofNat_sub_ofNat hu
  have hrem : P.rand.length - used < 2 ^ 64 := by have := P.randMax; omega_using [this]
  have hdraw : P.drawBytes < 2 ^ 64 := by have := P.drawMax; omega_using [this]
  refine WP.mono (WP.keep [.rcx, .rax] (Q := fun t =>
    t.cf = some (decide (P.rand.length < used + P.drawBytes)) ∧ t.mem = s.mem) (by
    xrun [Impl.Dsa.X86_64.Generation.tapeCheck, State.ea, hdr, hdrOff, h.ready.good.rdi,
      hld kRandLen (by decide), hld kUsed (by decide), hld kLen (by decide), h.randLen, h.used, h.draw,
      hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt hdraw]
    exact decide_eq_decide.mpr (by omega_using [hu])) rfl) fun _ ⟨⟨hf, hm⟩, hk⟩ => ⟨hf, hm, hk⟩

end VG.Proof.Dsa.X86_64.Generation

end

/-! ### `Dsa.X86_64.Generation.LoopExhausted`, which this module and modules that import it used -/

section

/-! # Exhaustion ends the primality loop without reading an incomplete draw -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64 VG.Proof.RsaKeyGen.X86_64

theorem loopExhausted_ok {P : PrimeParams} {mi : BitVec 64} {s₀ s : State}
    {res : Option (Bool × List Byte)} {i uni used : Nat}
    (h : PrimeLoopState P mi s₀ res i uni used s) (hshort : P.rand.length < used + P.drawBytes) :
    WP isa (.seq (.block [.alu32 .xor .rax (.reg .rax), .store (hdr kStat) .rax])
      (.block [.mov .rax (.mem (hdr kStat)), .alu .cmp .rax (.imm 4)])) s fun t =>
        isa.eval .e t = some false ∧ PrimeLoopEnd P mi s₀ res t := by
  have hr := VG.Proof.RsaKeyGen.mrLoop_step P.N P.checks (Spec.Rsa.splitTwos (P.N - 1)).1
    (Spec.Rsa.splitTwos (P.N - 1)).2 P.drawBytes P.rand i uni used h.go P.drawWidth (by have := P.drawMin; omega_using [this])
  have hnone : res = none := by
    rw [← h.rest]
    change Spec.RsaKeyGen.loop _ _ _ = _
    rw [hr, ite_eq_right (by omega_using [hshort])]
  have hst : InRegions s.wr (off P.B (8 * kStat)) 8 :=
    h.state.ready.good.scr.st (by have := hdr_lt_slot P.w 8 (show kStat < 32 by decide); have := P.dims.z; omega_arith)
  refine WP.seq (WP.mono (WP.keep [.rax] (Q := fun u =>
      u.mem = s.mem.writeW (off P.B (8 * kStat)) (BitVec.ofNat 64 0)) (by
    xrun [State.ea, hdr, hdrOff, h.state.ready.good.rdi, hst]; rfl) rfl) fun u ⟨hm, ku⟩ => ?_)
  have hf : Frm P.B [(8 * kStat, 8)] s.mem u.mem := by
    rw [hm]
    exact Frm.of_outside (writeW_outside _ P.B _ (d := 8 * kStat) (by decide)) (by simp)
  have k : Keep mmRegs s u := ku.mono (by decide)
  have hready := h.state.ready.of_frm P.dims hf k ((k.gpr (by decide)).trans h.state.ready.good.rdi)
    (by rng_disj) (by rng_disj) (by rng_disj)
  have hused : word u.mem P.B (8 * kUsed) = BitVec.ofNat 64 used := by
    rw [hf.word_eq (by rng_disj) (by decide : 8 * kUsed + 8 ≤ 2 ^ 64)]; exact h.state.used
  have hu := h.state.advance hready hused hf.work k
    (by simp only [List.mem_singleton, forall_eq]; change 240 ≤ P.Z; have := P.z256; omega_using [this]) (by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rng_disj)
  have hz : word u.mem P.B (8 * kStat) = BitVec.ofNat 64 0 := by rw [hm, word_writeW_self]
  have hend : PrimeLoopEnd P mi s₀ res u := by
    refine ⟨used, hu, h.usedBound, fun _ => hz, ?_, ?_, (h.keep.trans k).mono (by decide)⟩
    · intro b rest he; rw [hnone] at he; cases he
    · exact h.frame.trans (hf.work.mono (by simp [drawRoundRanges, sampleRoundRanges]))
  refine WP.mono (statCmp_ok hu.ready.good P.dims.z (v := 0) (by decide) hz) fun t ⟨hzt, hmt, kt⟩ => ?_
  exact ⟨by simp [eval, hzt], hend.of_mem hmt (kt.mono (by decide))⟩

end VG.Proof.Dsa.X86_64.Generation

end

end

/-! # One guarded iteration of DSA's finite primality loop -/

-- Formerly `VerifiedGarbage/Proof/Dsa/X86_64/Generation/LoopRound.lean`, which only this module imported.
section

/-! # Continue or finish the primality loop after one complete draw -/

section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64 VG.Proof.RsaKeyGen.X86_64
open VG.Proof.MillerRabin.X86_64

theorem loopRound_ok (U : VG.Proof.Ffdh.X86_64.ParameterCandidate.Muls) (K : Kernel) {P : PrimeParams} {mi : BitVec 64} {s₀ s : State}
    {res : Option (Bool × List Byte)} {i uni used : Nat}
    (h : PrimeLoopState P mi s₀ res i uni used s) (hroom : used + P.drawBytes ≤ P.rand.length) :
    WP isa (.seq (Impl.Dsa.X86_64.Generation.drawRound U.mm K.run)
      (.block [.mov .rax (.mem (hdr kStat)), .alu .cmp .rax (.imm 4)])) s fun t =>
        (isa.eval .e t = some false ∧ PrimeLoopEnd P mi s₀ res t) ∨
        (isa.eval .e t = some true ∧ ∃ uni', PrimeLoopState P mi s₀ res (i + 1) uni' (used + P.drawBytes) t) := by
  let wt := Spec.RsaKeyGen.witness (P.N - 1) (Spec.Rsa.os2ip ((P.rand.drop used).take P.drawBytes))
  have hr := VG.Proof.RsaKeyGen.mrLoop_step P.N P.checks (Spec.Rsa.splitTwos (P.N - 1)).1
    (Spec.Rsa.splitTwos (P.N - 1)).2 P.drawBytes P.rand i uni used h.go P.drawWidth (by have := P.drawMin; omega)
  have hut : (if wt.2 then 1 else 0) = wt.2.toNat := by cases wt.2 <;> rfl
  change primeRest P i uni used = if used + P.drawBytes ≤ P.rand.length then
    if Proof.MillerRabin.Round.round P.N wt.1 then primeRest P (i + 1) (uni + if wt.2 then 1 else 0) (used + P.drawBytes)
    else some (false, P.rand.drop (used + P.drawBytes)) else none at hr
  rw [ite_eq_left hroom, hut] at hr
  have hres := h.rest.symm.trans hr
  refine WP.seq (WP.mono (drawRound_ok U K h.state hroom h.ki h.kuni h.counter_bound.1 h.counter_bound.2)
    fun u ⟨hu, hstat, hcount, hfu, ku⟩ => ?_)
  change word u.mem P.B (8 * kStat) = BitVec.ofNat 64
    (if Proof.MillerRabin.Round.round P.N wt.1 then (if i + 1 < 17 ∨ uni + wt.2.toNat < P.checks then 4 else 1) else 3) at hstat
  change (Proof.MillerRabin.Round.round P.N wt.1 = true → word u.mem P.B (8 * kI) = BitVec.ofNat 64 (i + 1) ∧
    word u.mem P.B (8 * kUni) = BitVec.ofNat 64 (uni + wt.2.toNat)) at hcount
  refine WP.mono (statCmp_ok hu.ready.good P.dims.z (by split <;> (try split) <;> decide) hstat)
    fun t ⟨hz, hm, kt⟩ => ?_
  have k : Keep mmRegs u t := kt.mono (by decide)
  have ht := hu.of_mem hm k
  have hf : WorkFrame P.B (drawRoundRanges P.w) (primeExtras P) s₀.mem t.mem := by rw [hm]; exact h.frame.trans hfu
  have hk : Keep mmRegs s₀ t := ((h.keep.trans ku).trans k).mono (by decide)
  have hstat' : word t.mem P.B (8 * kStat) = BitVec.ofNat 64
    (if Proof.MillerRabin.Round.round P.N wt.1 then (if i + 1 < 17 ∨ uni + wt.2.toNat < P.checks then 4 else 1) else 3) := by rw [hm]; exact hstat
  by_cases hpass : Proof.MillerRabin.Round.round P.N wt.1 = true
  · rw [ite_eq_left hpass] at hres hstat' hz
    by_cases hgo : i + 1 < 17 ∨ uni + wt.2.toNat < P.checks
    · have hki := (hcount hpass).1
      have hkuni := (hcount hpass).2
      have hbound : P.drawBytes * (i + 1 - 1) ≤ used + P.drawBytes := by
        rw [Nat.add_sub_cancel]
        conv_lhs => rw [show i = (i - 1) + 1 by have := h.i1; omega, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right h.countBound _
      have hb : wt.2.toNat ≤ 1 := by cases wt.2 <;> decide
      refine Or.inr ⟨by simp [eval, hz, hgo], uni + wt.2.toNat, ht,
        by rw [hm]; exact hki, by rw [hm]; exact hkuni, hroom, by omega, hbound,
        by have := h.uniformBound; omega, ?_, hres.symm, hf, hk⟩
      change i + 1 ≤ 16 ∨ uni + wt.2.toNat < P.checks
      omega
    · have hnot : ¬ (i + 1 ≤ Spec.RsaKeyGen.blindedChecks ∨ uni + wt.2.toNat < P.checks) := by
        change ¬ (i + 1 ≤ 16 ∨ uni + wt.2.toNat < P.checks); omega
      have hdone := VG.Proof.RsaKeyGen.mrLoop_done P.N P.checks (Spec.Rsa.splitTwos (P.N - 1)).1
        (Spec.Rsa.splitTwos (P.N - 1)).2 (P.rand.drop (used + P.drawBytes)) (i + 1) (uni + wt.2.toNat) hnot
      change primeRest P (i + 1) (uni + wt.2.toNat) (used + P.drawBytes) = _ at hdone
      refine Or.inl ⟨by simp [eval, hz, hgo], primeLoopEnd_some ht hroom (hres.trans hdone) ?_ hf hk⟩
      simpa [hgo] using hstat'
  · rw [ite_eq_right hpass] at hres hstat' hz
    exact Or.inl ⟨by simp [eval, hz], primeLoopEnd_some ht hroom hres hstat' hf hk⟩

end VG.Proof.Dsa.X86_64.Generation
end

end

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.MillerRabin.X86_64

theorem primeIteration_ok (U : VG.Proof.Ffdh.X86_64.ParameterCandidate.Muls) (K : Kernel) {P : PrimeParams} {mi : BitVec 64} {s₀ s : State}
    {res : Option (Bool × List Byte)} {i uni used : Nat}
    (h : PrimeLoopState P mi s₀ res i uni used s) :
    WP isa (Impl.Dsa.X86_64.Generation.primeIteration
      (Impl.Dsa.X86_64.Generation.drawRound U.mm K.run)) s fun t =>
        (isa.eval .e t = some false ∧ PrimeLoopEnd P mi s₀ res t) ∨
        (isa.eval .e t = some true ∧ ∃ uni', PrimeLoopState P mi s₀ res (i + 1) uni' (used + P.drawBytes) t) := by
  unfold Impl.Dsa.X86_64.Generation.primeIteration
  simp only [seqs]
  refine WP.seq (WP.mono (tapeCheck_ok h.state h.usedBound) fun u ⟨hcf, hm, ku⟩ => ?_)
  have hu := h.of_mem hm (ku.mono (by decide))
  refine WP.seq (WP.ite (decide (P.rand.length < used + P.drawBytes)) (by simp [eval, hcf])
    (fun hshort => ?_) (fun hroom => ?_))
  · exact WP.seq_iff.mp (WP.mono (loopExhausted_ok hu (by simpa only [decide_eq_true_eq] using hshort))
      fun _ ht => Or.inl ht)
  · exact WP.seq_iff.mp (loopRound_ok U K hu (by simpa only [decide_eq_false_iff_not, Nat.not_lt] using hroom))

end VG.Proof.Dsa.X86_64.Generation
