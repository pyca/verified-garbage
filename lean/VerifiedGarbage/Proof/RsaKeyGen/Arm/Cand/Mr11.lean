module

public import VerifiedGarbage.Proof.Bignum.Arm.CallOp
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr6
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr8
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MillerRabin.Arm.Body
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.KS
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr2
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr7
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr9
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Seqs
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint7

/-! # A candidate on ARMv7: after the round (`tail_vp`)

Whether the witness passed is public (`rv_pass`: it is whether Miller–Rabin
did not end there with a composite, `passS`); if it did, the counts are
advanced, and the iteration goes on (`MRS`, `sStat = 4`) or ends with a
probable prime; if not, it ends with a composite (`QS`).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.RsaKeyGen (MrAt mrS wit goS shapeOf itersOf passS)
open VG.Impl.RsaKeyGen.Arm.Key (isOne)

/-- After an iteration that goes on: `sStat = 4`. -/
abbrev MRS (P : CP) (E : State → Prop) (n : Nat) (σ s : State) : Prop :=
  1 ≤ n ∧ n ≤ Nt P + 1 ∧ MrAt (cv P σ) (chP P) (taP P σ) (tmP P σ) P.L (rB P σ) (Nt P + 1 - n) (n - 1) ∧
    St P E (AB2 P) LB2 (fun σ => upd (VI P (Nt P + 1 - n) σ) sStat 4) (sStat :: LSI) σ s ∧ MS P σ s

/-- After an iteration, before its comparison. -/
abbrev GQ (P : CP) (E : State → Prop) (n : Nat) (σ s : State) : Prop :=
  (n = 0 ∧ QS P E σ s) ∨ (0 < n ∧ MRS P E n σ s)

theorem go_iff (a b c : Nat) :
    (decide (a + 1 < 17) || decide (b < c)) = decide (a + 1 ≤ Spec.RsaKeyGen.blindedChecks ∨ b < c) := by
  by_cases h1 : a + 1 < 17 <;> by_cases h2 : b < c <;> simp [h1, h2, Spec.RsaKeyGen.blindedChecks] <;> omega_arith

section
variable {P : CP} {E : State → Prop}

/-- Whether the witness passes, from the branches. -/
theorem rv_pass {σ : State} (pre : In P σ) (hm : EM P σ) {k n : Nat}
    (h : MrAt (cv P σ) (chP P) (taP P σ) (tmP P σ) P.L (rB P σ) k n) (hav : P.L * (k + 1) + P.L ≤ P.rl) :
    Proof.MillerRabin.Round.round (cv P σ) (wf P σ k).1 = passS P.L P.rl P.sch.mr (P.L * (k + 1)) := by
  obtain ⟨hs, hwb, -, -⟩ := mr_facts pre hm
  have hL := pre.k1
  have := VG.Proof.RsaKeyGen.mr_pass (c := cv P σ) (ch := chP P) (a := taP P σ) (m := tmP P σ) (r := rB P σ)
    (i := (mrS (cv P σ) P.L (rB P σ) k).1) (uni := (mrS (cv P σ) P.L (rB P σ) k).2) (used := P.L * (k + 1))
    h.go hwb (by omega_arith) (by rw [rB_length]; exact hav)
  rw [rB_length, ← h.loop] at this
  rw [hs]
  exact this.symm

/-- The values of the header words in an iteration. -/
theorem vF_vals (σ : State) (k : Nat) :
    upd (VF P k σ) sF (rv P σ k) sI = (mrS (cv P σ) P.L (rB P σ) k).1 ∧
    upd (VF P k σ) sF (rv P σ k) sUni = (mrS (cv P σ) P.L (rB P σ) k).2 ∧
    upd (VF P k σ) sF (rv P σ k) sU = b2n (wf P σ k).2 ∧
    upd (VF P k σ) sF (rv P σ k) sChk = checksW P.w ∧
    upd (VF P k σ) sF (rv P σ k) sUsed = P.L * (k + 1) + P.L ∧
    upd (VF P k σ) sF (rv P σ k) sF = rv P σ k := by
  simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]

/-- The iteration's end, after the round. -/
theorem tail_vp {n : Nat} (hE : ∀ σ, E σ → In P σ ∧ EM P σ) (hn : n ≤ Nt P) :
    VP (fun σ s => St P (EK P E (Nt P - n) n) (AF P (Nt P - n)) LF
        (fun σ => upd (VF P (Nt P - n) σ) sF (rv P σ (Nt P - n))) (sF :: LSF) σ s ∧ MS P σ s)
      (seqs [.block (isOne sF), .ite .eq (.block onPass) (.block (setS sStat 3))]) (GQ P E n) := by
  have hk1 : Nt P + 1 - n = Nt P - n + 1 := by omega_arith
  simp only [seqs]
  refine VP.seq (St.pisOneM isOneF_taint (by simp) fun σ _ => by
    simp only [upd_self]; exact VG.Proof.Rsa.b2n_le _) ?_
  refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) ?_ ?_
  · obtain ⟨e₁, mr₁, av₁⟩ := h₁.1.1.1
    obtain ⟨e₂, mr₂, av₂⟩ := h₂.1.1.1
    rw [isa_eq, isa_eq, h₁.2, h₂.2]
    simp only [upd_self, rv]
    rw [rv_pass (hE σ₁ e₁).1 (hE σ₁ e₁).2 mr₁ av₁, rv_pass (hE σ₂ e₂).1 (hE σ₂ e₂).2 mr₂ av₂]
  · refine VP.ofImp (p := passS P.L P.rl P.sch.mr (P.L * (Nt P - n + 1)) = true) (fun σ s h => ?_) fun hp => ?_
    · obtain ⟨e, mr, av⟩ := h.1.1.1.1
      have z := h.1.2
      rw [isa_eq, z] at h
      have h1 := h.2
      simp only [upd_self, rv, Option.some.injEq, decide_eq_true_eq] at h1
      rw [← rv_pass (hE σ e).1 (hE σ e).2 mr av]
      revert h1; unfold b2n; split <;> simp_all
    refine (St.ponPass (by simp) (by simp) (by simp) (by simp) fun σ ek => ?_).mono (fun σ s h => h.1.1)
      fun σ s ⟨⟨⟨e, mr, av⟩, h, hw⟩, m⟩ => ?_
    · obtain ⟨e, mr, -⟩ := ek
      obtain ⟨vI, vUni, vU, vChk, -, -⟩ := vF_vals (P := P) σ (Nt P - n)
      rw [vI, vUni, vU, vChk, mrS_fst]
      have := mrS_snd_le (cv P σ) P.L (rB P σ) (Nt P - n)
      have := VG.Proof.RsaKeyGen.checksW_le P.w
      have := VG.Proof.Rsa.b2n_le (wf P σ (Nt P - n)).2
      have := mr.used
      have := (hE σ e).1.k1
      have := (hE σ e).1.rlt
      rw [rB_length] at *
      refine ⟨?_, ?_, by omega_arith, by omega_arith⟩
      · have : Nt P - n + 1 ≤ P.rl / 32 := by
          rw [Nat.le_div_iff_mul_le (by decide)]
          exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega_arith)) (by rw [Nat.mul_comm]; omega_arith)
        omega_arith
      · have : Nt P - n + 1 ≤ P.rl / 32 := by
          rw [Nat.le_div_iff_mul_le (by decide)]
          exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega_arith)) (by rw [Nat.mul_comm]; omega_arith)
        omega_arith
    · obtain ⟨pre, hm⟩ := hE σ e
      obtain ⟨-, hwb, -, hch⟩ := mr_facts pre hm
      have hpass : Spec.RsaKeyGen.mrIteration (cv P σ) (taP P σ) (tmP P σ) (wit (cv P σ) P.L (rB P σ)
          (P.L * (Nt P - n + 1))).1 = true := by
        have := rv_pass pre hm mr av
        rw [hp] at this
        exact this
      obtain ⟨vI, vUni, vU, vChk, vUsed, -⟩ := vF_vals (P := P) σ (Nt P - n)
      have hgo : ((decide ((mrS (cv P σ) P.L (rB P σ) (Nt P - n)).1 + 1 < 17) ||
          decide ((mrS (cv P σ) P.L (rB P σ) (Nt P - n)).2 + b2n (wf P σ (Nt P - n)).2 < checksW P.w)) = true) ↔
          goS (chP P) (mrS (cv P σ) P.L (rB P σ) (Nt P - n + 1)) := by
        rw [go_iff, ← hch, decide_eq_true_eq]
        exact Iff.rfl
      have hAF : ∀ j ∈ LB2, j ∈ LF ∧ AF P (Nt P - n) σ j = AB2 P σ j := fun j hj =>
        ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj),
          by simp only [AF, AW]; rw [upd_ne _ _ (by revert hj; revert j; decide),
          upd_ne _ _ (by revert hj; revert j; decide)]⟩
      by_cases hg : goS (chP P) (mrS (cv P σ) P.L (rB P σ) (Nt P - n + 1))
      · obtain ⟨hn0, mr'⟩ := VG.Proof.RsaKeyGen.mrAt_next mr hwb (by have := pre.k1; omega_arith) (by rw [rB_length]; exact av) hpass hg
        refine .inr ⟨hn0, by omega_arith, by omega_arith, by rw [hk1, show n - 1 = n - 1 from rfl]; exact
          (show Nt P - n + 1 = Nt P + 1 - n by omega_arith) ▸ mr', ?_, m⟩
        rw [hk1]
        refine ⟨e, h.mono hAF fun d hd => ⟨by revert hd; revert d; decide, ?_⟩, hw⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          split
          · rfl
          · exact absurd (hgo.mpr hg) ‹_›
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          rfl
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          rfl
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          simp only [Nat.mul_succ]
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
      · obtain ⟨hn0, hres⟩ := VG.Proof.RsaKeyGen.mrAt_done mr hwb (by have := pre.k1; omega_arith) (by rw [rB_length]; exact av) hpass hg
        have hres' : resP P σ = some (true, (rB P σ).drop (P.L * (Nt P - n + 1) + P.L)) := hres
        refine .inl ⟨hn0, e, h.mono hAF fun d hd => ⟨by revert hd; revert d; decide, ?_⟩, hw⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW, VI]
          split
          · exact absurd (hgo.mp ‹_›) hg
          · unfold statQ; rw [hres']
        · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW]
          unfold usedQ; rw [hres']
          dsimp only
          rw [List.length_drop, rB_length]
          omega_arith
  · refine VP.ofImp (p := passS P.L P.rl P.sch.mr (P.L * (Nt P - n + 1)) = false) (fun σ s h => ?_) fun hp => ?_
    · obtain ⟨e, mr, av⟩ := h.1.1.1.1
      have z := h.1.2
      rw [isa_eq, z] at h
      have h1 := h.2
      simp only [upd_self, rv, Option.some.injEq, decide_eq_false_iff_not] at h1
      rw [← rv_pass (hE σ e).1 (hE σ e).2 mr av]
      revert h1; unfold b2n; split <;> simp_all
    refine (St.psetSM stat3_taint (by decide) (by decide) (by decide)).mono (fun σ s h => h.1.1)
      fun σ s ⟨⟨⟨e, mr, av⟩, h, hw⟩, m⟩ => ?_
    obtain ⟨pre, hm⟩ := hE σ e
    obtain ⟨-, hwb, -, -⟩ := mr_facts pre hm
    have hfail : Spec.RsaKeyGen.mrIteration (cv P σ) (taP P σ) (tmP P σ) (wit (cv P σ) P.L (rB P σ)
        (P.L * (Nt P - n + 1))).1 = false := by
      have := rv_pass pre hm mr av
      rw [hp] at this
      exact this
    obtain ⟨-, -, -, -, vUsed, -⟩ := vF_vals (P := P) σ (Nt P - n)
    obtain ⟨hn0, hres⟩ := VG.Proof.RsaKeyGen.mrAt_fail mr hwb (by have := pre.k1; omega_arith) (by rw [rB_length]; exact av) hfail
    have hres' : resP P σ = some (false, (rB P σ).drop (P.L * (Nt P - n + 1) + P.L)) := hres
    have hAF : ∀ j ∈ LB2, j ∈ LF ∧ AF P (Nt P - n) σ j = AB2 P σ j := fun j hj =>
      ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj),
        by simp only [AF, AW]; rw [upd_ne _ _ (by revert hj; revert j; decide),
          upd_ne _ _ (by revert hj; revert j; decide)]⟩
    refine .inl ⟨hn0, e, h.mono hAF fun d hd => ⟨by revert hd; revert d; decide, ?_⟩, hw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp (config := {decide := true}) only [upd, ↓reduceIte]
      unfold statQ; rw [hres']
    · simp (config := {decide := true}) only [upd, ↓reduceIte, VF, VW]
      unfold usedQ; rw [hres']
      dsimp only
      rw [List.length_drop, rB_length]
      omega_arith

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

/-! # A candidate on ARMv7: Miller–Rabin (`millerRabin_vp`)

An iteration (`body_vp`): Z iff it goes on, which the branches decide; and
the loop of iterations from `mrInit`, to the stage `QS`.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.RsaKeyGen (MrAt mrS wit goS shapeOf itersOf passS)
open VG.Proof.MillerRabin.Arm (RoundImpl)

section
variable {P : CP} {E : State → Prop}

/-- The comparison ending an iteration: Z iff it goes on. -/
theorem cmp4_vp {n : Nat} : VP (GQ P E n) (.block [.ldr .r1 .r8 sStat, .cmp .r1 (.imm 4)])
    (fun σ s => isa.eval .eq s = some (decide (0 < n)) ∧ (n = 0 → QS P E σ s) ∧ (0 < n → MRI P E n σ s)) :=
  VP.kv cmp4_taint (fun _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩; exacts [h.2.2, h.2.2.2.1.2.2]) fun σ s h => by
    rcases h with ⟨h0, e, k, hw⟩ | ⟨hp, h1, h2, mr, ⟨e, k, hw⟩, m⟩
    · refine k.ldr hw (d := sStat) (by simp) (r := .r1) (by decide) fun s1 k1 hw1 u1 => ?_
      refine wp_cmp (op2_imm (by decide)) fun t f z => WP.block_nil ⟨?_, fun _ => ⟨e, k1.of_rest (f.rest []) f.mem,
        hw1.of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩, fun h => absurd h (by omega_using [h0])⟩
      rw [isa_eq, z, u1.gpr, h0]
      simp only [upd_self]
      unfold statQ
      split <;> decide
    · refine k.ldr hw (d := sStat) (by simp) (r := .r1) (by decide) fun s1 k1 hw1 u1 => ?_
      refine wp_cmp (op2_imm (by decide)) fun t f z => WP.block_nil ⟨?_, fun h => absurd h (by omega_using [hp]),
        fun _ => ⟨h1, h2, mr, ⟨e, (k1.of_rest (f.rest []) f.mem).mono (fun j hj => ⟨hj, rfl⟩)
          (fun d hd => ⟨List.mem_cons_of_mem _ hd, upd_ne _ _ (by revert hd; revert d; decide)⟩),
          hw1.of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩,
          (m.of_rest (u1.rest (ws := [.r1]) (by simp)) u1.mem).of_rest (f.rest []) f.mem⟩⟩
      rw [isa_eq, z, u1.gpr]
      simp only [upd_self, decide_eq_true hp]
      rfl

/-- An iteration of Miller–Rabin, `n + 1` of them left. -/
theorem body_vp (v : RoundImpl) (M : CallOp) (hE : ∀ σ, E σ → In P σ ∧ EM P σ) (n : Nat) :
    VP (MRI P E (n + 1)) (mrBody v.name v.code M.op)
      (fun σ s => isa.eval .eq s = some (decide (0 < n)) ∧ (n = 0 → QS P E σ s) ∧ (0 < n → MRI P E n σ s)) := by
  refine VP.ofImp (p := n ≤ Nt P) (fun σ s h => by have := h.2.1; omega_using [this]) fun hn => ?_
  have hk : Nt P + 1 - (n + 1) = Nt P - n := by omega_using []
  simp only [mrBody, seqs]
  refine (VP.seq (avFlag_vp (E := fun σ => E σ ∧ MrAt (cv P σ) (chP P) (taP P σ) (tmP P σ) P.L (rB P σ) (Nt P - n) n)
    (k := Nt P - n) (fun σ e => by have := e.2.used; rwa [rB_length] at this))
    (VP.seq (VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by rw [isa_eq, isa_eq, h₁.2, h₂.2]) ?_ ?_) cmp4_vp)).mono
    (fun σ s ⟨_, _, mr, st, m⟩ => by
      rw [hk, Nat.add_sub_cancel] at mr
      rw [hk] at st
      exact ⟨⟨⟨st.1, mr⟩, st.2.1, st.2.2⟩, m⟩) (fun _ _ h => h)
  · refine VP.ofImp (p := ¬ P.L * (Nt P - n + 1) + P.L ≤ P.rl) (fun σ s h => by
      have := h.2; rw [isa_eq, h.1.2] at this; simpa using this) fun hna => ?_
    refine (St.psetSM stat0_taint (by decide) (by decide) (by decide)).mono (fun σ s h => h.1.1)
      fun σ s ⟨⟨⟨e, mr⟩, h, hw⟩, m⟩ => ?_
    obtain ⟨pre, hm⟩ := hE σ e
    obtain ⟨-, hwb, -, -⟩ := mr_facts pre hm
    obtain ⟨hn0, hres⟩ := VG.Proof.RsaKeyGen.mrAt_short mr hwb (by have := pre.k1; omega_using [this])
      (by rw [rB_length]; exact hna)
    have hres' : resP P σ = none := hres
    refine .inl ⟨hn0, e, h.mono (fun j hj => ⟨hj, rfl⟩) fun d hd => ⟨by revert hd; revert d; decide, ?_⟩, hw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp (config := {decide := true}) only [upd, ↓reduceIte]
      unfold statQ; rw [hres']
    · simp (config := {decide := true}) only [upd, ↓reduceIte, VI]
      unfold usedQ; rw [hres', hn0, Nat.sub_zero]
  · refine VP.ofImp (p := P.L * (Nt P - n + 1) + P.L ≤ P.rl) (fun σ s h => by
      have := h.2; rw [isa_eq, h.1.2] at this; simpa using this) fun hav => ?_
    rw [List.append_assoc, List.append_assoc]
    exact (VP.seqs_app (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (witnessLoad_vp (E := EK P E (Nt P - n) n) (k := Nt P - n) fun σ e => ⟨(hE σ e.1).1, e.2.2⟩)
      (VP.seqs_app (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) witnessFix_vp
        (VP.seqs_app (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (mrCall_vp v M) (tail_vp hE hn)))).mono
      (fun σ s ⟨⟨⟨⟨⟨e, mr⟩, h, hw⟩, m⟩, _⟩, _⟩ => ⟨⟨⟨e, mr, hav⟩, h, hw⟩, m⟩) (fun _ _ h => h)

/-- Miller–Rabin on the candidate, from its Montgomery forms of 1 and −1. -/
theorem millerRabin_vp (v : RoundImpl) (M : CallOp) (hE : ∀ σ, E σ → In P σ ∧ EM P σ) :
    VP (SM P E) (millerRabin v.name v.code M.op) (QS P E) :=
  (mrInit_vp hE).seq (VP.loop (I := MRI P E) (body_vp v M hE) (Nt P))

end

end VG.Proof.RsaKeyGen.Arm.Cand
