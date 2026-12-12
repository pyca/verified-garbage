module

public import VerifiedGarbage.Proof.Bignum.Arm.CallOp
public import VerifiedGarbage.Proof.Bignum.Arm.DoubleBackend
public import VerifiedGarbage.Proof.MillerRabin.Arm.Backend
public import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Fin2
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Loads
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr8
import VerifiedGarbage.Proof.Bignum.Arm.MontMath
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MillerRabin.Arm.Body
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Instr
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont5
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mont7
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Mr11
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Seqs
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint1

/-! # A candidate on ARMv7: Miller–Rabin's result (`mrPart_vp`)

The status after Miller–Rabin is public (`statQ_eq`: it is `statS` of the
branches), and its result: status 0 if `rand` was too short, 1 and the
candidate for a probable prime, 3 for a composite (`outM`, `usedM`).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)
open VG.Proof.MillerRabin.Arm (RoundImpl)

/-- The status from the shape of Miller–Rabin's result. -/
def statS : Option (Bool × Nat) → Nat
  | none => 0
  | some (true, _) => 1
  | some (false, _) => 3

/-- `out` and `used` after Miller–Rabin. -/
def outM (P : CP) (σ : State) : List Byte :=
  if statQ P σ = 1 then Spec.Rsa.i2osp (cv P σ) P.L else List.replicate P.L 0
def usedM (P : CP) (σ : State) : Nat := if statQ P σ = 0 then 0 else usedQ P σ

theorem statS_vals (x : Option (Bool × Nat)) : statS x = 0 ∨ statS x = 1 ∨ statS x = 3 := by
  rcases x with _ | ⟨_ | _, _⟩ <;> simp [statS]

section
variable {P : CP} {E : State → Prop}

theorem statQ_eq {σ : State} (pre : In P σ) (hm : EM P σ) : statQ P σ = statS P.sch.mr := by
  rw [(mr_facts pre hm).1]
  unfold statQ
  rcases resP P σ with _ | ⟨_ | _, _⟩ <;> rfl

/-- The comparison of `sStat` with `c`. -/
theorem statCmp_vp {c : BitVec 32} {k : Nat} (cert : Cert (.block [.ldr .r1 .r8 sStat, .cmp .r1 (.imm c)]))
    (hc : encodable c = true) (hz : ∀ v ∈ [0, 1, 3], (BitVec.ofNat 32 v - c == 0) = decide (v = k)) :
    VP (QS P E) (.block [.ldr .r1 .r8 sStat, .cmp .r1 (.imm c)])
      (fun σ s => QS P E σ s ∧ s.z = decide (statQ P σ = k)) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    refine h.ldr hw (d := sStat) (by simp) (r := .r1) (by decide) fun s1 h1 hw1 u1 => ?_
    refine wp_cmp (op2_imm hc) fun t f z => WP.block_nil ⟨⟨e, h1.of_rest (f.rest []) f.mem,
      hw1.of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩, ?_⟩
    rw [z, u1.gpr]
    simp only [upd_self]
    exact hz _ (by unfold statQ; split <;> simp)

theorem stat_of {σ s : State} {k : Nat} (pre : In P σ) (hm : EM P σ) (z : s.z = decide (statQ P σ = k))
    {b : Bool} (t : isa.eval .eq s = some b) : decide (statS P.sch.mr = k) = b := by
  rw [isa_eq, z, statQ_eq pre hm] at t
  simpa using t

/-- Miller–Rabin's result. -/
theorem mrResult_vp (hE : ∀ σ, E σ → In P σ ∧ EM P σ) :
    VP (QS P E) mrResult (RF P E (statQ P) (outM P) (usedM P)) := by
  simp only [mrResult]
  refine VP.seq (statCmp_vp (k := 0) stat0_cmp_taint (by decide) (by decide)) ?_
  refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) ?_ ?_
  · rw [isa_eq, isa_eq, h₁.2, h₂.2, statQ_eq (hE σ₁ h₁.1.1).1 (hE σ₁ h₁.1.1).2,
      statQ_eq (hE σ₂ h₂.1.1).1 (hE σ₂ h₂.1.1).2]
  · refine VP.ofImp (p := statS P.sch.mr = 0) (fun σ s h => by
      have := stat_of (hE σ h.1.1.1).1 (hE σ h.1.1.1).2 h.1.2 h.2; simpa using this) fun hs => ?_
    refine finNone_vp.mono (fun σ s h => ⟨h.1.1.1, h.1.1.2.1.bk⟩) fun σ s ⟨e, b, r0, o, u⟩ => ?_
    have hq : statQ P σ = 0 := by rw [statQ_eq (hE σ e).1 (hE σ e).2, hs]
    refine ⟨e, b, by rw [r0, hq], by rw [o, outM, hq]; rfl, by rw [u, usedM, hq]; rfl⟩
  · refine VP.ofImp (p := statS P.sch.mr ≠ 0) (fun σ s h => by
      have := stat_of (hE σ h.1.1.1).1 (hE σ h.1.1.1).2 h.1.2 h.2; simpa using this) fun hs0 => ?_
    refine VP.seq ((statCmp_vp (k := 1) stat1_cmp_taint (by decide) (by decide)).mono (fun σ s h => h.1.1)
      fun _ _ h => h) ?_
    refine VP.ite (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) ?_ ?_
    · rw [isa_eq, isa_eq, h₁.2, h₂.2, statQ_eq (hE σ₁ h₁.1.1).1 (hE σ₁ h₁.1.1).2,
        statQ_eq (hE σ₂ h₂.1.1).1 (hE σ₂ h₂.1.1).2]
    · refine VP.ofImp (p := statS P.sch.mr = 1) (fun σ s h => by
        have := stat_of (hE σ h.1.1.1).1 (hE σ h.1.1.1).2 h.1.2 h.2; simpa using this) fun hs => ?_
      refine (finPrime_vp (by decide) (by simp) fun σ e => ?_).mono (fun σ s h => h.1.1)
        fun σ s ⟨e, b, r0, o, u⟩ => ?_
      · have pre := (hE σ e).1
        have := cv_lt pre
        have := pre.L_eq
        simp (config := {decide := true}) only [AB2, AX, A3, A0, upd, ↓reduceIte]
        rwa [show 8 * P.L = 64 * P.w by omega_using [this]]
      · have hq : statQ P σ = 1 := by rw [statQ_eq (hE σ e).1 (hE σ e).2, hs]
        refine ⟨e, b, by rw [r0, hq], ?_, ?_⟩
        · rw [o, outM, hq]
          simp (config := {decide := true}) only [AB2, AX, A3, A0, upd, ↓reduceIte]
        · rw [u, usedM, hq]
          simp (config := {decide := true}) only [upd, ↓reduceIte]
    · refine VP.ofImp (p := statS P.sch.mr ≠ 1) (fun σ s h => by
        have := stat_of (hE σ h.1.1.1).1 (hE σ h.1.1.1).2 h.1.2 h.2; simpa using this) fun hs1 => ?_
      have hs : statS P.sch.mr = 3 := by
        rcases statS_vals P.sch.mr with h | h | h
        · exact absurd h hs0
        · exact absurd h hs1
        · exact h
      refine (finUsed_vp finTail3_taint (by decide) (by decide) (by simp)).mono (fun σ s h => h.1.1)
        fun σ s ⟨e, b, r0, o, u⟩ => ?_
      have hq : statQ P σ = 3 := by rw [statQ_eq (hE σ e).1 (hE σ e).2, hs]
      refine ⟨e, b, by rw [r0, hq], by rw [o, outM, hq]; rfl, ?_⟩
      rw [u, usedM, hq]
      simp (config := {decide := true}) only [upd, ↓reduceIte]

/-- Once the candidate passed trial division and `gcd(c − 1, e) = 1`. -/
theorem mrPart_vp (v : RoundImpl) (M : CallOp) (D : CallDbl) (hE : ∀ σ, E σ → In P σ ∧ EM P σ) :
    VP (S3 P E) (mrPart v.name v.code M.op D.dbl) (RF P E (statQ P) (outM P) (usedM P)) :=
  VP.seqs_app (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (expSetup_vp fun σ e => (hE σ e).1)
    ((montA_vp M D).seq ((montB_vp M).seq ((millerRabin_vp v M hE).seq (mrResult_vp hE))))

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

/-! ### `RsaKeyGen.Arm.Cand.Fin4`, which the modules that import this one used -/

section

/-! # A candidate on ARMv7: the contract's result by branch

The status, `out` and `used` of the result (`stR`, `outR`, `usedR`) for
each branch the candidate takes, which the branches `P.sch` give
(`sched_close`, …).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Impl.RsaKeyGen.Arm.Candidate
open VG.Proof.RsaKeyGen (ite_t ite_f afterDraw)

/-- The status, `out` and `used` of the result. -/
def stR (P : CP) (σ : State) : Nat := Spec.RsaKeyGen.candidateStatus (res P σ)
def outR (P : CP) (σ : State) : List Byte :=
  match res P σ with
  | some (.prime c, _) => Spec.Rsa.i2osp c P.L
  | _ => List.replicate P.L 0
def usedR (P : CP) (σ : State) : Nat :=
  match res P σ with
  | some (_, rest) => P.rl - rest.length
  | none => 0

section
variable {P : CP} {σ : State}

theorem res_eq (pre : In P σ) (hL : P.L ≤ P.rl) :
    res P σ = afterDraw (8 * P.L) P.e (Spec.RsaKeyGen.otherPrime (pB P σ)) (cv P σ) ((rB P σ).drop P.L) := by
  have := VG.Proof.RsaKeyGen.candidateStep_eq P.L P.e (Spec.RsaKeyGen.otherPrime (pB P σ)) (rB P σ)
    (by have := pre.k1; omega_using [this])
  rw [rB_length, ite_t hL, ← xB_seg hL] at this
  exact this

theorem res_none (pre : In P σ) (hl : P.rl < P.L) : res P σ = none := by
  have := VG.Proof.RsaKeyGen.candidateStep_eq P.L P.e (Spec.RsaKeyGen.otherPrime (pB P σ)) (rB P σ)
    (by have := pre.k1; omega_using [hl])
  rw [rB_length, ite_f (by omega_using [hl])] at this
  exact this

theorem res_close (pre : In P σ) (hL : P.L ≤ P.rl) (h : clv P σ = true) :
    res P σ = some (.close, (rB P σ).drop P.L) := by
  have h' : Spec.RsaKeyGen.tooClose (8 * P.L) (Spec.RsaKeyGen.otherPrime (pB P σ)) (cv P σ) = true := h
  rw [res_eq pre hL]
  unfold afterDraw
  rw [ite_t h']

theorem res_rej (pre : In P σ) (hL : P.L ≤ P.rl) (hcl : clv P σ = false)
    (h : (!compv P σ && gv P σ) = false) : res P σ = some (.rejected, (rB P σ).drop P.L) := by
  have h1 : Spec.RsaKeyGen.tooClose (8 * P.L) (Spec.RsaKeyGen.otherPrime (pB P σ)) (cv P σ) = false := hcl
  have h2 : (!Spec.RsaKeyGen.obviouslyComposite (8 * P.L) (cv P σ) && Nat.gcd (cv P σ - 1) P.e == 1) = false := h
  rw [res_eq pre hL]
  unfold afterDraw
  rw [ite_f (by rw [h1]; decide), ite_f (by rw [h2]; decide)]

theorem res_mr (pre : In P σ) (hm : EM P σ) :
    stR P σ = statQ P σ ∧ outR P σ = outM P σ ∧ usedR P σ = usedM P σ := by
  obtain ⟨hL, hcl, hco, hg⟩ := hm
  have h1 : Spec.RsaKeyGen.tooClose (8 * P.L) (Spec.RsaKeyGen.otherPrime (pB P σ)) (cv P σ) = false := hcl
  have h2 : (!Spec.RsaKeyGen.obviouslyComposite (8 * P.L) (cv P σ) && Nat.gcd (cv P σ - 1) P.e == 1) = true := by
    have a : Spec.RsaKeyGen.obviouslyComposite (8 * P.L) (cv P σ) = false := hco
    have b : (Nat.gcd (cv P σ - 1) P.e == 1) = true := hg
    rw [a, b]; rfl
  have e : res P σ = (resP P σ).map fun pr => (if pr.1 then .prime (cv P σ) else .rejected, pr.2) := by
    rw [res_eq pre hL]
    unfold afterDraw
    rw [ite_f (by rw [h1]; decide), ite_t h2]
    rfl
  unfold stR outR usedR outM usedM
  rw [e]
  unfold statQ usedQ
  rcases resP P σ with _ | ⟨_ | _, rest⟩ <;> simp [Spec.RsaKeyGen.candidateStatus]

theorem sched_eq (pre : In P σ) (hL : P.L ≤ P.rl) :
    P.sch = if clv P σ then ⟨true, false, false, none⟩ else if compv P σ then ⟨false, true, false, none⟩
      else if !gv P σ then ⟨false, false, true, none⟩
      else ⟨false, false, false, (resP P σ).map fun x => (x.1, x.2.length)⟩ := by
  rw [← pre.sch hL]
  unfold VG.Proof.RsaKeyGen.schedOf
  rw [take_rB hL]
  rfl

theorem sched_close (pre : In P σ) (hL : P.L ≤ P.rl) : P.sch.close = clv P σ := by
  rw [sched_eq pre hL]
  cases clv P σ <;> cases compv P σ <;> cases gv P σ <;> rfl

theorem sched_comp (pre : In P σ) (hL : P.L ≤ P.rl) (hcl : clv P σ = false) : P.sch.comp = compv P σ := by
  rw [sched_eq pre hL, hcl]
  cases compv P σ <;> cases gv P σ <;> rfl

theorem sched_gbad (pre : In P σ) (hL : P.L ≤ P.rl) (hcl : clv P σ = false) (hco : compv P σ = false) :
    P.sch.gbad = !gv P σ := by
  rw [sched_eq pre hL, hcl, hco]
  cases gv P σ <;> rfl

end

end VG.Proof.RsaKeyGen.Arm.Cand

end

end

/-! # A candidate on ARMv7: whether `rand` holds a candidate

`lenCheck_vp`: Z iff `rand_len < out_len`.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Cand
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)

section
variable {P : CP}

theorem lenCheck_vp {E : State → Prop} :
    VP (fun σ s => E σ ∧ Bk P σ s) (.block lenCheck)
      (fun σ s => (E σ ∧ Bk P σ s) ∧ s.z = decide (P.rl < P.L)) := by
  rw [lenCheck_eq]
  refine VP.block_append (G := fun σ s => (E σ ∧ Bk P σ s) ∧ s.gpr .r1 = BitVec.ofNat 32 P.rl ∧
    s.gpr .r2 = BitVec.ofNat 32 P.L) ?_ ?_
  · show VP _ (.block ([(Reg.r1, aoRl), (Reg.r2, foL)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨e, h⟩ => ?_
    · rw [h₁.2.sp, h₁.2.pre.sp, h₂.2.sp, h₂.2.pre.sp]
    · refine h.ldrSp (o := aoRl) (by decide) fun s1 u1 => ?_
      refine (h.of_upd u1).ldrSp (o := foL) (by decide) fun t u2 => WP.block_nil ?_
      exact ⟨⟨e, (h.of_upd u1).of_upd u2⟩, by rw [u2.other _ (by decide), u1.gpr, h.pre.aRl],
        by rw [u2.gpr, h.pre.wL]⟩
  · refine VP.taint [.r1, .r2] carryTail_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h⟩, r1, r2⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · rw [h₁.2.1, h₂.2.1]
      · rw [h₁.2.2, h₂.2.2]
    have pre := h.pre
    have hr : P.rl < 2 ^ 32 := pre.rlt
    have hl : P.L < 2 ^ 32 := by have := pre.k2; omega_using [this]
    refine carry_ok fun s1 r1' m1 v1 => wp_cmp (op2_imm (by decide)) fun t f z => WP.block_nil
      ⟨⟨e, (h.of_rest r1' m1).of_rest (f.rest []) f.mem⟩, ?_⟩
    rw [z, v1, r1, r2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hl]
    by_cases hc : P.L ≤ P.rl
    · simp [hc]
    · simp [hc]; omega_using [hc]

end

end VG.Proof.RsaKeyGen.Arm.Cand
