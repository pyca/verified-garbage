module

public import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.St
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Stage
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Taint0
public import VerifiedGarbage.Proof.MillerRabin.Contract
public import VerifiedGarbage.Proof.Rsa.BoolNat
public import VerifiedGarbage.Proof.Rsa.Iterate
public import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Bignum.Arm.MontMath
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Bignum.OddDivision
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Instr
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Seqs
import VerifiedGarbage.Proof.Dsa.Arm.Prime.TaintD
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Vals
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Mont.Words
import VerifiedGarbage.Proof.Rsa.Arm.KeyWs
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.KS
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St
import VerifiedGarbage.TCB.Arm.Isa
meta import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
meta import VerifiedGarbage.Proof.Dsa.Arm.Prime.Taint0
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-! # A candidate on ARMv7: the taint analysis of the round's exponent -/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate
open VG.Impl.RsaKeyGen.Arm.Key (notS)

theorem copyHm_taint : Cert (copy aHm aCm1) := ⟨_, by taint_decide⟩
theorem tc0_taint : Cert (.block (setS sTc 0)) := ⟨_, by taint_decide⟩
theorem cnt8Tail_taint : Cert (.block [.mov .r1 (.shifted .r1 .lsl 3), .str .r1 .r8 sCnt]) := ⟨_, by taint_decide⟩
theorem copyH1_taint : Cert (copy aH1 aHm) := ⟨_, by taint_decide⟩
theorem copyH2_taint : Cert (copy aH2 aHm) := ⟨_, by taint_decide⟩
theorem mov11_taint : Cert (.block [.mov .r11 (.imm 0)]) := ⟨_, by taint_decide⟩
theorem halfH2_taint : Cert (half aH2) := ⟨_, by taint_decide⟩
theorem bitHm_taint : Cert (.block (bitOf sBit aHm)) := ⟨_, by taint_decide⟩
theorem notAdd_taint : Cert (.block (notS sBit sBit ++ ([.ldr .r2 .r8 sTc, .dp .add .r2 .r2 (.reg .r1),
    .str .r2 .r8 sTc] : List Instr))) := ⟨_, by taint_decide⟩
theorem selHm_taint : Cert (sel aHm aH1 aH2 sBit) := ⟨_, by taint_decide⟩
theorem cntNext_taint : Cert (.block cntNext) := ⟨_, by taint_decide⟩
theorem sigPow_taint : Cert (.block (sigMasks ++ powWord)) := ⟨_, by taint_decide⟩
theorem copyEx_taint : Cert (copy aEx aC) := ⟨_, by taint_decide⟩
theorem halfEx_taint : Cert (half aEx) := ⟨_, by taint_decide⟩
theorem copyH1Ex_taint : Cert (copy aH1 aEx) := ⟨_, by taint_decide⟩
theorem copyH2Ex_taint : Cert (copy aH2 aEx) := ⟨_, by taint_decide⟩
theorem selS1_taint : Cert (sel aEx aH1 aH2 sS1) := ⟨_, by taint_decide⟩
theorem selS2_taint : Cert (sel aEx aH1 aH2 sS2) := ⟨_, by taint_decide⟩
theorem selS3_taint : Cert (sel aEx aH1 aH2 sS3) := ⟨_, by taint_decide⟩
theorem copyE27_taint : Cert (copy (mBase + 27) aEx) := ⟨_, by taint_decide⟩
theorem expTop_taint : Cert (.block expTop) := ⟨_, by taint_decide⟩

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: the exponent of 2 in `c − 1` (`halving_vp`)

`HS P E k`: after `k` halvings of `c − 1`, the array `aHm` holds the first
of `iterN halveStep k (c − 1, 0)`, the header word `sTc` its second and `sCnt`
the halvings left, `8 out_len − k`. After `8 out_len` of them, `sTc` is the
exponent of 2 in `c − 1` (`hv_done`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n halveStep iterN iterN_succ')
open VG.Impl.RsaKeyGen.Arm.Key (notS)

/-- `(m, t)` after `k` halvings of `c − 1`. -/
def hv (P : CP) (σ : State) (k : Nat) : Nat × Nat := iterN halveStep k (cv P σ - 1, 0)

def AH (P : CP) (k : Nat) (σ : State) : Nat → Nat := upd (A3 P σ) aHm (hv P σ k).1
abbrev LH : List Nat := aHm :: L3
def VH (P : CP) (k : Nat) (σ : State) : Nat → Nat :=
  upd (upd (V3 P σ) sTc (hv P σ k).2) sCnt (8 * P.L - k)
abbrev LSH : List Nat := sCnt :: sTc :: LS3

/-- After `k` halvings. -/
abbrev HS (P : CP) (E : State → Prop) (k : Nat) : State → State → Prop := St P E (AH P k) LH (VH P k) LSH

section
variable {P : CP}

theorem hv_le (σ : State) (k : Nat) : (hv P σ k).2 ≤ k := by
  induction k with
  | zero => exact Nat.le_of_eq rfl
  | succ k ih =>
    show (iterN halveStep (k + 1) (cv P σ - 1, 0)).2 ≤ k + 1
    rw [iterN_succ']
    have ih' : (iterN halveStep k (cv P σ - 1, 0)).2 ≤ k := ih
    generalize iterN halveStep k (cv P σ - 1, 0) = st at ih' ⊢
    unfold halveStep
    split
    · show st.2 + 1 ≤ k + 1; omega_using [ih']
    · show st.2 ≤ k + 1; omega_using [ih']

theorem hv_succ (σ : State) (k : Nat) : hv P σ (k + 1) = halveStep (hv P σ k) := by
  rw [hv, iterN_succ']; rfl

/-- After `8 out_len` halvings: `(m, t)` with `c − 1 = 2^t m`, `m` odd. -/
theorem hv_done (σ : State) (pre : In P σ) :
    hv P σ (8 * P.L) = ((Spec.Rsa.splitTwos (cv P σ - 1)).2, (Spec.Rsa.splitTwos (cv P σ - 1)).1) := by
  obtain ⟨hodd, hlo, hhi⟩ := cv_shape (σ := σ) pre
  have sz := pre.sizes
  have : 2 ^ 1 ≤ 2 ^ (P.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega_using [sz])
  exact VG.Proof.Rsa.halve_done (by omega_using [hlo, this]) (by omega_using [hhi])

/-- `m := c − 1`, `t := 0` and the count `8 out_len`. -/
theorem halfInit_vp {E : State → Prop} : VP (S3 P E) halfInit (HS P E 0) := by
  have eI : halfInit = .seq (copy aHm aCm1) (.block (setS sTc 0 ++ ([.ldrSp .r1 foL] ++
      [.mov .r1 (.shifted .r1 .lsl 3), .str .r1 .r8 sCnt]))) := rfl
  rw [eI]
  refine VP.seq (St.pcopy copyHm_taint (by decide) (by simp) (by decide)) ?_
  refine VP.block_append (St.psetS tc0_taint (by decide) (by decide) (by decide)) ?_
  refine VP.block_append (G := fun σ s => St P E (fun σ => upd (A3 P σ) aHm (A3 P σ aCm1)) (aHm :: L3)
      (fun σ => upd (V3 P σ) sTc 0) (sTc :: LS3) σ s ∧ s.gpr .r1 = BitVec.ofNat 32 P.L) ?_ ?_
  · show VP _ (.block ([(Reg.r1, foL)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨e, h, hw⟩ => ?_
    · rw [h₁.2.1.sp, h₁.2.1.pre.sp, h₂.2.1.sp, h₂.2.1.pre.sp]
    · refine h.ldrSp (o := foL) (by decide) fun t u => WP.block_nil ?_
      have r := u.rest (ws := [.r1]) (by simp)
      exact ⟨⟨e, h.of_rest r u.mem, hw.rest r⟩, by rw [u.gpr, h.pre.wL]⟩
  · refine VP.kv cnt8Tail_taint (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, r1⟩ => ?_
    have pre := h.pre
    have k2 := pre.k2
    refine wp_mov (op2_lsl (by decide)) fun s1 u1 => ?_
    have h1 := h.of_rest (u1.rest (ws := [.r1]) (by simp)) u1.mem
    have hw1 := hw.of_upd u1 (by decide) (by decide) (by decide)
    refine h1.str hw1 (d := sCnt) (by decide) fun t ht hwt _ => WP.block_nil ⟨e, ?_, hwt⟩
    have c : (s1.gpr .r1).toNat = 8 * P.L := by
      rw [u1.gpr, r1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega_using [k2]
    rw [c] at ht
    refine ht.mono (fun j hj => ⟨by mem_sub, ?_⟩) fun j hj => ⟨by mem_sub, ?_⟩
    · dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have : A3 P σ aCm1 = cv P σ - 1 := by simp (config := {decide := true}) only [A3, upd, ↓reduceIte]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [upd_self, this]; simp only [AH, upd_self, hv]; rfl
      all_goals simp (config := {decide := true}) only [AH, upd, ↓reduceIte]
    · dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [upd_self]; simp only [VH, upd_self]; omega_using []
      · rw [upd_ne _ _ (by decide), upd_self]; simp (config := {decide := true}) only [VH, upd, ↓reduceIte, hv]; rfl
      all_goals simp (config := {decide := true}) only [VH, upd, ↓reduceIte]

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: the halvings (`halving_vp`) -/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n halveStep)
open VG.Impl.RsaKeyGen.Arm.Key (notS)

section
variable {P : CP}

theorem halfBit_eq : halfBit = bitOf sBit aHm ++ (notS sBit sBit ++ ([.ldr .r2 .r8 sTc,
    .dp .add .r2 .r2 (.reg .r1), .str .r2 .r8 sTc] : List Instr)) := rfl

/-- Whether `m` is even, after `k` halvings. -/
def evb (P : CP) (k : Nat) (σ : State) : Bool := decide ((hv P σ k).1 % 2 = 0)

def AB (P : CP) (k : Nat) (σ : State) : Nat → Nat :=
  upd (upd (AH P k σ) aH1 (hv P σ k).1) aH2 ((hv P σ k).1 / 2)
abbrev LB : List Nat := aH2 :: aH1 :: LH

def VB (P : CP) (k : Nat) (σ : State) : Nat → Nat :=
  upd (upd (VH P k σ) sBit (b2n (evb P k σ))) sTc ((hv P σ k).2 + b2n (evb P k σ))
abbrev LSB : List Nat := sTc :: sBit :: LSH

theorem not_odd (x : Nat) : 1 - b2n (decide (x % 2 = 1)) = b2n (decide (x % 2 = 0)) := by
  by_cases h : x % 2 = 0
  · simp [h, VG.Proof.Rsa.b2n]
  · have : x % 2 = 1 := by omega_using [h]
    simp [this, VG.Proof.Rsa.b2n]

theorem halfBody_vp {E : State → Prop} (hE : ∀ σ, E σ → In P σ) {k : Nat} (hk : k < 8 * P.L) :
    VP (HS P E k) halfBody (fun σ s => HS P E (k + 1) σ s ∧ s.z = decide (8 * P.L - (k + 1) = 0)) := by
  simp only [halfBody, seqs]
  have eA : ∀ σ, AH P k σ aHm = (hv P σ k).1 := fun σ => by simp only [AH, upd_self]
  -- `aH1 := m`, `aH2 := m / 2`.
  refine VP.seq (St.pcopy copyH1_taint (by decide) (by simp) (by decide)) ?_
  refine VP.seq (St.pcopy copyH2_taint (by decide) (by simp) (by decide)) ?_
  refine VP.seq (St.pmov11 mov11_taint) ?_
  refine VP.seq ((St.phalf halfH2_taint (by simp)).mono (fun _ _ h => h) fun σ s h =>
    (h.mono (A' := AB P k) (L' := LB) (V' := VH P k) (LS' := LSH) (fun j hj => ⟨by mem_sub, ?_⟩)
      fun j hj => ⟨hj, rfl⟩ : St P E (AB P k) LB (VH P k) LSH σ s)) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [AB, upd, ↓reduceIte, eA]
  -- `sBit := m` even, `t +=` it.
  rw [halfBit_eq]
  refine VP.seq ((VP.block_append (St.pbitOf bitHm_taint (by simp) (by decide))
    (St.pnotAdd notAdd_taint (by simp) (by simp) (fun σ _ => by
      simp only [upd_self]; exact VG.Proof.Rsa.b2n_le _) (fun σ e => ?_))).mono (fun _ _ h => h) fun σ s h =>
    (h.mono (A' := AB P k) (L' := LB) (V' := VB P k) (LS' := LSB) (fun j hj => ⟨hj, rfl⟩)
      fun j hj => ⟨by mem_sub, ?_⟩ : St P E (AB P k) LB (VB P k) LSB σ s)) ?_
  · have pre := hE σ e
    have := hv_le (P := P) σ k
    have := pre.k2
    simp (config := {decide := true}) only [VH, upd, ↓reduceIte]
    omega_arith
  · have hm : AB P k σ aHm = (hv P σ k).1 := by simp (config := {decide := true}) only [AB, upd, ↓reduceIte, eA]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [upd, ↓reduceIte, VB, VH, hm, evb, not_odd]
  -- `m` selected.
  refine VP.seq ((St.psel selHm_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    (fun σ _ => by simp (config := {decide := true}) only [VB, upd, ↓reduceIte]; exact VG.Proof.Rsa.b2n_le _)).mono
    (fun _ _ h => h) fun σ s h =>
    (h.mono (A' := fun σ => upd (AB P k σ) aHm (hv P σ (k + 1)).1) (L' := aHm :: LB) (V' := VB P k) (LS' := LSB)
      (fun j hj => ⟨by mem_sub, ?_⟩) fun j hj => ⟨hj, rfl⟩ :
      St P E (fun σ => upd (AB P k σ) aHm (hv P σ (k + 1)).1) (aHm :: LB) (VB P k) LSB σ s)) ?_
  · have key : (if VB P k σ sBit = 0 then AB P k σ aH1 else AB P k σ aH2) = (hv P σ (k + 1)).1 := by
      rw [hv_succ]
      simp (config := {decide := true}) only [VB, upd, ↓reduceIte, AB, evb, halveStep]
      by_cases h2 : (hv P σ k).1 % 2 = 0 <;> simp [h2, VG.Proof.Rsa.b2n]
    rw [key]
  -- The count.
  refine (St.pcntNext cntNext_taint (by simp) (fun σ e => ?_)).mono (fun _ _ h => h) fun σ s ⟨h, z⟩ => ⟨?_, ?_⟩
  · have := (hE σ e).k2
    simp (config := {decide := true}) only [VB, VH, upd, ↓reduceIte]
    omega_using [hk, this]
  · refine h.mono (fun j hj => ⟨by mem_sub, ?_⟩) fun j hj => ⟨by mem_sub, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) only [AH, AB, upd, ↓reduceIte]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · simp (config := {decide := true}) only [VB, VH, upd, ↓reduceIte]; omega_using []
      · simp (config := {decide := true}) only [VB, VH, upd, ↓reduceIte, hv_succ, halveStep, evb]
        by_cases h2 : (hv P σ k).1 % 2 = 0 <;> simp [h2, VG.Proof.Rsa.b2n]
      all_goals simp (config := {decide := true}) only [VB, VH, upd, ↓reduceIte]
  · rw [z]
    have := (hE σ h.1).k2
    simp (config := {decide := true}) only [VB, VH, upd, ↓reduceIte]
    simp only [decide_eq_decide]; omega_using []

theorem halving_vp {E : State → Prop} (hE : ∀ σ, E σ → In P σ) :
    VP (S3 P E) halving (HS P E (8 * P.L)) := by
  refine halfInit_vp.seq ?_
  let I := fun n σ s => n ≤ 8 * P.L ∧ HS P E (8 * P.L - n) σ s
  have hl := VP.loop (I := I) (body := halfBody) (c := .ne) (Q := HS P E (8 * P.L)) (fun n => ?_)
  · refine VP.ofImp (p := 0 < P.L) (fun σ s h => by have := (hE σ h.1).k1; omega_using [this]) fun hL => ?_
    refine (hl (8 * P.L - 1)).mono (fun σ s h => ⟨by omega_using [hL], ?_⟩) fun _ _ h => h
    rw [show 8 * P.L - (8 * P.L - 1 + 1) = 0 by omega_using []]; exact h
  · refine VP.ofImp (p := n + 1 ≤ 8 * P.L) (fun σ s h => h.1) fun hn => ?_
    refine (halfBody_vp hE (k := 8 * P.L - (n + 1)) (by omega_using [hn])).mono (fun σ s h => h.2)
      fun σ s ⟨h, z⟩ => ⟨?_, fun h0 => ?_, fun hp => ⟨by omega_using [hn], ?_⟩⟩
    · show some (!s.z) = some (decide (0 < n))
      rw [z, show 8 * P.L - (8 * P.L - (n + 1) + 1) = n by omega_using [hn]]
      by_cases h0 : n = 0 <;> simp [h0, Nat.pos_iff_ne_zero]
    · subst h0; rwa [show 8 * P.L - (0 + 1) + 1 = 8 * P.L by omega_using [hn]] at h
    · rwa [show 8 * P.L - (n + 1) + 1 = 8 * P.L - n by omega_using [hn]] at h

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: the masks of the shift and the word `2^(t mod 64)`

From `t` (header word `sTc`): the masks of `σ > 1`, `σ > 2` and `σ > 3` for
the shift `σ` (`sgv`), and the halves of `2^(t mod 64)` (`pw`), computed
under masks, as functions of `t` (`sg_val`, `pw_val`, checked for every
`t mod 64`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

/-! ## The values -/

/-- `powStep j`: `y << 2^j` if bit `j` of `x` is set. -/
def pstep (j : Nat) (x y : BitVec 32) : BitVec 32 := y ^^^ (((y <<< (2 ^ j)) ^^^ y) &&& (0 - ((x >>> j) &&& 1)))

/-- The halves of `2^(x mod 64)`, as `powWord` computes them. -/
def pw (x : BitVec 32) : BitVec 32 × BitVec 32 :=
  let x6 := x &&& 63
  let y := pstep 4 x6 (pstep 3 x6 (pstep 2 x6 (pstep 1 x6 (pstep 0 x6 1))))
  let hi := y &&& (0 - ((x6 >>> 5) &&& 1))
  (y ^^^ hi, hi)

/-- The masks of `σ > 1`, `σ > 2` and `σ > 3`, as `sigMasks` computes them. -/
def sg (x : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let x3 := x &&& 3
  let z := (x3 - 1) >>> 31
  ((((x3 ^^^ 1) - 1) >>> 31) ^^^ 1, (((x3 ^^^ 3) - 1) >>> 31) ||| z, z)

theorem and_mask {t k : Nat} (hk : k < 32) :
    BitVec.ofNat 32 t &&& BitVec.ofNat 32 (2 ^ k - 1) = BitVec.ofNat 32 (t % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega_using [hk])
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega_using [this]),
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_using [hk])),
    Nat.mod_eq_of_lt (a := t % 2 ^ k) (by have := Nat.mod_lt t (Nat.two_pow_pos k); omega_arith)]

theorem pw_small : ∀ t < 64, (pw (BitVec.ofNat 32 t)).1.toNat + 2 ^ 32 * (pw (BitVec.ofNat 32 t)).2.toNat = 2 ^ t := by
  decide

theorem pw_mod (t : Nat) : pw (BitVec.ofNat 32 t) = pw (BitVec.ofNat 32 (t % 64)) := by
  have e : ∀ x : Nat, BitVec.ofNat 32 x &&& 63 = BitVec.ofNat 32 (x % 64) := fun x => and_mask (k := 6) (by decide)
  unfold pw
  simp only [e, Nat.mod_mod]

/-- The 64-bit word of the halves is `2^(t mod 64)`. -/
theorem pw_val (t : Nat) :
    (pw (BitVec.ofNat 32 t)).1.toNat + 2 ^ 32 * (pw (BitVec.ofNat 32 t)).2.toNat = 2 ^ (t % 64) := by
  rw [pw_mod]; exact pw_small _ (Nat.mod_lt _ (by decide))

theorem sg_small : ∀ t < 4, (sg (BitVec.ofNat 32 t)).1.toNat = b2n (decide (t ≠ 1)) ∧
    (sg (BitVec.ofNat 32 t)).2.1.toNat = b2n (decide (t = 3 ∨ t = 0)) ∧
    (sg (BitVec.ofNat 32 t)).2.2.toNat = b2n (decide (t = 0)) := by
  decide

theorem sg_mod (t : Nat) : sg (BitVec.ofNat 32 t) = sg (BitVec.ofNat 32 (t % 4)) := by
  have e : ∀ x : Nat, BitVec.ofNat 32 x &&& 3 = BitVec.ofNat 32 (x % 4) := fun x => and_mask (k := 2) (by decide)
  unfold sg
  simp only [e, Nat.mod_mod]

theorem sg_val (t : Nat) : (sg (BitVec.ofNat 32 t)).1.toNat = b2n (decide (t % 4 ≠ 1)) ∧
    (sg (BitVec.ofNat 32 t)).2.1.toNat = b2n (decide (t % 4 = 3 ∨ t % 4 = 0)) ∧
    (sg (BitVec.ofNat 32 t)).2.2.toNat = b2n (decide (t % 4 = 0)) := by
  rw [sg_mod]; exact sg_small _ (Nat.mod_lt _ (by decide))

/-! ## The code -/

theorem powStep_ok {j : Nat} (hj : j < 5) {u : State} {x y : BitVec 32} (r1 : u.gpr .r1 = x) (r2 : u.gpr .r2 = y)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀ u', Rest [.r2, .r3, .r4] u u' → u'.mem = u.mem → u'.gpr .r1 = x → u'.gpr .r2 = pstep j x y →
      WP isa (.block rest) u' Q) :
    WP isa (.block (powStep j ++ rest)) u Q := by
  have h2j : 1 ≤ 2 ^ j ∧ 2 ^ j ≤ 31 := by
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
  -- The bit of `x` into `r3`.
  have hb : ∀ {rest' : List Instr} {Q' : State → Prop}, (∀ u', Rest [.r3] u u' → u'.mem = u.mem →
      u'.gpr .r3 = (x >>> j) &&& 1 → WP isa (.block rest') u' Q') →
      WP isa (.block ((if j = 0 then [.dp .and .r3 .r1 (.imm 1)] else
        [.mov .r3 (.shifted .r1 .lsr j), .dp .and .r3 .r3 (.imm 1)]) ++ rest')) u Q' := by
    intro rest' Q' k'
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      exact wp_dp (op2_imm (by decide)) fun u1 v1 => k' u1 (v1.rest (by simp)) v1.mem (by
        rw [v1.gpr, dpVal, r1, BitVec.ushiftRight_zero])
    · simp only [h0, ↓reduceIte, List.cons_append, List.nil_append]
      exact wp_mov (op2_lsr (by omega_using [hj, h0])) fun u1 v1 => wp_dp (op2_imm (by decide)) fun u2 v2 =>
        k' u2 ((v1.rest (by simp)).trans (v2.rest (by simp))) (by rw [v2.mem, v1.mem]) (by
          rw [v2.gpr, dpVal, v1.gpr, r1])
  unfold powStep VG.Impl.Bignum.Arm.TwoPower.step
  rw [List.append_assoc]
  refine hb fun u1 k1 m1 b1 => ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_mov (op2_imm (by decide)) fun u2 v2 => wp_dp (op2_reg _ _) fun u3 v3 =>
    wp_mov (op2_lsl h2j) fun u4 v4 => wp_dp (op2_reg _ _) fun u5 v5 => wp_dp (op2_reg _ _) fun u6 v6 =>
      wp_dp (op2_reg _ _) fun u7 v7 => ?_
  have k7 : Rest [.r2, .r3, .r4] u u7 := (k1.mono (by simp)).trans ((v2.rest (by simp)).trans ((v3.rest (by simp)).trans
    ((v4.rest (by simp)).trans ((v5.rest (by simp)).trans ((v6.rest (by simp)).trans (v7.rest (by simp)))))))
  have y1 : u1.gpr .r2 = y := by rw [k1.gpr _ (by decide), r2]
  refine k u7 k7 (by rw [v7.mem, v6.mem, v5.mem, v4.mem, v3.mem, v2.mem, m1]) (by rw [k7.gpr _ (by decide), r1]) ?_
  have e3 : u3.gpr .r3 = 0 - ((x >>> j) &&& 1) := by
    rw [v3.gpr, dpVal, v2.gpr, v2.other _ (by decide), b1]
  have e4 : u4.gpr .r4 = y <<< (2 ^ j) := by rw [v4.gpr, v3.other _ (by decide), v2.other _ (by decide), y1]
  have e5 : u5.gpr .r4 = (y <<< (2 ^ j)) ^^^ y := by
    rw [v5.gpr, dpVal, e4, v4.other _ (by decide), v3.other _ (by decide), v2.other _ (by decide), y1]
  have e6 : u6.gpr .r4 = ((y <<< (2 ^ j)) ^^^ y) &&& (0 - ((x >>> j) &&& 1)) := by
    rw [v6.gpr, dpVal, e5, v5.other _ (by decide), v4.other _ (by decide), e3]
  rw [v7.gpr, dpVal, e6, v6.other _ (by decide), v5.other _ (by decide), v4.other _ (by decide),
    v3.other _ (by decide), v2.other _ (by decide), y1]
  rfl

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: `sigMasks` and `powWord` as a piece (`St.psigPow`) -/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

/-- The header words the masks and the word `2^(t mod 64)` set, from `t`. -/
def VSg (t : Nat) (V : Nat → Nat) : Nat → Nat :=
  upd (upd (upd (upd (upd V sS1 (sg (BitVec.ofNat 32 t)).1.toNat) sS2 (sg (BitVec.ofNat 32 t)).2.1.toNat)
    sS3 (sg (BitVec.ofNat 32 t)).2.2.toNat) sLo (pw (BitVec.ofNat 32 t)).1.toNat) sHi (pw (BitVec.ofNat 32 t)).2.toNat

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

theorem St.psigPow (cert : Cert (.block (sigMasks ++ powWord))) (ht : sTc ∈ LS) (hlt : ∀ σ, E σ → V σ sTc < 2 ^ 32) :
    VP (St P E A L V LS) (.block (sigMasks ++ powWord))
      (St P E A L (fun σ => VSg (V σ sTc) (V σ)) (sHi :: sLo :: sS3 :: sS2 :: sS1 :: LS)) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    have tl := hlt σ e
    generalize et : V σ sTc = t at tl
    have ht' : V σ sTc = t := et
    simp only [sigMasks, powWord, VG.Impl.Bignum.Arm.TwoPower.code, List.cons_append, List.nil_append, List.append_assoc]
    refine h.ldr hw ht (r := .r1) (by decide) fun s1 h1 hw1 u1 => ?_
    rw [ht'] at u1
    refine wp_dp (op2_imm (by decide)) fun s2 u2 => wp_dp (op2_imm (by decide)) fun s3 u3 =>
      wp_mov (op2_lsr (by decide)) fun s4 u4 => wp_dp (op2_imm (by decide)) fun s5 u5 =>
      wp_dp (op2_imm (by decide)) fun s6 u6 => wp_mov (op2_lsr (by decide)) fun s7 u7 =>
      wp_dp (op2_imm (by decide)) fun s8 u8 => wp_dp (op2_imm (by decide)) fun s9 u9 =>
      wp_mov (op2_lsr (by decide)) fun s10 u10 => wp_dp (op2_imm (by decide)) fun s11 u11 => ?_
    have k11 : Rest [.r1, .r2, .r3, .r4] s1 s11 := (u2.rest (by simp)).trans ((u3.rest (by simp)).trans
      ((u4.rest (by simp)).trans ((u5.rest (by simp)).trans ((u6.rest (by simp)).trans ((u7.rest (by simp)).trans
      ((u8.rest (by simp)).trans ((u9.rest (by simp)).trans ((u10.rest (by simp)).trans (u11.rest (by simp))))))))))
    have m11 : s11.mem = s1.mem := by
      rw [u11.mem, u10.mem, u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem]
    have h11 := h1.of_rest k11 m11
    have hw11 := hw1.rest k11
    -- The masks.
    have x3 : s2.gpr .r1 = BitVec.ofNat 32 t &&& 3 := by rw [u2.gpr, dpVal, u1.gpr]
    have z4 : s4.gpr .r2 = (sg (BitVec.ofNat 32 t)).2.2 := by
      rw [u4.gpr, u3.gpr, dpVal, x3]; rfl
    have x7 : s7.gpr .r3 = ((BitVec.ofNat 32 t &&& 3 ^^^ 1) - 1) >>> 31 := by
      rw [u7.gpr, u6.gpr, dpVal, u5.gpr, dpVal, u4.other _ (by decide), u3.other _ (by decide), x3]
    have x10 : s10.gpr .r4 = ((BitVec.ofNat 32 t &&& 3 ^^^ 3) - 1) >>> 31 := by
      rw [u10.gpr, u9.gpr, dpVal, u8.gpr, dpVal, u7.other _ (by decide), u6.other _ (by decide),
        u5.other _ (by decide), u4.other _ (by decide), u3.other _ (by decide), x3]
    have s1v : s11.gpr .r3 = (sg (BitVec.ofNat 32 t)).1 := by
      rw [u11.gpr, dpVal, u10.other _ (by decide), u9.other _ (by decide), u8.other _ (by decide), x7]; rfl
    refine h11.str hw11 (d := sS1) (by decide) fun s12 h12 hw12 m12 => ?_
    rw [s1v] at h12
    refine wp_dp (op2_reg _ _) fun s13 u13 => ?_
    have h13 := h12.of_rest (u13.rest (ws := [.r4]) (by simp)) u13.mem
    have hw13 := hw12.of_upd u13 (by decide) (by decide) (by decide)
    have s2v : s13.gpr .r4 = (sg (BitVec.ofNat 32 t)).2.1 := by
      rw [u13.gpr, dpVal, m12.gpr, u11.other _ (by decide), x10, u11.other _ (by decide), u10.other _ (by decide),
        u9.other _ (by decide), u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide),
        u5.other _ (by decide), z4]; rfl
    refine h13.str hw13 (d := sS2) (by decide) fun s14 h14 hw14 m14 => ?_
    rw [s2v] at h14
    have s3v : s14.gpr .r2 = (sg (BitVec.ofNat 32 t)).2.2 := by
      rw [m14.gpr, u13.other _ (by decide), m12.gpr, u11.other _ (by decide), u10.other _ (by decide),
        u9.other _ (by decide), u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide),
        u5.other _ (by decide), z4]
    refine h14.str hw14 (d := sS3) (by decide) fun s15 h15 hw15 m15 => ?_
    rw [s3v] at h15
    -- The word.
    refine h15.ldr hw15 (by simp [ht]) (r := .r1) (by decide) fun s16 h16 hw16 u16 => ?_
    have t16 : upd (upd (upd (V σ) sS1 (sg (BitVec.ofNat 32 t)).1.toNat) sS2 (sg (BitVec.ofNat 32 t)).2.1.toNat)
        sS3 (sg (BitVec.ofNat 32 t)).2.2.toNat sTc = t := by
      simp (config := {decide := true}) only [upd, ↓reduceIte]; exact ht'
    rw [t16] at u16
    refine wp_dp (op2_imm (by decide)) fun s17 u17 => wp_mov (op2_imm (by decide)) fun s18 u18 => ?_
    have x18 : s18.gpr .r1 = BitVec.ofNat 32 t &&& 63 := by rw [u18.other _ (by decide), u17.gpr, dpVal, u16.gpr]
    refine powStep_ok (by decide) x18 u18.gpr fun s19 k19 m19 x19 y19 => ?_
    refine powStep_ok (by decide) x19 y19 fun s20 k20 m20 x20 y20 => ?_
    refine powStep_ok (by decide) x20 y20 fun s21 k21 m21 x21 y21 => ?_
    refine powStep_ok (by decide) x21 y21 fun s22 k22 m22 x22 y22 => ?_
    refine powStep_ok (by decide) x22 y22 fun s23 k23 m23 x23 y23 => ?_
    refine wp_mov (op2_lsr (by decide)) fun s24 u24 => wp_dp (op2_imm (by decide)) fun s25 u25 =>
      wp_mov (op2_imm (by decide)) fun s26 u26 => wp_dp (op2_reg _ _) fun s27 u27 =>
      wp_dp (op2_reg _ _) fun s28 u28 => wp_dp (op2_reg _ _) fun s29 u29 => ?_
    have k29 : Rest [.r1, .r2, .r3, .r4] s16 s29 :=
      ((u17.rest (by simp)).trans ((u18.rest (by simp)).trans (((k19.trans (k20.trans (k21.trans (k22.trans
        k23))))).mono (by simp)))).trans ((u24.rest (by simp)).trans ((u25.rest (by simp)).trans
        ((u26.rest (by simp)).trans ((u27.rest (by simp)).trans ((u28.rest (by simp)).trans (u29.rest (by simp)))))))
    have m29 : s29.mem = s16.mem := by
      rw [u29.mem, u28.mem, u27.mem, u26.mem, u25.mem, u24.mem, m23, m22, m21, m20, m19, u18.mem, u17.mem]
    have h29 := h16.of_rest k29 m29
    have hw29 := hw16.rest k29
    have b25 : s25.gpr .r3 = (BitVec.ofNat 32 t &&& 63) >>> 5 &&& 1 := by
      rw [u25.gpr, dpVal, u24.gpr, x23]
    have hi28 : s28.gpr .r3 = (pw (BitVec.ofNat 32 t)).2 := by
      rw [u28.gpr, dpVal, u27.gpr, dpVal, u26.gpr, u26.other _ (by decide), b25, u27.other _ (by decide),
        u26.other _ (by decide), u25.other _ (by decide), u24.other _ (by decide), y23]; rfl
    have lo29 : s29.gpr .r2 = (pw (BitVec.ofNat 32 t)).1 := by
      rw [u29.gpr, dpVal, u28.other _ (by decide), u27.other _ (by decide), u26.other _ (by decide),
        u25.other _ (by decide), u24.other _ (by decide), y23, hi28]; rfl
    have hi29 : s29.gpr .r3 = (pw (BitVec.ofNat 32 t)).2 := by rw [u29.other _ (by decide), hi28]
    refine h29.str hw29 (d := sLo) (by decide) fun s30 h30 hw30 m30 => ?_
    rw [lo29] at h30
    refine h30.str hw30 (d := sHi) (by decide) fun s31 h31 hw31 m31 => WP.block_nil ⟨e, ?_, hw31⟩
    rw [m30.gpr, hi29] at h31
    show KS P σ (A σ) L (VSg (V σ sTc) (V σ)) _ s31
    rw [ht']
    exact h31

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: conditional halvings and the exponent's top word

`St.phalfIf sl`: `[aEx]` halved if the header word `sl` holds 1;
`St.pexpTop`: the words `W − 2` and `W − 1` of the array `mBase + 27` set
from the header words `sLo` and `sHi`; `shift_div`: the halvings under the
masks divide by `2^σ`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

/-- Halved if `b` is 1. -/
def hIf (x b : Nat) : Nat := if b = 0 then x else x / 2

/-- The halvings under the masks of `σ > 1`, `σ > 2` and `σ > 3` divide by
`2^σ`, `σ = 4` for `t ≡ 0` and `t mod 4` otherwise. -/
theorem shift_div (c t : Nat) :
    hIf (hIf (hIf (c / 2) (b2n (decide (t % 4 ≠ 1)))) (b2n (decide (t % 4 = 3 ∨ t % 4 = 0))))
      (b2n (decide (t % 4 = 0))) = c / 2 ^ (if t % 4 = 0 then 4 else t % 4) := by
  obtain h := Nat.mod_lt t (show 0 < 4 by decide)
  rcases (by omega_arith : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e <;>
    simp [e, hIf, b2n, Nat.div_div_eq_div_mul]

/-- For an odd `c`, `(c − 1) / 2^σ = c / 2^σ` (`σ ≥ 1`). -/
theorem odd_div {c s : Nat} (hc : c % 2 = 1) (hs : 1 ≤ s) : (c - 1) / 2 ^ s = c / 2 ^ s := by
  exact VG.Proof.Bignum.odd_div hc hs

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `halfIf sl`: `[aEx]` halved if the header word `sl` holds 1. -/
theorem St.phalfIf {sl : Nat} (cs : Cert (sel aEx aH1 aH2 sl)) (hx : aEx ∈ L) (hsl : sl ∈ LS)
    (bit : ∀ σ, E σ → V σ sl ≤ 1) :
    VP (St P E A L V LS) (seqs (halfIf sl))
      (St P E (fun σ => upd (upd (upd (A σ) aH1 (A σ aEx)) aH2 (A σ aEx / 2)) aEx (hIf (A σ aEx) (V σ sl)))
        (aEx :: aH2 :: aH1 :: L) V LS) := by
  simp only [halfIf, seqs]
  refine VP.seq (St.pcopy copyH1Ex_taint (by decide) hx (by decide)) ?_
  refine VP.seq (St.pcopy copyH2Ex_taint (by decide) (by simp [hx]) (by decide)) ?_
  refine VP.seq (St.pmov11 mov11_taint) ?_
  refine VP.seq (St.phalf halfH2_taint (by simp)) ?_
  refine (St.psel cs (by decide) (by simp) (by simp) (by decide) (by decide) hsl bit).mono (fun _ _ h => h)
    fun σ s h => h.mono (fun j hj => ⟨by
      simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h | h <;> simp [h], ?_⟩) fun j hj => ⟨hj, rfl⟩
  simp only [List.mem_cons] at hj
  by_cases e1 : j = aEx
  · subst e1; simp (config := {decide := true}) only [upd, ↓reduceIte, hIf]
  · by_cases e2 : j = aH2
    · subst e2; simp (config := {decide := true}) only [upd, ↓reduceIte]
    · by_cases e3 : j = aH1
      · subst e3; simp (config := {decide := true}) only [upd, ↓reduceIte]
      · simp only [upd, e1, e2, e3, ↓reduceIte]

/-- `expTop`: the words `W − 2` and `W − 1` of `[mBase + 27]` := the header
words `sLo` and `sHi`. -/
theorem St.pexpTop (cert : Cert (.block expTop)) (hj : mBase + 27 ∈ L) (hlo : sLo ∈ LS) (hhi : sHi ∈ LS)
    (hv : ∀ σ, E σ → In P σ → A σ (mBase + 27) < 2 ^ (32 * (P.W - 2)) ∧ V σ sLo < 2 ^ 32 ∧ V σ sHi < 2 ^ 32) :
    VP (St P E A L V LS) (.block expTop)
      (St P E (fun σ => upd (A σ) (mBase + 27)
        (A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * (V σ sLo + 2 ^ 32 * V σ sHi))) ((mBase + 27) :: L) V LS) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    have pre := h.pre
    obtain ⟨ha, hl, hh⟩ := hv σ e pre
    have hW := pre.W_eq
    have wl := pre.wle
    have wg := pre.wge
    obtain fit := hw.arr_fit (j := mBase + 27) (by decide)
    have hS : S P.W = 4 * (P.W + 2) := rfl
    have nw := hw.nowrap
    obtain ea := h.arrs _ hj
    unfold expTop
    refine ptr_ok hw (by decide) (by decide) fun s1 p1 r1 m1 h1 => ?_
    refine wp_dp (op2_lsl (by decide)) fun s2 u2 => wp_dp (op2_imm (by decide)) fun s3 u3 => ?_
    obtain e3 : s3.gpr .r0 = P.B + BitVec.ofNat 32 (arr P.W (mBase + 27) + 4 * (P.W - 2)) := by
      rw [u3.gpr, dpVal, u2.gpr, dpVal, p1, h1.r9]
      have : BitVec.ofNat 32 P.W <<< 2 = BitVec.ofNat 32 (P.W * 2 ^ 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := P.W) (by omega_arith)]
      rw [this, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl,
        VG.Proof.Rsa.Arm.Recover.add_ofNat_sub32 _ (by omega_arith)]
      congr 2; omega_arith
    obtain k3 : Rest [.r0] s s3 := (r1.mono (by simp)).trans ((u2.rest (by simp)).trans (u3.rest (by simp)))
    obtain m3 : s3.mem = s.mem := by rw [u3.mem, u2.mem, m1]
    obtain h3 := h.of_rest k3 m3
    obtain hw3 := hw.rest k3
    refine h3.ldr hw3 hlo (r := .r1) (by decide) fun s4 h4 hw4 u4 => ?_
    obtain a4 : State.addr (s4.gpr .r0 + BitVec.ofNat 32 0) = off (State.addr P.B) (arr P.W (mBase + 27) + 4 * (P.W - 2)) := by
      rw [u4.other _ (by decide), e3, BitVec.add_zero]; exact hw.addr (by omega_arith)
    refine wp_str (by decide) a4 (hw4.write (by omega_arith)) fun s5 m5 => ?_
    obtain o5 := writeW32_outside s4.mem (State.addr P.B) (d := arr P.W (mBase + 27) + 4 * (P.W - 2)) (s4.gpr .r1)
      (by omega_arith)
    rw [← m5.mem] at o5
    obtain n5 : num s5.mem P.B P.W (mBase + 27) = A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * V σ sLo := by
      change val32 _ _ _ _ = _
      rw [m5.mem, val32_write_any _ _ _ (show P.W - 2 < P.W by omega_arith) (by omega_arith), u4.gpr,
        ofNat_toNat_lt hl]
      obtain e4 : val32 s4.mem (State.addr P.B) (arr P.W (mBase + 27)) P.W = A σ (mBase + 27) := by
        rw [u4.mem, m3]; exact ea
      rw [e4, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide)
        (by omega_arith)))]
      omega_arith
    obtain h5 := h4.write1 (o := mBase + 27) (ds := []) (Keep.of_arr (d := 4 * (P.W - 2)) o5 (by omega_arith) (by simp))
      (by decide) (by simp) m5.sp m5.rd m5.wr n5 (by simp)
    obtain hw5 := hw4.of_mupd m5
    refine h5.ldr hw5 hhi (r := .r1) (by decide) fun s6 h6 hw6 u6 => ?_
    obtain a6 : State.addr (s6.gpr .r0 + BitVec.ofNat 32 4) =
        off (State.addr P.B) (arr P.W (mBase + 27) + 4 * (P.W - 1)) := by
      rw [u6.other _ (by decide), m5.gpr, u4.other _ (by decide), e3, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      rw [show arr P.W (mBase + 27) + 4 * (P.W - 2) + 4 = arr P.W (mBase + 27) + 4 * (P.W - 1) by omega_arith]
      exact hw.addr (by omega_arith)
    refine wp_str (by decide) a6 (hw6.write (by omega_arith)) fun s7 m7 => WP.block_nil ⟨e, ?_, hw6.of_mupd m7⟩
    obtain o7 := writeW32_outside s6.mem (State.addr P.B) (d := arr P.W (mBase + 27) + 4 * (P.W - 1)) (s6.gpr .r1)
      (by omega_arith)
    rw [← m7.mem] at o7
    obtain n7 : num s7.mem P.B P.W (mBase + 27) =
        A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * (V σ sLo + 2 ^ 32 * V σ sHi) := by
      change val32 _ _ _ _ = _
      rw [m7.mem, val32_write_any _ _ _ (show P.W - 1 < P.W by omega_arith) (by omega_arith), u6.gpr,
        ofNat_toNat_lt hh]
      obtain e6 : val32 s6.mem (State.addr P.B) (arr P.W (mBase + 27)) P.W =
          A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * V σ sLo := by rw [u6.mem]; exact n5
      rw [e6]
      obtain p1 : 2 ^ (32 * (P.W - 1)) = 2 ^ (32 * (P.W - 2)) * 2 ^ 32 := by
        rw [← Nat.pow_add]; congr 1 <;> omega_arith
      obtain p2 : 2 ^ (32 * (P.W - 1 + 1)) = 2 ^ (32 * (P.W - 2)) * 2 ^ 32 * 2 ^ 32 := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1 <;> omega_arith
      obtain lt1 : A σ (mBase + 27) + 2 ^ (32 * (P.W - 2)) * V σ sLo < 2 ^ (32 * (P.W - 1)) := by
        rw [p1]
        have : 2 ^ (32 * (P.W - 2)) * V σ sLo + 2 ^ (32 * (P.W - 2)) ≤ 2 ^ (32 * (P.W - 2)) * 2 ^ 32 := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
        omega_arith
      rw [Nat.mod_eq_of_lt lt1, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lt1 (Nat.pow_le_pow_right (by decide)
        (by omega_arith))), p1, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    obtain h7 := h6.write1 (o := mBase + 27) (ds := []) (Keep.of_arr (d := 4 * (P.W - 1)) o7 (by omega_arith) (by simp))
      (by decide) (by simp) m7.sp m7.rd m7.wr n7 (by simp)
    refine h7.mono (fun j hj' => ⟨?_, ?_⟩) fun d hd => ⟨hd, rfl⟩
    · simp only [List.mem_cons] at hj' ⊢; rcases hj' with h' | h' <;> simp [h']
    · dsimp only
      by_cases e' : j = mBase + 27
      · subst e'; rw [upd_self, upd_self]
      · rw [upd_ne _ _ e', upd_ne _ _ e', upd_ne _ _ e']

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: the round's exponent (`expSetup_vp`)

From `S3`: the exponent of 2 in `c − 1`, `t`, by the halvings; `E = c / 2^σ`
(the round's `exponent c`) into the key array `mBase + 27`, followed by the
word `2^(t mod 64)` (`EX`): the stage `SX`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

/-- The exponent of 2 in `c − 1`. -/
def tv (P : CP) (σ : State) : Nat := (Spec.Rsa.splitTwos (cv P σ - 1)).1

/-- The round's exponent, followed by the word `2^(t mod 64)`. -/
def EX (P : CP) (σ : State) : Nat :=
  Proof.MillerRabin.Round.exponent (cv P σ) + 2 ^ (32 * (P.W - 2)) * 2 ^ (tv P σ % 64)

def AX (P : CP) (σ : State) : Nat → Nat := upd (A3 P σ) (mBase + 27) (EX P σ)
abbrev LX : List Nat := [mBase + 27, aCm1, aTwo, aOne, aC]

/-- After the exponent. -/
abbrev SX (P : CP) (E : State → Prop) : State → State → Prop := St P E (AX P) LX (V3 P) [sUsed]

section
variable {P : CP}

theorem tv_eq {σ : State} (pre : In P σ) : (hv P σ (8 * P.L)).2 = tv P σ := by
  rw [hv_done σ pre]; rfl

theorem tv_lt {σ : State} (pre : In P σ) : tv P σ < 2 ^ 32 := by
  rw [← tv_eq pre]; have := hv_le (P := P) σ (8 * P.L); have := pre.k2; omega_arith

theorem exp_eq {σ : State} (pre : In P σ) :
    hIf (hIf (hIf (cv P σ / 2) (b2n (decide (tv P σ % 4 ≠ 1)))) (b2n (decide (tv P σ % 4 = 3 ∨ tv P σ % 4 = 0))))
      (b2n (decide (tv P σ % 4 = 0))) = Proof.MillerRabin.Round.exponent (cv P σ) := by
  rw [shift_div]
  unfold Proof.MillerRabin.Round.exponent Proof.MillerRabin.Round.shift
  have hodd := (cv_shape (σ := σ) pre).1
  rw [odd_div hodd (by dsimp only; split <;> omega_arith)]
  rfl

theorem exponent_le (c : Nat) : Proof.MillerRabin.Round.exponent c ≤ c := by
  unfold Proof.MillerRabin.Round.exponent
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)

theorem expSetup_vp {E : State → Prop} (hE : ∀ σ, E σ → In P σ) :
    VP (S3 P E) (seqs expSetup) (SX P E) := by
  have e0 : expSetup = [halving, .block (sigMasks ++ powWord), copy aEx aC, .block [.mov .r11 (.imm 0)],
      half aEx] ++ (halfIf sS1 ++ (halfIf sS2 ++ (halfIf sS3 ++ [copy (mBase + 27) aEx, .block expTop]))) := rfl
  rw [e0]
  have sgb : ∀ t : Nat, (sg (BitVec.ofNat 32 t)).1.toNat ≤ 1 ∧ (sg (BitVec.ofNat 32 t)).2.1.toNat ≤ 1 ∧
      (sg (BitVec.ofNat 32 t)).2.2.toNat ≤ 1 := fun t => by
    obtain ⟨a, b, c⟩ := sg_val t
    rw [a, b, c]; exact ⟨VG.Proof.Rsa.b2n_le _, VG.Proof.Rsa.b2n_le _, VG.Proof.Rsa.b2n_le _⟩
  have p0 := VP.seq (halving_vp hE) (VP.seq (St.psigPow (A := AH P (8 * P.L)) (L := LH)
    (V := VH P (8 * P.L)) (LS := LSH) sigPow_taint (by simp) fun σ e => by
      simp (config := {decide := true}) only [VH, upd, ↓reduceIte]
      rw [tv_eq (hE σ e)]; exact tv_lt (hE σ e))
    (VP.seq (St.pcopy copyEx_taint (by decide) (by simp) (by decide))
      (VP.seq (St.pmov11 mov11_taint) (St.phalf halfEx_taint (by simp)))))
  have p1 := VP.seqs_app (a := [halving, .block (sigMasks ++ powWord), copy aEx aC, .block [.mov .r11 (.imm 0)],
    half aEx]) (by simp) (by simp [halfIf]) p0 (St.phalfIf selS1_taint (by simp) (by simp) fun σ _ => by
      simp only [VSg, upd, ↓reduceIte]; exact (sgb _).1)
  have p2 := VP.seqs_app (by simp) (by simp [halfIf]) p1 (St.phalfIf selS2_taint (by simp) (by simp) fun σ _ => by
      simp only [VSg, upd, ↓reduceIte]; exact (sgb _).2.1)
  have p3 := VP.seqs_app (by simp) (by simp [halfIf]) p2 (St.phalfIf selS3_taint (by simp) (by simp) fun σ _ => by
      simp only [VSg, upd, ↓reduceIte]; exact (sgb _).2.2)
  have p4 := VP.seqs_app (b := [copy (mBase + 27) aEx, .block expTop]) (by simp) (by simp) p3
    (VP.seq (St.pcopy copyE27_taint (by decide) (by simp) (by decide))
      (St.pexpTop expTop_taint (by simp) (by simp) (by simp) fun σ e pre => ⟨?_, ?_, ?_⟩))
  · simp only [List.append_assoc] at p4
    refine p4.mono (fun _ _ h => h) fun σ s h => h.mono (fun j hj => ⟨by mem_sub, ?_⟩) fun j hj => ⟨by mem_sub, ?_⟩
    · have pre := hE σ h.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · simp (config := {decide := true}) only [upd, ↓reduceIte, AH, A3, A0, VSg, VH, AX, EX]
        rw [(sg_val _).1, (sg_val _).2.1, (sg_val _).2.2, tv_eq pre, exp_eq pre, pw_val]
      all_goals simp (config := {decide := true}) only [upd, ↓reduceIte, AH, AX]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      simp (config := {decide := true}) only [upd, ↓reduceIte, VSg, VH]
  · simp (config := {decide := true}) only [upd, ↓reduceIte, AH, A3, A0, VSg, VH]
    rw [(sg_val _).1, (sg_val _).2.1, (sg_val _).2.2, tv_eq pre, exp_eq pre]
    have := exponent_le (cv P σ)
    have := (cv_shape (σ := σ) pre).2.2
    have p : 2 ^ (8 * P.L) = 2 ^ (32 * (P.W - 2)) := by have := pre.W_eq; have := pre.L_eq; congr 1; omega_arith
    omega_arith
  · simp (config := {decide := true}) only [upd, ↓reduceIte, VSg]; exact BitVec.isLt _
  · simp (config := {decide := true}) only [upd, ↓reduceIte, VSg]; exact BitVec.isLt _

end

end VG.Proof.Dsa.Arm.Prime
