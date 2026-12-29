module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
public import VerifiedGarbage.Proof.Bignum.Arm.TrialDivision16
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Stage
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.St
public import VerifiedGarbage.Proof.Framework.Arm.TaintSym
public import VerifiedGarbage.Proof.Rsa.Arm.KeyWs
public import VerifiedGarbage.Proof.Rsa.BoolNat
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Taint4
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.TrialTable
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Tactic.Set
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Instr
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Vals
import VerifiedGarbage.Proof.Dsa.Generation.Trial
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St
import VerifiedGarbage.Proof.RsaKeyGen.Table
import VerifiedGarbage.Proof.RsaKeyGen.TrialMath
meta import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
meta import VerifiedGarbage.Proof.Dsa.Arm.Prime.St
meta import VerifiedGarbage.Proof.Framework.Arm.TaintSym
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-! # A candidate on ARMv7: trial division (`trial_vp`)

From `S1`: trial division by the primes of the read-only table (`trialLoop_ok`,
as RSA's key generation proves it), and the header word `sTr :=` whether one divides `c`, which is
`obviouslyComposite` (`trialAny_eq`): the stage `S2`, with Z iff not.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Impl.RsaKeyGen VG.Proof.RsaKeyGen
open VG.Proof.Rsa (b2n)
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.RsaKeyGen.Arm
open VG.Proof.RsaKeyGen.Arm.Cand (Wf TO nT tr trialLoop_ok trial_taint stride_count)

section
variable {P : CP}

/-- `c`'s low `W − 2` words are `c`. -/
theorem val32_c {σ s : State} {A : Nat → Nat} {live : List Nat} {V : Nat → Nat} {ls : List Nat}
    (h : KS P σ A live V ls s) (hc : aC ∈ live) (hA : A aC = cv P σ) :
    val32 s.mem (State.addr P.B) (arr P.W aC) (P.W - 2) = cv P σ := by
  have pre := h.pre
  have e := h.arrs aC hc
  rw [hA] at e
  have hW := pre.W_eq
  have hL := pre.L_eq
  have hcv := (cv_shape (σ := σ) pre).2.2
  have ap := val32_append s.mem (State.addr P.B) (arr P.W aC) (P.W - 2) 2
  rw [show P.W - 2 + 2 = P.W by omega_arith] at ap
  simp only [num] at e
  have lo := val32_lt s.mem (State.addr P.B) (arr P.W aC) (P.W - 2)
  have p : 2 ^ (8 * P.L) = 2 ^ (32 * (P.W - 2)) := by congr 1; omega_arith
  rw [p] at hcv
  rw [e] at ap
  generalize val32 s.mem (State.addr P.B) (arr P.W aC) (P.W - 2) = x at *
  generalize val32 s.mem (State.addr P.B) (arr P.W aC + 4 * (P.W - 2)) 2 = y at *
  have : y = 0 := by
    by_contra hy
    have : 2 ^ (32 * (P.W - 2)) * 1 ≤ 2 ^ (32 * (P.W - 2)) * y := Nat.mul_le_mul_left _ (by omega_arith)
    omega_arith
  subst this; omega_arith

theorem compv_eq {σ : State} (pre : In P σ) :
    tr (2 * nT P.W) (cv P σ) = compv P σ := by
  have hW := pre.W_eq
  have hw := pre.w4
  have hL := pre.L_eq
  have sz := pre.sizes
  have h8 : 8161 < cv P σ := by
    have := (cv_shape (σ := σ) pre).2.1
    have : 2 ^ 14 ≤ 2 ^ (P.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega_arith)
    omega_arith
  have hpol : 1024 < P.bits ↔ 16 < P.w := by
    have hw' : P.w = Impl.Dsa.Arm.ProbablePrime.words P.bits := by have := pre.L; simp only [CP.w]; omega_arith
    rw [hw']; exact VG.Proof.Dsa.Generation.trial_policy pre.bits
  have e := VG.Proof.Dsa.Generation.trialAny_dsa (w := P.w) h8 hpol
  unfold compv
  rw [← e]
  unfold tr trialAny nT
  by_cases h : 17 ≤ P.w
  · rw [ite_eq_left (show 35 ≤ P.W by omega_arith), ite_eq_left h]
  · rw [ite_eq_right (show ¬ 35 ≤ P.W by omega_arith), ite_eq_right h]

/-- `str r, [r8, #d]` of a header word `d` while `r9` is in other use. -/
theorem KS.strF {σ s : State} {A : Nat → Nat} {live ls : List Nat} {V : Nat → Nat} {d : Nat} (h : KS P σ A live V ls s)
    (hw : Wf s P.B P.Z P.W nArr) (hd : LsOk d) {r : Reg} {rest : List Instr} {Q : State → Prop}
    (k : ∀ t, KS P σ A live (upd V d (s.gpr r).toNat) (d :: ls) t → Mupd s t
      (s.mem.writeW (off (State.addr P.B) d) (s.gpr r)) → WP isa (.block rest) t Q) :
    WP isa (.block (.str r .r8 d :: rest)) s Q := by
  have hf := hw.fits
  have hn := hw.nowrap
  have h1 := hd.1
  simp only [arr, hdr] at hf h1
  refine wp_str (by omega_arith) (by rw [hw.r8]; exact VG.Arm.addr_add (by omega_arith))
    ⟨_, hw.writable, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩ fun t m => ?_
  have kt : Keep P.B P.W [] [d] s.mem t.mem := by
    rw [m.mem]; exact keep_write _ _ (by simp) (by omega_arith)
  exact k t (h.slot1 kt hd m.sp m.rd m.wr (by rw [m.mem, slot_write_self])) m

theorem trial_vp {E : State → Prop} {base : BitVec 32}
    (hread : ∀ σ s, S1 P E σ s → TrialTable.Ready base s.rd s.mem) :
    VP (fun σ s => S1 P E σ s ∧ s.syms trialSym = base) (seqs trial)
      (fun σ s => S2 P E σ s ∧ s.z = decide (V2 P σ sTr = 0)) := by
  obtain ⟨cert, ok⟩ := trial_taint
  refine VP.of_ct (fun _ _ => RelCT.taint (A := taintSym [trialSym]) (Taint.ofRegs [.r7, .r8, .r9]) ?_ ok) ?_
  · intro s t ⟨⟨hs, a⟩, ⟨ht, b⟩⟩
    refine ⟨Taint.agree_ofRegs ?_, ?_⟩
    · have ws := hs.2.2; have wt := ht.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl)
      · rw [ws.r7, wt.r7]
      · rw [ws.r8, wt.r8]
      · rw [ws.r9, wt.r9]
    · intro n hn
      rw [List.mem_singleton.mp hn, a, b]
  · intro σ s ⟨hs, sym⟩
    have tab := hread σ s hs
    obtain ⟨e, h, hw⟩ := hs
    have pre := h.pre
    have wge := pre.wge
    have hW := pre.W_eq
    have hfit := pre.fits
    have hc := val32_c h (by simp) (by simp (config := {decide := true}) only [A0, upd, ↓reduceIte])
    have hw32 : P.W < 2 ^ 32 := by have := pre.wle; omega_arith
    refine WP.seq (VG.Arm.WP.mono_syms (TrialTable.init_ok hw32 hw.r9) ?_)
    intro u ⟨k, mem, lr, flag⟩ syms
    let v := u.setReg .r12 (u.syms trialSym)
    have wr := Upd.setReg u .r12 (u.syms trialSym)
    have kr := wr.rest (ws := [.r12]) (by simp)
    have hsym : v.gpr .r12 = base := by rw [wr.gpr, syms, sym]
    refine WP.seq (VG.Proof.X25519.Arm.WP.cons (exec_adrSym (s := u)) (WP.block_nil ?_))
    have to0 : TO P.B base P.Z P.W s.mem v 0 v :=
      ⟨((Wf.of_ws hw).rest k).rest kr, wr.mem.trans mem, Rest.refl _ _,
        hsym.trans (BitVec.add_zero base).symm,
        by rw [kr.gpr _ (by decide), lr, Nat.sub_zero]; rfl,
        by rw [kr.gpr _ (by decide), flag]; rfl⟩
    have read j (hj : j < nT P.W) : j < 512 := by simp only [nT] at hj; split at hj <;> omega_arith
    have tab' j (hj : j < nT P.W) :
        InRegions (v.rd ++ v.wr) (State.addr (base + BitVec.ofNat 32 (4 * j))) 4 ∧
        s.mem.readW (State.addr (base + BitVec.ofNat 32 (4 * j))) 32 = BitVec.ofNat 32 (tabWord32 j) :=
      ⟨by rw [kr.rd, k.rd]; exact tab.read (read j hj), tab.value j (read j hj)⟩
    refine WP.seq (WP.mono (trialLoop_ok to0 wge (by omega_arith) hfit tab') fun s10 t10 => ?_)
    obtain ⟨hw10, m10, k10, -, -, r1110⟩ := t10
    have h10 : KS P σ (A0 P σ) L1 (V1 P σ) [sUsed] s10 :=
      h.of_rest ((k.mono (by simp)).trans ((kr.mono (by simp)).trans k10)) m10
    rw [hc] at r1110
    refine h10.strF hw10 (d := sTr) (by decide) fun s11 h11 m11 => ?_
    refine wp_mov (op2_reg _ _) fun s12 u12 => wp_mov (op2_lsr (by decide)) fun s13 u13 =>
      wp_dp (op2_imm (by decide)) fun s14 u14 => ?_
    have k14 : Rest [.r1, .r9] s11 s14 := (u12.rest (by simp)).trans ((u13.rest (by simp)).trans (u14.rest (by simp)))
    have m14 : s14.mem = s11.mem := by rw [u14.mem, u13.mem, u12.mem]
    have h14 := h11.of_rest k14 m14
    have hw14 : Ws s14 P.B P.Z P.W nArr := by
      refine ((hw10.rest (m11.rest [])).rest k14).ws ?_
      rw [u14.gpr, dpVal, u13.gpr, u12.other _ (by decide), m11.gpr, hw10.r7]
      exact stride_count hw10.wle (k := 2) (by omega_arith)
    refine wp_cmp (op2_imm (by decide)) fun t f z => WP.block_nil ?_
    have v : (s10.gpr .r9).toNat = b2n (compv P σ) := by
      rw [r1110, compv_eq pre, ofNat_toNat_lt (VG.Proof.RsaKeyGen.Arm.Key.b2n_lt _)]
    refine ⟨⟨e, (h14.of_rest (f.rest []) f.mem).mono (fun j hj => ⟨hj, rfl⟩) fun d hd => ⟨?_, ?_⟩,
      hw14.of (by rw [f.gpr]) (by rw [f.gpr]) (by rw [f.gpr]) f.wr⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rw [upd_self, v]; simp only [V2, upd_self]
      · rw [upd_ne _ _ (by decide)]; simp (config := {decide := true}) only [V2, upd, ↓reduceIte]
    · rw [z, u14.other _ (by decide), u13.other _ (by decide), u12.gpr, m11.gpr, r1110, compv_eq pre]
      simp only [V2, upd_self]
      cases compv P σ <;> decide

end

end VG.Proof.Dsa.Arm.Prime
