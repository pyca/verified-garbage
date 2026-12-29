module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Block
public import VerifiedGarbage.Proof.Framework.AArch64.RelCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Lit
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint

-- separate module: the constant-time checks use the public pointer invariants from correctness.

/-!
# SLH-DSA on AArch64: `thash4`, constant time

The taint analysis of the vector registers (`VectorTaint`, which follows the
public registers the two-way permutation in general registers keeps in
vector registers) checks the code for messages of any length (`general_ct`).
That for messages of one block keeps pointers and the length in memory, beside
the states, so its proof relates two runs piece by piece, with the invariants of
its correctness (`block_ct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4

open VG VG.AArch64

open VG.Impl.SlhDsa.AArch64.Thash4
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint rel_ite ct_of)
open VG.Proof.Sha3.AArch64 (eval_zero)

theorem taint (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
      (Impl.SlhDsa.AArch64.Thash4.general n sha3 apple two) h).isSome = true := by
  rcases hn with rfl | rfl | rfl <;> cases apple <;> cases sha3 <;> cases two <;> exact ⟨_, by taint_decide⟩

theorem general_ct (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool) :
    ConstantTime isa (thash4Contract shakeFam n).pre (thash4Contract shakeFam n).pub (Impl.SlhDsa.AArch64.Thash4.general n sha3 apple two) :=
  Taint.constantTime_of_exists (A := VectorTaint.taint) (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ h => ⟨⟨h.2.2.2.2.2, fun r hr => by
      simp only [VectorTaint.ofRegs, Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2.1⟩, fun v hv => by simp [VectorTaint.ofRegs] at hv⟩) (taint n hn sha3 apple two)

variable {n w : Nat} {σ τ s t : State}

/-! ## Messages of one block -/

section
open VG.Impl.SlhDsa.AArch64.Thash4Block
open VG.Proof.SlhDsa.AArch64.Thash4Block
open VG.Impl.Sha3.AArch64.Scalar (lreg)

abbrev Public (n : Nat) (σ τ : State) := (thash4Contract shakeFam n).pub σ τ

theorem laneP_eq (pub : Public n σ τ) (k : Nat) : laneP σ k = laneP τ k := by
  rw [laneP, laneP, inp, inp, str, str, pub.1, pub.2.1]

theorem step_ct (H : Hyp n w σ) (K : Hyp n w τ) (pub : Public n σ τ) {h : Nat} (hh : h < 2)
    (hs : Mid σ n w h h s) (ht : Mid τ n w h h t) : RelCT isa (Eq2 s t) (step n) TT := by
  have ew : W σ = W τ := pub.2.2.2.2.1
  have sp : σ.sp = τ.sp := pub.2.2.2.2.2
  have hn := H.hn
  have ms : ∀ {a b : State} {c d : Nat}, Mid σ n w h c a → Mid τ n w h d b → a.sp = b.sp ∧ a.gpr .x17 = b.gpr .x17 := fun ha hb =>
    ⟨by rw [ha.sp, hb.sp, sp], by rw [ha.x17, hb.x17, ew]⟩
  refine rel_seq (rel_taint [.x17] (ms hs ht).1 (by simp [(ms hs ht).2]) ⟨_, by taint_decide⟩) (half_ok H hh hs) (half_ok K hh ht) fun a b ha hb => ?_
  have m := ms ha.mid hb.mid
  refine rel_seq (rel_taint [.x16, .x17] m.1 (by simp [m.2, ha.x16, hb.x16, laneP_eq pub]) (by
    rcases hn with rfl | rfl <;> exact ⟨_, by taint_decide⟩)) (third_ok H hh ha) (third_ok K hh hb) fun a b ha hb => ?_
  have m := ms ha.mid hb.mid
  have r16 : ∀ r ∈ [Reg.x16], a.gpr r = b.gpr r := by simp [ha.x16, hb.x16, laneP_eq pub]
  refine rel_seq (rel_ite (b := decide (w = short n)) (by
      rw [show isa.eval (.zero .x (lreg 16)) a = _ from eval_zero a (lreg 16), ha.len, len_zero H]) (by
      rw [show isa.eval (.zero .x (lreg 16)) b = _ from eval_zero b (lreg 16), hb.len, len_zero H])
      (fun _ => by rcases hn with rfl | rfl <;> exact rel_taint [.x16] m.1 r16 ⟨_, by taint_decide⟩)
      (fun _ => by rcases hn with rfl | rfl <;> exact rel_taint [.x16] m.1 r16 ⟨_, by taint_decide⟩))
    (choose_ok H hh ha) (choose_ok K hh hb) fun a b ha hb => ?_
  have m := ms ha.mid hb.mid
  refine rel_seq (Proof.Sha3.AArch64.Hybrid.Half.call_rel (ha.arg H) (ew ▸ hb.arg K) m.1 (by rw [ha.flag, ew, hb.flag]))
    (call_mid H hh ha) (call_mid K hh hb) fun a b ha hb => ?_
  have m := ms ha.mid hb.mid
  refine rel_seq (rel_taint [.x17] m.1 (by simp [m.2]) ⟨_, by taint_decide⟩) (back_ok H ha) (back_ok K hb) fun a b ha hb => ?_
  have m := ms ha.1.mid hb.1.mid
  rcases hn with rfl | rfl <;>
    exact rel_taint [.x16, .x17] m.1 (by simp [m.2, ha.2, hb.2, laneP_eq pub]) ⟨_, by taint_decide⟩

theorem loop_ct (H : Hyp n w σ) (K : Hyp n w τ) (pub : Public n σ τ) (hs : Mid σ n w 0 0 s) (ht : Mid τ n w 0 0 t) :
    RelCT isa (Eq2 s t) (.loop (step n) (.zero .x .x16)) TT := by
  let I := fun (m : Nat) (a b : State) => ∃ h < 2, m = 2 - h ∧ Mid σ n w h h a ∧ Mid τ n w h h b
  refine (RelCT.loop (M := isa) (body := step n) (c := .zero .x .x16) (Q := TT) I ?_ 2).mono (fun a b h => by
      obtain ⟨rfl, rfl⟩ := h; exact ⟨0, by decide, rfl, hs, ht⟩) (fun _ _ h => h)
  rintro m a b ta tb u v ⟨h, hh, rfl, ha, hb⟩ ea eb
  have g := (step_ct H K pub hh ha hb).wp
    (F₁ := fun x : State => Mid σ n w (h + 1) (h + 1) x ∧ x.gpr .x16 = BitVec.ofNat 64 h)
    (F₂ := fun x : State => Mid τ n w (h + 1) (h + 1) x ∧ x.gpr .x16 = BitVec.ofNat 64 h)
    (fun x y h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨step_ok H hh ha, step_ok K hh hb⟩)
  obtain ⟨e, _, hu, hv⟩ := g a b ta tb u v ⟨rfl, rfl⟩ ea eb
  refine ⟨e, by rw [again hh hu.2, again hh hv.2], fun _ => trivial, fun hc => ?_⟩
  rw [again hh hu.2, Option.some.injEq, decide_eq_true_eq] at hc
  subst hc
  exact ⟨1, by decide, 1, by decide, rfl, hu.1, hv.1⟩

theorem block_ct (H : Hyp n w σ) (K : Hyp n w τ) (pub : Public n σ τ) (hs : Picked σ n w s) (ht : Picked τ n w t) :
    RelCT isa (Eq2 s t) (code n) TT := by
  have ew : W σ = W τ := pub.2.2.2.2.1
  have sp : σ.sp = τ.sp := pub.2.2.2.2.2
  have hn := H.hn
  have g : ∀ r ∈ [Reg.x0, .x1, .x4], s.gpr r = t.gpr r := by
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hs.gpr _ (by decide) (by decide), ht.gpr _ (by decide) (by decide)]
    · exact pub.1
    · exact pub.2.1
    · exact ew
  refine rel_seq (rel_taint _ (by rw [hs.sp, ht.sp, sp]) g (by rcases hn with rfl | rfl <;> exact ⟨_, by taint_decide⟩))
    (enter_ok H hs) (enter_ok K ht) fun a b ha hb => ?_
  have r09 : ∀ r ∈ [Reg.x0, .x9], a.gpr r = b.gpr r := by simp [ha.x0, hb.x0, ha.x9, hb.x9, laneP_eq pub]
  have p : a.sp = b.sp := by rw [ha.sp, hb.sp, sp]
  refine rel_seq (rel_ite (b := decide (w = short n)) (by
      rw [show isa.eval (.zero .x .x13) a = _ from eval_zero a .x13, ha.x13, len_zero H]) (by
      rw [show isa.eval (.zero .x .x13) b = _ from eval_zero b .x13, hb.x13, len_zero H])
      (fun _ => by rcases hn with rfl | rfl <;> exact rel_taint _ p r09 ⟨_, by taint_decide⟩)
      (fun _ => by rcases hn with rfl | rfl <;> exact rel_taint _ p r09 ⟨_, by taint_decide⟩))
    (Thash4Block.pair_ok H ha) (Thash4Block.pair_ok K hb) fun a b ha hb => ?_
  refine rel_seq (rel_taint [] (by rw [ha.sp, hb.sp, sp]) (by simp) ⟨_, by taint_decide⟩) (Thash4Block.start_ok ha) (Thash4Block.start_ok hb)
    fun a b ha hb => ?_
  refine rel_seq (loop_ct H K pub ha hb) (Thash4Block.loop_ok H ha) (Thash4Block.loop_ok K hb) fun a b ha hb => ?_
  refine rel_seq (rel_taint [.x17] (by rw [ha.sp, hb.sp, sp]) (by simp [ha.x17, hb.x17, ew]) ⟨_, by taint_decide⟩)
    (lanes_ok H ha) (lanes_ok K hb) fun a b ha hb => ?_
  rcases hn with rfl | rfl <;>
    exact rel_taint [.x0, .x9, .x17] (by rw [ha.mid.sp, hb.mid.sp, sp])
      (by simp [ha.mid.x17, hb.mid.x17, ew, ha.x0, hb.x0, ha.x9, hb.x9, laneP_eq pub]) ⟨_, by taint_decide⟩

end

open VG.Proof.SlhDsa.AArch64.Thash4Block in
theorem ct (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool) :
    ConstantTime isa (thash4Contract shakeFam n).pre (thash4Contract shakeFam n).pub (thash4 n sha3 apple two) := by
  unfold thash4
  split
  · rename_i h
    obtain ⟨rfl, rfl, rfl, hn'⟩ := oneBlock_iff hn h
    refine ct_of fun σ τ hp hq pub => ?_
    have r2 : ∀ r ∈ [Reg.x2], σ.gpr r = τ.gpr r := by simp [pub.2.2.1]
    refine rel_seq (rel_taint _ pub.2.2.2.2.2 r2 (by rcases hn' with rfl | rfl <;> exact ⟨_, by taint_decide⟩))
      (pick_ok hp hn') (pick_ok hq hn') fun a b ha hb => ?_
    have e : a.gpr .x14 = b.gpr .x14 := by rw [ha.x14, hb.x14, pub.2.2.1]
    refine rel_ite (b := a.gpr .x14 == 0) (eval_zero a .x14) (by rw [e]; exact eval_zero b .x14) (fun hz => ?_) fun _ => ?_
    · have hz' : a.gpr .x14 = 0 := by simpa using hz
      obtain ⟨w, H, P⟩ := ha.block hz'
      obtain ⟨w', K, P'⟩ := hb.block (e ▸ hz')
      have : w = w' := by
        have h1 := H.len
        have h2 := K.len
        simp only [L] at h1 h2
        rw [pub.2.2.1] at h1; omega
      subst this
      exact block_ct H K pub P P'
    · have r : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4], a.gpr r = b.gpr r := by
        simp only [List.forall_mem_cons, List.mem_nil_iff, false_imp_iff, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ha.gpr _ (by decide) (by decide), hb.gpr _ (by decide) (by decide)]
        · exact pub.1
        · exact pub.2.1
        · exact pub.2.2.1
        · exact pub.2.2.2.1
        · exact pub.2.2.2.2.1
      exact rel_taint _ (by rw [ha.sp, hb.sp]; exact pub.2.2.2.2.2) r (by rcases hn' with rfl | rfl <;> exact ⟨_, by taint_decide⟩)
  · exact general_ct n hn sha3 apple two

end VG.Proof.SlhDsa.AArch64.Thash4
