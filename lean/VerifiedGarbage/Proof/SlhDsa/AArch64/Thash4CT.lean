module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Correct
public import VerifiedGarbage.Proof.Framework.AArch64.RelCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Lit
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
vector registers) handles both pair layouts. For the three-state call,
which spills and restores public pointers through memory, we use its
relational proof and the pointer equalities from the loop invariant.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4

open VG VG.AArch64

open VG.Impl.SlhDsa.AArch64.Thash4
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint rel_ite ct_of)
open VG.Proof.Sha3.AArch64 (eval_zero eval_nonzero)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (call_relCT call_keep)

theorem taint (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool)
    (hp : hybrid sha3 apple two = false) :
    ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
      (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple two) h).isSome = true := by
  rcases hn with rfl | rfl | rfl <;> cases apple <;> cases sha3 <;> cases two <;> first | contradiction | exact ⟨_, by taint_decide⟩

theorem pairs_ct (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool)
    (hp : hybrid sha3 apple two = false) :
    ConstantTime isa (thash4Contract shakeFam n).pre (thash4Contract shakeFam n).pub (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple two) :=
  Taint.constantTime_of_exists (A := VectorTaint.taint) (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ h => ⟨⟨h.2.2.2.2.2, fun r hr => by
      simp only [VectorTaint.ofRegs, Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2.1⟩, fun v hv => by simp [VectorTaint.ofRegs] at hv⟩) (taint n hn sha3 apple two hp)

variable {n : Nat} {σ τ s t : State}

theorem last_ct (hsp : s.sp = t.sp) (h19 : s.gpr .x19 = t.gpr .x19) :
    RelCT isa (Eq2 s t) lastState TT := by
  refine RelCT.taint (A := VectorTaint.taint) (VectorTaint.ofRegs [.x19]) ?_ (by taint_decide)
  rintro a b ⟨rfl, rfl⟩
  exact ⟨⟨hsp, fun r h => by rw [List.mem_singleton.mp (Taint.mem_ofRegs.mp h), h19]⟩,
    fun _ h => absurd (RegSet.mem_ofList.mp h) List.not_mem_nil⟩

abbrev Public (n : Nat) (σ τ : State) := (thash4Contract shakeFam n).pub σ τ

theorem perm_ct (hp : Thash4Pre shakeFam n σ) (hq : Thash4Pre shakeFam n τ) (pub : Public n σ τ)
    (ws : s.wr = σ.wr) (wt : t.wr = τ.wr) (ps : s.sp = σ.sp) (pt : t.sp = τ.sp)
    (xs : s.gpr .x19 = W σ) (xt : t.gpr .x19 = W τ)
    {X Y : Nat → KState} (ls : St4 true s.mem (W σ) X) (lt : St4 true t.mem (W τ) Y) :
    RelCT isa (Eq2 s t) permThree TT := by
  have a := three_pre hp ws xs ps
  have b := three_pre hq wt xt pt
  have ew : W σ = W τ := pub.2.2.2.2.1
  have sp : s.sp = t.sp := ps.trans (pub.2.2.2.2.2.trans pt.symm)
  have b' := b
  rw [← ew] at b'
  refine rel_seq (call_relCT (sha3 := true) a b' (by decide) (by decide) (by decide) (by decide) sp
    ⟨_, by taint_decide⟩ ⟨_, by taint_decide⟩)
    (call_keep a (by decide) (by decide) (by decide) (by decide) (by decide) (three_of_st4 ls).1)
    (call_keep b (by decide) (by decide) (by decide) (by decide) (by decide) (three_of_st4 lt).1)
    fun u v hu hv => last_ct (by rw [hu.1.sp, hv.1.sp, sp])
      (by rw [hu.1.gpr _ (by decide), hv.1.gpr _ (by decide), xs, xt, ew])

theorem ptr_eq (pub : Public n σ τ) (hs : ∀ k < 4, s.gpr (lanePtr k) = laneP σ k)
    (ht : ∀ k < 4, t.gpr (lanePtr k) = laneP τ k) (k : Nat) (hk : k < 4) :
    s.gpr (lanePtr k) = t.gpr (lanePtr k) := by
  rw [hs k hk, ht k hk, laneP, laneP, inp, inp, str, str, pub.1, pub.2.1]

theorem body_ct (hp : Thash4Pre shakeFam n σ) (hq : Thash4Pre shakeFam n τ) (pub : Public n σ τ)
    {w : Nat} (hw : w + 1 ≤ nw σ) (hs : Inv true false σ w s) (ht : Inv true false τ w t) :
    RelCT isa (Eq2 s t) (body true false false) TT := by
  have ew : W σ = W τ := pub.2.2.2.2.1
  have en : nw σ = nw τ := by unfold nw L; rw [pub.2.2.1]
  have sp : s.sp = t.sp := hs.sp.trans (pub.2.2.2.2.2.trans ht.sp.symm)
  refine rel_seq (rel_taint [.x19, .x20, .x21, .x22, .x23, .x24, .x26] sp ?_ ⟨_, by taint_decide⟩)
    (row_ok false hp hw hs) (row_ok false hq (en ▸ hw) ht) ?_
  · simp only [List.forall_mem_cons, List.mem_nil_iff, false_imp_iff, implies_true, and_true]
    exact ⟨by rw [hs.x19, ht.x19, ew], ptr_eq pub hs.ptr ht.ptr 0 (by decide), ptr_eq pub hs.ptr ht.ptr 1 (by decide),
      ptr_eq pub hs.ptr ht.ptr 2 (by decide), ptr_eq pub hs.ptr ht.ptr 3 (by decide), by rw [hs.pos, ht.pos],
      by rw [hs.row, ht.row, ew]⟩
  intro u v hu hv
  have sp' : u.sp = v.sp := hu.sp.trans (pub.2.2.2.2.2.trans hv.sp.symm)
  refine rel_ite (eval_zero u .x27) (by rw [show isa.eval (.zero .x .x27) v = _ from eval_zero v .x27, hu.cnt, hv.cnt])
    (fun _ => ?_) (fun _ => rel_taint [] sp' (by simp) ⟨.block [], by decide⟩)
  refine rel_seq (perm_ct hp hq pub hu.wr hv.wr hu.sp hv.sp hu.x19 hv.x19 hu.st hv.st)
    (permThree_ok hp hu.wr hu.x19 hu.st hu.sp) (permThree_ok hq hv.wr hv.x19 hv.st hv.sp)
    fun a b ⟨_, _, _, _, pa, _, _⟩ ⟨_, _, _, _, pb, _, _⟩ =>
      rel_taint [] (by rw [pa, pb, sp']) (by simp) ⟨.block [], by decide⟩

theorem loop_ct (hp : Thash4Pre shakeFam n σ) (hq : Thash4Pre shakeFam n τ) (pub : Public n σ τ)
    (hs : Inv true false σ 0 s) (ht : Inv true false τ 0 t) :
    RelCT isa (Eq2 s t) (.loop (body true false false) (.nonzero .x .x25)) TT := by
  have hL := len_eq hp
  have h0 : 0 < L σ := hp.len_pos
  have el : L σ = L τ := by unfold L; rw [pub.2.2.1]
  have en : nw σ = nw τ := by unfold nw; rw [el]
  let I := fun (m : Nat) (a b : State) =>
    ∃ w, m = nw σ - w ∧ w + 1 ≤ nw σ ∧ Inv true false σ w a ∧ Inv true false τ w b
  refine (RelCT.loop (M := isa) (body := body true false false) (c := .nonzero .x .x25) (Q := TT)
    I ?_ (nw σ)).mono (fun a b h => by
      obtain ⟨rfl, rfl⟩ := h; exact ⟨0, rfl, by omega_using [hL, h0], hs, ht⟩) (fun _ _ h => h)
  rintro m a b ta tb u v ⟨w, rfl, hw, ha, hb⟩ ea eb
  have h := (body_ct hp hq pub hw ha hb).wp (F₁ := Inv true false σ (w + 1)) (F₂ := Inv true false τ (w + 1))
    (fun x y h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨body_ok false hp true false hw ha, body_ok false hq true false (en ▸ hw) hb⟩)
  obtain ⟨e, _, hu, hv⟩ := h a b ta tb u v ⟨rfl, rfl⟩ ea eb
  refine ⟨e, ?_, fun _ => trivial, fun hcont => ?_⟩
  · rw [show isa.eval (.nonzero .x .x25) u = _ from eval_nonzero u .x25,
      show isa.eval (.nonzero .x .x25) v = _ from eval_nonzero v .x25, hu.left, hv.left, el]
  · have hne : w + 1 ≠ nw σ := by
      intro he
      rw [show isa.eval (.nonzero .x .x25) u = _ from eval_nonzero u .x25, hu.left,
        show L σ - 8 * (w + 1) = 0 by omega_using [he, hL]] at hcont
      contradiction
    exact ⟨_, by omega_using [hw, hne], w + 1, rfl, by omega_using [hw, hne], hu, hv⟩

theorem extract_ct (hn : n = 16 ∨ n = 24 ∨ n = 32) (sp : s.sp = t.sp)
    (hr : ∀ r ∈ [Reg.x19, .x20, .x21, .x22, .x23], s.gpr r = t.gpr r) :
    RelCT isa (Eq2 s t) (.block (extract true n ++ restore)) TT := by
  rcases hn with rfl | rfl | rfl <;> exact rel_taint _ sp hr ⟨_, by taint_decide⟩

theorem hybrid_ct (hn : n = 16 ∨ n = 24 ∨ n = 32) (hp : Thash4Pre shakeFam n σ) (hq : Thash4Pre shakeFam n τ)
    (pub : Public n σ τ) : RelCT isa (Eq2 σ τ) (thash4 n true false false) TT := by
  have ew : W σ = W τ := pub.2.2.2.2.1
  have sp := pub.2.2.2.2.2
  have en : nw σ = nw τ := by unfold nw L; rw [pub.2.2.1]
  refine rel_seq (rel_taint [.x0, .x1, .x2, .x4] sp (by
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_imp_iff, implies_true, and_true]
    exact ⟨pub.1, pub.2.1, pub.2.2.1, ew⟩) ⟨_, by taint_decide⟩)
    (pro_ok true false hp) (pro_ok true false hq) fun a b ha hb => ?_
  refine rel_seq (loop_ct hp hq pub ha hb) (loop_ok false hp true false ha) (loop_ok false hq true false hb)
    fun u v hu hv => ?_
  refine rel_seq (rel_taint [.x19, .x26] (by rw [hu.sp, hv.sp, sp]) (by
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_imp_iff, implies_true, and_true]
    exact ⟨by rw [hu.x19, hv.x19, ew], by rw [hu.row, hv.row, ew, en]⟩) ⟨_, by taint_decide⟩)
    (pad_ok false hp hu) (pad_ok false hq hv) fun x y hx hy => ?_
  refine rel_seq (perm_ct hp hq pub hx.wr hy.wr hx.sp hy.sp hx.x19 hy.x19 hx.st hy.st)
    (permThree_ok hp hx.wr hx.x19 hx.st hx.sp) (permThree_ok hq hy.wr hy.x19 hy.st hy.sp)
    fun c d ⟨_, _, _, _, pc, gc, _⟩ ⟨_, _, _, _, pd, gd, _⟩ =>
      extract_ct hn (by rw [pc, pd, hx.sp, hy.sp, sp]) ?_
  intro r hr
  have hvol : r ∉ volatile := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [gc r hvol, gd r hvol]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [hx.x19, hy.x19, ew]
  · exact ptr_eq pub hx.ptr hy.ptr 0 (by decide)
  · exact ptr_eq pub hx.ptr hy.ptr 1 (by decide)
  · exact ptr_eq pub hx.ptr hy.ptr 2 (by decide)
  · exact ptr_eq pub hx.ptr hy.ptr 3 (by decide)

theorem ct (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool) :
    ConstantTime isa (thash4Contract shakeFam n).pre (thash4Contract shakeFam n).pub (thash4 n sha3 apple two) := by
  cases h : hybrid sha3 apple two
  · exact pairs_ct n hn sha3 apple two h
  · simp only [hybrid, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ct_of fun _ _ hp hq pub => hybrid_ct hn hp hq pub

end VG.Proof.SlhDsa.AArch64.Thash4
