module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Impl.MlKem.PPC64LE.Poly
public import VerifiedGarbage.Proof.MlKem.PolyContract
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.MlKem.Arith
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Impl.MlKem.PPC64LE.Poly
meta import VerifiedGarbage.Proof.MlKem.PolyContract
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.MlKem.Arith
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.PPC64LE.NttVBfly
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd

/-!
# ML-KEM on PPC64LE: `vg_mlkem_add` and `vg_mlkem_sub`

One symbolic execution of each loop body, a row of four coefficients, for
any pointers and any `Q` in `v0` (`vaddBody_ok`, `vsubBody_ok`); the loop
invariant says which rows of `f` are done (`Inv`); the arithmetic of a word
is `addW_eq` and `subW_eq`: `min(t, t - Q)` of `t < 2Q` is `t mod Q`
(`minW_eq`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Add

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem
open VG.Proof.MlKem.PPC64LE.VBfly (exec_vadd exec_vsub exec_vminu coeffAddr_add coeffAt_row)

/-! ## The words -/

/-- `min(t, t - Q)`, the word `vminuw` leaves of `t` and `t - Q`. -/
def minW (Q t : BitVec 32) : BitVec 32 := if t.toNat < (t - Q).toNat then t else t - Q

/-- `min(v, v - Q)` of a word below `2Q` is its remainder mod `Q`. -/
theorem minW_eq {Q v : BitVec 32} (hv : v.toNat < 2 * Q.toNat) :
    minW Q v = BitVec.ofNat 32 (v.toNat % Q.toNat) := by
  have hQ := Q.isLt
  have hV := v.isLt
  have hs : (v - Q).toNat = (2 ^ 32 - Q.toNat + v.toNat) % 2 ^ 32 := BitVec.toNat_sub v Q
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  unfold minW
  by_cases hl : v.toNat < Q.toNat
  · have : v.toNat < (v - Q).toNat := by rw [hs]; omega
    rw [ite_eq_left this, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hV]
  · have e : (v - Q).toNat = v.toNat - Q.toNat := by rw [hs]; omega
    have : ¬ v.toNat < (v - Q).toNat := by rw [e]; omega
    have m : v.toNat % Q.toNat = v.toNat - Q.toNat := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right this, e, m, Nat.mod_eq_of_lt (by omega)]

/-- The word `vg_mlkem_add`'s loop stores, from words `a` and `b`. -/
def addW (Q a b : BitVec 32) : BitVec 32 := minW Q (a + b)

/-- The word `vg_mlkem_sub`'s loop stores, from words `a` and `b`. -/
def subW (Q a b : BitVec 32) : BitVec 32 := minW Q (a + Q - b)

/-- The sum of two words below `Q ≤ 2³¹`, reduced. -/
theorem addW_eq {Q a b : BitVec 32} (hQ : Q.toNat ≤ 2 ^ 31) (ha : a.toNat < Q.toNat) (hb : b.toNat < Q.toNat) :
    addW Q a b = BitVec.ofNat 32 ((a.toNat + b.toNat) % Q.toNat) := by
  have e : (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [addW, minW_eq (by rw [e]; omega), e]

/-- The difference of two words below `Q ≤ 2³¹`, reduced. -/
theorem subW_eq {Q a b : BitVec 32} (hQ : Q.toNat ≤ 2 ^ 31) (ha : a.toNat < Q.toNat) (hb : b.toNat < Q.toNat) :
    subW Q a b = BitVec.ofNat 32 ((a.toNat + (Q.toNat - b.toNat)) % Q.toNat) := by
  have e : (a + Q - b).toNat = a.toNat + (Q.toNat - b.toNat) := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : a.toNat + Q.toNat < 2 ^ 32)]
    omega
  rw [subW, minW_eq (by rw [e]; omega), e]

/-! ## The loop bodies -/

/-- What an iteration of either loop does: it stores the row it leaves in `v6`. -/
structure Step (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.gpr .r3 + s.gpr .r5) 16 (swapDwords (s'.vpr .v6))
  r5 : s'.gpr .r5 = s.gpr .r5 + 16
  r10 : s'.gpr .r10 = s.gpr .r10 - 1
  g : ∀ r, r ≠ .r5 → r ≠ .r10 → s'.gpr r = s.gpr r
  v0 : s'.vpr .v0 = s.vpr .v0
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

/-- The rows of `f` and `g` an iteration reads. -/
abbrev rowF (s : State) : BitVec 128 := swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r5) 16)
abbrev rowG (s : State) : BitVec 128 := swapDwords (s.mem.read (s.gpr .r4 + s.gpr .r5) 16)

section
variable {s : State} {Q : BitVec 32} (hq : ∀ i < 4, vword (s.vpr .v0) i = Q)
  (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16)
  (ib : InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r5) 16) (oa : InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16)
include hq ia ib oa

theorem vaddBody_ok :
    WP isa (.block vaddBody) s fun s' =>
      Step s s' ∧ ∀ i < 4, vword (s'.vpr .v6) i = addW Q (vword (rowF s) i) (vword (rowG s) i) := by
  apply WP.of_runBlock
  simp only [vaddBody, vrows, vtail, List.cons_append, List.nil_append]
  rw [runBlock_cons, exec_lxvd2x .v6 .r3 .r5 s (by decide) ia, runStep_some, runBlock_cons,
    exec_lxvd2x .v7 .r4 .r5 _ (by decide) (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using ib), runStep_some,
    runBlock_cons, exec_vadd, runStep_some, runBlock_cons, exec_vsub, runStep_some, runBlock_cons, exec_vminu,
    runStep_some, runBlock_cons, exec_stxvd2x .v6 .r3 .r5 _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using oa),
    runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some, runBlock_cons,
    exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  refine ⟨_, rfl, ⟨?_, ?_, ?_, fun r h5 h10 => ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
  · simp only [RegUpd.mem_write, mem_writeV, gpr_writeV, vpr_write, vpr_writeV]
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, h5, h10, ite_false]
  · simp only [vpr_write, vpr_writeV, reduceCtorEq, ite_false]
  · simp only [RegUpd.rd_write, rd_writeV]
  · simp only [RegUpd.wr_write, wr_writeV]
  · simp only [RegUpd.sp_write, sp_writeV]
  · simp only [RegUpd.lr_write, lr_writeV]
  · simp only [vpr_write, vpr_writeV, reduceCtorEq, ite_true, ite_false, vword_ofVWords _ hi,
      hq i hi, mem_writeV, gpr_writeV]; rfl

theorem vsubBody_ok :
    WP isa (.block vsubBody) s fun s' =>
      Step s s' ∧ ∀ i < 4, vword (s'.vpr .v6) i = subW Q (vword (rowF s) i) (vword (rowG s) i) := by
  apply WP.of_runBlock
  simp only [vsubBody, vrows, vtail, List.cons_append, List.nil_append]
  rw [runBlock_cons, exec_lxvd2x .v6 .r3 .r5 s (by decide) ia, runStep_some, runBlock_cons,
    exec_lxvd2x .v7 .r4 .r5 _ (by decide) (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using ib), runStep_some,
    runBlock_cons, exec_vadd, runStep_some, runBlock_cons, exec_vsub, runStep_some, runBlock_cons, exec_vsub,
    runStep_some, runBlock_cons, exec_vminu, runStep_some, runBlock_cons,
    exec_stxvd2x .v6 .r3 .r5 _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using oa),
    runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some, runBlock_cons,
    exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  refine ⟨_, rfl, ⟨?_, ?_, ?_, fun r h5 h10 => ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
  · simp only [RegUpd.mem_write, mem_writeV, gpr_writeV, vpr_write, vpr_writeV]
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, h5, h10, ite_false]
  · simp only [vpr_write, vpr_writeV, reduceCtorEq, ite_false]
  · simp only [RegUpd.rd_write, rd_writeV]
  · simp only [RegUpd.wr_write, wr_writeV]
  · simp only [RegUpd.sp_write, sp_writeV]
  · simp only [RegUpd.lr_write, lr_writeV]
  · simp only [vpr_write, vpr_writeV, reduceCtorEq, ite_true, ite_false, vword_ofVWords _ hi,
      hq i hi, mem_writeV, gpr_writeV]; rfl

end

/-! ## The loop -/

section
variable (s₀ : State)

abbrev F : Addr := s₀.gpr .r3
abbrev G : Addr := s₀.gpr .r4

end

/-- Where the polynomials are, which is all the loop needs of them. -/
structure Lay (s₀ : State) : Prop where
  rd : s₀.rd = [polyRegion (G s₀)]
  wr : s₀.wr = [polyRegion (F s₀)]
  disj : (polyRegion (F s₀)).Disjoint (polyRegion (G s₀))
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64
  fitG : (G s₀).toNat + 1024 ≤ 2 ^ 64

/-- The precondition of both functions. -/
structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [polyRegion (G s₀)]
  wr : s₀.wr = [polyRegion (F s₀)]
  disj : (polyRegion (F s₀)).Disjoint (polyRegion (G s₀))
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64
  fitG : (G s₀).toNat + 1024 ≤ 2 ^ 64
  redF : Reduced s₀.mem (F s₀)
  redG : Reduced s₀.mem (G s₀)

theorem Pre.lay {s₀ : State} (hp : Pre s₀) : Lay s₀ := ⟨hp.rd, hp.wr, hp.disj, hp.fitF, hp.fitG⟩

/-- After `i` rows, coefficient `j` of `f` is `w` of the coefficients `j`
of `f` and `g` on entry when it is in the first `i` rows, with `Q` in every
word of `v0`. -/
structure Inv (Q : BitVec 32) (w : BitVec 32 → BitVec 32 → BitVec 32) (s₀ : State) (i : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = F s₀
  r4 : s.gpr .r4 = G s₀
  r5 : s.gpr .r5 = BitVec.ofNat 64 (16 * i)
  r10 : s.gpr .r10 = BitVec.ofNat 64 (64 - i)
  v0 : ∀ j < 4, vword (s.vpr .v0) j = Q
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  frame : Frame [polyRegion (F s₀)] s₀.mem s.mem
  coeff : ∀ j < 256, coeffAt s.mem (F s₀) j =
    if j < 4 * i then w (coeffAt s₀.mem (F s₀) j) (coeffAt s₀.mem (G s₀) j) else coeffAt s₀.mem (F s₀) j

theorem row_addr (p : Addr) (i : Nat) : p + BitVec.ofNat 64 (16 * i) = coeffAddr p (4 * i) := by
  rw [coeffAddr, ← Nat.mul_assoc]

/-- Word `e` of a row of `g`, which the loop does not write. -/
theorem rowG_word {Q : BitVec 32} {w : BitVec 32 → BitVec 32 → BitVec 32} {s₀ : State} (hp : Lay s₀) {i : Nat}
    (hi : i < 64) {s : State} (h : Inv Q w s₀ i s) {e : Nat} (he : e < 4) :
    vword (rowG s) e = coeffAt s₀.mem (G s₀) (4 * i + (e ^^^ 1)) := by
  have hk := xor1_lt he
  have fG := hp.fitG
  rw [rowG, h.r4, h.r5, row_addr, h.frame.read (r := polyRegion (G s₀))
      (Offset.contains_base _ (by omega) (by omega))
      (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.disj.symm) (by decide),
    vword_load _ _ he, coeffAddr_add]
  rfl

/-- Word `e` of a row of `f` not yet written. -/
theorem rowF_word {Q : BitVec 32} {w : BitVec 32 → BitVec 32 → BitVec 32} {s₀ : State} {i : Nat} (hi : i < 64)
    {s : State} (h : Inv Q w s₀ i s) {e : Nat} (he : e < 4) :
    vword (rowF s) e = coeffAt s₀.mem (F s₀) (4 * i + (e ^^^ 1)) := by
  have hk := xor1_lt he
  rw [rowF, h.r3, h.r5, row_addr, vword_load _ _ he, coeffAddr_add, ← coeffAt_eq,
    h.coeff _ (by omega), ite_eq_right (by omega)]

/-- One iteration. -/
theorem inv_step {Q : BitVec 32} {w : BitVec 32 → BitVec 32 → BitVec 32} {s₀ : State} (hp : Lay s₀) {i : Nat}
    (hi : i < 64) {s : State} (h : Inv Q w s₀ i s) {body : List Instr}
    (hb : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16 →
      InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r5) 16 → InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16 →
      WP isa (.block body) s fun s' =>
        Step s s' ∧ ∀ e < 4, vword (s'.vpr .v6) e = w (vword (rowF s) e) (vword (rowG s) e)) :
    WP isa (.block body) s fun s' => Inv Q w s₀ (i + 1) s' ∧ (s'.gpr .r10 != 0) = decide (i + 1 ≠ 64) := by
  have fF := hp.fitF
  have fG := hp.fitG
  have cF : (polyRegion (F s₀)).Contains (coeffAddr (F s₀) (4 * i)) 16 :=
    Offset.contains_base _ (by omega) (by omega)
  have cG : (polyRegion (G s₀)).Contains (coeffAddr (G s₀) (4 * i)) 16 :=
    Offset.contains_base _ (by omega) (by omega)
  have eF : s.gpr .r3 + s.gpr .r5 = coeffAddr (F s₀) (4 * i) := by rw [h.r3, h.r5, row_addr]
  have eG : s.gpr .r4 + s.gpr .r5 = coeffAddr (G s₀) (4 * i) := by rw [h.r4, h.r5, row_addr]
  refine WP.mono (hb ?_ ?_ ?_) fun s' ⟨st, hw⟩ => ⟨⟨?_, ?_, ?_, ?_, fun j hj => ?_, st.rd.trans h.rd,
    st.wr.trans h.wr, st.sp.trans h.sp, st.lr.trans h.lr, fun r hr => ?_, ?_, fun j hj => ?_⟩, ?_⟩
  · rw [h.rd, h.wr, hp.rd, hp.wr, eF]; exact ⟨_, by simp, cF⟩
  · rw [h.rd, h.wr, hp.rd, hp.wr, eG]; exact ⟨_, by simp, cG⟩
  · rw [h.wr, hp.wr, eF]; exact ⟨_, by simp, cF⟩
  · rw [st.g _ (by decide) (by decide), h.r3]
  · rw [st.g _ (by decide) (by decide), h.r4]
  · rw [st.r5, h.r5, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [st.r10, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
  · rw [st.v0]; exact h.v0 j hj
  · have : r ≠ .r5 ∧ r ≠ .r10 := by revert r hr; decide
    rw [st.g r this.1 this.2, h.pres r hr]
  · rw [st.mem, eF]
    exact h.frame.write (List.mem_singleton_self _) _ cF
  · rw [st.mem, eF, coeffAt_row _ _ _ _ hj (by omega), h.coeff j hj]
    by_cases hr : 4 * i ≤ j ∧ j < 4 * i + 4
    · have l := xor1_lt (e := j - 4 * i) (by omega)
      rw [ite_eq_left hr, ite_eq_left (by omega), hw _ l, rowF_word hi h l, rowG_word hp hi h l, xor1_xor1,
        Nat.add_sub_cancel' hr.1]
    · rw [ite_eq_right hr]
      by_cases hj' : j < 4 * i
      · rw [ite_eq_left hj', ite_eq_left (by omega)]
      · rw [ite_eq_right hj', ite_eq_right (by omega)]
  · rw [st.r10, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
    exact count_nz hi (by decide)

/-- The whole loop, from `Q` in `v0`. -/
theorem loop_ok {Q : BitVec 32} {w : BitVec 32 → BitVec 32 → BitVec 32} {s₀ s : State} (hp : Lay s₀)
    {body : List Instr} (h3 : s.gpr .r3 = F s₀) (h4 : s.gpr .r4 = G s₀) (hv : ∀ j < 4, vword (s.vpr .v0) j = Q)
    (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) (hsp : s.sp = s₀.sp) (hlr : s.lr = s₀.lr)
    (hpres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r) (hm : s.mem = s₀.mem)
    (hb : ∀ i < 64, ∀ s, Inv Q w s₀ i s → InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16 →
      InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r5) 16 → InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16 →
      WP isa (.block body) s fun s' =>
        Step s s' ∧ ∀ e < 4, vword (s'.vpr .v6) e = w (vword (rowF s) e) (vword (rowG s) e)) :
    WP isa (vloop body) s (Inv Q w s₀ 64) := by
  refine WP.seq (WP.cons (exec_li (by decide)) (WP.cons (exec_li (by decide)) (wp_nil ?_)))
  refine wp_loop_nz (Inv Q w s₀) (N := 64) (by decide)
    (fun i hi s h => inv_step hp hi h (hb i hi s h)) (fun _ h => h) ?_
  have n5 : ∀ r ∈ preserved, r ≠ .r5 ∧ r ≠ .r10 := by decide
  refine ⟨by simp [State.write, h3], by simp [State.write, h4], by simp [State.write], by simp [State.write],
    fun j hj => by simpa [State.write] using hv j hj, by simp [State.write, hrd], by simp [State.write, hwr],
    by simp [State.write, hsp], by simp [State.write, hlr], fun r hr => ?_, ?_, fun j _ => ?_⟩
  · simp [State.write, (n5 r hr).1, (n5 r hr).2, hpres r hr]
  · simp only [State.write, hm]; exact Frame.refl _ _
  · simp [State.write, hm]

/-- `q` in every word of `v0`. -/
theorem qWords_ok (s : State) :
    WP isa (.block qWords) s fun s' => (∀ j < 4, vword (s'.vpr .v0) j = 3329) ∧ s'.gpr = s.gpr ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.lr = s.lr := by
  apply WP.of_runBlock
  refine ⟨_, rfl, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vpr_writeV, ite_true, ite_false, reduceCtorEq]
    revert j; decide
  all_goals simp only [gpr_writeV, mem_writeV, rd_writeV, wr_writeV, sp_writeV, lr_writeV]

/-! ## Correctness -/

/-- What either function computes, from `w` of the coefficients. -/
theorem polyIs_of_inv {Q : BitVec 32} {w : BitVec 32 → BitVec 32 → BitVec 32} {s₀ s : State} {g : Poly}
    (h : Inv Q w s₀ 64 s)
    (hg : ∀ j < 256, w (coeffAt s₀.mem (F s₀) j) (coeffAt s₀.mem (G s₀) j) = BitVec.ofNat 32 (g[j]!).val) :
    PolyIs s.mem (F s₀) g :=
  polyIs_of_coeffAt fun j hj => by rw [h.coeff j hj, ite_eq_left (by omega), hg j hj]

theorem add_out {s₀ : State} (hp : Pre s₀) : ∀ j < 256,
    addW 3329 (coeffAt s₀.mem (F s₀) j) (coeffAt s₀.mem (G s₀) j) =
      BitVec.ofNat 32 ((add (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀)))[j]!).val := fun j hj => by
  rw [addW_eq (by decide) (hp.redF j hj) (hp.redG j hj), add_get _ _ hj, val_add', polyAt_val hp.redF hj,
    polyAt_val hp.redG hj]
  rfl

theorem sub_out {s₀ : State} (hp : Pre s₀) : ∀ j < 256,
    subW 3329 (coeffAt s₀.mem (F s₀) j) (coeffAt s₀.mem (G s₀) j) =
      BitVec.ofNat 32 ((sub (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀)))[j]!).val := fun j hj => by
  rw [subW_eq (by decide) (hp.redF j hj) (hp.redG j hj), sub_get _ _ hj, val_sub', polyAt_val hp.redF hj,
    polyAt_val hp.redG hj]
  rfl

/-- `vg_mlkem_add`. -/
theorem add_ok {s₀ : State} (hp : Pre s₀) :
    WP isa Impl.MlKem.PPC64LE.add s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧
      s.lr = s₀.lr ∧ PolyIs s.mem (F s₀) (add (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀))) := by
  refine WP.seq (WP.mono (qWords_ok s₀) fun s ⟨hv, hg, hm, hrd, hwr, hsp, hlr⟩ => ?_)
  refine WP.mono (loop_ok hp.lay (by rw [hg]) (by rw [hg]) hv hrd hwr hsp hlr (fun r _ => by rw [hg]) hm
    fun i _ s h ia ib oa => vaddBody_ok h.v0 ia ib oa) fun s h => ⟨h.pres, h.sp, h.lr, polyIs_of_inv h (add_out hp)⟩

/-- `vg_mlkem_sub`. -/
theorem sub_ok {s₀ : State} (hp : Pre s₀) :
    WP isa Impl.MlKem.PPC64LE.sub s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧
      s.lr = s₀.lr ∧ PolyIs s.mem (F s₀) (sub (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀))) := by
  refine WP.seq (WP.mono (qWords_ok s₀) fun s ⟨hv, hg, hm, hrd, hwr, hsp, hlr⟩ => ?_)
  refine WP.mono (loop_ok hp.lay (by rw [hg]) (by rw [hg]) hv hrd hwr hsp hlr (fun r _ => by rw [hg]) hm
    fun i _ s h ia ib oa => vsubBody_ok h.v0 ia ib oa) fun s h => ⟨h.pres, h.sp, h.lr, polyIs_of_inv h (sub_out hp)⟩

/-! ## Verified -/

/-- The taint analysis, with the registers `rs` public. -/
theorem ctRegs {k : Contract isa} (rs : List Reg)
    (hpub : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (hsp : ∀ s₁ s₂, k.pub s₁ s₂ → s₁.sp = s₂.sp)
    {c : Prog isa} {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs rs) c hc).isSome = true) :
    ConstantTime isa k.pre k.pub c :=
  VG.Taint.constantTime (A := VG.PPC64LE.taint) (Taint.ofRegs rs)
    (fun s₁ s₂ _ _ hp => ⟨hsp s₁ s₂ hp, fun r hr => hpub s₁ s₂ hp r (Taint.mem_ofRegs.mp hr)⟩) h

end VG.Proof.MlKem.PPC64LE.Add
