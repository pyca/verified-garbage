module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
public import VerifiedGarbage.Proof.MlDsa.SmallContract
import VerifiedGarbage.Proof.MlDsa.SmallBits
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.YNttLay
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MlKem.X86_64.Rel
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
meta import VerifiedGarbage.Proof.MlDsa.SmallContract
meta import VerifiedGarbage.Proof.MlDsa.SmallBits
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Words
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.YNttLay
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-!
# ML-DSA on x86-64: `vg_mldsa_add_windows`

The AVX2 code and the SSE2 code are proven together: `Ln y` is the number of
128-bit lanes of a register of the code `addWindows y`, and `em_ok` says that
the code on registers does to each what its SSE2 code does.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.AddWindows

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Impl.MlDsa.X86_64.Arith.Small
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith.Lazy (dword_pminud)
open VG.Proof.MlDsa.Arith.Lazy (csubS csubS_toNat caddS)
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlKem.X86_64 (Keep XOnly XKeep YOnly ylanes yconst_ok ifp ifn GOnly add_ofNat_zero lane_setReg lane_setFlags xmm_setXmm
  wp_countdown ofNat64_beq_zero writesIn writesOnly_of ofNat64_pred read_zero WP.keep gprPreserved_of Rel2 relInv relStart taintRel)
open VG.Impl.MlKem.X86_64 (xb xmov toY yconst)
open VG.Spec.MlDsa (q n Poly Zq)
open VG.Proof.MlDsa (coeffAt winSum winByte sumNat WindowsPre)

/-! ## Registers of one or two lanes -/

/-- The 128-bit lanes of a register. -/
def Ln (y : Bool) : Nat := bif y then 2 else 1

theorem wid_eq (y : Bool) : wid y = 16 * Ln y := by cases y <;> rfl
theorem Ln_cases (y : Bool) : Ln y = 1 ∨ Ln y = 2 := by cases y <;> simp [Ln]
theorem Ln_le (y : Bool) : Ln y ≤ 2 := by cases y <;> decide

/-- Only the vector registers `rs` changed. -/
structure EOnly (y : Bool) (rs : List XReg) (s s' : State) : Prop extends XKeep s s' where
  lane : ∀ r ∉ rs, ∀ l < Ln y, s'.lane r l = s.lane r l

variable {y : Bool}

theorem EOnly.trans {rs rs' : List XReg} {s₁ s₂ s₃ : State} (h₁ : EOnly y rs s₁ s₂) (h₂ : EOnly y rs' s₂ s₃) :
    EOnly y (rs ++ rs') s₁ s₃ :=
  { toXKeep := h₁.toXKeep.trans h₂.toXKeep
    lane := fun r hr l hl => by
      rw [List.mem_append, not_or] at hr
      rw [h₂.lane r hr.2 l hl, h₁.lane r hr.1 l hl] }

theorem EOnly.mono {rs rs' : List XReg} {s s' : State} (h : EOnly y rs s s') (hs : ∀ r ∈ rs, r ∈ rs') :
    EOnly y rs' s s' := { toXKeep := h.toXKeep, lane := fun r hr => h.lane r fun h' => hr (hs r h') }

theorem EOnly.refl (rs : List XReg) (s : State) : EOnly y rs s s :=
  { toXKeep := XKeep.refl s, lane := fun _ _ _ _ => rfl }

/-- Whether the code is of SSE2 instructions on registers that act alike on any lane. -/
def sseOnly : List Instr → Bool
  | [] => true
  | .xop (.bin _ _ _) :: is => sseOnly is
  | .xop (.shift _ _ _) :: is => sseOnly is
  | _ => false

theorem proj0_setXmm (s : State) (d : XReg) (v : BitVec 128) : (s.setXmm d v).proj 0 = (s.proj 0).setXmm d v := by
  cases s
  simp only [State.proj, State.setXmm, State.lane, State.mk.injEq, and_true, true_and]
  funext r
  by_cases h : r = d <;> simp [h]

theorem sseOnly_ok : ∀ {is : List Instr}, sseOnly is = true → ∀ s : State,
    ∃ s', runBlock isa is s = some s' ∧ VKeep s s' ∧ runBlock isa is (s.proj 0) = some (s'.proj 0)
  | [], _, s => ⟨s, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  | i :: is, h, s => by
    unfold sseOnly at h
    split at h
    · rename_i e; cases e
    · rename_i op d a is' e
      cases e
      obtain ⟨s', e, k, p⟩ := sseOnly_ok h (s.setXmm d (op.eval (s.xmm d) (s.xmm a)))
      refine ⟨s', e, VKeep.trans (s₂ := s.setXmm d _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ k, ?_⟩
      rw [proj0_setXmm] at p
      exact p
    · rename_i op d a is' e
      cases e
      obtain ⟨s', e, k, p⟩ := sseOnly_ok h (s.setXmm d (op.eval (s.xmm d) a))
      refine ⟨s', e, VKeep.trans (s₂ := s.setXmm d _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ k, ?_⟩
      rw [proj0_setXmm] at p
      exact p
    · cases h

/-- Code on registers does to each lane what its SSE2 code does to the SSE registers. -/
theorem em_ok {is : List Instr} (h1 : laneSseBlock (toY is) = some is) (h2 : sseOnly is = true) {rs : List XReg}
    {s : State} {P : Nat → State → Prop}
    (hq : ∀ l < Ln y, WP isa (.block is) (s.proj l) fun t => P l t ∧ XOnly rs (s.proj l) t) :
    WP isa (.block (em y is)) s fun s' => (∀ l < Ln y, P l (s'.proj l)) ∧ EOnly y rs s s' := by
  cases y
  · obtain ⟨s', e, k, p⟩ := sseOnly_ok h2 s
    obtain ⟨t, et, qt⟩ := WP.runBlock_of (hq 0 (by decide))
    rw [p, Option.some.injEq] at et
    subst et
    refine WP.of_runBlock ⟨s', e, fun l hl => ?_, ⟨k.gpr, k.mem, k.rd, k.wr, k.mxcsr⟩, fun r hr l hl => ?_⟩
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]; exact qt.1
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]; exact qt.2.xmm r hr
  · exact WP.mono (ylanes h1 hq) fun s' ⟨p, o⟩ => ⟨p, o.toXKeep, o.lane⟩

/-- An operation with each lane of a load. -/
theorem opM_ok {op : XBinOp} {vop : VBinOp} (hv : vop.sse = op) {d : XReg} (hd : d ≠ .xmm13) {p : Reg} {o : Nat} {s : State}
    (h : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) (wid y)) :
    WP isa (.block (opM y op vop d (at_ p o))) s fun s' => (∀ l < Ln y, s'.lane d l =
      op.eval (s.lane d l) (s.mem.readW (s.gpr p + BitVec.ofNat 64 o + BitVec.ofNat 64 (16 * l)) 128)) ∧
      EOnly y [d, .xmm13] s s' := by
  subst hv
  cases y
  · have h' : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) 16 := h
    simp only [opM, Bool.cond_false, xb]
    vrund [h', hd, hd.symm]
    refine ⟨fun l hl => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr l hl => ?_⟩
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]
      simp only [State.lane, ite_true, xmm_setXmm, Nat.mul_zero, add_ofNat_zero]
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [State.lane, ite_true, xmm_setXmm, hr.1, hr.2, ite_false]
  · have h' : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) 32 := h
    refine WP.of_runBlock ?_
    simp only [opM, Bool.cond_true, runBlock_cons, runStep_some, runBlock_nil, exec, State.load256, ea_atD, h', ite_true,
      Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr l hl => ?_⟩
    · rw [State.lane_setV256, ifp rfl, ← MlKem.X86_64.lane_readW256 _ _ hl]
      rcases lane01 hl with rfl | rfl <;> rfl
    · rw [State.lane_setV256, ifn (fun e => hr (by rw [e]; simp))]

/-- A store of four coefficients from each lane. -/
theorem stV_ok {r : XReg} {p : Reg} {o j : Nat} {f : Addr} {s : State} (ha : s.gpr p + BitVec.ofNat 64 o = coeffAddr f j)
    (hj : j + 4 * Ln y ≤ 256) (hw : pR f ∈ s.wr) :
    WP isa (.block (stV y (at_ p o) r)) s fun s' =>
      (∀ i < 256, coeffAt s'.mem f i = if j ≤ i ∧ i < j + 4 * Ln y then dword (s.lane r ((i - j) / 4)) ((i - j) % 4)
        else coeffAt s.mem f i) ∧ Frame [pR f] s.mem s'.mem ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ x l, s'.lane x l = s.lane x l := by
  cases y
  · have h' : InRegions s.wr (coeffAddr f j) 16 := ⟨_, hw, pR_contains f hj⟩
    refine WP.of_runBlock ?_
    simp only [stV, Bool.cond_false, runBlock_cons, runStep_some, runBlock_nil, exec, State.store128, ea_atD, ha, h', ite_true,
      Option.some.injEq, exists_eq_left']
    refine ⟨fun i hi => ?_, (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (pR_contains f hj), trivial, trivial, trivial, fun _ _ => rfl⟩
    rw [coeffAt_write128 _ _ hj _ hi]
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    have h : j ≤ i ∧ i < j + 4 := h
    rw [show (i - j) / 4 = 0 by omega_using [h], show (i - j) % 4 = i - j by omega_using [h]]; rfl
  · have h' : InRegions s.wr (coeffAddr f j) 32 := ⟨_, hw, pR_contains32 f hj⟩
    refine WP.of_runBlock ?_
    simp only [stV, Bool.cond_true, runBlock_cons, runStep_some, runBlock_nil, exec, State.store256, ea_atD, ha, h', ite_true,
      Option.some.injEq, exists_eq_left']
    refine ⟨fun i hi => ?_, (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (pR_contains32 f hj), trivial, trivial, trivial, fun _ _ => rfl⟩
    rw [coeffAt_write256 _ _ hj _ hi]
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    have h : j ≤ i ∧ i < j + 8 := h
    rw [State.ymm, extract_ymm _ _ (by omega_using [h])]
    by_cases h4 : i - j < 4
    · rw [ifp h4, show (i - j) / 4 = 0 by omega_using [h4], show (i - j) % 4 = i - j by omega_using [h4]]; rfl
    · rw [ifn h4, show (i - j) / 4 = 1 by omega_using [h4, h], show (i - j) % 4 = i - j - 4 by omega_using [h4, h]]; rfl

/-- `v` in every doubleword. -/
theorem cst_ok (r : XReg) (v : BitVec 32) (s : State) :
    WP isa (.block (cst y r v)) s fun s' => (∀ l < Ln y, s'.lane r l = ofDwords v v v v) ∧
      Keep [.rax] s s' ∧ s'.mem = s.mem ∧ ∀ r' ≠ r, ∀ l < Ln y, s'.lane r' l = s.lane r' l := by
  cases y
  · refine WP.of_runBlock ?_
    simp only [cst, Bool.cond_false, runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, readSrc32, Option.map_some,
      Option.some.injEq, exists_eq_left', State.setReg32]
    refine ⟨fun l hl => ?_, ⟨fun r' hr' => ?_, rfl, rfl⟩, rfl, fun r' hr' l hl => ?_⟩
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]
      have e : dword ((0 : BitVec 64) ++ v.setWidth 64) 0 = v := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
        rw [BitVec.getLsbD_append, ifp (by omega_using [hi]), BitVec.getLsbD_setWidth]
        simp [show i < 64 by omega_using [hi]]
      simp only [State.lane, ite_true, RegUpd.xmm_setXmm_self, RegUpd.gpr_setReg_self]
      rw [shufDwords, show ((0 : BitVec 8).extractLsb' 0 2).toNat = 0 from rfl, show ((0 : BitVec 8).extractLsb' 2 2).toNat = 0 from rfl,
        show ((0 : BitVec 8).extractLsb' 4 2).toNat = 0 from rfl, show ((0 : BitVec 8).extractLsb' 6 2).toNat = 0 from rfl, e]
    · simp only [List.mem_singleton] at hr'
      simp only [RegUpd.gpr_setXmm, RegUpd.gpr_setReg_of_ne _ _ hr']
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]
      simp only [State.lane, ite_true, xmm_setXmm, hr', ite_false]; rfl
  · exact WP.mono (yconst_ok r v s) fun s' ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, h3, h5⟩

/-! ## The sums to the polynomial -/

/-- The constants: `q`, the even bytes' mask and the bias, in each lane. -/
structure Cn (y : Bool) (b : Nat) (s : State) : Prop where
  q : ∀ l < Ln y, s.lane .xmm15 l = qV
  m : ∀ l < Ln y, s.lane .xmm12 l = ofDwords 0x00ff00ff 0x00ff00ff 0x00ff00ff 0x00ff00ff
  b : ∀ l < Ln y, ∀ i < 4, (dword (s.lane .xmm14 l) i).toNat = b

theorem EOnly.cn {rs : List XReg} {b : Nat} {s s' : State} (h : EOnly y rs s s') (hc : Cn y b s)
    (hr : ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ rs) : Cn y b s' :=
  ⟨fun l hl => by rw [h.lane _ (hr _ (by simp)) l hl, hc.q l hl], fun l hl => by rw [h.lane _ (hr _ (by simp)) l hl, hc.m l hl],
    fun l hl => by rw [h.lane _ (hr _ (by simp)) l hl]; exact hc.b l hl⟩

/-- What the code computes of a coefficient `a`, a sum `x` and the bias. -/
theorem putD_toNat {a x b : BitVec 32} (ha : a.toNat < q) (hx : x.toNat ≤ 4096) (hb : b.toNat ≤ 4096) :
    (csubL (caddL (x + a - b))).toNat = (a.toNat + x.toNat + q - b.toNat) % q := by
  have e : (x + a - b).toNat = (x.toNat + a.toNat + 2 ^ 32 - b.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add]; rw [q_eq] at ha; omega_using [ha, hx, hb]
  have e2 : (caddL (x + a - b)).toNat = if b.toNat ≤ x.toNat + a.toNat then x.toNat + a.toNat - b.toNat else x.toNat + a.toNat + q - b.toNat := by
    rw [caddL_toNat, e]; rw [q_eq] at *
    split <;> split <;> omega_arith
  rw [csubL_toNat (by rw [e2]; rw [q_eq] at *; split <;> omega_arith), condSub, e2]; rw [q_eq] at *
  split <;> split <;> omega_arith

/-- What `fixq` computes of a doubleword. -/
def fixD (y : Bool) (d : BitVec 32) : BitVec 32 := bif y then csubS (caddS d) else csubL (caddL d)

theorem fixD_toNat {a x b : BitVec 32} (ha : a.toNat < q) (hx : x.toNat ≤ 4096) (hb : b.toNat ≤ 4096) :
    (fixD y (x + a - b)).toNat = (a.toNat + x.toNat + q - b.toNat) % q := by
  cases y
  · exact putD_toNat ha hx hb
  · have e : (x + a - b).toNat = (x.toNat + a.toNat + 2 ^ 32 - b.toNat) % 2 ^ 32 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add]; rw [q_eq] at ha; omega_using [ha, hx, hb]
    have e2 : (caddS (x + a - b)).toNat = if b.toNat ≤ x.toNat + a.toNat then x.toNat + a.toNat - b.toNat else x.toNat + a.toNat + q - b.toNat := by
      rw [caddS, apply_ite BitVec.toNat, BitVec.ult, BitVec.toNat_add, e]; rw [q_eq] at *
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat]
      split <;> split <;> omega_arith
    rw [fixD, Bool.cond_true, csubS_toNat (by rw [e2]; rw [q_eq] at *; split <;> omega_arith), e2]; rw [q_eq] at *
    split <;> omega_arith

/-- The registers that hold sums of coefficients. -/
abbrev outRegs : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7]

/-- The end of `put`, on registers. -/
abbrev putC (y : Bool) (r : XReg) : List Instr := xb .psubd r .xmm14 :: fixq y r

theorem lane_putC : ∀ y, ∀ r ∈ outRegs, laneSseBlock (toY (putC y r)) = some (putC y r) ∧ sseOnly (putC y r) = true := by
  decide +kernel

theorem putC_ok {r : XReg} (hr : r ∈ outRegs) {t : State} (hq : t.xmm .xmm15 = qV) :
    WP isa (.block (putC y r)) t fun t' => (∀ i < 4, dword (t'.xmm r) i = fixD y (dword (t.xmm r) i - dword (t.xmm .xmm14) i)) ∧
      XOnly [r, .xmm13] t t' := by
  have h3 : r ≠ .xmm13 := by rintro rfl; simp at hr
  have h4 : r ≠ .xmm14 := by rintro rfl; simp at hr
  have h5 : r ≠ .xmm15 := by rintro rfl; simp at hr
  cases y
  · simp only [putC, fixq, Bool.cond_false, vcsub, vcadd, xmov, xb, List.cons_append, List.nil_append]
    vrun [eval_movdqa, h3, h3.symm, h4, h4.symm, h5, h5.symm]
    rw [hq]
    exact ⟨fun i hi => by
      rw [← dword_psubd _ _ hi, fixD, Bool.cond_false, ← dword_caddV _ hi, ← dword_csubV _ hi]; rfl, by xonly⟩
  · have hs : ∀ d : BitVec 32, (if d.ult (d - qB) then d else d - qB) = csubS d := fun _ => rfl
    have ha : ∀ d : BitVec 32, (if d.ult (d + qB) then d else d + qB) = caddS d := fun _ => rfl
    simp only [putC, fixq, Bool.cond_true, xmov, xb]
    vrun [eval_movdqa, h3, h3.symm, h4, h4.symm, h5, h5.symm]
    rw [hq]
    refine ⟨fun i hi => ?_, by xonly⟩
    rw [dword_pminud _ _ hi, dword_psubd _ _ hi, dword_pminud _ _ hi, dword_paddd _ _ hi, dword_psubd _ _ hi, dword_qV hi, hs, ha,
      fixD, Bool.cond_true]

/-- The coefficients `X j, …, X (j + 4 Ln - 1)` of `r`, less the bias, added to `f`. -/
theorem put_ok {r : XReg} (hr : r ∈ outRegs) {o j b : Nat} {f : Addr} {s : State} (hc : Cn y b s) (hb : b ≤ 4096)
    (ha : s.gpr .rdi + BitVec.ofNat 64 o = coeffAddr f j) (hj : j + 4 * Ln y ≤ 256) (hw : pR f ∈ s.wr) {X : Nat → Nat}
    (hX : ∀ l < Ln y, ∀ i < 4, (dword (s.lane r l) i).toNat = X (j + 4 * l + i)) (hX' : ∀ i < 256, X i ≤ 4096)
    (hF : ∀ i < 256, j ≤ i → (coeffAt s.mem f i).toNat < q) :
    WP isa (.block (put y r o)) s fun s' =>
      (∀ i < 256, (coeffAt s'.mem f i).toNat = if j ≤ i ∧ i < j + 4 * Ln y then ((coeffAt s.mem f i).toNat + X i + q - b) % q
        else (coeffAt s.mem f i).toNat) ∧ Frame [pR f] s.mem s'.mem ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ x, x ≠ r → x ≠ .xmm13 → ∀ l < Ln y, s'.lane x l = s.lane x l := by
  have h3 : r ≠ .xmm13 := by rintro rfl; simp at hr
  have h4 : XReg.xmm14 ≠ r := by rintro rfl; simp at hr
  have h5 : XReg.xmm15 ≠ r := by rintro rfl; simp at hr
  rw [put, List.append_assoc, WP.block_append_iff]
  refine WP.mono (opM_ok (y := y) (op := .paddd) rfl h3 ⟨pR f, List.mem_append_right _ hw, by
    rw [ha, wid_eq]; exact Offset.contains_base f (by omega_using [hj]) (by omega_using [hj])⟩) fun s1 ⟨A, o1⟩ => ?_
  rw [WP.block_append_iff]
  have e1 : ∀ l < Ln y, (s1.proj l).xmm .xmm15 = qV := fun l hl => by
    rw [State.proj_xmm, o1.lane _ (by simp [h5]) l hl, hc.q l hl]
  refine WP.mono (em_ok (lane_putC y r hr).1 (lane_putC y r hr).2 fun l hl => putC_ok hr (e1 l hl)) fun s2 ⟨B, o2⟩ => ?_
  refine WP.mono (stV_ok (y := y) (f := f) (j := j) (by rw [o2.gpr, o1.gpr, ha]) hj (by rw [o2.wr, o1.wr]; exact hw))
    fun s3 ⟨C, hf, g3, r3, w3, l3⟩ => ⟨fun i hi => ?_, by rw [← o1.mem, ← o2.mem]; exact hf, by rw [g3, o2.gpr, o1.gpr],
      by rw [r3, o2.rd, o1.rd], by rw [w3, o2.wr, o1.wr], fun x hx hx' l hl => by
        rw [l3, o2.lane _ (by simp [hx, hx']) l hl, o1.lane _ (by simp [hx, hx']) l hl]⟩
  rw [C i hi]
  split
  · rename_i h
    have hl : (i - j) / 4 < Ln y := by omega_using [h]
    have hd : (i - j) % 4 < 4 := by omega_using []
    have hB : dword (s2.lane r ((i - j) / 4)) ((i - j) % 4) = _ := B _ hl _ hd
    rw [hB, State.proj_xmm, State.proj_xmm, A _ hl, dword_paddd _ _ hd,
      o1.lane _ (by simp [h4]) _ hl, ha, lane_load, dword_readW _ _ hd, coeffAddr_add, ← coeffAt_eq]
    have hi' : j + 4 * ((i - j) / 4) + (i - j) % 4 = i := by omega_using [h]
    have hx := hX _ hl _ hd
    rw [hi'] at hx ⊢
    rw [fixD_toNat (hF i hi h.1) (by rw [hx]; exact hX' i hi) (by rw [hc.b _ hl _ hd]; exact hb), hx, hc.b _ hl _ hd]
  · rw [o2.mem, o1.mem]

theorem dword_words (x : BitVec 128) {k : Nat} (hk : k < 4) :
    (dword x k).toNat = (word x (2 * k)).toNat + 65536 * (word x (2 * k + 1)).toNat := by
  rw [show 2 * k = 2 * k + 0 from rfl, word_dword x hk 0 (by decide), word_dword x hk 1 (by decide),
    BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have := (dword x k).isLt
  omega_using []

theorem word_zero (i : Nat) : word (0 : BitVec 128) i = 0 := by simp [word]

theorem dword_lo0 (a : BitVec 128) {j : Nat} (hj : j < 4) : (dword (XBinOp.eval .punpcklwd a 0) j).toNat = (word a j).toNat := by
  rw [dword_words _ hj, word_punpcklwd _ _ (by omega_using [hj]), word_punpcklwd _ _ (by omega_using [hj]),
    ifp (by omega_using []), ifn (by omega_using []), word_zero, show 2 * j / 2 = j by omega_using []]
  rfl

theorem dword_hi0 (a : BitVec 128) {j : Nat} (hj : j < 4) : (dword (XBinOp.eval .punpckhwd a 0) j).toNat = (word a (4 + j)).toNat := by
  rw [dword_words _ hj, word_punpckhwd _ _ (by omega_using [hj]), word_punpckhwd _ _ (by omega_using [hj]),
    ifp (by omega_using []), ifn (by omega_using []), word_zero, show 2 * j / 2 = j by omega_using []]
  rfl

/-- The words of `punpcklwd` and `punpckhwd` of the even and the odd words. -/
theorem interleave {e o : BitVec 128} {X : Nat → Nat} (he : ∀ w < 8, (word e w).toNat = X (2 * w)) (ho : ∀ w < 8, (word o w).toNat = X (2 * w + 1))
    {i : Nat} (hi : i < 8) : (word (XBinOp.eval .punpcklwd e o) i).toNat = X i ∧ (word (XBinOp.eval .punpckhwd e o) i).toNat = X (8 + i) := by
  rw [word_punpcklwd _ _ hi, word_punpckhwd _ _ hi]
  split
  · rename_i h
    rw [he _ (by omega_using [hi]), he _ (by omega_using [hi])]
    exact ⟨congrArg X (by omega_using [h]), congrArg X (by omega_using [h])⟩
  · rename_i h
    rw [ho _ (by omega_using [hi]), ho _ (by omega_using [hi])]
    exact ⟨congrArg X (by omega_using [h]), congrArg X (by omega_using [h])⟩

theorem lane_spread : ∀ k < 4, laneSseBlock (toY (spread k)) = some (spread k) ∧ sseOnly (spread k) = true := by decide +kernel

theorem xor0 (a : BitVec 128) : XBinOp.eval .pxor a a = 0 := by simp only [XBinOp.eval, BitVec.xor_self]; rfl

theorem spread_ok {k : Nat} (hk : k < 4) {t : State} {X : Nat → Nat} (he : ∀ w < 8, (word (t.xmm (rE k)) w).toNat = X (2 * w))
    (ho : ∀ w < 8, (word (t.xmm (rO k)) w).toNat = X (2 * w + 1)) :
    WP isa (.block (spread k)) t fun t' => (∀ d < 4, (dword (t'.xmm .xmm0) d).toNat = X d ∧ (dword (t'.xmm .xmm1) d).toNat = X (4 + d) ∧
      (dword (t'.xmm .xmm2) d).toNat = X (8 + d) ∧ (dword (t'.xmm (rE k)) d).toNat = X (12 + d)) ∧
      XOnly [.xmm0, .xmm1, .xmm2, rE k, rO k] t t' := by
  have hI := fun i hi => interleave he ho (i := i) hi
  rcases cases4 hk with rfl | rfl | rfl | rfl
  all_goals
    simp only [spread, rE, rO, List.getD_cons_zero, List.getD_cons_succ, xmov, xb] at hI ⊢
    vrun [eval_movdqa, xor0]
    refine ⟨fun d hd => ?_, by xonly⟩
    rw [dword_lo0 _ hd, dword_hi0 _ hd, dword_lo0 _ hd, dword_hi0 _ hd, (hI _ _).1, (hI _ _).1, (hI _ _).2, (hI _ _).2]
    refine ⟨rfl, rfl, rfl, ?_⟩
    · congr 1; omega_using []
    all_goals omega_using [hd]

theorem order_ok {k : Nat} (hk : k < 4) (s : State) :
    WP isa (.block (order k)) s fun s' => ((∀ l < 2, s'.lane .xmm3 l = if l = 0 then s.lane .xmm0 0 else s.lane .xmm1 0) ∧
      (∀ l < 2, s'.lane .xmm1 l = if l = 0 then s.lane .xmm2 0 else s.lane (rE k) 0) ∧
      (∀ l < 2, s'.lane .xmm0 l = if l = 0 then s.lane .xmm0 1 else s.lane .xmm1 1) ∧
      ∀ l < 2, s'.lane .xmm2 l = if l = 0 then s.lane .xmm2 1 else s.lane (rE k) 1) ∧
      EOnly true [.xmm3, .xmm0, .xmm1, .xmm2] s s' := by
  have e : ∀ a b : Nat → BitVec 128, perm2Lanes a b 0x20 0 = a 0 ∧ perm2Lanes a b 0x20 1 = b 0 ∧ perm2Lanes a b 0x31 0 = a 1 ∧
    perm2Lanes a b 0x31 1 = b 1 := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  have ne : ∀ k < 4, rE k ≠ .xmm3 ∧ rE k ≠ .xmm0 ∧ rE k ≠ .xmm1 := by decide
  obtain ⟨h3, h0, h1⟩ := ne k hk
  refine WP.of_runBlock ?_
  simp only [order, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec,
    Option.some.injEq, exists_eq_left', e]
  refine ⟨⟨fun l _ => ?_, fun l _ => ?_, fun l _ => ?_, fun l _ => ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr l _ => ?_⟩
  on_goal 5 => simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp only [State.lane_setV256, hr, ite_false]
  all_goals simp only [State.lane_setV256, h3, h0, h1, ite_true, ite_false, reduceCtorEq]

/-- The doublewords `X i` of `4 · wid` bytes of sums, from words, to registers in order. -/
theorem sums_ok {k : Nat} (hk : k < 4) {s : State} {X : Nat → Nat} (he : ∀ l < Ln y, ∀ w < 8, (word (s.lane (rE k) l) w).toNat = X (16 * l + 2 * w))
    (ho : ∀ l < Ln y, ∀ w < 8, (word (s.lane (rO k) l) w).toNat = X (16 * l + 2 * w + 1)) :
    WP isa (.block (em y (spread k) ++ (bif y then order k else []))) s fun s' =>
      (∀ i < 4, ∀ l < Ln y, ∀ d < 4, (dword (s'.lane ((outs y k).getD i .xmm0) l) d).toNat = X (4 * Ln y * i + 4 * l + d)) ∧
        EOnly y [.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] s s' := by
  rw [WP.block_append_iff]
  refine WP.mono (em_ok (lane_spread k hk).1 (lane_spread k hk).2 fun l hl => spread_ok hk (X := fun i => X (16 * l + i))
    (fun w hw => he l hl w hw) fun w hw => ho l hl w hw) fun s1 ⟨A, o1⟩ => ?_
  cases y
  · refine WP.block_nil ⟨fun i hi l hl d hd => ?_, o1.mono (by simp)⟩
    have hl0 : l = 0 := Nat.lt_one_iff.mp hl
    subst hl0
    obtain ⟨a0, a1, a2, a3⟩ := A 0 (by decide) d hd
    have e : ∀ j, X (16 * 0 + j) = X j := fun j => congrArg X (by omega_using [])
    rcases cases4 hi with rfl | rfl | rfl | rfl
    · exact a0.trans (congrArg X (by simp [Ln]))
    · exact a1.trans (congrArg X (by simp [Ln]))
    · exact a2.trans (congrArg X (by simp [Ln]))
    · exact a3.trans (congrArg X (by simp [Ln]))
  · refine WP.mono (order_ok hk s1) fun s2 ⟨⟨p0, p1, p2, p3⟩, o2⟩ => ⟨fun i hi l hl d hd => ?_, (o1.trans o2).mono (by simp)⟩
    obtain ⟨a0, a1, a2, a3⟩ := A 0 (by decide) d hd
    obtain ⟨b0, b1, b2, b3⟩ := A 1 (by decide) d hd
    rcases cases4 hi with rfl | rfl | rfl | rfl
    · refine ((congrArg (fun x => (dword x d).toNat) (p0 l hl)).trans ?_)
      rcases lane01 hl with rfl | rfl
      · exact a0.trans (congrArg X (by simp [Ln]))
      · exact a1.trans (congrArg X (by simp [Ln]))
    · refine ((congrArg (fun x => (dword x d).toNat) (p1 l hl)).trans ?_)
      rcases lane01 hl with rfl | rfl
      · exact a2.trans (congrArg X (by simp [Ln]))
      · exact a3.trans (congrArg X (by simp [Ln]))
    · refine ((congrArg (fun x => (dword x d).toNat) (p2 l hl)).trans ?_)
      rcases lane01 hl with rfl | rfl
      · exact b0.trans (congrArg X (by simp [Ln]))
      · exact b1.trans (congrArg X (by simp [Ln]; omega_using []))
    · refine ((congrArg (fun x => (dword x d).toNat) (p3 l hl)).trans ?_)
      rcases lane01 hl with rfl | rfl
      · exact b2.trans (congrArg X (by simp [Ln]; omega_using []))
      · exact b3.trans (congrArg X (by simp [Ln]; omega_using []))

/-- Coefficient `i` of `f` with the sum `X i` added, less the bias. -/
def res (m : Mem) (f : Addr) (X : Nat → Nat) (b i : Nat) : Nat := ((coeffAt m f i).toNat + X i + q - b) % q

/-- What storing coefficients `a` to `z` changes. -/
structure Put (y : Bool) (f : Addr) (X : Nat → Nat) (b a z : Nat) (rs : List XReg) (s s' : State) : Prop where
  co : ∀ i < 256, (coeffAt s'.mem f i).toNat = if a ≤ i ∧ i < z then res s.mem f X b i else (coeffAt s.mem f i).toNat
  fr : Frame [pR f] s.mem s'.mem
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  lane : ∀ x ∉ rs, ∀ l < Ln y, s'.lane x l = s.lane x l

theorem Put.trans {f : Addr} {X : Nat → Nat} {b a z z' : Nat} {rs rs' : List XReg} {s s' s'' : State} (h : Put y f X b a z rs s s')
    (h' : Put y f X b z z' rs' s' s'') (haz : a ≤ z) (hz : z ≤ z') : Put y f X b a z' (rs ++ rs') s s'' where
  co i hi := by
    rw [h'.co i hi]
    split
    · rename_i h1
      rw [ifp (by omega_using [h1, haz]), res, h.co i hi, ifn (by omega_using [h1])]; rfl
    · rename_i h1
      rw [h.co i hi]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      omega_using [h1, hz]
  fr := h.fr.trans h'.fr
  gpr := h'.gpr.trans h.gpr
  rd := h'.rd.trans h.rd
  wr := h'.wr.trans h.wr
  lane x hx l hl := by
    rw [List.mem_append, not_or] at hx
    rw [h'.lane x hx.2 l hl, h.lane x hx.1 l hl]

theorem Put.mono {f : Addr} {X : Nat → Nat} {b a z : Nat} {rs rs' : List XReg} {s s' : State} (h : Put y f X b a z rs s s')
    (hr : ∀ r ∈ rs, r ∈ rs') : Put y f X b a z rs' s s' := { h with lane := fun x hx => h.lane x fun hm => hx (hr x hm) }

theorem Put.cn {f : Addr} {X : Nat → Nat} {b b' a z : Nat} {rs : List XReg} {s s' : State} (h : Put y f X b a z rs s s') (hc : Cn y b' s)
    (hr : ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ rs) : Cn y b' s' :=
  ⟨fun l hl => by rw [h.lane _ (hr _ (by simp)) l hl, hc.q l hl], fun l hl => by rw [h.lane _ (hr _ (by simp)) l hl, hc.m l hl],
    fun l hl => by rw [h.lane _ (hr _ (by simp)) l hl]; exact hc.b l hl⟩

theorem outs_mem (y : Bool) : ∀ k < 4, ∀ i < 4, (outs y k).getD i .xmm0 ∈ outRegs ∧
    (outs y k).getD i .xmm0 ∈ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE k] := by cases y <;> decide

theorem outs_ne (y : Bool) : ∀ k < 4, ∀ i < 4, ∀ j < 4, (outs y k).getD i .xmm0 = (outs y k).getD j .xmm0 → i = j := by
  cases y <;> decide

section
variable {f : Addr} {b : Nat} {X : Nat → Nat} (hb : b ≤ 4096) (hX : ∀ i < 256, X i ≤ 4096)
include hb hX

/-- The first `m` registers of sums to `f`. -/
theorem puts_ok {k c0 : Nat} (hk : k < 4) (hc0 : c0 + 64 * Ln y ≤ 256) {s : State} (hc : Cn y b s) (ha : s.gpr .rdi = coeffAddr f c0) (hw : pR f ∈ s.wr)
    (hs : ∀ i < 4, ∀ l < Ln y, ∀ d < 4, (dword (s.lane ((outs y k).getD i .xmm0) l) d).toNat = X (c0 + 16 * Ln y * k + 4 * Ln y * i + 4 * l + d))
    (hF : ∀ i < 256, c0 + 16 * Ln y * k ≤ i → (coeffAt s.mem f i).toNat < q) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun i => put y ((outs y k).getD i .xmm0) (4 * wid y * k + wid y * i))) s fun s' =>
      Put y f X b (c0 + 16 * Ln y * k) (c0 + 16 * Ln y * k + 4 * Ln y * m) (.xmm13 :: (List.range m).map fun i => (outs y k).getD i .xmm0) s s'
  | 0, _ => WP.block_nil ⟨fun i _ => by rw [ifn (by omega_using [])], Frame.refl _ _, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (puts_ok hk hc0 hc ha hw hs hF m (by omega_using [hm])) fun s1 h1 => ?_
    have m0 := (outs_mem y k hk m (by omega_using [hm])).1
    have hlt : c0 + 16 * Ln y * k + 4 * Ln y * m + 4 * Ln y ≤ 256 := by
      rcases Ln_cases y with e | e <;> rw [e] at hc0 ⊢ <;> omega_using [hc0, hk, hm]
    have hnot : (outs y k).getD m .xmm0 ∉ XReg.xmm13 :: (List.range m).map fun i => (outs y k).getD i .xmm0 := by
      simp only [List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists, not_and]
      exact ⟨fun e => by rw [e] at m0; simp at m0, fun i hi e => absurd (outs_ne y k hk i (by omega_using [hm, hi]) m (by omega_using [hm]) e) (by omega_using [hi])⟩
    refine WP.mono (put_ok (j := c0 + 16 * Ln y * k + 4 * Ln y * m) m0 (h1.cn hc ?_) hb (f := f) ?_ hlt (by rw [h1.wr]; exact hw) (X := X)
      (fun l hl i hi => by rw [h1.lane _ hnot l hl]; exact hs m (by omega_using [hm]) l hl i hi) hX
      fun i hi hij => by rw [h1.co i hi, ifn (by omega_using [hij])]; exact hF i hi (by omega_using [hij])) fun s2 ⟨c2, f2, g2, r2, w2, l2⟩ => ?_
    · intro r hr
      simp only [List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists, not_and]
      have ho : ∀ i < 4, r ≠ (outs y k).getD i .xmm0 := fun i hi e => by
        have := (outs_mem y k hk i hi).1
        rw [← e] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp at this
      exact ⟨by rintro rfl; simp at hr, fun i hi e => ho i (by omega_using [hm, hi]) e.symm⟩
    · rw [h1.gpr, ha, wid_eq, show 4 * (16 * Ln y) * k + 16 * Ln y * m = 4 * (16 * Ln y * k + 4 * Ln y * m) by grind, coeffAddr_add]
      congr 1; omega_using []
    · rw [Nat.mul_succ, ← Nat.add_assoc]
      refine (h1.trans (rs' := [(outs y k).getD m .xmm0, .xmm13]) ⟨c2, f2, g2, r2, w2, fun x hx l hl => ?_⟩ (by omega_using []) (by omega_using [])).mono ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        exact l2 x hx.1 hx.2 l hl
      · intro r hr
        simp only [List.mem_append, List.mem_cons, List.map_append, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with (h | h) | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inl h

/-- The words of sums `k`: `X` at the even bytes' coefficients, and at the odd bytes'. -/
def Wo (y : Bool) (X : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ l < Ln y, ∀ w < 8,
  (word (s.lane (rE k) l) w).toNat = X (c0 + 16 * Ln y * k + (16 * l + 2 * w)) ∧
  (word (s.lane (rO k) l) w).toNat = X (c0 + 16 * Ln y * k + (16 * l + 2 * w + 1))

theorem fin_ok {k c0 : Nat} (hk : k < 4) (hc0 : c0 + 64 * Ln y ≤ 256) {s : State} (hc : Cn y b s) (ha : s.gpr .rdi = coeffAddr f c0) (hw : pR f ∈ s.wr)
    (hs : Wo y X c0 k s) (hF : ∀ i < 256, c0 + 16 * Ln y * k ≤ i → (coeffAt s.mem f i).toNat < q) :
    WP isa (.block (fin y k)) s
      (Put y f X b (c0 + 16 * Ln y * k) (c0 + 16 * Ln y * (k + 1)) [.xmm13, .xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] s) := by
  rw [fin, WP.block_append_iff]
  refine WP.mono (sums_ok hk (X := fun i => X (c0 + 16 * Ln y * k + i)) (fun l hl w hw => (hs l hl w hw).1) fun l hl w hw => (hs l hl w hw).2)
    fun s1 ⟨A, o1⟩ => ?_
  have h12 : ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] := by
    rcases cases4 hk with rfl | rfl | rfl | rfl <;> decide
  refine WP.mono (puts_ok hb hX hk hc0 (o1.cn hc h12) (by rw [o1.gpr, ha]) (by rw [o1.wr]; exact hw)
    (fun i hi l hl d hd => by rw [A i hi l hl d hd]; exact congrArg X (by omega_using [])) (by rw [o1.mem]; exact hF) 4 (Nat.le_refl 4)) fun s2 h2 => ?_
  have e : c0 + 16 * Ln y * (k + 1) = c0 + 16 * Ln y * k + 4 * Ln y * 4 := by rw [Nat.mul_succ]; omega_using []
  rw [e]
  refine ⟨fun i hi => by rw [h2.co i hi, res, res, o1.mem], by rw [← o1.mem]; exact h2.fr, by rw [h2.gpr, o1.gpr], by rw [h2.rd, o1.rd],
    by rw [h2.wr, o1.wr], fun x hx l hl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rw [h2.lane x ?_ l hl, o1.lane x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hx.2) l hl]
  simp only [List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists, not_and]
  refine ⟨hx.1, fun i hi e => ?_⟩
  have := (outs_mem y k hk i hi).2
  rw [e] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h
  · exact hx.2.1 h
  · exact hx.2.2.1 h
  · exact hx.2.2.2.1 h
  · exact hx.2.2.2.2.1 h
  · exact hx.2.2.2.2.2.1 h

omit hb hX in
theorem regs_ne : ∀ k < 4, ∀ j < k, rE k ∉ [XReg.xmm13, .xmm0, .xmm1, .xmm2, .xmm3, rE j, rO j] ∧
    rO k ∉ [XReg.xmm13, .xmm0, .xmm1, .xmm2, .xmm3, rE j, rO j] := by decide

omit hb hX in
theorem regs12 : ∀ k < 4, ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ [XReg.xmm13, .xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] := by decide

/-- The registers of sums other than the first `m`, and the constants, are kept. -/
theorem fins_ok {c0 : Nat} (hc0 : c0 + 64 * Ln y ≤ 256) {s : State} (hc : Cn y b s) (ha : s.gpr .rdi = coeffAddr f c0) (hw : pR f ∈ s.wr)
    (hs : ∀ k < 4, Wo y X c0 k s) (hF : ∀ i < 256, c0 ≤ i → (coeffAt s.mem f i).toNat < q) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap (fin y))) s fun s' => Put y f X b c0 (c0 + 16 * Ln y * m)
      ((List.range m).flatMap fun k => [.xmm13, .xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k]) s s'
  | 0, _ => WP.block_nil ⟨fun i _ => by rw [ifn (by omega_using [])], Frame.refl _ _, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (fins_ok hc0 hc ha hw hs hF m (by omega_using [hm])) fun s1 h1 => ?_
    have hn : ∀ r, (∀ k < m, r ∉ [XReg.xmm13, .xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k]) →
        r ∉ (List.range m).flatMap fun k => [XReg.xmm13, .xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] := fun r h hr => by
      obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
      exact h k (List.mem_range.mp hk) hr
    refine WP.mono (fin_ok hb hX (k := m) (by omega_using [hm]) hc0 (h1.cn hc fun r hr => hn r fun k hk => regs12 k (by omega_using [hm, hk]) r hr)
      (by rw [h1.gpr, ha]) (by rw [h1.wr]; exact hw) (fun l hl w hw => ?_) fun i hi hij => ?_) fun s2 h2 =>
        h1.trans h2 (by omega_using []) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ m)) _)
    · rw [h1.lane _ (hn _ fun k hk => (regs_ne m (by omega_using [hm]) k hk).1) l hl, h1.lane _ (hn _ fun k hk => (regs_ne m (by omega_using [hm]) k hk).2) l hl]
      exact hs m (by omega_using [hm]) l hl w hw
    · rw [h1.co i hi, ifn (by omega_using [hij])]; exact hF i hi (by omega_using [hij])

end

/-! ## The sums -/

theorem word_mem (m : Mem) (a : Addr) {w : Nat} (hw : w < 8) : (word (m.readW a 128) w).toNat =
    (m (a + BitVec.ofNat 64 (2 * w))).toNat + 256 * (m (a + BitVec.ofNat 64 (2 * w + 1))).toNat := by
  rw [word_readW _ _ hw, BitVec.ofNat_add, ← BitVec.add_assoc, ← byte_readW m (a + BitVec.ofNat 64 (2 * w)) (w := 16) (k := 1) (by decide)]
  have e0 := byte_readW m (a + BitVec.ofNat 64 (2 * w)) (w := 16) (k := 0) (by decide)
  rw [add_ofNat_zero] at e0
  rw [← e0, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have := (m.readW (a + BitVec.ofNat 64 (2 * w)) 16).isLt
  omega_using []

theorem word_psrlw8 (a : BitVec 128) {i : Nat} (hi : i < 8) : word (XShiftOp.eval .psrlw a 8) i = word a i >>> 8 := by
  simp only [XShiftOp.eval, show ¬ 15 < (8 : BitVec 8).toNat by decide, ite_false]
  exact word_ofWords _ hi

/-- The bytes of register `k`: `A`. -/
def Ba (y : Bool) (A : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ l < Ln y, ∀ w < 8,
  (word (s.lane (rA k) l) w).toNat = A (c0 + 16 * Ln y * k + (16 * l + 2 * w)) + 256 * A (c0 + 16 * Ln y * k + (16 * l + 2 * w + 1))

theorem rA_ne : ∀ k < 4, rA k ≠ .xmm13 ∧ ∀ j < k, rA k ∉ [rA j, .xmm13] := by decide

/-- The bytes of a window added to the first `m` registers. -/
theorem wins_ok {A B : Nat → Nat} {c0 : Nat} {s : State} (hc0 : c0 + 64 * Ln y ≤ 256) (hA : ∀ i < 256, A i + B i ≤ 255)
    (hs : ∀ k < 4, Ba y A c0 k s) (hr : InRegions (s.rd ++ s.wr) (s.gpr .rax) (64 * Ln y))
    (hB : ∀ i < 64 * Ln y, (s.mem (s.gpr .rax + BitVec.ofNat 64 i)).toNat = B (c0 + i)) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun k => opM y .paddw .vpaddw (rA k) (at_ .rax (wid y * k)))) s fun s' =>
      (∀ k < m, Ba y (fun i => A i + B i) c0 k s') ∧ EOnly y ((List.range m).flatMap fun k => [rA k, .xmm13]) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), EOnly.refl _ s⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (wins_ok hc0 hA hs hr hB m (by omega_using [hm])) fun s1 ⟨h1, o1⟩ => ?_
    have hm4 : m < 4 := by omega_using [hm]
    have hb : wid y * m + wid y ≤ 64 * Ln y := by
      rw [wid_eq]; rcases Ln_cases y with e | e <;> rw [e] <;> omega_using [hm4]
    refine WP.mono (opM_ok (y := y) (op := .paddw) rfl (rA_ne m hm4).1 (by
      rw [o1.gpr, o1.rd, o1.wr]
      obtain ⟨r, hr, hc⟩ := hr
      exact ⟨r, hr, SmallBits.contains_off hc (by omega_using [hb])⟩)) fun s2 ⟨A2, o2⟩ => ⟨fun k hk => ?_, o1.trans o2⟩
    by_cases e : k = m
    · subst e
      intro l hl w hw
      have hn : rA k ∉ (List.range k).flatMap fun k => [rA k, XReg.xmm13] := fun hr => by
        obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
        exact (rA_ne k hm4).2 j (List.mem_range.mp hj) hr
      have hi : 16 * Ln y * k + (16 * l + 2 * w + 1) < 64 * Ln y := by
        rcases Ln_cases y with e | e <;> rw [e] at hl ⊢ <;> omega_using [hm4, hl, hw]
      have ha : ∀ i, s.gpr .rax + BitVec.ofNat 64 (wid y * k) + BitVec.ofNat 64 (16 * l) + BitVec.ofNat 64 i =
          s.gpr .rax + BitVec.ofNat 64 (16 * Ln y * k + (16 * l + i)) := fun i => by
        rw [Offset.add_add, Offset.add_add, wid_eq]
      rw [A2 l hl, word_paddw _ _ hw, BitVec.toNat_add, o1.lane _ hn l hl, hs k hm4 l hl w hw, o1.mem, o1.gpr, word_mem _ _ hw, ha, ha,
        hB _ (by omega_using [hi]), ← Nat.add_assoc (16 * l), hB _ hi, ← Nat.add_assoc c0, ← Nat.add_assoc c0]
      have h1 := hA (c0 + 16 * Ln y * k + (16 * l + 2 * w)) (by omega_using [hi, hc0])
      have h2 := hA (c0 + 16 * Ln y * k + (16 * l + 2 * w + 1)) (by omega_using [hi, hc0])
      dsimp only
      omega_using [h1, h2]
    · have hk' : k < m := by omega_using [hk, e]
      intro l hl w hw
      rw [o2.lane _ (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact (rA_ne m hm4).2 k hk' (by rw [← h]; simp)
        · exact (rA_ne k (by omega_using [hk', hm4])).1 h) l hl]
      exact h1 k hk' l hl w hw

theorem lane_fl : ∀ k < 4, laneSseBlock (toY (fl k)) = some (fl k) ∧ sseOnly (fl k) = true := by decide +kernel

theorem fl_sse {k : Nat} (hk : k < 4) {t : State} (hm : t.xmm .xmm12 = ofDwords 0x00ff00ff 0x00ff00ff 0x00ff00ff 0x00ff00ff) :
    WP isa (.block (fl k)) t fun t' => (∀ w < 8, word (t'.xmm (rE k)) w = word (t.xmm (rE k)) w + (word (t.xmm (rA k)) w &&& 0xff) ∧
      word (t'.xmm (rO k)) w = word (t.xmm (rO k)) w + (word (t.xmm (rA k)) w >>> 8)) ∧ XOnly [.xmm13, rE k, rA k, rO k] t t' := by
  have e : ∀ w < 8, word (ofDwords 0x00ff00ff 0x00ff00ff 0x00ff00ff 0x00ff00ff) w = 0xff := by decide
  rcases cases4 hk with rfl | rfl | rfl | rfl
  all_goals
    simp only [fl, rE, rO, rA, List.getD_cons_zero, List.getD_cons_succ, xmov, xb]
    vrun [eval_movdqa, hm]
    refine ⟨fun w hw => ?_, by xonly⟩
    rw [word_paddw _ _ hw, word_paddw _ _ hw, word_pand, e w hw, word_psrlw8 _ hw]
    exact ⟨rfl, rfl⟩

theorem split_word {v : BitVec 16} {a b : Nat} (ha : a ≤ 255) (hb : b ≤ 255) (h : v.toNat = a + 256 * b) :
    (v &&& 0xff).toNat = a ∧ (v >>> 8).toNat = b := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, show (0xff : BitVec 16).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega_using [ha, hb]

theorem fl_ne : ∀ k < 4, ∀ j < k, rA k ∉ [XReg.xmm13, rE j, rA j, rO j] ∧ rE k ∉ [XReg.xmm13, rE j, rA j, rO j] ∧ rO k ∉ [XReg.xmm13, rE j, rA j, rO j] := by decide

theorem fl_ne' : ∀ k < 4, ∀ j < k, rE j ∉ [XReg.xmm13, rE k, rA k, rO k] ∧ rO j ∉ [XReg.xmm13, rE k, rA k, rO k] := by decide

theorem fl12 : ∀ k < 4, ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ [XReg.xmm13, rE k, rA k, rO k] := by decide

/-- The sums of bytes of the first `m` registers added to the sums of words. -/
theorem fls_ok {X A : Nat → Nat} {b c0 : Nat} {s : State} (hc0 : c0 + 64 * Ln y ≤ 256) (hc : Cn y b s) (hA : ∀ i < 256, A i ≤ 255) (hX : ∀ i < 256, X i ≤ 4096)
    (hs : ∀ k < 4, Ba y A c0 k s) (hw : ∀ k < 4, Wo y X c0 k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun k => em y (fl k))) s fun s' => (∀ k < m, Wo y (fun i => X i + A i) c0 k s') ∧
      EOnly y ((List.range m).flatMap fun k => [.xmm13, rE k, rA k, rO k]) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), EOnly.refl _ s⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (fls_ok hc0 hc hA hX hs hw m (by omega_using [hm])) fun s1 ⟨h1, o1⟩ => ?_
    have hm4 : m < 4 := by omega_using [hm]
    have hn : ∀ r, (∀ k < m, r ∉ [XReg.xmm13, rE k, rA k, rO k]) → r ∉ (List.range m).flatMap fun k => [XReg.xmm13, rE k, rA k, rO k] := fun r h hr => by
      obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
      exact h k (List.mem_range.mp hk) hr
    refine WP.mono (em_ok (lane_fl m hm4).1 (lane_fl m hm4).2 fun l hl => fl_sse hm4 (by
      rw [State.proj_xmm, o1.lane _ (hn _ fun k hk => fl12 k (by omega_using [hk, hm4]) _ (by simp)) l hl, hc.m l hl])) fun s2 ⟨A2, o2⟩ => ⟨fun k hk => ?_, o1.trans o2⟩
    by_cases e : k = m
    · subst e
      intro l hl w hw'
      have hi : 16 * Ln y * k + (16 * l + 2 * w + 1) < 64 * Ln y := by
        rcases Ln_cases y with e | e <;> rw [e] at hl ⊢ <;> omega_using [hm4, hl, hw']
      obtain ⟨e1, e2⟩ := A2 l hl w hw'
      simp only [State.proj_xmm] at e1 e2
      have i0 : c0 + 16 * Ln y * k + (16 * l + 2 * w) < 256 := by omega_using [hi, hc0]
      have i1 : c0 + 16 * Ln y * k + (16 * l + 2 * w + 1) < 256 := by omega_using [hi, hc0]
      obtain ⟨s1', s2'⟩ := split_word (hA _ i0) (hA _ i1) (hs k hm4 l hl w hw')
      obtain ⟨x1, x2⟩ := hw k hm4 l hl w hw'
      rw [e1, e2, o1.lane _ (hn _ fun j hj => (fl_ne k hm4 j hj).1) l hl, o1.lane _ (hn _ fun j hj => (fl_ne k hm4 j hj).2.1) l hl,
        o1.lane _ (hn _ fun j hj => (fl_ne k hm4 j hj).2.2) l hl, BitVec.toNat_add, BitVec.toNat_add, s1', s2', x1, x2]
      have a0 := hA _ i0; have a1 := hA _ i1; have y0 := hX _ i0; have y1 := hX _ i1
      exact ⟨Nat.mod_eq_of_lt (by omega_using [a0, y0]), Nat.mod_eq_of_lt (by omega_using [a1, y1])⟩
    · have hk' : k < m := by omega_using [hk, e]
      intro l hl w hw'
      rw [o2.lane _ (fl_ne' m hm4 k hk').1 l hl, o2.lane _ (fl_ne' m hm4 k hk').2 l hl]
      exact h1 k hk' l hl w hw'

/-! ## The loops -/

/-- `vg_mldsa_add_windows(f = rdi, w = rsi, e = rdx, tau = rcx, group = r8, bias = r9)`. -/
def adK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 244⟩, ⟨s.gpr .rdx, 768⟩] ∧ s.wr = [pR (s.gpr .rdi)] ∧
    (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rsi, 244⟩ ∧ (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rdx, 768⟩ ∧ (retR s).Disjoint (pR (s.gpr .rdi)) ∧
    WindowsPre s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx).toNat (s.gpr .r8).toNat (s.gpr .r9).toNat
  post s s' := ∀ j < 256, (coeffAt s'.mem (s.gpr .rdi) j).toNat =
    ((coeffAt s.mem (s.gpr .rdi) j).toNat + winSum s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx).toNat j + q - (s.gpr .r9).toNat) % q
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .rsi) (4 * (s₁.gpr .rcx).toNat)) =
      Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .rsi) (4 * (s₂.gpr .rcx).toNat))

section
variable (σ : State)
abbrev fA : Addr := σ.gpr .rdi
abbrev wA : Addr := σ.gpr .rsi
abbrev eA : Addr := σ.gpr .rdx
abbrev tau : Nat := (σ.gpr .rcx).toNat
abbrev grp : Nat := (σ.gpr .r8).toNat
abbrev bia : Nat := (σ.gpr .r9).toNat
/-- The offset of window `i`, its coefficient `j`, and the sum of the first `n`. -/
abbrev off (i : Nat) : Nat := (coeffAt σ.mem (wA σ) i).toNat
@[inherit_doc off] abbrev T (i j : Nat) : Nat := winByte σ.mem (eA σ) (off σ i) j
@[inherit_doc off] abbrev S (n j : Nat) : Nat := winSum σ.mem (wA σ) (eA σ) n j

/-- What holds in pass `t`, with `v` in `r9`. -/
structure Env (y : Bool) (t : Nat) (v : BitVec 64) (s : State) : Prop where
  rdi : s.gpr .rdi = coeffAddr (fA σ) (64 * Ln y * t)
  rdx : s.gpr .rdx = eA σ + BitVec.ofNat 64 (64 * Ln y * t)
  rcx : s.gpr .rcx = σ.gpr .rcx
  r8 : s.gpr .r8 = σ.gpr .r8
  r9 : s.gpr .r9 = v
  cn : Cn y (bia σ) s
  co : ∀ i < 256, (coeffAt s.mem (fA σ) i).toNat = if i < 64 * Ln y * t then res σ.mem (fA σ) (S σ (tau σ)) (bia σ) i else (coeffAt σ.mem (fA σ) i).toNat
  fr : Frame [pR (fA σ)] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

/-- After the first `n` windows. -/
structure Gr (y : Bool) (t : Nat) (v : BitVec 64) (n : Nat) (s : State) : Prop where
  env : Env σ y t v s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (tau σ - n)
  rsi : s.gpr .rsi = coeffAddr (wA σ) n
  sums : ∀ k < 4, Wo y (S σ n) (64 * Ln y * t) k s

/-- After `m` windows of the group of `g` windows from the `n`th. -/
structure Wi (y : Bool) (t : Nat) (v : BitVec 64) (n g m : Nat) (s : State) : Prop where
  env : Env σ y t v s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (tau σ - (n + g))
  rsi : s.gpr .rsi = coeffAddr (wA σ) (n + m)
  sums : ∀ k < 4, Wo y (S σ n) (64 * Ln y * t) k s
  bytes : ∀ k < 4, Ba y (fun j => sumNat (fun i => T σ (n + i) j) m) (64 * Ln y * t) k s

end

variable {σ : State}

theorem Env.keep {t : Nat} {v : BitVec 64} {s s' : State} (h : Env σ y t v s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hr : ∀ r ∈ [Reg.rdi, .rdx, .rcx, .r8, .r9], r ∉ rs) (hl : ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], ∀ l < Ln y, s'.lane r l = s.lane r l) :
    Env σ y t v s' :=
  ⟨by rw [hk.gpr (hr _ (by simp)), h.rdi], by rw [hk.gpr (hr _ (by simp)), h.rdx], by rw [hk.gpr (hr _ (by simp)), h.rcx],
    by rw [hk.gpr (hr _ (by simp)), h.r8], by rw [hk.gpr (hr _ (by simp)), h.r9],
    ⟨fun l hl' => by rw [hl _ (by simp) l hl', h.cn.q l hl'], fun l hl' => by rw [hl _ (by simp) l hl', h.cn.m l hl'],
      fun l hl' => by rw [hl _ (by simp) l hl']; exact h.cn.b l hl'⟩,
    by rw [hm]; exact h.co, by rw [hm]; exact h.fr, hk.2.1.trans h.rd, hk.2.2.trans h.wr⟩

theorem Wo.keep {X : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Wo y X c0 k s)
    (hl : ∀ l < Ln y, s'.lane (rE k) l = s.lane (rE k) l ∧ s'.lane (rO k) l = s.lane (rO k) l) : Wo y X c0 k s' := fun l hl' w hw => by
  rw [(hl l hl').1, (hl l hl').2]; exact h l hl' w hw

theorem Ba.keep {X : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Ba y X c0 k s)
    (hl : ∀ l < Ln y, s'.lane (rA k) l = s.lane (rA k) l) : Ba y X c0 k s' := fun l hl' w hw => by
  rw [hl l hl']; exact h l hl' w hw

/-- Code on general-purpose registers. -/
structure Gp (rs : List Reg) (s s' : State) : Prop where
  keep : Keep rs s s'
  mem : s'.mem = s.mem
  lane : ∀ r l, s'.lane r l = s.lane r l

theorem Gp.env {t : Nat} {v : BitVec 64} {rs : List Reg} {s s' : State} (g : Gp rs s s') (h : Env σ y t v s)
    (hr : ∀ r ∈ [Reg.rdi, .rdx, .rcx, .r8, .r9], r ∉ rs) : Env σ y t v s' := h.keep g.mem g.keep hr fun r _ l _ => g.lane r l

theorem Gp.of {rs : List Reg} {s s' : State} (h : GOnly rs s s') (hy : s'.ymmHi = s.ymmHi) : Gp rs s s' := ⟨h.keep, h.mem, h.lane hy⟩

theorem EOnly.keep {rs : List XReg} {s s' : State} (h : EOnly y rs s s') : Keep [] s s' := ⟨fun r _ => by rw [h.gpr], h.rd, h.wr⟩

theorem EOnly.env {t : Nat} {v : BitVec 64} {rs : List XReg} {s s' : State} (o : EOnly y rs s s') (h : Env σ y t v s)
    (hr : ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ rs) : Env σ y t v s' :=
  h.keep o.mem o.keep (fun _ _ => List.not_mem_nil) fun r h' => o.lane r (hr r h')

theorem sub1_ok (r : Reg) (s : State) : WP isa (.block [.alu .sub r (.imm 1)]) s fun s' =>
    Gp [r] s s' ∧ s'.gpr r = s.gpr r - 1 ∧ s'.zf = some (s.gpr r - 1 == 0) := by
  vrund
  exact Gp.of (by gonlyd) rfl

theorem tail_ok (y : Bool) (s : State) :
    WP isa (.block [.mov .rax (.reg .rcx), .shift .shl .rax 2, .alu .sub .rsi (.reg .rax), .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * wid y))),
        .alu .add .rdi (.imm (BitVec.ofNat 32 (16 * wid y))), .alu .sub .r9 (.imm 1)]) s fun s' =>
      Gp [.rax, .rsi, .rdx, .rdi, .r9] s s' ∧ s'.gpr .rsi = s.gpr .rsi - s.gpr .rcx <<< 2 ∧ s'.gpr .rdx = s.gpr .rdx + BitVec.ofNat 64 (4 * wid y) ∧
      s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (16 * wid y) ∧ s'.gpr .r9 = s.gpr .r9 - 1 ∧ s'.zf = some (s.gpr .r9 - 1 == 0) := by
  have hw : ∀ c ∈ [4, 16], BitVec.signExtend 64 (BitVec.ofNat 32 (c * wid y)) = BitVec.ofNat 64 (c * wid y) := by cases y <;> decide
  vrund [hw 4 (by simp), hw 16 (by simp), execShift]
  exact Gp.of (by gonlyd) rfl

/-- The bias in every doubleword of `xmm14`. -/
theorem bias_ok (s : State) (hb : (s.gpr .r9).toNat ≤ 4096) :
    WP isa (.block (bias y)) s fun s' =>
      (∀ l < Ln y, ∀ i < 4, (dword (s'.lane .xmm14 l) i).toNat = (s.gpr .r9).toNat) ∧ XKeep s s' := by
  have e : dword ((0 : BitVec 64) ++ s.gpr .r9) 0 = (s.gpr .r9).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, ifp (by omega_using [hi]), BitVec.getLsbD_setWidth]
    simp [hi]
  have e' : ((s.gpr .r9).setWidth 32).toNat = (s.gpr .r9).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega_using [hb])]
  have e4 : ∀ v : BitVec 32, ∀ i < 4, dword (ofDwords v v v v) i = v := fun v i hi => by
    rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp
  refine WP.of_runBlock ?_
  cases y
  · simp only [bias, Bool.cond_false, runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl i hi => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [show l = 0 from Nat.lt_one_iff.mp hl]
    simp only [State.lane, ite_true, RegUpd.xmm_setXmm_self]
    rw [shufDwords, show ((0 : BitVec 8).extractLsb' 0 2).toNat = 0 from rfl, show ((0 : BitVec 8).extractLsb' 2 2).toNat = 0 from rfl,
      show ((0 : BitVec 8).extractLsb' 4 2).toNat = 0 from rfl, show ((0 : BitVec 8).extractLsb' 6 2).toNat = 0 from rfl, e, e4 _ i hi, e']
  · simp only [bias, Bool.cond_true, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl i hi => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [State.lane_setV256, ifp rfl, RegUpd.xmm_setV, ifp rfl, e]
    rcases lane01 hl with rfl | rfl <;> simp only [ite_true, ite_false, Nat.one_ne_zero] <;> rw [e4 _ i hi, e']

section
variable (hp : adK.pre σ) {t : Nat} (ht : 64 * Ln y * t + 64 * Ln y ≤ 256) {v : BitVec 64}
include hp ht

omit ht in
theorem off_eq {s : State} (h : Env σ y t v s) {i : Nat} (hi : i < tau σ) : s.mem.readW (coeffAddr (wA σ) i) 32 = coeffAt σ.mem (wA σ) i := by
  obtain ⟨_, _, d, _, _, w⟩ := hp
  have h61 : tau σ ≤ 61 := w.tau61
  rw [coeffAt_eq]
  exact h.fr.readW (Offset.contains_base (wA σ) (d := 4 * i) (n := 4) (k := 244) (by omega_using [hi, h61]) (by omega_using [hi, h61]))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact d.symm) (by decide)

omit ht in
theorem off_le {i : Nat} (hi : i < tau σ) : off σ i ≤ 512 := hp.2.2.2.2.2.off i hi

omit ht in
/-- The load of an offset. -/
theorem winA_ok {i : Nat} (hi : i < tau σ) {s : State} (h : Env σ y t v s) (hs : s.gpr .rsi = coeffAddr (wA σ) i) :
    WP isa (.block [.mov32 .rax (.mem (at_ .rsi 0)), .alu .add .rsi (.imm 4), .alu .add .rax (.reg .rdx)]) s fun s' =>
      s'.gpr .rax = eA σ + BitVec.ofNat 64 (64 * Ln y * t + off σ i) ∧ s'.gpr .rsi = coeffAddr (wA σ) (i + 1) ∧ Gp [.rax, .rsi] s s' := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.2.tau61
  have hr : InRegions (s.rd ++ s.wr) (coeffAddr (wA σ) i) 4 := ⟨⟨wA σ, 244⟩, by rw [h.rd, hp.1]; simp,
    Offset.contains_base (wA σ) (d := 4 * i) (n := 4) (k := 244) (by omega_using [hi, h61]) (by omega_using [hi, h61])⟩
  have e4 : coeffAddr (wA σ) i + 4 = coeffAddr (wA σ) (i + 1) := coeffAddr_add (wA σ) i 1
  vrund [hs, hr, show BitVec.signExtend 64 (4 : BitVec 32) = 4 from rfl]
  refine ⟨?_, ?_, ⟨fun r hr => ?_, rfl, rfl⟩, rfl, fun _ _ => rfl⟩
  · rw [off_eq hp h hi, h.rdx, BitVec.add_comm, show BitVec.setWidth 64 (coeffAt σ.mem (wA σ) i) = BitVec.ofNat 64 (off σ i) from (BitVec.ofNat_toNat ..).symm, Offset.add_add]
  · exact e4
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]

omit ht in
theorem S_le {n : Nat} (hn : n ≤ tau σ) : ∀ j < 256, S σ n j ≤ 4096 := hp.2.2.2.2.2.sum_le hn

omit ht in
theorem G_le {n g : Nat} (hn : n + g ≤ tau σ) (hg : g ≤ grp σ) : ∀ j < 256, sumNat (fun i => T σ (n + i) j) g ≤ 255 :=
  hp.2.2.2.2.2.group_le hn hg

omit hp ht in
theorem rA_regs : (∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ (List.range 4).flatMap fun k => [rA k, XReg.xmm13]) ∧
    ∀ k < 4, rE k ∉ ((List.range 4).flatMap fun k => [rA k, XReg.xmm13]) ∧ rO k ∉ (List.range 4).flatMap fun k => [rA k, XReg.xmm13] := by decide

/-- A window added. -/
theorem win_ok {n g m : Nat} (hm : m < g) (hn : n + g ≤ tau σ) (hg : g ≤ grp σ) {s : State} (h : Wi σ y t v n g m s) :
    WP isa (win y) s fun s' => Wi σ y t v n g (m + 1) s' ∧ s'.gpr .r11 = s.gpr .r11 - 1 ∧ s'.zf = some (s.gpr .r11 - 1 == 0) := by
  have hi : n + m < tau σ := by omega_using [hm, hn]
  have ho := off_le hp hi
  refine WP.seq (WP.mono (winA_ok hp hi h.env h.rsi) fun s1 ⟨a1, b1, g1⟩ => ?_)
  have e1 := g1.env h.env (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (wins_ok ht (A := fun j => sumNat (fun i => T σ (n + i) j) m) (B := T σ (n + m))
    (fun j hj => G_le hp (n := n) (g := m + 1) (by omega_using [hm, hn]) (by omega_using [hm, hg]) j hj)
    (fun k hk => (h.bytes k hk).keep fun l _ => g1.lane _ l) ?_ ?_ 4 (Nat.le_refl 4)) fun s2 ⟨h2, o2⟩ => ?_
  · refine ⟨⟨eA σ, 768⟩, by rw [e1.rd, hp.1]; simp, ?_⟩
    rw [a1]
    exact Offset.contains_base (eA σ) (by omega_using [ht, ho]) (by omega_using [ht, ho])
  · intro i hi'
    rw [a1, Offset.add_add, show 64 * Ln y * t + off σ (n + m) + i = off σ (n + m) + (64 * Ln y * t + i) by omega_using []]
    exact congrArg BitVec.toNat (e1.fr.bytes (R := ⟨eA σ, 768⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.1.symm) (show 768 ≤ 2 ^ 64 by decide)
      (by show _ < 768; omega_using [ht, ho, hi']))
  · refine WP.mono (sub1_ok .r11 s2) fun s3 ⟨g3, r3, z3⟩ => ?_
    have e11 : s2.gpr .r11 = s.gpr .r11 := by rw [o2.gpr, g1.keep.gpr (by decide)]
    refine ⟨⟨g3.env (o2.env e1 rA_regs.1) (by decide), ?_, ?_, fun k hk => ?_, fun k hk => (h2 k hk).keep fun l _ => g3.lane _ l⟩, by rw [r3, e11], by rw [z3, e11]⟩
    · rw [g3.keep.gpr (by decide), o2.gpr, g1.keep.gpr (by decide), h.r10]
    · rw [g3.keep.gpr (by decide), o2.gpr, b1]; rfl
    · refine (h.sums k hk).keep fun l hl => ?_
      rw [g3.lane, g3.lane, o2.lane _ (rA_regs.2 k hk).1 l hl, o2.lane _ (rA_regs.2 k hk).2 l hl, g1.lane, g1.lane]
      exact ⟨rfl, rfl⟩

omit hp ht in
theorem lane_zer : (laneSseBlock (toY (zer [.xmm0, .xmm1, .xmm2, .xmm3])) = some (zer [.xmm0, .xmm1, .xmm2, .xmm3]) ∧
    sseOnly (zer [.xmm0, .xmm1, .xmm2, .xmm3]) = true) ∧
    laneSseBlock (toY (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11])) = some (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) ∧
    sseOnly (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) = true := by decide +kernel

omit hp ht in
theorem zerA_ok (A : Nat → Nat) (hA : ∀ i, A i = 0) (c0 : Nat) (s : State) : WP isa (.block (em y (zer [.xmm0, .xmm1, .xmm2, .xmm3]))) s fun s' =>
    (∀ k < 4, Ba y A c0 k s') ∧ EOnly y [.xmm0, .xmm1, .xmm2, .xmm3] s s' := by
  refine WP.mono (em_ok lane_zer.1.1 lane_zer.1.2 (P := fun _ t => ∀ k < 4, t.xmm (rA k) = 0) fun l _ => ?_) fun s' ⟨h, o⟩ => ⟨fun k hk l hl w hw => ?_, o⟩
  · simp only [zer, List.map_cons, List.map_nil, xb]
    vrun [xor0]
    refine ⟨fun k hk => ?_, by xonly⟩
    rcases cases4 hk with rfl | rfl | rfl | rfl <;> simp [rA]
  · have := h l hl k hk
    rw [State.proj_xmm] at this
    rw [this, word_zero, hA, hA]; rfl

omit hp ht in
theorem zerW_ok (X : Nat → Nat) (hX : ∀ i, X i = 0) (c0 : Nat) (s : State) :
    WP isa (.block (em y (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]))) s fun s' =>
    (∀ k < 4, Wo y X c0 k s') ∧ EOnly y [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11] s s' := by
  refine WP.mono (em_ok lane_zer.2.1 lane_zer.2.2 (P := fun _ t => ∀ k < 4, t.xmm (rE k) = 0 ∧ t.xmm (rO k) = 0) fun l _ => ?_) fun s' ⟨h, o⟩ => ⟨fun k hk l hl w hw => ?_, o⟩
  · simp only [zer, List.map_cons, List.map_nil, xb]
    vrun [xor0]
    refine ⟨fun k hk => ?_, by xonly⟩
    rcases cases4 hk with rfl | rfl | rfl | rfl <;> simp [rE, rO]
  · have := h l hl k hk
    rw [State.proj_xmm, State.proj_xmm] at this
    rw [this.1, this.2, word_zero, hX, hX]; exact ⟨rfl, rfl⟩

omit hp ht in
variable (σ) in
/-- The windows of the group from the `n`th. -/
abbrev gs (n : Nat) : Nat := min (grp σ) (tau σ - n)

omit ht in
theorem gs_ok {n : Nat} (hn : n < tau σ) : 0 < gs σ n ∧ n + gs σ n ≤ tau σ ∧ gs σ n ≤ grp σ := by
  have hg0 : 0 < grp σ := hp.2.2.2.2.2.group0
  unfold gs
  omega_using [hn, hg0]

omit ht in
theorem count_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ y t v n s) :
    WP isa (count y) s fun s' => Wi σ y t v n (gs σ n) 0 s' ∧ s'.gpr .r11 = BitVec.ofNat 64 (gs σ n) := by
  have ht64 : tau σ ≤ 61 := hp.2.2.2.2.2.tau61
  have hgs := gs_ok hp hn
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (zerA_ok (fun j => sumNat (fun i => T σ (n + i) j) 0) (fun _ => rfl) (64 * Ln y * t) s) fun s1 ⟨b1, o1⟩ => ?_
  have e1 := o1.env h.env (by decide)
  have x1 : s1.gpr .r10 = BitVec.ofNat 64 (tau σ - n) := by rw [o1.gpr, h.r10]
  have x8 : s1.gpr .r8 = BitVec.ofNat 64 (grp σ) := by rw [e1.r8, grp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (Q := fun (s2 : State) => Gp [.r11] s1 s2 ∧ s2.gpr .r11 = s1.gpr .r8 ∧ s2.cf = some (decide (tau σ - n < grp σ)))
    (by
      vrund
      refine ⟨Gp.of (by gonlyd) rfl, ?_⟩
      rw [x1, e1.r8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ht64])])
    fun s2 ⟨g2, r2, c2⟩ => ?_
  refine WP.seq (WP.mono (Q := fun (s3 : State) => Gp [.r11] s2 s3 ∧ s3.gpr .r11 = BitVec.ofNat 64 (gs σ n))
    (WP.ite (M := isa) (decide (tau σ - n < grp σ)) c2 (fun hc => ?_) fun hc => ?_) fun s3 ⟨g3, r3⟩ => ?_)
  · vrund
    refine ⟨Gp.of (by gonlyd) rfl, ?_⟩
    rw [g2.keep.gpr (by decide), x1, gs, Nat.min_eq_right (Nat.le_of_lt (of_decide_eq_true hc))]
  · refine WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩, ?_⟩
    rw [r2, x8, gs, Nat.min_eq_left (Nat.le_of_not_lt (of_decide_eq_false hc))]
  refine WP.mono (Q := fun (s4 : State) => Gp [.r10] s3 s4 ∧ s4.gpr .r10 = s3.gpr .r10 - s3.gpr .r11)
    (by vrund; exact Gp.of (by gonlyd) rfl) fun s4 ⟨g4, r4⟩ => ?_
  have e4 := g4.env (g3.env (g2.env e1 (by decide)) (by decide)) (by decide)
  have hl : ∀ r l, s4.lane r l = s1.lane r l := fun r l => by rw [g4.lane, g3.lane, g2.lane]
  refine ⟨⟨e4, ?_, ?_, fun k hk => ?_, fun k hk => (b1 k hk).keep fun l _ => hl _ l⟩, by rw [g4.keep.gpr (by decide), r3]⟩
  · rw [r4, r3, g3.keep.gpr (by decide), g2.keep.gpr (by decide), x1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [ht64, hgs]
  · rw [g4.keep.gpr (by decide), g3.keep.gpr (by decide), g2.keep.gpr (by decide), o1.gpr, h.rsi]; rfl
  · refine (h.sums k hk).keep fun l hl' => ?_
    rw [hl, hl]
    have : ∀ k < 4, rE k ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3] ∧ rO k ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3] := by decide
    exact ⟨o1.lane _ (this k hk).1 l hl', o1.lane _ (this k hk).2 l hl'⟩

theorem flush_ok {n g : Nat} (hng : n + g ≤ tau σ) (hgg : g ≤ grp σ) {s : State} (h5 : Wi σ y t v n g g s) :
    WP isa (.block ((List.range 4).flatMap (fun k => em y (fl k)) ++ ([.alu .test .r10 (.reg .r10)] : List Instr))) s fun s' =>
      Gr σ y t v (n + g) s' ∧ s'.zf = some (BitVec.ofNat 64 (tau σ - (n + g)) == 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (fls_ok ht h5.env.cn (G_le hp hng hgg) (S_le hp (by omega_using [hng])) h5.bytes h5.sums 4 (Nat.le_refl 4)) fun s6 ⟨w6, o6⟩ => ?_
  refine WP.mono (Q := fun (s7 : State) => Gp [] s6 s7 ∧ s7.zf = some (s6.gpr .r10 == 0))
    (by vrund; exact ⟨Gp.of (by gonlyd) rfl, by rw [BitVec.and_self]⟩) fun s7 ⟨g7, z7⟩ => ?_
  refine ⟨⟨g7.env (o6.env h5.env (by decide)) (by decide), ?_, ?_, fun k hk => ?_⟩, by rw [z7, o6.gpr, h5.r10]⟩
  · rw [g7.keep.gpr (by decide), o6.gpr, h5.r10]
  · rw [g7.keep.gpr (by decide), o6.gpr, h5.rsi]
  · have := (w6 k hk).keep fun l _ => ⟨g7.lane (rE k) l, g7.lane (rO k) l⟩
    rw [show (fun j => S σ n j + sumNat (fun i => T σ (n + i) j) g) = S σ (n + g) from
      funext fun j => (Proof.MlDsa.sumNat_add (fun i => T σ i j) n g).symm] at this
    exact this

/-- A group of windows added. -/
theorem group_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ y t v n s) :
    WP isa (group y) s fun s' => Gr σ y t v (n + gs σ n) s' ∧ s'.zf = some (BitVec.ofNat 64 (tau σ - (n + gs σ n)) == 0) := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.2.tau61
  obtain ⟨hg, hng, hgg⟩ := gs_ok hp hn
  exact WP.seq (WP.mono (count_ok hp hn h) fun s1 ⟨h1, r1⟩ => WP.seq (wp_countdown (cnt := .r11) (by omega_using [h61, hng]) hg
    (fun m s => Wi σ y t v n (gs σ n) m s) (fun m hm s h _ => win_ok hp ht hm hng hgg h) (fun s2 h2 => flush_ok hp ht hng hgg h2) h1 r1))

/-- All the windows added. -/
theorem groups_ok {s : State} (h : Gr σ y t v 0 s) : WP isa (.loop (group y) .ne) s (Gr σ y t v (tau σ)) := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.2.tau61
  refine WP.loop (M := isa) (fun k s => ∃ n, k = tau σ - n ∧ n < tau σ ∧ Gr σ y t v n s) ?_ (tau σ) s ⟨0, rfl, hp.2.2.2.2.2.tau0, h⟩
  rintro k s ⟨n, rfl, hn, hs⟩
  refine WP.mono (group_ok hp ht hn hs) fun s' ⟨h', hz⟩ => ?_
  obtain ⟨hg, hng, _⟩ := gs_ok hp hn
  generalize gs σ n = g at hz h' hg hng
  have hev : isa.eval .ne s' = some (!decide (tau σ - (n + g) = 0)) := by
    simp only [eval, hz, ofNat64_beq_zero (show tau σ - (n + g) < 2 ^ 64 by omega_using [h61]), Option.map_some]
  by_cases he : n + g = tau σ
  · exact .inl ⟨by rw [hev, he, Nat.sub_self]; rfl, he ▸ h'⟩
  · exact .inr ⟨by rw [hev, decide_eq_false (by omega_using [hng, he])]; rfl, tau σ - (n + g), by omega_using [hg, hn], n + g, rfl, by omega_using [hng, he], h'⟩

omit hp ht in
theorem zero_ok {s : State} (h : Env σ y t v s) (hs : s.gpr .rsi = wA σ) :
    WP isa (.block (em y (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) ++ ([.mov .r10 (.reg .rcx)] : List Instr))) s (Gr σ y t v 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (zerW_ok (S σ 0) (fun _ => rfl) (64 * Ln y * t) s) fun s1 ⟨b1, o1⟩ => ?_
  refine WP.mono (Q := fun (s2 : State) => Gp [.r10] s1 s2 ∧ s2.gpr .r10 = s1.gpr .rcx)
    (by vrund; exact Gp.of (by gonlyd) rfl) fun s2 ⟨g2, r2⟩ => ?_
  refine ⟨g2.env (o1.env h (by decide)) (by decide), ?_, ?_, fun k hk => (b1 k hk).keep fun l _ => ⟨g2.lane _ l, g2.lane _ l⟩⟩
  · rw [r2, o1.gpr, h.rcx, Nat.sub_zero, tau, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [g2.keep.gpr (by decide), o1.gpr, hs]; exact (add_ofNat_zero _).symm

theorem store_ok {s3 : State} (h3 : Gr σ y t v (tau σ) s3) :
    WP isa (.block ((List.range 4).flatMap (fin y) ++
      ([.mov .rax (.reg .rcx), .shift .shl .rax 2, .alu .sub .rsi (.reg .rax), .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * wid y))),
        .alu .add .rdi (.imm (BitVec.ofNat 32 (16 * wid y))), .alu .sub .r9 (.imm 1)] : List Instr))) s3 fun s' =>
      (Env σ y (t + 1) (v - 1) s' ∧ s'.gpr .rsi = wA σ) ∧ s'.zf = some (v - 1 == 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (fins_ok (f := fA σ) (b := bia σ) (X := S σ (tau σ)) hp.2.2.2.2.2.bias (S_le hp (Nat.le_refl _)) ht h3.env.cn h3.env.rdi
    (by rw [h3.env.wr, hp.2.1]; exact List.mem_singleton_self _) h3.sums (fun i hi hi' => ?_) 4 (Nat.le_refl 4)) fun s4 p4 => ?_
  · rw [h3.env.co i hi, ifn (by omega_using [hi'])]; exact hp.2.2.2.2.2.red i hi
  have c4 := p4.cn h3.env.cn (by decide)
  have g4 : ∀ r, s4.gpr r = s3.gpr r := fun r => by rw [p4.gpr]
  refine WP.mono (tail_ok y s4) fun s5 ⟨g5, i5, d5, f5, r5, z5⟩ => ?_
  have hc : 16 * Ln y * 4 = 64 * Ln y := by omega_using []
  have e9 : s4.gpr .r9 = v := by rw [g4, h3.env.r9]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, by rw [r5, e9], ?_, fun i hi => ?_, ?_, ?_, ?_⟩, ?_⟩, by rw [z5, e9]⟩
  · rw [f5, g4, h3.env.rdi, wid_eq, Nat.mul_succ, coeffAddr, coeffAddr, Offset.add_add]
    exact congrArg (fA σ + BitVec.ofNat 64 ·) (by omega_using [])
  · rw [d5, g4, h3.env.rdx, wid_eq, Nat.mul_succ, Offset.add_add]
    exact congrArg (eA σ + BitVec.ofNat 64 ·) (by omega_using [])
  · rw [g5.keep.gpr (by decide), g4, h3.env.rcx]
  · rw [g5.keep.gpr (by decide), g4, h3.env.r8]
  · exact ⟨fun l hl => by rw [g5.lane, c4.q l hl], fun l hl => by rw [g5.lane, c4.m l hl], fun l hl => by rw [g5.lane]; exact c4.b l hl⟩
  · rw [g5.mem, p4.co i hi, hc, Nat.mul_succ]
    split
    · rename_i h1
      rw [ifp h1.2, res, h3.env.co i hi, ifn (by omega_using [h1])]; rfl
    · rename_i h1
      rw [h3.env.co i hi]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      omega_using [h1]
  · rw [g5.mem]; exact h3.env.fr.trans p4.fr
  · exact g5.keep.2.1.trans (p4.rd.trans h3.env.rd)
  · exact g5.keep.2.2.trans (p4.wr.trans h3.env.wr)
  · rw [i5, g4, g4, h3.rsi, h3.env.rcx, coeffAddr]
    have : σ.gpr .rcx <<< 2 = BitVec.ofNat 64 (4 * tau σ) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [this, BitVec.add_sub_cancel]

/-- A pass. -/
theorem pass_ok {s : State} (h : Env σ y t v s) (hs : s.gpr .rsi = wA σ) :
    WP isa (pass y) s fun s' => (Env σ y (t + 1) (v - 1) s' ∧ s'.gpr .rsi = wA σ) ∧ s'.zf = some (v - 1 == 0) :=
  WP.seq (WP.mono (zero_ok h hs) fun _ h2 => WP.seq (WP.mono (groups_ok hp ht h2) fun _ h3 => store_ok hp ht h3))

end


def rsAll : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

theorem vz_ok (s : State) : WP isa (.block (bif y then [.vop .vzeroupper] else [])) s fun s' => s'.mem = s.mem := by
  cases y
  · exact WP.block_nil rfl
  · rw [Bool.cond_true]; vrund; rfl

/-- The constants of the code. -/
abbrev initB (y : Bool) : List Instr :=
  bias y ++ (cst y .xmm15 8380417 ++ cst y .xmm12 0x00ff00ff ++ ([.mov32 .r9 (.imm (BitVec.ofNat 32 (64 / wid y)))] : List Instr))

/-- Before pass `i`. -/
abbrev Ps (y : Bool) (i : Nat) (σ s : State) : Prop := Env σ y i (s.gpr .r9) s ∧ s.gpr .rsi = wA σ

theorem init_ok {s : State} (hs : adK.pre s) : WP isa (.block (initB y)) s fun s' => Ps y 0 s s' ∧ s'.gpr .r9 = BitVec.ofNat 64 (64 / wid y) := by
  rw [WP.block_append_iff]
  refine WP.mono (bias_ok s hs.2.2.2.2.2.bias) fun s1 ⟨b1, k1⟩ => ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (cst_ok .xmm15 8380417 s1) fun s2 ⟨a2, k2, m2, l2⟩ => WP.mono (cst_ok .xmm12 0x00ff00ff s2) fun s3 ⟨a3, k3, m3, l3⟩ => ?_
  refine WP.mono (Q := fun (s4 : State) => Gp [.r9] s3 s4 ∧ s4.gpr .r9 = BitVec.ofNat 64 (64 / wid y))
    (by cases y <;> (vrund; exact Gp.of (by gonlyd) rfl)) fun s4 ⟨g4, r4⟩ => ?_
  have k0 : Keep [] s s1 := ⟨fun r _ => by rw [k1.gpr], k1.rd, k1.wr⟩
  have k : Keep [.rax, .r9] s s4 := (((k0.trans k2).trans k3).trans g4.keep).mono (by simp)
  have hm : s4.mem = s.mem := by rw [g4.mem, m3, m2, k1.mem]
  have h15 : qV = ofDwords 8380417 8380417 8380417 8380417 := rfl
  refine ⟨⟨⟨?_, ?_, k.gpr (by decide), k.gpr (by decide), rfl, ⟨fun l hl => ?_, fun l hl => ?_, fun l hl i hi => ?_⟩,
    fun i _ => ?_, by rw [hm]; exact Frame.refl _ _, k.2.1, k.2.2⟩, k.gpr (by decide)⟩, r4⟩
  · rw [k.gpr (by decide), Nat.mul_zero]; exact (add_ofNat_zero _).symm
  · rw [k.gpr (by decide), Nat.mul_zero]; exact (add_ofNat_zero _).symm
  · rw [g4.lane, l3 _ (by decide) l hl, a2 l hl]; exact h15.symm
  · rw [g4.lane, a3 l hl]
  · rw [g4.lane, l3 _ (by decide) l hl, l2 _ (by decide) l hl]; exact b1 l hl i hi
  · rw [Nat.mul_zero, ifn (Nat.not_lt_zero _), hm]

theorem pass_lt : ∀ i < 64 / wid y, 64 * Ln y * i + 64 * Ln y ≤ 256 := by
  have : ∀ i ∈ List.range (64 / wid y), 64 * Ln y * i + 64 * Ln y ≤ 256 := by cases y <;> decide
  exact fun i hi => this i (List.mem_range.mpr hi)

theorem pass_N : 0 < 64 / wid y ∧ 64 / wid y < 2 ^ 64 ∧ 64 * Ln y * (64 / wid y) = 256 := by cases y <;> decide

theorem passI_ok {σ : State} (hs : adK.pre σ) {i : Nat} (hi : i < 64 / wid y) {u : State} (hu : Ps y i σ u) :
    WP isa (pass y) u fun u' => Ps y (i + 1) σ u' ∧ u'.gpr .r9 = u.gpr .r9 - 1 ∧ u'.zf = some (u.gpr .r9 - 1 == 0) :=
  WP.mono (pass_ok hs (pass_lt i hi) hu.1 hu.2) fun u' ⟨⟨h', i'⟩, z'⟩ => ⟨⟨by rw [h'.r9]; exact h', i'⟩, h'.r9, z'⟩

theorem correct (hk : Code.allInstrs (writesIn [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11]) (addWindows y) = true)
    (hctl : ctlOk (addWindows y) = true) (s : State) (hs : adK.pre s) :
    ∃ t s', Exec isa (addWindows y) s t s' ∧ abiPreserved s s' ∧ adK.post s s' := by
  have hW : WP isa (addWindows y) s fun s' => adK.post s s' ∧ Frame [pR (s.gpr .rdi)] s.mem s'.mem := by
    refine WP.seq (WP.mono (init_ok hs) fun s4 ⟨h4, r4⟩ => WP.seq (wp_countdown (cnt := .r9) pass_N.2.1 pass_N.1 (fun i u => Ps y i s u)
      (fun i hi u hu _ => passI_ok hs hi hu) (fun u ⟨hu, _⟩ => ?_) h4 r4))
    refine WP.mono (Q := fun (u' : State) => u'.mem = u.mem) (vz_ok u) fun u' hm' => ?_
    rw [hm']
    refine ⟨fun j hj => ?_, hu.fr⟩
    rw [hm', hu.co j hj, pass_N.2.2, ifp hj]; rfl
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by simpa using hs.2.2.2.2.1)), hP⟩

/-! ## Constant time -/

/-- A loop that counts down, from related runs: correctness gives the next invariant. -/
theorem relCount {Pre : State → Prop} {Pub : State → State → Prop} {body : Prog isa} {cnt : Reg} {N : Nat} (hN : N < 2 ^ 64) (hN0 : 0 < N)
    (Inv : Nat → State → State → Prop)
    (hw : ∀ i < N, ∀ σ s, Pre σ → Inv i σ s → WP isa body s fun s' => Inv (i + 1) σ s' ∧ s'.gpr cnt = s.gpr cnt - 1 ∧ s'.zf = some (s.gpr cnt - 1 == 0))
    (ht : ∀ i < N, RelCT isa (Rel2 Pre Pub fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i)) body fun _ _ => True) :
    RelCT isa (Rel2 Pre Pub fun σ s => Inv 0 σ s ∧ s.gpr cnt = BitVec.ofNat 64 N) (.loop body .ne) (Rel2 Pre Pub (Inv N)) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ i, (k = N - i ∧ i < N) ∧ Rel2 Pre Pub (fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i)) s₁ s₂)
    (fun k => RelCT.exists_ fun i => ?_) N) (fun s₁ s₂ h => ⟨0, ⟨rfl, hN0⟩, h⟩) fun _ _ h => h
  by_cases hi : k = N - i ∧ i < N
  swap
  · exact RelCT.of_false fun _ _ h => hi h.1
  obtain ⟨rfl, hi⟩ := hi
  refine RelCT.mono (relInv (I := fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i))
    (I' := fun σ s => Inv (i + 1) σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i - 1) ∧ s.zf = some (decide (N - i - 1 = 0)))
    (fun σ s hp h => WP.mono (hw i hi σ s hp h.1) fun s' ⟨h', hc, hz⟩ => ?_)
    (ht i hi)) (fun _ _ h => h.2)
    fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, c₁, z₁⟩, h₂, c₂, z₂⟩ => ?_
  · rw [h.2, ofNat64_pred (by omega_using [hi]) (by omega_using [hN])] at hc hz
    exact ⟨h', hc, by rw [hz, ofNat64_beq_zero (by omega_using [hN])]⟩
  have ev : ∀ s : State, s.zf = some (decide (N - i - 1 = 0)) → isa.eval .ne s = some (!decide (N - i - 1 = 0)) := fun s h => by
    simp only [eval, h, Option.map_some]
  refine ⟨by rw [ev _ z₁, ev _ z₂], fun hc => ?_, fun hc => ?_⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : i + 1 = N := by omega_using [hc, hi]
    exact ⟨σ₁, σ₂, p₁, p₂, q, this ▸ h₁, this ▸ h₂⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨N - i - 1, by omega_using [hi], i + 1, ⟨by omega_using [], by omega_using [hc, hi]⟩, σ₁, σ₂, p₁, p₂, q, ⟨h₁, c₁⟩, h₂, c₂⟩

/-- The preconditions, with `τ` windows, at most `γ` in a group. -/
def PreN (τ γ : Nat) (σ : State) : Prop := adK.pre σ ∧ tau σ = τ ∧ grp σ = γ

abbrev RW (τ γ : Nat) (I : State → State → Prop) : State → State → Prop := Rel2 (PreN τ γ) adK.pub I

/-- As `taintRel`, of code for which the taints within its loops are known to exist. -/
theorem taintEx {P : State → State → Prop} {c : Prog isa} (rs : List Reg) (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r)
    (h : ∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs rs) c hc).isSome = true) : RelCT isa P c fun _ _ => True :=
  taintRel rs hr h.choose_spec

theorem off_pub {σ₁ σ₂ : State} (h : adK.pub σ₁ σ₂) {i : Nat} (hi : i < tau σ₁) : off σ₁ i = off σ₂ i := by
  have hi : i < (σ₁.gpr .rcx).toNat := hi
  obtain ⟨_, h2, _, h4, _, _, _, hb⟩ := h
  rw [← h4, ← h2, Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  have hb := List.map_inj_left.mp hb
  refine congrArg BitVec.toNat ?_
  rw [coeffAt_eq, coeffAt_eq, ← show wA σ₁ = wA σ₂ from h2]
  refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
  rw [coeffAddr, Offset.add_add]
  exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))

section
variable {τ γ t : Nat} (ht : 64 * Ln y * t + 64 * Ln y ≤ 256) {v : BitVec 64}
include ht

theorem win_ct {n m : Nat} (hm : n + m < τ) (g : Nat) : RelCT isa (RW τ γ fun σ s => Wi σ y t v n g m s) (win y) fun _ _ => True := by
  refine RelCT.seq (relInv (I' := fun σ s => s.gpr .rax = eA σ + BitVec.ofNat 64 (64 * Ln y * t + off σ (n + m)))
    (fun σ s hp h => WP.mono (winA_ok hp.1 (by rw [hp.2.1]; exact hm) h.env h.rsi) fun _ h' => h'.1)
    (taintRel [.rsi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (by taint_decide)))
    (taintEx [.rax] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (by cases y <;> exact ⟨_, by taint_decide⟩))
  · rw [List.mem_singleton.mp hr, h₁.rsi, h₂.rsi, wA, wA, q.2.1]
  · rw [List.mem_singleton.mp hr, h₁, h₂, off_pub q (by rw [p₁.2.1]; exact hm), eA, eA, q.2.2.1]

omit ht in
theorem count_tr : (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.r10, .r8]) (count y) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block ((List.range 4).flatMap (fun k => em y (fl k)) ++
      ([.alu .test .r10 (.reg .r10)] : List Instr))) hc).isSome = true) := by
  cases y <;> exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem group_ct {n : Nat} (hn : n < τ) : RelCT isa (RW τ γ fun σ s => Gr σ y t v n s) (group y)
    (RW τ γ fun σ s => Gr σ y t v (n + min γ (τ - n)) s ∧ s.zf = some (BitVec.ofNat 64 (τ - (n + min γ (τ - n))) == 0)) := by
  by_cases h : 0 < min γ (τ - n) ∧ τ ≤ 61
  swap
  · refine RelCT.of_false fun _ _ ⟨σ₁, _, p₁, _⟩ => h ⟨?_, ?_⟩
    · have := (gs_ok p₁.1 (by rw [p₁.2.1]; exact hn)).1
      rwa [gs, p₁.2.1, p₁.2.2] at this
    · rw [← p₁.2.1]; exact p₁.1.2.2.2.2.2.tau61
  obtain ⟨hg, h61⟩ := h
  generalize hgg : min γ (τ - n) = g at hg
  have hng : n + g ≤ τ ∧ g ≤ γ := by omega_using [hgg, hn]
  refine RelCT.seq (relInv (I' := fun σ s => Wi σ y t v n g 0 s ∧ s.gpr .r11 = BitVec.ofNat 64 g)
    (fun σ s hp h => ?_) (taintEx [.r10, .r8] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) count_tr.1))
    (RelCT.seq (relCount (by omega_using [h61, hng]) hg (fun m σ s => Wi σ y t v n g m s) (fun m hm σ s hp h => ?_) fun m hm => ?_)
      (relInv (fun σ s hp h => ?_) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) count_tr.2)))
  · have := count_ok hp.1 (by rw [hp.2.1]; exact hn) h
    rwa [gs, hp.2.1, hp.2.2, hgg] at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.r10, h₂.r10, p₁.2.1, p₂.2.1]
    · rw [h₁.env.r8, h₂.env.r8, q.2.2.2.2.1]
  · exact win_ok hp.1 ht hm (by rw [hp.2.1]; exact hng.1) (by rw [hp.2.2]; exact hng.2) h
  · exact RelCT.mono (win_ct (τ := τ) (γ := γ) ht (by omega_using [hm, hng]) g) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, q, h₁.1, h₂.1⟩) fun _ _ h => h
  · have := flush_ok hp.1 ht (by rw [hp.2.1]; exact hng.1) (by rw [hp.2.2]; exact hng.2) h
    rwa [hp.2.1] at this

theorem groups_ct (h0 : 0 < τ) : RelCT isa (RW τ γ fun σ s => Gr σ y t v 0 s) (.loop (group y) .ne) (RW τ γ fun σ s => Gr σ y t v τ s) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ n, (k = τ - n ∧ n < τ) ∧ RW τ γ (fun σ s => Gr σ y t v n s) s₁ s₂)
    (fun k => RelCT.exists_ fun n => ?_) τ) (fun s₁ s₂ h => ⟨0, ⟨rfl, h0⟩, h⟩) fun _ _ h => h
  by_cases hn : k = τ - n ∧ n < τ
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  obtain ⟨rfl, hn⟩ := hn
  refine RelCT.mono (group_ct ht hn) (fun _ _ h => h.2) fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, z₁⟩, h₂, z₂⟩ => ?_
  have hg := (gs_ok p₁.1 (by rw [p₁.2.1]; exact hn)).1
  rw [gs, p₁.2.1, p₁.2.2] at hg
  have h61 : tau σ₁ ≤ 61 := p₁.1.2.2.2.2.2.tau61
  rw [p₁.2.1] at h61
  generalize hgg : min γ (τ - n) = g at *
  have hng : n + g ≤ τ := by omega_using [hgg, hn]
  have ev : ∀ s : State, s.zf = some (BitVec.ofNat 64 (τ - (n + g)) == 0) → isa.eval .ne s = some (!decide (τ - (n + g) = 0)) := fun s h => by
    simp only [eval, h, ofNat64_beq_zero (show τ - (n + g) < 2 ^ 64 by omega_using [h61]), Option.map_some]
  refine ⟨by rw [ev _ z₁, ev _ z₂], fun hc => ?_, fun hc => ?_⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : n + g = τ := by omega_using [hc, hng]
    rw [this] at h₁ h₂
    exact ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨τ - (n + g), by omega_using [hg, hn], n + g, ⟨rfl, by omega_using [hc]⟩, σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩

omit ht in
theorem pass_tr : (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [])
      (.block (em y (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) ++ ([.mov .r10 (.reg .rcx)] : List Instr))) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rdi]) (.block ((List.range 4).flatMap (fin y) ++
      ([.mov .rax (.reg .rcx), .shift .shl .rax 2, .alu .sub .rsi (.reg .rax), .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * wid y))),
        .alu .add .rdi (.imm (BitVec.ofNat 32 (16 * wid y))), .alu .sub .r9 (.imm 1)] : List Instr))) hc).isSome = true) := by
  cases y <;> exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem pass_ct (h0 : 0 < τ) : RelCT isa (RW τ γ fun σ s => Env σ y t v s ∧ s.gpr .rsi = wA σ) (pass y) fun _ _ => True := by
  refine RelCT.seq (relInv (fun σ s hp h => zero_ok h.1 h.2) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) pass_tr.1))
    (RelCT.seq (groups_ct ht h0) (taintEx [.rdi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) pass_tr.2))
  rw [List.mem_singleton.mp hr, h₁.env.rdi, h₂.env.rdi, fA, fA, q.1]

end

theorem init_tr (y : Bool) : (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block (initB y)) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block (bif y then [.vop .vzeroupper] else [])) hc).isSome = true) := by
  cases y <;> exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem ct : ConstantTime isa adK.pre adK.pub (addWindows y) := by
  refine relStart (Q := fun _ _ => True) (RelCT.mono (P := fun s₁ s₂ => ∃ τ, ∃ γ, (0 < τ ∧ RW τ γ (fun σ s => s = σ) s₁ s₂))
    (RelCT.exists_ fun τ => RelCT.exists_ fun γ => ?_) (fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨tau σ₁, grp σ₁, p₁.2.2.2.2.2.tau0,
      σ₁, σ₂, ⟨p₁, rfl, rfl⟩, ⟨p₂, by rw [tau, ← q.2.2.2.1], by rw [grp, ← q.2.2.2.2.1]⟩, q, h₁, h₂⟩) fun _ _ h => h)
  by_cases h0 : 0 < τ
  swap
  · exact RelCT.of_false fun _ _ h => h0 h.1
  refine RelCT.mono (P := RW τ γ fun σ s => s = σ) ?_ (fun _ _ h => h.2) fun _ _ h => h
  refine RelCT.seq (relInv (fun σ s hp h => by rw [h]; exact init_ok hp.1) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (init_tr y).1))
    (RelCT.seq (relCount pass_N.2.1 pass_N.1 (Ps y) (fun i hi σ s hp h => passI_ok hp.1 hi h) fun i hi => ?_)
      (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (init_tr y).2))
  exact RelCT.mono (pass_ct (pass_lt i hi) (v := BitVec.ofNat 64 (64 / wid y - i)) h0) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
    ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁.2 ▸ h₁.1.1, h₁.1.2⟩, ⟨h₂.2 ▸ h₂.1.1, h₂.1.2⟩⟩) fun _ _ h => h

/-- A state that satisfies the preconditions. -/
def sat : State where
  gpr r := match r with | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 1 | .r8 => 1 | .r9 => 0 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := fun _ => 0
  rd := [⟨0x2000, 244⟩, ⟨0x3000, 768⟩]
  wr := [⟨0x1000, 1024⟩]

theorem checks (y : Bool) : Code.allInstrs (writesIn [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11]) (addWindows y) = true ∧ ctlOk (addWindows y) = true := by
  cases y <;> decide +kernel

theorem verified (y : Bool) : Verified X86_64.target (addWindows y) (Proof.MlDsa.addWindowsContract X86_64.abi) :=
  Verified.of_correct (correct (checks y).1 (checks y).2) ct {
    pre := by sig_implies_pre [Proof.MlDsa.addWindowsContract, Proof.MlDsa.addWindowsSig, adK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [Proof.MlDsa.addWindowsContract, Proof.MlDsa.addWindowsSig, adK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [Proof.MlDsa.addWindowsContract, Proof.MlDsa.addWindowsSig, adK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨sat, ?_⟩
      sig_pre [Proof.MlDsa.addWindowsContract, Proof.MlDsa.addWindowsSig, adK, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨⟨by decide, by decide, by decide, by decide, fun _ _ => by simp only [coeffAt, Mem.readW, read_zero]; decide,
            0, by decide, by decide, fun _ _ => Nat.le_refl 0⟩, reduced_zero _⟩ }

end VG.Proof.MlDsa.X86_64.Arith.AddWindows
