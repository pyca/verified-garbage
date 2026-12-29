module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.T0
public import VerifiedGarbage.Proof.MlDsa.HintT0
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.WindowsZ
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.SmallBits
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay21
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.Family
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.T0
meta import VerifiedGarbage.Proof.MlDsa.HintT0
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.WindowsZ
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-!
# ML-DSA on x86-64: `vg_mldsa_hint_t0`

The code for SSE2, AVX2 and AVX-512 registers is proven together: `Vec.ln v` is the
number of 128-bit lanes of a register, and `em_ok` says that the code on registers does
to each what its SSE2 code does.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.T0

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith VG.Impl.MlDsa.X86_64.Arith.T0
open VG.Impl.MlDsa.X86_64.Arith.Small (rA rE rO zer cst stV)
open VG.Impl.MlDsa.X86_64.Arith.WindowsZ (zb)
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.X86_64.Arith.WindowsZ (Gz)
open VG.Proof.MlDsa.X86_64.Arith.ZDot (setZ_ok lane_readW512)
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (sseOnly EOnly Ln xor0 word_mem dword_words word_zero relCount taintEx)
open VG.Proof.MlKem.X86_64 (Keep XOnly XKeep ifp ifn GOnly add_ofNat_zero xmm_setXmm wp_countdown ofNat64_beq_zero writesIn writesOnly_of
  lane_setReg lane_setFlags ofNat64_pred WP.keep gprPreserved_of Rel2 relInv relStart taintRel read_zero)
open VG.Impl.MlKem.X86_64 (xb xmov toY)
open VG.Spec.MlDsa (q)
open VG.Proof.MlDsa (coeffAt sumNat)
open VG.Proof.MlDsa.HintT0
open VG.X86_64.StraightY (qword_or qword_and qword_psllq qword_app)

/-! ## Registers of one, two or four lanes -/

/-- `vshufi32x4`. -/
theorem zsh_ok {is : List Instr} {s : State} {Q : State → Prop} (d a b : XReg) (n : BitVec 8)
    (k : ∀ s', (∀ l < 4, s'.zlane d l = shuf4Lanes (s.zlane a) (s.zlane b) n l) ∧ ZDot.ZOnly [d] s s' →
      WP isa (.block is) s' Q) :
    WP isa (.block (zsh d a b n :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [zsh, exec]; rfl, k _ (setZ_ok s d (shuf4Lanes (s.zlane a) (s.zlane b) n))⟩

variable {v : Vec}

theorem ln_cases (v : Vec) : v.ln = 1 ∨ v.ln = 2 ∨ v.ln = 4 := by cases v <;> simp [Vec.ln]
theorem ln_le (v : Vec) : v.ln ≤ 4 := by cases v <;> decide

/-- Only the vector registers `rs` changed. -/
structure VOnly (v : Vec) (rs : List XReg) (s s' : State) : Prop extends XKeep s s' where
  lane : ∀ r ∉ rs, ∀ l < v.ln, s'.zlane r l = s.zlane r l

theorem VOnly.trans {rs rs' : List XReg} {s₁ s₂ s₃ : State} (h₁ : VOnly v rs s₁ s₂) (h₂ : VOnly v rs' s₂ s₃) :
    VOnly v (rs ++ rs') s₁ s₃ :=
  { toXKeep := h₁.toXKeep.trans h₂.toXKeep
    lane := fun r hr l hl => by
      rw [List.mem_append, not_or] at hr
      rw [h₂.lane r hr.2 l hl, h₁.lane r hr.1 l hl] }

theorem VOnly.mono {rs rs' : List XReg} {s s' : State} (h : VOnly v rs s s') (hs : ∀ r ∈ rs, r ∈ rs') : VOnly v rs' s s' :=
  { toXKeep := h.toXKeep, lane := fun r hr => h.lane r fun h' => hr (hs r h') }

theorem VOnly.refl (rs : List XReg) (s : State) : VOnly v rs s s := { toXKeep := XKeep.refl s, lane := fun _ _ _ _ => rfl }

theorem VOnly.keep {rs : List XReg} {s s' : State} (h : VOnly v rs s s') : Keep [] s s' := ⟨fun r _ => by rw [h.gpr], h.rd, h.wr⟩

theorem zlane_lt2 (s : State) (r : XReg) {l : Nat} (hl : l < 2) : s.zlane r l = s.lane r l := by rw [State.zlane, ifp hl]

theorem zproj_lt2 (s : State) {l : Nat} (hl : l < 2) : s.zproj l = s.proj l := by
  unfold State.zproj State.proj
  rw [show (fun r => s.zlane r l) = fun r => s.lane r l from funext fun r => zlane_lt2 s r hl]

/-- Whether every instruction has a form on `zmm` registers. -/
def zOk : List Instr → Bool
  | [] => true
  | .xop (.bin .movdqa _ _) :: is => zOk is
  | .xop (.bin op _ _) :: is => (zop op).isSome && zOk is
  | .xop (.shift op _ _) :: is => (zsop op).isSome && zOk is
  | _ => false

/-- Whether SSE2 code can be on any registers. -/
abbrev EmOk (is : List Instr) : Prop := laneSseBlock (toY is) = some is ∧ sseOnly is = true ∧ zOk is = true

theorem zop_sse : ∀ {op : XBinOp} {o : ZBinOp}, zop op = some o → o.sse = op := by
  intro op o h; cases op <;> simp only [zop, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

theorem zsop_sse : ∀ {op : XShiftOp} {o : ZShiftOp}, zsop op = some o → o.sse = op := by
  intro op o h; cases op <;> simp only [zsop, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

/-- One instruction, then the others. -/
theorem zstep {i j : Instr} {is js : List Instr} {s : State} {d : XReg} {f : Nat → BitVec 128}
    (hz : exec j s = some (s.setZ d (f 0) (f 1) (f 2) (f 3))) (hi : ∀ l < 4, exec i (s.zproj l) = some ((s.zproj l).setXmm d (f l)))
    (h : ∀ s : State, ∃ s', runBlock isa js s = some s' ∧ VKeep s s' ∧ ∀ l < 4, runBlock isa is (s.zproj l) = some (s'.zproj l)) :
    ∃ s', runBlock isa (j :: js) s = some s' ∧ VKeep s s' ∧ ∀ l < 4, runBlock isa (i :: is) (s.zproj l) = some (s'.zproj l) := by
  obtain ⟨s', e, k, p⟩ := h (s.setZ d (f 0) (f 1) (f 2) (f 3))
  refine ⟨s', ?_, (VKeep.setZ ..).trans k, fun l hl => ?_⟩
  · show (exec j s).bind _ = _
    rw [hz, Option.bind_some]; exact e
  · show (exec i (s.zproj l)).bind _ = _
    rw [hi l hl, Option.bind_some, ← zproj_setZ _ _ f hl]; exact p l hl

theorem zOk_ok : ∀ {is : List Instr}, zOk is = true → ∀ s : State,
    ∃ s', runBlock isa (is.map toZ1) s = some s' ∧ VKeep s s' ∧ ∀ l < 4, runBlock isa is (s.zproj l) = some (s'.zproj l)
  | [], _, s => ⟨s, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  | i :: is, h, s => by
    unfold zOk at h
    split at h
    · rename_i e; cases e
    · rename_i d a is' e
      cases e
      exact zstep (f := fun l => s.zlane a l) rfl (fun l _ => rfl) (zOk_ok h)
    · rename_i op d a is' hn e
      cases e
      rw [Bool.and_eq_true] at h
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h.1
      have ht : toZ1 (.xop (.bin op d a)) = .zop (.zbin o d d a) := by
        unfold toZ1
        split
        · rename_i e; cases e; exact (hn rfl).elim
        · rename_i e; cases e; rw [ho]
        · rename_i e; cases e
        · rename_i h1 _; exact absurd rfl (h1 _ _ _)
      rw [List.map_cons, ht]
      exact zstep (f := fun l => o.sse.eval (s.zlane d l) (s.zlane a l)) rfl (fun l _ => by rw [zop_sse ho]; rfl) (zOk_ok h.2)
    · rename_i op d n is' e
      cases e
      rw [Bool.and_eq_true] at h
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h.1
      have ht : toZ1 (.xop (.shift op d n)) = .zop (.vshift o d d n) := by
        show (match zsop op with | some o => _ | none => _) = _
        rw [ho]
      rw [List.map_cons, ht]
      exact zstep (f := fun l => o.sse.eval (s.zlane d l) n) rfl (fun l _ => by rw [zsop_sse ho]; rfl) (zOk_ok h.2)
    · cases h

/-- Code on registers does to each lane what its SSE2 code does to the SSE registers. -/
theorem em_ok {is : List Instr} (h : EmOk is) {rs : List XReg} {s : State} {P : Nat → State → Prop}
    (hq : ∀ l < v.ln, WP isa (.block is) (s.zproj l) fun t => P l t ∧ XOnly rs (s.zproj l) t) :
    WP isa (.block (em v is)) s fun s' => (∀ l < v.ln, P l (s'.zproj l)) ∧ VOnly v rs s s' := by
  have small : ∀ y, Ln y = v.ln → WP isa (.block (Small.em y is)) s fun s' => (∀ l < v.ln, P l (s'.zproj l)) ∧ VOnly v rs s s' := fun y hy => by
    have h2 : ∀ l < v.ln, l < 2 := fun l hl => by rw [← hy] at hl; exact Nat.lt_of_lt_of_le hl (AddWindows.Ln_le y)
    refine WP.mono (AddWindows.em_ok (y := y) (rs := rs) h.1 h.2.1 (P := P) fun l hl => ?_) fun s' ⟨p, o⟩ => ⟨fun l hl => ?_, o.toXKeep, fun r hr l hl => ?_⟩
    · rw [hy] at hl; rw [← zproj_lt2 s (h2 l hl)]; exact hq l hl
    · rw [zproj_lt2 s' (h2 l hl)]; exact p l (by rw [hy]; exact hl)
    · rw [zlane_lt2 _ _ (h2 l hl), zlane_lt2 _ _ (h2 l hl)]; exact o.lane r hr l (by rw [hy]; exact hl)
  cases v
  · exact small false rfl
  · exact small true rfl
  · obtain ⟨s', e, k, p⟩ := zOk_ok h.2.2 s
    refine WP.of_runBlock ⟨s', e, ?_⟩
    have q : ∀ l < 4, P l (s'.zproj l) ∧ XOnly rs (s.zproj l) (s'.zproj l) := fun l hl => by
      obtain ⟨t, et, qt⟩ := WP.runBlock_of (hq l hl)
      rw [p l hl, Option.some.injEq] at et
      exact et ▸ qt
    exact ⟨fun l hl => (q l hl).1, ⟨k.gpr, k.mem, k.rd, k.wr, k.mxcsr⟩, fun r hr l hl => (q l hl).2.xmm r hr⟩

theorem vonly_setZ (s : State) (d : XReg) (f : Nat → BitVec 128) : (∀ l < 4, (s.setZ d (f 0) (f 1) (f 2) (f 3)).zlane d l = f l) ∧
    VOnly .avx512 [d] s (s.setZ d (f 0) (f 1) (f 2) (f 3)) :=
  ⟨(setZ_ok s d f).1, ⟨rfl, rfl, rfl, rfl, rfl⟩, (setZ_ok s d f).2.lane⟩

theorem vonly_setY (s : State) (d : XReg) (f : Nat → BitVec 128) : (∀ l < 2, (s.setV .l256 d (f 0) (f 1)).zlane d l = f l) ∧
    VOnly .avx2 [d] s (s.setV .l256 d (f 0) (f 1)) := by
  refine ⟨fun l hl => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr l hl => ?_⟩
  · rw [zlane_lt2 _ _ hl, State.lane_setV256, ifp rfl]
    rcases lane01 hl with rfl | rfl <;> rfl
  · rw [zlane_lt2 _ _ hl, zlane_lt2 _ _ hl, State.lane_setV256, ifn (by simpa using hr)]

theorem vonly_setX (s : State) (d : XReg) (x : BitVec 128) : (∀ l < 1, (s.setXmm d x).zlane d l = x) ∧ VOnly .sse [d] s (s.setXmm d x) := by
  refine ⟨fun l hl => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr l hl => ?_⟩ <;> obtain rfl := Nat.lt_one_iff.mp hl
  · exact (ite_eq_left rfl : (if d = d then x else s.xmm d) = x)
  · exact (ite_eq_right (by simpa using hr) : (if r = d then x else s.xmm r) = s.xmm r)

/-- A load. -/
theorem ld_ok {d : XReg} {p : Reg} {o : Nat} {s : State} (h : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) v.wid) :
    WP isa (.block (ld v d (at_ p o))) s fun s' =>
      (∀ l < v.ln, s'.zlane d l = s.mem.readW (s.gpr p + BitVec.ofNat 64 o + BitVec.ofNat 64 (16 * l)) 128) ∧ VOnly v [d] s s' := by
  cases v
  · have h' : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) 16 := h
    refine WP.block_cons_iff.mpr ⟨_, by simp only [exec, State.load128, ea_atD, h', ite_true, Option.map_some]; rfl, WP.block_nil ?_⟩
    obtain ⟨a, b⟩ := vonly_setX s d (s.mem.readW (s.gpr p + BitVec.ofNat 64 o) 128)
    refine ⟨fun l hl => ?_, b⟩
    rw [a l hl, show l = 0 from Nat.lt_one_iff.mp hl, Nat.mul_zero, add_ofNat_zero]
  · have h' : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) 32 := h
    refine WP.block_cons_iff.mpr ⟨_, by simp only [exec, State.load256, ea_atD, h', ite_true, Option.map_some]; rfl, WP.block_nil ?_⟩
    obtain ⟨a, b⟩ := vonly_setY s d fun l => if l = 0 then (s.mem.readW (s.gpr p + BitVec.ofNat 64 o) 256).extractLsb' 0 128 else
      (s.mem.readW (s.gpr p + BitVec.ofNat 64 o) 256).extractLsb' 128 128
    exact ⟨fun l hl => (a l hl).trans (MlKem.X86_64.lane_readW256 _ _ hl), b⟩
  · have h' : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) 64 := h
    refine WP.block_cons_iff.mpr ⟨_, by simp only [exec, State.load512, ea_atD, h', ite_true, Option.map_some]; rfl, WP.block_nil ?_⟩
    obtain ⟨a, b⟩ := vonly_setZ s d fun l => (s.mem.readW (s.gpr p + BitVec.ofNat 64 o) 512).extractLsb' (128 * l) 128
    exact ⟨fun l hl => by rw [a l hl, lane_readW512 _ _ hl], b⟩

theorem ymm_lane (s : State) (r : XReg) {l : Nat} (hl : l < 2) : (s.ymm r).extractLsb' (8 * (16 * l)) 128 = s.lane r l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [State.ymm, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, BitVec.getLsbD_append]
  rcases lane01 hl with rfl | rfl
  · rw [ite_eq_left (by omega_using [hi]), show 8 * (16 * 0) + i = i by omega_using []]; rfl
  · rw [ite_eq_right (by omega_using []), show 8 * (16 * 1) + i - 128 = i by omega_using []]; rfl

/-- A store: only the bytes at `a` change, and each lane is read back. -/
structure St (v : Vec) (r : XReg) (a : Addr) (s s' : State) : Prop where
  rdw : ∀ l < v.ln, s'.mem.readW (a + BitVec.ofNat 64 (16 * l)) 128 = s.zlane r l
  fr : Frame [⟨a, v.wid⟩] s.mem s'.mem
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mx : s'.mxcsr = s.mxcsr
  lane : ∀ x l, s'.zlane x l = s.zlane x l

theorem zmm_lane (s : State) (r : XReg) (l : Nat) : (s.zmm r).extractLsb' (8 * (16 * l)) 128 = s.zlane r l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, State.zmm, BitVec.getLsbD_append]
  by_cases h : l < 2
  · rw [ite_eq_left (by omega_using [h, hi]), zlane_lt2 s r h, ← ymm_lane s r h, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  · rw [ite_eq_right (by omega_using [h]), State.zlane, ifn h, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    exact congrArg _ (by omega_using [h])

theorem frame_store (m : Mem) (a : Addr) {w n : Nat} (hn : w / 8 = n) (x : BitVec w) : Frame [⟨a, n⟩] m (m.writeW a x) := by
  subst hn
  exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)

theorem st_ok {r : XReg} {p : Reg} {o : Nat} {a : Addr} {s : State} (ha : s.gpr p + BitVec.ofNat 64 o = a) (hw : InRegions s.wr a v.wid) :
    WP isa (.block (st v (at_ p o) r)) s (St v r a s) := by
  refine WP.of_runBlock ?_
  cases v
  · have h' : InRegions s.wr a 16 := hw
    simp only [st, runBlock_cons, runStep_some, runBlock_nil, exec, State.store128, ea_atD, ha, h', ite_true, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl => ?_, frame_store (w := 128) (n := Vec.sse.wid) s.mem a rfl _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    rw [show l = 0 from Nat.lt_one_iff.mp hl, Nat.mul_zero, add_ofNat_zero]
    exact Mem.readW_writeW_self s.mem a 16 (s.xmm r) (by decide)
  · have h' : InRegions s.wr a 32 := hw
    simp only [st, runBlock_cons, runStep_some, runBlock_nil, exec, State.store256, ea_atD, ha, h', ite_true, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl => ?_, frame_store (w := 256) (n := Vec.avx2.wid) s.mem a rfl _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    have hl : l < 2 := hl
    rw [zlane_lt2 _ _ hl, ← ymm_lane s r hl]
    exact (readW_extract _ a (k := 16 * l) (n := 16) (by omega_using [hl])).symm.trans (congrArg (BitVec.extractLsb' (8 * (16 * l)) 128)
      (Mem.readW_writeW_self s.mem a 32 (s.ymm r) (by decide)))
  · have h' : InRegions s.wr a 64 := hw
    simp only [st, runBlock_cons, runStep_some, runBlock_nil, exec, State.store512, ea_atD, ha, h', ite_true, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl => ?_, frame_store (w := 512) (n := Vec.avx512.wid) s.mem a rfl _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    have hl : l < 4 := hl
    rw [← zmm_lane s r l]
    exact (readW_extract _ a (k := 16 * l) (n := 16) (by omega_using [hl])).symm.trans (congrArg (BitVec.extractLsb' (8 * (16 * l)) 128)
      (Mem.readW_writeW_self s.mem a 64 (s.zmm r) (by decide)))

theorem dword_rep (x : BitVec 32) {e : Nat} (he : e < 4) : dword (ofDwords x x x x) e = x := by
  rcases cases4 he with rfl | rfl | rfl | rfl <;> simp

/-- `eax` in every doubleword. -/
theorem bc_ok (r : XReg) (s : State) : WP isa (.block (bc v r)) s fun s' =>
    (∀ l < v.ln, ∀ e < 4, dword (s'.zlane r l) e = (s.gpr .rax).setWidth 32) ∧ VOnly v [r] s s' := by
  have e0 : dword ((0 : BitVec 64) ++ s.gpr .rax) 0 = (s.gpr .rax).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, ifp (by omega_using [hi]), BitVec.getLsbD_setWidth]
    simp [hi]
  have q0 : qword ((0 : BitVec 64) ++ s.gpr .rax) 0 = s.gpr .rax := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, ifp (by omega_using [hi])]; congr 1; omega_using []
  have e1 : dword (s.gpr .rax ++ s.gpr .rax) 0 = (s.gpr .rax).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, ifp (by omega_using [hi]), BitVec.getLsbD_setWidth]
    simp [hi]
  have sh : ∀ a : BitVec 128, shufDwords a 0 = ofDwords (dword a 0) (dword a 0) (dword a 0) (dword a 0) := fun _ => rfl
  refine WP.of_runBlock ?_
  cases v
  · simp only [bc, runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl e he => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun x hx l hl => ?_⟩ <;> obtain rfl := Nat.lt_one_iff.mp hl
    · show dword ((State.setXmm _ r _).xmm r) e = _
      rw [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_self, sh, dword_rep _ he, e0]
    · show (State.setXmm _ r _).xmm x = s.xmm x
      rw [xmm_setXmm, ifn (by simpa using hx), xmm_setXmm, ifn (by simpa using hx)]
  · simp only [bc, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl e he => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun x hx l hl => ?_⟩
    · rw [zlane_lt2 _ _ hl, State.lane_setV256, ifp rfl, RegUpd.xmm_setV, ifp rfl, e0]
      rcases lane01 hl with rfl | rfl <;> simp only [ite_true, ite_false, Nat.one_ne_zero] <;> rw [dword_rep _ he]
    · rw [zlane_lt2 _ _ hl, zlane_lt2 _ _ hl, State.lane_setV256, ifn (by simpa using hx), State.lane_setV128, ifn (by simpa using hx)]
  · simp only [bc, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq, exists_eq_left']
    refine ⟨fun l hl e he => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun x hx l hl => ?_⟩
    · rw [zlane_vpshufd _ _ _ _ _ hl, ifp rfl, zlane_vpbroadcastq _ _ _ _ hl, ifp rfl, RegUpd.xmm_setV, ifp rfl, q0, sh, dword_rep _ he, e1]
    · rw [zlane_vpshufd _ _ _ _ _ hl, ifn (by simpa using hx), zlane_vpbroadcastq _ _ _ _ hl, ifn (by simpa using hx), State.zlane_setV128 _ _ _ _ _ hl,
        ifn (by simpa using hx)]

/-- Part `p` of the sums `k` after `spread`. -/
def part (s : State) (k p : Nat) : BitVec 128 := if p % 2 = 0 then s.zlane .xmm0 (p / 2) else s.zlane (rE k) (p / 2)

theorem rEO : ∀ k < 4, rE k ≠ .xmm0 ∧ rO k ≠ .xmm0 ∧ rE k ≠ rO k := by decide

theorem order_ok {k : Nat} (hk : k < 4) (s : State) : WP isa (.block (order v k)) s fun s' =>
    (∀ l < v.ln, s'.zlane (rE k) l = part s k l ∧ s'.zlane (rO k) l = part s k (v.ln + l)) ∧ VOnly v [rE k, rO k] s s' := by
  obtain ⟨h0, h1, h2⟩ := rEO k hk
  cases v
  · refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨fun l hl => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun x hx l hl => ?_⟩⟩⟩ <;>
      obtain rfl := Nat.lt_one_iff.mp hl
    · constructor
      · show (State.setXmm _ (rE k) _).xmm (rE k) = s.xmm .xmm0
        rw [RegUpd.xmm_setXmm_self]; exact (xmm_setXmm ..).trans (ifn h1.symm _ _)
      · show (State.setXmm _ (rE k) _).xmm (rO k) = s.xmm (rE k)
        rw [xmm_setXmm, ifn h2.symm]; exact (xmm_setXmm ..).trans (ifp rfl _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      show (State.setXmm _ (rE k) _).xmm x = s.xmm x
      rw [xmm_setXmm, ifn hx.1]; exact (xmm_setXmm ..).trans (ifn hx.2 _ _)
  · have e : ∀ a b : Nat → BitVec 128, perm2Lanes a b 0x20 0 = a 0 ∧ perm2Lanes a b 0x20 1 = b 0 ∧ perm2Lanes a b 0x31 0 = a 1 ∧
      perm2Lanes a b 0x31 1 = b 1 := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
    refine WP.of_runBlock ?_
    simp only [order, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq, exists_eq_left', e]
    refine ⟨fun l hl => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun x hx l hl => ?_⟩
    · rw [zlane_lt2 _ _ hl, zlane_lt2 _ _ hl]
      simp only [State.lane_setV256, h2, h2.symm, h1.symm, ite_true, ite_false]
      rcases lane01 hl with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [zlane_lt2 _ _ hl, zlane_lt2 _ _ hl]
      simp only [State.lane_setV256, hx, ite_false]
  · have e : ∀ a b : Nat → BitVec 128, (shuf4Lanes a b 0xEE 0 = a 2 ∧ shuf4Lanes a b 0xEE 1 = a 3 ∧ shuf4Lanes a b 0xEE 2 = b 2 ∧ shuf4Lanes a b 0xEE 3 = b 3) ∧
      (shuf4Lanes a b 0x44 0 = a 0 ∧ shuf4Lanes a b 0x44 1 = a 1 ∧ shuf4Lanes a b 0x44 2 = b 0 ∧ shuf4Lanes a b 0x44 3 = b 1) ∧
      (shuf4Lanes a b 0xD8 0 = a 0 ∧ shuf4Lanes a b 0xD8 1 = a 2 ∧ shuf4Lanes a b 0xD8 2 = b 1 ∧ shuf4Lanes a b 0xD8 3 = b 3) :=
      fun _ _ => ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    refine zsh_ok _ _ _ _ fun s1 ⟨a1, o1⟩ => zsh_ok _ _ _ _ fun s2 ⟨a2, o2⟩ => zsh_ok _ _ _ _ fun s3 ⟨a3, o3⟩ =>
      zsh_ok _ _ _ _ fun s4 ⟨a4, o4⟩ => ?_
    have oo := (o1.trans o2).trans (o3.trans o4)
    refine WP.block_nil ⟨fun l hl => ?_, ⟨oo.gpr, oo.mem, oo.rd, oo.wr, oo.mxcsr⟩, fun x hx l hl => oo.lane x (by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at hx ⊢; exact ⟨⟨hx.2, hx.1⟩, hx.2, hx.1⟩) l hl⟩
    have b1 : ∀ m < 4, s3.zlane (rE k) m = shuf4Lanes (s.zlane .xmm0) (s.zlane (rE k)) 0x44 m := fun m hm => by
      rw [o3.lane _ (by simpa using h2) m hm, a2 m hm, shuf4Lanes_eq, shuf4Lanes_eq]
      split
      · exact o1.lane _ (by simpa using h1.symm) _ (BitVec.isLt _)
      · exact o1.lane _ (by simpa using h2) _ (BitVec.isLt _)
    have b2 : ∀ m < 4, s2.zlane (rO k) m = shuf4Lanes (s.zlane .xmm0) (s.zlane (rE k)) 0xEE m := fun m hm => by
      rw [o2.lane _ (by simpa using h2.symm) m hm, a1 m hm]
    rw [a4 l hl, o4.lane _ (by simpa using h2.symm) l hl, a3 l hl]
    rcases cases4 hl with rfl | rfl | rfl | rfl <;>
      simp only [part, Vec.ln, Nat.reduceMod, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceEqDiff, ite_true, ite_false, e, b1 0 (by decide),
        b1 1 (by decide), b1 2 (by decide), b1 3 (by decide), b2 0 (by decide), b2 1 (by decide), b2 2 (by decide), b2 3 (by decide),
        and_true]

/-! ## What the code computes -/

theorem lane_lt (v : Vec) {k l : Nat} (hk : k < 4) (hl : l < v.ln) : v.ln * k + l < 4 * v.ln := by
  rcases ln_cases v with h | h | h <;> rw [h] at hl ⊢ <;> omega_using [hk, hl]

section
variable (σ : State) (v : Vec)
abbrev pA : Addr := σ.gpr .rdi
abbrev wA : Addr := σ.gpr .rsi
abbrev lA : Addr := σ.gpr .r8
abbrev uA : Addr := σ.gpr .r9
abbrev tau : Nat := (σ.gpr .rdx).toNat
abbrev gam : Nat := (σ.gpr .rcx).toNat
/-- The table. -/
abbrev eA : Addr := wA σ + BitVec.ofNat 64 1376
/-- The offset of window `k`, and halfword `j` of it. -/
abbrev off (k : Nat) : Nat := (coeffAt σ.mem (wA σ) k).toNat
@[inherit_doc off] abbrev T (j k : Nat) : Nat := tV σ.mem (pA σ) (off σ k + j)
/-- The sums of the first `n` windows, and of `m` from the `n`th. -/
abbrev S (n j : Nat) : Nat := sumNat (T σ j) n
@[inherit_doc S] abbrev D (n m j : Nat) : Nat := sumNat (fun r => T σ j (n + r)) m
/-- Coefficient `j` of `c t₀`, and its hint. -/
abbrev ct (j : Nat) : Int := prodAt σ.mem (pA σ) (wA σ) (tau σ) j
@[inherit_doc ct] abbrev hN (j : Nat) : Nat := HintT0.hintAt σ.mem (pA σ) (wA σ) (lA σ) (uA σ) (tau σ) (gam σ) j
/-- Whether coefficient `j` of `c t₀` is in range. -/
abbrev Ok (j : Nat) : Prop := -(gam σ : Int) < ct σ j ∧ ct σ j < gam σ
/-- Constant `k`. -/
def kV (k : Nat) : BitVec 32 := [BitVec.ofNat 32 (4096 * tau σ + gam σ), BitVec.ofInt 32 (4096 * tau σ + 1 - gam σ), BitVec.ofNat 32 (4096 * tau σ + gam σ - 1),
  BitVec.ofNat 32 4190208, BitVec.ofNat 32 8380417].getD k 0

/-- What does not change after the constants. -/
structure Con (s : State) : Prop where
  rdi : s.gpr .rdi = σ.gpr .rdx
  k : ∀ k < 5, ∀ l < v.ln, ∀ e < 4, dword (s.mem.readW (wA σ + BitVec.ofNat 64 (oK k) + BitVec.ofNat 64 (16 * l)) 128) e = kV σ k
  one : ∀ l < v.ln, ∀ e < 4, dword (s.zlane .xmm12 l) e = 1
  tab : ∀ i < 768, (s.mem.readW (eA σ + BitVec.ofNat 64 (2 * i)) 16).toNat = tV σ.mem (pA σ) i
  fr : Frame [wsR (wA σ), ⟨lA σ, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

/-- `n` registers of hints made. -/
structure Dn (n : Nat) (s : State) : Prop where
  lo : ∀ j < 256, coeffAt s.mem (lA σ) j = if j < 4 * (v.ln * n) then BitVec.ofNat 32 (hN σ j) else coeffAt σ.mem (lA σ) j
  cn : ∀ l < v.ln, ∀ e < 4, dword (s.zlane .xmm15 l) e = BitVec.ofNat 32 (sumNat (fun i => hN σ (4 * (v.ln * i + l) + e)) n)
  fl : ∀ l < v.ln, ∀ e < 4, (dword (s.zlane .xmm14 l) e).msb = !decide (∀ i < n, Ok σ (4 * (v.ln * i + l) + e))

/-- What holds in pass `t` with `n` registers of hints, and `x` in `rcx`. -/
structure Env (t : Nat) (x : BitVec 64) (n : Nat) (s : State) : Prop where
  con : Con σ v s
  dn : Dn σ v n s
  rdx : s.gpr .rdx = eA σ + BitVec.ofNat 64 (2 * (32 * (v.ln * t)))
  r8 : s.gpr .r8 = coeffAddr (lA σ) (32 * (v.ln * t))
  r9 : s.gpr .r9 = coeffAddr (uA σ) (32 * (v.ln * t))
  rcx : s.gpr .rcx = x

end

/-- The sums `G` in halfwords, in `rA k`. -/
def Vs (v : Vec) (G : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ l < v.ln, ∀ w < 8,
  (word (s.zlane (rA k) l) w).toNat = G (c0 + (8 * (v.ln * k + l) + w))

/-- The sums `X`, in `rE k` and `rO k`. -/
def Ac (v : Vec) (X : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ l < v.ln, ∀ e < 4,
  (dword (s.zlane (rE k) l) e).toNat = (X (c0 + (8 * (v.ln * k + l) + 2 * e)) + 65536 * X (c0 + (8 * (v.ln * k + l) + (2 * e + 1)))) % 2 ^ 32 ∧
  (dword (s.zlane (rO k) l) e).toNat = X (c0 + (8 * (v.ln * k + l) + (2 * e + 1)))

/-- The sums `X` in doublewords, in `rD j`. -/
def Wd (v : Vec) (X : Nat → Nat) (c0 j : Nat) (s : State) : Prop := ∀ l < v.ln, ∀ e < 4,
  (dword (s.zlane (rD j) l) e).toNat = X (c0 + (4 * (v.ln * j + l) + e))

theorem Vs.keep {G : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Vs v G c0 k s) (hv : ∀ l < v.ln, s'.zlane (rA k) l = s.zlane (rA k) l) : Vs v G c0 k s' :=
  fun l hl w hw => by rw [hv l hl]; exact h l hl w hw

theorem Ac.keep {X : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Ac v X c0 k s)
    (hv : ∀ l < v.ln, s'.zlane (rE k) l = s.zlane (rE k) l ∧ s'.zlane (rO k) l = s.zlane (rO k) l) : Ac v X c0 k s' :=
  fun l hl e he => by rw [(hv l hl).1, (hv l hl).2]; exact h l hl e he

theorem Wd.keep {X : Nat → Nat} {c0 j : Nat} {s s' : State} (h : Wd v X c0 j s) (hv : ∀ l < v.ln, s'.zlane (rD j) l = s.zlane (rD j) l) : Wd v X c0 j s' :=
  fun l hl e he => by rw [hv l hl]; exact h l hl e he

/-- After the first `n` windows. -/
structure Gr (σ : State) (v : Vec) (t : Nat) (x : BitVec 64) (n : Nat) (s : State) : Prop where
  env : Env σ v t x (8 * t) s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (tau σ - n)
  rsi : s.gpr .rsi = coeffAddr (wA σ) n
  acc : ∀ k < 4, Ac v (S σ n) (32 * (v.ln * t)) k s

/-- After `m` windows of the group of `g` from the `n`th. -/
structure Wi (σ : State) (v : Vec) (t : Nat) (x : BitVec 64) (n g m : Nat) (s : State) : Prop where
  env : Env σ v t x (8 * t) s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (tau σ - (n + g))
  rsi : s.gpr .rsi = coeffAddr (wA σ) (n + m)
  acc : ∀ k < 4, Ac v (S σ n) (32 * (v.ln * t)) k s
  sums : ∀ k < 4, Vs v (D σ n m) (32 * (v.ln * t)) k s

/-- What the function needs. -/
structure Pre (σ : State) : Prop where
  rd : σ.rd = [⟨pA σ, 416⟩, ⟨uA σ, 1024⟩]
  wr : σ.wr = [⟨wA σ, 3232⟩, ⟨lA σ, 1024⟩]
  pw : (⟨pA σ, 416⟩ : Region).Disjoint ⟨wA σ, 3232⟩
  pl : (⟨pA σ, 416⟩ : Region).Disjoint ⟨lA σ, 1024⟩
  uw : (⟨uA σ, 1024⟩ : Region).Disjoint ⟨wA σ, 3232⟩
  ul : (⟨uA σ, 1024⟩ : Region).Disjoint ⟨lA σ, 1024⟩
  wl : (⟨wA σ, 3232⟩ : Region).Disjoint ⟨lA σ, 1024⟩
  h : HintPre σ.mem (wA σ) (lA σ) (uA σ) (tau σ) (gam σ)

variable {σ : State}

theorem Con.keep {s s' : State} (h : Con σ v s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s') (hr : Reg.rdi ∉ rs)
    (hl : ∀ l < v.ln, s'.zlane .xmm12 l = s.zlane .xmm12 l) : Con σ v s' :=
  ⟨by rw [hk.gpr hr, h.rdi], by rw [hm]; exact h.k, fun l i e he => by rw [hl l i]; exact h.one l i e he, by rw [hm]; exact h.tab, by rw [hm]; exact h.fr,
    hk.2.1.trans h.rd, hk.2.2.trans h.wr⟩

theorem Env.keep {t n : Nat} {x : BitVec 64} {s s' : State} (h : Env σ v t x n s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hr : ∀ r ∈ [Reg.rdi, .rdx, .r8, .r9, .rcx], r ∉ rs) (hl : ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], ∀ l < v.ln, s'.zlane r l = s.zlane r l) :
    Env σ v t x n s' :=
  ⟨h.con.keep hm hk (hr _ (by decide)) (hl _ (by decide)), ⟨by rw [hm]; exact h.dn.lo, fun l i e he => by rw [hl _ (by decide) l i]; exact h.dn.cn l i e he,
    fun l i e he => by rw [hl _ (by decide) l i]; exact h.dn.fl l i e he⟩, by rw [hk.gpr (hr _ (by decide)), h.rdx], by rw [hk.gpr (hr _ (by decide)), h.r8],
    by rw [hk.gpr (hr _ (by decide)), h.r9], by rw [hk.gpr (hr _ (by decide)), h.rcx]⟩

theorem VOnly.env {t n : Nat} {x : BitVec 64} {rs : List XReg} {s s' : State} (o : VOnly v rs s s') (h : Env σ v t x n s)
    (hr : ∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ rs) : Env σ v t x n s' := h.keep o.mem o.keep (by simp) fun r hr' => o.lane r (hr r hr')

theorem _root_.VG.Proof.MlDsa.X86_64.Arith.WindowsZ.Gz.env {t n : Nat} {x : BitVec 64} {rs : List Reg} {s s' : State} (g : Gz rs s s') (h : Env σ v t x n s)
    (hr : ∀ r ∈ [Reg.rdi, .rdx, .r8, .r9, .rcx], r ∉ rs) : Env σ v t x n s' := h.keep g.mem g.keep hr fun r _ l _ => g.zlane r l

theorem sub1_ok (r : Reg) (s : State) : WP isa (.block [.alu .sub r (.imm 1)]) s fun s' =>
    Gz [r] s s' ∧ s'.gpr r = s.gpr r - 1 ∧ s'.zf = some (s.gpr r - 1 == 0) := by
  vrund
  exact Gz.of (by gonlyd) rfl rfl

theorem S_add (n m j : Nat) : S σ n j + D σ n m j = S σ (n + m) j := (Proof.MlDsa.sumNat_add ..).symm

theorem D_le (n j : Nat) (m : Nat) : D σ n m j ≤ m * 8192 := Proof.MlDsa.sumNat_le fun _ _ => tV_le ..

theorem S_le (n j : Nat) : S σ n j ≤ n * 8192 := Proof.MlDsa.sumNat_le fun _ _ => tV_le ..

/-! ## A window -/

theorem rA_ne : ∀ k < 4, rA k ≠ .xmm13 ∧ ∀ j < k, rA k ∉ [XReg.xmm13, rA j] := by decide

/-- Eight halfwords of each lane added to the first `m` registers. -/
theorem adds_ok {X Y : Nat → Nat} {c0 : Nat} {s : State} (hb : ∀ j, X j + Y j < 65536) (hx : ∀ k < 4, Vs v X c0 k s)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .rax) (64 * v.ln))
    (hy : ∀ i < 32 * v.ln, (s.mem.readW (s.gpr .rax + BitVec.ofNat 64 (2 * i)) 16).toNat = Y (c0 + i)) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun k => ld v .xmm13 (at_ .rax (v.wid * k)) ++ em v [xb .paddw (rA k) .xmm13])) s fun s' =>
      (∀ k < m, Vs v (fun j => X j + Y j) c0 k s') ∧ VOnly v ((List.range m).flatMap fun k => [.xmm13, rA k]) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), VOnly.refl _ s⟩
  | m + 1, hm => by
    have hm4 : m < 4 := hm
    have hw : v.wid * m = 16 * (v.ln * m) := by rw [Vec.wid, Nat.mul_assoc]
    have hu : v.ln * m + v.ln ≤ 4 * v.ln := by rcases ln_cases v with h | h | h <;> rw [h] <;> omega_using [hm4]
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (adds_ok hb hx hr hy m (Nat.le_of_lt hm)) fun s1 ⟨h1, o1⟩ => ?_
    have hn : rA m ∉ (List.range m).flatMap fun k => [XReg.xmm13, rA k] := fun hr => by
      obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
      exact (rA_ne m hm4).2 j (List.mem_range.mp hj) hr
    rw [WP.block_append_iff]
    refine WP.mono (ld_ok (by
      rw [o1.gpr, o1.rd, o1.wr, Vec.wid]
      obtain ⟨r, hr, hc⟩ := hr
      exact ⟨r, hr, SmallBits.contains_off hc (by rw [Nat.mul_assoc]; omega_using [hu])⟩)) fun s2 ⟨a2, o2⟩ => ?_
    refine WP.mono (em_ok (rs := [rA m]) (P := fun l t => ∀ w < 8, word (t.xmm (rA m)) w = word (s2.zlane (rA m) l) w + word (s2.zlane .xmm13 l) w)
      ((by decide +kernel : ∀ k < 4, EmOk [xb .paddw (rA k) .xmm13]) m hm4) fun l _ => ?_) fun s3 ⟨a3, o3⟩ =>
      ⟨fun k hk => ?_, (o1.trans (o2.trans o3)).mono fun _ h => h⟩
    · simp only [xb]
      vrun
      exact ⟨fun w hw => word_paddw _ _ hw, by xonly⟩
    by_cases e : k = m
    · subst e
      intro l hl w hw'
      have hi := lane_lt v hm4 hl
      have := a3 l hl w hw'
      rw [State.zproj_xmm] at this
      have hb' := hb (c0 + (8 * (v.ln * k + l) + w))
      rw [this, a2 l hl, o2.lane _ (by simpa using (rA_ne k hm4).1) l hl, o1.lane _ hn l hl, BitVec.toNat_add, hx k hm4 l hl w hw', word_readW _ _ hw', o1.gpr, o1.mem,
        Offset.add_add, Offset.add_add, hw, show 16 * (v.ln * k) + (16 * l + 2 * w) = 2 * (8 * (v.ln * k + l) + w) by omega_using [], hy _ (by omega_using [hi, hw'])]
      exact Nat.mod_eq_of_lt hb'
    · have hk' : k < m := by omega_using [hk, e]
      refine (h1 k hk').keep fun l hl => (o2.trans o3).lane _ (fun h => ?_) l hl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact (rA_ne k (by omega_using [hk', hm4])).1 h
      · exact (rA_ne m hm4).2 k hk' (by rw [← h]; simp)

section
variable (hp : Pre σ) {t : Nat} (ht : 32 * (v.ln * t) + 32 * v.ln ≤ 256) {x : BitVec 64}
include hp

theorem off_eq {n : Nat} {s : State} (h : Env σ v t x n s) {k : Nat} (hk : k < tau σ) : s.mem.readW (coeffAddr (wA σ) k) 32 = coeffAt σ.mem (wA σ) k := by
  have h61 := hp.h.tau61
  rw [coeffAt_eq]
  refine h.con.fr.readW (Offset.contains_base (wA σ) (d := 4 * k) (n := 4) (k := 244) (by omega_using [hk, h61]) (by omega_using [hk, h61]))
    (fun r hr => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Offset.base_disjoint _ (by decide) (by decide)
  · exact hp.wl.sub_left (Region.sub_prefix (by decide))

/-- The load of an offset. -/
theorem winA_ok {n k : Nat} (hk : k < tau σ) {s : State} (h : Env σ v t x n s) (hs : s.gpr .rsi = coeffAddr (wA σ) k) :
    WP isa (.block [.mov32 .rax (.mem (at_ .rsi 0)), .alu .add .rsi (.imm 4), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rdx)]) s fun s' =>
      s'.gpr .rax = eA σ + BitVec.ofNat 64 (2 * (32 * (v.ln * t) + off σ k)) ∧ s'.gpr .rsi = coeffAddr (wA σ) (k + 1) ∧ Gz [.rax, .rsi] s s' := by
  have h61 := hp.h.tau61
  have hr : InRegions (s.rd ++ s.wr) (coeffAddr (wA σ) k) 4 := ⟨⟨wA σ, 3232⟩, by rw [h.con.wr, hp.wr]; simp,
    Offset.contains_base (wA σ) (d := 4 * k) (n := 4) (k := 3232) (by omega_using [hk, h61]) (by omega_using [hk, h61])⟩
  have e4 : coeffAddr (wA σ) k + 4 = coeffAddr (wA σ) (k + 1) := coeffAddr_add (wA σ) k 1
  vrund [hs, hr, show BitVec.signExtend 64 (4 : BitVec 32) = 4 from rfl]
  refine ⟨?_, e4, ⟨⟨fun r hr => ?_, rfl, rfl⟩, rfl, fun _ _ => rfl⟩⟩
  · rw [off_eq hp h hk, h.rdx, BitVec.add_comm, show BitVec.setWidth 64 (coeffAt σ.mem (wA σ) k) = BitVec.ofNat 64 (off σ k) from (BitVec.ofNat_toNat ..).symm,
      ← BitVec.ofNat_add, Offset.add_add]
    exact congrArg (eA σ + BitVec.ofNat 64 ·) (by omega_using [])
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]

omit hp in
theorem rA_regs : (∀ r ∈ [XReg.xmm12, .xmm14, .xmm15], r ∉ (List.range 4).flatMap fun k => [XReg.xmm13, rA k]) ∧
    ∀ k < 4, rE k ∉ ((List.range 4).flatMap fun k => [XReg.xmm13, rA k]) ∧ rO k ∉ (List.range 4).flatMap fun k => [XReg.xmm13, rA k] := by decide

include ht in
/-- A window added. -/
theorem win_ok {n g m : Nat} (hm : m < g) (hn : n + g ≤ tau σ) (hg : g ≤ 7) {s : State} (h : Wi σ v t x n g m s) :
    WP isa (win v) s fun s' => Wi σ v t x n g (m + 1) s' ∧ s'.gpr .r11 = s.gpr .r11 - 1 ∧ s'.zf = some (s.gpr .r11 - 1 == 0) := by
  have hi : n + m < tau σ := by omega_using [hm, hn]
  have ho : off σ (n + m) ≤ 512 := hp.h.off _ hi
  refine WP.seq (WP.mono (winA_ok hp hi h.env h.rsi) fun s1 ⟨a1, b1, g1⟩ => ?_)
  have e1 := g1.env h.env (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok (X := D σ n m) (Y := fun j => T σ j (n + m)) (c0 := 32 * (v.ln * t)) (fun j => ?_) (fun k hk => (h.sums k hk).keep fun l _ => g1.zlane _ l)
    ?_ (fun i hi' => ?_) 4 (Nat.le_refl 4)) fun s2 ⟨h2, o2⟩ => ?_
  · have := D_le (σ := σ) n j (m + 1)
    have e : D σ n (m + 1) j = D σ n m j + T σ j (n + m) := rfl
    omega_using [this, e, hm, hg]
  · refine ⟨⟨wA σ, 3232⟩, by rw [e1.con.wr, hp.wr]; simp, ?_⟩
    rw [a1, Offset.add_add]
    exact Offset.contains_base (wA σ) (by omega_using [ht, ho]) (by omega_using [ht, ho])
  · rw [a1, Offset.add_add, ← Nat.mul_add]
    refine (e1.con.tab _ (by omega_using [ht, ho, hi'])).trans ?_
    exact congrArg (tV σ.mem (pA σ)) (by omega_using [])
  · refine WP.mono (sub1_ok .r11 s2) fun s3 ⟨g3, r3, z3⟩ => ?_
    have e11 : s2.gpr .r11 = s.gpr .r11 := by rw [o2.gpr, g1.keep.gpr (by decide)]
    refine ⟨⟨g3.env (o2.env e1 rA_regs.1) (by decide), ?_, ?_, fun k hk => ?_, fun k hk => (h2 k hk).keep fun l _ => g3.zlane _ l⟩, by rw [r3, e11], by rw [z3, e11]⟩
    · rw [g3.keep.gpr (by decide), o2.gpr, g1.keep.gpr (by decide), h.r10]
    · rw [g3.keep.gpr (by decide), o2.gpr, b1]; rfl
    · refine (h.acc k hk).keep fun l hl => ?_
      rw [g3.zlane, g3.zlane, o2.lane _ (rA_regs.2 k hk).1 l hl, o2.lane _ (rA_regs.2 k hk).2 l hl, g1.zlane, g1.zlane]
      exact ⟨rfl, rfl⟩

/-! ## A group of windows -/

omit hp in
theorem zer_ok (rs : List XReg) (h : EmOk (zer rs)) (hz : ∀ t : State, WP isa (.block (zer rs)) t fun t' => (∀ r ∈ rs, t'.xmm r = 0) ∧ XOnly rs t t') (s : State) :
    WP isa (.block (em v (zer rs))) s fun s' => (∀ r ∈ rs, ∀ l < v.ln, s'.zlane r l = 0) ∧ VOnly v rs s s' :=
  WP.mono (em_ok (P := fun _ t => ∀ r ∈ rs, t.xmm r = 0) h fun l _ => hz _) fun _ ⟨a, o⟩ => ⟨fun r hr l hl => by
    have := a l hl r hr
    rwa [State.zproj_xmm] at this, o⟩

omit hp in
variable (σ) in
/-- The windows of the group from the `n`th. -/
abbrev gs (n : Nat) : Nat := min 7 (tau σ - n)

omit hp in
theorem gs_ok {n : Nat} (hn : n < tau σ) : 0 < gs σ n ∧ n + gs σ n ≤ tau σ ∧ gs σ n ≤ 7 := by
  unfold gs
  omega_using [hn]

theorem count_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ v t x n s) :
    WP isa (count v) s fun s' => Wi σ v t x n (gs σ n) 0 s' ∧ s'.gpr .r11 = BitVec.ofNat 64 (gs σ n) := by
  have ht64 := hp.h.tau61
  have hgs := gs_ok hn
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (zer_ok [.xmm0, .xmm1, .xmm2, .xmm3] (by decide +kernel) (fun t => by
    simp only [zer, List.map_cons, List.map_nil, xb]
    vrun [xor0]
    exact ⟨by simp, by xonly⟩) s) fun s1 ⟨b1, o1⟩ => ?_
  have e1 := o1.env h.env (by decide)
  have x1 : s1.gpr .r10 = BitVec.ofNat 64 (tau σ - n) := by rw [o1.gpr, h.r10]
  refine WP.mono (Q := fun (s2 : State) => Gz [.r11] s1 s2 ∧ s2.gpr .r11 = BitVec.ofNat 64 7 ∧ s2.cf = some (decide (tau σ - n < 7)))
    (by
      vrund
      refine ⟨Gz.of (by gonlyd) rfl rfl, ?_⟩
      rw [x1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ht64])]; rfl)
    fun s2 ⟨g2, r2, c2⟩ => ?_
  refine WP.seq (WP.mono (Q := fun (s3 : State) => Gz [.r11] s2 s3 ∧ s3.gpr .r11 = BitVec.ofNat 64 (gs σ n))
    (WP.ite (M := isa) (decide (tau σ - n < 7)) c2 (fun hc => ?_) fun hc => ?_) fun s3 ⟨g3, r3⟩ => ?_)
  · vrund
    refine ⟨Gz.of (by gonlyd) rfl rfl, ?_⟩
    rw [g2.keep.gpr (by decide), x1, gs, Nat.min_eq_right (Nat.le_of_lt (of_decide_eq_true hc))]
  · refine WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩, ?_⟩
    rw [r2, gs, Nat.min_eq_left (Nat.le_of_not_lt (of_decide_eq_false hc))]
  refine WP.mono (Q := fun (s4 : State) => Gz [.r10] s3 s4 ∧ s4.gpr .r10 = s3.gpr .r10 - s3.gpr .r11)
    (by vrund; exact Gz.of (by gonlyd) rfl rfl) fun s4 ⟨g4, r4⟩ => ?_
  have e4 := g4.env (g3.env (g2.env e1 (by decide)) (by decide)) (by decide)
  have hl : ∀ r l, s4.zlane r l = s1.zlane r l := fun r l => by rw [g4.zlane, g3.zlane, g2.zlane]
  refine ⟨⟨e4, ?_, ?_, fun k hk => ?_, fun k hk l hl' w hw => ?_⟩, by rw [g4.keep.gpr (by decide), r3]⟩
  · rw [r4, r3, g3.keep.gpr (by decide), g2.keep.gpr (by decide), x1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [ht64, hgs]
  · rw [g4.keep.gpr (by decide), g3.keep.gpr (by decide), g2.keep.gpr (by decide), o1.gpr, h.rsi]; rfl
  · refine (h.acc k hk).keep fun l hl' => ?_
    rw [hl, hl]
    have : ∀ k < 4, rE k ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3] ∧ rO k ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3] := by decide
    exact ⟨o1.lane _ (this k hk).1 l hl', o1.lane _ (this k hk).2 l hl'⟩
  · rw [hl, b1 _ ((by decide : ∀ k < 4, rA k ∈ [XReg.xmm0, .xmm1, .xmm2, .xmm3]) k hk) l hl', word_zero]; rfl

omit hp in
/-- The registers `fl` changes. -/
abbrev flV : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]

omit hp in
theorem regs_a : ∀ k < 4, (∀ r ∈ [rE k, rA k, rO k], r ∈ flV) ∧ ∀ l < 4, k = l ∨ rA k ∉ [rE l, rA l, rO l] ∧ rE k ∉ [rE l, rA l, rO l] ∧ rO k ∉ [rE l, rA l, rO l] := by decide

omit hp in
theorem fl_sse {k : Nat} (hk : k < 4) (t : State) : WP isa (.block (fl k)) t fun t' =>
    (∀ e < 4, dword (t'.xmm (rE k)) e = dword (t.xmm (rE k)) e + dword (t.xmm (rA k)) e ∧
      dword (t'.xmm (rO k)) e = dword (t.xmm (rO k)) e + dword (t.xmm (rA k)) e >>> 16) ∧ XOnly [rE k, rA k, rO k] t t' := by
  rcases cases4 hk with rfl | rfl | rfl | rfl
  all_goals
    simp only [fl, rE, rO, rA, List.getD_cons_zero, List.getD_cons_succ, xb]
    vrun
    refine ⟨fun e he => ?_, by xonly⟩
    rw [dword_paddd _ _ he, dword_paddd _ _ he, dword_psrld _ _ (by decide) he]
    exact ⟨rfl, rfl⟩

omit hp in
theorem flush_one {X G : Nat → Nat} {c0 k : Nat} (hk : k < 4) (hb : ∀ j, X j + G j < 2 ^ 20) {s : State} (hx : Ac v X c0 k s) (hg : Vs v G c0 k s) :
    WP isa (.block (em v (fl k))) s fun s' => Ac v (fun j => X j + G j) c0 k s' ∧ VOnly v [rE k, rA k, rO k] s s' := by
  refine WP.mono (em_ok (P := fun l t' => ∀ e < 4, dword (t'.xmm (rE k)) e = dword (s.zlane (rE k) l) e + dword (s.zlane (rA k) l) e ∧
      dword (t'.xmm (rO k)) e = dword (s.zlane (rO k) l) e + dword (s.zlane (rA k) l) e >>> 16)
    ((by decide +kernel : ∀ k < 4, EmOk (fl k)) k hk) fun l _ => fl_sse hk _) fun s' ⟨a, o⟩ => ⟨fun l hl e he => ?_, o⟩
  obtain ⟨a1, a2⟩ := a l hl e he
  obtain ⟨x1, x2⟩ := hx l hl e he
  have b1 := hb (c0 + (8 * (v.ln * k + l) + (2 * e + 1)))
  have w := dword_words (s.zlane (rA k) l) he
  rw [hg l hl _ (by omega_using [he]), hg l hl _ (by omega_using [he])] at w
  have gl : G (c0 + (8 * (v.ln * k + l) + 2 * e)) < 65536 := by rw [← hg l hl _ (by omega_using [he])]; exact BitVec.isLt _
  rw [State.zproj_xmm] at a1 a2
  rw [a1, a2, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, x1, x2, w]
  dsimp only
  generalize G (c0 + (8 * (v.ln * k + l) + 2 * e)) = p at *
  generalize G (c0 + (8 * (v.ln * k + l) + (2 * e + 1))) = r at *
  constructor
  · omega_using []
  · rw [show (p + 65536 * r) / 2 ^ 16 = r by omega_using [gl]]
    exact Nat.mod_eq_of_lt (Nat.lt_trans b1 (by decide))

omit hp in
theorem flushes_ok {X G : Nat → Nat} {c0 : Nat} (hb : ∀ j, X j + G j < 2 ^ 20) {s : State} (hx : ∀ k < 4, Ac v X c0 k s) (hg : ∀ k < 4, Vs v G c0 k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun k => em v (fl k))) s fun s' =>
      (∀ k < m, Ac v (fun j => X j + G j) c0 k s') ∧ (∀ k < 4, m ≤ k → Ac v X c0 k s' ∧ Vs v G c0 k s') ∧ VOnly v flV s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun k hk _ => ⟨hx k hk, hg k hk⟩, VOnly.refl _ _⟩
  | m + 1, hm => by
    have hm4 : m < 4 := hm
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (flushes_ok hb hx hg m (Nat.le_of_lt hm)) fun s1 ⟨a1, b1, c1⟩ => ?_
    refine WP.mono (flush_one hm4 hb (b1 m hm4 (Nat.le_refl m)).1 (b1 m hm4 (Nat.le_refl m)).2) fun s2 ⟨a2, c2⟩ => ?_
    have kp {Y : Nat → Nat} {k : Nat} (hk : k < 4) (hne : k ≠ m) (h : Ac v Y c0 k s1) : Ac v Y c0 k s2 := by
      have hr := ((regs_a k hk).2 m hm4).resolve_left hne
      exact h.keep fun l hl => ⟨c2.lane _ hr.2.1 l hl, c2.lane _ hr.2.2 l hl⟩
    refine ⟨fun k hk => ?_, fun k hk hmk => ?_, (c1.trans c2).mono fun r hr => ?_⟩
    · by_cases e : k = m
      · rw [e]; exact a2
      · exact kp (by omega_using [hk, hm]) e (a1 k (by omega_using [hk, e]))
    · have hne : k ≠ m := by omega_using [hmk]
      exact ⟨kp hk hne (b1 k hk (by omega_using [hmk])).1, (b1 k hk (by omega_using [hmk])).2.keep fun l hl => c2.lane _ (((regs_a k hk).2 m hm4).resolve_left hne).1 l hl⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · exact (regs_a m hm4).1 r hr

omit hp in
theorem SD_lt (n g : Nat) (hn : n + g ≤ 61) (j : Nat) : S σ n j + D σ n g j < 2 ^ 20 := by
  rw [S_add]
  have := S_le (σ := σ) (n + g) j
  omega_using [this, hn]

theorem flush_ok {n g : Nat} (hng : n + g ≤ tau σ) {s : State} (h : Wi σ v t x n g g s) :
    WP isa (.block ((List.range 4).flatMap (fun k => em v (fl k)) ++ ([.alu .test .r10 (.reg .r10)] : List Instr))) s fun s' =>
      Gr σ v t x (n + g) s' ∧ s'.zf = some (BitVec.ofNat 64 (tau σ - (n + g)) == 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (flushes_ok (SD_lt n g (Nat.le_trans hng hp.h.tau61)) h.acc h.sums 4 (Nat.le_refl 4)) fun s6 ⟨a6, _, o6⟩ => ?_
  refine WP.mono (Q := fun (s7 : State) => Gz [] s6 s7 ∧ s7.zf = some (s6.gpr .r10 == 0))
    (by vrund; exact ⟨Gz.of (by gonlyd) rfl rfl, by rw [BitVec.and_self]⟩) fun s7 ⟨g7, z7⟩ => ?_
  refine ⟨⟨g7.env (o6.env h.env (by decide)) (by decide), ?_, ?_, fun k hk => ?_⟩, by rw [z7, o6.gpr, h.r10]⟩
  · rw [g7.keep.gpr (by decide), o6.gpr, h.r10]
  · rw [g7.keep.gpr (by decide), o6.gpr, h.rsi]
  · have := (a6 k hk).keep fun l _ => ⟨g7.zlane (rE k) l, g7.zlane (rO k) l⟩
    rwa [show (fun j => S σ n j + D σ n g j) = S σ (n + g) from funext (S_add n g)] at this

include ht in
/-- A group of windows added. -/
theorem group_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ v t x n s) :
    WP isa (group v) s fun s' => Gr σ v t x (n + gs σ n) s' ∧ s'.zf = some (BitVec.ofNat 64 (tau σ - (n + gs σ n)) == 0) := by
  have h61 := hp.h.tau61
  obtain ⟨hg, hng, hgg⟩ := gs_ok hn
  exact WP.seq (WP.mono (count_ok hp hn h) fun s1 ⟨h1, r1⟩ => WP.seq (wp_countdown (cnt := .r11) (by omega_using [h61, hng]) hg
    (fun m s => Wi σ v t x n (gs σ n) m s) (fun m hm s h _ => win_ok hp ht hm hng hgg h) (fun s2 h2 => flush_ok hp hng h2) h1 r1))

include ht in
/-- All the windows added. -/
theorem groups_ok {s : State} (h : Gr σ v t x 0 s) : WP isa (.loop (group v) .ne) s (Gr σ v t x (tau σ)) := by
  have h61 := hp.h.tau61
  refine WP.loop (M := isa) (fun k s => ∃ n, k = tau σ - n ∧ n < tau σ ∧ Gr σ v t x n s) ?_ (tau σ) s ⟨0, rfl, hp.h.tau0, h⟩
  rintro k s ⟨n, rfl, hn, hs⟩
  refine WP.mono (group_ok hp ht hn hs) fun s' ⟨h', hz⟩ => ?_
  obtain ⟨hg, hng, _⟩ := gs_ok hn
  generalize gs σ n = g at hz h' hg hng
  have hev : isa.eval .ne s' = some (!decide (tau σ - (n + g) = 0)) := by
    simp only [eval, hz, ofNat64_beq_zero (show tau σ - (n + g) < 2 ^ 64 by omega_using [h61]), Option.map_some]
  by_cases he : n + g = tau σ
  · exact .inl ⟨by rw [hev, he, Nat.sub_self]; rfl, he ▸ h'⟩
  · exact .inr ⟨by rw [hev, decide_eq_false (by omega_using [hng, he])]; rfl, tau σ - (n + g), by omega_using [hg, hn], n + g, rfl, by omega_using [hng, he], h'⟩

omit hp in
theorem zero_ok {s : State} (h : Env σ v t x (8 * t) s) (hs : s.gpr .rsi = wA σ) :
    WP isa (.block (em v (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) ++ ([.mov .r10 (.reg .rdi)] : List Instr))) s (Gr σ v t x 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (zer_ok [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11] (by decide +kernel) (fun t => by
    simp only [zer, List.map_cons, List.map_nil, xb]
    vrun [xor0]
    exact ⟨by simp, by xonly⟩) s) fun s1 ⟨b1, o1⟩ => ?_
  refine WP.mono (Q := fun (s2 : State) => Gz [.r10] s1 s2 ∧ s2.gpr .r10 = s1.gpr .rdi)
    (by vrund; exact Gz.of (by gonlyd) rfl rfl) fun s2 ⟨g2, r2⟩ => ?_
  refine ⟨g2.env (o1.env h (by decide)) (by decide), ?_, ?_, fun k hk l hl e he => ?_⟩
  · rw [r2, o1.gpr, h.con.rdi, Nat.sub_zero, tau, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [g2.keep.gpr (by decide), o1.gpr, hs]; exact (add_ofNat_zero _).symm
  · have hr := (by decide : ∀ k < 4, rE k ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11] ∧ rO k ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) k hk
    rw [g2.zlane, g2.zlane, b1 _ hr.1 l hl, b1 _ hr.2 l hl, show dword (0 : BitVec 128) e = 0 by simp [dword]]
    exact ⟨rfl, rfl⟩

end

/-! ## The sums in doublewords -/

theorem rD_eq (k : Nat) : rD (2 * k) = rE k ∧ rD (2 * k + 1) = rO k := by
  unfold rD
  rw [ite_eq_left (Nat.mul_mod_right 2 k), Nat.mul_div_cancel_left k (by decide), ite_eq_right (by omega_using []), show (2 * k + 1) / 2 = k by omega_using []]
  exact ⟨rfl, rfl⟩

/-- What `spread k` leaves in a lane, from sums `X`. -/
theorem spread_sse {X : Nat → Nat} (hb : ∀ j, X j < 2 ^ 20) {k : Nat} (hk : k < 4) (t : State)
    (hx : ∀ e < 4, (dword (t.xmm (rE k)) e).toNat = (X (2 * e) + 65536 * X (2 * e + 1)) % 2 ^ 32 ∧ (dword (t.xmm (rO k)) e).toNat = X (2 * e + 1)) :
    WP isa (.block (spread k)) t fun t' =>
      (∀ e < 4, (dword (t'.xmm .xmm0) e).toNat = X e ∧ (dword (t'.xmm (rE k)) e).toNat = X (4 + e)) ∧ XOnly [.xmm1, .xmm0, rE k, rO k] t t' := by
  have key : ∀ e < 4, (dword (t.xmm (rE k)) e - dword (t.xmm (rO k)) e <<< 16).toNat = X (2 * e) := fun e he => by
    obtain ⟨x1, x2⟩ := hx e he
    have b := hb (2 * e)
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, x1, x2]
    omega_using [b]
  rcases cases4 hk with rfl | rfl | rfl | rfl
  all_goals
    simp only [spread, rE, rO, List.getD_cons_zero, List.getD_cons_succ, xb, xmov] at hx key ⊢
    vrun [eval_movdqa]
    refine ⟨fun e he => ⟨?_, ?_⟩, by xonly⟩
    · rw [dword_punpckldq' _ _ he]
      split
      · rename_i h
        rw [dword_psubd _ _ (by omega_using [he]), dword_pslld _ _ (by decide) (by omega_using [he])]
        exact (key _ (by omega_using [he])).trans (congrArg X (by omega_using [h]))
      · rename_i h
        exact (hx _ (by omega_using [he])).2.trans (congrArg X (by omega_using [h]))
    · rw [dword_punpckhdq' _ _ he]
      split
      · rename_i h
        rw [dword_psubd _ _ (by omega_using [he]), dword_pslld _ _ (by decide) (by omega_using [he])]
        exact (key _ (by omega_using [he])).trans (congrArg X (by omega_using [h]))
      · rename_i h
        exact (hx _ (by omega_using [he])).2.trans (congrArg X (by omega_using [h]))

theorem split_one {X : Nat → Nat} {c0 k : Nat} (hk : k < 4) (hb : ∀ j, X j < 2 ^ 20) {s : State} (hx : Ac v X c0 k s) :
    WP isa (.block (em v (spread k) ++ order v k)) s fun s' => Wd v X c0 (2 * k) s' ∧ Wd v X c0 (2 * k + 1) s' ∧ VOnly v [.xmm1, .xmm0, rE k, rO k] s s' := by
  rw [WP.block_append_iff]
  refine WP.mono (em_ok (P := fun l t' => ∀ e < 4, (dword (t'.xmm .xmm0) e).toNat = X (c0 + (8 * (v.ln * k + l) + e)) ∧
      (dword (t'.xmm (rE k)) e).toNat = X (c0 + (8 * (v.ln * k + l) + (4 + e))))
    ((by decide +kernel : ∀ k < 4, EmOk (spread k)) k hk) fun l hl => spread_sse (X := fun j => X (c0 + (8 * (v.ln * k + l) + j))) (fun _ => hb _) hk _ (hx l hl))
    fun s1 ⟨a1, o1⟩ => WP.mono (order_ok hk s1) fun s2 ⟨a2, o2⟩ => ?_
  have pt : ∀ p < 2 * v.ln, ∀ e < 4, (dword (part s1 k p) e).toNat = X (c0 + (4 * (v.ln * (2 * k) + p) + e)) := fun p hp e he => by
    have h := a1 (p / 2) (by omega_using [hp]) e he
    rw [State.zproj_xmm, State.zproj_xmm] at h
    have hc : v.ln * (2 * k) = 2 * (v.ln * k) := Nat.mul_left_comm ..
    unfold part
    split
    · exact h.1.trans (congrArg (fun j => X (c0 + j)) (by omega))
    · exact h.2.trans (congrArg (fun j => X (c0 + j)) (by omega))
  refine ⟨fun l hl e he => ?_, fun l hl e he => ?_, (o1.trans o2).mono (by simp)⟩
  · rw [(rD_eq k).1, (a2 l hl).1]; exact pt l (by omega_using [hl]) e he
  · rw [(rD_eq k).2, (a2 l hl).2, pt _ (by omega_using [hl]) e he, Nat.mul_add v.ln, Nat.mul_one, Nat.add_assoc (v.ln * (2 * k))]

theorem regs_d : ∀ j < 8, ∀ k < 4, j / 2 = k ∨ rD j ∉ [XReg.xmm1, .xmm0, rE k, rO k] := by decide

/-- The registers `spread` and `order` change. -/
abbrev spV : List XReg := [.xmm1, .xmm0, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]

theorem regs_s : ∀ k < 4, (∀ r ∈ [XReg.xmm1, .xmm0, rE k, rO k], r ∈ spV) ∧
    ∀ l < 4, k = l ∨ rE k ∉ [XReg.xmm1, .xmm0, rE l, rO l] ∧ rO k ∉ [XReg.xmm1, .xmm0, rE l, rO l] := by decide

theorem splits_ok {X : Nat → Nat} {c0 : Nat} (hb : ∀ j, X j < 2 ^ 20) {s : State} (hx : ∀ k < 4, Ac v X c0 k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun k => em v (spread k) ++ order v k)) s fun s' =>
      (∀ j < 2 * m, Wd v X c0 j s') ∧ (∀ k < 4, m ≤ k → Ac v X c0 k s') ∧ VOnly v spV s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun k hk _ => hx k hk, VOnly.refl _ _⟩
  | m + 1, hm => by
    have hm4 : m < 4 := hm
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (splits_ok hb hx m (Nat.le_of_lt hm)) fun s1 ⟨a1, b1, c1⟩ => ?_
    refine WP.mono (split_one hm4 hb (b1 m hm4 (Nat.le_refl m))) fun s2 ⟨a2, a2', c2⟩ => ⟨fun j hj => ?_, fun k hk hmk => ?_, (c1.trans c2).mono fun r hr => ?_⟩
    · by_cases e : j < 2 * m
      · exact (a1 j e).keep fun l hl => c2.lane _ ((regs_d j (by omega_using [e, hm4]) m hm4).resolve_left (by omega_using [e])) l hl
      · rcases (show j = 2 * m ∨ j = 2 * m + 1 by omega_using [e, hj]) with rfl | rfl
        · exact a2
        · exact a2'
    · have hr := ((regs_s k hk).2 m hm4).resolve_left (by omega_using [hmk])
      exact (b1 k hk (by omega_using [hmk])).keep fun l hl => ⟨c2.lane _ hr.1 l hl, c2.lane _ hr.2 l hl⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · exact (regs_s m hm4).1 r hr

/-! ## The hints in doublewords -/

theorem eq_ofInt {x : BitVec 32} {n : Nat} (h : x.toNat = n) : x = BitVec.ofInt 32 (n : Int) := by
  subst h
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem msb_ofInt {z : Int} (h : -2147483648 ≤ z ∧ z < 2147483648) : (BitVec.ofInt 32 z).msb = decide (z < 0) := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2]

theorem ofInt_sub (a b : Int) : BitVec.ofInt 32 a - BitVec.ofInt 32 b = BitVec.ofInt 32 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem shr31 (x : BitVec 32) : x >>> 31 = if x.msb then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have := x.isLt
  by_cases h : 2 ^ 31 ≤ x.toNat
  · rw [decide_eq_true h, ite_eq_left rfl, show x.toNat / 2 ^ 31 = 1 by omega_using [h, this]]; rfl
  · rw [decide_eq_false h, ite_eq_right (by decide), Nat.div_eq_of_lt (Nat.lt_of_not_le h)]; rfl

/-- 1 where the two are the same. -/
theorem same_word {a u : BitVec 32} (ha : a.toNat < q) (hu : u.toNat < q) : ((u ^^^ a) - 1) >>> 31 = BitVec.ofInt 32 (if a = u then 1 else 0) := by
  by_cases h : a = u
  · subst h; rw [BitVec.xor_self, ite_eq_left rfl]; decide
  · have h1 : (u ^^^ a).toNat < 2 ^ 23 := by
      rw [BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow (Nat.lt_trans hu (by decide)) (Nat.lt_trans ha (by decide))
    have h0 : (u ^^^ a).toNat ≠ 0 := fun e => h (BitVec.xor_eq_zero_iff.mp (BitVec.eq_of_toNat_eq e)).symm
    rw [ite_eq_right h, shr31, eq_ofInt (x := u ^^^ a) rfl, show (1 : BitVec 32) = BitVec.ofInt 32 1 from rfl, ofInt_sub, msb_ofInt (by omega_using [h1]),
      decide_eq_false (by omega_using [h0]), ite_eq_right (by decide)]
    rfl

theorem signed_word {a : BitVec 32} (ha : a.toNat < q) :
    a - ((BitVec.ofNat 32 4190208 - a).sshiftRight (min (31 : BitVec 8).toNat 32) &&& BitVec.ofNat 32 8380417) = BitVec.ofInt 32 (signed a.toNat) := by
  have hm := msb_ofInt (z := (4190208 : Nat) - (a.toNat : Nat)) (by rw [q_eq] at ha; omega_using [ha])
  rw [← ofInt_sub, ← eq_ofInt (x := a) rfl, ← eq_ofInt (x := BitVec.ofNat 32 4190208) (by decide), BitVec.msb_eq_decide] at hm
  rw [sshiftRight31, signed]
  by_cases h : a.toNat ≤ 4190208
  · rw [ite_eq_left (by have := of_decide_eq_false (hm.trans (decide_eq_false (by omega_using [h]))); omega_using [this]), ite_eq_left h,
      show (0 : BitVec 32) &&& BitVec.ofNat 32 8380417 = 0 by decide, ← eq_ofInt (x := a) rfl]
    exact BitVec.sub_zero a
  · rw [ite_eq_right (by have := of_decide_eq_true (hm.trans (decide_eq_true (by omega_using [h]))); omega_using [this]), ite_eq_right h,
      show (-1 : BitVec 32) &&& BitVec.ofNat 32 8380417 = BitVec.ofInt 32 8380417 by decide, ← ofInt_sub, ← eq_ofInt (x := a) rfl]

/-- The hint, from the low bits `s` as a signed number, the sum `d` and 1 in `z` where the high bits are 0. -/
theorem hint_word {s c : Int} {d : BitVec 32} {τ γ : Nat} {Z : Prop} [Decidable Z] (hs : -524288 ≤ s ∧ s ≤ 524288) (hτ : τ ≤ 61) (hγ : 1 ≤ γ ∧ γ ≤ 524288)
    (hc : (d.toNat : Int) = c + 4096 * τ) (hc' : -(4096 * τ : Int) ≤ c ∧ c ≤ 4096 * τ) :
    ((BitVec.ofNat 32 (4096 * τ + γ) - (BitVec.ofInt 32 s + d)) ||| (BitVec.ofInt 32 s + d + BitVec.ofInt 32 (if Z then 1 else 0) - BitVec.ofInt 32 (4096 * τ + 1 - γ))) >>> 31 =
      BitVec.ofNat 32 (if changes γ (s + c) Z then 1 else 0) := by
  have k0 : BitVec.ofNat 32 (4096 * τ + γ) = BitVec.ofInt 32 (4096 * τ + γ) := by
    refine (eq_ofInt (n := 4096 * τ + γ) ?_).trans (congrArg _ (by omega_using []))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hτ, hγ])]
  obtain ⟨z, hz, hz'⟩ : ∃ z : Int, (if Z then 1 else 0) = z ∧ (Z ∧ z = 1 ∨ ¬ Z ∧ z = 0) := ⟨_, rfl, by by_cases h : Z <;> simp [h]⟩
  rw [k0, eq_ofInt (x := d) rfl, hz, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ofInt_sub, ofInt_sub, shr31, BitVec.msb_or,
    msb_ofInt (by omega_using [hs, hτ, hγ, hc, hc']), msb_ofInt (by omega_using [hs, hτ, hγ, hc, hc', hz']), hc, ← Bool.decide_or]
  have e : (4096 * (τ : Int) + γ - (s + (c + 4096 * τ)) < 0 ∨ s + (c + 4096 * τ) + z - (4096 * τ + 1 - γ) < 0) ↔ changes γ (s + c) Z := by
    unfold changes
    rcases hz' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp only [h, not_true, not_false_eq_true, and_false, and_true, or_false] <;> omega_using []
  simp only [e, decide_eq_true_eq]
  split <;> rfl

theorem ok_word {c : Int} {d : BitVec 32} {τ γ : Nat} (hτ : τ ≤ 61) (hγ : 1 ≤ γ ∧ γ ≤ 524288)
    (hc : (d.toNat : Int) = c + 4096 * τ) (hc' : -(4096 * τ : Int) ≤ c ∧ c ≤ 4096 * τ) :
    ((BitVec.ofNat 32 (4096 * τ + γ - 1) - d).msb || (d - BitVec.ofInt 32 (4096 * τ + 1 - γ)).msb) = !decide (-(γ : Int) < c ∧ c < γ) := by
  have k2 : BitVec.ofNat 32 (4096 * τ + γ - 1) = BitVec.ofInt 32 (4096 * τ + γ - 1) := by
    refine (eq_ofInt (n := 4096 * τ + γ - 1) ?_).trans (congrArg _ (by omega_using [hγ]))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hτ, hγ])]
  rw [k2, eq_ofInt (x := d) rfl, ofInt_sub, ofInt_sub, msb_ofInt (by omega_using [hτ, hγ, hc, hc']), msb_ofInt (by omega_using [hτ, hγ, hc, hc']),
    ← Bool.decide_or, ← decide_not]
  exact decide_eq_decide.mpr (by omega_using [hc])

/-! ## The hints of a register -/

/-- `chk1` on a lane. -/
theorem chk1_sse {j : Nat} (hj : j < 8) (t : State) (h1 : ∀ e < 4, dword (t.xmm .xmm12) e = 1) (h2 : ∀ e < 4, dword (t.xmm .xmm2) e = BitVec.ofNat 32 4190208)
    (h3 : ∀ e < 4, dword (t.xmm .xmm3) e = BitVec.ofNat 32 8380417)
    (ha : ∀ e < 4, (dword (t.xmm .xmm0) e).toNat < q ∧ (dword (t.xmm .xmm1) e).toNat < q) :
    WP isa (.block (chk1 (rD j))) t fun t' => (∀ e < 4,
      dword (t'.xmm .xmm0) e = BitVec.ofInt 32 (signed (dword (t.xmm .xmm0) e).toNat) + dword (t.xmm (rD j)) e ∧
      dword (t'.xmm .xmm1) e = BitVec.ofInt 32 (if dword (t.xmm .xmm0) e = dword (t.xmm .xmm1) e then 1 else 0)) ∧ XOnly [.xmm0, .xmm1, .xmm2] t t' := by
  have nD : rD j ≠ .xmm0 ∧ rD j ≠ .xmm1 ∧ rD j ≠ .xmm2 := (by decide : ∀ j < 8, rD j ≠ .xmm0 ∧ rD j ≠ .xmm1 ∧ rD j ≠ .xmm2) j hj
  generalize rD j = r at nD
  simp only [chk1, xb]
  vrun [nD.1, nD.2.1, nD.2.2]
  refine ⟨fun e he => ⟨?_, ?_⟩, by xonly⟩
  · rw [dword_paddd _ _ he, dword_psubd _ _ he, dword_pand, dword_psrad _ _ he, dword_psubd _ _ he, h2 e he, h3 e he, signed_word (ha e he).1]
  · rw [dword_psrld _ _ (by decide) he, dword_psubd _ _ he, dword_pxor, h1 e he]
    exact same_word (ha e he).1 (ha e he).2

theorem chk2_sse (t : State) : WP isa (.block chk2) t fun t' => (∀ e < 4,
      dword (t'.xmm .xmm0) e = ((dword (t.xmm .xmm3) e - dword (t.xmm .xmm0) e) ||| (dword (t.xmm .xmm0) e + dword (t.xmm .xmm1) e - dword (t.xmm .xmm2) e)) >>> 31 ∧
      dword (t'.xmm .xmm15) e = dword (t.xmm .xmm15) e + dword (t'.xmm .xmm0) e) ∧ XOnly [.xmm3, .xmm0, .xmm15] t t' := by
  simp only [chk2, xb]
  vrun
  refine ⟨fun e he => ⟨?_, ?_⟩, by xonly⟩
  · rw [dword_psrld _ _ (by decide) he, dword_por, dword_psubd _ _ he, dword_psubd _ _ he, dword_paddd _ _ he, BitVec.or_comm]; rfl
  · rw [dword_paddd _ _ he]

theorem chk3_sse {j : Nat} (hj : j < 8) (t : State) : WP isa (.block (chk3 (rD j))) t fun t' => (∀ e < 4,
      (dword (t'.xmm .xmm14) e).msb = ((dword (t.xmm .xmm14) e).msb || ((dword (t.xmm .xmm1) e - dword (t.xmm (rD j)) e).msb || (dword (t.xmm (rD j)) e - dword (t.xmm .xmm2) e).msb))) ∧
      XOnly [.xmm1, rD j, .xmm14] t t' := by
  have nD : rD j ≠ .xmm1 ∧ rD j ≠ .xmm2 ∧ rD j ≠ .xmm14 := (by decide : ∀ j < 8, rD j ≠ .xmm1 ∧ rD j ≠ .xmm2 ∧ rD j ≠ .xmm14) j hj
  generalize rD j = r at nD
  simp only [chk3, xb]
  vrun [nD.1, nD.2.1, nD.2.2, nD.1.symm, nD.2.1.symm, nD.2.2.symm]
  refine ⟨fun e he => ?_, by xonly⟩
  rw [dword_por, dword_por, dword_psubd _ _ he, dword_psubd _ _ he, BitVec.msb_or, BitVec.msb_or, Bool.or_assoc]

theorem St.coeff {r : XReg} {p : Addr} {u : Nat} {s s' : State} (h : St v r (coeffAddr p (4 * u)) s s') (hu : u + v.ln ≤ 64) {i : Nat} (hi : i < 256) :
    coeffAt s'.mem p i = if 4 * u ≤ i ∧ i < 4 * (u + v.ln) then dword (s.zlane r (i / 4 - u)) (i % 4) else coeffAt s.mem p i := by
  split
  · rename_i c
    rw [← h.rdw _ (by omega_using [c]), dword_readW _ _ (by omega_using []), coeffAt_eq, coeffAddr, coeffAddr, Offset.add_add, Offset.add_add]
    exact congrArg (fun k => s'.mem.readW (p + BitVec.ofNat 64 k) 32) (by omega_using [c])
  · rename_i c
    rw [coeffAt_eq, coeffAt_eq]
    refine h.fr.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rw [List.mem_singleton.mp hr]
    have := ln_le v
    exact Offset.disjoint p (by unfold Vec.wid; omega_using [c]) (by omega_using [hi]) (by unfold Vec.wid; omega_using [hu, this])

/-- The registers `check` changes, but for the sums. -/
abbrev ckV : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm14, .xmm15]

theorem all_succ {P : Nat → Prop} {n : Nat} : (∀ i < n + 1, P i) ↔ (∀ i < n, P i) ∧ P n :=
  ⟨fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩, fun h i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h.1 i hi
    · exact h.2⟩

section
variable (hp : Pre σ) {t : Nat} (ht : 32 * (v.ln * t) + 32 * v.ln ≤ 256) {x : BitVec 64}
include hp

/-- A constant. -/
theorem ldK_ok {d : XReg} {k : Nat} (hk : k < 5) {s : State} (hc : Con σ v s) (hs : s.gpr .rsi = wA σ) :
    WP isa (.block (ld v d (at_ .rsi (oK k)))) s fun s' => (∀ l < v.ln, ∀ e < 4, dword (s'.zlane d l) e = kV σ k) ∧ VOnly v [d] s s' := by
  have h4 := ln_le v
  refine WP.mono (ld_ok ⟨⟨wA σ, 3232⟩, by rw [hc.wr, hp.wr]; simp, by
    rw [hs]; exact Offset.contains_base _ (by unfold oK oE Vec.wid; omega_using [hk, h4]) (by unfold oK oE; omega_using [hk])⟩) fun s' ⟨a, o⟩ => ⟨fun l hl e he => ?_, o⟩
  rw [a l hl, hs]; exact hc.k k hk l hl e he

omit hp in
/-- A register of coefficients. -/
theorem ldC_ok {d : XReg} {r : Reg} {p : Addr} {j : Nat} {s : State} (hr : (⟨p, 1024⟩ : Region) ∈ s.rd ++ s.wr) (hs : s.gpr r = coeffAddr p (32 * (v.ln * t)))
    (hj : v.ln * (8 * t + j) + v.ln ≤ 64) :
    WP isa (.block (ld v d (at_ r (v.wid * j)))) s fun s' =>
      (∀ l < v.ln, ∀ e < 4, dword (s'.zlane d l) e = coeffAt s.mem p (4 * (v.ln * (8 * t + j) + l) + e)) ∧ VOnly v [d] s s' := by
  have hc : v.ln * (8 * t + j) = 8 * (v.ln * t) + v.ln * j := by rw [Nat.mul_add, Nat.mul_left_comm]
  have hw : v.wid * j = 16 * (v.ln * j) := by rw [Vec.wid, Nat.mul_assoc]
  have ha : s.gpr r + BitVec.ofNat 64 (v.wid * j) = p + BitVec.ofNat 64 (16 * (v.ln * (8 * t + j))) := by
    rw [hs, coeffAddr, Offset.add_add]; exact congrArg (p + BitVec.ofNat 64 ·) (by omega_using [hc, hw])
  refine WP.mono (ld_ok ⟨_, hr, by rw [ha]; exact Offset.contains_base _ (by unfold Vec.wid; omega_using [hj]) (by omega_using [hj])⟩) fun s' ⟨a, o⟩ => ⟨fun l hl e he => ?_, o⟩
  rw [a l hl, ha, dword_readW _ _ he, coeffAt_eq, coeffAddr, Offset.add_add, Offset.add_add]
  exact congrArg (fun k => s.mem.readW (p + BitVec.ofNat 64 k) 32) (by omega_using [])

theorem Con.store {n : Nat} {r : XReg} {s s' : State} (h : Con σ v s) (hs : St v r (coeffAddr (lA σ) (4 * n)) s s') (hn : n + v.ln ≤ 64) : Con σ v s' := by
  have f : Frame [⟨lA σ, 1024⟩] s.mem s'.mem := hs.fr.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by unfold Vec.wid; omega_using [hn])⟩
  have h4 := ln_le v
  refine ⟨by rw [hs.gpr, h.rdi], fun k hk l hl e he => ?_, fun l hl e he => by rw [hs.lane]; exact h.one l hl e he, fun i hi => ?_, h.fr.trans (f.mono (by simp)),
    hs.rd.trans h.rd, hs.wr.trans h.wr⟩
  · rw [← h.k k hk l hl e he, Offset.add_add]
    exact congrArg (dword · e) (f.readW (Offset.contains_base (wA σ) (k := 3232) (by unfold oK oE; omega_using [hk, hl, h4]) (by unfold oK oE; omega_using [hk, hl, h4]))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.wl) (by decide))
  · rw [← h.tab i hi, Offset.add_add]
    exact congrArg BitVec.toNat (f.readW (Offset.contains_base (wA σ) (k := 3232) (by omega_using [hi]) (by omega_using [hi]))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.wl) (by decide))

include ht in
/-- The hints of a register. -/
theorem check_ok {j : Nat} (hj : j < 8) {s : State} (h : Env σ v t x (8 * t + j) s) (hr : s.gpr .rsi = wA σ) (hs : Wd v (S σ (tau σ)) (32 * (v.ln * t)) j s) :
    WP isa (.block (check v (rD j) j)) s fun s' => Env σ v t x (8 * t + j + 1) s' ∧ s'.gpr = s.gpr ∧ ∀ r, r ∉ rD j :: ckV → ∀ l < v.ln, s'.zlane r l = s.zlane r l := by
  have h61 := hp.h.tau61
  have nD : rD j ∉ ckV := (by decide : ∀ j < 8, rD j ∉ ckV) j hj
  have hjj : v.ln * j + v.ln ≤ 8 * v.ln := by rcases ln_cases v with h | h | h <;> rw [h] <;> omega_using [hj]
  have hc : v.ln * (8 * t + j) = 8 * (v.ln * t) + v.ln * j := by rw [Nat.mul_add, Nat.mul_left_comm]
  have hn : v.ln * (8 * t + j) + v.ln ≤ 64 := by omega_using [hc, hjj, ht]
  have idx {l e : Nat} (hl : l < v.ln) (he : e < 4) : 4 * (v.ln * (8 * t + j) + l) + e < 256 := by omega_using [hn, hl, he]
  simp only [check, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ldC_ok (t := t) (p := lA σ) (by rw [h.con.wr, hp.wr]; simp) h.r8 hn) fun s1 ⟨a1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ldC_ok (t := t) (p := uA σ) (by rw [o1.rd, h.con.rd, hp.rd]; simp) (by rw [o1.gpr, h.r9]) hn) fun s2 ⟨a2, o2⟩ => ?_
  rw [WP.block_append_iff]
  have e2 := (o1.trans o2).env h (by decide)
  refine WP.mono (ldK_ok hp (k := 3) (by decide) e2.con (by rw [o2.gpr, o1.gpr, hr])) fun s3 ⟨a3, o3⟩ => ?_
  rw [WP.block_append_iff]
  have e3 := o3.env e2 (by decide)
  refine WP.mono (ldK_ok hp (k := 4) (by decide) e3.con (by rw [o3.gpr, o2.gpr, o1.gpr, hr])) fun s4 ⟨a4, o4⟩ => ?_
  rw [WP.block_append_iff]
  have e4 := o4.env e3 (by decide)
  have o14 := (o1.trans o2).trans (o3.trans o4)
  -- the operands
  have lw : ∀ l < v.ln, ∀ e < 4, dword (s4.zlane .xmm0 l) e = coeffAt σ.mem (lA σ) (4 * (v.ln * (8 * t + j) + l) + e) := fun l hl e he => by
    rw [((o2.trans o3).trans o4).lane _ (by decide) l hl, a1 l hl e he, h.dn.lo _ (idx hl he), ite_eq_right (by omega_using [])]
  have uw : ∀ l < v.ln, ∀ e < 4, dword (s4.zlane .xmm1 l) e = coeffAt σ.mem (uA σ) (4 * (v.ln * (8 * t + j) + l) + e) := fun l hl e he => by
    rw [(o3.trans o4).lane _ (by decide) l hl, a2 l hl e he, o1.mem]
    refine coeffAt_frame h.con.fr (fun r hr => ?_) (idx hl he)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.uw.sub_right (Offset.sub_base _ (by decide))
    · exact hp.ul
  have dw : ∀ l < v.ln, ∀ e < 4, (dword (s4.zlane (rD j) l) e).toNat = S σ (tau σ) (4 * (v.ln * (8 * t + j) + l) + e) := fun l hl e he => by
    rw [o14.lane _ (fun hh => nD ((by decide : ∀ r ∈ [XReg.xmm0] ++ [.xmm1] ++ ([.xmm2] ++ [.xmm3]), r ∈ ckV) _ hh)) l hl, hs l hl e he]
    exact congrArg (S σ (tau σ)) (by omega_using [hc])
  refine WP.mono (em_ok (P := fun l t' => ∀ e < 4,
      dword (t'.xmm .xmm0) e = BitVec.ofInt 32 (signed (dword (s4.zlane .xmm0 l) e).toNat) + dword (s4.zlane (rD j) l) e ∧
      dword (t'.xmm .xmm1) e = BitVec.ofInt 32 (if dword (s4.zlane .xmm0 l) e = dword (s4.zlane .xmm1 l) e then 1 else 0))
    ((by decide +kernel : ∀ j < 8, EmOk (chk1 (rD j))) j hj) fun l hl => chk1_sse hj _ (fun e he => e4.con.one l hl e he)
      (fun e he => (congrArg (dword · e) (o4.lane .xmm2 (by decide) l hl)).trans (a3 l hl e he)) (fun e he => a4 l hl e he) fun e he => ?_) fun s5 ⟨a5, o5⟩ => ?_
  · refine ⟨?_, ?_⟩
    · show (dword (s4.zlane .xmm0 l) e).toNat < q
      rw [lw l hl e he]; exact (hp.h.low _ (idx hl he)).1
    · show (dword (s4.zlane .xmm1 l) e).toNat < q
      rw [uw l hl e he]; exact hp.h.red _ (idx hl he)
  have e5 := o5.env e4 (by decide)
  have i5 : s5.gpr .rsi = wA σ := by rw [o5.gpr, o14.gpr, hr]
  rw [WP.block_append_iff]
  refine WP.mono (ldK_ok hp (k := 0) (by decide) e5.con i5) fun s6 ⟨a6, o6⟩ => ?_
  rw [WP.block_append_iff]
  have e6 := o6.env e5 (by decide)
  refine WP.mono (ldK_ok hp (k := 1) (by decide) e6.con (by rw [o6.gpr, i5])) fun s7 ⟨a7, o7⟩ => ?_
  rw [WP.block_append_iff]
  have e7 := o7.env e6 (by decide)
  refine WP.mono (em_ok (P := fun l t' => ∀ e < 4,
      dword (t'.xmm .xmm0) e = ((dword (s7.zlane .xmm3 l) e - dword (s7.zlane .xmm0 l) e) |||
        (dword (s7.zlane .xmm0 l) e + dword (s7.zlane .xmm1 l) e - dword (s7.zlane .xmm2 l) e)) >>> 31 ∧
      dword (t'.xmm .xmm15) e = dword (s7.zlane .xmm15 l) e + dword (t'.xmm .xmm0) e)
    (by decide +kernel) fun l _ => chk2_sse _) fun s8 ⟨a8, o8⟩ => ?_
  rw [WP.block_append_iff]
  have c8 : Con σ v s8 := e7.con.keep o8.mem o8.keep (by simp) (o8.lane _ (by decide))
  refine WP.mono (ldK_ok hp (k := 2) (by decide) c8 (by rw [o8.gpr, o7.gpr, o6.gpr, i5])) fun s9 ⟨a9, o9⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (em_ok (P := fun l t' => ∀ e < 4, (dword (t'.xmm .xmm14) e).msb = ((dword (s9.zlane .xmm14 l) e).msb ||
      ((dword (s9.zlane .xmm1 l) e - dword (s9.zlane (rD j) l) e).msb || (dword (s9.zlane (rD j) l) e - dword (s9.zlane .xmm2 l) e).msb)))
    ((by decide +kernel : ∀ j < 8, EmOk (chk3 (rD j))) j hj) fun l _ => chk3_sse hj _) fun s10 ⟨a10, o10⟩ => ?_
  have nd (rs : List XReg) (hrs : ∀ r ∈ rs, r ∈ ckV) : rD j ∉ rs := fun hh => nD (hrs _ hh)
  have o59 := (o6.trans o7).trans (o8.trans o9)
  have o49 := o5.trans o59
  have c10 : Con σ v s10 := (o9.trans o10 |> fun o => c8.keep o.mem o.keep (by simp) (o.lane _ (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨by decide, by decide, fun hh => ((by decide : ∀ j < 8, XReg.xmm12 ≠ rD j) j hj) hh, by decide⟩)))
  have gpr : s10.gpr = s.gpr := by rw [o10.gpr, o59.gpr, o5.gpr, o14.gpr]
  have hu : coeffAddr (lA σ) (32 * (v.ln * t)) + BitVec.ofNat 64 (v.wid * j) = coeffAddr (lA σ) (4 * (v.ln * (8 * t + j))) := by
    have hw : v.wid * j = 16 * (v.ln * j) := by rw [Vec.wid, Nat.mul_assoc]
    rw [coeffAddr, coeffAddr, Offset.add_add]; exact congrArg (lA σ + BitVec.ofNat 64 ·) (by omega_using [hc, hw])
  refine WP.mono (st_ok (a := coeffAddr (lA σ) (4 * (v.ln * (8 * t + j)))) (by rw [gpr, h.r8, hu]) ⟨⟨lA σ, 1024⟩, by rw [c10.wr, hp.wr]; simp,
    Offset.contains_base _ (by unfold Vec.wid; omega_using [hn]) (by omega_using [hn])⟩) fun s11 h11 => ?_
  have sm (i : Nat) : (S σ (tau σ) i : Int) = ct σ i + 4096 * tau σ := (Int.sub_add_cancel ..).symm
  have cb (i : Nat) := prodAt_bounds σ.mem (pA σ) (wA σ) (tau σ) i
  have w0 : ∀ l < v.ln, ∀ e < 4, dword (s8.zlane .xmm0 l) e = BitVec.ofNat 32 (hN σ (4 * (v.ln * (8 * t + j) + l) + e)) := fun l hl e he => by
    have b8 := (a8 l hl e he).1
    have b5 := a5 l hl e he
    rw [State.zproj_xmm] at b8
    rw [State.zproj_xmm, State.zproj_xmm] at b5
    have hlow := hp.h.low _ (idx hl he)
    rw [b8, o7.lane _ (by decide) l hl, a6 l hl e he, (o6.trans o7).lane .xmm0 (by decide) l hl, (o6.trans o7).lane .xmm1 (by decide) l hl, a7 l hl e he, b5.1, b5.2,
      lw l hl e he, uw l hl e he]
    exact hint_word ⟨hlow.2.1, hlow.2.2⟩ h61 ⟨hp.h.gam1, hp.h.gam2⟩ (by rw [dw l hl e he, sm]) (cb _)
  have mm : s10.mem = s.mem := by rw [o10.mem, o59.mem, o5.mem, o14.mem]
  have sN : v.ln * (8 * t + j + 1) = v.ln * (8 * t + j) + v.ln := Nat.mul_succ ..
  refine ⟨⟨c10.store hp h11 hn, ⟨fun i hi => ?_, fun l hl e he => ?_, fun l hl e he => ?_⟩, by rw [h11.gpr, gpr, h.rdx], by rw [h11.gpr, gpr, h.r8], by rw [h11.gpr, gpr, h.r9],
    by rw [h11.gpr, gpr, h.rcx]⟩, h11.gpr.trans gpr, fun r hr' l hl => ?_⟩
  · rw [h11.coeff hn hi, mm]
    split
    · rename_i c
      rw [ite_eq_left (by omega_using [sN, c]), (o9.trans o10).lane .xmm0 (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨by decide, by decide, fun hh => nd [.xmm0] (by decide) (by rw [← hh]; simp), by decide⟩) _ (by omega_using [c]), w0 _ (by omega_using [c]) _ (by omega_using [])]
      exact congrArg (fun i => BitVec.ofNat 32 (hN σ i)) (by omega_using [c])
    · rename_i c
      rw [h.dn.lo i hi]
      exact ite_congr (propext (by omega_using [sN, c])) (fun _ => rfl) fun _ => rfl
  · have b8 := (a8 l hl e he).2
    rw [State.zproj_xmm, State.zproj_xmm] at b8
    rw [h11.lane, (o9.trans o10).lane .xmm15 (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by decide, by decide, fun hh => nd [.xmm15] (by decide) (by rw [← hh]; simp), by decide⟩) l hl, b8, w0 l hl e he,
      ((o14.trans o5).trans (o6.trans o7)).lane .xmm15 (by decide) l hl, h.dn.cn l hl e he]
    exact (BitVec.ofNat_add ..).symm
  · have b10 := a10 l hl e he
    rw [State.zproj_xmm] at b10
    rw [h11.lane, b10, a9 l hl e he, (o14.trans (o5.trans o59)).lane .xmm14 (by decide) l hl, h.dn.fl l hl e he, o49.lane _ (nd _ (by decide)) l hl,
      (o8.trans o9).lane .xmm2 (by decide) l hl, a7 l hl e he]
    refine (congrArg _ (ok_word (c := ct σ (4 * (v.ln * (8 * t + j) + l) + e)) h61 ⟨hp.h.gam1, hp.h.gam2⟩ (by rw [dw l hl e he, sm]) (cb _))).trans ?_
    rw [← Bool.not_and, ← Bool.decide_and]
    exact congrArg (! ·) (decide_eq_decide.mpr all_succ.symm)
  · simp only [ckV, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [h11.lane, (o14.trans (o49.trans o10)).lane r (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hr', not_false_eq_true]) l hl]

omit hp in
theorem regs_ck : ∀ j < 8, ∀ m < j, rD j ∉ rD m :: ckV := by decide

include ht in
/-- The hints of a pass. -/
theorem checks_ok {s : State} (h : Env σ v t x (8 * t) s) (hr : s.gpr .rsi = wA σ) (hs : ∀ j < 8, Wd v (S σ (tau σ)) (32 * (v.ln * t)) j s) : ∀ m ≤ 8,
    WP isa (.block ((List.range m).flatMap fun j => check v (rD j) j)) s fun s' => Env σ v t x (8 * t + m) s' ∧ s'.gpr = s.gpr ∧
      ∀ j < 8, m ≤ j → Wd v (S σ (tau σ)) (32 * (v.ln * t)) j s'
  | 0, _ => WP.block_nil ⟨h, rfl, fun j hj _ => hs j hj⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (checks_ok h hr hs m (Nat.le_of_lt hm)) fun s1 ⟨h1, g1, k1⟩ => ?_
    exact WP.mono (check_ok hp ht hm h1 (by rw [g1, hr]) (k1 m hm (Nat.le_refl m))) fun s2 ⟨h2, g2, k2⟩ => ⟨h2, g2.trans g1, fun j hj hmj =>
      (k1 j hj (Nat.le_of_lt hmj)).keep (k2 _ (regs_ck j hj m hmj))⟩

/-! ## A pass -/

omit hp in
theorem back_ok (s : State) : WP isa (.block [.mov .rax (.reg .rdi), .shift .shl .rax 2, .alu .sub .rsi (.reg .rax)]) s fun s' =>
    Gz [.rax, .rsi] s s' ∧ s'.gpr .rsi = s.gpr .rsi - s.gpr .rdi <<< 2 := by
  vrund [execShift]
  exact Gz.of (by gonlyd) rfl rfl

omit hp in
theorem next_ok (v : Vec) (s : State) : WP isa (.block [.alu .add .r8 (.imm (BitVec.ofNat 32 (8 * v.wid))), .alu .add .r9 (.imm (BitVec.ofNat 32 (8 * v.wid))),
        .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * v.wid))), .alu .sub .rcx (.imm 1)]) s fun s' =>
    Gz [.r8, .r9, .rdx, .rcx] s s' ∧ s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 (8 * v.wid) ∧ s'.gpr .r9 = s.gpr .r9 + BitVec.ofNat 64 (8 * v.wid) ∧
      s'.gpr .rdx = s.gpr .rdx + BitVec.ofNat 64 (4 * v.wid) ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have hw : ∀ c ∈ [4, 8], BitVec.signExtend 64 (BitVec.ofNat 32 (c * v.wid)) = BitVec.ofNat 64 (c * v.wid) := by cases v <;> decide
  vrund [hw 4 (by simp), hw 8 (by simp)]
  exact Gz.of (by gonlyd) rfl rfl

include ht in
theorem store_ok {s : State} (h : Gr σ v t x (tau σ) s) :
    WP isa (.block (([.mov .rax (.reg .rdi), .shift .shl .rax 2, .alu .sub .rsi (.reg .rax)] : List Instr) ++
      ((List.range 4).flatMap (fun k => em v (spread k) ++ order v k) ++ ((List.range 8).flatMap (fun j => check v (rD j) j) ++
      ([.alu .add .r8 (.imm (BitVec.ofNat 32 (8 * v.wid))), .alu .add .r9 (.imm (BitVec.ofNat 32 (8 * v.wid))),
        .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * v.wid))), .alu .sub .rcx (.imm 1)] : List Instr))))) s fun s' =>
      (Env σ v (t + 1) (x - 1) (8 * (t + 1)) s' ∧ s'.gpr .rsi = wA σ) ∧ s'.zf = some (x - 1 == 0) := by
  have h61 := hp.h.tau61
  rw [WP.block_append_iff]
  refine WP.mono (back_ok s) fun s0 ⟨g0, r0⟩ => ?_
  have i0 : s0.gpr .rsi = wA σ := by
    rw [r0, h.rsi, h.env.con.rdi, coeffAddr]
    have : σ.gpr .rdx <<< 2 = BitVec.ofNat 64 (4 * tau σ) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [this, BitVec.add_sub_cancel]
  rw [WP.block_append_iff]
  refine WP.mono (splits_ok (fun j => Nat.lt_of_le_of_lt (S_le ..) (by omega_using [h61])) (fun k hk => (h.acc k hk).keep fun l _ => ⟨g0.zlane _ l, g0.zlane _ l⟩) 4 (Nat.le_refl 4))
    fun s1 ⟨a1, _, c1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (checks_ok hp ht (c1.env (g0.env h.env (by decide)) (by decide)) (by rw [c1.gpr, i0]) a1 8 (Nat.le_refl 8)) fun s2 ⟨e2, g2, _⟩ => ?_
  have hs : v.ln * (t + 1) = v.ln * t + v.ln := Nat.mul_succ ..
  refine WP.mono (next_ok v s2) fun s3 ⟨g3, r8, r9, rdx, rcx, z⟩ => ⟨⟨⟨e2.con.keep g3.mem g3.keep (by decide) fun l _ => g3.zlane _ l, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, by rw [z, e2.rcx]⟩
  · exact ⟨by rw [g3.mem]; exact e2.dn.lo, fun l hl => by rw [g3.zlane]; exact e2.dn.cn l hl, fun l hl => by rw [g3.zlane]; exact e2.dn.fl l hl⟩
  · rw [rdx, e2.rdx, Offset.add_add]; exact congrArg (eA σ + BitVec.ofNat 64 ·) (by unfold Vec.wid; omega_using [hs])
  · rw [r8, e2.r8, coeffAddr, coeffAddr, Offset.add_add]; exact congrArg (lA σ + BitVec.ofNat 64 ·) (by unfold Vec.wid; omega_using [hs])
  · rw [r9, e2.r9, coeffAddr, coeffAddr, Offset.add_add]; exact congrArg (uA σ + BitVec.ofNat 64 ·) (by unfold Vec.wid; omega_using [hs])
  · rw [rcx, e2.rcx]
  · rw [g3.keep.gpr (by decide), g2, c1.gpr, i0]

include ht in
theorem pass_ok {s : State} (h : Env σ v t x (8 * t) s) (hs : s.gpr .rsi = wA σ) :
    WP isa (pass v) s fun s' => (Env σ v (t + 1) (x - 1) (8 * (t + 1)) s' ∧ s'.gpr .rsi = wA σ) ∧ s'.zf = some (x - 1 == 0) :=
  WP.seq (WP.mono (zero_ok h hs) fun _ h2 => WP.seq (WP.mono (groups_ok hp ht h2) fun _ h3 => store_ok hp ht h3))

end

/-! ## The table -/

/-- As `SmallBits.sprOk`, of code with a mask for `r` and one for `r <<< n`. -/
def spr2Ok (n : Nat) (M M' : BitVec 64) (p p' : Nat → Bool) (f f' : Nat → Nat) : Bool := (List.range 64).all fun i =>
  let a := M.getLsbD i && p i; let b := M'.getLsbD i && (decide (n ≤ i) && p (i - n))
  (a && !b && p' i && f' i == f i) || (!a && b && p' i && f' i == f (i - n)) || (!a && !b && !p' i)

theorem spr2_bits {n : Nat} {M M' r x : BitVec 64} {p p' : Nat → Bool} {f f' : Nat → Nat} (h : SmallBits.Bits p f r x) (hc : spr2Ok n M M' p p' f f' = true) :
    SmallBits.Bits p' f' ((r &&& M) ||| ((r <<< n) &&& M')) x := fun i hi => by
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, h i hi, decide_eq_true hi, Bool.true_and]
  have hs : (!decide (i < n) && r.getLsbD (i - n)) = (decide (n ≤ i) && p (i - n) && x.getLsbD (f (i - n))) := by
    rw [h (i - n) (by omega_using [hi]), Bool.and_assoc]
    by_cases e : i < n <;> simp [e, Nat.not_le.mpr, Nat.le_of_not_lt]
  rw [hs]
  dsimp only at hc
  generalize (decide (n ≤ i) && p (i - n)) = b at hc ⊢
  cases hM : M.getLsbD i <;> cases hM' : M'.getLsbD i <;> cases ha : p i <;> cases b <;> cases hp : p' i <;> simp_all

/-- A quadword with the four fields of 13 bits at the bottom of `x` in its words. -/
def spW (x : BitVec 64) : BitVec 64 :=
  let r := (x &&& 0x03ffffff) ||| ((x <<< 6) &&& 0x03ffffff00000000)
  (r &&& 0x00001fff00001fff) ||| ((r <<< 3) &&& 0x1fff00001fff0000)

theorem spW_word (x : BitVec 64) {e : Nat} (he : e < 4) : ((spW x).extractLsb' (16 * e) 16).toNat = x.toNat / 2 ^ (13 * e) % 2 ^ 13 := by
  have h0 : SmallBits.Bits (fun _ => true) id x x := fun _ _ => (Bool.true_and _).symm
  have h1 := spr2_bits (p' := fun i => decide (i % 32 < 26)) (f' := fun i => 26 * (i / 32) + i % 32) (n := 6) (M := 0x03ffffff) (M' := 0x03ffffff00000000) h0
    (by decide +kernel)
  have h2 : SmallBits.Bits (fun i => decide (i % 16 < 13)) (fun i => 13 * (i / 16) + i % 16) (spW x) x :=
    spr2_bits (n := 3) (M := 0x00001fff00001fff) (M' := 0x1fff00001fff0000) h1 (by decide +kernel)
  have : (spW x).extractLsb' (16 * e) 16 = (x.extractLsb' (13 * e) 13).setWidth 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', h2 _ (by omega_using [he, hi]), BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_true hi]
    simp only [Bool.true_and, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (show 0 < 16 by decide), Nat.div_eq_of_lt hi, Nat.add_zero]
  rw [this, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 13)) (by decide))

theorem word_qword (x : BitVec 128) {k e : Nat} (he : e < 4) : word x (4 * k + e) = (qword x k).extractLsb' (16 * e) 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [getLsbD_word, qword, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and,
    decide_eq_true (show 16 * e + j < 64 by omega_using [he, hj])]
  exact congrArg _ (by omega_using [])

/-- The constants of the table's loop, in a lane given by `x`. -/
def TabK (x : XReg → BitVec 128) : Prop := (∀ k < 2, qword (x .xmm4) k = 0x03ffffff ∧ qword (x .xmm5) k = 0x03ffffff00000000 ∧
  qword (x .xmm6) k = 0x00001fff00001fff ∧ qword (x .xmm7) k = 0x1fff00001fff0000) ∧ ∀ w < 8, word (x .xmm8) w = 0x2000

theorem TabK.congr {x x' : XReg → BitVec 128} (h : TabK x) (e : ∀ r ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8], x' r = x r) : TabK x' := by
  unfold TabK
  rw [e .xmm4 (by decide), e .xmm5 (by decide), e .xmm6 (by decide), e .xmm7 (by decide), e .xmm8 (by decide)]
  exact h

abbrev sprs : List Instr := spr 6 .xmm4 .xmm5 ++ spr 3 .xmm6 .xmm7 ++ [xmov .xmm2 .xmm8, xb .psubw .xmm2 .xmm0]

theorem sprs_sse (t : State) (h : TabK t.xmm) : WP isa (.block sprs) t fun t' =>
    (∀ k < 2, ∀ e < 4, (word (t'.xmm .xmm0) (4 * k + e)).toNat = (qword (t.xmm .xmm0) k).toNat / 2 ^ (13 * e) % 2 ^ 13 ∧
      (word (t'.xmm .xmm2) (4 * k + e)).toNat = 8192 - (qword (t.xmm .xmm0) k).toNat / 2 ^ (13 * e) % 2 ^ 13) ∧ XOnly [.xmm0, .xmm1, .xmm2] t t' := by
  have key : ∀ y : BitVec 128, (∀ k < 2, qword y k = spW (qword (t.xmm .xmm0) k)) → ∀ k < 2, ∀ e < 4,
      (word y (4 * k + e)).toNat = (qword (t.xmm .xmm0) k).toNat / 2 ^ (13 * e) % 2 ^ 13 := fun y hy k hk e he => by
    rw [word_qword _ he, hy k hk, spW_word _ he]
  simp only [sprs, spr, xb, xmov, List.cons_append, List.nil_append]
  vrun [eval_movdqa]
  generalize hy : XBinOp.eval .por _ _ = y
  have hy' := key y fun k hk => by
    obtain ⟨k4, k5, k6, k7⟩ := h.1 k hk
    rw [← hy]
    simp only [XBinOp.eval, qword_or, qword_and, qword_psllq _ (show (6#8).toNat ≤ 63 by decide) hk,
      qword_psllq _ (show (3#8).toNat ≤ 63 by decide) hk, k4, k5, k6, k7]
    rfl
  refine ⟨fun k hk e he => ⟨hy' k hk e he, ?_⟩, by xonly⟩
  have hb := Nat.mod_lt ((qword (t.xmm .xmm0) k).toNat / 2 ^ (13 * e)) (Nat.two_pow_pos 13)
  rw [word_psubw _ _ (by omega_using [hk, he]), h.2 _ (by omega_using [hk, he]), BitVec.toNat_sub, hy' k hk e he, show (0x2000 : BitVec 16).toNat = 8192 from rfl]
  omega_using [hb]

theorem qword_lo (x : BitVec 64) : qword ((0 : BitVec 64) ++ x) 0 = x := (qword_app _ _ (by decide)).trans (ifp rfl _ _)

/-- The loads of the fields of a lane. -/
theorem ld8_ok {y : Bool} {d t : XReg} (hd : d ≠ t) (o : Nat) {s : State} (h0 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 o) 8)
    (h5 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (o + 5)) 8) : WP isa (.block (ld8 y d t o)) s fun s' =>
      (qword (s'.xmm d) 0 = s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 o) 64 ∧ qword (s'.xmm d) 1 = s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (o + 5)) 64 >>> 12) ∧
      Keep [.rax] s s' ∧ s'.mem = s.mem ∧ ∀ r ∉ [d, t], ∀ l < Ln y, s'.lane r l = s.lane r l := by
  have e : ∀ a b : BitVec 128, qword (XBinOp.eval .punpcklqdq a b) 0 = qword a 0 ∧ qword (XBinOp.eval .punpcklqdq a b) 1 = qword b 0 := fun a b =>
    ⟨(qword_app _ _ (by decide)).trans (ifp rfl _ _), (qword_app _ _ (by decide)).trans (ifn (by decide) _ _)⟩
  have e' : ∀ a b : BitVec 128, qword (VBinOp.sse .vpunpcklqdq |>.eval a b) 0 = qword a 0 ∧ qword (VBinOp.sse .vpunpcklqdq |>.eval a b) 1 = qword b 0 := e
  have l0 : ∀ (s : State) (r : XReg), s.lane r 0 = s.xmm r := fun _ _ => rfl
  cases y
  · simp only [ld8, Bool.cond_false, xb]
    vrund [h0, h5, execShift, hd, e, qword_lo]
    refine ⟨⟨fun r hr => ?_, rfl, rfl⟩, fun r hr l hl => ?_⟩
    · simp only [List.mem_singleton] at hr
      simp only [RegUpd.gpr_setXmm, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]
    · obtain rfl := Nat.lt_one_iff.mp hl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [State.lane, ite_true, xmm_setXmm, hr, ite_false, RegUpd.xmm_setReg, RegUpd.xmm_setFlags]
  · simp only [ld8, Bool.cond_true]
    vrund [h0, h5, execShift, VOp.exec, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.xmm_setV, l0, RegUpd.xmm_setReg, RegUpd.xmm_setFlags, hd, e', qword_lo]
    refine ⟨⟨fun r hr => ?_, rfl, rfl⟩, fun r hr l hl => ?_⟩
    · simp only [List.mem_singleton] at hr
      simp only [RegUpd.gpr_setV, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [State.lane_setV128, hr, ite_false, lane_setReg, lane_setFlags]

/-- The loads of the fields of a step. -/
theorem loads_ok {y : Bool} {s : State} (hr : ∀ o, o + 8 ≤ 13 * Ln y → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 o) 8) :
    WP isa (.block (ld8 y .xmm0 .xmm1 0 ++ (bif y then ld8 y .xmm2 .xmm1 13 ++ ([.vop (.vinserti128 .xmm0 .xmm0 .xmm2 1)] : List Instr) else []))) s fun s' =>
      (∀ l < Ln y, qword (s'.lane .xmm0 l) 0 = s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (13 * l)) 64 ∧
        qword (s'.lane .xmm0 l) 1 = s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (13 * l + 5)) 64 >>> 12) ∧
      Keep [.rax] s s' ∧ s'.mem = s.mem ∧ ∀ r ∉ [XReg.xmm0, .xmm1, .xmm2], ∀ l < Ln y, s'.lane r l = s.lane r l := by
  have h1 : 1 ≤ Ln y := by cases y <;> decide
  rw [WP.block_append_iff]
  refine WP.mono (ld8_ok (by decide) 0 (hr _ (by omega_using [h1])) (hr _ (by omega_using [h1]))) fun s1 ⟨a1, k1, m1, o1⟩ => ?_
  cases y
  · refine WP.block_nil ⟨fun l hl => ?_, k1, m1, fun r hr l hl => o1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.1, hr.2.1⟩) l hl⟩
    obtain rfl := Nat.lt_one_iff.mp hl
    exact a1
  · have e1 : s1.gpr .rdi = s.gpr .rdi := k1.gpr (by decide)
    rw [Bool.cond_true, WP.block_append_iff]
    refine WP.mono (ld8_ok (by decide) 13 (by rw [k1.2.1, k1.2.2, e1]; exact hr _ (by decide)) (by rw [k1.2.1, k1.2.2, e1]; exact hr _ (by decide))) fun s2 ⟨a2, k2, m2, o2⟩ => ?_
    refine WP.block_cons_iff.mpr ⟨s2.setV .l256 .xmm0 (s2.lane .xmm0 0) (s2.xmm .xmm2), rfl, WP.block_nil ?_⟩
    have k : Keep [.rax] s s2 := (k1.trans k2).mono (by simp)
    refine ⟨fun l hl => ?_, ⟨k.1, k.2.1, k.2.2⟩, m2.trans m1, fun r hr l hl => ?_⟩
    · rw [State.lane_setV256, ifp rfl]
      rcases lane01 hl with rfl | rfl
      · rw [ifp rfl, o2 _ (by decide) 0 (by decide)]; exact a1
      · rw [ifn (by decide), a2.1, a2.2, m1, e1]; exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [State.lane_setV256, ifn hr.1, o2 r (by simp [hr]) l hl, o1 r (by simp [hr]) l hl]

/-- `v` in every quadword. -/
theorem cq_ok {y : Bool} (r : XReg) (v : BitVec 64) (s : State) : WP isa (.block (cq y r v)) s fun s' =>
    (∀ l < Ln y, ∀ k < 2, qword (s'.lane r l) k = v) ∧ Keep [.rax] s s' ∧ s'.mem = s.mem ∧ ∀ r' ≠ r, ∀ l < Ln y, s'.lane r' l = s.lane r' l := by
  have e2 : ∀ x : BitVec 64, ∀ k < 2, qword (x ++ x) k = x := fun x k hk => (qword_app _ _ hk).trans (by split <;> rfl)
  have e0 : ∀ k < 2, qword (shufDwords ((0 : BitVec 64) ++ v) 0x44) k = v := fun k hk => by
    refine Eq.trans ?_ (qword_lo v)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    show (qword (ofDwords (dword _ 0) (dword _ 1) (dword _ 0) (dword _ 1)) k).getLsbD i = _
    simp only [qword, BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    generalize (0 : BitVec 64) ++ v = a
    simp only [ofDwords, dword, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    rcases lane01 hk with rfl | rfl
    all_goals
      by_cases h : i < 32
      · simp [h, show ¬ 64 + i < 32 by omega_using [], show ¬ 32 + i < 32 by omega_using [], show 64 + i - 32 = 32 + i by omega_using []]
      · simp [h, show ¬ 64 + i < 32 by omega_using [], show ¬ 64 + i - 32 < 32 by omega_using [], show i - 32 < 32 by omega_using [hi], show 32 + (i - 32) = i by omega_using [h], show 64 + i - 32 - 32 = i by omega_using []]
  cases y
  · simp only [cq, Bool.cond_false, List.cons_append, List.nil_append]
    vrund
    refine ⟨fun l hl k hk => ?_, ⟨fun r' hr => ?_, rfl, rfl⟩, fun r' hr l hl => ?_⟩
    · obtain rfl := Nat.lt_one_iff.mp hl
      simp only [State.lane, ite_true, xmm_setXmm]
      exact e0 k hk
    · simp only [List.mem_singleton] at hr
      simp only [RegUpd.gpr_setXmm, RegUpd.gpr_setReg, hr, ite_false]
    · obtain rfl := Nat.lt_one_iff.mp hl
      simp only [State.lane, ite_true, xmm_setXmm, hr, ite_false]; rfl
  · simp only [cq, Bool.cond_true, List.cons_append, List.nil_append]
    vrund [VOp.exec, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.xmm_setV]
    refine ⟨fun l hl k hk => ?_, ⟨fun r' hr => ?_, rfl, rfl⟩, fun r' hr l hl => ?_⟩
    · rw [State.lane_setV256, ifp rfl]
      rw [ite_self]; exact (e2 _ k hk).trans (qword_lo v)
    · simp only [List.mem_singleton] at hr
      simp only [RegUpd.gpr_setV, RegUpd.gpr_setReg, hr, ite_false]
    · rw [State.lane_setV256, ifn hr, State.lane_setV128, ifn hr]; rfl

/-- The register of the table's code. -/
abbrev yv (y : Bool) : Vec := bif y then .avx2 else .sse

theorem yv_eq (y : Bool) : (yv y).ln = Ln y ∧ Small.wid y = 16 * Ln y ∧ (yv y).wid = 16 * Ln y := by cases y <;> exact ⟨rfl, rfl, rfl⟩

/-- The halfwords from `u` of a table at `p` after a store. -/
theorem St.half {r : XReg} {p : Addr} {u : Nat} {s s' : State} (h : St v r (p + BitVec.ofNat 64 (2 * u)) s s') (hu : u + 8 * v.ln ≤ 768) {i : Nat} (hi : i < 768) :
    s'.mem.readW (p + BitVec.ofNat 64 (2 * i)) 16 =
      if u ≤ i ∧ i < u + 8 * v.ln then word (s.zlane r ((i - u) / 8)) ((i - u) % 8) else s.mem.readW (p + BitVec.ofNat 64 (2 * i)) 16 := by
  split
  · rename_i c
    rw [← h.rdw _ (by omega_using [c]), word_readW _ _ (by omega_using []), Offset.add_add, Offset.add_add]
    exact congrArg (fun k => s'.mem.readW (p + BitVec.ofNat 64 k) 16) (by omega_using [c])
  · rename_i c
    refine h.fr.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rw [List.mem_singleton.mp hr]
    have := ln_le v
    exact Offset.disjoint p (by unfold Vec.wid; omega_using [c]) (by omega_using [hi]) (by unfold Vec.wid; omega_using [hu, this])

/-- After `j` steps of the table's loop from `σ`, with `Ln y` lanes in each. -/
structure Tb (σ : State) (y : Bool) (j : Nat) (s : State) : Prop where
  c : ∀ l < Ln y, TabK fun r => s.lane r l
  tab : ∀ l < 3, ∀ i < 8 * (Ln y * j), (s.mem.readW (eA σ + BitVec.ofNat 64 (2 * (256 * l + i))) 16).toNat = tV σ.mem (pA σ) (256 * l + i)
  rdi : s.gpr .rdi = pA σ + BitVec.ofNat 64 (13 * (Ln y * j))
  r11 : s.gpr .r11 = eA σ + BitVec.ofNat 64 (16 * (Ln y * j))
  gpr : ∀ r, r ∉ [Reg.rax, .rdi, .r10, .r11] → s.gpr r = σ.gpr r
  fr : Frame [⟨eA σ, 1536⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem tabTail_ok (y : Bool) (s : State) : WP isa (.block [.alu .add .rdi (.imm (BitVec.ofNat 32 (13 * Small.wid y / 16))),
      .alu .add .r11 (.imm (BitVec.ofNat 32 (Small.wid y))), .alu .sub .r10 (.imm 1)]) s fun s' =>
    Gz [.rdi, .r10, .r11] s s' ∧ s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (13 * Ln y) ∧ s'.gpr .r11 = s.gpr .r11 + BitVec.ofNat 64 (16 * Ln y) ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have h1 : BitVec.signExtend 64 (BitVec.ofNat 32 (13 * Small.wid y / 16)) = BitVec.ofNat 64 (13 * Ln y) := by cases y <;> decide
  have h2 : BitVec.signExtend 64 (BitVec.ofNat 32 (Small.wid y)) = BitVec.ofNat 64 (16 * Ln y) := by cases y <;> decide
  vrund [h1, h2]
  exact Gz.of (by gonlyd) rfl rfl

theorem sprs_em : laneSseBlock (toY sprs) = some sprs ∧ sseOnly sprs = true := by decide +kernel

/-- The code of a step but for its loads. -/
theorem tabBody_ok {σ : State} (hp : Pre σ) {y : Bool} {j : Nat} (hj : Ln y * j + Ln y ≤ 32) {s : State} (h : Tb σ y j s) :
    WP isa (.block (ld8 y .xmm0 .xmm1 0 ++ (bif y then ld8 y .xmm2 .xmm1 13 ++ ([.vop (.vinserti128 .xmm0 .xmm0 .xmm2 1)] : List Instr) else []) ++
      Small.em y sprs ++ stV y (at_ .r11 0) .xmm0 ++ stV y (at_ .r11 512) .xmm2 ++ stV y (at_ .r11 1024) .xmm0 ++
      ([.alu .add .rdi (.imm (BitVec.ofNat 32 (13 * Small.wid y / 16))), .alu .add .r11 (.imm (BitVec.ofNat 32 (Small.wid y))),
        .alu .sub .r10 (.imm 1)] : List Instr))) s fun s' =>
      Tb σ y (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have hL : Ln y ≤ 2 := AddWindows.Ln_le y
  have L4 : Ln y < 4 := Nat.lt_of_le_of_lt hL (by decide)
  have hrd : ∀ o, o + 8 ≤ 13 * (Ln y * j) + 13 * Ln y → s.mem.readW (pA σ + BitVec.ofNat 64 o) 64 = σ.mem.readW (pA σ + BitVec.ofNat 64 o) 64 := fun o ho =>
    h.fr.readW (Offset.contains_base (pA σ) (k := 416) (by omega_using [ho, hj]) (by omega_using [ho, hj])) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hp.pw.sub_right (Offset.sub_base _ (by decide))) (by decide)
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (loads_ok fun o ho => ?_) fun s1 ⟨a1, k1, m1, o1⟩ => ?_
  · rw [h.rdi, Offset.add_add]
    exact ⟨⟨pA σ, 416⟩, by rw [h.rd, h.wr, hp.rd]; simp, Offset.contains_base _ (by omega_using [ho, hj]) (by omega_using [ho, hj])⟩
  rw [WP.block_append_iff]
  have c1 : ∀ l < Ln y, TabK fun r => s1.lane r l := fun l hl => (h.c l hl).congr fun r hr =>
    o1 r ((by decide : ∀ r ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8], r ∉ [XReg.xmm0, .xmm1, .xmm2]) r hr) l hl
  refine WP.mono (AddWindows.em_ok sprs_em.1 sprs_em.2 fun l hl => sprs_sse _ (c1 l hl)) fun s2 ⟨a2, o2⟩ => ?_
  -- The words of the registers.
  have w0 : ∀ l < Ln y, ∀ w < 8, (word (s2.zlane .xmm0 l) w).toNat = fld σ.mem (pA σ) (8 * (Ln y * j + l) + w) ∧
      (word (s2.zlane .xmm2 l) w).toNat = 8192 - fld σ.mem (pA σ) (8 * (Ln y * j + l) + w) := fun l hl w hw => by
    have h2 : l < 2 := Nat.lt_of_lt_of_le hl hL
    have q := a2 l hl (w / 4) (by omega_using [hw]) (w % 4) (Nat.mod_lt _ (by decide))
    have g : Ln y * j + l < 32 := by omega_using [hj, hl]
    have f := fld_read σ.mem (pA σ) g (Nat.mod_lt w (show 0 < 4 by decide))
    rw [Nat.div_add_mod w 4] at q
    have key : (qword ((s1.proj l).xmm .xmm0) (w / 4)).toNat / 2 ^ (13 * (w % 4)) % 2 ^ 13 = fld σ.mem (pA σ) (8 * (Ln y * j + l) + w) := by
      have a := a1 l hl
      rw [h.rdi, Offset.add_add, Offset.add_add, ← Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_add, hrd _ (by omega_using [hl]), hrd _ (by omega_using [hl])] at a
      rcases (show w / 4 = 0 ∨ w / 4 = 1 by omega_using [hw]) with e | e <;> rw [e]
      · exact (congrArg (fun x : BitVec 64 => x.toNat / 2 ^ (13 * (w % 4)) % 2 ^ 13) a.1).trans (f.1.symm.trans (congrArg (fld σ.mem (pA σ)) (by omega_using [e])))
      · exact (congrArg (fun x : BitVec 64 => x.toNat / 2 ^ (13 * (w % 4)) % 2 ^ 13) a.2).trans (f.2.symm.trans (congrArg (fld σ.mem (pA σ)) (by omega_using [e])))
    rw [key] at q
    rw [zlane_lt2 _ _ h2, zlane_lt2 _ _ h2]
    exact q
  have hv := yv_eq y
  have st_eq : ∀ m r, stV y m r = st (yv y) m r := fun m r => by cases y <;> rfl
  have r11 : s2.gpr .r11 = eA σ + BitVec.ofNat 64 (16 * (Ln y * j)) := by rw [o2.gpr, k1.gpr (by decide), h.r11]
  have ad {t : State} (ht : t.gpr = s2.gpr) (l : Nat) : t.gpr .r11 + BitVec.ofNat 64 (512 * l) = eA σ + BitVec.ofNat 64 (2 * (256 * l + 8 * (Ln y * j))) := by
    rw [ht, r11, Offset.add_add]; exact congrArg (eA σ + BitVec.ofNat 64 ·) (by omega_using [])
  have wi {t : State} (ht : t.wr = s2.wr) {l : Nat} (hl : l < 3) : InRegions t.wr (eA σ + BitVec.ofNat 64 (2 * (256 * l + 8 * (Ln y * j)))) (yv y).wid := by
    refine ⟨⟨wA σ, 3232⟩, by rw [ht, o2.wr, k1.2.2, h.wr, hp.wr]; simp, ?_⟩
    rw [hv.2.2, Offset.add_add]
    exact Offset.contains_base _ (by omega_using [hj, hl]) (by omega_using [hj, hl])
  rw [WP.block_append_iff, st_eq]
  refine WP.mono (st_ok (ad rfl 0) (wi rfl (by decide))) fun s3 h3 => ?_
  rw [WP.block_append_iff, st_eq]
  refine WP.mono (st_ok (ad h3.gpr 1) (wi h3.wr (by decide))) fun s4 h4 => ?_
  rw [WP.block_append_iff, st_eq]
  refine WP.mono (st_ok (ad (h4.gpr.trans h3.gpr) 2) (wi (h4.wr.trans h3.wr) (by decide))) fun s5 h5 => ?_
  refine WP.mono (tabTail_ok y s5) fun s6 ⟨g6, rdi, r11', r10, z⟩ => ?_
  have hs : Ln y * (j + 1) = Ln y * j + Ln y := Nat.mul_succ ..
  have g5 : s5.gpr = s2.gpr := h5.gpr.trans (h4.gpr.trans h3.gpr)
  have ln5 : ∀ r l, s6.zlane r l = s2.zlane r l := fun r l => by rw [g6.zlane, h5.lane, h4.lane, h3.lane]
  have e10 : s5.gpr .r10 = s.gpr .r10 := by rw [g5, o2.gpr, k1.gpr (by decide)]
  refine ⟨⟨fun l hl => ?_, fun l hl i hi => ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_⟩, by rw [r10, e10], by rw [z, e10]⟩
  · have h2 : l < 2 := Nat.lt_of_lt_of_le hl hL
    refine (c1 l hl).congr fun r hr => ?_
    show s6.lane r l = s1.lane r l
    rw [← zlane_lt2 _ _ h2, ln5, zlane_lt2 _ _ h2,
      o2.lane r ((by decide : ∀ r ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8], r ∉ [XReg.xmm0, .xmm1, .xmm2]) r hr) l hl]
  · have hu : ∀ l < 3, 256 * l + 8 * (Ln y * j) + 8 * (yv y).ln ≤ 768 := fun l hl => by rw [hv.1]; omega_using [hl, hj]
    have hi' : 256 * l + i < 768 := by omega_using [hl, hi, hs, hj]
    rw [g6.mem, h5.half (hu 2 (by decide)) hi', h4.half (hu 1 (by decide)) hi', h3.half (hu 0 (by decide)) hi', hv.1, h4.lane, h3.lane, h3.lane]
    by_cases e : i < 8 * (Ln y * j)
    · rw [ifn (by omega_using [e, hj, hl]), ifn (by omega_using [e, hj, hl]), ifn (by omega_using [e, hj, hl]), o2.mem, m1]
      exact h.tab l hl i e
    · have hq : (256 * l + i) / 256 = l ∧ (256 * l + i) % 256 = i := by omega_using [hi, hs, hj]
      have hx : ∀ u, 256 * l + i - u = i - 8 * (Ln y * j) → 8 * (Ln y * j + (256 * l + i - u) / 8) + (256 * l + i - u) % 8 = i := fun u hu => by
        rw [hu]; omega_using [e]
      have hb : ∀ u, 256 * l + i - u = i - 8 * (Ln y * j) → (256 * l + i - u) / 8 < Ln y := fun u hu => by rw [hu]; omega_using [e, hi, hs]
      rw [tV, hq.1, hq.2]
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega_using [hl]) with rfl | rfl | rfl
      · rw [ifn (by omega_using [hi, hj, hs]), ifn (by omega_using [hi, hj, hs]), ifp (by omega_using [hi, e, hs]), ifn (by decide),
          (w0 _ (hb _ (by omega_using [])) _ (Nat.mod_lt _ (by decide))).1, hx _ (by omega_using [])]
      · rw [ifn (by omega_using [hi, hj, hs]), ifp (by omega_using [hi, e, hs]), ifp rfl,
          (w0 _ (hb _ (by omega_using [])) _ (Nat.mod_lt _ (by decide))).2, hx _ (by omega_using [])]
      · rw [ifp (by omega_using [hi, e, hs]), ifn (by decide),
          (w0 _ (hb _ (by omega_using [])) _ (Nat.mod_lt _ (by decide))).1, hx _ (by omega_using [])]
  · rw [rdi, g5, o2.gpr, k1.gpr (by decide), h.rdi, Offset.add_add, hs, Nat.mul_add]
  · rw [r11', g5, r11, Offset.add_add, hs, Nat.mul_add]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g6.keep.gpr (by simp [hr]), g5, o2.gpr, k1.gpr (by simp [hr]), h.gpr r (by simp [hr])]
  · have sb : ∀ l < 3, ∀ r ∈ [(⟨eA σ + BitVec.ofNat 64 (2 * (256 * l + 8 * (Ln y * j))), (yv y).wid⟩ : Region)], ∃ r' ∈ [(⟨eA σ, 1536⟩ : Region)], r.Sub r' :=
      fun l hl r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr, hv.2.2]; exact Offset.sub_base _ (by omega_using [hj, hl])⟩
    rw [g6.mem]
    refine h.fr.trans ?_
    have := ((h3.fr.sub (sb 0 (by decide))).trans (h4.fr.sub (sb 1 (by decide)))).trans (h5.fr.sub (sb 2 (by decide)))
    rwa [o2.mem, m1] at this
  · rw [g6.keep.2.1, h5.rd, h4.rd, h3.rd, o2.rd, k1.2.1, h.rd]
  · rw [g6.keep.2.2, h5.wr, h4.wr, h3.wr, o2.wr, k1.2.2, h.wr]

theorem tabMov_ok (y : Bool) (s : State) : WP isa (.block [.lea .r11 (at_ .rsi oE), .mov32 .r10 (.imm (BitVec.ofNat 32 (512 / Small.wid y)))]) s fun s' =>
    Gz [.r11, .r10] s s' ∧ s'.gpr .r11 = s.gpr .rsi + BitVec.ofNat 64 1376 ∧ s'.gpr .r10 = BitVec.ofNat 64 (32 / Ln y) := by
  have h : (BitVec.ofNat 32 (512 / Small.wid y)).setWidth 64 = BitVec.ofNat 64 (32 / Ln y) := by cases y <;> decide
  vrund [h, oE]
  exact Gz.of (by gonlyd) rfl rfl

/-- The constants of the table's code. -/
theorem tabConsts_ok {σ : State} (y : Bool) : WP isa (.block (cq y .xmm4 0x03ffffff ++ cq y .xmm5 0x03ffffff00000000 ++ cq y .xmm6 0x00001fff00001fff ++
      cq y .xmm7 0x1fff00001fff0000 ++ cst y .xmm8 0x20002000 ++ ([.lea .r11 (at_ .rsi oE), .mov32 .r10 (.imm (BitVec.ofNat 32 (512 / Small.wid y)))] : List Instr))) σ
    fun s => Tb σ y 0 s ∧ s.gpr .r10 = BitVec.ofNat 64 (32 / Ln y) := by
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (cq_ok _ _ _) fun s1 ⟨a1, k1, m1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cq_ok _ _ _) fun s2 ⟨a2, k2, m2, o2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cq_ok _ _ _) fun s3 ⟨a3, k3, m3, o3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (cq_ok _ _ _) fun s4 ⟨a4, k4, m4, o4⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (AddWindows.cst_ok .xmm8 0x20002000 s4) fun s5 ⟨a5, k5, m5, o5⟩ => WP.mono (tabMov_ok y s5) fun s6 ⟨g6, r11, r10⟩ => ?_
  have k := (((((k1.trans k2).trans k3).trans k4).trans k5).trans g6.keep).mono (rs' := [Reg.rax, .r11, .r10]) (by simp)
  have ln : ∀ r, ∀ l < Ln y, s6.lane r l = s5.lane r l := fun r l hl => by
    have h2 := Nat.lt_of_lt_of_le hl (AddWindows.Ln_le y)
    rw [← zlane_lt2 _ _ h2, g6.zlane, zlane_lt2 _ _ h2]
  refine ⟨⟨fun l hl => ⟨fun k hk => ⟨?_, ?_, ?_, ?_⟩, fun w hw => ?_⟩, fun _ _ i hi => absurd hi (Nat.not_lt_zero _), ?_, ?_, fun r hr => ?_, ?_, k.2.1, k.2.2⟩, r10⟩
  · dsimp only; rw [ln _ l hl, o5 _ (by decide) l hl, o4 _ (by decide) l hl, o3 _ (by decide) l hl, o2 _ (by decide) l hl]; exact a1 l hl k hk
  · dsimp only; rw [ln _ l hl, o5 _ (by decide) l hl, o4 _ (by decide) l hl, o3 _ (by decide) l hl]; exact a2 l hl k hk
  · dsimp only; rw [ln _ l hl, o5 _ (by decide) l hl, o4 _ (by decide) l hl]; exact a3 l hl k hk
  · dsimp only; rw [ln _ l hl, o5 _ (by decide) l hl]; exact a4 l hl k hk
  · dsimp only; rw [ln _ l hl, a5 l hl, word_eq_dword _ hw, dword_rep _ (by omega_using [hw])]
    rcases (show w % 2 = 0 ∨ w % 2 = 1 by omega_using []) with e | e <;> rw [e] <;> decide
  · exact (k.gpr (by decide)).trans (add_ofNat_zero _).symm
  · rw [r11, k5.gpr (by decide), k4.gpr (by decide), k3.gpr (by decide), k2.gpr (by decide), k1.gpr (by decide)]
    exact (add_ofNat_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact k.gpr (by simp [hr])
  · rw [g6.mem, m5, m4, m3, m2, m1]; exact Frame.refl _ _

theorem tab_N (y : Bool) : 0 < 32 / Ln y ∧ 32 / Ln y < 2 ^ 64 ∧ Ln y * (32 / Ln y) = 32 ∧ ∀ j < 32 / Ln y, Ln y * j + Ln y ≤ 32 := by
  refine ⟨by cases y <;> decide, by cases y <;> decide, by cases y <;> decide, fun j hj => ?_⟩
  rw [← Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hj) (Nat.mul_div_le ..)

theorem table_ok {σ : State} (hp : Pre σ) (y : Bool) : WP isa (table y) σ (Tb σ y (32 / Ln y)) :=
  WP.seq (WP.mono (tabConsts_ok y) fun _ ⟨h, r⟩ => wp_countdown (cnt := .r10) (tab_N y).2.1 (tab_N y).1 (fun j u => Tb σ y j u)
    (fun j hj _ hu _ => tabBody_ok hp ((tab_N y).2.2.2 j hj) hu) (fun _ h => h) h r)

/-! ## The constants -/

/-- The constants of `ks` are in memory, and only they and `rax`, `rdi` and `r10` changed since `s₀`. -/
structure Ks (σ : State) (v : Vec) (s₀ : State) (ks : List Nat) (s : State) : Prop where
  k : ∀ k ∈ ks, ∀ l < v.ln, ∀ e < 4, dword (s.mem.readW (wA σ + BitVec.ofNat 64 (oK k) + BitVec.ofNat 64 (16 * l)) 128) e = kV σ k
  fr : Frame [⟨wA σ + BitVec.ofNat 64 2912, 320⟩] s₀.mem s.mem
  rdi : s.gpr .rdi = σ.gpr .rdx
  r10 : s.gpr .r10 = σ.gpr .rdx <<< 12
  gpr : ∀ r, r ∉ [Reg.rax, .rdi, .r10] → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem Ks.gz {σ s₀ s s' : State} {ks : List Nat} (h : Ks σ v s₀ ks s) (g : Gz [.rax] s s') : Ks σ v s₀ ks s' :=
  ⟨by rw [g.mem]; exact h.k, by rw [g.mem]; exact h.fr, by rw [g.keep.gpr (by decide), h.rdi], by rw [g.keep.gpr (by decide), h.r10],
    fun r hr => by rw [g.keep.gpr (fun e => hr (by rw [List.mem_singleton.mp e]; decide)), h.gpr r hr], g.keep.2.1.trans h.rd, g.keep.2.2.trans h.wr⟩

theorem putK_ok {σ s₀ s : State} {ks : List Nat} {k : Nat} (hk : k < 5) (hks : ∀ i ∈ ks, i < 5 ∧ i ≠ k) (h : Ks σ v s₀ ks s) (hs : s₀.gpr .rsi = wA σ)
    (hw : (⟨wA σ, 3232⟩ : Region) ∈ s₀.wr) (hv : (s.gpr .rax).setWidth 32 = kV σ k) :
    WP isa (.block (putK v k)) s fun s' => Ks σ v s₀ (k :: ks) s' ∧ s'.gpr = s.gpr := by
  have h4 := ln_le v
  rw [putK, WP.block_append_iff]
  refine WP.mono (bc_ok .xmm0 s) fun s1 ⟨a1, o1⟩ => ?_
  refine WP.mono (st_ok (a := wA σ + BitVec.ofNat 64 (oK k)) (by rw [o1.gpr, h.gpr _ (by decide), hs]) ⟨_, by rw [o1.wr, h.wr]; exact hw,
    Offset.contains_base _ (by unfold oK oE Vec.wid; omega_using [hk, h4]) (by unfold oK oE; omega_using [hk])⟩) fun s2 h2 => ?_
  refine ⟨⟨fun i hi l hl e he => ?_, ?_, by rw [h2.gpr, o1.gpr, h.rdi], by rw [h2.gpr, o1.gpr, h.r10], fun r hr => by rw [h2.gpr, o1.gpr, h.gpr r hr],
    h2.rd.trans (o1.rd.trans h.rd), h2.wr.trans (o1.wr.trans h.wr)⟩, h2.gpr.trans o1.gpr⟩
  · rcases List.mem_cons.mp hi with rfl | hi
    · rw [h2.rdw l hl, a1 l hl e he, hv]
    · obtain ⟨i5, ik⟩ := hks i hi
      rw [← h.k i hi l hl e he, ← o1.mem]
      refine congrArg (dword · e) (h2.fr.readW (r := ⟨wA σ + BitVec.ofNat 64 (oK i), 64⟩) (Offset.contains_base _ (by omega_using [hl, h4]) (by omega_using [hl, h4]))
        (fun r hr => ?_) (by decide))
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by unfold oK oE Vec.wid; omega_using [ik, h4]) (by unfold oK oE; omega_using [i5]) (by unfold oK oE Vec.wid; omega_using [hk, h4])
  · refine h.fr.trans ?_
    have := h2.fr
    rw [o1.mem] at this
    refine this.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    rw [List.mem_singleton.mp hr]
    exact Offset.sub _ (by unfold oK oE; omega_using []) (by unfold oK oE Vec.wid; omega_using [hk, h4])

theorem dword_zero {e : Nat} (he : e < 4) : dword 0 e = 0 := by
  rcases cases4 he with rfl | rfl | rfl | rfl <;> decide

theorem kV_aux (x y : BitVec 64) (hy : 1 ≤ y.toNat) : (x <<< 12 + y).setWidth 32 = BitVec.ofNat 32 (4096 * x.toNat + y.toNat) ∧
    (x <<< 12 - y + 1).setWidth 32 = BitVec.ofInt 32 (4096 * x.toNat + 1 - y.toNat) ∧ (x <<< 12 + y - 1).setWidth 32 = BitVec.ofNat 32 (4096 * x.toNat + y.toNat - 1) := by
  have e : (x <<< 12).toNat = 4096 * x.toNat % 2 ^ 64 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have h1 := y.isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_setWidth, BitVec.toNat_add, e, BitVec.toNat_ofNat]
    omega_using []
  · rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, e, BitVec.toNat_ofInt, show (1 : BitVec 64).toNat = 1 from rfl]
    omega_using [h1]
  · rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add, e, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
    omega_using [hy]

theorem gp0_ok (s : State) : WP isa (.block [.mov .rdi (.reg .rdx), .mov .r10 (.reg .rdi), .shift .shl .r10 12, .mov .rax (.reg .r10), .alu .add .rax (.reg .rcx)]) s fun s' =>
    Gz [.rdi, .r10, .rax] s s' ∧ s'.gpr .rdi = s.gpr .rdx ∧ s'.gpr .r10 = s.gpr .rdx <<< 12 ∧ s'.gpr .rax = s.gpr .rdx <<< 12 + s.gpr .rcx := by
  vrund [execShift]
  exact Gz.of (by gonlyd) rfl rfl

theorem gp1_ok (s : State) : WP isa (.block [.mov .rax (.reg .r10), .alu .sub .rax (.reg .rcx), .alu .add .rax (.imm 1)]) s fun s' =>
    Gz [.rax] s s' ∧ s'.gpr .rax = s.gpr .r10 - s.gpr .rcx + 1 := by
  vrund
  exact Gz.of (by gonlyd) rfl rfl

theorem mov32_ok (r : Reg) (x : BitVec 32) (s : State) : WP isa (.block [.mov32 r (.imm x)]) s fun s' => Gz [r] s s' ∧ s'.gpr r = x.setWidth 64 := by
  vrund
  exact Gz.of (by gonlyd) rfl rfl

theorem gp2_ok (v : Vec) (s : State) : WP isa (.block [.lea .rdx (at_ .rsi oE), .mov32 .rcx (.imm (BitVec.ofNat 32 (128 / v.wid)))]) s fun s' =>
    Gz [.rdx, .rcx] s s' ∧ s'.gpr .rdx = s.gpr .rsi + BitVec.ofNat 64 1376 ∧ s'.gpr .rcx = BitVec.ofNat 64 (8 / v.ln) := by
  have h : (BitVec.ofNat 32 (128 / v.wid)).setWidth 64 = BitVec.ofNat 64 (8 / v.ln) := by cases v <;> decide
  vrund [h, oE]
  exact Gz.of (by gonlyd) rfl rfl

theorem zer2_ok (s : State) : WP isa (.block (em v (zer [.xmm14, .xmm15]))) s fun s' => (∀ r ∈ [XReg.xmm14, .xmm15], ∀ l < v.ln, s'.zlane r l = 0) ∧
    VOnly v [.xmm14, .xmm15] s s' :=
  zer_ok _ (by decide +kernel) (fun t => by
    simp only [zer, List.map_cons, List.map_nil, xb]
    vrun [xor0]
    exact ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl, by xonly⟩) s

/-- Before pass `i`. -/
abbrev Ps (v : Vec) (i : Nat) (σ s : State) : Prop := Env σ v i (s.gpr .rcx) (8 * i) s ∧ s.gpr .rsi = wA σ

theorem consts_ok {σ : State} (hp : Pre σ) {y : Bool} {s : State} (h : Tb σ y (32 / Ln y) s) :
    WP isa (.block (consts v)) s fun s' => Ps v 0 σ s' ∧ s'.gpr .rcx = BitVec.ofNat 64 (8 / v.ln) := by
  obtain ⟨v0, v1, v2⟩ : (σ.gpr .rdx <<< 12 + σ.gpr .rcx).setWidth 32 = kV σ 0 ∧ (σ.gpr .rdx <<< 12 - σ.gpr .rcx + 1).setWidth 32 = kV σ 1 ∧
      (σ.gpr .rdx <<< 12 + σ.gpr .rcx - 1).setWidth 32 = kV σ 2 := kV_aux _ _ hp.h.gam1
  have hs : s.gpr .rsi = wA σ := h.gpr _ (by decide)
  have hw : (⟨wA σ, 3232⟩ : Region) ∈ s.wr := by rw [h.wr, hp.wr]; simp
  have hrx : s.gpr .rdx = σ.gpr .rdx := h.gpr _ (by decide)
  have hrc : s.gpr .rcx = σ.gpr .rcx := h.gpr _ (by decide)
  simp only [consts, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (gp0_ok s) fun s1 ⟨g1, r1, r2, r3⟩ => ?_
  have k1 : Ks σ v s [] s1 := ⟨fun _ h => absurd h List.not_mem_nil, by rw [g1.mem]; exact Frame.refl _ _, by rw [r1, hrx], by rw [r2, hrx],
    fun r hr => g1.keep.gpr (fun e => hr ((by decide : ∀ r ∈ [Reg.rdi, .r10, .rax], r ∈ [Reg.rax, .rdi, .r10]) r e)), g1.keep.2.1, g1.keep.2.2⟩
  rw [WP.block_append_iff]
  refine WP.mono (putK_ok (by decide) (by decide) k1 hs hw (by rw [r3, hrx, hrc, v0])) fun s2 ⟨k2, e2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sub1_ok .rax s2) fun s3 ⟨g3, r3', _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (putK_ok (k := 2) (by decide) (by decide) (k2.gz g3) hs hw (by rw [r3', e2, r3, hrx, hrc, v2])) fun s4 ⟨k4, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (gp1_ok s4) fun s5 ⟨g5, r5⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (putK_ok (k := 1) (by decide) (by decide) (k4.gz g5) hs hw (by rw [r5, k4.r10, k4.gpr _ (by decide), hrc, v1])) fun s6 ⟨k6, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mov32_ok .rax _ s6) fun s7 ⟨g7, r7⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (putK_ok (k := 3) (by decide) (by decide) (k6.gz g7) hs hw (by rw [r7]; rfl)) fun s8 ⟨k8, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mov32_ok .rax _ s8) fun s9 ⟨g9, r9⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (putK_ok (k := 4) (by decide) (by decide) (k8.gz g9) hs hw (by rw [r9]; rfl)) fun s10 ⟨k10, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mov32_ok .rax _ s10) fun s11 ⟨g11, r11⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (bc_ok .xmm12 s11) fun s12 ⟨a12, o12⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zer2_ok s12) fun s13 ⟨a13, o13⟩ => WP.mono (gp2_ok v s13) fun s14 ⟨g14, rdx, rcx⟩ => ?_
  have k11 := k10.gz g11
  have m : s14.mem = s11.mem := by rw [g14.mem, o13.mem, o12.mem]
  have gp : ∀ r, r ∉ [Reg.rdx, .rcx] → s14.gpr r = s11.gpr r := fun r hr => by rw [g14.keep.gpr hr, o13.gpr, o12.gpr]
  have fr : Frame [wsR (wA σ)] σ.mem s14.mem := by
    rw [m]
    refine (h.fr.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).trans (k11.fr.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩) <;>
      rw [List.mem_singleton.mp hr] <;> exact Offset.sub _ (by decide) (by decide)
  have z : ∀ l < v.ln, ∀ e < 4, dword (s14.zlane .xmm14 l) e = 0 ∧ dword (s14.zlane .xmm15 l) e = 0 := fun l hl e he => by
    rw [g14.zlane, g14.zlane, a13 _ (by decide) l hl, a13 _ (by decide) l hl]
    exact ⟨dword_zero he, dword_zero he⟩
  refine ⟨⟨⟨⟨by rw [gp _ (by decide), k11.rdi], fun k hk l hl e he => ?_, fun l hl e he => ?_, fun i hi => ?_, fr.mono (by simp), ?_, ?_⟩, ⟨fun j hj => ?_, fun l hl e he => ?_, fun l hl e he => ?_⟩,
    ?_, ?_, ?_, rfl⟩, by rw [gp _ (by decide), k11.gpr _ (by decide), hs]⟩, rcx⟩
  · rw [m]; exact k11.k k ((by decide : ∀ k < 5, k ∈ [4, 3, 1, 2, 0]) k hk) l hl e he
  · rw [g14.zlane, o13.lane _ (by decide) l hl, a12 l hl e he, r11]; rfl
  · rw [m]
    refine (congrArg BitVec.toNat (k11.fr.readW (r := ⟨eA σ, 1536⟩) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) (fun r hr => ?_) (by decide))).trans ?_
    · rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by decide) (by decide) (by decide)
    · have := h.tab (i / 256) (by omega_using [hi]) (i % 256) (by rw [(tab_N y).2.2.1]; exact Nat.mod_lt _ (by decide))
      rwa [Nat.div_add_mod i 256] at this
  · rw [g14.keep.2.1, o13.rd, o12.rd, k11.rd, h.rd]
  · rw [g14.keep.2.2, o13.wr, o12.wr, k11.wr, h.wr]
  · rw [ifn (by omega_using []), coeffAt_eq, coeffAt_eq, coeffAddr]
    exact fr.readW (r := ⟨lA σ, 1024⟩) (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact (hp.wl.sub_left (Offset.sub_base _ (by decide))).symm) (by decide)
  · exact (z l hl e he).2
  · rw [(z l hl e he).1, decide_eq_true (fun i hi => absurd hi (Nat.not_lt_zero _))]; decide
  · rw [rdx, o13.gpr, o12.gpr, k11.gpr _ (by decide), hs, Nat.mul_zero, add_ofNat_zero]
  · rw [gp _ (by decide), k11.gpr _ (by decide), h.gpr _ (by decide), Nat.mul_zero, Nat.mul_zero]; exact (add_ofNat_zero _).symm
  · rw [gp _ (by decide), k11.gpr _ (by decide), h.gpr _ (by decide), Nat.mul_zero, Nat.mul_zero]; exact (add_ofNat_zero _).symm

/-! ## The result -/

/-- What `fold` leaves. -/
structure Fo (x y : BitVec 128) (s s' : State) : Prop extends XKeep s s' where
  a : s'.xmm .xmm14 = x
  b : s'.xmm .xmm15 = y

theorem fold2_ok (s : State) : WP isa (.block fold.fold2) s
    (Fo (XBinOp.eval .por (s.lane .xmm14 0) (s.lane .xmm14 1)) (XBinOp.eval .paddd (s.lane .xmm15 0) (s.lane .xmm15 1)) s) := by
  refine WP.of_runBlock ?_
  simp only [fold.fold2, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq, exists_eq_left']
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem lo_dword (x : BitVec 128) : BitVec.setWidth 32 (BitVec.extractLsb' 0 64 x) = dword x 0 ∧ BitVec.setWidth 32 (BitVec.extractLsb' 0 64 x >>> 32) = dword x 1 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · simp only [dword, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_true hi, decide_eq_true (show i < 64 by omega_using [hi]), Bool.true_and]
  · simp only [dword, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', decide_eq_true hi,
      decide_eq_true (show 32 + i < 64 by omega_using [hi]), Bool.true_and, Nat.zero_add, Nat.mul_one]

theorem finish_ok (s : State) : WP isa (.block finish) s fun s' => s'.mem = s.mem ∧ s'.gpr .rax =
    ((dword (s.xmm .xmm15) 0 + dword (s.xmm .xmm15) 2) + (dword (s.xmm .xmm15) 1 + dword (s.xmm .xmm15) 3)).setWidth 64 |||
      ((((dword (s.xmm .xmm14) 0 ||| dword (s.xmm .xmm14) 2) ||| (dword (s.xmm .xmm14) 1 ||| dword (s.xmm .xmm14) 3)) >>> 31) ^^^ 1).setWidth 64 <<< 32 := by
  have sh : ∀ a : BitVec 128, shufDwords a 238 = ofDwords (dword a 2) (dword a 3) (dword a 2) (dword a 3) := fun _ => rfl
  have sw : ∀ x : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := fun x => by rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  simp only [finish, xb]
  vrund [execShift, execShift32, (lo_dword _).1, (lo_dword _).2, sh, sw]
  rw [dword_paddd _ _ (by decide), dword_paddd _ _ (by decide), dword_por, dword_por, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_0, dword_ofDwords_1]

theorem sum_two (f : Nat → Nat) : ∀ n, sumNat f (2 * n) = sumNat (fun i => f (2 * i + 0)) n + sumNat (fun i => f (2 * i + 1)) n
  | 0 => rfl
  | n + 1 => by
    have : sumNat f (2 * (n + 1)) = sumNat f (2 * n) + f (2 * n + 0) + f (2 * n + 1) := rfl
    rw [this, sum_two f n, sumNat, sumNat]
    omega_using []

theorem sum_four (f : Nat → Nat) : ∀ n, sumNat f (4 * n) = sumNat (fun i => f (4 * i + 0)) n + sumNat (fun i => f (4 * i + 1)) n +
    sumNat (fun i => f (4 * i + 2)) n + sumNat (fun i => f (4 * i + 3)) n
  | 0 => rfl
  | n + 1 => by
    have : sumNat f (4 * (n + 1)) = sumNat f (4 * n) + f (4 * n + 0) + f (4 * n + 1) + f (4 * n + 2) + f (4 * n + 3) := rfl
    rw [this, sum_four f n, sumNat, sumNat, sumNat, sumNat]
    omega_using []

theorem nor_dec {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] (h : C ↔ A ∧ B) : (!decide A || !decide B) = !decide C := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b, h]

/-- The hints and the bounds of doublewords `e`. -/
structure Fd (σ : State) (n : Nat) (s : State) : Prop where
  cn : ∀ e < 4, dword (s.xmm .xmm15) e = BitVec.ofNat 32 (sumNat (fun i => hN σ (4 * i + e)) n)
  fl : ∀ e < 4, (dword (s.xmm .xmm14) e).msb = !decide (∀ i < n, Ok σ (4 * i + e))

theorem fold2_fd {σ s : State} {n : Nat} {c : Nat → Nat → Nat} {o : Nat → Nat → Prop} [∀ l e, Decidable (o l e)]
    (hc : ∀ l < 2, ∀ e < 4, dword (s.lane .xmm15 l) e = BitVec.ofNat 32 (c l e)) (ho : ∀ l < 2, ∀ e < 4, (dword (s.lane .xmm14 l) e).msb = !decide (o l e))
    (c' : ∀ e, sumNat (fun i => hN σ (4 * i + e)) n = c 0 e + c 1 e) (o' : ∀ e, (∀ i < n, Ok σ (4 * i + e)) ↔ o 0 e ∧ o 1 e) :
    WP isa (.block fold.fold2) s fun s' => Fd σ n s' ∧ s'.mem = s.mem :=
  WP.mono (fold2_ok s) fun s' h => ⟨⟨fun e he => by
    rw [h.b, dword_paddd _ _ he, hc 0 (by decide) e he, hc 1 (by decide) e he, ← BitVec.ofNat_add, c'], fun e he => by
    rw [h.a, dword_por, BitVec.msb_or, ho 0 (by decide) e he, ho 1 (by decide) e he, nor_dec (o' e)]⟩, h.mem⟩

theorem fold_ok {σ s : State} (h : Dn σ v (8 * (8 / v.ln)) s) : WP isa (.block (fold v)) s fun s' => Fd σ 64 s' ∧ s'.mem = s.mem := by
  cases v
  · refine WP.block_nil ⟨⟨fun e he => (h.cn 0 (by decide) e he).trans ?_, fun e he => (h.fl 0 (by decide) e he).trans ?_⟩, rfl⟩
    · exact congrArg (fun f => BitVec.ofNat 32 (sumNat f 64)) (funext fun i => congrArg (hN σ) (by rw [show Vec.sse.ln = 1 from rfl, Nat.one_mul, Nat.add_zero]))
    · refine congrArg (!·) (decide_eq_decide.mpr ⟨fun h i hi => ?_, fun h i hi => ?_⟩)
      · have := h i hi; rwa [show Vec.sse.ln = 1 from rfl, Nat.one_mul, Nat.add_zero] at this
      · rw [show Vec.sse.ln = 1 from rfl, Nat.one_mul, Nat.add_zero]; exact h i hi
  · refine fold2_fd (fun l hl e he => (congrArg (dword · e) (zlane_lt2 s _ hl).symm).trans (h.cn l hl e he))
      (fun l hl e he => (congrArg (fun x => (dword x e).msb) (zlane_lt2 s _ hl).symm).trans (h.fl l hl e he)) (fun e => ?_) fun e => ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun ⟨h0, h1⟩ i hi => ?_⟩
    · exact sum_two (fun i => hN σ (4 * i + e)) 32
    · exact h _ (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hi (by decide)) (by decide))
    · have hi : i < 32 := hi
      exact h (2 * i + 1) (by omega_using [hi])
    · rcases (show i = 2 * (i / 2) + 0 ∨ i = 2 * (i / 2) + 1 by omega_using []) with e' | e' <;> rw [e']
      · exact h0 (i / 2) (show i / 2 < 32 by omega_using [hi])
      · exact h1 (i / 2) (show i / 2 < 32 by omega_using [hi])
  · have sh : ∀ a : Nat → BitVec 128, shuf4Lanes a a 0x4E 0 = a 2 ∧ shuf4Lanes a a 0x4E 1 = a 3 := fun _ => ⟨rfl, rfl⟩
    refine zsh_ok _ _ _ _ fun s1 ⟨a1, o1⟩ => WindowsZ.zb_ok _ _ _ _ fun s2 ⟨a2, o2⟩ => zsh_ok _ _ _ _ fun s3 ⟨a3, o3⟩ =>
      WindowsZ.zb_ok _ _ _ _ fun s4 ⟨a4, o4⟩ => ?_
    have e14 : ∀ l < 2, s4.lane .xmm14 l = XBinOp.eval .por (s.zlane .xmm14 l) (s.zlane .xmm14 (l + 2)) := fun l hl => by
      have l4 : l < 4 := Nat.lt_trans hl (by decide)
      rw [← zlane_lt2 _ _ hl, o4.lane _ (by decide) l l4, o3.lane _ (by decide) l l4, a2 l l4, a1 l l4, o1.lane _ (by decide) l l4]
      rcases lane01 hl with rfl | rfl <;> rfl
    have e15 : ∀ l < 2, s4.lane .xmm15 l = XBinOp.eval .paddd (s.zlane .xmm15 l) (s.zlane .xmm15 (l + 2)) := fun l hl => by
      have l4 : l < 4 := Nat.lt_trans hl (by decide)
      have o12 : ∀ m < 4, s2.zlane .xmm15 m = s.zlane .xmm15 m := fun m hm => by rw [o2.lane _ (by decide) m hm, o1.lane _ (by decide) m hm]
      rw [← zlane_lt2 _ _ hl, a4 l l4, a3 l l4, o3.lane _ (by decide) l l4, o12 l l4]
      refine congrArg (XBinOp.eval .paddd _) ?_
      rcases lane01 hl with rfl | rfl
      · exact ((sh _).1).trans (o12 2 (by decide))
      · exact ((sh _).2).trans (o12 3 (by decide))
    refine WP.mono (fold2_fd (n := 64) (c := fun l e => sumNat (fun i => hN σ (4 * (4 * i + l) + e)) 16 + sumNat (fun i => hN σ (4 * (4 * i + (l + 2)) + e)) 16)
      (o := fun l e => (∀ i < 16, Ok σ (4 * (4 * i + l) + e)) ∧ ∀ i < 16, Ok σ (4 * (4 * i + (l + 2)) + e)) (fun l hl e he => ?_) (fun l hl e he => ?_) (fun e => ?_)
      fun e => ⟨fun h => ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_, fun i hi => ?_⟩, fun ⟨⟨h0, h2⟩, h1, h3⟩ i hi => ?_⟩) fun s' ⟨f, m⟩ => ⟨f, by rw [m, o4.mem, o3.mem, o2.mem, o1.mem]⟩
    · rw [e15 l hl, dword_paddd _ _ he, h.cn l (Nat.lt_trans hl (by decide)) e he, h.cn (l + 2) (Nat.add_lt_add_right hl 2) e he, ← BitVec.ofNat_add]; rfl
    · rw [e14 l hl, dword_por, BitVec.msb_or, h.fl l (Nat.lt_trans hl (by decide)) e he, h.fl (l + 2) (Nat.add_lt_add_right hl 2) e he]
      exact nor_dec Iff.rfl
    · refine (sum_four (fun i => hN σ (4 * i + e)) 16).trans ?_
      simp only [Nat.reduceAdd]
      omega_using []
    · exact h (4 * i + 0) (by omega_using [hi])
    · exact h (4 * i + 2) (by omega_using [hi])
    · exact h (4 * i + 1) (by omega_using [hi])
    · exact h (4 * i + 3) (by omega_using [hi])
    · rcases (show i = 4 * (i / 4) + 0 ∨ i = 4 * (i / 4) + 1 ∨ i = 4 * (i / 4) + 2 ∨ i = 4 * (i / 4) + 3 by omega_using []) with e' | e' | e' | e' <;> rw [e']
      · exact h0 (i / 4) (by omega_using [hi])
      · exact h1 (i / 4) (by omega_using [hi])
      · exact h2 (i / 4) (by omega_using [hi])
      · exact h3 (i / 4) (by omega_using [hi])

theorem sumH_le (σ : State) (f : Nat → Nat) : ∀ n, sumNat (fun i => hN σ (f i)) n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sumH_le σ f n) (by dsimp only; unfold hN HintT0.hintAt; split <;> decide)

/-- What the function returns. -/
abbrev res (σ : State) : BitVec 64 := BitVec.ofNat 64 (sumNat (hN σ) 256 + if prodsOk σ.mem (pA σ) (wA σ) (tau σ) (gam σ) 256 then 4294967296 else 0)

theorem res_ok {σ s : State} (h : Fd σ 64 s) :
    ((dword (s.xmm .xmm15) 0 + dword (s.xmm .xmm15) 2) + (dword (s.xmm .xmm15) 1 + dword (s.xmm .xmm15) 3)).setWidth 64 |||
      ((((dword (s.xmm .xmm14) 0 ||| dword (s.xmm .xmm14) 2) ||| (dword (s.xmm .xmm14) 1 ||| dword (s.xmm .xmm14) 3)) >>> 31) ^^^ 1).setWidth 64 <<< 32 = res σ := by
  have hb : sumNat (hN σ) 256 ≤ 256 := sumH_le σ (fun i => i) 256
  have hc : (dword (s.xmm .xmm15) 0 + dword (s.xmm .xmm15) 2) + (dword (s.xmm .xmm15) 1 + dword (s.xmm .xmm15) 3) = BitVec.ofNat 32 (sumNat (hN σ) 256) := by
    rw [h.cn 0 (by decide), h.cn 1 (by decide), h.cn 2 (by decide), h.cn 3 (by decide), ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    refine congrArg _ (Eq.trans ?_ (sum_four (hN σ) 64).symm)
    omega_using []
  have hf : ((dword (s.xmm .xmm14) 0 ||| dword (s.xmm .xmm14) 2) ||| (dword (s.xmm .xmm14) 1 ||| dword (s.xmm .xmm14) 3)).msb =
      !decide (prodsOk σ.mem (pA σ) (wA σ) (tau σ) (gam σ) 256) := by
    rw [BitVec.msb_or, BitVec.msb_or, BitVec.msb_or, h.fl 0 (by decide), h.fl 1 (by decide), h.fl 2 (by decide), h.fl 3 (by decide), nor_dec Iff.rfl, nor_dec Iff.rfl]
    refine nor_dec ⟨fun h => ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_, fun i hi => ?_⟩, fun ⟨⟨h0, h2⟩, h1, h3⟩ i hi => ?_⟩
    · exact h _ (by omega_using [hi])
    · exact h _ (by omega_using [hi])
    · exact h _ (by omega_using [hi])
    · exact h _ (by omega_using [hi])
    · rcases (show i = 4 * (i / 4) + 0 ∨ i = 4 * (i / 4) + 1 ∨ i = 4 * (i / 4) + 2 ∨ i = 4 * (i / 4) + 3 by omega_using []) with e' | e' | e' | e' <;> rw [e']
      · exact h0 (i / 4) (by omega_using [hi])
      · exact h1 (i / 4) (by omega_using [hi])
      · exact h2 (i / 4) (by omega_using [hi])
      · exact h3 (i / 4) (by omega_using [hi])
  rw [hc, shr31, hf, res]
  generalize sumNat (hN σ) 256 = x at hb
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.toNat_setWidth, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  by_cases hk : prodsOk σ.mem (pA σ) (wA σ) (tau σ) (gam σ) 256
  · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [show ((0 : BitVec 32) ^^^ 1).toNat = 1 by decide]
    omega_using [hb]
  · simp only [hk, decide_false, Bool.not_false, ite_false, ite_true]
    rw [show ((1 : BitVec 32) ^^^ 1).toNat = 0 by decide]
    omega_using [hb]

/-! ## Correctness -/

/-- `vg_mldsa_hint_t0(v = rdi, w = rsi, tau = rdx, gamma2 = rcx, low = r8, u = r9)`. -/
def hintK : Contract isa where
  pre s := s.rd = [⟨s.gpr .rdi, 416⟩, ⟨s.gpr .r9, 1024⟩] ∧ s.wr = [⟨s.gpr .rsi, 3232⟩, ⟨s.gpr .r8, 1024⟩] ∧
    (⟨s.gpr .rsi, 3232⟩ : Region).Disjoint ⟨s.gpr .r8, 1024⟩ ∧
    (⟨s.gpr .rsi, 3232⟩ : Region).Disjoint ⟨s.gpr .rdi, 416⟩ ∧ (⟨s.gpr .rsi, 3232⟩ : Region).Disjoint ⟨s.gpr .r9, 1024⟩ ∧
    (⟨s.gpr .r8, 1024⟩ : Region).Disjoint ⟨s.gpr .rdi, 416⟩ ∧ (⟨s.gpr .r8, 1024⟩ : Region).Disjoint ⟨s.gpr .r9, 1024⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 3232⟩ ∧ (retR s).Disjoint ⟨s.gpr .r8, 1024⟩ ∧
    HintPre s.mem (s.gpr .rsi) (s.gpr .r8) (s.gpr .r9) (s.gpr .rdx).toNat (s.gpr .rcx).toNat
  post s s' :=
    (∀ j < 256, coeffAt s'.mem (s.gpr .r8) j =
      BitVec.ofNat 32 (HintT0.hintAt s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .r8) (s.gpr .r9) (s.gpr .rdx).toNat (s.gpr .rcx).toNat j)) ∧
    s'.gpr .rax = BitVec.ofNat 64 (sumNat (HintT0.hintAt s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .r8) (s.gpr .r9) (s.gpr .rdx).toNat (s.gpr .rcx).toNat) 256 +
      if prodsOk s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx).toNat (s.gpr .rcx).toNat 256 then 4294967296 else 0) ∧
    Frame [wsR (s.gpr .rsi), ⟨s.gpr .r8, 1024⟩] s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .rsi) (4 * (s₁.gpr .rdx).toNat)) =
      Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .rsi) (4 * (s₂.gpr .rdx).toNat))

theorem hintK_pre {s : State} (h : hintK.pre s) : Pre s := by
  obtain ⟨rd, wr, wl, wp, wu, lp, lu, _, _, v⟩ := h
  exact ⟨rd, wr, wp.symm, lp.symm, wu.symm, lu.symm, wl, v⟩

theorem pass_N (v : Vec) : 0 < 8 / v.ln ∧ 8 / v.ln < 2 ^ 64 ∧ 4 * (v.ln * (8 * (8 / v.ln))) = 256 ∧ ∀ i < 8 / v.ln, 32 * (v.ln * i) + 32 * v.ln ≤ 256 := by
  have h8 : v.ln * (8 / v.ln) ≤ 8 := Nat.mul_div_le ..
  refine ⟨by cases v <;> decide, by cases v <;> decide, by cases v <;> decide, fun i hi => ?_⟩
  have := Nat.mul_le_mul_left v.ln (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this
  omega_using [this, h8]

theorem passI_ok {σ : State} (hp : Pre σ) {i : Nat} (hi : i < 8 / v.ln) {u : State} (hu : Ps v i σ u) :
    WP isa (pass v) u fun u' => Ps v (i + 1) σ u' ∧ u'.gpr .rcx = u.gpr .rcx - 1 ∧ u'.zf = some (u.gpr .rcx - 1 == 0) :=
  WP.mono (pass_ok hp ((pass_N v).2.2.2 i hi) hu.1 hu.2) fun u' ⟨⟨h', i'⟩, z'⟩ => ⟨⟨by rw [h'.rcx]; exact h', i'⟩, h'.rcx, z'⟩

theorem end_ok {σ : State} {u : State} (hu : Ps v (8 / v.ln) σ u) : WP isa (.block (fold v ++ finish)) u fun s' => hintK.post σ s' := by
  rw [WP.block_append_iff]
  refine WP.mono (fold_ok hu.1.dn) fun s1 ⟨f1, m1⟩ => WP.mono (finish_ok s1) fun s2 ⟨m2, r2⟩ => ⟨fun j hj => ?_, by rw [r2, res_ok f1], by rw [m2, m1]; exact hu.1.con.fr⟩
  rw [m2, m1, hu.1.dn.lo j hj, (pass_N v).2.2.1, ifp hj]

/-- The registers the code writes. -/
abbrev wrs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

theorem correct (hk : Code.allInstrs (writesIn wrs) (hintT0 v) = true) (hctl : ctlOk (hintT0 v) = true) (s : State) (hs : hintK.pre s) :
    ∃ t s', Exec isa (hintT0 v) s t s' ∧ abiPreserved s s' ∧ hintK.post s s' := by
  have hp := hintK_pre hs
  have hW : WP isa (hintT0 v) s fun s' => hintK.post s s' :=
    WP.seq (WP.mono (table_ok hp _) fun s1 h1 => WP.seq (WP.mono (consts_ok hp h1) fun s2 ⟨h2, r2⟩ => WP.seq
      (wp_countdown (cnt := .rcx) (pass_N v).2.1 (pass_N v).1 (fun i u => Ps v i s u) (fun i hi u hu _ => passI_ok hp hi hu) (fun u hu => end_ok hu) h2 r2)))
  obtain ⟨tr, s', he, hP, hk2⟩ := WP.keep wrs hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hP.2.2 (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hs.2.2.2.2.2.2.2.1.sub_right (Offset.sub_base _ (by decide))
    · exact hs.2.2.2.2.2.2.2.2.1)), hP⟩

/-! ## Constant time -/

/-- The preconditions, with `τ` windows. -/
def PreN (τ : Nat) (σ : State) : Prop := hintK.pre σ ∧ tau σ = τ

abbrev RW (τ : Nat) (I : State → State → Prop) : State → State → Prop := Rel2 (PreN τ) hintK.pub I

/-- Whether `c` is constant time where the registers `rs` are public. -/
abbrev Tr (rs : List Reg) (c : Prog isa) : Prop := ∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs rs) c hc).isSome = true

theorem off_pub {σ₁ σ₂ : State} (h : hintK.pub σ₁ σ₂) {i : Nat} (hi : i < tau σ₁) : off σ₁ i = off σ₂ i := by
  have hi : i < (σ₁.gpr .rdx).toNat := hi
  obtain ⟨_, h2, h3, _, _, _, _, hb⟩ := h
  rw [← h3, ← h2, Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  have hb := List.map_inj_left.mp hb
  refine congrArg BitVec.toNat ?_
  rw [coeffAt_eq, coeffAt_eq, ← show wA σ₁ = wA σ₂ from h2]
  refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
  rw [coeffAddr, Offset.add_add]
  exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))

section
variable {τ t : Nat} (ht : 32 * (v.ln * t) + 32 * v.ln ≤ 256) {x : BitVec 64}
include ht

omit ht in
theorem win_tr (v : Vec) : Tr [.rsi] (.block [.mov32 .rax (.mem (at_ .rsi 0)), .alu .add .rsi (.imm 4), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rdx)]) ∧
    Tr [.rax] (.block ((List.range 4).flatMap (fun k => ld v .xmm13 (at_ .rax (v.wid * k)) ++ em v [xb .paddw (rA k) .xmm13]) ++
      ([.alu .sub .r11 (.imm 1)] : List Instr))) := by
  cases v <;> exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

omit ht in
theorem win_ct {n m : Nat} (hm : n + m < τ) (g : Nat) : RelCT isa (RW τ fun σ s => Wi σ v t x n g m s) (win v) fun _ _ => True := by
  refine RelCT.seq (relInv (I' := fun σ s => s.gpr .rax = eA σ + BitVec.ofNat 64 (2 * (32 * (v.ln * t) + off σ (n + m))))
    (fun σ s hp h => WP.mono (winA_ok (hintK_pre hp.1) (by rw [hp.2]; exact hm) h.env h.rsi) fun _ h' => h'.1)
    (taintEx [.rsi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (win_tr v).1))
    (taintEx [.rax] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (win_tr v).2)
  · rw [List.mem_singleton.mp hr, h₁.rsi, h₂.rsi, wA, wA, q.2.1]
  · rw [List.mem_singleton.mp hr, h₁, h₂, off_pub q (by rw [p₁.2]; exact hm), eA, eA, wA, wA, q.2.1]

omit ht in
theorem group_tr (v : Vec) : Tr [.r10] (count v) ∧
    Tr [] (.block ((List.range 4).flatMap (fun k => em v (fl k)) ++ ([.alu .test .r10 (.reg .r10)] : List Instr))) := by
  cases v <;> exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem group_ct {n : Nat} (hn : n < τ) : RelCT isa (RW τ fun σ s => Gr σ v t x n s) (group v)
    (RW τ fun σ s => Gr σ v t x (n + min 7 (τ - n)) s ∧ s.zf = some (BitVec.ofNat 64 (τ - (n + min 7 (τ - n))) == 0)) := by
  by_cases h61 : τ ≤ 61
  swap
  · exact RelCT.of_false fun _ _ ⟨σ₁, _, p₁, _⟩ => h61 (by rw [← p₁.2]; exact (hintK_pre p₁.1).h.tau61)
  generalize hgg : min 7 (τ - n) = g
  have hng : n + g ≤ τ ∧ g ≤ 7 ∧ 0 < g := by omega_using [hgg, hn]
  refine RelCT.seq (relInv (I' := fun σ s => Wi σ v t x n g 0 s ∧ s.gpr .r11 = BitVec.ofNat 64 g)
    (fun σ s hp h => ?_) (taintEx [.r10] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (group_tr v).1))
    (RelCT.seq (relCount (by omega_using [h61, hng]) hng.2.2 (fun m σ s => Wi σ v t x n g m s) (fun m hm σ s hp h => ?_) fun m hm => ?_)
      (relInv (fun σ s hp h => ?_) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (group_tr v).2)))
  · have := count_ok (hintK_pre hp.1) (by rw [hp.2]; exact hn) h
    rwa [gs, hp.2, hgg] at this
  · rw [List.mem_singleton.mp hr, h₁.r10, h₂.r10, p₁.2, p₂.2]
  · exact win_ok (hintK_pre hp.1) ht hm (by rw [hp.2]; exact hng.1) hng.2.1 h
  · exact RelCT.mono (win_ct (τ := τ) (by omega_using [hm, hng]) g) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, q, h₁.1, h₂.1⟩) fun _ _ h => h
  · have := flush_ok (hintK_pre hp.1) (by rw [hp.2]; exact hng.1) h
    rwa [hp.2] at this

theorem groups_ct (h0 : 0 < τ) : RelCT isa (RW τ fun σ s => Gr σ v t x 0 s) (.loop (group v) .ne) (RW τ fun σ s => Gr σ v t x τ s) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ n, (k = τ - n ∧ n < τ) ∧ RW τ (fun σ s => Gr σ v t x n s) s₁ s₂)
    (fun k => RelCT.exists_ fun n => ?_) τ) (fun s₁ s₂ h => ⟨0, ⟨rfl, h0⟩, h⟩) fun _ _ h => h
  by_cases hn : k = τ - n ∧ n < τ
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  obtain ⟨rfl, hn⟩ := hn
  refine RelCT.mono (group_ct ht hn) (fun _ _ h => h.2) fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, z₁⟩, h₂, z₂⟩ => ?_
  have h61 := (hintK_pre p₁.1).h.tau61
  rw [p₁.2] at h61
  generalize hgg : min 7 (τ - n) = g at *
  have hng : n + g ≤ τ ∧ 0 < g := by omega_using [hgg, hn]
  have ev : ∀ s : State, s.zf = some (BitVec.ofNat 64 (τ - (n + g)) == 0) → isa.eval .ne s = some (!decide (τ - (n + g) = 0)) := fun s h => by
    simp only [eval, h, ofNat64_beq_zero (show τ - (n + g) < 2 ^ 64 by omega_using [h61]), Option.map_some]
  refine ⟨by rw [ev _ z₁, ev _ z₂], fun hc => ?_, fun hc => ?_⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : n + g = τ := by omega_using [hc, hng]
    rw [this] at h₁ h₂
    exact ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨τ - (n + g), by omega_using [hng, hn], n + g, ⟨rfl, by omega_using [hc]⟩, σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩

omit ht in
theorem pass_tr (v : Vec) : Tr [] (.block (em v (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) ++ ([.mov .r10 (.reg .rdi)] : List Instr))) ∧
    Tr [.rdi, .rsi, .r8, .r9] (.block (([.mov .rax (.reg .rdi), .shift .shl .rax 2, .alu .sub .rsi (.reg .rax)] : List Instr) ++
      ((List.range 4).flatMap (fun k => em v (spread k) ++ order v k) ++ ((List.range 8).flatMap (fun j => check v (rD j) j) ++
      ([.alu .add .r8 (.imm (BitVec.ofNat 32 (8 * v.wid))), .alu .add .r9 (.imm (BitVec.ofNat 32 (8 * v.wid))),
        .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * v.wid))), .alu .sub .rcx (.imm 1)] : List Instr))))) := by
  cases v <;> exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem pass_ct (h0 : 0 < τ) : RelCT isa (RW τ fun σ s => Env σ v t x (8 * t) s ∧ s.gpr .rsi = wA σ) (pass v) fun _ _ => True := by
  refine RelCT.seq (relInv (fun σ s hp h => zero_ok h.1 h.2) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (pass_tr v).1))
    (RelCT.seq (groups_ct ht h0) (taintEx [.rdi, .rsi, .r8, .r9] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (pass_tr v).2))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h₁.env.con.rdi, h₂.env.con.rdi, q.2.2.1]
  · rw [h₁.rsi, h₂.rsi, wA, wA, q.2.1]
  · rw [h₁.env.r8, h₂.env.r8, lA, lA, q.2.2.2.2.1]
  · rw [h₁.env.r9, h₂.env.r9, uA, uA, q.2.2.2.2.2.1]

end

theorem ends_tr (v : Vec) : Tr [.rdi, .rsi] (table (v != .sse)) ∧ Tr [.rsi] (.block (consts v)) ∧ Tr [] (.block (fold v ++ finish)) := by
  cases v <;> exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem hint_ct : ConstantTime isa hintK.pre hintK.pub (hintT0 v) := by
  refine relStart (Q := fun _ _ => True) (RelCT.mono (P := fun s₁ s₂ => ∃ τ, (0 < τ ∧ RW τ (fun σ s => s = σ) s₁ s₂))
    (RelCT.exists_ fun τ => ?_) (fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨tau σ₁, (hintK_pre p₁).h.tau0,
      σ₁, σ₂, ⟨p₁, rfl⟩, ⟨p₂, by rw [tau, ← q.2.2.1]⟩, q, h₁, h₂⟩) fun _ _ h => h)
  by_cases h0 : 0 < τ
  swap
  · exact RelCT.of_false fun _ _ h => h0 h.1
  refine RelCT.mono (P := RW τ fun σ s => s = σ) ?_ (fun _ _ h => h.2) fun _ _ h => h
  refine RelCT.seq (relInv (I' := fun σ s => Tb σ (v != .sse) (32 / Ln (v != .sse)) s) (fun σ s hp h => by rw [h]; exact table_ok (hintK_pre hp.1) (v != .sse)) (taintEx [.rdi, .rsi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (ends_tr v).1))
    (RelCT.seq (relInv (fun σ s hp h => consts_ok (hintK_pre hp.1) h) (taintEx [.rsi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (ends_tr v).2.1))
      (RelCT.seq (relCount (pass_N v).2.1 (pass_N v).1 (Ps v) (fun i hi σ s hp h => passI_ok (hintK_pre hp.1) hi h) fun i hi => ?_)
        (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (ends_tr v).2.2)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁, h₂, q.1]
    · rw [h₁, h₂, q.2.1]
  · rw [List.mem_singleton.mp hr, h₁.gpr _ (by decide), h₂.gpr _ (by decide), q.2.1]
  · exact RelCT.mono (pass_ct ((pass_N v).2.2.2 i hi) (x := BitVec.ofNat 64 (8 / v.ln - i)) h0) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁.2 ▸ h₁.1.1, h₁.1.2⟩, ⟨h₂.2 ▸ h₂.1.1, h₂.1.2⟩⟩) fun _ _ h => h

/-! ## The contract -/

/-- A state that satisfies the preconditions. -/
def sat : State where
  gpr r := match r with | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 1 | .rcx => 1 | .r8 => 0x4000 | .r9 => 0x5000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := fun _ => 0
  rd := [⟨0x1000, 416⟩, ⟨0x5000, 1024⟩]
  wr := [⟨0x2000, 3232⟩, ⟨0x4000, 1024⟩]

theorem checks (v : Vec) : Code.allInstrs (writesIn wrs) (hintT0 v) = true ∧ ctlOk (hintT0 v) = true := by
  family_decide (cases v) => decide +kernel

theorem verified (v : Vec) : Verified X86_64.target (hintT0 v) (hintContract X86_64.abi) :=
  Verified.of_correct (correct (checks v).1 (checks v).2) hint_ct {
    pre := by sig_implies_pre [hintContract, hintSig, hintK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [hintContract, hintSig, hintK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [hintContract, hintSig, hintK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨sat, ?_⟩
      sig_pre [hintContract, hintSig, hintK, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨by decide, by decide, by decide, by decide, fun _ _ => by simp only [coeffAt, Mem.readW, read_zero]; decide,
            fun _ _ => by simp only [coeffAt, Mem.readW, read_zero]; decide, reduced_zero _⟩ }

end VG.Proof.MlDsa.X86_64.Arith.T0
