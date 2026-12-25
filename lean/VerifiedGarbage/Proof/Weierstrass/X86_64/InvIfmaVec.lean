module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaComm
public import VerifiedGarbage.Impl.Weierstrass.X86_64.InvIfma
public import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Sym
import VerifiedGarbage.Proof.Poly1305.X86_64.Avx2.Sym
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the lane arithmetic of one vector update, which the lane module composes eight times

/-!
# The IFMA inversion on x86-64: the update, lane by lane

The update of `InvIfma` (`update`) computes on the four quadwords (lanes) of
`ymm` registers. Each instruction's quadwords are functions of its operands'
(`q_add`, `q_mad`, …), so a limb of the update (`limb`) gives each lane of
its result and carry as a function of the lanes before it (`limbS`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma
open VG.Proof.Poly1305.X86_64.Avx2 (qword256_eq qword_paddq qword_psrlq qword_psllq cases4 sel4 qword256_perm
  qword256_cat)
open VG.Proof.X25519.X86_64.Ifma (mad52 qword_madd52)

/-! ## Quadwords of the registers -/

theorem extract_cat (v : BitVec 256) : v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_append]
  by_cases h : j < 128
  · simp [h]
  · simp [h, show j - 128 < 128 by omega_using [hj], show 128 + (j - 128) = j by omega_using [h]]

theorem vy_setVy (s : State) (d r : VReg) (v : BitVec 256) :
    (s.setVy d v).vy r = if r = d then v else s.vy r := by
  cases d with
  | lo d =>
    cases r with
    | lo r =>
      simp only [State.vy, State.setVy, VReg.lo.injEq]
      by_cases h : r = d
      · subst h; simp only [ite_true, State.ymm, State.setV, ite_true, extract_cat]
      · simp only [h, ite_false, State.ymm, State.setV]
    | hi r => simp only [State.vy, State.setVy, reduceCtorEq, ite_false]; rfl
  | hi d =>
    cases r with
    | lo r => simp only [State.vy, State.setVy, reduceCtorEq, ite_false]; rfl
    | hi r =>
      simp only [State.vy, State.setVy, VReg.hi.injEq]

@[simp] theorem setVy_gpr (s : State) (d : VReg) (v : BitVec 256) : (s.setVy d v).gpr = s.gpr := by cases d <;> rfl
@[simp] theorem setVy_mem (s : State) (d : VReg) (v : BitVec 256) : (s.setVy d v).mem = s.mem := by cases d <;> rfl
@[simp] theorem setVy_rd (s : State) (d : VReg) (v : BitVec 256) : (s.setVy d v).rd = s.rd := by cases d <;> rfl
@[simp] theorem setVy_wr (s : State) (d : VReg) (v : BitVec 256) : (s.setVy d v).wr = s.wr := by cases d <;> rfl
@[simp] theorem setVy_gp (s : State) (d : VReg) (v : BitVec 256) : GV.gp (s.setVy d v) = GV.gp s := by
  cases d <;> rfl

@[simp] theorem EOp.exec_gpr (o : EOp) (s : State) : (o.exec s).gpr = s.gpr := by cases o <;> simp [EOp.exec]
@[simp] theorem EOp.exec_mem (o : EOp) (s : State) : (o.exec s).mem = s.mem := by cases o <;> simp [EOp.exec]
@[simp] theorem EOp.exec_rd (o : EOp) (s : State) : (o.exec s).rd = s.rd := by cases o <;> simp [EOp.exec]
@[simp] theorem EOp.exec_wr (o : EOp) (s : State) : (o.exec s).wr = s.wr := by cases o <;> simp [EOp.exec]
@[simp] theorem EOp.exec_ea (o : EOp) (s : State) (m : MemOp) : (o.exec s).ea m = s.ea m := by
  simp only [State.ea, EOp.exec_gpr]
@[simp] theorem EOp.exec_gp (o : EOp) (s : State) : GV.gp (o.exec s) = GV.gp s := by cases o <;> simp [EOp.exec]
@[simp] theorem setVy_ea (s : State) (d : VReg) (v : BitVec 256) (m : MemOp) : (s.setVy d v).ea m = s.ea m := by
  simp only [State.ea, setVy_gpr]

theorem lane_app0 (x y : BitVec 128) : (x ++ y).extractLsb' 0 128 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add]
  rw [BitVec.getLsbD_append]; simp [hj]

theorem lane_app1 (x y : BitVec 128) : (x ++ y).extractLsb' 128 128 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append]; simp [hj]

/-- An operation on each quadword of each lane is that operation on each quadword. -/
theorem q_lanes {f : BitVec 128 → BitVec 128 → BitVec 128} {g : BitVec 64 → BitVec 64 → BitVec 64}
    (hf : ∀ x y i, i < 2 → qword (f x y) i = g (qword x i) (qword y i)) (a b : BitVec 256) {k : Nat}
    (hk : k < 4) : qword256 (lanes256 f a b) k = g (qword256 a k) (qword256 b k) := by
  rw [qword256_eq, qword256_eq a, qword256_eq b]
  simp only [lanes256, lane256]
  rcases cases4 hk with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, lane_app0, lane_app1] <;>
    exact hf _ _ _ (by decide)

theorem qword_psubq (x y : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (XBinOp.eval .psubq x y) i = qword x i - qword y i := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl <;> simp [XBinOp.eval]

theorem qword_xor (x y : BitVec 128) (i : Nat) : qword (x ^^^ y) i = qword x i ^^^ qword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [qword, hj]

theorem qword_and (x y : BitVec 128) (i : Nat) : qword (x &&& y) i = qword x i &&& qword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [qword, hj]

theorem qword_sra (x : BitVec 128) (n : BitVec 8) {i : Nat} (hi : i < 2) :
    qword (sraQwords x n) i = (qword x i).sshiftRight (min n.toNat 64) := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [sraQwords, VG.Proof.Poly1305.X86_64.Avx2.qword_app0, VG.Proof.Poly1305.X86_64.Avx2.qword_app1]

/-! ## The quadwords after each instruction -/

section
variable (s : State) {k : Nat} (hk : k < 4) (r : VReg)
include hk

theorem q_add (d a b : VReg) :
    qword256 ((EOp.exec (.bin .vpaddq d a b) s).vy r) k =
      if r = d then qword256 (s.vy a) k + qword256 (s.vy b) k else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact q_lanes (fun x y i hi => qword_paddq x y hi) _ _ hk
  · rfl

theorem q_sub (d a b : VReg) :
    qword256 ((EOp.exec (.bin .vpsubq d a b) s).vy r) k =
      if r = d then qword256 (s.vy a) k - qword256 (s.vy b) k else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact q_lanes (fun x y i hi => qword_psubq x y hi) _ _ hk
  · rfl

theorem q_and (d a b : VReg) :
    qword256 ((EOp.exec (.bin .vpandq d a b) s).vy r) k =
      if r = d then qword256 (s.vy a) k &&& qword256 (s.vy b) k else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact q_lanes (fun x y i _ => qword_and x y i) _ _ hk
  · rfl

theorem q_xor (d a b : VReg) :
    qword256 ((EOp.exec (.bin .vpxorq d a b) s).vy r) k =
      if r = d then qword256 (s.vy a) k ^^^ qword256 (s.vy b) k else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact q_lanes (fun x y i _ => qword_xor x y i) _ _ hk
  · rfl

theorem q_or (d a b : VReg) :
    qword256 ((EOp.exec (.bin .vporq d a b) s).vy r) k =
      if r = d then qword256 (s.vy a) k ||| qword256 (s.vy b) k else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · refine q_lanes (fun x y i _ => ?_) _ _ hk
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [qword, hj, EBinOp.sse, XBinOp.eval]
  · rfl

theorem q_srl (d a : VReg) {n : BitVec 8} (hn : n.toNat < 64) :
    qword256 ((EOp.exec (.shift .vpsrlq d a n) s).vy r) k =
      if r = d then qword256 (s.vy a) k >>> n.toNat else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact q_lanes (g := fun x _ => x >>> n.toNat) (fun x y i hi => qword_psrlq x hn hi) _ _ hk
  · rfl

theorem q_sll (d a : VReg) {n : BitVec 8} (hn : n.toNat < 64) :
    qword256 ((EOp.exec (.shift .vpsllq d a n) s).vy r) k =
      if r = d then qword256 (s.vy a) k <<< n.toNat else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact q_lanes (g := fun x _ => x <<< n.toNat) (fun x y i hi => qword_psllq x hn hi) _ _ hk
  · rfl

theorem q_sra (d a : VReg) (n : BitVec 8) :
    qword256 ((EOp.exec (.vpsraq d a n) s).vy r) k =
      if r = d then (qword256 (s.vy a) k).sshiftRight (min n.toNat 64) else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact q_lanes (g := fun x _ => x.sshiftRight (min n.toNat 64)) (fun x y i hi => qword_sra x n hi) _ _ hk
  · rfl

theorem q_perm (d a : VReg) (o : BitVec 8) :
    qword256 ((EOp.exec (.vpermq d a o) s).vy r) k =
      if r = d then qword256 (s.vy a) (sel4 o.toNat k) else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact qword256_perm _ _ hk
  · rfl

omit hk in
theorem q_mov (d a : VReg) :
    qword256 ((EOp.exec (.vmovdqa64 d a) s).vy r) k = if r = d then qword256 (s.vy a) k else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split <;> rfl

theorem q_madd (h : Bool) (dv av v : BitVec 256) :
    qword256 (madd52 h (lane256 dv 1) (lane256 av 1) (lane256 v 1) ++
      madd52 h (lane256 dv 0) (lane256 av 0) (lane256 v 0)) k =
      mad52 h (qword256 dv k) (qword256 av k) (qword256 v k) := by
  rw [qword256_eq, qword256_eq dv, qword256_eq av, qword256_eq v]
  simp only [lane256]
  rcases cases4 hk with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, lane_app0, lane_app1] <;>
    exact qword_madd52 _ _ _ _ (by decide)

theorem q_mad (hi : Bool) (d a b : VReg) :
    qword256 ((EOp.exec (.vpmadd52 hi d a b) s).vy r) k =
      if r = d then mad52 hi (qword256 (s.vy d) k) (qword256 (s.vy a) k) (qword256 (s.vy b) k)
      else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · exact q_madd hk _ _ _ _
  · rfl

theorem q_bcast (q : BitVec 64) : qword256 (q ++ q ++ q ++ q) k = q := by
  rw [qword256_cat _ _ _ _ hk]; split <;> (try split) <;> (try split) <;> rfl

end

end VG.Proof.Weierstrass.X86_64.IV

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Poly1305.X86_64.Avx2 (sel4 sel4_lt)
open VG.Proof.X25519.X86_64.Ifma (mad52)

/-! ## A limb of the update -/

/-- Limb `j`'s sum (`j < 7`) before the carry: the high halves of `D x`, `A o`, `T m₀` and the
low halves of `D x₁`, `A o₁`, `T m₁`, less `x` and `o` where `D` and `A` are negative. -/
def lsum (x o x1 o1 d a t m0 m1 md ma : BitVec 64) : BitVec 64 :=
  mad52 false (mad52 true (mad52 true 0 d x) t m0) a o1 + mad52 false (mad52 false (mad52 true 0 a o) d x1) t m1 -
    ((x &&& md) + (o &&& ma))

/-- Limb `j` of the update as registers `16 + j` of the high ones. -/
theorem X_hi : ∀ j, j < 11 → ∃ h : HReg, X j = .hi h ∧ h ≠ .xmm27 ∧ h ≠ .xmm28 ∧ h ≠ .xmm29 ∧ h ≠ .xmm30 ∧
    h ≠ .xmm31
  | 0, _ => ⟨.xmm16, rfl, by decide⟩ | 1, _ => ⟨.xmm17, rfl, by decide⟩ | 2, _ => ⟨.xmm18, rfl, by decide⟩
  | 3, _ => ⟨.xmm19, rfl, by decide⟩ | 4, _ => ⟨.xmm20, rfl, by decide⟩ | 5, _ => ⟨.xmm21, rfl, by decide⟩
  | 6, _ => ⟨.xmm22, rfl, by decide⟩ | 7, _ => ⟨.xmm23, rfl, by decide⟩ | 8, _ => ⟨.xmm24, rfl, by decide⟩
  | 9, _ => ⟨.xmm25, rfl, by decide⟩ | 10, _ => ⟨.xmm26, rfl, by decide⟩
  | _ + 11, h => absurd h (by omega)

theorem X_succ_ne : ∀ j, j < 10 → X j ≠ X (j + 1) := by decide

theorem min52 : min (52 : Nat) 64 = 52 := rfl

/-- Runs a block of vector instructions, reading through the state's memory and general-purpose registers. -/
syntax "vrun" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| vrun) => `(tactic| vrun [])
  | `(tactic| vrun [$ls,*]) => `(tactic| (
      apply WP.of_runBlock
      set_option linter.unusedSimpArgs false in
      simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, mlo, mhi, mloM, mhiM, vadd, vsub,
        vand, vxor, vperm, vsra, vsrl, vsll, vor, State.load256, State.load64, ↓reduceIte, Option.map_some,
        Option.some.injEq, exists_eq_left', List.cons_append, List.nil_append, ite_true, ite_false,
        List.append_nil, setVy_mem, setVy_rd, setVy_wr, setVy_gpr, EOp.exec_rd, EOp.exec_wr, EOp.exec_mem,
        EOp.exec_ea, setVy_ea, EOp.exec_gp, setVy_gp, and_true, true_and, $ls,*]))

/-- Reads quadwords through the writes of `vrun`'s state. -/
syntax "vread" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| vread) => `(tactic| vread [])
  | `(tactic| vread [$ls,*]) => `(tactic| (
      set_option linter.unusedSimpArgs false in
      simp only [vy_setVy, q_add, q_sub, q_and, q_xor, q_mad, q_perm, q_sra, q_srl, q_sll, q_or, q_mov, q_madd,
        q_bcast, sel4_lt, rSum, rTmp, rLow, rP2, rD, rA, rT, vr, rMD, rMA, rCarry, rMask, rO1, rO2, rUnb,
        VReg.hi.injEq, VReg.lo.injEq, reduceCtorEq, ite_true, ite_false, BitVec.xor_self,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.ofNat_eq_ofNat, min52, Nat.reduceLT, $ls,*]))

/-- Reads a register the block does not write through `vrun`'s state. -/
syntax "vframe" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| vframe) => `(tactic| vframe [])
  | `(tactic| vframe [$ls,*]) => `(tactic| (
      set_option linter.unusedSimpArgs false in
      simp only [EOp.exec, vy_setVy, rSum, rTmp, rLow, rP2, rCarry, rO1, rO2, rT, vr, ite_false, $ls,*]))

/-- The shapes' limbs: at least `3`, at most `11` (`X`). -/
def LOk (S : Shape) : Prop := 3 ≤ S.L ∧ S.L ≤ 11

/-- Limb `j < L - 2` of the update. -/
theorem limb_ok (S : Shape) (hS : LOk S) (s : State) (D j : Nat) (hj : j < S.L - 2) {o on : VReg}
    (ho : o = rO1 ∧ on = rO2 ∨ o = rO2 ∧ on = rO1)
    (h0 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * j))) 32)
    (h1 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * (j + 1)))) 32) :
    WP isa (.block (limb S D j o on)) s fun s' =>
      (∀ k < 4, qword256 (s'.vy (X j)) k =
        (lsum (qword256 (s.vy (X j)) k) (qword256 (s.vy o) k) (qword256 (s.vy (X (j + 1))) k)
          (qword256 (s.vy (X (j + 1))) (sel4 177 k)) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
          (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * j))) 256) k)
          (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (j + 1)))) 256) k)
          (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) + qword256 (s.vy rCarry) k) &&&
          qword256 (s.vy rMask) k) ∧
      (∀ k < 4, qword256 (s'.vy rCarry) k =
        (lsum (qword256 (s.vy (X j)) k) (qword256 (s.vy o) k) (qword256 (s.vy (X (j + 1))) k)
          (qword256 (s.vy (X (j + 1))) (sel4 177 k)) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
          (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * j))) 256) k)
          (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (j + 1)))) 256) k)
          (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) + qword256 (s.vy rCarry) k).sshiftRight 52) ∧
      (∀ k < 4, qword256 (s'.vy on) k = qword256 (s.vy (X (j + 1))) (sel4 177 k)) ∧
      (∀ r, r ≠ rTmp → r ≠ rLow → r ≠ rSum → r ≠ rP2 → r ≠ on → r ≠ rCarry → r ≠ X j → s'.vy r = s.vy r) ∧
      GV.gp s' = GV.gp s ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨xj, hx, a1, a2, a3, a4, a5⟩ := X_hi j (by unfold LOk at hS; omega)
  obtain ⟨xj1, hx1, b1, b2, b3, b4, b5⟩ := X_hi (j + 1) (by unfold LOk at hS; omega)
  obtain hne : xj ≠ xj1 := fun h => X_succ_ne j (by unfold LOk at hS; omega) (by rw [hx, hx1, h])
  have hlt : (j < S.L - 1) = True := eq_true (by omega)
  have h6 : (j = S.L - 2) = False := eq_false (by omega)
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · vrun [limb, h0, h1, hlt, h6]
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun r t1 t2 t3 t4 t5 t6 t7 => ?_⟩
    rotate_left 3
    · simp only [rSum, rTmp, rLow, rP2, rCarry, rO1, rO2, vr, hx] at t1 t2 t3 t4 t5 t6 t7
      vframe [t1, t2, t3, t4, t5, t6, t7, hx]
    all_goals
      vread [hk, hx, hx1, lsum, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, hne,
        a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, b1.symm, b2.symm, b3.symm, b4.symm, b5.symm, hne.symm]

/-- Limb `L - 2`: limb `j`'s, less `UNB6` from its slot. -/
theorem limbU_ok (S : Shape) (hS : LOk S) (s : State) (D : Nat) {o on : VReg}
    (ho : o = rO1 ∧ on = rO2 ∨ o = rO2 ∧ on = rO1)
    (h0 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * (S.L - 2)))) 32)
    (h1 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * (S.L - 2 + 1)))) 32)
    (hu : InRegions (s.rd ++ s.wr) (s.ea (sc (oU6 S D))) 32) :
    WP isa (.block (limb S D (S.L - 2) o on)) s fun s' =>
      (∀ k < 4, qword256 (s'.vy (X (S.L - 2))) k =
        (lsum (qword256 (s.vy (X (S.L - 2))) k) (qword256 (s.vy o) k) (qword256 (s.vy (X (S.L - 2 + 1))) k)
          (qword256 (s.vy (X (S.L - 2 + 1))) (sel4 177 k)) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
          (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (S.L - 2)))) 256) k)
          (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (S.L - 2 + 1)))) 256) k)
          (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) -
            qword256 (s.mem.readW (s.ea (sc (oU6 S D))) 256) k + qword256 (s.vy rCarry) k) &&&
          qword256 (s.vy rMask) k) ∧
      (∀ k < 4, qword256 (s'.vy rCarry) k =
        (lsum (qword256 (s.vy (X (S.L - 2))) k) (qword256 (s.vy o) k) (qword256 (s.vy (X (S.L - 2 + 1))) k)
          (qword256 (s.vy (X (S.L - 2 + 1))) (sel4 177 k)) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
          (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (S.L - 2)))) 256) k)
          (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (S.L - 2 + 1)))) 256) k)
          (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) -
            qword256 (s.mem.readW (s.ea (sc (oU6 S D))) 256) k + qword256 (s.vy rCarry) k).sshiftRight 52) ∧
      (∀ k < 4, qword256 (s'.vy on) k = qword256 (s.vy (X (S.L - 2 + 1))) (sel4 177 k)) ∧
      (∀ r, r ≠ rTmp → r ≠ rLow → r ≠ rSum → r ≠ rP2 → r ≠ on → r ≠ rCarry → r ≠ X (S.L - 2) → s'.vy r = s.vy r) ∧
      GV.gp s' = GV.gp s ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨xj, hx, a1, a2, a3, a4, a5⟩ := X_hi (S.L - 2) (by unfold LOk at hS; omega)
  obtain ⟨xj1, hx1, b1, b2, b3, b4, b5⟩ := X_hi (S.L - 2 + 1) (by unfold LOk at hS; omega)
  obtain hne : xj ≠ xj1 := fun h => X_succ_ne (S.L - 2) (by unfold LOk at hS; omega) (by rw [hx, hx1, h])
  have hlt : (S.L - 2 < S.L - 1) = True := eq_true (by unfold LOk at hS; omega)
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · vrun [limb, h0, h1, hu, hlt]
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun r t1 t2 t3 t4 t5 t6 t7 => ?_⟩
    rotate_left 3
    · simp only [rSum, rTmp, rLow, rP2, rCarry, rO1, rO2, vr, hx] at t1 t2 t3 t4 t5 t6 t7
      vframe [t1, t2, t3, t4, t5, t6, t7, hx]
    all_goals
      vread [hk, hx, hx1, lsum, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, hne,
        a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, b1.symm, b2.symm, b3.symm, b4.symm, b5.symm, hne.symm]

/-- The top limb's sum before the carry: the high halves of `D x`, `A o`, `T m`, less `x` and `o`
where `D` and `A` are negative. -/
def ltop (x o d a t m md ma : BitVec 64) : BitVec 64 :=
  mad52 true (mad52 true 0 d x) t m + mad52 true 0 a o - ((x &&& md) + (o &&& ma))

/-- Limb `L - 1`, the top one: its sum less `UNB`, plus the carry. -/
theorem limbT_ok (S : Shape) (hS : LOk S) (s : State) (D : Nat) {o on : VReg}
    (ho : o = rO1 ∧ on = rO2 ∨ o = rO2 ∧ on = rO1)
    (h0 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * (S.L - 1)))) 32) :
    WP isa (.block (limb S D (S.L - 1) o on)) s fun s' =>
      (∀ k < 4, qword256 (s'.vy (X (S.L - 1))) k =
        ltop (qword256 (s.vy (X (S.L - 1))) k) (qword256 (s.vy o) k) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
          (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (S.L - 1)))) 256) k)
          (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) - qword256 (s.vy rUnb) k + qword256 (s.vy rCarry) k) ∧
      (∀ r, r ≠ rTmp → r ≠ rLow → r ≠ rSum → r ≠ rP2 → r ≠ X (S.L - 1) → s'.vy r = s.vy r) ∧
      GV.gp s' = GV.gp s ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨xj, hx, a1, a2, a3, a4, a5⟩ := X_hi (S.L - 1) (by unfold LOk at hS; omega)
  have hlt : (S.L - 1 < S.L - 1) = False := eq_false (Nat.lt_irrefl _)
  have h6 : (S.L - 1 = S.L - 2) = False := eq_false (by unfold LOk at hS; omega)
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · vrun [limb, h0, hlt, h6]
    refine ⟨fun k hk => ?_, fun r t1 t2 t3 t4 t5 => ?_⟩
    · vread [hk, hx, ltop, a1, a2, a3, a4, a5, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm]
    · simp only [rSum, rTmp, rLow, rP2, vr, hx] at t1 t2 t3 t4 t5
      vframe [t1, t2, t3, t4, t5, hx]

/-! ## The update's limbs in turn -/

section
variable (S : Shape) (s₀ : State) (D k : Nat)

/-- Lane `k` of limb `j` before the update. -/
def xq (j : Nat) : BitVec 64 := qword256 (s₀.vy (X j)) k
/-- The other lane of the pair (`f` with `g`, `a` with `b`). -/
def yq (j : Nat) : BitVec 64 := qword256 (s₀.vy (X j)) (sel4 177 k)
/-- Lane `k` of `m`'s limb `j`. -/
def mq (j : Nat) : BitVec 64 := qword256 (s₀.mem.readW (s₀.ea (sc (oMT D + 32 * j))) 256) k
/-- A register's lane `k`. -/
def rq (r : VReg) : BitVec 64 := qword256 (s₀.vy r) k
/-- Lane `k` of `m'`. -/
def iq : BitVec 64 := qword256 (s₀.mem.readW (s₀.ea (sc (oMI S D))) 256) k
/-- Lane `k` of `UNB6`. -/
def uq : BitVec 64 := qword256 (s₀.mem.readW (s₀.ea (sc (oU6 S D))) 256) k
/-- Limb `0`'s low halves, from `2^52 - 1`. -/
def lowq : BitVec 64 := mad52 false (mad52 false (rq s₀ k rMask) (rq s₀ k rD) (xq s₀ k 0)) (rq s₀ k rA) (yq s₀ k 0)
/-- `T`: `m'` times the low halves, plus `m'`. -/
def tq : BitVec 64 := mad52 false (iq S s₀ D k) (lowq s₀ k) (iq S s₀ D k)
/-- Limb `j`'s sum (`j < L - 1`), less `UNB6` at limb `L - 2`. -/
def sq (j : Nat) : BitVec 64 :=
  lsum (xq s₀ k j) (yq s₀ k j) (xq s₀ k (j + 1)) (yq s₀ k (j + 1)) (rq s₀ k rD) (rq s₀ k rA) (tq S s₀ D k)
    (mq s₀ D k j) (mq s₀ D k (j + 1)) (rq s₀ k rMD) (rq s₀ k rMA) - (if j = S.L - 2 then uq S s₀ D k else 0)
/-- The carry into limb `j`. -/
def cq : Nat → BitVec 64
  | 0 => lowq s₀ k >>> 52
  | j + 1 => (sq S s₀ D k j + cq j).sshiftRight 52
/-- Limb `j` of the update. -/
def oq (j : Nat) : BitVec 64 :=
  if j < S.L - 1 then (sq S s₀ D k j + cq S s₀ D k j) &&& rq s₀ k rMask
  else ltop (xq s₀ k (S.L - 1)) (yq s₀ k (S.L - 1)) (rq s₀ k rD) (rq s₀ k rA) (tq S s₀ D k) (mq s₀ D k (S.L - 1))
    (rq s₀ k rMD) (rq s₀ k rMA) - rq s₀ k rUnb + cq S s₀ D k (S.L - 1)

end

/-- The registers the update reads and does not write. -/
def keptRegs : List VReg := [rD, rA, rMD, rMA, rMask, rUnb, .lo .xmm0]

/-- The state before limb `j` of the update from `s₀`. -/
structure UInv (S : Shape) (s₀ : State) (D j : Nat) (s : State) : Prop where
  hi : ∀ i, j ≤ i → i < S.L → s.vy (X i) = s₀.vy (X i)
  sw : ∀ k < 4, qword256 (s.vy (oReg j)) k = yq s₀ k j
  kept : ∀ r ∈ keptRegs, s.vy r = s₀.vy r
  t : ∀ k < 4, qword256 (s.vy rT) k = tq S s₀ D k
  c : ∀ k < 4, qword256 (s.vy rCarry) k = cq S s₀ D k j
  lo : ∀ i < j, ∀ k < 4, qword256 (s.vy (X i)) k = oq S s₀ D k i
  gp : GV.gp s = GV.gp s₀
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem sub0 (x : BitVec 64) : x - 0 = x := by simp

theorem X_ne : ∀ i < 11, ∀ j < 11, i ≠ j → X i ≠ X j := by decide

theorem oReg_cases (j : Nat) : oReg j = rO1 ∧ oReg (j + 1) = rO2 ∨ oReg j = rO2 ∧ oReg (j + 1) = rO1 := by
  unfold oReg
  by_cases h : j % 2 = 0
  · left; simp only [h, ite_true, show ¬ (j + 1) % 2 = 0 by omega, ite_false, and_self]
  · right; simp only [h, ite_false, show (j + 1) % 2 = 0 by omega, ite_true, and_self]

theorem oReg_ne (j : Nat) : ∀ i < 11, oReg j ≠ X i := by
  intro i hi
  rcases (oReg_cases j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> revert i <;> decide

theorem kept_ne : ∀ r ∈ keptRegs, r ≠ rTmp ∧ r ≠ rLow ∧ r ≠ rSum ∧ r ≠ rP2 ∧ r ≠ rO1 ∧ r ≠ rO2 ∧ r ≠ rCarry ∧
    r ≠ rT ∧ ∀ i < 11, r ≠ X i := by decide

theorem X_scr : ∀ i < 11, X i ≠ rTmp ∧ X i ≠ rLow ∧ X i ≠ rSum ∧ X i ≠ rP2 ∧ X i ≠ rO1 ∧ X i ≠ rO2 ∧
    X i ≠ rCarry ∧ X i ≠ rT := by decide

theorem oReg_ne_o (j : Nat) : oReg j ≠ oReg (j + 1) := by
  rcases oReg_cases j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

theorem oReg_scr (j : Nat) : oReg j ≠ rTmp ∧ oReg j ≠ rLow ∧ oReg j ≠ rSum ∧ oReg j ≠ rP2 ∧ oReg j ≠ rCarry ∧
    oReg j ≠ rT := by
  rcases oReg_cases j with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide

theorem ea_eq_of_gp {s s₀ : State} (h : GV.gp s = GV.gp s₀) (o : Nat) : s.ea (sc o) = s₀.ea (sc o) := by
  simp only [State.ea, show s.gpr = s₀.gpr from congrArg GV.GP.gpr h]

/-- After limb `j < L - 1`: the invariant at `j + 1`, from the limb's sum `E`. -/
theorem limb_post (S : Shape) (hS : LOk S) {s₀ s s' : State} {D j : Nat} (hj : j < S.L - 1) (h : UInv S s₀ D j s)
    (E : Nat → BitVec 64) (hE : ∀ k < 4, E k = sq S s₀ D k j + cq S s₀ D k j)
    (hX : ∀ k < 4, qword256 (s'.vy (X j)) k = E k &&& qword256 (s.vy rMask) k)
    (hC : ∀ k < 4, qword256 (s'.vy rCarry) k = (E k).sshiftRight 52)
    (hO : ∀ k < 4, qword256 (s'.vy (oReg (j + 1))) k = qword256 (s.vy (X (j + 1))) (sel4 177 k))
    (hF : ∀ r, r ≠ rTmp → r ≠ rLow → r ≠ rSum → r ≠ rP2 → r ≠ oReg (j + 1) → r ≠ rCarry → r ≠ X j →
      s'.vy r = s.vy r)
    (hgp : GV.gp s' = GV.gp s) (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    UInv S s₀ D (j + 1) s' := by
  have hL := hS; unfold LOk at hL
  have vk : ∀ r ∈ keptRegs, ∀ k, qword256 (s.vy r) k = rq s₀ k r := fun r hr k => by rw [h.kept r hr]; rfl
  refine ⟨fun i hi1 hi2 => ?_, fun k hk => ?_, fun r hr => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi k hk => ?_,
    hgp.trans h.gp, hm.trans h.mem, hrd.trans h.rd, hwr.trans h.wr⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := X_scr i (by omega)
    rw [hF _ n1 n2 n3 n4 (oReg_ne (j + 1) i (by omega)).symm n7 (X_ne i (by omega) j (by omega) (by omega))]
    exact h.hi i (by omega) hi2
  · rw [hO k hk, h.hi (j + 1) (by omega) (by omega)]; rfl
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, n9⟩ := kept_ne r hr
    refine (hF r n1 n2 n3 n4 ?_ n7 (n9 j (by omega))).trans (h.kept r hr)
    rcases oReg_cases j with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> with_reducible assumption
  · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := oReg_scr (j + 1)
    obtain ⟨-, -, -, -, -, -, -, m8⟩ := X_scr j (by omega)
    rw [hF rT (by decide) (by decide) (by decide) (by decide) n6.symm (by decide) m8.symm]; exact h.t k hk
  · rw [hC k hk, hE k hk]; rfl
  · by_cases hij : i = j
    · subst hij
      rw [hX k hk, hE k hk, vk rMask (by decide)]
      simp only [oq, show i < S.L - 1 from hj, ite_true]
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := X_scr i (by omega)
      rw [hF _ n1 n2 n3 n4 (oReg_ne (j + 1) i (by omega)).symm n7 (X_ne i (by omega) j (by omega) hij)]
      exact h.lo i (by omega) k hk

/-- Limb `j < L - 1` keeps the invariant. -/
theorem limb_step (S : Shape) (hS : LOk S) {s₀ s : State} {D j : Nat} (hj : j < S.L - 1) (h : UInv S s₀ D j s)
    (hR : ∀ i < S.L, InRegions (s₀.rd ++ s₀.wr) (s₀.ea (sc (oMT D + 32 * i))) 32)
    (hu : InRegions (s₀.rd ++ s₀.wr) (s₀.ea (sc (oU6 S D))) 32) :
    WP isa (.block (limb S D j (oReg j) (oReg (j + 1)))) s (UInv S s₀ D (j + 1)) := by
  have hL := hS; unfold LOk at hL
  have ea_eq := ea_eq_of_gp h.gp
  have hR' (i) (hi : i < S.L) : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * i))) 32 := by
    rw [h.rd, h.wr, ea_eq]
    exact hR i hi
  have hu' : InRegions (s.rd ++ s.wr) (s.ea (sc (oU6 S D))) 32 := by rw [h.rd, h.wr, ea_eq]; exact hu
  have mq_eq : ∀ i k, qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * i))) 256) k = mq s₀ D k i := fun i k => by
    rw [h.mem, ea_eq]; rfl
  have uq_eq : ∀ k, qword256 (s.mem.readW (s.ea (sc (oU6 S D))) 256) k = uq S s₀ D k := fun k => by
    rw [h.mem, ea_eq]; rfl
  have vx : ∀ k, qword256 (s.vy (X j)) k = xq s₀ k j := fun k => by rw [h.hi j (Nat.le_refl j) (by omega)]; rfl
  have vx1 : ∀ k, qword256 (s.vy (X (j + 1))) k = xq s₀ k (j + 1) := fun k => by
    rw [h.hi (j + 1) (by omega) (by omega)]; rfl
  have vk : ∀ r ∈ keptRegs, ∀ k, qword256 (s.vy r) k = rq s₀ k r := fun r hr k => by rw [h.kept r hr]; rfl
  by_cases hj2 : j = S.L - 2
  · subst hj2
    refine WP.mono (limbU_ok S hS s D (oReg_cases (S.L - 2)) (hR' _ (by omega)) (hR' _ (by omega)) hu') ?_
    rintro s' ⟨hX, hC, hO, hF, hgp, hm, hrd, hwr⟩
    refine limb_post S hS hj h _ (fun k hk => ?_) hX hC hO hF hgp hm hrd hwr
    rw [vx, h.sw k hk, vx1, vx1, h.t k hk, mq_eq, mq_eq, uq_eq, h.c k hk, vk rD (by decide), vk rA (by decide),
      vk rMD (by decide), vk rMA (by decide)]
    simp only [sq, ite_true]
    rfl
  · refine WP.mono (limb_ok S hS s D j (by omega) (oReg_cases j) (hR' j (by omega)) (hR' (j + 1) (by omega))) ?_
    rintro s' ⟨hX, hC, hO, hF, hgp, hm, hrd, hwr⟩
    refine limb_post S hS hj h _ (fun k hk => ?_) hX hC hO hF hgp hm hrd hwr
    rw [vx, h.sw k hk, vx1, vx1, h.t k hk, mq_eq, mq_eq, h.c k hk, vk rD (by decide), vk rA (by decide),
      vk rMD (by decide), vk rMA (by decide)]
    simp only [sq, hj2, ite_false, sub0]
    rfl

/-- The update's first instructions: the swapped limb `0`, the low halves, `T` and the first carry. -/
def uhead (S : Shape) (D : Nat) : List Instr :=
  [vperm rO1 (X 0) 0xb1, .eop (.vmovdqa64 rLow rMask), mlo rLow rD (X 0), mlo rLow rA rO1, vsrl rCarry rLow 52,
    .evLoad rT (sc (oMI S D)), mloM rT rLow (oMI S D)]

theorem flatMap_range_succ {α : Type} (f : Nat → List α) (n : Nat) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem update_eq (S : Shape) (hS : LOk S) (D : Nat) : update S D = uhead S D ++
    ((List.range (S.L - 1)).flatMap fun j => limb S D j (oReg j) (oReg (j + 1))) ++
    limb S D (S.L - 1) (oReg (S.L - 1)) (oReg (S.L - 1 + 1)) := by
  have hL := hS; unfold LOk at hL
  rw [update, uhead, List.append_assoc, ← flatMap_range_succ, show S.L - 1 + 1 = S.L by omega]

theorem uhead_ok (S : Shape) (hS : LOk S) (s : State) (D : Nat) (hI : InRegions (s.rd ++ s.wr) (s.ea (sc (oMI S D))) 32) :
    WP isa (.block (uhead S D)) s (UInv S s D 0) := by
  vrun [uhead, hI]
  refine ⟨fun i _ hi => ?_, fun k hk => ?_, fun r hr => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi => absurd hi
    (Nat.not_lt_zero _), ?_, ?_, ?_, ?_⟩
  rotate_left 5
  all_goals try simp only [setVy_gp, EOp.exec_gp, setVy_mem, EOp.exec_mem, setVy_rd, EOp.exec_rd, setVy_wr,
    EOp.exec_wr]
  · obtain ⟨-, n2, -, -, n5, -, n7, n8⟩ := X_scr i (by unfold LOk at hS; omega)
    simp only [rLow, rO1, rCarry, rT, vr] at n2 n5 n7 n8
    vframe [n2, n5, n7, n8]
  · vread [hk, oReg, X, Nat.reduceMod, yq]
  · obtain ⟨-, n2, -, -, n5, -, n7, n8, -⟩ := kept_ne r hr
    simp only [rLow, rO1, rCarry, rT, vr] at n2 n5 n7 n8
    vframe [n2, n5, n7, n8]
  · vread [hk, X, tq, lowq, iq, rq, xq, yq]
  · vread [hk, X, cq, lowq, rq, xq, yq]

/-- The limbs below the top keep the invariant. -/
theorem limbs_steps (S : Shape) (hS : LOk S) {s₀ : State} {D : Nat}
    (hR : ∀ i < S.L, InRegions (s₀.rd ++ s₀.wr) (s₀.ea (sc (oMT D + 32 * i))) 32)
    (hu : InRegions (s₀.rd ++ s₀.wr) (s₀.ea (sc (oU6 S D))) 32) :
    ∀ n ≤ S.L - 1, ∀ {s : State}, UInv S s₀ D 0 s →
      WP isa (.block ((List.range n).flatMap fun j => limb S D j (oReg j) (oReg (j + 1)))) s (UInv S s₀ D n)
  | 0, _, _, h => WP.block_nil h
  | n + 1, hn, _, h => by
    rw [flatMap_range_succ, WP.block_append_iff]
    exact WP.mono (limbs_steps S hS hR hu n (by omega) h) fun t ht => limb_step S hS (by omega) ht hR hu

/-- After the update from `s₀`: limb `j` is `oq … j`, and the other registers it reads are kept. -/
structure UOut (S : Shape) (s₀ : State) (D : Nat) (s : State) : Prop where
  out : ∀ i < S.L, ∀ k < 4, qword256 (s.vy (X i)) k = oq S s₀ D k i
  kept : ∀ r ∈ keptRegs, s.vy r = s₀.vy r
  gp : GV.gp s = GV.gp s₀
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- The top limb ends the update. -/
theorem limbT_step (S : Shape) (hS : LOk S) {s₀ s : State} {D : Nat} (h : UInv S s₀ D (S.L - 1) s)
    (hR : ∀ i < S.L, InRegions (s₀.rd ++ s₀.wr) (s₀.ea (sc (oMT D + 32 * i))) 32) :
    WP isa (.block (limb S D (S.L - 1) (oReg (S.L - 1)) (oReg (S.L - 1 + 1)))) s (UOut S s₀ D) := by
  have hL := hS; unfold LOk at hL
  have ea_eq := ea_eq_of_gp h.gp
  have h7 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * (S.L - 1)))) 32 := by
    rw [h.rd, h.wr, ea_eq]; exact hR _ (by omega)
  refine WP.mono (limbT_ok S hS s D (oReg_cases (S.L - 1)) h7) ?_
  rintro s' ⟨hX, hF, hgp, hm, hrd, hwr⟩
  have vk : ∀ r ∈ keptRegs, ∀ k, qword256 (s.vy r) k = rq s₀ k r := fun r hr k => by rw [h.kept r hr]; rfl
  refine ⟨fun i hi k hk => ?_, fun r hr => ?_, hgp.trans h.gp, hm.trans h.mem, hrd.trans h.rd, hwr.trans h.wr⟩
  · by_cases hij : i = S.L - 1
    · subst hij
      rw [hX k hk, h.hi _ (Nat.le_refl _) (by omega), h.sw k hk, h.t k hk, h.c k hk, vk rD (by decide),
        vk rA (by decide), vk rMD (by decide), vk rMA (by decide), vk rUnb (by decide), h.mem, ea_eq]
      simp only [oq, Nat.lt_irrefl, ite_false]
      rfl
    · obtain ⟨n1, n2, n3, n4, -⟩ := X_scr i (by omega)
      rw [hF _ n1 n2 n3 n4 (X_ne i (by omega) _ (by omega) hij)]
      exact h.lo i (by omega) k hk
  · obtain ⟨n1, n2, n3, n4, -, -, -, -, n9⟩ := kept_ne r hr
    rw [hF r n1 n2 n3 n4 (n9 _ (by omega))]; exact h.kept r hr

/-- The update. -/
theorem update_ok (S : Shape) (hS : LOk S) (s : State) (D : Nat)
    (hR : ∀ i < S.L, InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * i))) 32)
    (hI : InRegions (s.rd ++ s.wr) (s.ea (sc (oMI S D))) 32)
    (hu : InRegions (s.rd ++ s.wr) (s.ea (sc (oU6 S D))) 32) :
    WP isa (.block (update S D)) s (UOut S s D) := by
  rw [update_eq S hS, WP.block_append_iff, WP.block_append_iff]
  exact WP.mono (uhead_ok S hS s D hI) fun s1 h1 =>
    WP.mono (limbs_steps S hS hR hu _ (Nat.le_refl _) h1) fun s2 h2 => limbT_step S hS h2 hR

end VG.Proof.Weierstrass.X86_64.IV
