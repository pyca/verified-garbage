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
theorem X_hi : ∀ j, j < 8 → ∃ h : HReg, X j = .hi h ∧ h ≠ .xmm24 ∧ h ≠ .xmm25 ∧ h ≠ .xmm26 ∧ h ≠ .xmm27 ∧
    h ≠ .xmm28 ∧ h ≠ .xmm29 ∧ h ≠ .xmm30 ∧ h ≠ .xmm31
  | 0, _ => ⟨.xmm16, rfl, by decide⟩ | 1, _ => ⟨.xmm17, rfl, by decide⟩ | 2, _ => ⟨.xmm18, rfl, by decide⟩
  | 3, _ => ⟨.xmm19, rfl, by decide⟩ | 4, _ => ⟨.xmm20, rfl, by decide⟩ | 5, _ => ⟨.xmm21, rfl, by decide⟩
  | 6, _ => ⟨.xmm22, rfl, by decide⟩ | 7, _ => ⟨.xmm23, rfl, by decide⟩
  | _ + 8, h => absurd h (by omega)

theorem X_succ_ne : ∀ j, j < 7 → X j ≠ X (j + 1) := by decide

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
        q_bcast, sel4_lt, rSum, rTmp, rLow, rP2, rD, rA, rT, vr, rMD, rMA, rCarry, rMask, rO1, rO2, rUnb, rUnb6,
        VReg.hi.injEq, VReg.lo.injEq, reduceCtorEq, ite_true, ite_false, BitVec.xor_self,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.ofNat_eq_ofNat, min52, Nat.reduceLT, $ls,*]))

/-- Reads a register the block does not write through `vrun`'s state. -/
syntax "vframe" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| vframe) => `(tactic| vframe [])
  | `(tactic| vframe [$ls,*]) => `(tactic| (
      set_option linter.unusedSimpArgs false in
      simp only [EOp.exec, vy_setVy, rSum, rTmp, rLow, rP2, rCarry, rO1, rO2, rT, vr, ite_false, $ls,*]))

/-- Limb `j < 6` of the update. -/
theorem limb_ok (s : State) (D j : Nat) (hj : j < 6) {o on : VReg}
    (ho : o = rO1 ∧ on = rO2 ∨ o = rO2 ∧ on = rO1)
    (h0 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * j))) 32)
    (h1 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * (j + 1)))) 32) :
    WP isa (.block (limb D j o on)) s fun s' =>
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
  obtain ⟨xj, hx, a1, a2, a3, a4, a5, a6, a7, a8⟩ := X_hi j (by omega)
  obtain ⟨xj1, hx1, b1, b2, b3, b4, b5, b6, b7, b8⟩ := X_hi (j + 1) (by omega)
  obtain hne : xj ≠ xj1 := fun h => X_succ_ne j (by omega) (by rw [hx, hx1, h])
  have hlt : (j < 7) = True := eq_true (by omega)
  have h6 : (j = 6) = False := eq_false (by omega)
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · vrun [limb, h0, h1, hlt, h6]
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun r t1 t2 t3 t4 t5 t6 t7 => ?_⟩
    rotate_left 3
    · simp only [rSum, rTmp, rLow, rP2, rCarry, rO1, rO2, vr, hx] at t1 t2 t3 t4 t5 t6 t7
      vframe [t1, t2, t3, t4, t5, t6, t7, hx]
    all_goals
      vread [hk, hx, hx1, lsum, a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, hne,
        a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm, b1.symm, b2.symm, b3.symm,
        b4.symm, b5.symm, b6.symm, b7.symm, b8.symm, hne.symm]

/-- Limb `6`: limb `j`'s, less `UNB6`. -/
theorem limb6_ok (s : State) (D : Nat)
    (h0 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * 6))) 32)
    (h1 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * (6 + 1)))) 32) :
    WP isa (.block (limb D 6 rO1 rO2)) s fun s' =>
      (∀ k < 4, qword256 (s'.vy (X 6)) k =
        (lsum (qword256 (s.vy (X 6)) k) (qword256 (s.vy rO1) k) (qword256 (s.vy (X (6 + 1))) k)
          (qword256 (s.vy (X (6 + 1))) (sel4 177 k)) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
          (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * 6))) 256) k)
          (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (6 + 1)))) 256) k)
          (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) - qword256 (s.vy rUnb6) k + qword256 (s.vy rCarry) k) &&&
          qword256 (s.vy rMask) k) ∧
      (∀ k < 4, qword256 (s'.vy rCarry) k =
        (lsum (qword256 (s.vy (X 6)) k) (qword256 (s.vy rO1) k) (qword256 (s.vy (X (6 + 1))) k)
          (qword256 (s.vy (X (6 + 1))) (sel4 177 k)) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
          (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * 6))) 256) k)
          (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (6 + 1)))) 256) k)
          (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) - qword256 (s.vy rUnb6) k +
            qword256 (s.vy rCarry) k).sshiftRight 52) ∧
      (∀ k < 4, qword256 (s'.vy rO2) k = qword256 (s.vy (X (6 + 1))) (sel4 177 k)) ∧
      (∀ r, r ≠ rTmp → r ≠ rLow → r ≠ rSum → r ≠ rP2 → r ≠ rO2 → r ≠ rCarry → r ≠ X 6 → s'.vy r = s.vy r) ∧
      GV.gp s' = GV.gp s ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  vrun [limb, h0, h1, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul]
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun r t1 t2 t3 t4 t5 t6 t7 => ?_⟩
  rotate_left 3
  · simp only [rSum, rTmp, rLow, rP2, rCarry, rO2, vr, X] at t1 t2 t3 t4 t5 t6 t7
    vframe [t1, t2, t3, t4, t5, t6, t7, X]
  all_goals vread [hk, X, lsum, Nat.reduceAdd, Nat.reduceMul]

/-- The top limb's sum before the carry: the high halves of `D x`, `A o`, `T m`, less `x` and `o`
where `D` and `A` are negative. -/
def ltop (x o d a t m md ma : BitVec 64) : BitVec 64 :=
  mad52 true (mad52 true 0 d x) t m + mad52 true 0 a o - ((x &&& md) + (o &&& ma))

/-- Limb `7`, the top one: its sum less `UNB`, plus the carry. -/
theorem limb7_ok (s : State) (D : Nat) (h0 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * 7))) 32) :
    WP isa (.block (limb D 7 rO2 rO1)) s fun s' =>
      (∀ k < 4, qword256 (s'.vy (X 7)) k =
        ltop (qword256 (s.vy (X 7)) k) (qword256 (s.vy rO2) k) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
          (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * 7))) 256) k)
          (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) - qword256 (s.vy rUnb) k + qword256 (s.vy rCarry) k) ∧
      (∀ r, r ≠ rTmp → r ≠ rLow → r ≠ rSum → r ≠ rP2 → r ≠ X 7 → s'.vy r = s.vy r) ∧
      GV.gp s' = GV.gp s ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  vrun [limb, h0, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff]
  refine ⟨fun k hk => ?_, fun r t1 t2 t3 t4 t5 => ?_⟩
  · vread [hk, X, ltop, Nat.reduceAdd, Nat.reduceMul]
  · simp only [rSum, rTmp, rLow, rP2, vr, X] at t1 t2 t3 t4 t5
    vframe [t1, t2, t3, t4, t5, X]

/-! ## The update's limbs in turn -/

section
variable (s₀ : State) (D k : Nat)

/-- Lane `k` of limb `j` before the update. -/
def xq (j : Nat) : BitVec 64 := qword256 (s₀.vy (X j)) k
/-- The other lane of the pair (`f` with `g`, `a` with `b`). -/
def yq (j : Nat) : BitVec 64 := qword256 (s₀.vy (X j)) (sel4 177 k)
/-- Lane `k` of `m`'s limb `j`. -/
def mq (j : Nat) : BitVec 64 := qword256 (s₀.mem.readW (s₀.ea (sc (oMT D + 32 * j))) 256) k
/-- A register's lane `k`. -/
def rq (r : VReg) : BitVec 64 := qword256 (s₀.vy r) k
/-- Lane `k` of `m'`. -/
def iq : BitVec 64 := qword256 (s₀.mem.readW (s₀.ea (sc (oMI D))) 256) k
/-- Limb `0`'s low halves, from `2^52 - 1`. -/
def lowq : BitVec 64 := mad52 false (mad52 false (rq s₀ k rMask) (rq s₀ k rD) (xq s₀ k 0)) (rq s₀ k rA) (yq s₀ k 0)
/-- `T`: `m'` times the low halves, plus `m'`. -/
def tq : BitVec 64 := mad52 false (iq s₀ D k) (lowq s₀ k) (iq s₀ D k)
/-- Limb `j`'s sum (`j < 7`), less `UNB6` at limb `6`. -/
def sq (j : Nat) : BitVec 64 :=
  lsum (xq s₀ k j) (yq s₀ k j) (xq s₀ k (j + 1)) (yq s₀ k (j + 1)) (rq s₀ k rD) (rq s₀ k rA) (tq s₀ D k)
    (mq s₀ D k j) (mq s₀ D k (j + 1)) (rq s₀ k rMD) (rq s₀ k rMA) - (if j = 6 then rq s₀ k rUnb6 else 0)
/-- The carry into limb `j`. -/
def cq : Nat → BitVec 64
  | 0 => lowq s₀ k >>> 52
  | j + 1 => (sq s₀ D k j + cq j).sshiftRight 52
/-- Limb `j` of the update. -/
def oq (j : Nat) : BitVec 64 :=
  if j < 7 then (sq s₀ D k j + cq s₀ D k j) &&& rq s₀ k rMask
  else ltop (xq s₀ k 7) (yq s₀ k 7) (rq s₀ k rD) (rq s₀ k rA) (tq s₀ D k) (mq s₀ D k 7) (rq s₀ k rMD)
    (rq s₀ k rMA) - rq s₀ k rUnb + cq s₀ D k 7

end

/-- The registers the update reads and does not write. -/
def keptRegs : List VReg := [rD, rA, rMD, rMA, rMask, rUnb, rUnb6]

/-- The state before limb `j` of the update from `s₀`. -/
structure UInv (s₀ : State) (D j : Nat) (s : State) : Prop where
  hi : ∀ i, j ≤ i → i < 8 → s.vy (X i) = s₀.vy (X i)
  sw : ∀ k < 4, qword256 (s.vy (oReg j)) k = yq s₀ k j
  kept : ∀ r ∈ keptRegs, s.vy r = s₀.vy r
  t : ∀ k < 4, qword256 (s.vy rT) k = tq s₀ D k
  c : ∀ k < 4, qword256 (s.vy rCarry) k = cq s₀ D k j
  lo : ∀ i < j, ∀ k < 4, qword256 (s.vy (X i)) k = oq s₀ D k i
  gp : GV.gp s = GV.gp s₀
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem sub0 (x : BitVec 64) : x - 0 = x := by simp

theorem X_ne : ∀ i < 8, ∀ j < 8, i ≠ j → X i ≠ X j := by decide

theorem oReg_cases (j : Nat) : oReg j = rO1 ∧ oReg (j + 1) = rO2 ∨ oReg j = rO2 ∧ oReg (j + 1) = rO1 := by
  unfold oReg
  by_cases h : j % 2 = 0
  · left; simp only [h, ite_true, show ¬ (j + 1) % 2 = 0 by omega, ite_false, and_self]
  · right; simp only [h, ite_false, show (j + 1) % 2 = 0 by omega, ite_true, and_self]

theorem oReg_ne (j : Nat) : ∀ i < 8, oReg j ≠ X i := by
  intro i hi
  rcases (oReg_cases j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> revert i <;> decide

theorem kept_ne : ∀ r ∈ keptRegs, r ≠ rTmp ∧ r ≠ rLow ∧ r ≠ rSum ∧ r ≠ rP2 ∧ r ≠ rO1 ∧ r ≠ rO2 ∧ r ≠ rCarry ∧
    r ≠ rT ∧ ∀ i < 8, r ≠ X i := by decide

theorem X_scr : ∀ i < 8, X i ≠ rTmp ∧ X i ≠ rLow ∧ X i ≠ rSum ∧ X i ≠ rP2 ∧ X i ≠ rO1 ∧ X i ≠ rO2 ∧
    X i ≠ rCarry ∧ X i ≠ rT := by decide

theorem oReg_ne_o (j : Nat) : oReg j ≠ oReg (j + 1) := by
  rcases oReg_cases j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

theorem oReg_scr (j : Nat) : oReg j ≠ rTmp ∧ oReg j ≠ rLow ∧ oReg j ≠ rSum ∧ oReg j ≠ rP2 ∧ oReg j ≠ rCarry := by
  rcases oReg_cases j with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide

/-- Limb `j < 6` keeps the invariant. -/
theorem limb_step {s₀ s : State} {D j : Nat} (hj : j < 6) (h : UInv s₀ D j s)
    (hR : ∀ i < 8, InRegions (s₀.rd ++ s₀.wr) (s₀.ea (sc (oMT D + 32 * i))) 32) :
    WP isa (.block (limb D j (oReg j) (oReg (j + 1)))) s (UInv s₀ D (j + 1)) := by
  have ea_eq : ∀ o, s.ea (sc o) = s₀.ea (sc o) := fun o => by
    simp only [State.ea, show s.gpr = s₀.gpr from congrArg GV.GP.gpr h.gp]
  have hR' (i) (hi : i < 8) : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * i))) 32 := by
    rw [h.rd, h.wr, ea_eq]
    exact hR i hi
  refine WP.mono (limb_ok s D j hj (oReg_cases j) (hR' j (by omega)) (hR' (j + 1) (by omega))) ?_
  rintro s' ⟨hX, hC, hO, hF, hgp, hm, hrd, hwr⟩
  have mq_eq : ∀ i k, qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * i))) 256) k = mq s₀ D k i := fun i k => by
    rw [h.mem, ea_eq]; rfl
  have vx : ∀ k, qword256 (s.vy (X j)) k = xq s₀ k j := fun k => by rw [h.hi j (Nat.le_refl j) (by omega)]; rfl
  have vx1 : ∀ k, qword256 (s.vy (X (j + 1))) k = xq s₀ k (j + 1) := fun k => by
    rw [h.hi (j + 1) (by omega) (by omega)]; rfl
  have vk : ∀ r ∈ keptRegs, ∀ k, qword256 (s.vy r) k = rq s₀ k r := fun r hr k => by rw [h.kept r hr]; rfl
  have kF : ∀ r ∈ keptRegs, s'.vy r = s.vy r := fun r hr => by
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, n9⟩ := kept_ne r hr
    refine hF r n1 n2 n3 n4 ?_ n7 (n9 j (by omega))
    rcases oReg_cases j with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> with_reducible assumption
  have hsum : ∀ k < 4, lsum (qword256 (s.vy (X j)) k) (qword256 (s.vy (oReg j)) k) (qword256 (s.vy (X (j + 1))) k)
        (qword256 (s.vy (X (j + 1))) (sel4 177 k)) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
        (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * j))) 256) k)
        (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (j + 1)))) 256) k)
        (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) + qword256 (s.vy rCarry) k = sq s₀ D k j + cq s₀ D k j := by
    intro k hk
    rw [vx, h.sw k hk, vx1, vx1, h.t k hk, mq_eq, mq_eq, h.c k hk, vk rD (by decide), vk rA (by decide),
      vk rMD (by decide), vk rMA (by decide)]
    simp only [sq, show ¬ j = 6 by omega, ite_false, sub0]
    rfl
  refine ⟨fun i hi1 hi2 => ?_, fun k hk => ?_, fun r hr => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi k hk => ?_,
    hgp.trans h.gp, hm.trans h.mem, hrd.trans h.rd, hwr.trans h.wr⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := X_scr i hi2
    rw [hF _ n1 n2 n3 n4 (oReg_ne (j + 1) i hi2).symm n7 (X_ne i hi2 j (by omega) (by omega))]
    exact h.hi i (by omega) hi2
  · rw [hO k hk, h.hi (j + 1) (by omega) (by omega)]; rfl
  · rw [kF r hr]; exact h.kept r hr
  · obtain ⟨-, -, -, -, -, -, -, n8⟩ := X_scr 0 (by decide)
    have e : s'.vy rT = s.vy rT := by
      obtain ⟨n1, n2, n3, n4, n5⟩ := oReg_scr (j + 1)
      exact hF rT (by decide) (by decide) (by decide) (by decide) (by
        rcases oReg_cases j with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> decide) (by decide)
        (by obtain ⟨-, -, -, -, -, -, -, m8⟩ := X_scr j (by omega); exact m8.symm)
    rw [e]; exact h.t k hk
  · rw [hC k hk, hsum k hk]; rfl
  · by_cases hij : i = j
    · subst hij
      rw [hX k hk, hsum k hk, vk rMask (by decide)]
      simp only [oq, show i < 7 by omega, ite_true]
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := X_scr i (by omega)
      rw [hF _ n1 n2 n3 n4 (oReg_ne (j + 1) i (by omega)).symm n7 (X_ne i (by omega) j (by omega) hij)]
      exact h.lo i (by omega) k hk

/-- The update's first instructions: the swapped limb `0`, the low halves, `T` and the first carry. -/
def uhead (D : Nat) : List Instr :=
  [vperm rO1 (X 0) 0xb1, .eop (.vmovdqa64 rLow rMask), mlo rLow rD (X 0), mlo rLow rA rO1, vsrl rCarry rLow 52,
    .evLoad rT (sc (oMI D)), mloM rT rLow (oMI D)]

theorem update_eq (D : Nat) : update D = uhead D ++
    (limb D 0 (oReg 0) (oReg 1) ++ limb D 1 (oReg 1) (oReg 2) ++ limb D 2 (oReg 2) (oReg 3) ++
      limb D 3 (oReg 3) (oReg 4) ++ limb D 4 (oReg 4) (oReg 5) ++ limb D 5 (oReg 5) (oReg 6)) ++
    limb D 6 rO1 rO2 ++ limb D 7 rO2 rO1 := by
  simp only [update, uhead, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, List.cons_append, oReg, Nat.reduceMod, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false]

theorem uhead_ok (s : State) (D : Nat) (hI : InRegions (s.rd ++ s.wr) (s.ea (sc (oMI D))) 32) :
    WP isa (.block (uhead D)) s (UInv s D 0) := by
  vrun [uhead, hI]
  refine ⟨fun i _ hi => ?_, fun k hk => ?_, fun r hr => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi => absurd hi
    (Nat.not_lt_zero _), ?_, ?_, ?_, ?_⟩
  rotate_left 5
  all_goals try simp only [setVy_gp, EOp.exec_gp, setVy_mem, EOp.exec_mem, setVy_rd, EOp.exec_rd, setVy_wr,
    EOp.exec_wr]
  · obtain ⟨-, n2, -, -, n5, -, n7, n8⟩ := X_scr i hi
    simp only [rLow, rO1, rCarry, rT, vr] at n2 n5 n7 n8
    vframe [n2, n5, n7, n8]
  · vread [hk, oReg, X, Nat.reduceMod, yq]
  · obtain ⟨-, n2, -, -, n5, -, n7, n8, -⟩ := kept_ne r hr
    simp only [rLow, rO1, rCarry, rT, vr] at n2 n5 n7 n8
    vframe [n2, n5, n7, n8]
  · vread [hk, X, tq, lowq, iq, rq, xq, yq]
  · vread [hk, X, cq, lowq, rq, xq, yq]

/-- Limb `6` keeps the invariant. -/
theorem limb6_step {s₀ s : State} {D : Nat} (h : UInv s₀ D 6 s)
    (hR : ∀ i < 8, InRegions (s₀.rd ++ s₀.wr) (s₀.ea (sc (oMT D + 32 * i))) 32) :
    WP isa (.block (limb D 6 rO1 rO2)) s (UInv s₀ D 7) := by
  have ea_eq : ∀ o, s.ea (sc o) = s₀.ea (sc o) := fun o => by
    simp only [State.ea, show s.gpr = s₀.gpr from congrArg GV.GP.gpr h.gp]
  have hR' (i) (hi : i < 8) : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * i))) 32 := by
    rw [h.rd, h.wr, ea_eq]
    exact hR i hi
  refine WP.mono (limb6_ok s D (hR' 6 (by omega)) (hR' 7 (by omega))) ?_
  rintro s' ⟨hX, hC, hO, hF, hgp, hm, hrd, hwr⟩
  have mq_eq : ∀ i k, qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * i))) 256) k = mq s₀ D k i := fun i k => by
    rw [h.mem, ea_eq]; rfl
  have vx : ∀ i, 6 ≤ i → i < 8 → ∀ k, qword256 (s.vy (X i)) k = xq s₀ k i := fun i h1 h2 k => by
    rw [h.hi i h1 h2]; rfl
  have vk : ∀ r ∈ keptRegs, ∀ k, qword256 (s.vy r) k = rq s₀ k r := fun r hr k => by rw [h.kept r hr]; rfl
  have hsum : ∀ k < 4, lsum (qword256 (s.vy (X 6)) k) (qword256 (s.vy rO1) k) (qword256 (s.vy (X (6 + 1))) k)
        (qword256 (s.vy (X (6 + 1))) (sel4 177 k)) (qword256 (s.vy rD) k) (qword256 (s.vy rA) k)
        (qword256 (s.vy rT) k) (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * 6))) 256) k)
        (qword256 (s.mem.readW (s.ea (sc (oMT D + 32 * (6 + 1)))) 256) k)
        (qword256 (s.vy rMD) k) (qword256 (s.vy rMA) k) - qword256 (s.vy rUnb6) k + qword256 (s.vy rCarry) k =
        sq s₀ D k 6 + cq s₀ D k 6 := by
    intro k hk
    have sw := h.sw k hk
    simp only [oReg, Nat.reduceMod, ite_true] at sw
    rw [vx 6 (by omega) (by omega), sw, vx 7 (by omega) (by omega), vx 7 (by omega) (by omega), h.t k hk, mq_eq,
      mq_eq, h.c k hk, vk rD (by decide), vk rA (by decide), vk rMD (by decide), vk rMA (by decide),
      vk rUnb6 (by decide)]
    simp only [sq, ite_true]
    rfl
  refine ⟨fun i hi1 hi2 => ?_, fun k hk => ?_, fun r hr => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi k hk => ?_,
    hgp.trans h.gp, hm.trans h.mem, hrd.trans h.rd, hwr.trans h.wr⟩
  · obtain rfl : i = 7 := by omega
    rw [hF _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.hi 7 (by omega) (by omega)
  · simp only [oReg, Nat.reduceMod, Nat.one_ne_zero, ite_false]
    rw [hO k hk, h.hi 7 (by omega) (by omega)]; rfl
  · obtain ⟨n1, n2, n3, n4, -, n6, n7, -, n9⟩ := kept_ne r hr
    rw [hF r n1 n2 n3 n4 n6 n7 (n9 6 (by omega))]; exact h.kept r hr
  · rw [hF rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.t k hk
  · rw [hC k hk, hsum k hk]; rfl
  · by_cases hij : i = 6
    · subst hij
      rw [hX k hk, hsum k hk, vk rMask (by decide)]
      simp only [oq, Nat.reduceLT, ite_true]
    · obtain ⟨n1, n2, n3, n4, -, n6, n7, -⟩ := X_scr i (by omega)
      rw [hF _ n1 n2 n3 n4 n6 n7 (X_ne i (by omega) 6 (by omega) hij)]
      exact h.lo i (by omega) k hk

/-- After the update from `s₀`: limb `j` is `oq … j`, and the other registers it reads are kept. -/
structure UOut (s₀ : State) (D : Nat) (s : State) : Prop where
  out : ∀ i < 8, ∀ k < 4, qword256 (s.vy (X i)) k = oq s₀ D k i
  kept : ∀ r ∈ keptRegs, s.vy r = s₀.vy r
  gp : GV.gp s = GV.gp s₀
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- Limb `7` ends the update. -/
theorem limb7_step {s₀ s : State} {D : Nat} (h : UInv s₀ D 7 s)
    (hR : ∀ i < 8, InRegions (s₀.rd ++ s₀.wr) (s₀.ea (sc (oMT D + 32 * i))) 32) :
    WP isa (.block (limb D 7 rO2 rO1)) s (UOut s₀ D) := by
  have ea_eq : ∀ o, s.ea (sc o) = s₀.ea (sc o) := fun o => by
    simp only [State.ea, show s.gpr = s₀.gpr from congrArg GV.GP.gpr h.gp]
  have h7 : InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * 7))) 32 := by
    rw [h.rd, h.wr, ea_eq]; exact hR 7 (by omega)
  refine WP.mono (limb7_ok s D h7) ?_
  rintro s' ⟨hX, hF, hgp, hm, hrd, hwr⟩
  have vk : ∀ r ∈ keptRegs, ∀ k, qword256 (s.vy r) k = rq s₀ k r := fun r hr k => by rw [h.kept r hr]; rfl
  refine ⟨fun i hi k hk => ?_, fun r hr => ?_, hgp.trans h.gp, hm.trans h.mem, hrd.trans h.rd, hwr.trans h.wr⟩
  · by_cases hij : i = 7
    · subst hij
      have sw := h.sw k hk
      simp only [oReg, Nat.reduceMod, Nat.one_ne_zero, ite_false] at sw
      rw [hX k hk, h.hi 7 (by omega) (by omega), sw, h.t k hk, h.c k hk, vk rD (by decide), vk rA (by decide),
        vk rMD (by decide), vk rMA (by decide), vk rUnb (by decide), h.mem, ea_eq]
      simp only [oq, Nat.lt_irrefl, ite_false]
      rfl
    · obtain ⟨n1, n2, n3, n4, -⟩ := X_scr i (by omega)
      rw [hF _ n1 n2 n3 n4 (X_ne i (by omega) 7 (by omega) hij)]
      exact h.lo i (by omega) k hk
  · obtain ⟨n1, n2, n3, n4, -, -, -, -, n9⟩ := kept_ne r hr
    rw [hF r n1 n2 n3 n4 (n9 7 (by omega))]; exact h.kept r hr

/-- The update. -/
theorem update_ok (s : State) (D : Nat)
    (hR : ∀ i < 8, InRegions (s.rd ++ s.wr) (s.ea (sc (oMT D + 32 * i))) 32)
    (hI : InRegions (s.rd ++ s.wr) (s.ea (sc (oMI D))) 32) :
    WP isa (.block (update D)) s (UOut s D) := by
  rw [update_eq]
  refine WP.block_append_iff.mpr (WP.mono ?_ fun s8 h8 => limb7_step h8 hR)
  refine WP.block_append_iff.mpr (WP.mono ?_ fun s7 h7 => limb6_step h7 hR)
  refine WP.block_append_iff.mpr (WP.mono (uhead_ok s D hI) fun s1 h1 => ?_)
  refine WP.block_append_iff.mpr (WP.mono ?_ fun s6 h6 => limb_step (by decide) h6 hR)
  refine WP.block_append_iff.mpr (WP.mono ?_ fun s5 h5 => limb_step (by decide) h5 hR)
  refine WP.block_append_iff.mpr (WP.mono ?_ fun s4 h4 => limb_step (by decide) h4 hR)
  refine WP.block_append_iff.mpr (WP.mono ?_ fun s3 h3 => limb_step (by decide) h3 hR)
  refine WP.block_append_iff.mpr (WP.mono ?_ fun s2 h2 => limb_step (by decide) h2 hR)
  exact limb_step (by decide) h1 hR

end VG.Proof.Weierstrass.X86_64.IV
