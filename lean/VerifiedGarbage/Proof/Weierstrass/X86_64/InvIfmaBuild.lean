module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaLane
public import VerifiedGarbage.Proof.X25519.X86_64.Step
import VerifiedGarbage.Proof.Poly1305.X86_64.Avx2.Sym
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

-- separate module: the build of the next batch's operands, whose proof needs the vector framework but not the steps

/-!
# The IFMA inversion on x86-64: the matrix in lanes

`build` puts the next update's matrix, negated in `r9`–`r12`, into the lanes
of `rD` and `rA` (`D = (2a, 2b, a, b)` from two registers), with the sign masks
and the top limb's corrections `UNB`, `UNB6` (`build_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Poly1305.X86_64.Avx2 (sel4 sel4_lt qword256_cat cases4)
open VG.Proof.X25519.X86_64 (Keeps)

section
variable (s : State) {k : Nat} (hk : k < 4) (r : VReg)
include hk

theorem q_movq (d : VReg) (g : Reg) :
    qword256 ((EOp.exec (.vmovq d g) s).vy r) k =
      if r = d then (if k = 0 then s.gpr g else 0) else qword256 (s.vy r) k := by
  simp only [EOp.exec, vy_setVy]
  split
  · rw [show (0 : BitVec 192) ++ s.gpr g = (0 : BitVec 64) ++ (0 : BitVec 64) ++ (0 : BitVec 64) ++ s.gpr g by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_append], qword256_cat _ _ _ _ hk]
    rcases cases4 hk with rfl | rfl | rfl | rfl <;> rfl
  · rfl

end

theorem sar1 {S : Int} (h1 : -2 ^ 63 ≤ S) (h2 : S < 2 ^ 63) :
    (BitVec.ofInt 64 S).sshiftRight 1 = BitVec.ofInt 64 (S / 2) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  push_cast; rfl

theorem odd51 (S : Int) :
    (BitVec.ofInt 64 S <<< 63) >>> 12 = BitVec.ofInt 64 (S % 2 * 2 ^ 51) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := Int.emod_nonneg S (by decide : (2 : Int) ≠ 0)
  have := Int.emod_lt_of_pos S (by decide : (0 : Int) < 2)
  have e : ((S % 2 ^ 64).toNat % 2) = (S % 2).toNat := by omega
  omega

/-- `build`: the matrix `(u, v, q, r)`, negated in `r9`–`r12`, into lanes. -/
theorem build_ok (s : State) (D : Nat) {u v q r : Int} (hM : MatOk u v q r)
    (h9 : s.gpr .r9 = BitVec.ofInt 64 (-u)) (h10 : s.gpr .r10 = BitVec.ofInt 64 (-v))
    (h11 : s.gpr .r11 = BitVec.ofInt 64 (-q)) (h12 : s.gpr .r12 = BitVec.ofInt 64 (-r))
    (hmask : ∀ k < 4, qword256 (s.vy rMask) k = 0xFFFFFFFFFFFFF)
    (hbs : InRegions (s.rd ++ s.wr) (s.ea (sc (oBS D))) 8) (hbv : s.mem.readW (s.ea (sc (oBS D))) 64 = 2 ^ 51) :
    WP isa (.block (build D)) s fun t => BuildOk t u v q r ∧ (∀ j < 8, t.vy (X j) = s.vy (X j)) ∧
      GV.gp t = GV.gp s ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  vrun [build, buildOne, hbs, hbv]
  have := hM.r0; have := hM.r1; have := hM.lu; have := hM.lv; have := hM.lq; have := hM.lr
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩, fun j hj => ?_⟩
  rotate_left 6
  · have hm' := hmask k hk; simp only [rMask, vr] at hm'
    vread [hk, hm', q_movq, EOp.exec_gpr]
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      vframe [X, rUnb6, rUnb, rD, rA, rMD, rMA, VReg.hi.injEq, VReg.lo.injEq, reduceCtorEq]
  all_goals vread [hk, q_movq, EOp.exec_gpr, h9, h10, h11, h12]
  all_goals rcases cases4 hk with rfl | rfl | rfl | rfl <;>
    simp only [sel4, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte, dl, al, BitVec.or_zero,
      BitVec.zero_or, Nat.reduceEqDiff, BitVec.add_zero, ← BitVec.ofInt_add, show min 63 64 = 63 from rfl,
      show min 1 64 = 1 from rfl]
  rotate_left 8
  all_goals try (rw [sar1 (by omega) (by omega), show (2#64) ^ 51 = BitVec.ofInt 64 (2 ^ 51) by decide,
    ← ofInt_sub64]; try (congr 1; omega))
  all_goals try (rw [odd51]; try (congr 1; omega))
  all_goals (congr 1; omega)

/-- `negs`: `r9`–`r12` negated. -/
theorem negs_ok (s : State) :
    WP isa (.block negs) s fun t => t.gpr .r9 = -s.gpr .r9 ∧ t.gpr .r10 = -s.gpr .r10 ∧
      t.gpr .r11 = -s.gpr .r11 ∧ t.gpr .r12 = -s.gpr .r12 ∧ Keeps [.r9, .r10, .r11, .r12] s t ∧
      ∀ x, t.vy x = s.vy x := by
  irun [negs, execNeg]
  refine ⟨by simp, by simp, by simp, by simp, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, fun x => by cases x <;> rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h9, h10, h11, h12⟩ := hr
  rw [RegUpd.gpr_setReg_of_ne (h := h12), RegUpd.gpr_arithFlags, RegUpd.gpr_setReg_of_ne (h := h11),
    RegUpd.gpr_arithFlags, RegUpd.gpr_setReg_of_ne (h := h10), RegUpd.gpr_arithFlags,
    RegUpd.gpr_setReg_of_ne (h := h9), RegUpd.gpr_arithFlags]

end VG.Proof.Weierstrass.X86_64.IV
