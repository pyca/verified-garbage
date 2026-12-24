module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBatch
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvBatch

/-!
# The IFMA inversion on x86-64: the end

The last update, the sign of `f` (`-1` against `1`, or `±m` for `x = 0`),
`a`'s words, the seeded `finish`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Divstep

/-- The last update on the numbers: the pending matrix's `-M (f, g)` and a run one update on. -/
theorem updLast_ok {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob base size D m mi x) (B : PInv base size D m mi x c j n N d f g a b s) :
    WP isa (.block (update D)) s fun u => ∃ a' b' : Int,
      XRep u (w4 (-(pend N d f g).f) (-(pend N d f g).g) a' b') ∧
      RunOk m x c (j + 1) (n + N) (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' ∧
      GV.gp u = GV.gp s ∧ u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr := by
  have lay := G.lay
  simp only [oCnt] at lay
  refine WP.mono (update_ok s D (fun i hi => in32 B.scr (by simp only [oMT]; omega))
    (in32 B.scr (by simp only [oMI]; omega))) fun u hu => ?_
  have hm2 : (m : Int) % 2 = 1 := by have := G.m2; omega
  have hm0 : (0 : Int) < m := by have := G.m1; omega
  have hf := B.run.f_odd hm2
  obtain ⟨⟨f0, f1⟩, ⟨g0, g1⟩⟩ := B.run.fg_le hm2 hm0 G.x0 (by have := G.xm; omega)
  obtain ⟨e0, e1⟩ := rows_dvd (d := d) (g := g) hf B.hN
  have m384 := pow_int G.m384
  obtain ⟨xu, n0, n1, ⟨ka, ka0, ka1, hka⟩, ⟨kb, kb0, kb1, hkb⟩⟩ :=
    update_num (w := w4 f g a b) (m := m) (mi := mi) (D := D) B.xr B.bo B.tb (matOk_of d f g B.hN) G.hmi G.hmi64
      G.m384 ⟨le_trans (neg_le_neg m384) f0, le_trans f1 m384⟩
      ⟨le_trans (neg_le_neg m384) g0, le_trans g1 m384⟩ ⟨B.run.a0, B.run.a1⟩ ⟨B.run.b0, B.run.b1⟩
      (by simp only [w4]; rw [e0]; omega) (by simp only [w4]; rw [e1]; omega) hu
  simp only [w4] at n0 n1 hka hkb
  obtain ⟨ef, eg⟩ := fg_next hf B.hN n0 n1
  have R := upd_run hm2 hm0 B.run B.hN n0 n1 ⟨ka, ka0, ka1, hka⟩ ⟨kb, kb0, kb1, hkb⟩
  rw [ef, eg] at R
  refine ⟨wOf u 2, wOf u 3, xu.congr (fun j _ => rfl) fun k hk => ?_, R, hu.gp, hu.mem, hu.rd, hu.wr⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact ef
  · exact eg
  · rfl
  · rfl

theorem zmask (y : BitVec 64) :
    ((0 : BitVec 64) - y ||| y).sshiftRight 63 ^^^ (-1 : BitVec 32).signExtend 64 = if y = 0 then -1 else 0 := by
  have e : (0 : BitVec 64) - y = -y := BitVec.zero_sub y
  rw [e, xor_m1, sar63]
  by_cases h : y = 0
  · subst h; decide
  · have hm : (-y ||| y).msb = true := by
      rw [BitVec.msb_or]
      by_cases hy : y.msb = true
      · simp [hy]
      · have hne : y ≠ BitVec.intMin 64 := fun e => hy (by rw [e]; decide)
        simp only [Bool.not_eq_true] at hy
        simp [show y ≠ 0#64 from h, hne, hy]
    have : (-y ||| y).toInt < 0 := by
      have e := BitVec.msb_eq_toInt (x := -y ||| y)
      rw [hm] at e; simpa using e.symm
    simp only [this, ↓reduceIte, h]
    decide

theorem top_zero {T : BitVec 64} (hT : T.toNat < 2 ^ 52) :
    T - (2 ^ 51 : BitVec 64) + (1 : BitVec 64) = 0 ↔ T.toNat = 2 ^ 51 - 1 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_sub, show (2 ^ 51 : BitVec 64).toNat = 2 ^ 51 from rfl,
      show (1 : BitVec 64).toNat = 1 from rfl, show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, show (2 ^ 51 : BitVec 64).toNat = 2 ^ 51 from rfl,
      show (1 : BitVec 64).toNat = 1 from rfl, show (0 : BitVec 64).toNat = 0 from rfl]
    omega

/-- The sign mask: `-1` if `f`'s top limb is `2^51 - 1` (`-2^364 ≤ f < 0`), else `0`. -/
theorem fmask_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D : Nat} (hD : oBS D + 8 ≤ size)
    (hbs : word s.mem base (oBS D) = 2 ^ 51) (ht : (qword256 (s.vy (X 7)) 0).toNat < 2 ^ 52) :
    WP isa (.block [.evStore (sc (oCW D)) (X 7), .mov .r10 (.mem (sc (oCW D))), .alu .sub .r10 (.mem (sc (oBS D))),
      .alu .add .r10 (.imm 1), .mov .rax (.reg .r10), .neg .rax, .alu .or .rax (.reg .r10), .shift .sar .rax 63,
      .alu .xor .rax (.imm (-1)), .mov .r10 (.reg .rax)]) s fun t =>
      t.gpr .r10 = (if (qword256 (s.vy (X 7)) 0).toNat = 2 ^ 51 - 1 then -1 else 0) ∧
      Outside base (oCW D) 32 s.mem t.mem ∧ (∀ r, r ∉ [Reg.rax, .r10] → t.gpr r = s.gpr r) ∧
      (∀ r, t.vy r = s.vy r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  simp only [oBS] at hD
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (evst_ok hs (X 7) (d := oCW D) (by simp only [oCW]; omega)) fun s₁ e1 => ?_
  have hs₁ : Scr s₁ base size := by subst e1; exact ⟨hs.rdi, hs.wr, nw⟩
  have w0 : word s₁.mem base (oCW D) = qword256 (s.vy (X 7)) 0 := by
    rw [e1]; have := word_w256_in s.mem base (oCW D) (s.vy (X 7)) (k := 0) (by decide)
    rw [Nat.mul_zero, Nat.add_zero] at this; exact this
  have wb : word s₁.mem base (oBS D) = 2 ^ 51 := by
    rw [e1]; simp only []
    rw [word_w256_out _ _ _ (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega)
      (by simp only [oCW]; omega)]; exact hbs
  have hk : WP isa (.block [.mov .r10 (.mem (sc (oCW D))), .alu .sub .r10 (.mem (sc (oBS D))),
      .alu .add .r10 (.imm 1), .mov .rax (.reg .r10), .neg .rax, .alu .or .rax (.reg .r10), .shift .sar .rax 63,
      .alu .xor .rax (.imm (-1)), .mov .r10 (.reg .rax)]) s₁ fun t =>
      t.gpr .r10 = (if word s₁.mem base (oCW D) - word s₁.mem base (oBS D) + 1 = 0 then -1 else 0) ∧
      Keeps [.rax, .r10] s₁ t := by
    irun [load_sc hs₁ (d := oCW D) (by simp only [oCW]; omega), load_sc hs₁ (d := oBS D) (by simp only [oBS]; omega),
      ea_setReg_sc _ _ _ (by decide : Reg.r10 ≠ .rdi), ea_arithFlags_sc, load64_setReg, load64_arithFlags, execNeg]
    refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
    · exact zmask _
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ite_false]
  refine WP.mono (vk_keep _ rfl hk) fun t ⟨⟨r10, k⟩, v⟩ => ?_
  refine ⟨?_, ?_, fun r hr => ?_, fun r => ?_, ?_, ?_⟩
  · rw [r10, w0, wb]
    by_cases h : (qword256 (s.vy (X 7)) 0).toNat = 2 ^ 51 - 1
    · simp only [(top_zero ht).mpr h, h, ↓reduceIte]
    · simp only [show ¬ (_ - (2 ^ 51 : BitVec 64) + 1 = 0) from fun e => h ((top_zero ht).mp e), h, ↓reduceIte]
  · rw [k.2.1, e1]; exact writeW256_outside' _ _ _ (by simp only [oCW]; omega)
  · rw [k.1 r hr, e1]
  · rw [v, e1]; rfl
  · rw [k.2.2.1, e1]
  · rw [k.2.2.2, e1]

end VG.Proof.Weierstrass.X86_64.IV
