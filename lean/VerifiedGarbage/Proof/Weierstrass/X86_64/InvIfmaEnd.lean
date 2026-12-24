module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBatch
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Divstep.Tc
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Pow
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
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvMain

-- separate module: the last update and finish, a long block proof kept apart from the setup's so each rebuilds alone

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

/-- `a`'s words from its limbs `L j` (`L 7` biased by `2^51`). -/
def aW (L : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => L 0 ||| L 1 <<< 52
  | 1 => L 1 >>> 12 ||| L 2 <<< 40
  | 2 => L 2 >>> 24 ||| L 3 <<< 28
  | 3 => L 3 >>> 36 ||| L 4 <<< 16
  | 4 => (L 4 >>> 48 ||| L 5 <<< 4) ||| L 6 <<< 56
  | 5 => L 6 >>> 8 ||| (L 7 - 2 ^ 51) <<< 44
  | _ => (L 7 - 2 ^ 51).sshiftRight 20

theorem aW_congr {L L' : Nat → BitVec 64} (h : ∀ j < 8, L j = L' j) (i : Nat) : aW L i = aW L' i :=
  match i with
  | 0 => by simp only [aW, h 0 (by decide), h 1 (by decide)]
  | 1 => by simp only [aW, h 1 (by decide), h 2 (by decide)]
  | 2 => by simp only [aW, h 2 (by decide), h 3 (by decide)]
  | 3 => by simp only [aW, h 3 (by decide), h 4 (by decide)]
  | 4 => by simp only [aW, h 4 (by decide), h 5 (by decide), h 6 (by decide)]
  | 5 => by simp only [aW, h 6 (by decide), h 7 (by decide)]
  | _ + 6 => by simp only [aW, h 7 (by decide)]

/-- An `aWord` without its store. -/
def aB (P : InvCfg) (i : Nat) : List Instr :=
  let L (j : Nat) : Src := .mem (sc (oXE P.tbl + 32 * j + 16))
  match i with
  | 0 => [.mov .r8 (.mem (sc (oXE P.tbl + 16))), .mov .rax (L 1), .shift .shl .rax 52, .alu .or .r8 (.reg .rax)]
  | 1 => [.mov .r8 (L 1), .shift .shr .r8 12, .mov .rax (L 2), .shift .shl .rax 40, .alu .or .r8 (.reg .rax)]
  | 2 => [.mov .r8 (L 2), .shift .shr .r8 24, .mov .rax (L 3), .shift .shl .rax 28, .alu .or .r8 (.reg .rax)]
  | 3 => [.mov .r8 (L 3), .shift .shr .r8 36, .mov .rax (L 4), .shift .shl .rax 16, .alu .or .r8 (.reg .rax)]
  | 4 => [.mov .r8 (L 4), .shift .shr .r8 48, .mov .rax (L 5), .shift .shl .rax 4, .alu .or .r8 (.reg .rax),
      .mov .rax (L 6), .shift .shl .rax 56, .alu .or .r8 (.reg .rax)]
  | 5 => [.mov .rcx (L 7), .alu .sub .rcx (.reg .r9), .mov .r8 (L 6), .shift .shr .r8 8, .mov .rax (.reg .rcx),
      .shift .shl .rax 44, .alu .or .r8 (.reg .rax)]
  | _ => [.mov .r8 (.reg .rcx), .shift .sar .r8 20]

theorem aWord_eq (P : InvCfg) {i : Nat} (hi : i < 7) : aWord P i = aB P i ++ ([.store (sc (P.sA + 8 * i)) .r8] : List Instr) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

/-- The registers an `aWord` keeps. -/
theorem keeps_close {s t : State} {l : List Reg} (h : ∀ r, r ∉ l → t.gpr r = s.gpr r) (hm : t.mem = s.mem)
    (hr : t.rd = s.rd) (hw : t.wr = s.wr) : Keeps l s t := ⟨h, hm, hr, hw⟩

section
variable (P : InvCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
  (hX : oXE P.tbl + 32 * 7 + 24 ≤ size)
include hs hX

/-- Limb `j` of `a`. -/
abbrev aL (s : State) (base : Addr) (P : InvCfg) (j : Nat) : BitVec 64 := word s.mem base (oXE P.tbl + 32 * j + 16)

theorem aB0_ok : WP isa (.block (aB P 0)) s fun t => t.gpr .r8 = aW (aL s base P) 0 ∧ Keeps [.rax, .r8] s t := by
  simp only [aB]
  irun [load_sc hs (d := oXE P.tbl + 16) (by omega), load_sc hs (d := oXE P.tbl + 32 * 1 + 16) (by omega),
    ea_setReg_sc _ _ _ (by decide : Reg.r8 ≠ .rdi), load64_setReg]
  refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem aBk_ok (k k' a b : Nat) (hk : k < 8) (hk' : k' < 8) (c1 : 1 ≤ a ∧ a ≤ 63) (c2 : 1 ≤ b ∧ b ≤ 63) :
    WP isa (.block [.mov .r8 (.mem (sc (oXE P.tbl + 32 * k + 16))), .shift .shr .r8 a,
      .mov .rax (.mem (sc (oXE P.tbl + 32 * k' + 16))), .shift .shl .rax b,
      .alu .or .r8 (.reg .rax)]) s fun t =>
      t.gpr .r8 = (aL s base P k >>> a ||| aL s base P k' <<< b) ∧ Keeps [.rax, .r8] s t := by
  irun [load_sc hs (d := oXE P.tbl + 32 * k + 16) (by omega), load_sc hs (d := oXE P.tbl + 32 * k' + 16) (by omega),
    ea_setReg_sc _ _ _ (by decide : Reg.r8 ≠ .rdi), ea_setFlags_sc, load64_setReg, load64_setFlags, c1, c2, ↓reduceIte]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem aB4_ok : WP isa (.block (aB P 4)) s fun t => t.gpr .r8 = aW (aL s base P) 4 ∧ Keeps [.rax, .r8] s t := by
  simp only [aB]
  irun [load_sc hs (d := oXE P.tbl + 32 * 4 + 16) (by omega), load_sc hs (d := oXE P.tbl + 32 * 5 + 16) (by omega),
    load_sc hs (d := oXE P.tbl + 32 * 6 + 16) (by omega),
    ea_setReg_sc _ _ _ (by decide : Reg.r8 ≠ .rdi), ea_setReg_sc _ _ _ (by decide : Reg.rax ≠ .rdi), ea_setFlags_sc,
    ea_arithFlags_sc, load64_setReg, load64_setFlags, load64_arithFlags]
  refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem aB5_ok (h9 : s.gpr .r9 = 2 ^ 51) : WP isa (.block (aB P 5)) s fun t =>
    t.gpr .r8 = aW (aL s base P) 5 ∧ t.gpr .rcx = aL s base P 7 - 2 ^ 51 ∧ Keeps [.rax, .rcx, .r8] s t := by
  simp only [aB]
  irun [load_sc hs (d := oXE P.tbl + 32 * 7 + 16) (by omega), load_sc hs (d := oXE P.tbl + 32 * 6 + 16) (by omega),
    ea_setReg_sc _ _ _ (by decide : Reg.rcx ≠ .rdi), ea_setReg_sc _ _ _ (by decide : Reg.r8 ≠ .rdi), ea_arithFlags_sc,
    load64_setReg, load64_arithFlags, h9]
  refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2, ite_false]

omit hs hX in
theorem aB6_ok (hc : s.gpr .rcx = aL s base P 7 - 2 ^ 51) : WP isa (.block (aB P 6)) s fun t =>
    t.gpr .r8 = aW (aL s base P) 6 ∧ Keeps [.r8] s t := by
  simp only [aB]
  irun [hc]
  refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]

end

theorem keeps_wide {s t : State} (h : Keeps [.rax, .r8] s t) : Keeps [.rax, .rcx, .r8] s t :=
  ⟨fun r hr => h.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.1, hr.2.2⟩),
    h.2⟩

theorem aBi_ok (P : InvCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hX : oXE P.tbl + 32 * 7 + 24 ≤ size) {i : Nat} (hi : i < 7) (h9 : s.gpr .r9 = 2 ^ 51)
    (hc : i = 6 → s.gpr .rcx = aL s base P 7 - 2 ^ 51) :
    WP isa (.block (aB P i)) s fun t => t.gpr .r8 = aW (aL s base P) i ∧
      t.gpr .rcx = (if i = 5 then aL s base P 7 - 2 ^ 51 else s.gpr .rcx) ∧ Keeps [.rax, .rcx, .r8] s t := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact WP.mono (aB0_ok P hs hX) fun t ⟨a, k⟩ => ⟨a, k.1 _ (by decide), keeps_wide k⟩
  · exact WP.mono (aBk_ok P hs hX 1 2 12 40 (by decide) (by decide) (by decide) (by decide)) fun t ⟨a, k⟩ => ⟨a, k.1 _ (by decide), keeps_wide k⟩
  · exact WP.mono (aBk_ok P hs hX 2 3 24 28 (by decide) (by decide) (by decide) (by decide)) fun t ⟨a, k⟩ => ⟨a, k.1 _ (by decide), keeps_wide k⟩
  · exact WP.mono (aBk_ok P hs hX 3 4 36 16 (by decide) (by decide) (by decide) (by decide)) fun t ⟨a, k⟩ => ⟨a, k.1 _ (by decide), keeps_wide k⟩
  · exact WP.mono (aB4_ok P hs hX) fun t ⟨a, k⟩ => ⟨a, k.1 _ (by decide), keeps_wide k⟩
  · exact WP.mono (aB5_ok P hs hX h9) fun t ⟨a, c, k⟩ => ⟨a, c, k⟩
  · refine WP.mono (aB6_ok P (hc rfl)) fun t ⟨a, k⟩ => ⟨a, k.1 _ (by decide), fun r hr => k.1 r ?_, k.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
    exact hr.2.2

/-- `a`'s seven words into `sA`. -/
theorem aWords_ok (P : InvCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hX : oXE P.tbl + 32 * 7 + 24 ≤ size) (hA : P.sA + 56 ≤ oXE P.tbl) (h9 : s.gpr .r9 = 2 ^ 51) :
    ∀ k ≤ 7, WP isa (.block ((List.range k).flatMap (aWord P))) s fun t =>
      (∀ i < k, word t.mem base (P.sA + 8 * i) = aW (aL s base P) i) ∧ Outside base P.sA (8 * k) s.mem t.mem ∧
      (6 ≤ k → t.gpr .rcx = aL s base P 7 - 2 ^ 51) ∧
      (∀ r, r ∉ [Reg.rax, .rcx, .r8] → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _, fun h => absurd h (by decide),
      fun _ _ => rfl, rfl, rfl⟩
  | k + 1, hk => by
    have nw := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (aWords_ok P hs hX hA h9 k (by omega)) fun t ⟨w, O, c6, g, rd, wr⟩ => ?_
    have ht : Scr t base size := ⟨by rw [g _ (by decide)]; exact hs.rdi, wr ▸ hs.wr, nw⟩
    have eL : ∀ j < 8, aL t base P j = aL s base P j := fun j hj => O.word (Or.inr (by omega)) (by omega)
    rw [aWord_eq P (by omega : k < 7), WP.block_append_iff]
    refine WP.mono (aBi_ok P ht hX (i := k) (by omega) (by rw [g _ (by decide)]; exact h9)
      (fun h => by rw [c6 (by omega), eL 7 (by decide)])) fun u ⟨r8, rc, ku⟩ => ?_
    have hu : Scr u base size := ht.of_keeps ku (by decide)
    refine WP.mono (storeReg_ok hu .r8 (d := P.sA + 8 * k) (by omega)) fun v ⟨mv, gv, _, kv⟩ =>
      ⟨fun i hi => ?_, ?_, fun h => ?_, fun r hr => ?_, by rw [kv.rd, ku.2.2.1, rd], by rw [kv.wr, ku.2.2.2, wr]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [mv, word_wr_ne (d := P.sA + 8 * i) (e := P.sA + 8 * k) _ _ _ (by omega) (by omega) (by omega), ku.2.1]; exact w i hi
      · rw [mv, word_writeW_self, r8]
        exact aW_congr eL _
    · rw [mv]
      rw [ku.2.1]
      exact (O.mono le_rfl (by omega)).trans ((writeW_outside (d := P.sA + 8 * k) _ _ _ (by omega)).mono (by omega) (by omega))
    · rw [gv, rc]
      by_cases h5 : k = 5
      · simp only [h5, ↓reduceIte, eL 7 (by decide)]
      · simp only [h5, ↓reduceIte]; exact c6 (by omega)
    · rw [gv, ku.1 r hr, g r hr]

theorem or_shl' (z y : BitVec 64) {b : Nat} (hb : b ≤ 64) (hz : z.toNat < 2 ^ b) :
    (z ||| y <<< b).toNat = z.toNat + y.toNat * 2 ^ b % 2 ^ 64 := by
  obtain h : z &&& y <<< b = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases hj' : j < b
    · simp [hj']
    · rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide)
        (by omega)))]
      simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have e : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← Nat.pow_add]; congr 1; omega
  have hm : y.toNat * 2 ^ b % 2 ^ 64 = 2 ^ b * (y.toNat % 2 ^ (64 - b)) := by
    rw [e, Nat.mul_comm y.toNat, Nat.mul_mod_mul_left]
  have := Nat.mod_lt y.toNat (Nat.two_pow_pos (64 - b))
  have : 2 ^ b * (y.toNat % 2 ^ (64 - b)) + 2 ^ b ≤ 2 ^ b * 2 ^ (64 - b) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
  rw [hm, Nat.add_comm, Nat.mod_eq_of_lt (by omega), Nat.add_comm]

theorem shr_lt (x : BitVec 64) (a : Nat) {b : Nat} (hx : x.toNat < 2 ^ (a + b)) : (x >>> a).toNat < 2 ^ b := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    Nat.add_comm]
  exact hx

/-- `a`'s words: its value modulo `2^448`. -/
theorem aW_val (L : Nat → BitVec 64) (hL : ∀ j < 8, (L j).toNat < 2 ^ 52) : ∃ c : Int,
    ((((aW L 0).toNat + 2 ^ 64 * ((aW L 1).toNat + 2 ^ 64 * ((aW L 2).toNat + 2 ^ 64 * ((aW L 3).toNat +
      2 ^ 64 * ((aW L 4).toNat + 2 ^ 64 * ((aW L 5).toNat + 2 ^ 64 * ((aW L 6).toNat + 2 ^ 64 * 0))))))) : Nat) : Int) =
      V8 (fun j => ((L j).toNat : Int)) - 2 ^ 51 * (2 ^ 52) ^ 7 + 2 ^ 448 * c := by
  have h0 := hL 0 (by decide); have h1 := hL 1 (by decide); have h2 := hL 2 (by decide)
  have h3 := hL 3 (by decide); have h4 := hL 4 (by decide); have h5 := hL 5 (by decide)
  have h6 := hL 6 (by decide); have h7 := hL 7 (by decide)
  have e0 : (aW L 0).toNat = (L 0).toNat + (L 1).toNat * 2 ^ 52 % 2 ^ 64 := or_shl' _ _ (by decide) h0
  have e1 : (aW L 1).toNat = (L 1).toNat / 2 ^ 12 + (L 2).toNat * 2 ^ 40 % 2 ^ 64 := by
    rw [aW, or_shl' _ _ (by decide) (shr_lt _ 12 h1), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e2 : (aW L 2).toNat = (L 2).toNat / 2 ^ 24 + (L 3).toNat * 2 ^ 28 % 2 ^ 64 := by
    rw [aW, or_shl' _ _ (by decide) (shr_lt _ 24 h2), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e3 : (aW L 3).toNat = (L 3).toNat / 2 ^ 36 + (L 4).toNat * 2 ^ 16 % 2 ^ 64 := by
    rw [aW, or_shl' _ _ (by decide) (shr_lt _ 36 h3), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have i4 : (L 4 >>> 48 ||| L 5 <<< 4).toNat = (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 % 2 ^ 64 := by
    rw [or_shl' _ _ (by decide) (shr_lt _ 48 h4), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e4 : (aW L 4).toNat = (L 4).toNat / 2 ^ 48 + (L 5).toNat * 2 ^ 4 % 2 ^ 64 + (L 6).toNat * 2 ^ 56 % 2 ^ 64 := by
    rw [aW, or_shl' _ _ (by decide) (by rw [i4]; omega), i4]
  have et : (L 7 - 2 ^ 51 : BitVec 64).toNat = (2 ^ 64 - 2 ^ 51 + (L 7).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; rfl
  have e5 : (aW L 5).toNat = (L 6).toNat / 2 ^ 8 + (2 ^ 64 - 2 ^ 51 + (L 7).toNat) % 2 ^ 64 * 2 ^ 44 % 2 ^ 64 := by
    rw [aW, or_shl' _ _ (by decide) (shr_lt _ 8 h6), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, et]
  have ti : (L 7 - 2 ^ 51 : BitVec 64).toInt = ((L 7).toNat : Int) - 2 ^ 51 := by
    rw [BitVec.toInt_eq_toNat_cond, et]
    split <;> omega
  have e6 : ∃ c : Int, ((aW L 6).toNat : Int) = (((L 7).toNat : Int) - 2 ^ 51) / 2 ^ 20 + 2 ^ 64 * c := by
    have hi : (aW L 6).toInt = (((L 7).toNat : Int) - 2 ^ 51) / 2 ^ 20 := by
      rw [show aW L 6 = (L 7 - 2 ^ 51).sshiftRight 20 from rfl, BitVec.toInt_sshiftRight, ti,
        Int.shiftRight_eq_div_pow]
      norm_cast
    rw [BitVec.toInt_eq_toNat_cond] at hi
    split at hi
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  obtain ⟨c, hc⟩ := e6
  refine ⟨c, ?_⟩
  simp only [V8]
  omega

theorem vzu_ok (s : State) :
    WP isa (.block [.vop .vzeroupper]) s fun t =>
      t.mem = s.mem ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left',
    VOp.exec_mem, VOp.exec_gpr, VOp.exec_rd, VOp.exec_wr]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- The eight limb vectors into `XE`. -/
theorem xeStores_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D : Nat}
    (hD : oXE D + 256 ≤ size) :
    ∀ k ≤ 8, WP isa (.block ((List.range k).map (fun j => .evStore (sc (oXE D + 32 * j)) (X j)))) s fun t =>
      t = { s with mem := t.mem } ∧
      (∀ j < k, ∀ l < 4, word t.mem base (oXE D + 32 * j + 8 * l) = qword256 (s.vy (X j)) l) ∧
      Outside base (oXE D) (32 * k) s.mem t.mem
  | 0, _ => WP.block_nil ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _⟩
  | k + 1, hk => by
    have nw := hs.nowrap
    rw [List.range_succ, List.map_append, List.map_singleton, WP.block_append_iff]
    refine WP.mono (xeStores_ok hs hD k (by omega)) fun t ⟨et, w, O⟩ => ?_
    have ht : Scr t base size := by rw [et]; exact ⟨hs.rdi, hs.wr, nw⟩
    refine WP.mono (evst_ok ht (X k) (d := oXE D + 32 * k) (by omega)) fun u eu => ⟨?_, fun j hj l hl => ?_, ?_⟩
    · rw [eu]; rw [et]
    · have hv : t.vy (X k) = s.vy (X k) := by rw [et, vy_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [eu, word_w256_out _ _ _ (Or.inl (by omega)) (by omega) (by omega)]; exact w j hj l hl
      · rw [eu, word_w256_in _ _ _ _ hl, hv]
    · rw [eu]
      exact (O.mono le_rfl (by omega)).trans ((writeW256_outside' _ _ _ (by omega)).mono (by omega) (by omega))

theorem wordsVal7 (m : Mem) (base : Addr) (d : Nat) : wordsVal m base d 7 =
    (word m base (d + 8 * 0)).toNat + 2 ^ 64 * ((word m base (d + 8 * 1)).toNat + 2 ^ 64 * ((word m base (d + 8 * 2)).toNat +
    2 ^ 64 * ((word m base (d + 8 * 3)).toNat + 2 ^ 64 * ((word m base (d + 8 * 4)).toNat +
    2 ^ 64 * ((word m base (d + 8 * 5)).toNat + 2 ^ 64 * ((word m base (d + 8 * 6)).toNat + 2 ^ 64 * 0)))))) := by
  simp only [wordsVal, show d + 8 * 0 = d by omega, show d + 8 + 8 = d + 8 * 2 by omega,
    show d + 8 * 2 + 8 = d + 8 * 3 by omega, show d + 8 * 3 + 8 = d + 8 * 4 by omega,
    show d + 8 * 4 + 8 = d + 8 * 5 by omega, show d + 8 * 5 + 8 = d + 8 * 6 by omega, show d + 8 = d + 8 * 1 by omega]

/-- After the sign: the limbs into `XE`, `a`'s words into `sA`, the sign into `f`'s top two words. -/
theorem tail_ok (P : InvCfg) (hn : P.M.n = 6) {u : State} {base : Addr} {size : Nat} (hs : Scr u base size)
    (hT : P.tbl + 448 ≤ size) (hL : ∀ j < 8, (qword256 (u.vy (X j)) 2).toNat < 2 ^ 52) :
    WP isa (.block ((List.range 8).map (fun j => .evStore (sc (oXE P.tbl + 32 * j)) (X j)) ++
      (([.vop .vzeroupper, .movImm64 .r9 (2 ^ 51)] : List Instr) ++ ((List.range 7).flatMap (aWord P) ++
      ([.store (sc (P.sF + 8 * P.M.n)) .r10, .store (sc (P.sF + 8 * P.M.n - 8)) .r10] : List Instr))))) u fun t =>
      (∃ c : Int, (wordsVal t.mem base P.sA 7 : Int) = wOf u 2 + 2 ^ 448 * c) ∧
      word t.mem base (P.sF + 48) = u.gpr .r10 ∧ word t.mem base (P.sF + 40) = u.gpr .r10 ∧
      Outside base P.tbl 448 u.mem t.mem ∧ (∀ r, r ∉ [Reg.rax, .rcx, .r8, .r9] → t.gpr r = u.gpr r) ∧
      t.rd = u.rd ∧ t.wr = u.wr := by
  have nw := hs.nowrap
  have eA : P.sA = P.tbl + 112 := by simp only [InvCfg.sA, InvCfg.L, hn]
  have eF : P.sF = P.tbl := rfl
  rw [WP.block_append_iff]
  refine WP.mono (xeStores_ok hs (D := P.tbl) (by simp only [oXE]; omega) 8 le_rfl) fun t₁ ⟨e₁, w₁, O₁⟩ => ?_
  have hs₁ : Scr t₁ base size := by rw [e₁]; exact ⟨hs.rdi, hs.wr, nw⟩
  have g₁ : t₁.gpr = u.gpr := by rw [e₁]
  rw [List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (vzu_ok t₁) fun t₂ ⟨m₂, g₂, r₂, w₂⟩ => ?_
  have hs₂ : Scr t₂ base size := ⟨by rw [g₂]; exact hs₁.rdi, w₂ ▸ hs₁.wr, nw⟩
  rw [WP.block_append_iff]
  have hm : WP isa (.block [.movImm64 .r9 (2 ^ 51)]) t₂ fun t => t.gpr .r9 = 2 ^ 51 ∧ Keeps [.r9] t₂ t := by
    irun
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]
  refine WP.mono hm fun t₃ ⟨r9, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (aWords_ok P hs₃ (by simp only [oXE]; omega) (by simp only [oXE, eA]; omega) r9 7 le_rfl)
    fun t₄ ⟨w₄, O₄, _, g₄, r₄, wr₄⟩ => ?_
  have hs₄ : Scr t₄ base size := ⟨by rw [g₄ _ (by decide)]; exact hs₃.rdi, wr₄ ▸ hs₃.wr, nw⟩
  have hL3 : ∀ j < 8, aL t₃ base P j = qword256 (u.vy (X j)) 2 := fun j hj => by
    simp only [aL]; rw [k₃.2.1, m₂, show oXE P.tbl + 32 * j + 16 = oXE P.tbl + 32 * j + 8 * 2 by omega]
    exact w₁ j hj 2 (by decide)
  have r10 : t₄.gpr .r10 = u.gpr .r10 := by
    rw [g₄ _ (by decide), k₃.1 _ (by decide), g₂, g₁]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₄ .r10 (d := P.sF + 8 * P.M.n) (by simp only [eF, hn]; omega))
    fun t₅ ⟨m₅, g₅, _, kr₅⟩ => ?_
  have hs₅ : Scr t₅ base size := ⟨by rw [g₅]; exact hs₄.rdi, kr₅.wr ▸ hs₄.wr, nw⟩
  refine WP.mono (storeReg_ok hs₅ .r10 (d := P.sF + 8 * P.M.n - 8) (by simp only [eF, hn]; omega))
    fun t ⟨m₆, g₆, _, kr₆⟩ => ⟨?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := aW_val (aL t₃ base P) fun j hj => by rw [hL3 j hj]; exact hL j hj
    refine ⟨c, ?_⟩
    have hw : ∀ i < 7, word t.mem base (P.sA + 8 * i) = aW (aL t₃ base P) i := fun i hi => by
      rw [m₆, word_wr_ne _ _ _ (Or.inr (by simp only [eA, eF, hn]; omega)) (by simp only [eF, hn]; omega)
        (by simp only [eA]; omega), m₅, word_wr_ne _ _ _ (Or.inr (by simp only [eA, eF, hn]; omega))
        (by simp only [eF, hn]; omega) (by simp only [eA]; omega)]
      exact w₄ i hi
    rw [wordsVal7, hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide), hw 4 (by decide),
      hw 5 (by decide), hw 6 (by decide), hc, wOf]
    rw [V8_congr (fun j (hj : j < 8) => show ((aL t₃ base P j).toNat : Int) = ((qword256 (u.vy (X j)) 2).toNat : Int)
      by rw [hL3 j hj])]
  · rw [m₆, word_wr_ne _ _ _ (Or.inr (by simp only [eF, hn]; omega)) (by simp only [eF, hn]; omega) (by omega), m₅,
      show P.sF + 48 = P.sF + 8 * P.M.n by rw [hn], word_writeW_self, r10]
  · rw [m₆, show P.sF + 40 = P.sF + 8 * P.M.n - 8 by rw [hn]; omega, word_writeW_self, g₅, r10]
  · rw [m₆, m₅]
    refine (((O₁.mono (by simp only [oXE]; omega) (by simp only [oXE]; omega)).trans ?_).trans
      (O₄.mono (by simp only [eA]; omega) (by simp only [eA]; omega))).trans
      (((writeW_outside _ _ _ (by omega)).mono (by simp only [eF, hn]; omega) (by simp only [eF, hn]; omega)).trans
      ((writeW_outside _ _ _ (by omega)).mono (by simp only [eF, hn]; omega) (by simp only [eF, hn]; omega)))
    rw [k₃.2.1, m₂]; exact Outside.refl _ _ _ _
  · rw [g₆, g₅, g₄ r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩),
      k₃.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact hr.2.2.2), g₂, g₁]
  · rw [kr₆.rd, kr₅.rd, r₄, k₃.2.2.1, r₂, e₁]
  · rw [kr₆.wr, kr₅.wr, wr₄, k₃.2.2.2, w₂, e₁]

theorem top_iff (F : Nat → Nat) (hF : ∀ j < 8, F j < 2 ^ 52) {v : Int}
    (hv : V8 (fun j => (F j : Int)) - 2 ^ 51 * (2 ^ 52) ^ 7 = v) :
    F 7 = 2 ^ 51 - 1 ↔ (-2 ^ 364 ≤ v ∧ v < 0) := by
  have := hF 0 (by decide); have := hF 1 (by decide); have := hF 2 (by decide); have := hF 3 (by decide)
  have := hF 4 (by decide); have := hF 5 (by decide); have := hF 6 (by decide); have := hF 7 (by decide)
  simp only [V8] at hv
  omega

theorem unch_of_outside {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') : Unch base [(o, n)] m m' :=
  fun x hx => h x (hx _ (List.mem_singleton_self _))

/-- The end: the last update, the sign, `a`'s words, the seeded `finish`. -/
theorem finI_ok (P : InvCfg) (hn : P.M.n = 6) {base : Addr} {size m mi : Nat} {x c : Int} {j n N : Nat}
    {d f g a b : Int} {s : State} (hL : InvLay P size) (G : IGlob base size P.tbl m mi x)
    (B : PInv base size P.tbl m mi x c j n N d f g a b s) (hM : ModOkW P.M size m s.mem base) {sd md : Nat}
    (hS : P.seed = some (sd, md)) :
    WP isa (.block (finishI P)) s fun t => ∃ d' f' g' a' b' : Int,
      RunOk m x c (j + 1) (n + N) d' f' g' a' b' ∧ ∃ A : Nat, (A : Int) = Divstep.norm m a' ∧
      wordsVal t.mem base P.acc P.M.n = (if -2 ^ 364 ≤ f' ∧ f' < 0 then m - A else A) ∧
      KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  have nw := B.scr.nowrap
  have htbl := hL.tbl; unfold invTbl at htbl; rw [hn] at htbl
  have eL : P.L = 7 := by simp only [InvCfg.L, hn]
  have eA : P.sA = P.tbl + 112 := by simp only [InvCfg.sA, eL]
  have eF : P.sF = P.tbl := rfl
  have e448 : ((2 ^ (64 * P.L) : Nat) : Int) = 2 ^ 448 := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [show 64 * P.L = 448 by rw [eL]]
  rw [finishI]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (updLast_ok G B) fun u ⟨a', b', xu, R, gu, mu, ru, wu⟩ => ?_
  have gu' : u.gpr = s.gpr := congrArg GV.GP.gpr gu
  have hu : Scr u base size := ⟨by rw [gu']; exact B.scr.rdi, wu ▸ B.scr.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (fmask_ok hu (D := P.tbl) (by simp only [oBS]; omega) (by rw [mu]; exact B.bs)
    (xu.lt 7 (by decide) 0 (by decide))) fun u₂ ⟨r10, O₂, g₂, v₂, r₂, w₂⟩ => ?_
  have hu₂ : Scr u₂ base size := ⟨by rw [g₂ _ (by decide)]; exact hu.rdi, w₂ ▸ hu.wr, nw⟩
  rw [show ∀ (A B C D F : List Instr), A ++ (B ++ (C ++ (D ++ F))) = (A ++ (B ++ (C ++ D))) ++ F from
    fun _ _ _ _ _ => by simp only [List.append_assoc], WP.block_append_iff]
  have T := tail_ok P hn hu₂ htbl fun j hj => by rw [v₂]; exact xu.lt j hj 2 (by decide)
  refine WP.mono T fun t₃ ⟨⟨ca, hca⟩, w48, w40, O₃, g₃, r₃, wr₃⟩ => ?_
  have hs₃ : Scr t₃ base size := ⟨by rw [g₃ _ (by decide)]; exact hu₂.rdi, wr₃ ▸ hu₂.wr, nw⟩
  have U₃ : Unch base [(P.tbl, invTbl P.M.n)] s.mem t₃.mem := by
    rw [← mu]
    refine fun y hy => ?_
    have hy' := hy _ (List.mem_singleton_self _)
    simp only [invTbl, hn] at hy'
    rw [O₃ y (by omega), O₂ y (by simp only [oCW]; omega)]
  have hM₃ : ModOkW P.M size m t₃.mem base := modOk_out hM U₃ (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; have := hL.mo_tbl; unfold invTbl at this; exact this) nw
  -- `f`'s sign.
  have ha : wOf u₂ 2 = a' := by
    have h := xu.val 2 (by decide); simp only [w4] at h
    simp only [wOf, v₂]; exact h
  have hv0 := xu.val 0 (by decide); simp only [w4] at hv0
  have hti := top_iff (fun j => (qword256 (u.vy (X j)) 0).toNat) (fun j hj => xu.lt j hj 0 (by decide)) hv0
  beta_reduce at hti
  generalize (qword256 (u.vy (X 7)) 0).toNat = T7 at r10 hti
  obtain ⟨W, hW⟩ : ∃ W : Int, (wordsVal t₃.mem base P.sF 7 : Int) = W := ⟨_, rfl⟩
  have hWv := wordsVal7 t₃.mem base P.sF
  have hw : ∀ i < 7, (word t₃.mem base (P.sF + 8 * i)).toNat < 2 ^ 64 := fun i _ => BitVec.isLt _
  have h5 := hw 0 (by decide); have h6 := hw 1 (by decide); have h7 := hw 2 (by decide)
  have h8 := hw 3 (by decide); have h9 := hw 4 (by decide)
  rw [show P.sF + 8 * 5 = P.sF + 40 by omega, show P.sF + 8 * 6 = P.sF + 48 by omega, w48, w40, r10] at hWv
  obtain ⟨σ, hσ⟩ : ∃ σ : Int, (T7 = 2 ^ 51 - 1 → σ = 1 ∧ 2 ^ 448 - 2 ^ 320 ≤ W ∧ W < 2 ^ 448) ∧
      (¬ T7 = 2 ^ 51 - 1 → σ = 0 ∧ 0 ≤ W ∧ W < 2 ^ 320) := by
    by_cases h : T7 = 2 ^ 51 - 1
    · refine ⟨1, fun _ => ⟨rfl, ?_⟩, fun h' => absurd h h'⟩
      simp only [h, ↓reduceIte, show (-1 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl] at hWv
      rw [← hW, hWv]; omega
    · refine ⟨0, fun h' => absurd h' h, fun _ => ⟨rfl, ?_⟩⟩
      simp only [h, ↓reduceIte, show (0 : BitVec 64).toNat = 0 from rfl] at hWv
      rw [← hW, hWv]; omega
  obtain ⟨Mq, hMq⟩ : ∃ Mq : Int, ((2 ^ (64 * P.L) : Nat) : Int) = Mq := ⟨_, rfl⟩
  have hMq4 : Mq = 2 ^ 448 := by rw [← hMq]; exact e448
  have hsg : W - Mq * σ < 0 ↔ T7 = 2 ^ 51 - 1 := by
    subst hMq4
    by_cases h : T7 = 2 ^ 51 - 1
    · have := hσ.1 h; simp only [h, iff_true]; omega
    · have := hσ.2 h; simp only [h, iff_false]; omega
  have hb : -2 ^ 384 < W - Mq * σ ∧ W - Mq * σ < 2 ^ 384 := by
    subst hMq4
    by_cases h : T7 = 2 ^ 51 - 1
    · have := hσ.1 h; omega
    · have := hσ.2 h; omega
  have hmP : ((2 ^ (64 * P.M.n) : Nat) : Int) = 2 ^ 384 := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [show 64 * P.M.n = 384 by rw [hn]]
  have hI : IInv P base ⟨(t₃.gpr .rbx).toInt, W - Mq * σ, (wordsVal t₃.mem base P.sG P.L : Int), a',
      (wordsVal t₃.mem base P.sB P.L : Int)⟩ t₃ := by
    refine ⟨BitVec.ofInt_toInt.symm, ?_, rfl, ?_, rfl⟩
    · show _ % _ = (W - Mq * σ) % _
      rw [hMq, eL, hW, Int.sub_mul_emod_self_left]
    · show _ % _ = a' % _
      rw [hMq, eL, hca, ha, ← hMq4, Int.add_mul_emod_self_left]
  refine WP.mono (finishS_ok hL hs₃ hM₃ hI hS R.a0 R.a1 (by rw [hmP]; exact hb.1) (by rw [hmP]; exact hb.2))
    fun t ⟨A, hA, hacc, K₄, U₄⟩ => ?_
  dsimp only at hacc
  refine ⟨_, _, _, a', _, R, A, hA, ?_, ?_, ?_⟩
  · rw [hacc]
    by_cases h : T7 = 2 ^ 51 - 1
    · simp only [hsg.mpr h, hti.mp h, ↓reduceIte, and_self]
    · simp only [show ¬ (W - Mq * σ < 0) from fun e => h (hsg.mp e),
        show ¬ (-2 ^ 364 ≤ -(pend N d f g).f ∧ -(pend N d f g).f < 0) from fun e => h (hti.mpr e), ↓reduceIte]
  · refine ⟨fun r hr => ?_, by rw [K₄.rd, r₃, r₂, ru], by rw [K₄.wr, wr₃, w₂, wu]⟩
    have hsub : ∀ r' ∈ [Reg.rax, .rcx, .r8, .r9, .r10], r' ∈ powClob P.M.n := by rw [hn]; decide
    have n3 : r ∉ [Reg.rax, .rcx, .r8, .r9] := fun h => hr (hsub r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h <;> simp only [h, true_or, or_true]))
    have n2 : r ∉ [Reg.rax, .r10] := fun h => hr (hsub r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h <;> simp only [h, true_or, or_true]))
    rw [K₄.gpr r hr, g₃ r n3, g₂ r n2, gu']
  · refine (U₃.trans U₄).mono fun w hw => ?_
    simp only [invW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with hw | hw | hw | hw <;> simp only [hw, true_or, or_true]

end VG.Proof.Weierstrass.X86_64.IV
