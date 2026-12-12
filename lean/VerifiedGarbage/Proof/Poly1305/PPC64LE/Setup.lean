module

public import VerifiedGarbage.Impl.Poly1305.PPC64LE
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Poly1305.Radix26
public import VerifiedGarbage.Spec.Poly1305
public import VerifiedGarbage.TCB.PPC64LE.Isa
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Poly1305.Spec
import all Init.Data.Nat.Bitwise.Basic


/-!
# Poly1305 on PPC64LE: the steps of the code

Each lemma runs a few instructions symbolically and states their effect on the
numbers in the registers, unconditionally (modulo `2⁶⁴` where the code wraps),
as AArch64's do (`Proof/Poly1305/AArch64/Blocks.lean`); the arithmetic is
`Proof/Poly1305/Radix26.lean`'s.
-/

@[expose] public section

namespace VG.Proof.Poly1305.PPC64LE

open VG VG.PPC64LE VG.Impl.Poly1305.PPC64LE
open VG.Proof.Poly1305.Radix26

/-- Two states agree except on the registers `rs`, in memory and regions. -/
def Keeps (rs : List Reg) (s s' : State) : Prop :=
  (∀ r, r ∉ rs → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr

theorem Keeps.gpr' {rs : List Reg} {s s' : State} (h : Keeps rs s s') {r : Reg}
    (hr : r ∉ rs := by decide) : s'.gpr r = s.gpr r := h.1 r hr

theorem Keeps.trans {rs rs' : List Reg} {s₁ s₂ s₃ : State} (h₁ : Keeps rs s₁ s₂)
    (h₂ : Keeps rs' s₂ s₃) : Keeps (rs ++ rs') s₁ s₃ :=
  ⟨fun r hr => by
    rw [List.mem_append, not_or] at hr
    rw [h₂.1 r hr.2, h₁.1 r hr.1],
   h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem Keeps.mono {rs rs' : List Reg} {s s' : State} (h : Keeps rs s s')
    (hs : ∀ r ∈ rs, r ∈ rs' := by decide) : Keeps rs' s s' :=
  ⟨fun r hr => h.1 r fun h' => hr (hs r h'), h.2⟩

theorem not_mem2 {a b c : Reg} (h₁ : a ≠ b) (h₂ : a ≠ c) : a ∉ [b, c] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h₁, h₂⟩

theorem Keeps.refl (rs : List Reg) (s : State) : Keeps rs s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

/-- The value of a register, as a number. -/
abbrev v (s : State) (r : Reg) : Nat := (s.gpr r).toNat

theorem write_gpr (s : State) (d : Reg) (x : BitVec 64) (r : Reg) :
    (s.write d x).gpr r = if r = d then x else s.gpr r := rfl

/-! ## Numbers -/

/-- The mask `2²⁶ - 1`. -/
abbrev M26 : BitVec 64 := 0x3ffffff

theorem and_mask (a : BitVec 64) : (a &&& M26).toNat = a.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and, show M26.toNat = 2 ^ 26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem lsr_toNat (a : BitVec 64) (n : Nat) : (a >>> n).toNat = a.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lsl_toNat (a : BitVec 64) (n : Nat) : (a <<< n).toNat = a.toNat * 2 ^ n % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem add_toNat (a b : BitVec 64) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 :=
  BitVec.toNat_add a b

theorem mul_toNat (a b : BitVec 64) : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 :=
  BitVec.toNat_mul a b

theorem sub_toNat (a b : BitVec 64) : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 :=
  BitVec.toNat_sub a b

theorem ofNat_toNat5 : (BitVec.ofNat 64 5).toNat = 5 := rfl
theorem ofNat_toNat1 : (BitVec.ofNat 64 1).toNat = 1 := rfl

/-- `lis` of `0x3ff` then `ori` of `0xffff`: `2²⁶ - 1`. -/
theorem mask_val :
    ((0x3ff#16 ++ (0 : BitVec 16)).signExtend 64 ||| (0xffff#16).setWidth 64) = M26 := by
  decide

set_option simprocs false in
/-- `2²⁶ - 1` into `r20`. -/
theorem mask_ok (s : State) :
    WP isa (.block mask) s fun s' => s'.gpr .r20 = M26 ∧ Keeps [.r20] s s' := by
  apply WP.of_runBlock
  simp only [mask, runBlock_cons, runStep_some, runBlock_nil, exec_lis, exec_ori, write_gpr,
    Option.some.injEq, exists_eq_left', ite_true]
  refine ⟨mask_val, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [write_gpr, hr, ite_false]

set_option simprocs false in
/-- The limbs of `lo + 2⁶⁴ hi` (in `r18, r19`) into `r12, r14, …, r17`. -/
theorem split_ok (s : State) (hm : s.gpr .r20 = M26) :
    WP isa (.block split) s fun s' =>
      v s' .r12 = lim (v s .r18 + 2 ^ 64 * v s .r19) 0 ∧
      v s' .r14 = lim (v s .r18 + 2 ^ 64 * v s .r19) 1 ∧
      v s' .r15 = lim (v s .r18 + 2 ^ 64 * v s .r19) 2 ∧
      v s' .r16 = lim (v s .r18 + 2 ^ 64 * v s .r19) 3 ∧
      v s' .r17 = lim (v s .r18 + 2 ^ 64 * v s .r19) 4 ∧
      Keeps [.r12, .r14, .r15, .r16, .r17, .r0] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [split, runBlock_cons, runStep_some, runBlock_nil,
    exec_logic, exec_lsr_d (show 26 < 64 by decide), exec_lsr_d (show 52 < 64 by decide),
    exec_lsr_d (show 14 < 64 by decide), exec_lsr_d (show 40 < 64 by decide),
    exec_lsl (show 12 < 64 by decide), exec_add, v, write_gpr, ite_true, ite_false,
    Option.some.injEq, exists_eq_left']
  obtain ⟨a0, a1, a2, a3, a4⟩ := split_arith (v s .r18) (v s .r19) (s.gpr .r18).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [hm, and_mask, ← a0]
  · rw [hm, and_mask, lsr_toNat, ← a1]
  · rw [hm, and_mask, add_toNat, lsr_toNat, lsl_toNat, ← a2]
  · rw [hm, and_mask, lsr_toNat, ← a3]
  · rw [lsr_toNat, ← a4]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.2.2.2.2.1, hr.2.2.2.1, hr.2.2.1, hr.2.2.2.2.2, hr.2.1, hr.1, ite_false]

/-! ## Sums of products -/

/-- The 32-bit word at `[r3 + off]`, as a number. -/
abbrev word (s : State) (off : Nat) : Nat := (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 off) 32).toNat

theorem lwz_toNat (m : Mem) (a : Addr) : ((m.readW a 32).setWidth 64).toNat = (m.readW a 32).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (m.readW a 32).isLt (by decide))]

set_option simprocs false in
/-- `d = h · c`, the coefficient `c` loaded into `r18`. -/
theorem mul1_ok (s : State) {d h : Reg} {off : Nat} (hh : h ≠ Reg.r18)
    (ho : off < 2 ^ 15) (hin : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 off) 4) :
    WP isa (.block [.load .w .r18 .r3 off, .mul d h .r18]) s fun s' =>
      v s' d = v s h * word s off % 2 ^ 64 ∧ Keeps [.r18, d] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec_load_w (by decide) ho hin, exec_mul, v,
    word, write_gpr, ite_true, Option.some.injEq, exists_eq_left', hh, ite_false]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [mul_toNat, lwz_toNat]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.1, hr.2, ite_false]

set_option simprocs false in
/-- `d += h · c`, the coefficient `c` loaded into `r18`, the product computed there. -/
theorem mac_ok (s : State) {d h : Reg} {off : Nat} (hh : h ≠ Reg.r18)
    (hd' : d ≠ Reg.r18) (ho : off < 2 ^ 15)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 off) 4) :
    WP isa (.block (mac d h off)) s fun s' =>
      v s' d = (v s d + v s h * word s off) % 2 ^ 64 ∧ Keeps [.r18, d] s s' := by
  apply WP.of_runBlock
  simp only [mac, runBlock_cons, runStep_some, runBlock_nil, exec_load_w (by decide) ho hin, exec_mul,
    exec_add, v, word, write_gpr, ite_true, Option.some.injEq, exists_eq_left', hh, hd', ite_false]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [add_toNat, mul_toNat, lwz_toNat, Nat.mul_comm (s.gpr h).toNat, Nat.add_mod_mod]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.1, hr.2, ite_false]

/-- A chain of `mac`s. -/
theorem macs_ok {d : Reg} (L : List (Reg × Nat)) (s : State) (hd : Reg.r18 ≠ d) (hd0 : Reg.r3 ≠ d)
    (hL : ∀ p ∈ L, p.1 ≠ Reg.r18 ∧ p.1 ≠ d ∧ p.2 < 2 ^ 15 ∧
      InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 p.2) 4) :
    WP isa (.block (L.flatMap fun p => mac d p.1 p.2)) s fun s' =>
      v s' d = (v s d + (L.map fun p => v s p.1 * word s p.2).sum) % 2 ^ 64 ∧ Keeps [.r18, d] s s' := by
  induction L generalizing s with
  | nil =>
    refine WP.block_nil ⟨?_, Keeps.refl _ _⟩
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (s.gpr d).isLt).symm
  | cons p L ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hL p List.mem_cons_self
    rw [List.flatMap_cons]
    refine WP.block_append (WP.mono (mac_ok s h1 (Ne.symm hd) h3 h4) fun s₁ ⟨e₁, k₁⟩ => ?_)
    have x0₁ : s₁.gpr .r3 = s.gpr .r3 := k₁.1 _ (not_mem2 (by decide) hd0)
    have hL' : ∀ q ∈ L, q.1 ≠ Reg.r18 ∧ q.1 ≠ d ∧ q.2 < 2 ^ 15 ∧
        InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .r3 + BitVec.ofNat 64 q.2) 4 := by
      intro q hq
      obtain ⟨g1, g2, g3, g4⟩ := hL q (List.mem_cons_of_mem _ hq)
      exact ⟨g1, g2, g3, by rw [k₁.2.2.1, k₁.2.2.2, x0₁]; exact g4⟩
    refine WP.mono (ih s₁ hL') fun s₂ ⟨e₂, k₂⟩ => ⟨?_, (k₁.trans k₂).mono (by simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, true_or, or_true, imp_self, implies_true, and_self])⟩
    have hw : (L.map fun q => v s₁ q.1 * word s₁ q.2) = (L.map fun q => v s q.1 * word s q.2) := by
      refine List.map_congr_left fun q hq => ?_
      obtain ⟨g1, g2, -, -⟩ := hL q (List.mem_cons_of_mem _ hq)
      simp only [v, word, x0₁, k₁.2.1, k₁.1 q.1 (not_mem2 g1 g2)]
    rw [e₂, hw, e₁, List.map_cons, List.sum_cons]
    omega_using []

theorem dsum_facts : ∀ k < 5, Reg.r18 ≠ D.getD k .r12 ∧ Reg.r3 ≠ D.getD k .r12 ∧
    coef k 0 < 2 ^ 15 ∧ 72 ≤ coef k 0 ∧ coef k 0 + 4 ≤ 108 ∧
    ∀ i < 4, H.getD (i + 1) .r7 ≠ Reg.r18 ∧ H.getD (i + 1) .r7 ≠ D.getD k .r12 ∧
      coef k (i + 1) < 2 ^ 15 ∧ 72 ≤ coef k (i + 1) ∧ coef k (i + 1) + 4 ≤ 108 := by
  decide

/-- `dk = Σ hi · coef k i`. -/
theorem dsum_ok (s : State) {k : Nat} (hk : k < 5)
    (hc : ∀ off, 72 ≤ off → off + 4 ≤ 108 → InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 off) 4) :
    WP isa (.block (dsum k)) s fun s' =>
      v s' (D.getD k .r12) = (v s .r7 * word s (coef k 0) +
        ((List.range 4).map fun i => v s (H.getD (i + 1) .r7) * word s (coef k (i + 1))).sum) % 2 ^ 64 ∧
      Keeps [.r18, D.getD k .r12] s s' := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := dsum_facts k hk
  rw [dsum, show ((List.range 4).flatMap fun i => mac (D.getD k .r12) (H.getD (i + 1) .r7) (coef k (i + 1))) =
      (((List.range 4).map fun i => (H.getD (i + 1) .r7, coef k (i + 1))).flatMap fun p =>
        mac (D.getD k .r12) p.1 p.2) by rw [List.flatMap_map]]
  refine WP.block_append (WP.mono (mul1_ok s (by decide) f3 (hc _ f4 f5)) fun s₁ ⟨e₁, k₁⟩ => ?_)
  have x0₁ : s₁.gpr .r3 = s.gpr .r3 := k₁.1 _ (not_mem2 (by decide) f2)
  have hL : ∀ p ∈ ((List.range 4).map fun i => (H.getD (i + 1) .r7, coef k (i + 1))),
      p.1 ≠ Reg.r18 ∧ p.1 ≠ D.getD k .r12 ∧ p.2 < 2 ^ 15 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .r3 + BitVec.ofNat 64 p.2) 4 := by
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨g1, g2, g3, g4, g5⟩ := f6 i hi
    exact ⟨g1, g2, g3, by rw [k₁.2.2.1, k₁.2.2.2, x0₁]; exact hc _ g4 g5⟩
  refine WP.mono (macs_ok _ s₁ f1 f2 hL) fun s₂ ⟨e₂, k₂⟩ => ⟨?_, (k₁.trans k₂).mono (by simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, true_or, or_true, imp_self, implies_true, and_self])⟩
  have hw : (((List.range 4).map fun i => (H.getD (i + 1) .r7, coef k (i + 1))).map fun p =>
      v s₁ p.1 * word s₁ p.2) = ((List.range 4).map fun i => v s (H.getD (i + 1) .r7) * word s (coef k (i + 1))) := by
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨g1, g2, -⟩ := f6 i (List.mem_range.mp hi)
    simp only [Function.comp_apply, v, word, x0₁, k₁.2.1, k₁.1 _ (not_mem2 g1 g2)]
  rw [e₂, hw, e₁, Nat.mod_add_mod]

/-! ## Carries, reduction and packing -/

set_option simprocs false in
/-- The carries of `absorb`, from `d0, …, d4` (in `r12`–`r17`) to the new limbs (in `r7`–`r11`). -/
theorem carry_ok (s : State) (hm : s.gpr .r20 = M26) :
    WP isa (.block carry) s fun s' =>
      (v s .r12 < 2 ^ 60 → v s .r14 < 2 ^ 60 → v s .r15 < 2 ^ 60 → v s .r16 < 2 ^ 60 →
        v s .r17 < 2 ^ 60 →
        val5 (v s' .r7) (v s' .r8) (v s' .r9) (v s' .r10) (v s' .r11) % Spec.Poly1305.P =
          val5 (v s .r12) (v s .r14) (v s .r15) (v s .r16) (v s .r17) % Spec.Poly1305.P ∧
        v s' .r7 < 2 ^ 26 ∧ v s' .r8 < 2 ^ 27 ∧ v s' .r9 < 2 ^ 26 ∧ v s' .r10 < 2 ^ 26 ∧
        v s' .r11 < 2 ^ 26) ∧
      Keeps [.r7, .r8, .r9, .r10, .r11, .r14, .r15, .r16, .r17, .r18, .r19] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [carry, carryStep, List.cons_append, List.nil_append,
    runBlock_cons, runStep_some, runBlock_nil, exec_logic,
    exec_lsr_d (show 26 < 64 by decide), exec_lsl (show 2 < 64 by decide), exec_add, v,
    write_gpr, ite_true, ite_false, Option.some.injEq,
    exists_eq_left']
  refine ⟨fun b0 b1 b2 b3 b4 => ?_, fun r hr => ?_, rfl, rfl,
    rfl⟩
  · simp only [hm, and_mask, lsr_toNat, add_toNat, lsl_toNat]
    obtain ⟨e, c0, c1, c2, c3, c4⟩ := carry_arith b0 b1 b2 b3 b4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨?_, c0, c1, c2, c3, c4⟩
    rw [← e, Nat.add_mul_mod_self_left]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr.2.1, hr.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2, hr.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.1, ite_false, write_gpr]

set_option simprocs false in
/-- The two words at `[n + off]` into `r18, r19`. -/
theorem load2_ok (s : State) {n : Reg} {off : Nat} (hn : n ≠ Reg.r18) (hn0 : n ≠ Reg.r0)
    (ho : off < 2 ^ 15 ∧ off % 4 = 0) (ho' : off + 8 < 2 ^ 15 ∧ (off + 8) % 4 = 0)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 8)
    (h8 : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 (off + 8)) 8) :
    WP isa (.block (load2 n off)) s fun s' =>
      s'.gpr .r18 = s.mem.readW (s.gpr n + BitVec.ofNat 64 off) 64 ∧
      s'.gpr .r19 = s.mem.readW (s.gpr n + BitVec.ofNat 64 (off + 8)) 64 ∧ Keeps [.r18, .r19] s s' := by
  apply WP.of_runBlock
  simp only [load2, runBlock_cons, runStep_some, exec_load_d hn0 ho h0]
  rw [exec_load_d hn0 ho' (by simp only [write_gpr, hn, ite_false]; exact h8)]
  simp (config := {decide := true}) only [runStep_some, runBlock_nil, write_gpr, hn, ite_true,
    ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [write_gpr, hr.2, hr.1, ite_false]

set_option simprocs false in
/-- `hi += xi`. -/
theorem addLimbs_ok (s : State) :
    WP isa (.block addLimbs) s fun s' =>
      v s' .r7 = (v s .r7 + v s .r12) % 2 ^ 64 ∧ v s' .r8 = (v s .r8 + v s .r14) % 2 ^ 64 ∧
      v s' .r9 = (v s .r9 + v s .r15) % 2 ^ 64 ∧ v s' .r10 = (v s .r10 + v s .r16) % 2 ^ 64 ∧
      v s' .r11 = (v s .r11 + v s .r17) % 2 ^ 64 ∧ Keeps [.r7, .r8, .r9, .r10, .r11] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [addLimbs, runBlock_cons, runStep_some, runBlock_nil, exec_add,
    v, write_gpr, ite_true, ite_false, Option.some.injEq,
    exists_eq_left']
  refine ⟨add_toNat _ _, add_toNat _ _, add_toNat _ _, add_toNat _ _, add_toNat _ _, fun r hr => ?_,
    rfl, rfl,
    rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.2.2.2.2, hr.2.2.2.1, hr.2.2.1, hr.2.1, hr.1, ite_false, write_gpr]

set_option simprocs false in
/-- `h += 2¹²⁸`. -/
theorem padBit_ok (s : State) :
    WP isa (.block padBit) s fun s' =>
      v s' .r11 = (v s .r11 + 2 ^ 24) % 2 ^ 64 ∧ Keeps [.r11, .r0] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [padBit, runBlock_cons, runStep_some, runBlock_nil,
    exec_lis, exec_add, v, write_gpr, ite_true, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [add_toNat]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.1, hr.2, ite_false]

/-- Normalized limbs of `h mod p`. -/
def Norm (V a0 a1 a2 a3 a4 : Nat) : Prop :=
  val5 a0 a1 a2 a3 a4 = V % Spec.Poly1305.P ∧
    a0 < 2 ^ 26 ∧ a1 < 2 ^ 26 ∧ a2 < 2 ^ 26 ∧ a3 < 2 ^ 26 ∧ a4 < 2 ^ 26

set_option simprocs false in
/-- `normalize` and `plus5`: the mask in `r18` is zero if the limbs of `h mod p` are
`r12`–`r17`, all ones if they are `r7`–`r11`. -/
theorem reduceA_ok (s : State) (hm : s.gpr .r20 = M26) :
    WP isa (.block (normalize ++ plus5)) s fun s' =>
      (v s .r7 < 2 ^ 26 → v s .r8 < 2 ^ 27 → v s .r9 < 2 ^ 26 → v s .r10 < 2 ^ 26 → v s .r11 < 2 ^ 26 →
        (v s' .r18 = 0 ∧
          Norm (val5 (v s .r7) (v s .r8) (v s .r9) (v s .r10) (v s .r11))
            (v s' .r12) (v s' .r14) (v s' .r15) (v s' .r16) (v s' .r17)) ∨
        (v s' .r18 = 2 ^ 64 - 1 ∧
          Norm (val5 (v s .r7) (v s .r8) (v s .r9) (v s .r10) (v s .r11))
            (v s' .r7) (v s' .r8) (v s' .r9) (v s' .r10) (v s' .r11))) ∧
      Keeps [.r8, .r9, .r10, .r11, .r12, .r14, .r15, .r16, .r17, .r18] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [normalize, plus5, carryStep, List.cons_append,
    List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec_logic,
    exec_lsr_d (show 26 < 64 by decide), exec_add, exec_addi (show Reg.r7 ≠ .r0 by decide) (show 5 < 2 ^ 15 by decide),
    exec_subi (show Reg.r18 ≠ .r0 by decide) (show 1 ≤ 2 ^ 15 by decide), v,
    write_gpr, ite_true, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨fun b0 b1 b2 b3 b4 => ?_, fun r hr => ?_, rfl,
    rfl, rfl⟩
  · simp only [hm, and_mask, lsr_toNat, add_toNat, sub_toNat, ofNat_toNat5, ofNat_toNat1]
    rcases reduce_arith b0 b1 b2 b3 b4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl with ⟨hb, e, g⟩ | ⟨hb, e, g⟩
    · left
      rw [hb]
      exact ⟨rfl, e, g⟩
    · right
      rw [hb]
      exact ⟨rfl, e, g⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr.2.2.2.2.2.2.2.2.2, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.1, hr.2.2.1, hr.2.1, hr.1, ite_false, write_gpr]

set_option simprocs false in
/-- Selecting `r12`–`r17` over `r7`–`r11` where the mask `r18` is set. -/
theorem select_ok (s : State) :
    WP isa (.block select) s fun s' =>
      s'.gpr .r7 = s.gpr .r12 ^^^ ((s.gpr .r7 ^^^ s.gpr .r12) &&& s.gpr .r18) ∧
      s'.gpr .r8 = s.gpr .r14 ^^^ ((s.gpr .r8 ^^^ s.gpr .r14) &&& s.gpr .r18) ∧
      s'.gpr .r9 = s.gpr .r15 ^^^ ((s.gpr .r9 ^^^ s.gpr .r15) &&& s.gpr .r18) ∧
      s'.gpr .r10 = s.gpr .r16 ^^^ ((s.gpr .r10 ^^^ s.gpr .r16) &&& s.gpr .r18) ∧
      s'.gpr .r11 = s.gpr .r17 ^^^ ((s.gpr .r11 ^^^ s.gpr .r17) &&& s.gpr .r18) ∧
      Keeps [.r7, .r8, .r9, .r10, .r11, .r19] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [select, selectLimb, List.cons_append, List.nil_append,
    runBlock_cons, runStep_some, runBlock_nil, exec_logic,
    write_gpr, ite_true, ite_false, Option.some.injEq,
    exists_eq_left']
  refine ⟨trivial, trivial, trivial, trivial, trivial, fun r hr => ?_, rfl, rfl,
    rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.2.2.2.2.1, hr.2.2.2.2.2, hr.2.2.2.1, hr.2.2.1, hr.2.1, hr.1, ite_false, write_gpr]

theorem select_zero (h g : BitVec 64) : g ^^^ ((h ^^^ g) &&& 0) = g := by simp only [BitVec.ofNat_eq_ofNat, BitVec.and_zero, BitVec.xor_zero]
theorem select_ones (h g : BitVec 64) : g ^^^ ((h ^^^ g) &&& BitVec.allOnes 64) = h := by
  rw [BitVec.and_allOnes, BitVec.xor_comm h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem eq_zero_of_toNat {a : BitVec 64} (h : a.toNat = 0) : a = 0 := BitVec.eq_of_toNat_eq h
theorem eq_ones_of_toNat {a : BitVec 64} (h : a.toNat = 2 ^ 64 - 1) : a = BitVec.allOnes 64 :=
  BitVec.eq_of_toNat_eq (by rw [h]; rfl)

set_option simprocs false in
/-- The limbs `r7`–`r11` packed into the words `r18, r19, r0`. -/
theorem pack_ok (s : State) :
    WP isa (.block pack) s fun s' =>
      (v s .r7 < 2 ^ 26 → v s .r8 < 2 ^ 26 → v s .r9 < 2 ^ 26 → v s .r10 < 2 ^ 26 →
        v s' .r18 = val5 (v s .r7) (v s .r8) (v s .r9) (v s .r10) (v s .r11) % 2 ^ 64 ∧
        v s' .r19 = val5 (v s .r7) (v s .r8) (v s .r9) (v s .r10) (v s .r11) / 2 ^ 64 % 2 ^ 64 ∧
        v s' .r0 = val5 (v s .r7) (v s .r8) (v s .r9) (v s .r10) (v s .r11) / 2 ^ 128) ∧
      Keeps [.r12, .r18, .r19, .r0] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [pack, runBlock_cons, runStep_some, runBlock_nil,
    exec_lsl (show 26 < 64 by decide), exec_lsl (show 52 < 64 by decide),
    exec_lsl (show 14 < 64 by decide), exec_lsl (show 40 < 64 by decide),
    exec_lsr_d (show 12 < 64 by decide), exec_lsr_d (show 24 < 64 by decide), exec_add, v,
    write_gpr, ite_true, ite_false, Option.some.injEq,
    exists_eq_left']
  refine ⟨fun b0 b1 b2 b3 => ?_, fun r hr => ?_, rfl, rfl,
    rfl⟩
  · simp only [lsr_toNat, add_toNat, lsl_toNat]
    exact pack_arith b0 b1 b2 b3
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr.2.2.2, hr.2.2.1, hr.1, hr.2.1, ite_false, write_gpr]

set_option simprocs false in
/-- `hi += xi`, with the carries propagated up to `h4`. -/
theorem addCarry_ok (s : State) (hm : s.gpr .r20 = M26) :
    WP isa (.block (addLimbs ++ carryStep .r7 .r7 .r8 ++ normalize)) s fun s' =>
      (v s .r7 < 2 ^ 27 → v s .r8 < 2 ^ 27 → v s .r9 < 2 ^ 27 → v s .r10 < 2 ^ 27 → v s .r11 < 2 ^ 27 →
        v s .r12 < 2 ^ 27 → v s .r14 < 2 ^ 27 → v s .r15 < 2 ^ 27 → v s .r16 < 2 ^ 27 →
        v s .r17 < 2 ^ 27 →
        val5 (v s' .r7) (v s' .r8) (v s' .r9) (v s' .r10) (v s' .r11) =
          val5 (v s .r7) (v s .r8) (v s .r9) (v s .r10) (v s .r11) +
            val5 (v s .r12) (v s .r14) (v s .r15) (v s .r16) (v s .r17) ∧
        v s' .r7 < 2 ^ 26 ∧ v s' .r8 < 2 ^ 26 ∧ v s' .r9 < 2 ^ 26 ∧ v s' .r10 < 2 ^ 26 ∧
        v s' .r11 < 2 ^ 29) ∧
      Keeps [.r7, .r8, .r9, .r10, .r11, .r18] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [addLimbs, normalize, carryStep, List.cons_append,
    List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec_logic,
    exec_lsr_d (show 26 < 64 by decide), exec_add, v,
    write_gpr, ite_true, ite_false, Option.some.injEq,
    exists_eq_left']
  refine ⟨fun b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 => ?_, fun r hr => ?_, rfl, rfl,
    rfl⟩
  · simp only [hm, and_mask, lsr_toNat, add_toNat]
    obtain ⟨e, g⟩ := addCarry_arith b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨e, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide), g⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr.2.2.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2, hr.2.2.1, hr.2.1, hr.1, ite_false, write_gpr]

end VG.Proof.Poly1305.PPC64LE

end

/-!
# Poly1305 on PPC64LE: absorbing a block, and the final reduction

As on AArch64 (`Proof/Poly1305/AArch64/Blocks.lean`).
-/

@[expose] public section

namespace VG.Proof.Poly1305.PPC64LE

open VG VG.PPC64LE VG.Impl.Poly1305.PPC64LE
open VG.Proof.Poly1305.Radix26
open VG.Spec.Poly1305 (P)

/-- The coefficient of `hi` in `dk`: `r(k-i)` or `5 r(k+5-i)`, for the limbs of `R`. -/
def cval (R k i : Nat) : Nat := if i ≤ k then lim R (k - i) else 5 * lim R (k + 5 - i)

/-- The coefficients stored in the state at `st`, for the clamped `R`. -/
def Coefs (m : Mem) (st : Addr) (R : Nat) : Prop :=
  ∀ k < 5, ∀ i < 5, (m.readW (st + BitVec.ofNat 64 (coef k i)) 32).toNat = cval R k i

/-- The coefficient words may be read. -/
def CoefIn (s : State) : Prop :=
  ∀ off, 72 ≤ off → off + 4 ≤ 108 → InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 off) 4

/-- `dk`, from the limbs of `h` in `s`. -/
def dform (s : State) (R k : Nat) : Nat :=
  v s .r7 * cval R k 0 + ((List.range 4).map fun i => v s (H.getD (i + 1) .r7) * cval R k (i + 1)).sum

theorem dreg_facts : ∀ k < 5, ∀ j < 5, j ≠ k → D.getD j .r12 ≠ D.getD k .r12 ∧ D.getD j .r12 ≠ .r18 := by
  decide

theorem hreg_facts : ∀ i < 5, H.getD i .r7 ∉ [Reg.r12, .r14, .r15, .r16, .r17, .r18] := by decide +kernel

theorem dreg_mem : ∀ n < 5, D.getD n .r12 ∈ [Reg.r12, .r14, .r15, .r16, .r17, .r18] := by decide +kernel

theorem prods_ok (s : State) (R : Nat) (hco : Coefs s.mem (s.gpr .r3) R) (hc : CoefIn s) :
    ∀ n ≤ 5, WP isa (.block ((List.range n).flatMap dsum)) s fun s' =>
      (∀ k < n, v s' (D.getD k .r12) = dform s R k % 2 ^ 64) ∧
      Keeps [.r12, .r14, .r15, .r16, .r17, .r18] s s' := by
  intro n hn
  induction n with
  | zero => exact WP.block_nil ⟨fun k hk => absurd hk (by omega_using [hk]), Keeps.refl _ _⟩
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hn])) fun s₁ ⟨e₁, k₁⟩ => ?_)
    have x0₁ : s₁.gpr .r3 = s.gpr .r3 := k₁.gpr'
    have hc₁ : CoefIn s₁ := fun off h₁ h₂ => by
      rw [k₁.2.2.1, k₁.2.2.2, x0₁]; exact hc off h₁ h₂
    refine WP.mono (dsum_ok s₁ (by omega_using [hn]) hc₁) fun s₂ ⟨e₂, k₂⟩ => ⟨fun k hk => ?_, ?_⟩
    · have hH : ∀ i < 5, v s₁ (H.getD i .r7) = v s (H.getD i .r7) := fun i hi => by
        simp only [v]
        rw [k₁.1 _ (hreg_facts i hi)]
      have hW : ∀ i < 5, word s₁ (coef n i) = cval R n i := fun i hi => by
        simp only [word, x0₁, k₁.2.1]; exact hco n (by omega_using [hn]) i hi
      by_cases hkn : k = n
      · subst hkn
        have h0 : v s₁ .r7 = v s .r7 := hH 0 (by decide)
        have hs : ((List.range 4).map fun i => v s₁ (H.getD (i + 1) .r7) * word s₁ (coef k (i + 1))) =
            ((List.range 4).map fun i => v s (H.getD (i + 1) .r7) * cval R k (i + 1)) := by
          refine List.map_congr_left fun i hi => ?_
          have hi := List.mem_range.mp hi
          rw [hW (i + 1) (by omega_using [hi]), hH (i + 1) (by omega_using [hi])]
        rw [e₂, hW 0 (by decide), h0, hs, dform]
      · obtain ⟨g1, g2⟩ := dreg_facts n (by omega_using [hn]) k (by omega_using [hn, hk]) hkn
        rw [show v s₂ (D.getD k .r12) = v s₁ (D.getD k .r12) by
          simp only [v]; rw [k₂.1 _ (not_mem2 g2 g1)]]
        exact e₁ k (by omega_using [hk, hkn])
    · refine (k₁.trans k₂).mono fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, or_true]
        · exact dreg_mem n (by omega_using [hn])

section
variable (s : State) (R : Nat)
theorem dform0 : dform s R 0 = v s .r7 * lim R 0 + (v s .r8 * (5 * lim R 4) +
    (v s .r9 * (5 * lim R 3) + (v s .r10 * (5 * lim R 2) + (v s .r11 * (5 * lim R 1) + 0)))) := rfl
theorem dform1 : dform s R 1 = v s .r7 * lim R 1 + (v s .r8 * lim R 0 +
    (v s .r9 * (5 * lim R 4) + (v s .r10 * (5 * lim R 3) + (v s .r11 * (5 * lim R 2) + 0)))) := rfl
theorem dform2 : dform s R 2 = v s .r7 * lim R 2 + (v s .r8 * lim R 1 +
    (v s .r9 * lim R 0 + (v s .r10 * (5 * lim R 4) + (v s .r11 * (5 * lim R 3) + 0)))) := rfl
theorem dform3 : dform s R 3 = v s .r7 * lim R 3 + (v s .r8 * lim R 2 +
    (v s .r9 * lim R 1 + (v s .r10 * lim R 0 + (v s .r11 * (5 * lim R 4) + 0)))) := rfl
theorem dform4 : dform s R 4 = v s .r7 * lim R 4 + (v s .r8 * lim R 3 +
    (v s .r9 * lim R 2 + (v s .r10 * lim R 1 + (v s .r11 * lim R 0 + 0)))) := rfl
end

theorem products_ok (s : State) (R : Nat) (hco : Coefs s.mem (s.gpr .r3) R) (hc : CoefIn s) :
    WP isa (.block products) s fun s' =>
      v s' .r12 = dform s R 0 % 2 ^ 64 ∧ v s' .r14 = dform s R 1 % 2 ^ 64 ∧
      v s' .r15 = dform s R 2 % 2 ^ 64 ∧ v s' .r16 = dform s R 3 % 2 ^ 64 ∧
      v s' .r17 = dform s R 4 % 2 ^ 64 ∧ Keeps [.r12, .r14, .r15, .r16, .r17, .r18] s s' :=
  WP.mono (prods_ok s R hco hc 5 (Nat.le_refl _)) fun _ ⟨e, k⟩ =>
    ⟨e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), k⟩

/-- `h += 2¹²⁸` if `pad`. -/
theorem padOpt_ok (s : State) (pad : Bool) :
    WP isa (.block (if pad then padBit else [])) s fun s' =>
      v s' .r11 = (v s .r11 + 2 ^ 24 * pad.toNat) % 2 ^ 64 ∧ Keeps [.r11, .r0] s s' := by
  cases pad
  · show WP isa (.block []) s _
    refine WP.block_nil ⟨?_, Keeps.refl _ _⟩
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, v]
    exact (Nat.mod_eq_of_lt (s.gpr .r11).isLt).symm
  · show WP isa (.block padBit) s _
    exact WP.mono (padBit_ok s) fun s' ⟨e, k⟩ => ⟨by rw [e]; rfl, k⟩

/-- The limbs of `h` between blocks. -/
def Bounds (s : State) : Prop :=
  v s .r7 < 2 ^ 26 ∧ v s .r8 < 2 ^ 27 ∧ v s .r9 < 2 ^ 26 ∧ v s .r10 < 2 ^ 26 ∧ v s .r11 < 2 ^ 26

/-- `h`, from its limbs. -/
abbrev hv (s : State) : Nat := val5 (v s .r7) (v s .r8) (v s .r9) (v s .r10) (v s .r11)

/-- The registers `absorb` writes. -/
abbrev absorbRegs : List Reg :=
  [.r7, .r8, .r9, .r10, .r11, .r12, .r14, .r15, .r16, .r17, .r18, .r19, .r0]

/-- The 64-bit word at `p + d`, as a number. -/
abbrev w64 (m : Mem) (p : Addr) (d : Nat) : Nat := (m.readW (p + BitVec.ofNat 64 d) 64).toNat

theorem absorb_eq (pad : Bool) : absorb pad = load2 .r4 0 ++ (split ++ (addLimbs ++
    ((if pad then padBit else []) ++ (products ++ carry)))) := by
  simp only [absorb, addBlock, List.append_assoc]

/-- Absorbing the block at `r4`: from `h` within `Bounds`, the new `h` is
congruent to `(h + m + pad · 2¹²⁸) R` modulo `p`, and within `Bounds`. -/
theorem absorb_ok (s : State) (pad : Bool) {R : Nat} (hR : R < 2 ^ 128) (hm : s.gpr .r20 = M26)
    (hco : Coefs s.mem (s.gpr .r3) R) (hc : CoefIn s)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr .r4 + BitVec.ofNat 64 0) 8)
    (h8 : InRegions (s.rd ++ s.wr) (s.gpr .r4 + BitVec.ofNat 64 (0 + 8)) 8) :
    WP isa (.block (absorb pad)) s fun s' =>
      (Bounds s → hv s' % P = ((hv s + (w64 s.mem (s.gpr .r4) 0 + 2 ^ 64 * w64 s.mem (s.gpr .r4) 8 +
        2 ^ 128 * pad.toNat)) * R) % P ∧ Bounds s') ∧ Keeps absorbRegs s s' := by
  rw [absorb_eq]
  refine WP.block_append (WP.mono (load2_ok s (by decide) (by decide) (by decide) (by decide) h0 h8)
    fun s₁ ⟨l1, l2, k₁⟩ => ?_)
  refine WP.block_append (WP.mono (split_ok s₁ (by rw [k₁.gpr']; exact hm))
    fun s₂ ⟨m0, m1, m2, m3, m4, k₂⟩ => ?_)
  refine WP.block_append (WP.mono (addLimbs_ok s₂) fun s₃ ⟨a0, a1, a2, a3, a4, k₃⟩ => ?_)
  refine WP.block_append (WP.mono (padOpt_ok s₃ pad) fun s₄ ⟨p4, k₄⟩ => ?_)
  have k₁₄ := ((k₁.trans k₂).trans k₃).trans k₄
  have x0₄ : s₄.gpr .r3 = s.gpr .r3 := k₁₄.gpr'
  refine WP.block_append (WP.mono (products_ok s₄ R (by rw [k₁₄.2.1, x0₄]; exact hco)
    (fun off h₁ h₂ => by rw [k₁₄.2.2.1, k₁₄.2.2.2, x0₄]; exact hc off h₁ h₂))
    fun s₅ ⟨d0, d1, d2, d3, d4, k₅⟩ => ?_)
  refine WP.mono (carry_ok s₅ (by rw [(k₁₄.trans k₅).gpr']; exact hm)) fun s₆ ⟨hcar, k₆⟩ => ?_
  refine ⟨fun ⟨b0, b1, b2, b3, b4⟩ => ?_, (((k₁₄.trans k₅).trans k₆).mono (by decide))⟩
  -- The block, as a number `N`, and its limbs.
  have hN := val5_lim (v s₁ .r18 + 2 ^ 64 * v s₁ .r19)
  have hNlt : v s₁ .r18 + 2 ^ 64 * v s₁ .r19 < 2 ^ 128 := by
    have := (s₁.gpr .r18).isLt; have := (s₁.gpr .r19).isLt; simp only [v]; omega_arith
  have n0 := lim_lt (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) (j := 0) (by decide)
  have n1 := lim_lt (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) (j := 1) (by decide)
  have n2 := lim_lt (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) (j := 2) (by decide)
  have n3 := lim_lt (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) (j := 3) (by decide)
  have n4 := lim4_lt hNlt
  -- `h + m` in `s₄`.
  have h4₂ : ∀ r ∈ [Reg.r7, .r8, .r9, .r10, .r11], v s₂ r = v s r := fun r hr => by
    simp only [v]; rw [k₂.1 r (by revert hr; decide +revert), k₁.1 r (by revert hr; decide +revert)]
  have hp : pad.toNat ≤ 1 := by cases pad <;> decide
  rw [h4₂ .r7 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false]), m0] at a0; rw [h4₂ .r8 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), m1] at a1
  rw [h4₂ .r9 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), m2] at a2; rw [h4₂ .r10 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), m3] at a3
  rw [h4₂ .r11 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, or_true]), m4] at a4
  have e0 : v s₄ .r7 = v s .r7 + lim (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) 0 := by
    rw [show v s₄ .r7 = v s₃ .r7 by simp only [v]; rw [k₄.gpr'], a0]; omega_using [b0, n0]
  have e1 : v s₄ .r8 = v s .r8 + lim (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) 1 := by
    rw [show v s₄ .r8 = v s₃ .r8 by simp only [v]; rw [k₄.gpr'], a1]; omega_using [b1, n1]
  have e2 : v s₄ .r9 = v s .r9 + lim (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) 2 := by
    rw [show v s₄ .r9 = v s₃ .r9 by simp only [v]; rw [k₄.gpr'], a2]; omega_using [b2, n2]
  have e3 : v s₄ .r10 = v s .r10 + lim (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) 3 := by
    rw [show v s₄ .r10 = v s₃ .r10 by simp only [v]; rw [k₄.gpr'], a3]; omega_using [b3, n3]
  have e4 : v s₄ .r11 = v s .r11 + lim (v s₁ .r18 + 2 ^ 64 * v s₁ .r19) 4 + 2 ^ 24 * pad.toNat := by
    rw [p4, a4]; omega_using [b4, n4, hp]
  -- The sums of products.
  obtain ⟨q0, q1, q2, q3, q4, hq⟩ := dsum_arith (a0 := v s₄ .r7) (a1 := v s₄ .r8) (a2 := v s₄ .r9)
    (a3 := v s₄ .r10) (a4 := v s₄ .r11) (by omega_using [e0, b0, n0]) (by omega_using [e1, b1, n1])
    (by omega_using [e2, b2, n2]) (by omega_using [e3, b3, n3]) (by omega_using [e4, b4, n4, hp]) hR
  rw [dform0] at d0; rw [dform1] at d1; rw [dform2] at d2; rw [dform3] at d3; rw [dform4] at d4
  rw [Nat.mod_eq_of_lt (Nat.lt_trans q0 (by decide))] at d0
  rw [Nat.mod_eq_of_lt (Nat.lt_trans q1 (by decide))] at d1
  rw [Nat.mod_eq_of_lt (Nat.lt_trans q2 (by decide))] at d2
  rw [Nat.mod_eq_of_lt (Nat.lt_trans q3 (by decide))] at d3
  rw [Nat.mod_eq_of_lt (Nat.lt_trans q4 (by decide))] at d4
  obtain ⟨hv₆, c0, c1, c2, c3, c4⟩ := hcar (by rw [d0]; exact q0) (by rw [d1]; exact q1)
    (by rw [d2]; exact q2) (by rw [d3]; exact q3) (by rw [d4]; exact q4)
  refine ⟨?_, c0, c1, c2, c3, c4⟩
  rw [hv, hv₆, d0, d1, d2, d3, d4, hq]
  have hw : w64 s.mem (s.gpr .r4) 0 + 2 ^ 64 * w64 s.mem (s.gpr .r4) 8 =
      v s₁ .r18 + 2 ^ 64 * v s₁ .r19 := by
    simp only [v, w64, l1, l2]
  have ha : val5 (v s₄ .r7) (v s₄ .r8) (v s₄ .r9) (v s₄ .r10) (v s₄ .r11) =
      hv s + (w64 s.mem (s.gpr .r4) 0 + 2 ^ 64 * w64 s.mem (s.gpr .r4) 8 + 2 ^ 128 * pad.toNat) := by
    rw [hw, ← hN]
    simp only [hv, val5, e0, e1, e2, e3, e4]
    omega_using []
  rw [ha]

/-! ## The final reduction -/

/-- `h` reduced fully, into normalized limbs. -/
theorem reduce_ok (s : State) (hm : s.gpr .r20 = M26) :
    WP isa (.block reduce) s fun s' =>
      (Bounds s → Norm (hv s) (v s' .r7) (v s' .r8) (v s' .r9) (v s' .r10) (v s' .r11)) ∧
      Keeps [.r7, .r8, .r9, .r10, .r11, .r12, .r14, .r15, .r16, .r17, .r18, .r19] s s' := by
  rw [reduce]
  refine WP.block_append (WP.mono (reduceA_ok s hm) fun s₁ ⟨h₁, k₁⟩ => ?_)
  refine WP.mono (select_ok s₁) fun s₂ ⟨c4, c5, c6, c7, c8, k₂⟩ => ⟨fun ⟨b0, b1, b2, b3, b4⟩ => ?_,
    (k₁.trans k₂).mono (by decide)⟩
  rcases h₁ b0 b1 b2 b3 b4 with ⟨hz, hn⟩ | ⟨ho, hn⟩
  · have hz := eq_zero_of_toNat hz
    simp only [v, c4, c5, c6, c7, c8, hz, select_zero]
    exact hn
  · have ho := eq_ones_of_toNat ho
    simp only [v, c4, c5, c6, c7, c8, ho, select_ones]
    exact hn

end VG.Proof.Poly1305.PPC64LE

end

/-!
# Poly1305 on PPC64LE: the state, and `setup`

As on AArch64 (`Proof/Poly1305/AArch64/Blocks.lean`).
-/

@[expose] public section

namespace VG.Proof.Poly1305.PPC64LE

open VG VG.PPC64LE VG.Impl.Poly1305.PPC64LE
open VG.Proof.Poly1305.Radix26
open VG.Spec.Poly1305 (P clamp leNum bytesAt accumulate Repr)

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The address `p + d`, as the code computes it. -/
abbrev off (p : Addr) (d : Nat) : Addr := p + BitVec.ofNat 64 d

theorem contains_off {base : Addr} {len d n : Nat} (h : d + n ≤ len) (hd : d < 2 ^ 64) :
    (⟨base, len⟩ : Region).Contains (off base d) n := Offset.contains_base base h hd

theorem sep_off (p : Addr) {d e n k : Nat} (hd : d < 2 ^ 32) (he : e < 2 ^ 32) (hn : n ≤ 16)
    (hk : k ≤ 16) (h : d + n ≤ e ∨ e + k ≤ d) : Mem.Sep (off p d) n (off p e) k := Offset.sep p h (by omega_using [hd, hn]) (by omega_using [he, hk])

theorem readW_writeW_off (m : Mem) (p : Addr) (v : BitVec 64) {d e : Nat} (hd : d < 2 ^ 32)
    (he : e < 2 ^ 32) (h : d + 8 ≤ e ∨ e + 8 ≤ d) :
    (m.writeW (off p e) v).readW (off p d) 64 = m.readW (off p d) 64 :=
  Mem.readW_writeW_sep (sep_off p hd he (by decide) (by decide) h) (by decide)

theorem readW32_writeW32_off (m : Mem) (p : Addr) (v : BitVec 32) {d e : Nat} (hd : d < 2 ^ 32)
    (he : e < 2 ^ 32) (h : d + 4 ≤ e ∨ e + 4 ≤ d) :
    (m.writeW (off p e) v).readW (off p d) 32 = m.readW (off p d) 32 :=
  Mem.readW_writeW_sep (sep_off p hd he (by decide) (by decide) h) (by decide)

/-! ## The regions of the state -/

section
variable (st : Addr)
/-- The accumulator. -/
abbrev hR : Region := ⟨st, 24⟩
/-- The key. -/
abbrev kR : Region := ⟨off st 24, 32⟩
/-- The working space. -/
abbrev wR : Region := ⟨off st 56, 72⟩
/-- The whole state. -/
abbrev sR : Region := ⟨st, 128⟩
end

theorem sub_sR (st : Addr) {d n : Nat} (h : d + n ≤ 128) : Region.Sub ⟨off st d, n⟩ (sR st) :=
  Offset.sub_base st h

theorem kR_disjoint (st : Addr) : ∀ r ∈ [hR st, wR st], (kR st).Disjoint r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact Offset.disjoint_base st (by decide) (by decide)
  · exact Offset.disjoint st (by decide) (by decide) (by decide)

/-- The key is unchanged by writes to the accumulator and the working space. -/
theorem key_frame {st : Addr} {m m' : Mem} (hf : Frame [hR st, wR st] m m') :
    bytesAt m' (off st 24) 32 = bytesAt m (off st 24) 32 := by
  simp only [bytesAt]
  apply List.map_congr_left
  intro i hi
  exact hf.bytes (R := kR st) (kR_disjoint st) (by simp only [Nat.reducePow, Nat.reduceLeDiff]) (List.mem_range.mp hi)

theorem hR_contains (st : Addr) {d : Nat} (h : d + 8 ≤ 24) : (hR st).Contains (off st d) 8 :=
  contains_off h (by omega_using [h])

/-! ## The accumulator and the key as numbers -/

theorem add_ofNat_zero (p : Addr) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p

theorem add_ofNat_add (p : Addr) (d e : Nat) :
    p + BitVec.ofNat 64 d + BitVec.ofNat 64 e = p + BitVec.ofNat 64 (d + e) := Offset.add_add p d e

/-- The accumulator stored in the state. -/
theorem leNum_acc (m : Mem) (st : Addr) :
    leNum (bytesAt m st 24) = w64 m st 0 + 2 ^ 64 * w64 m st 8 + 2 ^ 128 * w64 m st 16 := by
  rw [Poly1305.leNum_bytesAt_24, w64, add_ofNat_zero]
  rfl

/-- The key stored in the state is the 32 bytes at `off st 24`. -/
theorem key_take (m : Mem) (st : Addr) :
    (bytesAt m (off st 24) 32).take 16 = bytesAt m (off st 24) 16 := by
  rw [show 32 = 16 + 16 from rfl, Poly1305.bytesAt_add, List.take_left' (Poly1305.length_bytesAt _ _ _)]

theorem key_drop (m : Mem) (st : Addr) :
    ((bytesAt m (off st 24) 32).drop 16).take 16 = bytesAt m (off st 40) 16 := by
  rw [show 32 = 16 + 16 from rfl, Poly1305.bytesAt_add, List.drop_left' (Poly1305.length_bytesAt _ _ _),
    List.take_of_length_le (by rw [Poly1305.length_bytesAt])]
  congr 1
  simp only [off]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem leNum_key (m : Mem) (p : Addr) :
    leNum (bytesAt m p 16) = w64 m p 0 + 2 ^ 64 * w64 m p 8 := by
  rw [Poly1305.leNum_bytesAt_16, w64, add_ofNat_zero]
  rfl

theorem off_24 (p : Addr) : off p 24 = p + 24 := rfl

theorem off_off (p : Addr) (d e : Nat) : off (off p d) e = off p (d + e) := by
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The clamping masks. -/
abbrev M0 : BitVec 64 := 0x0ffffffc0fffffff
abbrev M1 : BitVec 64 := 0x0ffffffc0ffffffc

/-- The clamped `r` of the key in the state. -/
abbrev Rk (m : Mem) (st : Addr) : Nat :=
  (m.readW (off st 24) 64 &&& M0).toNat + 2 ^ 64 * (m.readW (off st 32) 64 &&& M1).toNat

theorem clamp_key (m : Mem) (st : Addr) :
    clamp (leNum ((bytesAt m (off st 24) 32).take 16)) = Rk m st := by
  rw [key_take, leNum_key, w64, w64, off, add_ofNat_zero, add_ofNat_add, Poly1305.clamp_words]

theorem Rk_lt (m : Mem) (st : Addr) : Rk m st < 2 ^ 128 := by
  have := (m.readW (off st 24) 64 &&& M0).isLt
  have := (m.readW (off st 32) 64 &&& M1).isLt
  simp only [Rk]
  omega_using []

/-! ## The coefficients and the accumulator on entry -/

set_option simprocs false in
/-- `r` clamped. -/
theorem clampR_ok (s : State) :
    WP isa (.block clampR) s fun s' =>
      s'.gpr .r18 = s.gpr .r18 &&& M0 ∧ s'.gpr .r19 = s.gpr .r19 &&& M1 ∧
      Keeps [.r18, .r19, .r0] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [clampR, const64, List.cons_append, List.nil_append,
    runBlock_cons, runStep_some, runBlock_nil, exec_lis, exec_ori, exec_oris, exec_logic,
    exec_lsl (show 32 < 64 by decide), write_gpr, ite_true, ite_false, Option.some.injEq,
    exists_eq_left']
  refine ⟨congrArg (s.gpr .r18 &&& ·) (by decide), congrArg (s.gpr .r19 &&& ·) (by decide),
    fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [write_gpr, hr.1, hr.2.1, hr.2.2, ite_false]

set_option simprocs false in
/-- `sj = 5 rj`. -/
theorem times5_ok (s : State) :
    WP isa (.block times5) s fun s' =>
      v s' .r7 = (v s .r14 * 2 ^ 2 % 2 ^ 64 + v s .r14) % 2 ^ 64 ∧
      v s' .r8 = (v s .r15 * 2 ^ 2 % 2 ^ 64 + v s .r15) % 2 ^ 64 ∧
      v s' .r9 = (v s .r16 * 2 ^ 2 % 2 ^ 64 + v s .r16) % 2 ^ 64 ∧
      v s' .r10 = (v s .r17 * 2 ^ 2 % 2 ^ 64 + v s .r17) % 2 ^ 64 ∧
      Keeps [.r7, .r8, .r9, .r10] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [times5, runBlock_cons, runStep_some, runBlock_nil,
    exec_lsl (show 2 < 64 by decide), exec_add, v, write_gpr, ite_true, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl,
    rfl⟩ <;> try rw [add_toNat, lsl_toNat]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.2.2.2, hr.2.2.1, hr.2.1, hr.1, ite_false, write_gpr]

/-- The memory after the coefficients are stored: `r j` at `rOff j`, `s j` at `sOff j`. -/
def coefMem (m : Mem) (st : Addr) (r s : Nat → BitVec 64) : Mem :=
  ((((((((m.writeW (off st (rOff 0)) ((r 0).setWidth 32)).writeW (off st (rOff 1))
    ((r 1).setWidth 32)).writeW (off st (rOff 2)) ((r 2).setWidth 32)).writeW (off st (rOff 3))
    ((r 3).setWidth 32)).writeW (off st (rOff 4)) ((r 4).setWidth 32)).writeW (off st (sOff 1))
    ((s 1).setWidth 32)).writeW (off st (sOff 2)) ((s 2).setWidth 32)).writeW (off st (sOff 3))
    ((s 3).setWidth 32)).writeW (off st (sOff 4)) ((s 4).setWidth 32)

/-- The registers holding `rj` and `sj` when they are stored. -/
def rv (s : State) (j : Nat) : BitVec 64 := s.gpr (D.getD j .r12)
def sv (s : State) (j : Nat) : BitVec 64 := s.gpr (H.getD (j - 1) .r7)

set_option simprocs false in
theorem storeCoefs_ok (s : State)
    (hw : ∀ d, 72 ≤ d → d + 4 ≤ 108 → InRegions s.wr (s.gpr .r3 + BitVec.ofNat 64 d) 4) :
    WP isa (.block storeCoefs) s fun s' =>
      s'.mem = coefMem s.mem (s.gpr .r3) (rv s) (sv s) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧
        s'.wr = s.wr := by
  obtain o0 := hw (72 + 4 * 0) (by decide) (by decide); have o1 := hw (72 + 4 * 1) (by decide) (by decide)
  obtain o2 := hw (72 + 4 * 2) (by decide) (by decide); have o3 := hw (72 + 4 * 3) (by decide) (by decide)
  obtain o4 := hw (72 + 4 * 4) (by decide) (by decide); have o5 := hw (88 + 4 * 1) (by decide) (by decide)
  obtain o6 := hw (88 + 4 * 2) (by decide) (by decide); have o7 := hw (88 + 4 * 3) (by decide) (by decide)
  obtain o8 := hw (88 + 4 * 4) (by decide) (by decide)
  apply WP.of_runBlock
  simp (config := {decide := true}) only [storeCoefs, rOff, sOff, runBlock_cons, runStep_some,
    runBlock_nil, exec_store_w, o0, o1, o2, o3, o4, o5, o6, o7, o8, Option.some.injEq,
    exists_eq_left']
  trivial

set_option simprocs false in
theorem coefMem_r (m : Mem) (st : Addr) (r s : Nat → BitVec 64) {j : Nat} (hj : j < 5) :
    (coefMem m st r s).readW (off st (rOff j)) 32 = (r j).setWidth 32 := by
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega_using [hj]
  all_goals simp (config := {decide := true}) only [coefMem, rOff, sOff, Mem.readW_writeW_self32,
    readW32_writeW32_off]

set_option simprocs false in
theorem coefMem_s (m : Mem) (st : Addr) (r s : Nat → BitVec 64) {j : Nat} (hj₁ : 1 ≤ j) (hj : j < 5) :
    (coefMem m st r s).readW (off st (sOff j)) 32 = (s j).setWidth 32 := by
  obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega_using [hj₁, hj]
  all_goals simp (config := {decide := true}) only [coefMem, rOff, sOff, Mem.readW_writeW_self32,
    readW32_writeW32_off]

/-- The coefficients' region. -/
abbrev cR (st : Addr) : Region := ⟨off st 72, 36⟩

theorem coefMem_frame (m : Mem) (st : Addr) (r s : Nat → BitVec 64) :
    Frame [cR st] m (coefMem m st r s) := by
  obtain c : ∀ d, 72 ≤ d → d + 4 ≤ 108 → (cR st).Contains (off st d) (32 / 8) := fun d h₁ h₂ => by
    exact Offset.contains st h₁ (by omega_using [h₂]) (by decide)
  simp only [coefMem]
  refine (((((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c (rOff 0) ?_ ?_)).writeW
    (List.mem_singleton_self _) _ (c (rOff 1) ?_ ?_)).writeW (List.mem_singleton_self _) _
    (c (rOff 2) ?_ ?_)).writeW (List.mem_singleton_self _) _ (c (rOff 3) ?_ ?_)).writeW
    (List.mem_singleton_self _) _ (c (rOff 4) ?_ ?_)).writeW (List.mem_singleton_self _) _
    (c (sOff 1) ?_ ?_)).writeW (List.mem_singleton_self _) _ (c (sOff 2) ?_ ?_)).writeW
    (List.mem_singleton_self _) _ (c (sOff 3) ?_ ?_)).writeW (List.mem_singleton_self _) _
    (c (sOff 4) ?_ ?_)
  all_goals decide

/-- The coefficients read back. -/
theorem coefMem_coefs (m : Mem) (st : Addr) (r s : Nat → BitVec 64) (R : Nat)
    (hr : ∀ j < 5, ((r j).setWidth 32).toNat = lim R j)
    (hs : ∀ j, 1 ≤ j → j < 5 → ((s j).setWidth 32).toNat = 5 * lim R j) :
    Coefs (coefMem m st r s) st R := by
  intro k hk i hi
  by_cases h : i ≤ k
  · have e : coef k i = rOff (k - i) := ite_eq_left h
    obtain e' : cval R k i = lim R (k - i) := ite_eq_left h
    rw [e, e', ← hr (k - i) (by omega_using [hk, hi, h])]
    exact congrArg BitVec.toNat (coefMem_r m st r s (by omega_using [hk, hi, h]))
  · have e : coef k i = sOff (k + 5 - i) := ite_eq_right h
    obtain e' : cval R k i = 5 * lim R (k + 5 - i) := ite_eq_right h
    rw [e, e', ← hs (k + 5 - i) (by omega_using [hk, hi]) (by omega_using [h])]
    exact congrArg BitVec.toNat (coefMem_s m st r s (by omega_using [hk, hi]) (by omega_using [h]))

set_option simprocs false in
/-- The limbs of the stored `h` into `r7`–`r11`, from those of its low 128 bits in `r12`–`r17`. -/
theorem moveH_ok (s : State) (h16 : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 16) 8) :
    WP isa (.block moveH) s fun s' =>
      v s' .r7 = v s .r12 ∧ v s' .r8 = v s .r14 ∧ v s' .r9 = v s .r15 ∧ v s' .r10 = v s .r16 ∧
      v s' .r11 = (v s .r17 + w64 s.mem (s.gpr .r3) 16 * 2 ^ 24 % 2 ^ 64) % 2 ^ 64 ∧
      Keeps [.r7, .r8, .r9, .r10, .r11, .r0] s s' := by
  apply WP.of_runBlock
  simp (config := {decide := true}) only [moveH, runBlock_cons, runStep_some, runBlock_nil,
    exec_load_d (show Reg.r3 ≠ .r0 by decide) (show 16 < 2 ^ 15 ∧ 16 % 4 = 0 by decide) h16,
    exec_lsl (show 24 < 64 by decide), exec_addi (show Reg.r12 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide),
    exec_addi (show Reg.r14 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide),
    exec_addi (show Reg.r15 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide),
    exec_addi (show Reg.r16 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide), exec_add, v, write_gpr,
    add_ofNat_zero, ite_true, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, trivial, trivial, ?_, fun r hr => ?_, rfl, rfl,
    rfl⟩
  · rw [add_toNat, lsl_toNat]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr.2.2.2.2.1, hr.2.2.2.1, hr.2.2.1, hr.2.1, hr.1, hr.2.2.2.2.2, ite_false, write_gpr]

/-! ## `setup` -/

/-- The registers `setup` writes. -/
abbrev setupRegs : List Reg :=
  [.r7, .r8, .r9, .r10, .r11, .r12, .r14, .r15, .r16, .r17, .r18, .r19, .r0, .r20]

/-- The state after `setup`, from `s₀`. -/
structure Setup (s₀ s : State) : Prop where
  gpr : ∀ r, r ∉ setupRegs → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mask : s.gpr .r20 = M26
  frame : Frame [cR (s₀.gpr .r3)] s₀.mem s.mem
  coefs : Coefs s.mem (s₀.gpr .r3) (Rk s₀.mem (s₀.gpr .r3))
  acc : leNum (bytesAt s₀.mem (s₀.gpr .r3) 24) < P →
    hv s = leNum (bytesAt s₀.mem (s₀.gpr .r3) 24) ∧ Bounds s

theorem times5_eq {N : Nat} (h : N < 2 ^ 26) : (N * 2 ^ 2 % 2 ^ 64 + N) % 2 ^ 64 = 5 * N := by
  omega_using [h]

theorem lt5_cases {j : Nat} (h : j < 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega_using [h]
theorem lt5_cases' {j : Nat} (h₁ : 1 ≤ j) (h : j < 5) : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega_using [h₁, h]

/-- The limbs of `h = W0 + 2⁶⁴ W1 + 2¹²⁸ W2 < p`, as `loadH` computes them. -/
theorem loadH_arith {W0 W1 W2 : Nat} (h0 : W0 < 2 ^ 64) (h1 : W1 < 2 ^ 64)
    (hP : W0 + 2 ^ 64 * W1 + 2 ^ 128 * W2 < P) :
    val5 (lim (W0 + 2 ^ 64 * W1) 0) (lim (W0 + 2 ^ 64 * W1) 1) (lim (W0 + 2 ^ 64 * W1) 2)
        (lim (W0 + 2 ^ 64 * W1) 3) ((lim (W0 + 2 ^ 64 * W1) 4 + W2 * 2 ^ 24 % 2 ^ 64) % 2 ^ 64) =
      W0 + 2 ^ 64 * W1 + 2 ^ 128 * W2 ∧
    lim (W0 + 2 ^ 64 * W1) 0 < 2 ^ 26 ∧ lim (W0 + 2 ^ 64 * W1) 1 < 2 ^ 27 ∧
    lim (W0 + 2 ^ 64 * W1) 2 < 2 ^ 26 ∧ lim (W0 + 2 ^ 64 * W1) 3 < 2 ^ 26 ∧
    (lim (W0 + 2 ^ 64 * W1) 4 + W2 * 2 ^ 24 % 2 ^ 64) % 2 ^ 64 < 2 ^ 26 := by
  obtain e := val5_lim (W0 + 2 ^ 64 * W1)
  obtain b0 := lim_lt (W0 + 2 ^ 64 * W1) (j := 0) (by decide)
  obtain b1 := lim_lt (W0 + 2 ^ 64 * W1) (j := 1) (by decide)
  obtain b2 := lim_lt (W0 + 2 ^ 64 * W1) (j := 2) (by decide)
  obtain b3 := lim_lt (W0 + 2 ^ 64 * W1) (j := 3) (by decide)
  obtain b4 := lim4_lt (N := W0 + 2 ^ 64 * W1) (by omega_using [h0, h1, e])
  obtain hW2 : W2 ≤ 3 := by simp only [P] at hP; omega_using [hP, e]
  generalize lim (W0 + 2 ^ 64 * W1) 0 = a0, lim (W0 + 2 ^ 64 * W1) 1 = a1,
    lim (W0 + 2 ^ 64 * W1) 2 = a2, lim (W0 + 2 ^ 64 * W1) 3 = a3,
    lim (W0 + 2 ^ 64 * W1) 4 = a4 at *
  simp only [val5] at e ⊢
  omega_using [hW2, e, b0, b1, b2, b3, b4]

theorem lt32 {N : Nat} (h : N < 2 ^ 26) : N < 2 ^ 32 := by omega_using [h]

theorem times5_lt {N : Nat} (h : N < 2 ^ 26) : 5 * N < 2 ^ 32 := by omega_using [h]

/-- A coefficient in a register, stored as a 32-bit word. -/
theorem coef_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : n < 2 ^ 32) :
    (x.setWidth 32).toNat = n := by
  rw [BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt hn]

theorem coefMem_readW_low (m : Mem) (st : Addr) (r s : Nat → BitVec 64) {d : Nat} (hd : d + 8 ≤ 56) :
    (coefMem m st r s).readW (off st d) 64 = m.readW (off st d) 64 := by
  refine (coefMem_frame m st r s).readW (r := ⟨off st d, 8⟩) (Region.contains_self _ _) ?_ (by decide)
  simp only [List.mem_singleton, forall_eq]
  exact Offset.disjoint st (by omega_using [hd]) (by omega_using [hd]) (by decide)

theorem setup_ok (s₀ : State) (hw : sR (s₀.gpr .r3) ∈ s₀.wr) :
    WP isa (.block setup) s₀ (Setup s₀) := by
  obtain i : ∀ d n, d + n ≤ 128 → InRegions (s₀.rd ++ s₀.wr) (off (s₀.gpr .r3) d) n :=
    fun d n h => ⟨_, List.mem_append_right _ hw, contains_off h (by omega_using [h])⟩
  rw [setup, coeffs, loadH]
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (mask_ok s₀) fun s₁ ⟨m₁, k₁⟩ => ?_)
  have x0₁ : s₁.gpr .r3 = s₀.gpr .r3 := k₁.gpr'
  refine WP.block_append (WP.mono (load2_ok s₁ (n := .r3) (off := 24) (by decide) (by decide)
    (by decide) (by decide) (by rw [k₁.2.2.1, k₁.2.2.2, x0₁]; exact i 24 8 (by decide))
    (by rw [k₁.2.2.1, k₁.2.2.2, x0₁]; exact i (24 + 8) 8 (by decide))) fun s₂ ⟨l₁, l₂, k₂⟩ => ?_)
  refine WP.block_append (WP.mono (clampR_ok s₂) fun s₃ ⟨c₁, c₂, k₃⟩ => ?_)
  obtain k₁₃ := (k₁.trans k₂).trans k₃
  refine WP.block_append (WP.mono (split_ok s₃ (by rw [(k₂.trans k₃).gpr']; exact m₁))
    fun s₄ ⟨r0, r1, r2, r3, r4, k₄⟩ => ?_)
  refine WP.block_append (WP.mono (times5_ok s₄) fun s₅ ⟨t1, t2, t3, t4, k₅⟩ => ?_)
  obtain k₁₅ := (k₁₃.trans k₄).trans k₅
  have x0₅ : s₅.gpr .r3 = s₀.gpr .r3 := k₁₅.gpr'
  obtain m₅ : s₅.gpr .r20 = M26 := by rw [(((k₂.trans k₃).trans k₄).trans k₅).gpr']; exact m₁
  refine WP.block_append (WP.mono (storeCoefs_ok s₅ fun d h₁ h₂ => by
    rw [k₁₅.2.2.2, x0₅]; exact ⟨_, hw, contains_off (by omega_using [h₁, h₂]) (by omega_using [h₁, h₂])⟩)
    fun s₆ ⟨mm₆, g₆, rd₆, wr₆⟩ => ?_)
  obtain x0₆ : s₆.gpr .r3 = s₀.gpr .r3 := by rw [g₆, x0₅]
  obtain rd₆' : s₆.rd = s₀.rd := by rw [rd₆, k₁₅.2.2.1]
  obtain wr₆' : s₆.wr = s₀.wr := by rw [wr₆, k₁₅.2.2.2]
  refine WP.block_append (WP.mono (load2_ok s₆ (n := .r3) (off := 0) (by decide) (by decide)
    (by decide) (by decide) (by rw [rd₆', wr₆', x0₆]; exact i 0 8 (by decide))
    (by rw [rd₆', wr₆', x0₆]; exact i (0 + 8) 8 (by decide))) fun s₇ ⟨l₃, l₄, k₇⟩ => ?_)
  refine WP.block_append (WP.mono (split_ok s₇ (by
    rw [k₇.gpr', g₆]; exact m₅))
    fun s₈ ⟨h0, h1, h2, h3, h4, k₈⟩ => ?_)
  obtain k₇₈ := k₇.trans k₈
  refine WP.mono (moveH_ok s₈ (by
    rw [k₇₈.2.2.1, k₇₈.2.2.2, k₇₈.gpr', rd₆', wr₆', x0₆]; exact i 16 8 (by decide)))
    fun s₉ ⟨e0, e1, e2, e3, e4, k₉⟩ => ?_
  obtain k₇₉ := k₇₈.trans k₉
  obtain sub : ∀ r, r ∉ setupRegs → ∀ l : List Reg, (∀ x ∈ l, x ∈ setupRegs) → r ∉ l :=
    fun r hr l hl h => hr (hl r h)
  obtain mem₉ : s₉.mem = coefMem s₀.mem (s₀.gpr .r3) (rv s₅) (sv s₅) := by
    rw [k₇₉.2.1, mm₆, k₁₅.2.1, x0₅]
  obtain R_eq : v s₃ .r18 + 2 ^ 64 * v s₃ .r19 = Rk s₀.mem (s₀.gpr .r3) := by
    simp only [v, c₁, c₂, l₁, l₂, x0₁, k₁.2.1]
  obtain b : ∀ j < 4, lim (Rk s₀.mem (s₀.gpr .r3)) j < 2 ^ 26 := fun j hj => lim_lt _ hj
  obtain b4 := lim4_lt (Rk_lt s₀.mem (s₀.gpr .r3))
  obtain v5 : ∀ r ∈ [Reg.r12, .r14, .r15, .r16, .r17], v s₅ r = v s₄ r := fun r hr => by
    simp only [v]; rw [k₅.1 r (by revert hr; decide +revert)]
  obtain q0 : v s₅ .r12 = lim (Rk s₀.mem (s₀.gpr .r3)) 0 := by rw [v5 .r12 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false]), r0, R_eq]
  obtain q1 : v s₅ .r14 = lim (Rk s₀.mem (s₀.gpr .r3)) 1 := by rw [v5 .r14 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), r1, R_eq]
  obtain q2 : v s₅ .r15 = lim (Rk s₀.mem (s₀.gpr .r3)) 2 := by rw [v5 .r15 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), r2, R_eq]
  obtain q3 : v s₅ .r16 = lim (Rk s₀.mem (s₀.gpr .r3)) 3 := by rw [v5 .r16 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), r3, R_eq]
  obtain q4 : v s₅ .r17 = lim (Rk s₀.mem (s₀.gpr .r3)) 4 := by rw [v5 .r17 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, or_true]), r4, R_eq]
  obtain p1 : v s₅ .r7 = 5 * lim (Rk s₀.mem (s₀.gpr .r3)) 1 := by
    rw [t1, ← v5 .r14 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), q1, times5_eq (b 1 (by decide))]
  obtain p2 : v s₅ .r8 = 5 * lim (Rk s₀.mem (s₀.gpr .r3)) 2 := by
    rw [t2, ← v5 .r15 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), q2, times5_eq (b 2 (by decide))]
  obtain p3 : v s₅ .r9 = 5 * lim (Rk s₀.mem (s₀.gpr .r3)) 3 := by
    rw [t3, ← v5 .r16 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true]), q3, times5_eq (b 3 (by decide))]
  obtain p4 : v s₅ .r10 = 5 * lim (Rk s₀.mem (s₀.gpr .r3)) 4 := by
    rw [t4, ← v5 .r17 (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, or_true]), q4, times5_eq (Nat.lt_trans b4 (by decide))]
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, fun hlt => ?_⟩
  · rw [k₇₉.1 r (sub r hr _ (by decide)), g₆, k₁₅.1 r (sub r hr _ (by decide))]
  · rw [k₇₉.2.2.1, rd₆']
  · rw [k₇₉.2.2.2, wr₆']
  · rw [k₇₉.gpr', g₆]; exact m₅
  · rw [mem₉]; exact coefMem_frame _ _ _ _
  · rw [mem₉]
    refine coefMem_coefs _ _ _ _ _ (fun j hj => ?_) (fun j hj₁ hj => ?_)
    · obtain rfl | rfl | rfl | rfl | rfl := lt5_cases hj
      · exact coef_toNat q0 (lt32 (b 0 (by decide)))
      · exact coef_toNat q1 (lt32 (b 1 (by decide)))
      · exact coef_toNat q2 (lt32 (b 2 (by decide)))
      · exact coef_toNat q3 (lt32 (b 3 (by decide)))
      · exact coef_toNat q4 (lt32 (Nat.lt_trans b4 (by decide)))
    · obtain rfl | rfl | rfl | rfl := lt5_cases' hj₁ hj
      · exact coef_toNat p1 (times5_lt (b 1 (by decide)))
      · exact coef_toNat p2 (times5_lt (b 2 (by decide)))
      · exact coef_toNat p3 (times5_lt (b 3 (by decide)))
      · exact coef_toNat p4 (times5_lt (Nat.lt_trans b4 (by decide)))
  · have hs : ∀ d, d + 8 ≤ 56 → w64 s₈.mem (s₈.gpr .r3) d = w64 s₀.mem (s₀.gpr .r3) d := fun d hd => by
      simp only [w64]
      rw [k₇₈.2.1, k₇₈.gpr', mm₆, k₁₅.2.1, x0₆, x0₅]
      exact congrArg BitVec.toNat (coefMem_readW_low _ _ _ _ hd)
    obtain w0 : v s₇ .r18 = w64 s₀.mem (s₀.gpr .r3) 0 := by
      simp only [v, l₃]; rw [← hs 0 (by decide), k₇₈.2.1, k₇₈.gpr']
    obtain w1 : v s₇ .r19 = w64 s₀.mem (s₀.gpr .r3) 8 := by
      simp only [v, l₄]; rw [← hs 8 (by decide), k₇₈.2.1, k₇₈.gpr']
    rw [leNum_acc] at hlt ⊢
    rw [h4, w0, w1] at e4
    rw [hs 16 (by decide)] at e4
    rw [h0, w0, w1] at e0; rw [h1, w0, w1] at e1; rw [h2, w0, w1] at e2; rw [h3, w0, w1] at e3
    simp only [hv, Bounds, e0, e1, e2, e3, e4]
    exact loadH_arith (BitVec.isLt _) (BitVec.isLt _) hlt

end VG.Proof.Poly1305.PPC64LE
