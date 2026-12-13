module

public import VerifiedGarbage.Proof.Poly1305.AArch64.Blocks
public import VerifiedGarbage.Proof.Poly1305.AArch64.Radix64.Steps
public import VerifiedGarbage.Spec.Poly1305
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Poly1305.Limbs64


/-! ## Poly1305.AArch64.Radix64.Absorb -/

@[expose] public section

namespace VG.Proof.Poly1305.AArch64.Radix64
open VG VG.AArch64 VG.Impl.Poly1305.AArch64.Radix64
open VG.Proof.Poly1305.Limbs64
open VG.Spec.Poly1305 (P)

abbrev absorbRegs : List Reg := [.x4, .x5, .x6, .x9, .x10, .x11, .x12, .x13, .x14, .x15]

/-- `products ++ combine ++ fold ++ addLow`: `x4:x5:x6` (`x6 ≤ 6`) times the key, partially reduced. -/
theorem mul_eq : Impl.Poly1305.AArch64.Radix64.products ++ combine ++ fold ++ addLow =
    mulTo .x9 .x10 .x4 .x7 ++ (mulAdd .x9 .x10 .x5 .x17 ++
    (mulTo .x11 .x12 .x4 .x8 ++ (mulAdd .x11 .x12 .x5 .x7 ++
    (mulAddSmall .x11 .x12 .x6 .x17 ++ (([.mul .x .x13 .x6 .x7] : List Instr) ++
    (combine ++ (fold ++ addLow))))))) := by
  simp only [Impl.Poly1305.AArch64.Radix64.products, List.append_assoc]

theorem mul_ok (s₁ : State) {q : Nat}
    (hr0 : (s₁.gpr .x7).toNat < 2 ^ 60) (hr1 : (s₁.gpr .x8).toNat = 4 * q) (hq : q < 2 ^ 58)
    (hs1 : (s₁.gpr .x17).toNat = 5 * q) :
    WP isa (.block (Impl.Poly1305.AArch64.Radix64.products ++ combine ++ fold ++ addLow)) s₁ fun s' =>
      ((s₁.gpr .x6).toNat ≤ 6 →
        hval s' % P = (hval s₁ * ((s₁.gpr .x7).toNat + 2 ^ 64 * (s₁.gpr .x8).toNat)) % P ∧
        (s'.gpr .x6).toNat ≤ 4) ∧ Keeps absorbRegs s₁ s' := by
  rw [mul_eq]
  refine WP.block_append (WP.mono (mulTo_ok s₁ (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂⟩ => ?_)
  refine WP.block_append (WP.mono (mulAdd_ok s₂ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) fun s₃ ⟨e₃, k₃⟩ => ?_)
  refine WP.block_append (WP.mono (mulTo_ok s₃ (by decide) (by decide) (by decide))
    fun s₄ ⟨e₄, k₄⟩ => ?_)
  refine WP.block_append (WP.mono (mulAdd_ok s₄ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) fun s₅ ⟨e₅, k₅⟩ => ?_)
  refine WP.block_append (WP.mono (mulAddSmall_ok s₅) fun s₆ ⟨e₆, k₆⟩ => ?_)
  refine WP.block_append (WP.mono (mulSmall_ok s₆) fun s₇ ⟨e₇, k₇⟩ => ?_)
  refine WP.block_append (WP.mono (combine_ok s₇) fun s₈ ⟨e₈, k₈⟩ => ?_)
  refine WP.block_append (WP.mono (fold_ok s₈) fun s₉ ⟨f₁, f₂, f₃, f₄, k₉⟩ => ?_)
  refine WP.mono (addLow_ok s₉) fun s₁₀ ⟨e₁₀, k₁₀⟩ => ?_
  refine ⟨fun a2 => ?_, (((((((((k₂.trans k₃).trans k₄).trans k₅).trans k₆).trans k₇).trans
    k₈).trans k₉).trans k₁₀)).mono (by decide)⟩
  have a0 := (s₁.gpr .x4).isLt; have a1 := (s₁.gpr .x5).isLt
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := absorb_bounds a0 a1 a2 hr0 hq
  -- x = h0 r0
  have rbx₂ : s₂.gpr .x5 = s₁.gpr .x5 := k₂.gpr'
  have r10₂ : s₂.gpr .x17 = s₁.gpr .x17 := k₂.gpr'
  -- x += h1 s1
  rw [rbx₂, r10₂, hs1] at e₃
  have e₃ := e₃ (by omega_using [e₂, b1, b2])
  rw [e₂] at e₃
  have k₃' := k₂.trans k₃
  have r11₃ : s₃.gpr .x4 = s₁.gpr .x4 := k₃'.gpr'
  have r9₃ : s₃.gpr .x8 = s₁.gpr .x8 := k₃'.gpr'
  -- y = h0 r1
  rw [r11₃, r9₃, hr1] at e₄
  have k₄' := k₃'.trans k₄
  have rbx₄ : s₄.gpr .x5 = s₁.gpr .x5 := k₄'.gpr'
  have r8₄ : s₄.gpr .x7 = s₁.gpr .x7 := k₄'.gpr'
  -- y += h1 r0
  rw [rbx₄, r8₄] at e₅
  have e₅ := e₅ (by omega_using [e₄, b3, b4])
  rw [e₄] at e₅
  have k₅' := k₄'.trans k₅
  have rbp₅ : s₅.gpr .x6 = s₁.gpr .x6 := k₅'.gpr'
  have r10₅ : s₅.gpr .x17 = s₁.gpr .x17 := k₅'.gpr'
  -- y += h2 s1
  rw [rbp₅, r10₅, hs1] at e₆
  have e₆ := e₆ b5 (by omega_using [e₄, b3, b4, b5, e₅])
  rw [e₅] at e₆
  have k₆' := k₅'.trans k₆
  have rbp₆ : s₆.gpr .x6 = s₁.gpr .x6 := k₆'.gpr'
  have r8₆ : s₆.gpr .x7 = s₁.gpr .x7 := k₆'.gpr'
  -- h2 r0
  rw [rbp₆, r8₆] at e₇
  have e₇ := e₇ (by omega_using [hr0, b6])
  have r14₇ : s₇.gpr .x11 = s₆.gpr .x11 := k₇.gpr'
  have r15₇ : s₇.gpr .x12 = s₆.gpr .x12 := k₇.gpr'
  have r13₇ : s₇.gpr .x10 = s₃.gpr .x10 := ((k₄.trans k₅).trans (k₆.trans k₇)).gpr'
  have r12₇ : s₇.gpr .x9 = s₃.gpr .x9 := ((k₄.trans k₅).trans (k₆.trans k₇)).gpr'
  have x0 := (s₃.gpr .x9).isLt; have x1 := (s₃.gpr .x10).isLt
  have y0 := (s₆.gpr .x11).isLt; have y1 := (s₆.gpr .x12).isLt
  -- the top word
  rw [r14₇, r13₇, r15₇, e₇] at e₈
  have e₈ := e₈ (by omega_using [hr0, e₂, e₄, b1, b2, b3, b4, b5, b6, e₃, e₅, e₆, e₇])
  have u0 := (s₈.gpr .x11).isLt
  have ht : (s₈.gpr .x12).toNat < 2 ^ 63 := by omega_using [hr0, e₂, e₄, b1, b2, b3, b4, b5, b6, e₃, e₅, e₆, e₇, e₈]
  have f₄ := f₄ ht
  have r12₈ : s₈.gpr .x9 = s₃.gpr .x9 := k₈.gpr'.trans r12₇
  rw [r12₈] at f₁
  dsimp only [hval] at e₁₀
  rw [f₁, f₂, f₃, f₄] at e₁₀
  have e₁₀ := e₁₀ (by omega_using [hr0, e₂, e₄, b1, b2, b3, b4, b5, b6, e₃, e₅, e₆, e₇, e₈])
  have w0 := (s₁₀.gpr .x4).isLt; have w1 := (s₁₀.gpr .x5).isLt
  have hu : (s₈.gpr .x11).toNat + 2 ^ 64 * (((s₆.gpr .x11).toNat + (s₃.gpr .x10).toNat) / 2 ^ 64) =
      (s₆.gpr .x11).toNat + (s₃.gpr .x10).toNat := by
    clear e₁₀ f₁ f₂ f₃ f₄ e₃ e₆ e₇
    omega_using [e₈]
  have ht' : (s₈.gpr .x12).toNat = (s₆.gpr .x12).toNat + (s₁.gpr .x6).toNat * (s₁.gpr .x7).toNat +
      ((s₆.gpr .x11).toNat + (s₃.gpr .x10).toNat) / 2 ^ 64 := by
    clear e₁₀ f₁ f₂ f₃ f₄ e₃ e₆ e₇
    omega_using [e₈, hu]
  rw [ht'] at e₁₀
  obtain ⟨m, hb⟩ := absorb_arith (q := q)
    (w0 := (s₁₀.gpr .x4).toNat) (w1 := (s₁₀.gpr .x5).toNat) (w2 := (s₁₀.gpr .x6).toNat) (x0 := (s₃.gpr .x9).toNat) (x1 := (s₃.gpr .x10).toNat)
    (y0 := (s₆.gpr .x11).toNat) (y1 := (s₆.gpr .x12).toNat) (u0 := (s₈.gpr .x11).toNat)
    (c1 := ((s₆.gpr .x11).toNat + (s₃.gpr .x10).toNat) / 2 ^ 64)
    a0 a1 a2 hr0 hq e₃ x0 e₆ hu u0 (by omega_using [e₁₀]) w0 w1
  refine ⟨?_, hb⟩
  rw [hval, m]
  change (hval s₁ * _) % P = _
  rw [hr1]

theorem absorb_ok (s : State) (pad : Bool) {q : Nat}
    (hr0 : (s.gpr .x7).toNat < 2 ^ 60) (hr1 : (s.gpr .x8).toNat = 4 * q) (hq : q < 2 ^ 58)
    (hs1 : (s.gpr .x17).toNat = 5 * q)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 0) 8)
    (h8 : InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 8) 8) :
    WP isa (.block (absorb pad)) s fun s' =>
      ((s.gpr .x6).toNat ≤ 4 →
        hval s' % P = ((hval s + (word s.mem (s.gpr .x1) 0 + 2 ^ 64 * word s.mem (s.gpr .x1) 8 +
          2 ^ 128 * pad.toNat)) * ((s.gpr .x7).toNat + 2 ^ 64 * (s.gpr .x8).toNat)) % P ∧
        (s'.gpr .x6).toNat ≤ 4) ∧ Keeps absorbRegs s s' := by
  rw [show absorb pad = addBlock pad ++ (Impl.Poly1305.AArch64.Radix64.products ++ combine ++ fold ++ addLow) by
    simp only [absorb, List.append_assoc]]
  refine WP.block_append (WP.mono (addBlock_ok s pad h0 h8) fun s₁ ⟨e₁, k₁⟩ => ?_)
  have r8₁ : s₁.gpr .x7 = s.gpr .x7 := k₁.gpr'
  have r9₁ : s₁.gpr .x8 = s.gpr .x8 := k₁.gpr'
  have r10₁ : s₁.gpr .x17 = s.gpr .x17 := k₁.gpr'
  refine WP.mono (mul_ok s₁ (by rw [r8₁]; exact hr0) (by rw [r9₁]; exact hr1) hq (by rw [r10₁]; exact hs1))
    fun s' ⟨hm, k⟩ => ⟨fun hh2 => ?_, (k₁.trans k).mono (by decide)⟩
  have hp1 : pad.toNat ≤ 1 := Bool.toNat_le pad
  have hw0 := (s.mem.readW (s.gpr .x1 + BitVec.ofNat 64 0) 64).isLt
  have hw8 := (s.mem.readW (s.gpr .x1 + BitVec.ofNat 64 8) 64).isLt
  have g0 := (s.gpr .x4).isLt; have g1 := (s.gpr .x5).isLt
  have e₁ := e₁ (by simp only [word, hval]; omega_using [hh2, hp1, hw0, hw8, g0, g1])
  have a0 := (s₁.gpr .x4).isLt; have a1 := (s₁.gpr .x5).isLt
  obtain ⟨hv, hb⟩ := hm (add_arith g0 g1 hh2 hw0 hw8 hp1 e₁ a0 a1)
  refine ⟨?_, hb⟩
  rw [hv, e₁, r8₁, r9₁]

end VG.Proof.Poly1305.AArch64.Radix64

end

@[expose] public section

namespace VG.Proof.Poly1305.AArch64.Radix64

open VG VG.AArch64 VG.Impl.Poly1305.AArch64.Radix64
open VG.Proof.Poly1305.AArch64
open VG.Spec.Poly1305 (P)

def Keys (R : Nat) (s : State) : Prop :=
  ∃ q, (s.gpr .x7).toNat < 2 ^ 60 ∧ (s.gpr .x8).toNat = 4 * q ∧ q < 2 ^ 58 ∧
    (s.gpr .x17).toNat = 5 * q ∧ (s.gpr .x7).toNat + 2 ^ 64 * (s.gpr .x8).toNat = R

def Bounds (s : State) : Prop := (s.gpr .x6).toNat ≤ 4

theorem key0_lt (k : BitVec 64) : (k &&& M0).toNat < 2 ^ 60 := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem key1_lt (k : BitVec 64) : (k &&& M1).toNat < 2 ^ 60 := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem key1_mod (k : BitVec 64) : (k &&& M1).toNat % 4 = 0 := by
  rw [BitVec.toNat_and, show (4 : Nat) = 2 ^ 2 from rfl,
    ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
    show M1.toNat &&& 2 ^ 2 - 1 = 0 by decide, Nat.and_zero]

theorem s1_toNat (k : BitVec 64) :
    (((k &&& M1) >>> 2) + (k &&& M1)).toNat = 5 * ((k &&& M1).toNat / 4) := by
  have h1 := key1_lt k
  have h2 := key1_mod k
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega_using [h1, h2]

set_option simprocs false in
theorem setup_regs (s : State) (hw : sR (s.gpr .x0) ∈ s.rd ++ s.wr) :
    WP isa (.block setup) s fun s' =>
      s'.gpr .x7 = s.mem.readW (off (s.gpr .x0) 24) 64 &&& M0 ∧
      s'.gpr .x8 = s.mem.readW (off (s.gpr .x0) 32) 64 &&& M1 ∧
      (s'.gpr .x17).toNat = 5 * ((s'.gpr .x8).toNat / 4) ∧
      s'.gpr .x4 = s.mem.readW (off (s.gpr .x0) 0) 64 ∧
      s'.gpr .x5 = s.mem.readW (off (s.gpr .x0) 8) 64 ∧
      s'.gpr .x6 = s.mem.readW (off (s.gpr .x0) 16) 64 ∧
      Keeps [.x4, .x5, .x6, .x7, .x8, .x16, .x17] s s' := by
  have i : ∀ d, d + 8 ≤ 128 →
      InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 d) 8 :=
    fun d hd => ⟨_, hw, contains_off hd (by omega_using [hd])⟩
  have i0 := i 0 (by decide)
  have i8 := i 8 (by decide)
  have i16 := i 16 (by decide)
  have i24 := i 24 (by decide)
  have i32 := i 32 (by decide)
  apply WP.of_runBlock
  simp (config := {decide := true}) only [setup, VG.Impl.Poly1305.AArch64.const64,
    List.cons_append, List.nil_append, runBlock_cons, runBlock_nil, isa, runStep_some,
    exec, addr, Size.bytes, State.load, i0, i8, i16, i24, i32, State.read, Size.bits,
    BitVec.setWidth_eq, RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
    ite_true, ite_false, Option.map_some,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [movz_movk64']; rfl
  · rw [movz_movk64']; rfl
  · rw [movz_movk64', s1_toNat]
  · rfl
  · rfl
  · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, ite_false]

theorem setup_ok (s : State) (hw : sR (s.gpr .x0) ∈ s.wr) :
    WP isa (.block setup) s fun s' =>
      Keys (Rk s.mem (s.gpr .x0)) s' ∧
      (A0 s < P → hval s' = A0 s ∧ Bounds s') ∧
      Keeps [.x4, .x5, .x6, .x7, .x8, .x16, .x17] s s' := by
  refine (setup_regs s (List.mem_append_right _ hw)).mono fun s' ⟨r0, r1, t, h0, h1, h2, k⟩ => ?_
  refine ⟨?_, ?_, k⟩
  · refine ⟨(s'.gpr .x8).toNat / 4, ?_, ?_, ?_, t, ?_⟩
    · rw [r0]; exact key0_lt _
    · have e := key1_mod (s.mem.readW (off (s.gpr .x0) 32) 64)
      rw [← r1] at e
      omega_using [e]
    · have e := key1_lt (s.mem.readW (off (s.gpr .x0) 32) 64)
      rw [← r1] at e
      omega_using [e]
    · rw [r0, r1]
  · intro hA
    have e : hval s' = A0 s := by
      simp only [hval, h0, h1, h2, A0, leNum_acc, w64, off]
    refine ⟨e, ?_⟩
    have a0 := (s'.gpr .x4).isLt
    have a1 := (s'.gpr .x5).isLt
    simp only [Bounds, hval, P] at e hA ⊢
    omega_using [e, hA, a0, a1]

theorem Keys.of_regs {R : Nat} {s s' : State} (hk : Keys R s)
    (h : ∀ r ∈ [Reg.x7, .x8, .x17], s'.gpr r = s.gpr r) : Keys R s' := by
  simpa only [Keys, h .x7 (by simp), h .x8 (by simp), h .x17 (by simp)] using hk

theorem bounds_eq {s s' : State}
    (h : ∀ r ∈ [Reg.x4, .x5, .x6], s'.gpr r = s.gpr r) :
    hval s' = hval s ∧ (Bounds s → Bounds s') := by
  simp only [hval, Bounds, h .x4 (by simp), h .x5 (by simp), h .x6 (by simp)]
  exact ⟨trivial, id⟩

theorem absorb_key_ok (s : State) (pad : Bool) {R : Nat} (hk : Keys R s)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 0) 8)
    (h8 : InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 8) 8) :
    WP isa (.block (absorb pad)) s fun s' =>
      (Bounds s → hval s' % P =
        ((hval s + (word s.mem (s.gpr .x1) 0 + 2 ^ 64 * word s.mem (s.gpr .x1) 8 +
          2 ^ 128 * pad.toNat)) * R) % P ∧ Bounds s') ∧ Keeps absorbRegs s s' := by
  obtain ⟨q, hr0, hr1, hq, hs1, hr⟩ := hk
  simpa only [← hr, Bounds] using absorb_ok s pad hr0 hr1 hq hs1 h0 h8

end VG.Proof.Poly1305.AArch64.Radix64
