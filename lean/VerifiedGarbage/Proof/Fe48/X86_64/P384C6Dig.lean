module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Loop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6TRun
import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import Mathlib.Tactic.Ring

-- separate module: the digits' scalar loop, whose proof builds in parallel with the table's and the chain's

/-!
# P-384's six-base comb: the digits

Column `c`'s digit (`P384C6.digits`) is one byte at `MK + c`: bit 5 the sign bit `b_5` (bit `320 + c` of the scalar's
bits), the low five bits the table's index from `a_v = b_v xor b_5`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG VG.X86_64 VG.Impl.Fe48.X86_64.P384C6
open VG.Proof.MlKem.X86_64 (Keep)

/-- A digit from the column's six bits. -/
def dgB (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b5 then 32 else 0) + (16 * (b4 ^^ b5).toNat + 8 * (b3 ^^ b5).toNat + 4 * (b2 ^^ b5).toNat +
    ((2 * (b1 ^^ b5).toNat + (b0 ^^ b5).toNat) ^^^ (3 * (b2 ^^ b5).toNat)))

/-- Column `c`'s digit, from the bits `B`. -/
def dgv (B : Nat → Bool) (c : Nat) : Nat :=
  dgB (B c) (B (64 + c)) (B (128 + c)) (B (192 + c)) (B (256 + c)) (B (320 + c))

theorem ea_bAtC (s : State) (d : Nat) : s.ea (bAt d) = s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 d := by
  simp only [State.ea, bAt, BitVec.mul_one, BitVec.ofInt_natCast]

theorem ea_idxC (s : State) (b i : Reg) (k : Nat) :
    s.ea { base := b, index := some i, scale := k } = s.gpr b + s.gpr i * BitVec.ofNat 64 k := by
  simp only [State.ea, BitVec.ofInt_ofNat, BitVec.add_zero]

/-- One column's digit. -/
theorem dcol_ok {s : State} {ub c : Nat} {B : Nat → Bool} (hc : s.gpr .rbx = BitVec.ofNat 64 c)
    (hR : ∀ v < 6, InRegions (s.rd ++ s.wr) (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 (ub + 64 * v)) 1)
    (hM : ∀ v < 6, s.mem (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 (ub + 64 * v)) = if B (64 * v + c) then 1 else 0)
    (hW : InRegions s.wr (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 MK) 1) :
    WP isa (.block (digBody ub)) s fun t =>
      t.mem = s.mem.writeW (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 MK) (BitVec.ofNat 8 (dgv B c)) ∧
      t.gpr .rbx = BitVec.ofNat 64 c + 1 ∧ t.zf = some (decide (BitVec.ofNat 64 c + 1 - BitVec.signExtend 64 (64 : BitVec 32) = 0)) := by
  have r0 := hR 0 (by decide); have r1 := hR 1 (by decide); have r2 := hR 2 (by decide)
  have r3 := hR 3 (by decide); have r4 := hR 4 (by decide); have r5 := hR 5 (by decide)
  have m0 := hM 0 (by decide); have m1 := hM 1 (by decide); have m2 := hM 2 (by decide)
  have m3 := hM 3 (by decide); have m4 := hM 4 (by decide); have m5 := hM 5 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
    show 64 * 4 = 256 from rfl, show 64 * 5 = 320 from rfl, Nat.zero_add] at r0 r1 r2 r3 r4 r5 m0 m1 m2 m3 m4 m5
  unfold digBody dgv
  xrun [ea_bAtC, ea_idxC, r0, r1, r2, r3, r4, r5, m0, m1, m2, m3, m4, m5, hW]
  refine ⟨congrArg _ ?_, by rw [hc], by rw [hc]; rfl⟩
  unfold dgB
  generalize B c = b0; generalize B (64 + c) = b1; generalize B (128 + c) = b2; generalize B (192 + c) = b3
  generalize B (256 + c) = b4; generalize B (320 + c) = b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem zf64 : ∀ c < 64, BitVec.ofNat 64 c + 1 = BitVec.ofNat 64 (c + 1) ∧
    decide (BitVec.ofNat 64 c + 1 - BitVec.signExtend 64 (64 : BitVec 32) = 0) = decide (c + 1 = 64) := by decide

theorem adrC (B : Addr) (c x : Nat) : B + BitVec.ofNat 64 c + BitVec.ofNat 64 x = B + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

/-- A byte after a byte's write. -/
theorem wbyte1 (m : Mem) (B : Addr) (w : BitVec 8) {d d' : Nat} (hd : d < 2 ^ 64) (hd' : d' < 2 ^ 64) :
    (m.writeW (B + BitVec.ofNat 64 d) w) (B + BitVec.ofNat 64 d') = if d' = d then w else m (B + BitVec.ofNat 64 d') := by
  have e : (B + BitVec.ofNat 64 d' - (B + BitVec.ofNat 64 d)).toNat = (2 ^ 64 - d + d') % 2 ^ 64 := by
    rw [Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d' < 2 ^ 64)]
  simp only [Mem.writeW, Mem.write, e]
  by_cases h : d' = d
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      show (2 ^ 64 - d' + d') % 2 ^ 64 = 0 by omega]
    ext i hi
    simp only [Nat.mul_zero, BitVec.getElem_extractLsb', Nat.zero_add]
    exact BitVec.getElem_setWidth' w i (Nat.le_refl 8) hi
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The digits' loop after `c` columns. -/
structure DI (ub : Nat) (B : Nat → Bool) (B0 : Addr) (s₀ s : State) (c : Nat) : Prop where
  rdi : s.gpr .rdi = B0
  rbx : s.gpr .rbx = BitVec.ofNat 64 c
  keep : Keep [.rax, .rcx, .rdx, .r8, .rbx] s₀ s
  unch : ∀ d < 2 ^ 64, (d < MK ∨ MK + c ≤ d) → s.mem (B0 + BitVec.ofNat 64 d) = s₀.mem (B0 + BitVec.ofNat 64 d)
  done : ∀ c' < c, s.mem (B0 + BitVec.ofNat 64 (MK + c')) = BitVec.ofNat 8 (dgv B c')

/-- Every column's digit, at `MK + c`, from the bits `B` at `ub + t`. -/
theorem digits_ok {ub : Nat} {B : Nat → Bool} {s₀ : State} (hub : ub + 384 < 2 ^ 62)
    (hsep : ub + 384 ≤ MK ∨ MK + 64 ≤ ub)
    (hR : ∀ t < 384, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (ub + t)) 1)
    (hM : ∀ t < 384, s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (ub + t)) = if B t then 1 else 0)
    (hW : ∀ c < 64, InRegions s₀.wr (s₀.gpr .rdi + BitVec.ofNat 64 (MK + c)) 1) :
    WP isa (digits ub) s₀ fun s => DI ub B (s₀.gpr .rdi) s₀ s 64 := by
  have hMK : MK = 1408 := rfl
  unfold digits
  refine WP.seq (WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rbx]
    (show WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) s₀ (fun u => u.gpr .rbx = 0 ∧ u.mem = s₀.mem) by xrun) rfl)
    fun s₁ ⟨⟨h1, h3⟩, k⟩ => ?_)
  have h₁ : DI ub B (s₀.gpr .rdi) s₀ s₁ 0 := ⟨k.1 .rdi (by decide), h1, k.mono (by decide),
    fun d _ _ => by rw [h3], fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine WP.loop (M := isa) (body := .block (digBody ub)) (c := .ne)
    (Q := fun s => DI ub B (s₀.gpr .rdi) s₀ s 64)
    (fun m (s : State) => ∃ c, m = 64 - c ∧ c < 64 ∧ DI ub B (s₀.gpr .rdi) s₀ s c) ?_ 64 s₁ ⟨0, rfl, by decide, h₁⟩
  rintro m s ⟨c, rfl, hc, h⟩
  have ad : ∀ x, s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 x = s₀.gpr .rdi + BitVec.ofNat 64 (x + c) := fun x => by
    rw [h.rdi, h.rbx, adrC]
  have rd := h.keep.2.1; have wr := h.keep.2.2
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax, .rcx, .rdx, .r8, .rbx] (dcol_ok (B := fun t => B t) h.rbx
    (fun v hv => by rw [ad, rd, wr, show ub + 64 * v + c = ub + (64 * v + c) by omega]; exact hR _ (by omega))
    (fun v hv => by
      rw [ad, h.unch _ (by omega) (by omega), show ub + 64 * v + c = ub + (64 * v + c) by omega]
      exact hM _ (by omega))
    (by rw [ad, wr]; exact hW c hc)) (by kernel_rfl)) fun t ⟨⟨tm, tb, tz⟩, tk⟩ => ?_
  obtain ⟨z1, z2⟩ := zf64 c hc
  have ti : DI ub B (s₀.gpr .rdi) s₀ t (c + 1) := by
    refine ⟨by rw [tk.1 .rdi (by decide), h.rdi], by rw [tb, z1], (h.keep.trans tk).mono (by decide),
      fun d hd hout => ?_, fun c' hc' => ?_⟩
    · rw [tm, ad, wbyte1 _ _ _ (by omega) hd, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h.unch d hd (by omega)]
    · rw [tm, ad, wbyte1 _ _ _ (by omega) (by omega)]
      rcases Nat.lt_or_ge c' c with hl | hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), h.done c' hl]
      · obtain rfl : c' = c := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  simp only [eval, tz, z2, Option.map_some]
  rcases Nat.lt_or_ge (c + 1) 64 with hl | hg
  · exact .inr ⟨by simp only [decide_eq_false (by omega : ¬c + 1 = 64), Bool.not_false],
      64 - (c + 1), by omega, c + 1, rfl, hl, ti⟩
  · have h' : c + 1 = 64 := by omega
    exact .inl ⟨by simp only [h', decide_true, Bool.not_true], h' ▸ ti⟩

/-! ## The digits' entries -/

/-- A bit as a sign. -/
def sgB (b : Bool) : Int := if b then 1 else -1

/-- The comb's signs from the bits `B`: base `v`, column `c`. -/
def eB (B : Nat → Bool) (v c : Nat) : Int := sgB (B (64 * v + c))

/-- Every digit: below 64, its sign in bit 5, and its entry's multiple the column's, up to the sign. -/
theorem dg_ent : ∀ b0 b1 b2 b3 b4 b5 : Bool, dgB b0 b1 b2 b3 b4 b5 < 64 ∧
    (dgB b0 b1 b2 b3 b4 b5 < 32 ↔ b5 = false) ∧
    entM (dgB b0 b1 b2 b3 b4 b5 % 32) = sgB b5 * (sgB b0 + V1 * sgB b1 + V2 * sgB b2 + V3 * sgB b3 + V4 * sgB b4 +
      V5 * sgB b5) := by decide +kernel

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open Fin.CommRing

theorem sgB_mul_self (b : Bool) (x : Int) : sgB b * (sgB b * x) = x := by cases b <;> simp [sgB]

/-- Column `c`'s digit chooses the entry of its multiple. -/
theorem col_ent {C : Curve} {S : Fe C} {P : Point C} {X N : Nat → Fe C}
    (hT : ∀ i < 32, TEnt S (X i) (N i) (zmul (entM i) P)) (B : Nat → Bool) (c : Nat) :
    dgv B c < 64 ∧ TEnt S (entOf X N (dgv B c)).1 (entOf X N (dgv B c)).2 (zmul (col (eB B) c) P) := by
  have ec : col (eB B) c = sgB (B c) + V1 * sgB (B (64 + c)) + V2 * sgB (B (128 + c)) + V3 * sgB (B (192 + c)) +
      V4 * sgB (B (256 + c)) + V5 * sgB (B (320 + c)) := by
    simp only [col, eB, show 64 * 0 + c = c by omega, show 64 * 1 + c = 64 + c by omega,
      show 64 * 2 + c = 128 + c by omega, show 64 * 3 + c = 192 + c by omega, show 64 * 4 + c = 256 + c by omega,
      show 64 * 5 + c = 320 + c by omega]
  rw [ec]
  unfold dgv
  generalize B c = b0; generalize B (64 + c) = b1; generalize B (128 + c) = b2; generalize B (192 + c) = b3
  generalize B (256 + c) = b4; generalize B (320 + c) = b5
  obtain ⟨h64, hlt, hm⟩ := dg_ent b0 b1 b2 b3 b4 b5
  refine ⟨h64, ?_⟩
  have hc : sgB b0 + V1 * sgB b1 + V2 * sgB b2 + V3 * sgB b3 + V4 * sgB b4 + V5 * sgB b5 =
      sgB b5 * entM (dgB b0 b1 b2 b3 b4 b5 % 32) := by rw [hm, sgB_mul_self]
  rw [hc]
  obtain ⟨xt, yt, hQ, hx, hn⟩ := hT (dgB b0 b1 b2 b3 b4 b5 % 32) (Nat.mod_lt _ (by decide))
  cases b5 with
  | true =>
    have hge : ¬ dgB b0 b1 b2 b3 b4 true < 32 := fun h => absurd (hlt.1 h) (by decide)
    simp only [entOf, hge, ↓reduceIte, sgB, Int.one_mul]
    exact ⟨xt, yt, hQ, hx, hn⟩
  | false =>
    have hl : dgB b0 b1 b2 b3 b4 false < 32 := hlt.2 rfl
    simp only [entOf, hl, ↓reduceIte, sgB, Bool.false_eq_true, Int.neg_mul, Int.one_mul, zmul_neg, hQ]
    exact ⟨xt, -yt, rfl, hx, by rw [hn]; ring⟩

/-! ## The scalar the digits make -/

theorem sgB_bit (b : Bool) : sgB b = 2 * (if b then (1 : Int) else 0) - 1 := by cases b <;> rfl

theorem div_mod_succ (u m i : Nat) : u / 2 ^ m % 2 ^ (i + 1) =
    u / 2 ^ m % 2 + 2 * (u / 2 ^ (m + 1) % 2 ^ i) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mod_mul, Nat.pow_succ, ← Nat.div_div_eq_div_mul]

theorem bit_mod (u m : Nat) : u / 2 ^ m % 2 = if u.testBit m then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (u / 2 ^ m)
  rcases this with h | h <;> simp [h]

/-- Base `v`'s coefficient after `i` columns: the scalar's bits `64 v + 64 - i` to `64 v + 63`, as signs. -/
theorem av_bits {u : Nat} {B : Nat → Bool} (hB : ∀ t < 384, B t = u.testBit t) {v : Nat} (hv : v < 6) :
    ∀ i ≤ 64, av (eB B) v i = 2 * ((u / 2 ^ (64 * v + 64 - i) % 2 ^ i : Nat) : Int) - (2 ^ i - 1)
  | 0, _ => by simp [av]
  | i + 1, hi => by
    rw [av, av_bits hB hv i (by omega), eB, sgB_bit, hB _ (by omega),
      show 64 * v + 64 - (i + 1) = 64 * v + (63 - i) by omega, div_mod_succ, bit_mod,
      show 64 * v + (63 - i) + 1 = 64 * v + 64 - i by omega, Int.pow_succ]
    push_cast
    split <;> ring

theorem tw64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

theorem av64 {u : Nat} {B : Nat → Bool} (hB : ∀ t < 384, B t = u.testBit t) {v : Nat} (hv : v < 6) :
    av (eB B) v 64 = 2 * ((u / 2 ^ (64 * v) % 2 ^ 64 : Nat) : Int) - (2 ^ 64 - 1) := by
  have h := av_bits hB hv 64 (Nat.le_refl _)
  rwa [show 64 * v + 64 - 64 = 64 * v by omega] at h

theorem wsum (u : Nat) (hu : u < 2 ^ (64 * 6)) :
    (u : Int) = (u / 2 ^ (64 * 0) % 2 ^ 64 : Nat) + V1 * (u / 2 ^ (64 * 1) % 2 ^ 64 : Nat) +
      V2 * (u / 2 ^ (64 * 2) % 2 ^ 64 : Nat) + V3 * (u / 2 ^ (64 * 3) % 2 ^ 64 : Nat) +
      V4 * (u / 2 ^ (64 * 4) % 2 ^ 64 : Nat) + V5 * (u / 2 ^ (64 * 5) % 2 ^ 64 : Nat) := by
  have st (k k' : Nat) (h : k' = k + 1) :
      u / 2 ^ (64 * k) = u / 2 ^ (64 * k) % 2 ^ 64 + 2 ^ 64 * (u / 2 ^ (64 * k')) := by
    subst h
    rw [show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have s0 := st 0 1 rfl; have s1 := st 1 2 rfl; have s2 := st 2 3 rfl; have s3 := st 3 4 rfl
  have s4 := st 4 5 rfl; have s5 := st 5 6 rfl
  have h6 : u / 2 ^ (64 * 6) = 0 := Nat.div_eq_of_lt hu
  have h0 : u / 2 ^ (64 * 0) = u := by rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [tw64] at s0 s1 s2 s3 s4 s5 ⊢
  rw [h6] at s5
  generalize u / 2 ^ (64 * 0) = q0 at s0 h0 ⊢
  generalize u / 2 ^ (64 * 1) = q1 at s0 s1 ⊢
  generalize u / 2 ^ (64 * 2) = q2 at s1 s2 ⊢
  generalize u / 2 ^ (64 * 3) = q3 at s2 s3 ⊢
  generalize u / 2 ^ (64 * 4) = q4 at s3 s4 ⊢
  generalize u / 2 ^ (64 * 5) = q5 at s4 s5 ⊢
  subst h0
  simp only [V1, V2, V3, V4, V5]
  omega

/-- The chain's multiple from the digits of `u`'s bits: `2 u + 1 - (2^384 - 2^65)`. -/
theorem acc_bits {u : Nat} (hu : u < 2 ^ (64 * 6)) {B : Nat → Bool} (hB : ∀ t < 384, B t = u.testBit t) :
    acc (eB B) 64 = 2 * (u : Int) + 1 - (V5 * 18446744073709551616 - 36893488147419103232) := by
  rw [acc_eq, av64 hB (v := 0) (by decide), av64 hB (v := 1) (by decide), av64 hB (v := 2) (by decide),
    av64 hB (v := 3) (by decide), av64 hB (v := 4) (by decide), av64 hB (v := 5) (by decide), wsum u hu]
  rw [show (2 : Int) ^ 64 = 18446744073709551616 by decide]
  generalize u / 2 ^ (64 * 0) % 2 ^ 64 = w0
  generalize u / 2 ^ (64 * 1) % 2 ^ 64 = w1
  generalize u / 2 ^ (64 * 2) % 2 ^ 64 = w2
  generalize u / 2 ^ (64 * 3) % 2 ^ 64 = w3
  generalize u / 2 ^ (64 * 4) % 2 ^ 64 = w4
  generalize u / 2 ^ (64 * 5) % 2 ^ 64 = w5
  simp only [V1, V2, V3, V4, V5]
  omega

theorem sgnOk_eB (B : Nat → Bool) : SgnOk (eB B) := fun v _ j _ => by
  unfold eB sgB; split <;> simp

end VG.Proof.Fe48.X86_64.P384C6
