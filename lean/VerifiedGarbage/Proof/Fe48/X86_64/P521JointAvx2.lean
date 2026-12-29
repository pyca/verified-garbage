module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521JointAvx2
public import VerifiedGarbage.Proof.Fe48.X86_64.P521WinAvx2
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Joint
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedLoad
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafDigitRead
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Mont.Read
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacZero
import VerifiedGarbage.Proof.Weierstrass.TCombWords

-- separate module: the loop for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX2: the joint multiplication

As with AVX512_IFMA (`P521Joint.lean`), with elements of nine limbs of 58 bits.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.Avx2

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb (sgn)
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521.Avx2
open VG.Impl.Fe48.X86_64.P521 (SLOTS KB DG S1 words9 digitsAt)
open VG.Impl.Fe48.X86_64.P384.Avx2 (ld shl shr)
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p
set_option exponentiation.threshold 1024

/-! ## The generator's entries -/

theorem lt9 {i : Nat} (h : i < 9) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega

/-- Limb `i` of an entry's number at `A + o`. -/
def rawG (m : Mem) (A : Addr) (o i : Nat) : BitVec 64 :=
  let b := (55 + 58 * i) / 8
  let s := (55 + 58 * i) % 8
  if s = 7 then m.readW (A + BitVec.ofNat 64 (o + b)) 64 >>> 7 +
    if i = 8 then m.readW (A + BitVec.ofNat 64 o) 64 <<< 9 >>> 7 else m.readW (A + BitVec.ofNat 64 (o + (b + 8))) 64 <<< 63 >>> 6
  else m.readW (A + BitVec.ofNat 64 (o + b)) 64 <<< (6 - s) >>> 6

theorem nn_lim {V : Nat} (h : V < 2 ^ 521) {i : Nat} (hi : i < 9) : lim (nn V) i = if i = 8 then V / 2 ^ 519 + 4 * (V % 2 ^ 55) else V / 2 ^ (55 + 58 * i) % 2 ^ 58 := by
  unfold lim nn
  by_cases h8 : i = 8
  · subst h8
    have e : V / 2 ^ 519 = V / 2 ^ 55 / 2 ^ 464 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hq : V / 2 ^ 55 < 2 ^ 466 := by omega
    have hr : V % 2 ^ 55 < 2 ^ 55 := Nat.mod_lt _ (by decide)
    rw [ite_eq_left rfl, e, nnK, show 58 * 8 = 464 from rfl]
    generalize V / 2 ^ 55 = q at *
    generalize V % 2 ^ 55 = r at *
    clear h hi e
    omega
  · rw [ite_eq_right h8, Nat.pow_add 2 55, ← Nat.div_div_eq_div_mul]
    exact low_lim (k := 466 - (58 * i + 58)) (by omega)

theorem rawG_val {m : Mem} {A : Addr} {o : Nat} (hV : wordsVal m A o 9 < 2 ^ 521) {i : Nat} (hi : i < 9) :
    (rawG m A o i).toNat = lim (nn (wordsVal m A o 9)) i := by
  rw [nn_lim hV hi]
  have rd (b : Nat) (hb : b + 8 ≤ 72) : (m.readW (A + BitVec.ofNat 64 (o + b)) 64).toNat = wordsVal m A o 9 / 2 ^ (8 * b) % 2 ^ 64 := uword hb
  have r0 := rd 0 (by decide)
  rw [Nat.add_zero] at r0
  generalize wordsVal m A o 9 = V at *
  have e (a b c : Nat) (h : c = a + b) : V / 2 ^ c = V / 2 ^ a / 2 ^ b := by rw [h, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have two {b : Nat} (hb : b + 16 ≤ 72) : (m.readW (A + BitVec.ofNat 64 (o + b)) 64 >>> 7 + m.readW (A + BitVec.ofNat 64 (o + (b + 8))) 64 <<< 63 >>> 6).toNat =
      V / 2 ^ (8 * b + 7) % 2 ^ 58 := by
    have r1 := rd b (by omega)
    have r2 := rd (b + 8) (by omega)
    rw [e (8 * b) 64 (8 * (b + 8)) (by omega)] at r2
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, r1, r2, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, e (8 * b) 7 (8 * b + 7) rfl]
    generalize V / 2 ^ (8 * b) = x
    clear r0 r1 r2 rd e
    omega
  have one {b s : Nat} (hb : b + 8 ≤ 72) (hs : s ≤ 6) : (m.readW (A + BitVec.ofNat 64 (o + b)) 64 <<< (6 - s) >>> 6).toNat = V / 2 ^ (8 * b + s) % 2 ^ 58 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, rd b hb, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, e (8 * b) s (8 * b + s) rfl]
    generalize V / 2 ^ (8 * b) = x
    clear r0 rd e two
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases lt9 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two (b := 6) (by decide)
  · exact one (b := 14) (s := 1) (by decide) (by decide)
  · exact one (b := 21) (s := 3) (by decide) (by decide)
  · exact one (b := 28) (s := 5) (by decide) (by decide)
  · exact two (b := 35) (by decide)
  · exact one (b := 43) (s := 1) (by decide) (by decide)
  · exact one (b := 50) (s := 3) (by decide) (by decide)
  · exact one (b := 57) (s := 5) (by decide) (by decide)
  · show (m.readW (A + BitVec.ofNat 64 (o + 64)) 64 >>> 7 + m.readW (A + BitVec.ofNat 64 o) 64 <<< 9 >>> 7).toNat = V / 2 ^ 519 + 4 * (V % 2 ^ 55)
    have r1 := rd 64 (by decide)
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, r0, r1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, e 512 7 519 rfl]
    have : V / 2 ^ 512 < 2 ^ 9 := by omega
    generalize V / 2 ^ 512 = x at *
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    clear r0 r1 rd e two one
    omega

/-- Lane `k` of limb `i` of the entry at `A`. -/
def limG (m : Mem) (A : Addr) (i k : Nat) : BitVec 64 := if k = 0 then rawG m A 0 i else if k = 1 then rawG m A 72 i else 0

/-- A step that writes register `d`, whose quadwords are then `f`, and register 11. -/
structure Q2 (d : Nat) (f : Nat → BitVec 64) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  new : ∀ k < 4, qv t (v d) k = f k
  old : ∀ r < 32, r ≠ d → r ≠ 11 → ∀ k, qv t (v r) k = qv s (v r) k

/-- The blend of `y` into quadword 1 of `x`, of values that the kernel sees only as variables. -/
theorem blend_two (x y : BitVec 64) {k : Nat} (hk : k < 4) :
    (if Nat.testBit 2 k = true then y else if k = 0 then x else 0) = if k = 0 then x else if k = 1 then y else 0 := by
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> rfl

theorem gPart_ok {s : State} {d o a b : Nat} (hd : d < 11) (ho : o + 8 ≤ 72) (ha : a < 64) (hb : b < 64) {is : List Instr} {Q : State → Prop}
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8)
    (k : ∀ t, Q2 d (fun k => if k = 0 then s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 o) 64 <<< a >>> b else if k = 1 then
      s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (72 + o)) 64 <<< a >>> b else 0) s t → WP isa (.block is) t Q) :
    WP isa (.block (gPart d o a b ++ is)) s Q := by
  unfold gPart
  have h16 : d < 16 := by omega
  have en (n : Nat) (hn : n < 64) : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [List.append_assoc, List.append_assoc]
  refine vmql h16 (by rw [Fe48.X86_64.ea_at]; exact hr _ (by omega)) fun s₁ q1 => ?_
  refine vbcq (by decide) (by rw [Fe48.X86_64.ea_at, q1.gpr, q1.rd, q1.wr]; exact hr _ (by omega)) fun s₂ q2 => ?_
  refine vbl (m := 2) h16 h16 (by decide) (by decide) fun s₃ q3 => ?_
  have v3 (k : Nat) (hk : k < 4) : qv s₃ (v d) k = if k = 0 then s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 o) 64 else if k = 1 then
      s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (72 + o)) 64 else 0 := by
    have e1 := q1.new k hk
    have e2 := q2.new k hk
    rw [Fe48.X86_64.ea_at] at e1 e2
    rw [q1.gpr, q1.mem] at e2
    rw [q3.new k hk, e2, q2.old d (by omega) (by omega), e1]
    exact blend_two _ _ hk
  have fin {t : State} (hg : Q1 d (fun k => qv s₃ (v d) k <<< a >>> b) s₃ t) : WP isa (.block is) t Q := by
    refine k t ⟨hg.gpr.trans (q3.gpr.trans (q2.gpr.trans q1.gpr)), hg.mem.trans (q3.mem.trans (q2.mem.trans q1.mem)), hg.rd.trans (q3.rd.trans (q2.rd.trans q1.rd)),
      hg.wr.trans (q3.wr.trans (q2.wr.trans q1.wr)), fun k hk => ?_, fun r hr h1 h2 k => ?_⟩
    · rw [hg.new k hk, v3 k hk]
      rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · simp
      · simp
    · rw [hg.old r hr h1, q3.old r hr h1, q2.old r hr h2, q1.old r hr h1]
  split
  · rename_i h0
    subst h0
    refine vshr h16 h16 (by rw [en b hb]; exact hb) fun t q4 => fin ⟨q4.gpr, q4.mem, q4.rd, q4.wr, fun k hk => ?_, q4.old⟩
    rw [q4.new k hk, en b hb, BitVec.shiftLeft_zero]
  · refine vshl h16 h16 (by rw [en a ha]; exact ha) fun s₄ q4 => vshr h16 h16 (by rw [en b hb]; exact hb) fun t q5 =>
      fin ⟨q5.gpr.trans q4.gpr, q5.mem.trans q4.mem, q5.rd.trans q4.rd, q5.wr.trans q4.wr, fun k hk => ?_, fun r hr h k => (q5.old r hr h k).trans (q4.old r hr h k)⟩
    rw [q5.new k hk, q4.new k hk, en a ha, en b hb]

/-- After `n` limbs. -/
structure GI (n : Nat) (s₀ s : State) : Prop where
  gpr : s.gpr = s₀.gpr
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  lim : ∀ i < n, ∀ k < 4, qv s (v i) k = limG s₀.mem (s₀.gpr .rdx) i k

theorem glimb_ok {i : Nat} (hi : i < 9) {s₀ s : State} (h : GI i s₀ s)
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdx + BitVec.ofNat 64 o) 8) : WP isa (.block (gLimb i)) s (GI (i + 1) s₀) := by
  have rr (t : State) (hg : t.gpr = s₀.gpr) (h1 : t.rd = s₀.rd) (h2 : t.wr = s₀.wr) (o : Nat) (ho : o + 8 ≤ 144) :
      InRegions (t.rd ++ t.wr) (t.gpr .rdx + BitVec.ofNat 64 o) 8 := by rw [hg, h1, h2]; exact hr o ho
  have fin {t : State} (hg : t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) (hn : ∀ k < 4, qv t (v i) k = limG s₀.mem (s₀.gpr .rdx) i k)
      (ho : ∀ j < i, ∀ k, qv t (v j) k = qv s (v j) k) : GI (i + 1) s₀ t :=
    ⟨hg.1.trans h.gpr, hg.2.1.trans h.mem, hg.2.2.1.trans h.rd, hg.2.2.2.trans h.wr, fun j hj k hk => by
      by_cases e : j = i
      · subst e; exact hn k hk
      · rw [ho j (by omega)]; exact h.lim j (by omega) k hk⟩
  have one {o a : Nat} (ho : o + 8 ≤ 72) (ha : a < 64) (hn : ∀ m A c, rawG m A c i = m.readW (A + BitVec.ofNat 64 (c + o)) 64 <<< a >>> 6) :
      WP isa (.block (gPart i o a 6)) s (GI (i + 1) s₀) := by
    rw [← List.append_nil (gPart i o a 6)]
    refine gPart_ok (by omega) ho ha (by decide) (rr s h.gpr h.rd h.wr) fun t q => WP.block_nil (fin ⟨q.gpr, q.mem, q.rd, q.wr⟩ (fun k hk => ?_) fun j hj k => q.old j (by omega) (by omega) (by omega) k)
    rw [q.new k hk, h.mem, h.gpr, limG, hn, hn, Nat.zero_add]
  have two {o o' a b : Nat} (ho : o + 8 ≤ 72) (ho' : o' + 8 ≤ 72) (ha : a < 64) (hb : b < 64)
      (hn : ∀ m A c, rawG m A c i = m.readW (A + BitVec.ofNat 64 (c + o)) 64 >>> 7 + m.readW (A + BitVec.ofNat 64 (c + o')) 64 <<< a >>> b) :
      WP isa (.block (gPart i o 0 7 ++ (gPart 10 o' a b ++ [pad2 i i 10]))) s (GI (i + 1) s₀) := by
    refine gPart_ok (by omega) ho (by decide) (by decide) (rr s h.gpr h.rd h.wr) fun t q => ?_
    refine gPart_ok (by decide) ho' ha hb (rr t (q.gpr.trans h.gpr) (q.rd.trans h.rd) (q.wr.trans h.wr)) fun u q' => ?_
    refine vpad (by omega) (by omega) (by decide) fun w q'' => WP.block_nil (fin ⟨q''.gpr.trans (q'.gpr.trans q.gpr), q''.mem.trans (q'.mem.trans q.mem),
      q''.rd.trans (q'.rd.trans q.rd), q''.wr.trans (q'.wr.trans q.wr)⟩ (fun k hk => ?_) fun j hj k => by
        rw [q''.old j (by omega) (by omega), q'.old j (by omega) (by omega) (by omega), q.old j (by omega) (by omega) (by omega)])
    rw [q''.new k hk, q'.old i (by omega) (by omega) (by omega), q.new k hk, q'.new k hk, q.mem, q.gpr, h.mem, h.gpr, limG, hn, hn, Nat.zero_add, Nat.zero_add]
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl
    · simp
    · simp
    · rfl
    · rfl
  clear fin
  rcases lt9 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two (o := 6) (o' := 14) (a := 63) (b := 6) (by decide) (by decide) (by decide) (by decide) fun _ _ _ => rfl
  · exact one (o := 14) (a := 5) (by decide) (by decide) fun _ _ _ => rfl
  · exact one (o := 21) (a := 3) (by decide) (by decide) fun _ _ _ => rfl
  · exact one (o := 28) (a := 1) (by decide) (by decide) fun _ _ _ => rfl
  · exact two (o := 35) (o' := 43) (a := 63) (b := 6) (by decide) (by decide) (by decide) (by decide) fun _ _ _ => rfl
  · exact one (o := 43) (a := 5) (by decide) (by decide) fun _ _ _ => rfl
  · exact one (o := 50) (a := 3) (by decide) (by decide) fun _ _ _ => rfl
  · exact one (o := 57) (a := 1) (by decide) (by decide) fun _ _ _ => rfl
  · exact two (o := 64) (o' := 0) (a := 9) (b := 7) (by decide) (by decide) (by decide) (by decide) fun _ _ _ => rfl

/-- The elements of an entry in the registers, and those of one whose `y` may be negated. -/
def EntR (x y : Fin p) (t : State) : Prop := Holds 0 9 t one4 (eX x y)
def EntRN (x y : Fin p) (t : State) : Prop := Holds 0 9 t (ntK 9 0) (eX x y)

theorem hd_nat {m : Nat} [NeZero m] {t : State} {k V : Nat} (hV : V < 2 ^ 521) (h : ∀ i < 9, (envOf t).v (0 + i) k = (lim V i : Int)) :
    Hd 0 9 t ⟨0, k, 1⟩ (Fin.ofNat m V) := by
  refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [h j hj]; have := lim_lt V j; have : un 9 = 2 ^ 58 + 2 ^ 36 := rfl; have u1 : (1 - X86_64.nn 9) * un 9 = 0 := rfl; omega, ?_⟩
  have hs : nR 9 t 0 k = (V : Nat) := by
    rw [← lim_sum hV]
    exact sumL_congr fun j hj => h j (List.mem_range.1 hj)
  rw [hs, ofI_natCast]

theorem hd_zero {m : Nat} [NeZero m] {t : State} {k : Nat} (h : ∀ i < 9, (envOf t).v (0 + i) k = 0) : Hd 0 9 t ⟨0, k, 1⟩ (0 : Fin m) := by
  refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [h j hj]; decide, ?_⟩
  have : nR 9 t 0 k = numL (fun _ => 0) 9 := sumL_congr fun j hj => h j (List.mem_range.1 hj)
  rw [this, show numL (fun _ => 0) 9 = 0 by decide]; exact ofI_zero

theorem entR_of {u : Nat} {x y : Fin p} {t : State} (h0 : Hd 0 9 t ⟨0, 0, 1⟩ x) (h1 : Hd 0 9 t ⟨0, 1, u⟩ y) (h2 : Hd 0 9 t ⟨0, 2, 1⟩ (eX x y 2))
    (h3 : Hd 0 9 t ⟨0, 3, 1⟩ (eX x y 3)) : Holds 0 9 t [⟨0, 0, 1⟩, ⟨0, 1, u⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩] (eX x y) := by
  intro i hi
  rcases VG.X86_64.cases4 hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

section
variable {base : Addr}

/-- The limbs of an entry of the generator's table. -/
theorem gEnt_ok {s : State} (hx : wordsVal s.mem (s.gpr .rdx) 0 9 < 2 ^ 521) (hy : wordsVal s.mem (s.gpr .rdx) 72 9 < 2 ^ 521)
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) :
    WP isa (.block gEnt) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      EntR (toM p (2 ^ (64 * 9)) (wordsVal s.mem (s.gpr .rdx) 0 9)) (toM p (2 ^ (64 * 9)) (wordsVal s.mem (s.gpr .rdx) 72 9)) t := by
  have key : ∀ n ≤ 9, WP isa (.block ((List.range n).flatMap gLimb)) s (GI n s) := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ht => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact glimb_ok (by omega) ht hr
  refine WP.mono (key 9 (by decide)) fun t h => ⟨⟨h.gpr, h.mem, h.rd, h.wr⟩, ?_⟩
  have en (i : Nat) (hi : i < 9) (k : Nat) (hk : k < 4) : (envOf t).v (0 + i) k = (limG s.mem (s.gpr .rdx) i k).toInt := by
    rw [Nat.zero_add, ← h.lim i hi k hk]; rfl
  have li {x : BitVec 64} {V i : Nat} (h : x.toNat = lim V i) : x.toInt = (lim V i : Int) := by
    have := lim_lt V i
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have h0 := hd_nat (m := p) (nn_lt hx) fun i hi => (en i hi 0 (by decide)).trans (li (rawG_val hx hi))
  have h1 := hd_nat (m := p) (nn_lt hy) fun i hi => (en i hi 1 (by decide)).trans (li (rawG_val hy hi))
  rw [nn_val] at h0 h1
  refine entR_of h0 h1 ?_ ?_
  · rw [(eX23 _ _).1]; exact hd_zero fun i hi => en i hi 2 (by decide)
  · rw [(eX23 _ _).2]; exact hd_zero fun i hi => en i hi 3 (by decide)

/-- The limbs of an entry of `Q`'s table. -/
theorem qEnt_ok {s : State} (hs : Scr s base 8192) {o : Nat} (ho : o + 288 ≤ 8192) (hd : s.gpr .rdx = base + BitVec.ofNat 64 o) {x y : Fin p}
    (he : ∀ c < 4, MEnt 9 base s.mem (o + 8 * c) 1 (eX x y c)) :
    WP isa (.block qEnt) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ EntR x y t := by
  have key : ∀ n ≤ 9, WP isa (.block ((List.range n).map fun i => ld i (at_ .rdx (32 * i)))) s fun t =>
      (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ ∀ i < n, ∀ k < 4, qv t (v i) k = word s.mem base (o + 32 * i + 8 * k) := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro h
      rw [List.range_succ, List.map_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ⟨⟨tg, tm, tr, tw⟩, tl⟩ => ?_
      have e : t.ea (at_ .rdx (32 * n)) = base + BitVec.ofNat 64 (o + 32 * n) := by rw [Fe48.X86_64.ea_at, tg, hd, Offset.add_add]
      refine vld (by omega) (by rw [e, tr, tw]; exact in_rd hs (n := 32) (by omega) (by decide)) fun u q => WP.block_nil ?_
      refine ⟨⟨q.gpr.trans tg, q.mem.trans tm, q.rd.trans tr, q.wr.trans tw⟩, fun i hi k hk => ?_⟩
      by_cases hin : i = n
      · subst hin
        rw [q.new k hk, e, tm, Offset.add_add]
      · rw [q.old i (by omega) hin]; exact tl i (by omega) k hk
  refine WP.mono (key 9 (by decide)) fun t ⟨h, hl⟩ => ⟨h, fun i hi => ?_⟩
  have hi : i < 4 := hi
  have en (j : Nat) (hj : j < 9) : (envOf t).v (0 + j) i = (word s.mem base (o + 8 * i + 32 * j)).toInt := by
    rw [Nat.zero_add, Nat.add_right_comm, ← hl j hj i hi]; rfl
  have : Hd 0 9 t ⟨0, i, 1⟩ (eX x y i) := (hd_reg (by decide)).2 ⟨fun j hj => by rw [en j hj]; exact (he i hi).bd j hj, by
    rw [← (he i hi).val]; exact congrArg _ (sumL_congr fun j hj => en j (List.mem_range.1 hj))⟩
  rcases VG.X86_64.cases4 hi with rfl | rfl | rfl | rfl <;> exact this

end

/-! ## An entry added to the accumulator -/

/-- The accumulator's slots after a doubling. -/
abbrev accT : List Ent := accK.drop 4

/-- The accumulator in the vectors. -/
structure AccR (s : State) (acc : Acc3 p) : Prop where
  r15 : s.gpr .r15 = flg acc
  h : Holds 0 9 s accK (accX (tr acc).1 (tr acc).2.1 (tr acc).2.2)

/-- The accumulator in its slots, where the registers hold something else. -/
structure AccM (s : State) (acc : Acc3 p) : Prop where
  r15 : s.gpr .r15 = flg acc
  h : Holds 0 9 s accT fun i => accX (tr acc).1 (tr acc).2.1 (tr acc).2.2 (i + 4)

theorem AccR.sl {s : State} {acc : Acc3 p} (h : AccR s acc) : AccM s acc := ⟨h.r15, fun i hi => h.h (i + 4) (by
  have hi : i < 7 := hi
  show i + 4 < 11; omega)⟩

theorem AccR.vk {s t : State} (hv : ∀ r k, (envOf t).v r k = (envOf s).v r k) (hm : t.mem = s.mem) {rs : List Reg} (k : KeepRegs rs s t)
    (hd : .rdi ∉ rs ∧ .r15 ∉ rs) {acc : Acc3 p} (h : AccR s acc) : AccR t acc :=
  ⟨(k.gpr _ hd.2).trans h.r15, holds_vk hv hm (k.gpr _ hd.1) h.h⟩

/-- Code that writes no memory. -/
theorem AccM.mem {s t : State} (hm : t.mem = s.mem) {rs : List Reg} (k : KeepRegs rs s t) (hd : .rdi ∉ rs ∧ .r15 ∉ rs) {acc : Acc3 p} (h : AccM s acc) : AccM t acc :=
  ⟨(k.gpr _ hd.2).trans h.r15, holds_un (W := []) 0 (2 ^ 20) rfl (k.gpr _ hd.1) (by rw [hm]; exact Unch.refl _ _ _) (by simp) (by decide) h.h⟩

/-- What the loop's blocks write. -/
def lW : List (Nat × Nat) := [(3328, 2560)]

/-- What the loop's blocks keep. -/
structure LK (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base lW s.mem t.mem

theorem LK.refl (base : Addr) (rs : List Reg) (s : State) : LK base rs s s := ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩

theorem LK.trans {base : Addr} {rs : List Reg} {s t u : State} (h : LK base rs s t) (h' : LK base rs t u) : LK base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem LK.mono {base : Addr} {rs rs' : List Reg} {s t : State} (h : LK base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : LK base rs' s t :=
  ⟨h.keep.mono hr, h.unch⟩

theorem LK.regs {base : Addr} {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : LK base rs s t :=
  ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem LK.vs0 {base : Addr} {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs par0 s t) : LK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this⟩

theorem LK.vs {base : Addr} {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs par s t) : LK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, (Vs.un hdi v).cover (by decide)⟩

/-- What the blocks need. -/
structure Rdy (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KOk base s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 2440

theorem Rdy.lk {base : Addr} {rs : List Reg} {s t : State} (h : Rdy base s) (k : LK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : Rdy base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩

theorem Rdy.ctx {base : Addr} {s : State} (h : Rdy base s) : Ctx par s := ctx_ok h.scr h.r10 h.kok

/-- The `y` of the element in the registers with a sign. -/
theorem sign_ok {s : State} {b : Bool} (h9 : s.gpr .r9 = sg b) {x y : Fin p} (hE : EntR x y s) :
    WP isa (.block (([.vop (.vmovq (yr 10) .r9), prm2 10 10 1 0 1 1] : List Instr) ++ (List.range 9).flatMap fun i => [P384.Avx2.bin .vpxor i i 10, P384.Avx2.sub i i 10])) s fun t =>
      (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ EntRN x (sgn b y) t := by
  rw [WP.block_append_iff]
  refine vmvq (by decide) fun s₁ q1 => vprm (by decide) (by decide) fun s₂ q2 => WP.block_nil ?_
  have m10 : ∀ k < 4, qv s₂ (v 10) k = lsg b k := fun k hk => by
    rw [q2.new k hk]
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl
    · exact q1.new 1 (by decide)
    · exact (q1.new 0 (by decide)).trans h9
    · exact q1.new 1 (by decide)
    · exact q1.new 1 (by decide)
  have key : ∀ n ≤ 9, WP isa (.block ((List.range n).flatMap fun i => [P384.Avx2.bin .vpxor i i 10, P384.Avx2.sub i i 10])) s₂ fun t =>
      (t.gpr = s₂.gpr ∧ t.mem = s₂.mem ∧ t.rd = s₂.rd ∧ t.wr = s₂.wr) ∧ (∀ k < 4, qv t (v 10) k = lsg b k) ∧
        (∀ i < n, ∀ k < 4, qv t (v i) k = (qv s₂ (v i) k ^^^ lsg b k) - lsg b k) ∧ ∀ i, n ≤ i → i < 9 → ∀ k < 4, qv t (v i) k = qv s₂ (v i) k := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, m10, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ _ _ => rfl⟩
    | succ n ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ⟨⟨tg, tm, tr, tw⟩, t10, tl, tn⟩ => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine vxor (d := n) (a := n) (b := 10) (by omega) (by omega) (by decide) fun u q3 => vpsb (d := n) (a := n) (b := 10) (by omega) (by omega) (by decide) fun u' q4 => WP.block_nil ?_
      refine ⟨⟨q4.gpr.trans (q3.gpr.trans tg), q4.mem.trans (q3.mem.trans tm), q4.rd.trans (q3.rd.trans tr), q4.wr.trans (q3.wr.trans tw)⟩,
        fun k hk => by rw [q4.old 10 (by decide) (by omega), q3.old 10 (by decide) (by omega), t10 k hk], fun i hi k hk => ?_,
        fun i hi hi' k hk => by rw [q4.old i (by omega) (by omega), q3.old i (by omega) (by omega), tn i (by omega) hi' k hk]⟩
      by_cases e : i = n
      · subst e
        rw [q4.new k hk, q3.new k hk, q3.old 10 (by decide) (by omega), t10 k hk, tn i (Nat.le_refl _) (by omega) k hk]
      · rw [q4.old i (by omega) e, q3.old i (by omega) e, tl i (by omega) k hk]
  refine WP.mono (key 9 (by decide)) fun t ⟨⟨tg, tm, tr, tw⟩, _, tl, _⟩ => ?_
  refine ⟨⟨tg.trans (q2.gpr.trans q1.gpr), tm.trans (q2.mem.trans q1.mem), tr.trans (q2.rd.trans q1.rd), tw.trans (q2.wr.trans q1.wr)⟩, ?_⟩
  have en (i : Nat) (hi : i < 9) (k : Nat) (hk : k < 4) : (envOf t).v (0 + i) k = ((qv s (v i) k ^^^ lsg b k) - lsg b k).toInt := by
    rw [Nat.zero_add, ← q1.old i (by omega) (by omega) k, ← q2.old i (by omega) (by omega) k, ← tl i hi k hk]; rfl
  have es (i k : Nat) : (envOf s).v (0 + i) k = (qv s (v i) k).toInt := by rw [Nat.zero_add]; rfl
  have same (k : Nat) (hk : k < 4) (h1 : k ≠ 1) {z : Fin p} (h : Hd 0 9 s ⟨0, k, 1⟩ z) : Hd 0 9 t ⟨0, k, 1⟩ z := by
    have e (i : Nat) (hi : i < 9) : (envOf t).v (0 + i) k = (envOf s).v (0 + i) k := by
      rw [en i hi k hk, es]; unfold lsg; rw [ite_eq_right h1]; congr 1; simp
    have h' := (hd_reg (by decide)).1 h
    exact (hd_reg (by decide)).2 ⟨fun j hj => by rw [e j hj]; exact h'.1 j hj, by
      rw [← h'.2]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))⟩
  have neg {m : Nat} [NeZero m] {z : Fin m} (h : Hd 0 9 s ⟨0, 1, 1⟩ z) : Hd 0 9 t ⟨0, 1, 2⟩ (sgn b z) := by
    have h' := (hd_reg (by decide)).1 h
    have bd (i : Nat) (hi : i < 9) := h'.1 i hi
    have e (i : Nat) (hi : i < 9) : (envOf t).v (0 + i) 1 = if b then -(envOf s).v (0 + i) 1 else (envOf s).v (0 + i) 1 := by
      have := bd i hi
      have u0 : un 9 = 2 ^ 58 + 2 ^ 36 := rfl
      have u1 : (1 - X86_64.nn 9) * un 9 = 0 := rfl
      rw [es] at this
      rw [en i hi 1 (by decide), es]; exact sg_sint (by omega) b
    refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [e j hj]; have := bd j hj; have u1 : (1 - X86_64.nn 9) * un 9 = 0 := rfl; have u2 : (2 - X86_64.nn 9) * un 9 = un 9 := rfl; split <;> omega, ?_⟩
    cases b with
    | false => exact (congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))).trans h'.2
    | true =>
      have h1 : nR 9 t 0 1 = 0 + (-1) * nR 9 s 0 1 := by
        have := sumL_lin (fun _ => 0) (fun i => (envOf s).v (0 + i) 1) (-1) (wds 9) (List.range 9)
        refine Eq.trans ?_ this
        exact sumL_congr fun j hj => by rw [e j (List.mem_range.1 hj)]; simp only [ite_true]; omega
      rw [h1, show (0 : Int) + (-1) * nR 9 s 0 1 = 0 - nR 9 s 0 1 by omega, ofI_sub, h'.2, ofI_zero]
      show 0 - z = -z
      grind
  exact entR_of (same 0 (by decide) (by decide) (hE 0 (by decide))) (neg (hE 1 (by decide))) (same 2 (by decide) (by decide) (hE 2 (by decide)))
    (same 3 (by decide) (by decide) (hE 3 (by decide)))

def stO : List Out := [⟨136, 0, [⟨0, 1, false⟩]⟩, ⟨136, 1, [⟨1, 1, false⟩]⟩, ⟨136, 2, [⟨2, 1, false⟩]⟩, ⟨136, 3, [⟨3, 1, false⟩]⟩] ++
  (List.range 7).map fun i => ⟨(accT.getD i .zero).b, (accT.getD i .zero).k, [⟨4 + i, 1, false⟩]⟩
theorem st_chk : linChk par0 9 (ntK 9 0 ++ accT) stO ((List.range 9).map fun i => Vec.avx2.sts 9 SLOTS SE i i) = some () := by decide +kernel

theorem holds_app {m : Nat} [NeZero m] {t : State} {f g : Nat → Fin m} {K : List Ent} (hf : Holds 0 9 t (ntK 9 0) f) (hg : Holds 0 9 t K g) :
    Holds 0 9 t (ntK 9 0 ++ K) fun i => if i < 4 then f i else g (i - 4) := Holds.mk hf hg

theorem st_out {m : Nat} [NeZero m] {t : State} {X : Nat → Fin m} (h : Holds 0 9 t (outK (ntK 9 0 ++ accT) stO 1) (outX X stO)) :
    Holds 0 9 t nyK X ∧ Holds 0 9 t accT fun i => X (4 + i) := by
  have h' : Holds 0 9 t (nyK ++ accT) X := holds_le h (by decide) fun i hi => by
    rcases lt11 (show i < 11 from hi) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact one_term _ _
  exact Holds.app h'

theorem saveE_ok {base : Addr} {s : State} (h : Rdy base s) {b : Bool} (h9 : s.gpr .r9 = sg b) {x y : Fin p} (hE : EntR x y s) {acc : Acc3 p} (hA : AccM s acc) :
    WP isa (.block saveE) s fun t => LK base [] s t ∧ EntN x (sgn b y) t ∧ AccM t acc := by
  unfold saveE
  rw [WP.block_append_iff]
  refine WP.mono (sign_ok h9 hE) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
  have la : LK base [] s a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
  have ra := h.lk la (by simp)
  have Aa : AccM a acc := hA.mem am la.keep (by simp)
  have hc := ctx0_ok ra.scr ra.r10 ra.kok
  refine WP.mono (lin_ok (by decide) hc (holds_app Ea Aa.h) st_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  have vt := r.vs hc.small
  have hs := st_out ht
  exact ⟨la.trans (.vs0 ra.scr.rdi vt), hs.1.congr fun i hi => ite_eq_left (show i < 4 from hi), by rw [vt.gpr]; exact Aa.r15,
    hs.2.congr fun i _ => by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]⟩

/-- `rdx` at the entry of the odd multiple `2 m - 1`. -/
theorem qAddr_ok (s : State) {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8) (hr : s.gpr .r8 = BitVec.ofNat 64 (2 * m - 1)) :
    WP isa (.block qAddr) s fun t => (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (5888 + 288 * (m - 1)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold qAddr
  have e : (BitVec.ofNat 32 TB).signExtend 64 = BitVec.ofNat 64 5888 := by decide
  have e2 : BitVec.ofNat 64 ((BitVec.ofNat 64 (2 * m - 1) >>> 1).toNat * ((288 : BitVec 32).setWidth 64).toNat) = BitVec.ofNat 64 (288 * (m - 1)) := by
    have : ∀ m < 9, 1 ≤ m → BitVec.ofNat 64 ((BitVec.ofNat 64 (2 * m - 1) >>> 1).toNat * ((288 : BitVec 32).setWidth 64).toNat) = BitVec.ofNat 64 (288 * (m - 1)) := by decide
    exact this m (by omega) h1
  xrun [e, hr]
  rw [e2, BitVec.add_comm (BitVec.ofNat 64 (288 * (m - 1))), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 5888]

section
variable {base : Addr}

/-- The limbs of the entry's last lane zero but the first. -/
theorem zl_ok {s : State} (hs : Scr s base 8192) (hax : s.gpr .rax = 0) : ∀ n ≤ 8,
    WP isa (.block ((List.range n).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax)) s fun t =>
      (∀ i < n, word t.mem base (3352 + 32 * (i + 1)) = 0) ∧
        Unch base ((List.range n).map fun i => (3352 + 32 * (i + 1), 8)) s.mem t.mem ∧ KeepRegs [] s t
  | 0, _ => WP.block_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero i), Unch.refl _ _ _, ⟨fun _ _ => rfl, rfl, rfl⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (zl_ok hs hax n (by omega)) fun t ⟨z, U, k⟩ => ?_
    have hw := hs.nowrap
    have st := hs.of_keepRegs k (by simp)
    have e : t.ea (sc (SLOTS + 32 * (n + 1) + 24)) = base + BitVec.ofNat 64 (3352 + 32 * (n + 1)) := by
      rw [ea_sc, st.rdi]; unfold SLOTS off; congr 2; omega
    have w := in_wr st (d := 3352 + 32 * (n + 1)) (n := 8) (by omega) (by decide)
    refine WP.block_cons_iff.2 ⟨{ t with mem := t.mem.writeW (base + BitVec.ofNat 64 (3352 + 32 * (n + 1))) (t.gpr .rax) }, by
      simp only [exec, e, State.store64, w, ite_true], WP.block_nil ?_⟩
    have U' : Unch base [(3352 + 32 * (n + 1), 8)] t.mem (t.mem.writeW (base + BitVec.ofNat 64 (3352 + 32 * (n + 1))) (t.gpr .rax)) :=
      (writeW_outside t.mem base _ (by omega)).unch
    refine ⟨fun i hi => ?_, by rw [List.map_append]; exact U.trans U', k.trans ⟨fun _ _ => rfl, rfl, rfl⟩⟩
    by_cases h : i = n
    · subst h
      rw [word_writeW_self, k.gpr _ (by simp), hax]
    · rw [U'.word (by simp; omega) (by omega), z i (by omega)]

/-- The element 1. -/
theorem ment_one {m : Nat} [NeZero m] {M : Mem} {o : Nat} (h0 : word M base o = 1) (h : ∀ i < 8, word M base (o + 32 * (i + 1)) = 0) : MEnt 9 base M o 1 (1 : Fin m) := by
  have e (j : Nat) (hj : j < 9) : (word M base (o + 32 * j)).toInt = if j = 0 then 1 else 0 := by
    cases j with
    | zero => rw [Nat.mul_zero, Nat.add_zero, h0]; rfl
    | succ j => rw [h j (by omega)]; rfl
  refine ⟨fun j hj => by rw [e j hj]; split <;> decide, ?_⟩
  rw [show numL (fun j => (word M base (o + 32 * j)).toInt) 9 = numL (fun j => if j = 0 then 1 else 0) 9 from sumL_congr fun j hj => e j (List.mem_range.1 hj),
    show numL (fun j => if j = 0 then 1 else 0) 9 = ((1 : Nat) : Int) by decide, ofI_natCast]
  rfl

/-- The entry in its slot also in the registers, for the first of the points. -/
theorem fstN_chk : linChk par 9 nyK fstO getE = some () := by decide +kernel
theorem getN_ok {s : State} (hc : Ctx par s) {x y : Fin p} (hH : Holds 0 9 s nyK (xyX x y)) :
    WP isa (.block getE) s fun t => Vs par s t ∧ Holds 0 9 t (ntK 9 0 ++ ntK 9 136) fun i => xyX x y (if i < 4 then i else i - 4) :=
  WP.mono (lin_ok (by decide) hc hH fstN_chk) fun t ⟨⟨_, r⟩, h⟩ => ⟨r.vs hc.small, holds_le h (by decide) fun i hi => by
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact one_term _ _⟩

theorem holds_xy {m : Nat} [NeZero m] {t : State} {x y : Fin m} (h0 : Hd 0 9 t ⟨136, 0, 1⟩ x) (h1 : Hd 0 9 t ⟨136, 1, 2⟩ y) (h2 : Hd 0 9 t ⟨136, 2, 1⟩ (0 : Fin m))
    (h3 : Hd 0 9 t ⟨136, 3, 1⟩ (1 : Fin m)) : Holds 0 9 t nyK (xyX x y) := by
  intro i hi
  rcases VG.X86_64.cases4 hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem jset_ok {s : State} (h : Rdy base s) {x y : Fin p} (hE : EntN x y s) :
    WP isa jset.inline s fun t => LK base [.rax, .r15] s t ∧ t.gpr .r15 = 1 ∧ Holds 0 9 t accK (accX x y 1) := by
  have hn := h.scr.nowrap
  have e0 : jset.inline = .seq (.block ((([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ (((List.range 8).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax) ++
    (([.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax] : List Instr) ++ getE)))))
    (.seq (.block (sqrSplit ++ sqrTiles)) (.block (set1 9 SLOTS .avx2 ++ (([.mov32 .r15 (.imm 1)] : List Instr) ++ load 9 SLOTS)))) := by
    simp only [jset, Code.inline, List.append_assoc]; rfl
  rw [e0]
  apply WP.seq
  rw [WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := h.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zl_ok sa ax 8 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (one_ok sb) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((3352, 8) :: (List.range 8).map fun i => (3352 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have hW : ∀ w ∈ ((3352, 8) :: (List.range 8).map fun i => (3352 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 3328 ≤ w.1 ∧ w.1 + w.2 ≤ 3616 := by decide
  have kl (l : Nat) (hl : l < 3) {u : Nat} {z : Fin p} (h' : Hd 0 9 s ⟨136, l, u⟩ z) : Hd 0 9 c ⟨136, l, u⟩ z :=
    hd_unch h.scr.rdi sc'.rdi U ⟨(by decide : 32 ≤ 136), (by decide : 136 + 9 ≤ 2 ^ 20), (by dsimp only; omega)⟩ (fun w hw j hj => by
      have := hW w hw; dsimp only; omega) h'
  have Hc : Holds 0 9 c nyK (xyX x y) := by
    have e2 := hE 2 (by decide)
    rw [(eX23 x y).1] at e2
    exact holds_xy (kl 0 (by decide) (hE 0 (by decide))) (kl 1 (by decide) (hE 1 (by decide))) (kl 2 (by decide) e2)
      ((ment_hd sc'.rdi (by decide)).2 (ment_one c3 fun i hi => by rw [Uc.word (by simp; omega) (by omega)]; exact zb i hi))
  have lc : LK base [.rax] s c := ⟨(ka.trans (kb.mono (by simp))).trans kc, U.cover fun w hw => ⟨_, List.mem_singleton.2 rfl, by
    have := hW w hw; dsimp only; omega⟩⟩
  have rc := h.lk lc (by decide)
  refine WP.mono (getN_ok rc.ctx Hc) fun f ⟨vf, hf⟩ => ?_
  have lf : LK base [.rax] s f := lc.trans (.vs rc.scr.rdi vf)
  have rf := h.lk lf (by decide)
  refine WP.seq (WP.mono (WP.seq_iff.1 (pts.set_ok rf.ctx hf)) fun g hg => ?_)
  rw [WP.block_append_iff]
  refine WP.mono hg fun i ⟨vi, _, hi⟩ => ?_
  have h15 : WP isa (.block [.mov32 .r15 (.imm 1)]) i fun t => (t.gpr .r15 = 1 ∧ t.mem = i.mem) ∧ KeepRegs [.r15] i t := by
    refine wpk _ ?_ rfl
    xrun []
  rw [WP.block_append_iff]
  refine WP.mono (vk rfl h15) fun t ⟨⟨⟨t15, tm⟩, kt⟩, tv⟩ => ?_
  have lt : LK base [.rax, .r15] s t := ((lf.mono (by decide)).trans (.vs rf.scr.rdi vi)).trans ((LK.regs kt tm).mono (by decide))
  have rt := h.lk lt (by decide)
  exact WP.mono (pts.load_ok rt.ctx (holds_vk tv tm (kt.gpr _ (by decide)) hi)) fun u ⟨vu, _, Hu⟩ =>
    ⟨lt.trans (.vs rt.scr.rdi vu), by rw [vu.gpr]; exact t15, Hu⟩

theorem add_in' {m : Nat} [NeZero m] {t : State} {X Y Z x y : Fin m} {f : Nat → Fin m} (hA : Holds 0 9 t accT fun i => accX X Y Z (i + 4)) (hE : Holds 0 9 t nyK f)
    (h0 : f 0 = x) (h1 : f 1 = y) (h2 : f 2 = 0) (h3 : f 3 = 0) : Holds 0 9 t (entK 9 136) (addX X Y Z x y) := by
  subst h0 h1
  intro i hi
  rcases lt11 (show i < 11 from hi) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hA 0 (by decide)
  · exact hA 1 (by decide)
  · exact hA 2 (by decide)
  · exact hA 3 (by decide)
  · exact hA 4 (by decide)
  · exact hA 5 (by decide)
  · exact hA 6 (by decide)
  · exact hE 0 (by decide)
  · exact hE 1 (by decide)
  · exact (by have := hE 2 (by decide); rw [h2] at this; exact this)
  · exact (by have := hE 3 (by decide); rw [h3] at this; exact this)

theorem addOrSet_ok {s : State} (h : Rdy base s) {x y : Fin p} (hE : EntN x y s) {acc : Acc3 p} (hA : AccM s acc) :
    WP isa addOrSet.inline s fun t => LK base [.rax, .r15] s t ∧ AccR t (accAdd x y acc) := by
  have e0 : addOrSet.inline = .seq (.block [.alu .test .r15 (.reg .r15)]) (.ite .e jset.inline addC) := rfl
  rw [e0]
  apply WP.seq
  have ht : WP isa (.block [.alu .test .r15 (.reg .r15)]) s fun t => (t.zf = some (decide (s.gpr .r15 = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [] s t := by
    refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨⟨?_, rfl⟩, ⟨fun _ _ => rfl, rfl, rfl⟩⟩⟩
    show some ((s.gpr .r15 &&& s.gpr .r15) == 0) = _
    rw [BitVec.and_self]; rfl
  refine WP.mono (vk rfl ht) fun a ⟨⟨⟨az, am⟩, ka⟩, av⟩ => ?_
  have la : LK base [.rax, .r15] s a := (LK.regs ka am).mono (by decide)
  have ra := h.lk la (by decide)
  have Ea : EntN x y a := holds_vk av am (ka.gpr _ (by decide)) hE
  cases acc with
  | none =>
    refine WP.ite true (by show a.zf = _; rw [az, hA.r15]; rfl) (fun _ => ?_) (fun h => nomatch h)
    exact WP.mono (jset_ok ra Ea) fun b ⟨lb, b15, hb⟩ => ⟨la.trans lb, b15, hb⟩
  | some c =>
    obtain ⟨X, Y, Z⟩ := c
    refine WP.ite false (by show a.zf = _; rw [az, hA.r15]; rfl) (fun h => nomatch h) (fun _ => ?_)
    have Ha := holds_vk av am (ka.gpr _ (by decide)) hA.h
    refine WP.mono (pts.add_ok ra.ctx (add_in' Ha Ea rfl rfl (eX23 x y).1 (eX23 x y).2) rfl rfl rfl rfl rfl) fun b ⟨vb, _, hb⟩ => ⟨la.trans (.vs ra.scr.rdi vb), ?_, hb⟩
    rw [vb.gpr, ka.gpr _ (by decide)]; exact hA.r15

theorem accDbl_ok {s : State} (h : Rdy base s) {acc : Acc3 p} (hA : AccR s acc) :
    WP isa dbl.inline s fun t => LK base [] s t ∧ AccR t (accDbl acc) := by
  show WP isa dblC s _
  cases acc with
  | none =>
    exact WP.mono (pts.dbl_ok (X := 0) (Y := 0) (Z := 0) h.ctx hA.h (X' := 0) (Y' := 0) (Z' := 0) (by grind -lia) (by grind -lia) (by grind -lia)) fun t ⟨v, _, ht⟩ =>
      ⟨.vs h.scr.rdi v, by rw [v.gpr]; exact hA.r15, ht⟩
  | some c =>
    obtain ⟨X, Y, Z⟩ := c
    exact WP.mono (pts.dbl_ok h.ctx hA.h rfl rfl rfl) fun t ⟨v, _, ht⟩ => ⟨.vs h.scr.rdi v, by rw [v.gpr]; exact hA.r15, ht⟩

end

/-! ## Digits -/

open VG.Impl.Weierstrass.X86_64 (Joint.Cfg)
open VG.Impl.Weierstrass.X86_64
open VG.Proof.X25519.X86_64 (Keeps)

/-- The table of `Q`'s odd multiples holds the points `Tq`. -/
def TabQ (base : Addr) (Tq : Nat → Fin p × Fin p) (m : Mem) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 8 → ∀ k < 4, MEnt 9 base m (5888 + 288 * (i - 1) + 8 * k) 1 (eX (Tq i).1 (Tq i).2 k)

theorem TabQ.unch {base : Addr} {Tq : Nat → Fin p × Fin p} {m m' : Mem} (h : TabQ base Tq m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 5888 ∨ 8192 ≤ w.1) : TabQ base Tq m' := fun i h1 h8 k hk => (h i h1 h8 k hk).congr fun j hj =>
  hU.word (fun w hw => (hW w hw).elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))) (by omega)

/-- What the loop reads: that, and the table of `Q`'s multiples, and the scalars, which it leaves. -/
structure JCore (c : Joint.Cfg) (base T : Addr) (a b u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p) (E : Nat → Fe Cv) (s : State) : Prop extends JIn c base T 16384 u v Q row E s where
  tab : TabQ base Tq s.mem
  su : wordsVal s.mem base a 9 = u
  sv : wordsVal s.mem base b 9 = v

section
variable {c : Joint.Cfg} {base T : Addr} {a b u v : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {Tq : Nat → Fin p × Fin p} {E : Nat → Fe Cv}

theorem JCore.lk (hL : JLay c a b) {s t : State} (h : JCore c base T a b u v Q row Tq E s) {rs : List Reg} (k : LK base rs s t)
    (hr : .rdi ∉ rs) (hs : t.syms = s.syms) : JCore c base T a b u v Q row Tq E t := by
  have U : Unch base jlW s.mem t.mem := k.unch.cover (by decide)
  have wv (x : Nat) (hx : x ∈ [a, b]) : wordsVal t.mem base x 9 = wordsVal s.mem base x 9 :=
    U.wordsVal (fun w hw => by have := hL.sc x hx; cases List.mem_singleton.1 hw; dsimp only; omega) (by have := hL.sc x hx; omega)
  exact ⟨h.toJIn.unch hL.ap (h.field.scr.of_keepRegs k.keep hr) k.keep.rd k.keep.wr U hs, h.tab.unch k.unch (by decide),
    (wv a (by simp)).trans h.su, (wv b (by simp)).trans h.sv⟩

/-- A digit of `Q`'s scalar. -/
theorem qPass_ok {add : Prog isa} (hadd : add.inline = addOrSet.inline) (hL : JLay c a b) {s : State} (h : Rdy base s)
    (hc : JCore c base T a b u v Q row Tq E s) {j : Nat} (hj : j < 522) (hb : s.gpr .rbx = BitVec.ofNat 64 j) {acc : Acc3 p} (hA : AccR s acc) :
    WP isa (qPass c add).inline s fun t => LK base pR s t ∧ AccR t (qNext Tq v j acc) := by
  have hn := hL.n
  have e0 : (qPass c add).inline = .seq (.block (Impl.Weierstrass.X86_64.Naf.digitRead c.K)) (.ite .e (.block [])
    (.seq (.block (signMag 8 ++ (qAddr ++ (qEnt ++ saveE)))) addOrSet.inline)) := by
    rw [← hadd]; simp only [qPass, Code.inline, List.append_assoc]
  rw [e0]
  apply WP.seq
  have hbytes : c.K.bits + j < 16384 := by
    have := (hL.ap.bits (c.K.bits, 64 * c.K.M.n + 1) (by simp)).2
    rw [hn] at this
    dsimp only at this
    omega
  refine WP.mono (Fe48.X86_64.vk rfl (nafRead_ok hc.field.scr hbytes hb (hc.input.peer j (by rw [hn]; omega)))) fun x ⟨⟨x8, xz, kx⟩, xv⟩ => ?_
  have kx' : KeepRegs [.r8] s x := Keeps.regs kx
  have lx : LK base pR s x := (LK.regs kx' kx.2.1).mono (by decide)
  have rx := h.lk lx (by decide)
  have Ax := hA.vk xv kx.2.1 kx' (by decide)
  refine WP.ite (decide (FastNaf.byte 5 v j = 0)) xz (fun hz0 => ?_) (fun hnz => ?_)
  · refine WP.block_nil ⟨lx, ?_⟩
    unfold qNext; rw [ite_eq_left (of_decide_eq_true hz0)]; exact Ax
  · have hnz' : ¬FastNaf.byte 5 v j = 0 := of_decide_eq_false hnz
    have hmag : FastNaf.magnitude 5 v j ≠ 0 := fun he => hnz' ((FastNaf.byte_zero_iff 5 v j).mpr he)
    have hl := FastNaf.magnitude_le (Or.inl rfl) v j
    have ho := (FastNaf.magnitude_odd_or_zero 5 v j).resolve_left hmag
    have sm := mag_ok 5 v j (Or.inl rfl) x8
    unfold qNext; rw [ite_eq_right hnz']
    generalize FastNaf.magnitude 5 v j = M at *
    generalize FastNaf.negative 5 v j = N at *
    obtain ⟨m, hm⟩ : ∃ m, m = (M + 1) / 2 := ⟨_, rfl⟩
    have hM : M = 2 * m - 1 := by omega
    rw [← hm]
    apply WP.seq
    rw [WP.block_append_iff]
    refine WP.mono sm fun y ⟨⟨⟨y8, y9⟩, ym⟩, ky⟩ => ?_
    have ly : LK base pR x y := (LK.regs ky ym).mono (by decide)
    have ry := rx.lk ly (by decide)
    have Ay := Ax.sl.mem ym ky (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (qAddr_ok y (m := m) (by omega) (by omega) (by rw [y8, hM])) fun d ⟨⟨dd, dm⟩, kd⟩ => ?_
    have ld : LK base pR y d := (LK.regs kd dm).mono (by decide)
    have rd := ry.lk ld (by decide)
    have Ad := Ay.mem dm kd (by decide)
    rw [ry.scr.rdi] at dd
    have dms : d.mem = s.mem := dm.trans (ym.trans kx.2.1)
    rw [WP.block_append_iff]
    refine WP.mono (qEnt_ok rd.scr (o := 5888 + 288 * (m - 1)) (by omega) dd (x := (Tq m).1) (y := (Tq m).2) (by rw [dms]; exact hc.tab m (by omega) (by omega)))
      fun e ⟨⟨eg, em', er, ew⟩, He⟩ => ?_
    have le : LK base [] d e := .regs ⟨fun r _ => by rw [eg], er, ew⟩ em'
    have re := rd.lk le (by decide)
    refine WP.mono (saveE_ok re (b := N) (by rw [eg, kd.gpr _ (by decide)]; exact y9) He (Ad.mem em' le.keep (by decide))) fun f ⟨lf, Ef, Af⟩ => ?_
    have rf := re.lk lf (by decide)
    refine WP.mono (addOrSet_ok rf Ef Af) fun t ⟨lt, At⟩ => ⟨?_, At⟩
    exact ((((lx.trans ly).trans ld).trans (le.mono (by simp))).trans (lf.mono (by simp))).trans (lt.mono (by decide))

/-- A digit of the generator's scalar. -/
theorem gPass_ok {add : Prog isa} (hadd : add.inline = addOrSet.inline) (hL : JLay c a b) {s : State} (h : Rdy base s)
    (hc : JCore c base T a b u v Q row Tq E s) {j : Nat} (hj : j < 522) (hb : s.gpr .rbx = BitVec.ofNat 64 j) {acc : Acc3 p} (hA : AccR s acc) :
    WP isa (gPass c add).inline s fun t => LK base pR s t ∧ AccR t (gNext 9 (gTab p c row) u j acc) := by
  have hn := hL.n
  have h9 := hL.g9
  have e0 : (gPass c add).inline = .seq (.block (Impl.Weierstrass.X86_64.Joint.fixedRead c)) (.ite .e (.block [])
    (.seq (.block (signMag 16 ++ (Impl.Weierstrass.X86_64.Joint.fixedAddress c.K.M.n c.tsym true ++ (gEnt ++ saveE)))) addOrSet.inline)) := by
    rw [← hadd]; simp only [gPass, Code.inline, List.append_assoc]
  rw [e0]
  apply WP.seq
  refine WP.mono_syms (Fe48.X86_64.vk (by rw [Impl.Weierstrass.X86_64.Joint.fixedRead, ite_eq_left h9]; rfl) (gRead_ok hL hc.field.scr hc.toJIn hj hb)) fun x ⟨⟨x8, xz, kx⟩, xv⟩ sx => ?_
  have kx' : KeepRegs [.r8] s x := Keeps.regs kx
  have lx : LK base pR s x := (LK.regs kx' kx.2.1).mono (by decide)
  have rx := h.lk lx (by decide)
  have Ax := hA.vk xv kx.2.1 kx' (by decide)
  refine WP.ite (decide (FastNaf.magnitude 9 u j = 0)) xz (fun hz0 => ?_) (fun hnz => ?_)
  · refine WP.block_nil ⟨lx, ?_⟩
    unfold gNext; rw [ite_eq_left (of_decide_eq_true hz0)]; exact Ax
  · have hmag : ¬FastNaf.magnitude 9 u j = 0 := of_decide_eq_false hnz
    have e9 : FastNaf.magnitude 9 u j = FastNaf9.magnitude u j := by
      simp only [FastNaf.magnitude, FastNaf.ne_9_7, ↓reduceIte]
    have hl : FastNaf.magnitude 9 u j ≤ 255 := by rw [e9]; exact FastNaf9.magnitude_le u j
    have ho : FastNaf.magnitude 9 u j % 2 = 1 := by
      rw [e9] at hmag ⊢; exact (FastNaf9.magnitude_odd_or_zero u j).resolve_left hmag
    have em : (if (FastNaf.word u j).toNat < 256 then (FastNaf.word u j).toNat else 65536 - (FastNaf.word u j).toNat) = FastNaf.magnitude 9 u j := by
      rw [e9]; exact FastNaf9.word_magnitude u j
    have en : decide (256 ≤ (FastNaf.word u j).toNat) = FastNaf.negative 9 u j := by
      simp only [FastNaf.negative, FastNaf.ne_9_7, ↓reduceIte]; exact FastNaf9.word_negative u j
    have h16 := (FastNaf.word u j).isLt
    have e8 : (x.gpr .r8).toNat = (FastNaf.word u j).toNat := by rw [x8, BitVec.toNat_setWidth]; omega
    have sm := signMag_ok (Or.inr rfl) x (by rw [e8]; exact h16)
    have t1 : (if (FastNaf.word u j).toNat < 2 ^ (16 - 1) then (FastNaf.word u j).toNat else 2 ^ 16 - (FastNaf.word u j).toNat) = FastNaf.magnitude 9 u j := by
      rw [← em] at hl ⊢; split at hl <;> rename_i h1
      · rw [ite_eq_left (by omega), ite_eq_left h1]
      · rw [ite_eq_right (by omega), ite_eq_right h1]
    have t2 : decide (2 ^ (16 - 1) ≤ (FastNaf.word u j).toNat) = FastNaf.negative 9 u j := by
      rw [← en, decide_eq_decide]; rw [← em] at hl; split at hl <;> omega
    rw [e8, t1, t2] at sm
    have ht : jointGTop c = 255 := by rw [jointGTop, ite_eq_left h9]
    have hrow := hc.input.external (FastNaf.magnitude 9 u j) (by omega) (by omega) ho
    rw [show (c.gw == 9) = true by rw [h9]; rfl] at hrow
    have hk : gIdx true (FastNaf.magnitude 9 u j) ≤ 128 := by simp only [gIdx, ↓reduceIte]; omega
    have hcan := row.canonical (FastNaf.magnitude 9 u j) (by omega) (by omega) ho
    unfold gNext; rw [ite_eq_right hmag]
    generalize FastNaf.magnitude 9 u j = M at *
    generalize FastNaf.negative 9 u j = N at *
    apply WP.seq
    rw [WP.block_append_iff]
    refine WP.mono_syms sm fun y ⟨⟨⟨y8, y9⟩, ym⟩, ky⟩ sy => ?_
    have ly : LK base pR x y := (LK.regs ky ym).mono (by decide)
    have ry := rx.lk ly (by decide)
    have Ay := Ax.sl.mem ym ky (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (jointFixedAddress_ok (s := y) (n := c.K.M.n) (T := T) (tsym := c.tsym) (a := M) (by omega) (by omega) (by omega) (fun _ => ho) y8
      (by rw [sy, sx]; exact hrow.symbol)) fun d ⟨dd, kd'⟩ => ?_
    have kd : KeepRegs [.rax, .rcx, .rdx] y d := Keeps.regs kd'
    have dm := kd'.2.1
    have ld : LK base pR y d := (LK.regs kd dm).mono (by decide)
    have rd := ry.lk ld (by decide)
    have Ad := Ay.mem dm kd (by decide)
    have dms : d.mem = s.mem := dm.trans (ym.trans kx.2.1)
    have drd : d.rd ++ d.wr = s.rd ++ s.wr := by rw [kd.rd, kd.wr, ky.rd, ky.wr, kx'.rd, kx'.wr]
    rw [WP.block_append_iff]
    obtain ⟨xv, yv⟩ : wordsVal s.mem (off T (144 * (gIdx true M - 1))) 0 9 = row.x M ∧ wordsVal s.mem (off T (144 * (gIdx true M - 1))) 72 9 = row.y M := by
      have : ∀ n x y, n = 9 → wordsVal s.mem (off T (16 * n * (gIdx true M - 1))) 0 n = x → wordsVal s.mem (off T (16 * n * (gIdx true M - 1))) (8 * n) n = y →
          wordsVal s.mem (off T (144 * (gIdx true M - 1))) 0 9 = x ∧ wordsVal s.mem (off T (144 * (gIdx true M - 1))) 72 9 = y := by
        intro n x y h h1 h2; subst h; exact ⟨h1, h2⟩
      exact this _ _ _ hn hrow.xval hrow.yval
    rw [hn] at dd
    refine WP.mono (gEnt_ok (by rw [dd, dms, xv]; exact Nat.lt_trans hcan.1 p_lt) (by rw [dd, dms, yv]; exact Nat.lt_trans hcan.2 p_lt) (fun o ho' => by
      obtain ⟨r, hr, hreg⟩ := hc.gtab.1
      rw [hn, ht] at hreg
      rw [dd, drd, off, Offset.add_add]
      exact ⟨r, hr, Region.contains_off hreg (by omega)⟩)) fun e ⟨⟨eg, em', er, ew⟩, He⟩ => ?_
    rw [dd, dms, xv, yv] at He
    have le : LK base [] d e := .regs ⟨fun r _ => by rw [eg], er, ew⟩ em'
    have re := rd.lk le (by decide)
    refine WP.mono (saveE_ok re (b := N) (by rw [eg, kd.gpr _ (by decide)]; exact y9) He (Ad.mem em' le.keep (by decide))) fun f ⟨lf, Ef, Af⟩ => ?_
    have rf := re.lk lf (by decide)
    refine WP.mono (addOrSet_ok rf Ef Af) fun t ⟨lt, At⟩ => ⟨?_, ?_⟩
    · exact ((((lx.trans ly).trans ld).trans (le.mono (by simp))).trans (lf.mono (by simp))).trans (lt.mono (by decide))
    · have e9 : gTab p c row M = (toM p (2 ^ (64 * 9)) (row.x M), toM p (2 ^ (64 * 9)) (row.y M)) := by
        have : ∀ n x y, n = 9 → (toM p (2 ^ (64 * n)) x, toM p (2 ^ (64 * n)) y) = (toM p (2 ^ (64 * 9)) x, toM p (2 ^ (64 * 9)) y) := fun n x y h => by rw [h]
        exact this _ _ _ hn
      rw [e9]; exact At

end

/-! ### The loop -/

/-- The loop's invariant before digit `j - 1`. -/
structure JInv (c : Joint.Cfg) (base T : Addr) (a b u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p) (E : Nat → Fe Cv) (j : Nat) (acc : Acc3 p) (t : State) : Prop where
  rdy : Rdy base t
  core : JCore c base T a b u v Q row Tq E t
  acc : AccR t acc
  rbx : t.gpr .rbx = BitVec.ofNat 64 j

section
variable {c : Joint.Cfg} {base T : Addr} {a b u v : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {Tq : Nat → Fin p × Fin p} {E : Nat → Fe Cv}

theorem JInv.lk (hL : JLay c a b) {j j' : Nat} {acc acc' : Acc3 p} {s t : State} (h : JInv c base T a b u v Q row Tq E j acc s) {rs : List Reg}
    (k : LK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) (hs : t.syms = s.syms) (hA : AccR t acc') (hb : t.gpr .rbx = BitVec.ofNat 64 j') :
    JInv c base T a b u v Q row Tq E j' acc' t := ⟨h.rdy.lk k hr, h.core.lk hL k hr.1 hs, hA, hb⟩

/-- A digit of both scalars. -/
theorem jstep_ok {add : Prog isa} (hadd : add.inline = addOrSet.inline) (hL : JLay c a b) {s : State} {j : Nat} (hj : j < 522) {acc : Acc3 p}
    (h : JInv c base T a b u v Q row Tq E (j + 1) acc s) : WP isa (jstep c add).inline s fun t =>
      (JInv c base T a b u v Q row Tq E j (stepAcc 9 (gTab p c row) Tq u v j acc) t ∧ t.zf = some (decide (j = 0))) ∧ LK base (.rbx :: pR) s t := by
  have hr : .rdi ∉ .rbx :: pR ∧ .r10 ∉ .rbx :: pR := by decide
  apply WP.seq
  refine WP.mono_syms (Fe48.X86_64.vk rfl (decRbx_ok s (by omega) (by omega) h.rbx)) fun x ⟨⟨xb, kx⟩, xv⟩ sx => ?_
  have lx : LK base (.rbx :: pR) s x := (LK.regs (Keeps.regs kx) kx.2.1).mono (by decide)
  have ix := h.lk hL lx hr sx (h.acc.vk xv kx.2.1 (Keeps.regs kx) (by decide)) xb
  apply WP.seq
  refine WP.mono_syms (accDbl_ok ix.rdy ix.acc) fun y ⟨ly, Ay⟩ sy => ?_
  have iy := ix.lk hL ly (by simp) sy Ay ((ly.keep.gpr .rbx (by simp)).trans xb)
  apply WP.seq
  refine WP.mono_syms (qPass_ok hadd hL iy.rdy iy.core hj iy.rbx iy.acc) fun d ⟨ld, Ad⟩ sd => ?_
  have id := iy.lk hL ld (by decide) sd Ad ((ld.keep.gpr .rbx (by decide)).trans iy.rbx)
  apply WP.seq
  refine WP.mono_syms (gPass_ok hadd hL id.rdy id.core hj id.rbx id.acc) fun e ⟨le, Ae⟩ se => ?_
  have ie := id.lk hL le (by decide) se Ae ((le.keep.gpr .rbx (by decide)).trans id.rbx)
  refine WP.mono_syms (Fe48.X86_64.vk rfl (testRbx_ok e (by omega) ie.rbx)) fun f ⟨⟨fz, kf⟩, fv⟩ sf => ?_
  have lf : LK base [] e f := LK.regs (Keeps.regs kf) kf.2.1
  refine ⟨⟨ie.lk hL lf (by simp) sf (ie.acc.vk fv kf.2.1 (Keeps.regs kf) (by simp)) ((kf.1 .rbx (by simp)).trans ie.rbx), fz⟩, ?_⟩
  exact (((lx.trans (ly.mono (by simp))).trans (ld.mono (by decide))).trans (le.mono (by decide))).trans (lf.mono (by simp))

/-- All the digits. -/
theorem jloop_ok {add : Prog isa} (hadd : add.inline = addOrSet.inline) (hL : JLay c a b) {s : State} (h : JInv c base T a b u v Q row Tq E 522 none s) :
    WP isa (Code.loop (jstep c add) .ne).inline s fun t =>
      JInv c base T a b u v Q row Tq E 0 (accN 522 9 (gTab p c row) Tq u v 0) t ∧ LK base (.rbx :: pR) s t := by
  refine dloop_ok (N := 522) (I := fun j t => JInv c base T a b u v Q row Tq E j (accN 522 9 (gTab p c row) Tq u v j) t ∧ LK base (.rbx :: pR) s t) (by decide)
    (fun j hj t ⟨hI, hk⟩ => ?_) ⟨by rw [accN_top]; exact h, LK.refl _ _ _⟩
  refine WP.mono (jstep_ok hadd hL hj hI) fun t' ⟨⟨I', z⟩, k'⟩ => ?_
  rw [accN_step (gTab p c row) Tq u v hj] at I'
  exact ⟨⟨I', hk.trans k'⟩, z⟩

/-! ### What is around the loop -/

def zeroJ : List Out := accK.map fun e => ⟨e.b, e.k, []⟩

theorem zeroA_chk : linChk par0 9 [] zeroJ (zeroA ++ load 9 SLOTS) = some () := by decide +kernel

theorem accX_zero {m : Nat} [NeZero m] (i : Nat) : accX (0 : Fin m) 0 0 i = 0 := by
  unfold accX
  split <;> grind -lia

theorem zero_acc {m : Nat} [NeZero m] {t : State} {x : Nat → Fin m} (h : Holds 0 9 t (outK [] zeroJ 1) (outX x zeroJ)) : Holds 0 9 t accK (accX (0 : Fin m) 0 0) :=
  holds_le h (by decide) fun i hi => by
    rw [accX_zero]
    rcases lt11 (show i < 11 from hi) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The accumulator with no point yet, the counter and the pointer to the constants. -/
theorem jinit_ok (hL : JLay c a b) {s : State} (h : JCore c base T a b u v Q row Tq E s) (h8 : Scr s base 8192) (hk : KOk base s.mem) :
    WP isa (.block jinit) s fun t => JInv c base T a b u v Q row Tq E 522 none t ∧ Unch base lW s.mem t.mem := by
  unfold jinit
  refine WP.mono_syms (Q := fun t => (Rdy base t ∧ AccR t none ∧ t.gpr .rbx = BitVec.ofNat 64 522) ∧ LK base [.r10, .r15, .rbx] s t) ?_
    fun t ⟨⟨r, A, x⟩, k⟩ st => ⟨⟨r, h.lk hL k (by decide) st, A, x⟩, k.unch⟩
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (r10K_ok s) fun x ⟨⟨x10, xm⟩, kx⟩ => ?_
  have lx : LK base [.r10] s x := .regs kx xm
  have scx := h8.of_keepRegs kx (by decide)
  rw [h8.rdi] at x10
  have hc := ctx0_ok scx x10 (by rw [xm]; exact hk)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (lin_ok (m := p) (x := fun i => eX (tmv Cv 9 base s 0) (tmv Cv 9 base s 0) (i + 2)) (by decide) hc (fun i (hi : i < ([] : List Ent).length) => absurd hi (Nat.not_lt_zero i)) zeroA_chk)
    fun d ⟨⟨_, rd⟩, hd⟩ => ?_
  have ld : LK base [] x d := .vs0 scx.rdi (rd.vs hc.small)
  refine WP.mono (Fe48.X86_64.vk rfl (ctr_ok d (N := 522) (by decide))) fun t ⟨⟨⟨⟨t15, tb⟩, tm⟩, kt⟩, tv⟩ => ?_
  have lt : LK base [.r15, .rbx] d t := .regs kt tm
  have l : LK base [.r10, .r15, .rbx] s t := ((lx.mono (by simp)).trans (ld.mono (by simp))).trans (lt.mono (by simp))
  refine ⟨⟨⟨h8.of_keepRegs l.keep (by decide), hk.unch l.unch (by decide), ?_⟩, ⟨t15, holds_vk tv tm (kt.gpr _ (by decide)) (zero_acc hd)⟩, tb⟩, l⟩
  rw [lt.keep.gpr _ (by decide), ld.keep.gpr _ (by simp)]; exact x10

end

/-! ## The whole of the joint multiplication

`jwindow` leaves `[u]G + [v]Q` in `R` (`jwindow_ok`), and two runs of it from equal scalars and
points take the same branches and addresses (`jwindow_relCT`), given the taint checks of its parts (`JChecks`). -/

section
variable {c : Joint.Cfg} {M : Impl.Mont.Mod} {base T : Addr} {a b u v : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv}

/-- With the table of `Q`'s odd multiples. -/
structure JTb (c : Joint.Cfg) (base T : Addr) (u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (s : State) : Prop where
  st : JS c base T 3016 3088 u v row E s
  tab : TabQ base (qTab Q) s.mem
  kok : KOk base s.mem

theorem tabQ_of (hC : Law Cv) (h1 : (1 : Fe Cv) ≠ 0) {m : Mem} (h : ∀ i < 8, EntA base Q m i) : TabQ base (qTab Q) m ∧ QPts (qTab Q) Q := by
  have key (i : Nat) (h1' : 1 ≤ i) (h8 : i ≤ 8) : InvJ Cv (qTab Q i).1 (qTab Q i).2 1 (mul (2 * i - 1) Q) ∧
      ∀ k < 4, MEnt 9 base m (5888 + 288 * (i - 1) + 8 * k) 1 (eX (qTab Q i).1 (qTab Q i).2 k) := by
    obtain ⟨x, y, hi, he⟩ := h (i - 1) (by omega)
    rw [show 2 * (i - 1) + 1 = 2 * i - 1 by omega] at hi
    obtain ⟨ex, ey, -⟩ := xyOf_inv (C := Cv) (x := x) (y := y) (A := mul (2 * i - 1) Q) hC hi h1
    have fin (X Y : Fin p) (ex : x = X) (ey : y = Y) : InvJ Cv X Y 1 (mul (2 * i - 1) Q) ∧
        ∀ k < 4, MEnt 9 base m (5888 + 288 * (i - 1) + 8 * k) 1 (eX X Y k) := by subst ex ey; exact ⟨hi, he⟩
    exact fin _ _ ex ey
  exact ⟨fun i a b => (key i a b).2, fun i a b => (key i a b).1⟩

/-- The table of `Q`'s odd multiples. -/
theorem jtab_ok (hL : JWLay c M) (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv) (h1 : (1 : Fe Cv) ≠ 0) (h2 : (2 : Fe Cv) ≠ 0) {inv : Prog isa}
    (hQ : onCurve Cv Q = true) (hQp : JPt c E Q) (hI : InvOk M inv base) {s : State} (h : JS c base T 3016 3088 u v row E s) :
    WP isa (.seq (vtab M inv 7).inline (ent0 M).inline) s fun t => (JTb c base T u v Q row E t ∧ QPts (qTab Q) Q) ∧ Unch base jwW s.mem t.mem := by
  have hn := hL.n
  obtain ⟨px, py, pz⟩ := hL.pt
  have mx : c.K.P.x ∈ winRo c.K := by simp [winRo]
  have my : c.K.P.y ∈ winRo c.K := by simp [winRo]
  have mz : c.K.P.z ∈ winRo c.K := by simp [winRo]
  have ci := hQp.inv
  rw [hQp.one] at ci
  have hQ0 : Q ≠ .infinity := (xyOf_inv hC ci h1).2.2
  -- `Q`'s coordinates, in any such state.
  have pts {t : State} (ht : JS c base T 3016 3088 u v row E t) : wordsVal t.mem base 2800 9 < p ∧ wordsVal t.mem base 3160 9 < p ∧
      InvJ Cv (tm base t.mem 2800) (tm base t.mem 3160) 1 Q := by
    have lx := ht.field.lt _ mx
    have ly := ht.field.lt _ my
    have vx := ht.field.val _ mx
    have vy := ht.field.val _ my
    have vx : tmv Cv c.K.M.n base t c.K.P.x = E c.K.P.x := vx
    have vy : tmv Cv c.K.M.n base t c.K.P.y = E c.K.P.y := vy
    rw [wv9 hn] at lx ly
    rw [tmv_tm hn] at vx vy
    rw [← vx, ← vy] at ci
    rw [px] at lx ci
    rw [py] at ly ci
    exact ⟨lx, ly, ci⟩
  have hone : wordsVal s.mem base 424 9 = 2 ^ (64 * 9) % p := by
    have lz := h.field.lt _ mz
    have vz : tmv Cv c.K.M.n base s c.K.P.z = E c.K.P.z := h.field.val _ mz
    rw [wv9 hn] at lz
    rw [tmv_tm hn, hQp.one] at vz
    rw [pz] at lz vz
    exact tm_word lz vz
  obtain ⟨qx, qy, qi⟩ := pts h
  refine WP.seq (WP.mono_syms (vtab_ok (n := 7) (by decide) (by decide) (Nat.le_refl _) (by decide) hL.mp hI hC hO hM3 h2 hQ hQ0 h.scr8 h.scr8 (hL.mod h.field.mod) qx qy qi hone) fun d ⟨Fd, Cd, Ed⟩ sd => ?_)
  have Ud : Unch base jwW s.mem d.mem := Fd.unch.cover (by decide)
  have jd := h.move hL Fd.scr Fd.keep.rd Fd.keep.wr sd Ud ((Fd.unch.wordsVal (d := 3016) (k := 9) (by decide) (by decide)).trans (by rw [← wv9 hn]; exact h.u))
    ((Fd.unch.wordsVal (d := 3088) (k := 9) (by decide) (by decide)).trans (by rw [← wv9 hn]; exact h.v))
  obtain ⟨dx, dy, di⟩ := pts jd
  refine WP.mono_syms (ent0_ok hL.mp Fd.scr Cd dx dy di) fun t ⟨Ft, _, _, Et, _⟩ st => ?_
  have Ut : Unch base jwW d.mem t.mem := Ft.unch.cover (by decide)
  have jt := jd.move hL Ft.scr Ft.keep.rd Ft.keep.wr st Ut ((Ft.unch.wordsVal (d := 3016) (k := 9) (by decide) (by decide)).trans (by rw [← wv9 hn]; exact jd.u))
    ((Ft.unch.wordsVal (d := 3088) (k := 9) (by decide) (by decide)).trans (by rw [← wv9 hn]; exact jd.v))
  obtain ⟨tq, tp⟩ := tabQ_of hC h1 (Q := Q) (m := t.mem) (base := base) fun i hi => by
    by_cases h0 : i = 0
    · subst h0; exact Et
    · exact (Ed i (by omega) hi).unch Ft.unch (by omega) (by simp [fiW]; omega)
  exact ⟨⟨⟨jt, tq, Cd.k.unch Ft.unch (by decide)⟩, tp⟩, (Ud.trans Ut).cover (by decide)⟩

/-- With the scalars' digits. -/
structure JDg (c : Joint.Cfg) (base T : Addr) (u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (s : State) : Prop where
  core : JCore (digitsAt c) base T 3016 3088 u v Q row (qTab Q) E s
  kok : KOk base s.mem
  scr8 : Scr s base 8192

/-- The scalars' digits. -/
theorem jprep_ok (hL : JWLay c M) (hQp : JPt c E Q) (hu : u < 2 ^ 521) (hv : v < 2 ^ 521) {s : State}
    (h : JTb c base T u v Q row E s) :
    WP isa (Joint.prep (digitsAt c) 3016 3088) s fun t => JDg c base T u v Q row E t ∧ Unch base jwW s.mem t.mem := by
  have hn := hL.n
  have d := h.st.digits
  refine WP.mono (jointMulPrep_ok (c := digitsAt c) (row := row) (Q := Q) hL.prep hL.naf d.field hQp.inv hQp.one hQp.zero d.gen d.u d.v
    (fun _ => lt_nafCap9 hu) (fun _ => lt_nafCap9 hv)) fun t ⟨it, wt, kt, ut⟩ => ?_
  rw [hL.rng] at ut
  have U : Unch base jwW s.mem t.mem := ut.cover (by decide)
  exact ⟨⟨⟨⟨it, wt, by rw [kt.rd, kt.wr]; exact d.gtab.1, d.gtab.2⟩, h.tab.unch ut (by decide),
    (ut.wordsVal (d := 3016) (k := 9) (by decide) (by decide)).trans (by rw [← wv9 hn]; exact h.st.u),
    (ut.wordsVal (d := 3088) (k := 9) (by decide) (by decide)).trans (by rw [← wv9 hn]; exact h.st.v)⟩, h.kok.unch ut (by decide),
    scr_move h.st.scr8 it.scr.rdi kt.wr⟩, U⟩

end

/-! ### The result -/

theorem outT_chk : linChk par 9 accT out1O (out1 9 SLOTS .avx2) = some () := by decide +kernel

section
variable {c : Joint.Cfg} {M : Impl.Mont.Mod} {base T : Addr} {u v : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv}

theorem JCore.st (hL : JWLay c M) {s : State} {Tq : Nat → Fin p × Fin p} (h : JCore (digitsAt c) base T 3016 3088 u v Q row Tq E s)
    (h8 : Scr s base 8192) : JS c base T 3016 3088 u v row E s :=
  ⟨⟨h.field, h.input.external, by rw [wv9 hL.n]; exact h.su, by rw [wv9 hL.n]; exact h.sv, h.gtab⟩, h8⟩

theorem jout_ok (hL : JWLay c M) {acc : Acc3 p} {s : State} {j : Nat} {Tq : Nat → Fin p × Fin p}
    (h : JInv (digitsAt c) base T 3016 3088 u v Q row Tq E j acc s) :
    WP isa (.seq (.seq (.block (out1 9 SLOTS .avx2)) (toW M).inline) (.block (Jacobian.zeroTest c.K.M.n 1216))) s fun t =>
      (JRes c base T u v row E acc t ∧ t.zf = some (decide (2 * (tr acc).2.2 = 0))) ∧ Unch base jwW s.mem t.mem := by
  have hn := hL.n
  have js := h.core.st hL h.rdy.scr
  have cs := h.rdy.ctx
  apply WP.assoc'
  refine WP.seq (WP.mono_syms (lin_ok (by decide) cs h.acc.sl.h outT_chk) fun f ⟨⟨_, rf⟩, hf⟩ sf => ?_)
  have vf := rf.vs cs.small
  have lf : LK base [] s f := .vs h.rdy.scr.rdi vf
  have Rf := h.rdy.lk lf (by simp)
  have Uf : Unch base jwW s.mem f.mem := lf.unch.cover (by decide)
  have jf := js.move hL Rf.scr lf.keep.rd lf.keep.wr sf Uf ((lf.unch.wordsVal (d := 3016) (k := 9) (by decide) (by decide)).trans h.core.su)
    ((lf.unch.wordsVal (d := 3088) (k := 9) (by decide) (by decide)).trans h.core.sv)
  refine WP.seq (WP.mono_syms (toW_ok hL.mp Rf.scr (hL.mod jf.field.mod) Rf.ctx (by decide) hf) fun g ⟨Fg, _, lg, gx, gy, gz⟩ sg => ?_)
  have Ug : Unch base jwW f.mem g.mem := Fg.unch.cover (by decide)
  have jg := jf.move hL Fg.scr Fg.keep.rd Fg.keep.wr sg Ug ((Fg.unch.wordsVal (d := 3016) (k := 9) (by decide) (by decide)).trans (by rw [← wv9 hn]; exact jf.u))
    ((Fg.unch.wordsVal (d := 3088) (k := 9) (by decide) (by decide)).trans (by rw [← wv9 hn]; exact jf.v))
  obtain ⟨o0, o1, o2⟩ := outV (tr acc).1 (tr acc).2.1 (tr acc).2.2
  obtain ⟨q0, q1⟩ := out_val (tr acc).1 (tr acc).2.1
  rw [o0, q0] at gx
  rw [o1, q1] at gy
  rw [o2] at gz
  rw [hn]
  refine WP.mono_syms (zeroTest_ok Fg.scr (n := 9) (a := 1216) (by decide) (by decide)) fun t ⟨zt, kt⟩ st => ?_
  have kt' : KeepRegs [.rdx] g t := Keeps.regs kt
  have Ut : Unch base jwW g.mem t.mem := by rw [kt.2.1]; exact Unch.refl _ _ _
  have em : t.mem = g.mem := kt.2.1
  refine ⟨⟨⟨jg.move hL (Fg.scr.of_keepRegs kt' (by decide)) kt'.rd kt'.wr st Ut (by rw [em, ← wv9 hn]; exact jg.u) (by rw [em, ← wv9 hn]; exact jg.v),
    by rw [em]; exact lg, by rw [em]; exact gx, by rw [em]; exact gy, by rw [em]; exact gz⟩, zt.trans ?_⟩, ((Uf.trans Ug).trans Ut).cover (by decide)⟩
  have hz := tm_zero (lg 1216 (by simp))
  rw [← gz]
  exact congrArg some (decide_eq_decide.mpr hz.symm)

/-- `jwindow` with its calls inlined. -/
def jwI (c : Joint.Cfg) (M : Impl.Mont.Mod) (inv win : Prog isa) : Prog isa :=
  .seq (.block (Impl.Weierstrass.X86_64.copy 9 3016 2512 ++ Impl.Weierstrass.X86_64.copy 9 3088 2584))
    (.seq (vtab M inv 7).inline (.seq (ent0 M).inline (.seq (Joint.prep (digitsAt c) 3016 3088) (.seq (.block jinit)
      (.seq (Code.loop (jstep (digitsAt c) addOrSet) .ne).inline
        (.seq (.block (out1 9 SLOTS .avx2)) (.seq (toW M).inline (.seq (.block (Jacobian.zeroTest c.K.M.n 1216))
          (.ite .e (.seq (.block (Impl.Weierstrass.X86_64.copy 9 2512 3016 ++ Impl.Weierstrass.X86_64.copy 9 2584 3088)) win) (.block []))))))))))

theorem jwindow_inline (c : Joint.Cfg) (M : Impl.Mont.Mod) (inv win : Prog isa) :
    (jwindow c M inv 2512 2584 3016 3088 win).inline = jwI c M inv win.inline := by
  simp only [jwindow, jwI, Code.inline, jointPrep_inline (c := digitsAt c), show P521.RZ = 1216 from rfl]

theorem jwI_ok (hL : JWLay c M) (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv) (h1 : (1 : Fe Cv) ≠ 0) (h2 : (2 : Fe Cv) ≠ 0) {inv win : Prog isa}
    (hG : onCurve Cv G = true) (hQ : onCurve Cv Q = true) (hu : u < 2 ^ 521) (hv : v < 2 ^ 521) (hQp : JPt c E Q) (hI : InvOk M inv base)
    {W : List (Nat × Nat)} (hW : WinOk c base T u v Q row E W win) {s : State} (h : JS c base T 2512 2584 u v row E s) :
    WP isa (jwI c M inv win) s fun t => JFin c base 16384 (add (mul u G) (mul v Q)) t ∧ Unch base (jwW ++ W) s.mem t.mem := by
  refine WP.seq (WP.mono (jcopied_ok hL h) fun a ⟨ja, ua⟩ => ?_)
  refine WP.assoc (WP.seq (WP.mono (jtab_ok hL hC hM3 hO h1 h2 hQ hQp hI ja) fun b ⟨⟨jb, hT⟩, ub⟩ => ?_))
  refine WP.seq (WP.mono (jprep_ok hL hQp hu hv jb) fun d ⟨jd, ud⟩ => ?_)
  refine WP.seq (WP.mono (jinit_ok hL.jl jd.core jd.scr8 jd.kok) fun e ⟨je, ue⟩ => ?_)
  refine WP.seq (WP.mono (jloop_ok rfl hL.jl je) fun f ⟨jf, kf⟩ => ?_)
  refine WP.assoc (WP.assoc (WP.seq (WP.mono (jout_ok hL jf) fun g ⟨⟨jg, zg⟩, ug⟩ => ?_)))
  have U : Unch base jwW s.mem g.mem := (((((ua.trans ub).trans ud).trans ue).trans kf.unch).trans ug).cover (by decide)
  have hpt := accN_pt (gw := 9) (H := jointGTop (digitsAt c)) hC hM3 h2 (fun k j => by have := gmag_le (Or.inr hL.jl.g9) k j; rw [hL.jl.g9] at this; exact this)
    (gTab_pts (c := digitsAt c) row) hT hG hQ (N := 522) (B := 521) rfl hu hv 522 (Nat.le_refl _)
  rw [show 522 - 522 = 0 from rfl, jointPoint_zero (gw := 9)] at hpt
  refine WP.ite _ zg (fun _ => ?_) (fun hz => ?_)
  · refine WP.seq (WP.mono (jback_ok hL jg.st) fun i ⟨ji, ui⟩ => WP.mono (hW i ji) fun t ⟨jt, ut⟩ => ⟨jt, ((U.trans ui).trans ut).mono fun w hw => ?_⟩)
    simp only [List.mem_append] at hw ⊢
    grind
  · exact WP.block_nil ⟨jfin_of hL hC h2 hpt jg (of_decide_eq_false hz), U.mono fun w hw => List.mem_append_left _ hw⟩

end

/-! ## Timing -/

/-- The taint checks of the code's parts. -/
structure JChecks (c : Joint.Cfg) (M : Impl.Mont.Mod) (inv : Prog isa) : Prop where
  copy : RegCT [.rdi] (.block (Impl.Weierstrass.X86_64.copy 9 3016 2512 ++ Impl.Weierstrass.X86_64.copy 9 3088 2584))
  tab : RegCT [.rdi] (.seq (vtab M inv 7).inline (ent0 M).inline)
  init : RegCT [.rdi] (.block jinit)
  head : RegCT [.rdi, .r10, .rbx] (.seq (.block [.alu .sub .rbx (.imm 1)]) dbl.inline)
  qRead : RegCT [.rdi, .rbx] (.block (Naf.digitRead c.K))
  qBody : RegCT [.rdi, .r10, .r8, .r15] (.seq (.block (signMag 8 ++ qAddr ++ qEnt ++ saveE)) addOrSet.inline)
  gRead : RegCT [.rdi, .rbx] (.block (Joint.fixedRead c))
  gBody : ConstantTime isa (fun _ => True) (X86_64.Taint.AgreeS [c.tsym] (Taint.ofRegs [.rdi, .r10, .r8, .r15]))
    (.seq (.block (signMag 16 ++ Joint.fixedAddress c.K.M.n c.tsym true ++ gEnt ++ saveE)) addOrSet.inline)
  test : RegCT [.rbx] (.block [.alu .test .rbx (.reg .rbx)])
  out : RegCT [.rdi, .r10] (.seq (.seq (.block (out1 9 SLOTS .avx2)) (toW M).inline) (.block (Jacobian.zeroTest c.K.M.n 1216)))
  back : RegCT [.rdi] (.block (Impl.Weierstrass.X86_64.copy 9 2512 3016 ++ Impl.Weierstrass.X86_64.copy 9 2584 3088))

section
variable {c : Joint.Cfg} {base T : Addr} {a b u v : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {Tq : Nat → Fin p × Fin p} {E : Nat → Fe Cv} {M : Impl.Mont.Mod} {inv : Prog isa}

/-- The registers the loop's code reads through or branches on are the same in two runs. -/
theorem JInv.regs {j : Nat} {acc : Acc3 p} {s t : State}
    (hs : JInv c base T a b u v Q row Tq E j acc s) (ht : JInv c base T a b u v Q row Tq E j acc t) :
    ∀ r ∈ [Reg.rdi, .r10, .r15, .rbx], s.gpr r = t.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hs.rdy.scr.rdi.trans ht.rdy.scr.rdi.symm
  · exact hs.rdy.r10.trans ht.rdy.r10.symm
  · exact hs.acc.r15.trans ht.acc.r15.symm
  · exact hs.rbx.trans ht.rbx.symm

/-- The state after a digit is read: `r8` and the flag are the same in two runs. -/
def JRd (c : Joint.Cfg) (base T : Addr) (a b u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p) (E : Nat → Fe Cv) (j : Nat) (acc : Acc3 p)
    (x : BitVec 64) (z : Bool) (t : State) : Prop :=
  JInv c base T a b u v Q row Tq E j acc t ∧ t.gpr .r8 = x ∧ t.zf = some z

theorem jqRead_ok (hL : JLay c a b) {j : Nat} (hj : j < 522) {acc : Acc3 p} {s : State} (h : JInv c base T a b u v Q row Tq E j acc s) :
    WP isa (.block (Naf.digitRead c.K)) s
      (JRd c base T a b u v Q row Tq E j acc ((FastNaf.byte 5 v j).setWidth 64) (decide (FastNaf.byte 5 v j = 0))) := by
  have hn := hL.n
  have hbytes : c.K.bits + j < 16384 := by
    have := (hL.ap.bits (c.K.bits, 64 * c.K.M.n + 1) (by simp)).2
    rw [hn] at this; dsimp only at this; omega
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.vk rfl (nafRead_ok h.core.field.scr hbytes h.rbx (h.core.input.peer j (by rw [hn]; omega)))) fun x ⟨⟨x8, xz, kx⟩, xv⟩ sx => ?_
  exact ⟨h.lk hL (LK.regs (Keeps.regs kx) kx.2.1) (by decide) sx (h.acc.vk xv kx.2.1 (Keeps.regs kx) (by decide)) ((kx.1 .rbx (by decide)).trans h.rbx), x8, xz⟩

theorem jgRead_ok (hL : JLay c a b) {j : Nat} (hj : j < 522) {acc : Acc3 p} {s : State} (h : JInv c base T a b u v Q row Tq E j acc s) :
    WP isa (.block (Joint.fixedRead c)) s
      (JRd c base T a b u v Q row Tq E j acc ((FastNaf.word u j).setWidth 64) (decide (FastNaf.magnitude 9 u j = 0))) := by
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.vk (by rw [Joint.fixedRead, ite_eq_left hL.g9]; rfl) (gRead_ok hL h.core.field.scr h.core.toJIn hj h.rbx)) fun x ⟨⟨x8, xz, kx⟩, xv⟩ sx => ?_
  exact ⟨h.lk hL (LK.regs (Keeps.regs kx) kx.2.1) (by decide) sx (h.acc.vk xv kx.2.1 (Keeps.regs kx) (by decide)) ((kx.1 .rbx (by decide)).trans h.rbx), x8, xz⟩

theorem JRd.regs {j : Nat} {acc : Acc3 p} {x : BitVec 64} {z : Bool} {s t : State}
    (hs : JRd c base T a b u v Q row Tq E j acc x z s) (ht : JRd c base T a b u v Q row Tq E j acc x z t) :
    ∀ r ∈ [Reg.rdi, .r10, .r8, .r15], s.gpr r = t.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hs.1.regs ht.1 _ (by simp)
  · exact hs.1.regs ht.1 _ (by simp)
  · exact hs.2.1.trans ht.2.1.symm
  · exact hs.1.regs ht.1 _ (by simp)

/-- A digit of `Q`'s scalar, in two runs. -/
theorem jq_relCT (hk : JChecks c M inv) (hL : JLay c a b) {j : Nat} (hj : j < 522) {acc : Acc3 p} :
    RelCT isa (fun s t => JInv c base T a b u v Q row Tq E j acc s ∧ JInv c base T a b u v Q row Tq E j acc t)
      (qPass c addOrSet).inline (fun s t => JInv c base T a b u v Q row Tq E j (qNext Tq v j acc) s ∧
        JInv c base T a b u v Q row Tq E j (qNext Tq v j acc) t) := by
  refine pass_relCT (rel_stage hk.qRead (fun s t hs ht r hr => hs.regs ht r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp)) (fun s h => jqRead_ok hL hj h)) (fun s t hs ht => hs.2.2.trans ht.2.2.symm) ?_ ?_
  · exact fun s t _ _ _ _ h es et => ⟨hk.qBody _ _ _ _ _ _ trivial trivial (Taint.agree_ofRegs (h.1.regs h.2)) es et, trivial⟩
  · exact fun s h => WP.mono_syms (qPass_ok rfl hL h.rdy h.core hj h.rbx h.acc) fun d ⟨ld, Ad⟩ sd =>
      h.lk hL ld (by decide) sd Ad ((ld.keep.gpr .rbx (by decide)).trans h.rbx)

theorem JInv.tsym {j : Nat} {acc : Acc3 p} {s : State} (hs : JInv c base T a b u v Q row Tq E j acc s) : s.syms c.tsym = T :=
  (hs.core.input.external 1 (Nat.le_refl 1) (by unfold jointGTop; split <;> omega) (by decide)).symbol

/-- A digit of the generator's scalar, in two runs. -/
theorem jg_relCT (hk : JChecks c M inv) (hL : JLay c a b) {j : Nat} (hj : j < 522) {acc : Acc3 p} :
    RelCT isa (fun s t => JInv c base T a b u v Q row Tq E j acc s ∧ JInv c base T a b u v Q row Tq E j acc t)
      (gPass c addOrSet).inline (fun s t => JInv c base T a b u v Q row Tq E j (gNext 9 (gTab p c row) u j acc) s ∧
        JInv c base T a b u v Q row Tq E j (gNext 9 (gTab p c row) u j acc) t) := by
  refine pass_relCT (rel_stage hk.gRead (fun s t hs ht r hr => hs.regs ht r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp)) (fun s h => jgRead_ok hL hj h)) (fun s t hs ht => hs.2.2.trans ht.2.2.symm) ?_ ?_
  · refine fun s t _ _ _ _ h es et => ⟨hk.gBody _ _ _ _ _ _ trivial trivial ⟨Taint.agree_ofRegs (h.1.regs h.2), fun n hn => ?_⟩ es et, trivial⟩
    rw [List.mem_singleton] at hn; subst hn
    exact h.1.1.tsym.trans h.2.1.tsym.symm
  · exact fun s h => WP.mono_syms (gPass_ok rfl hL h.rdy h.core hj h.rbx h.acc) fun d ⟨ld, Ad⟩ sd =>
      h.lk hL ld (by decide) sd Ad ((ld.keep.gpr .rbx (by decide)).trans h.rbx)

/-- The accumulator's doubling, with the counter. -/
theorem jhead_ok (hL : JLay c a b) {j : Nat} (hj : j < 522) {acc : Acc3 p} {s : State}
    (h : JInv c base T a b u v Q row Tq E (j + 1) acc s) :
    WP isa (.seq (.block [.alu .sub .rbx (.imm 1)]) dbl.inline) s (JInv c base T a b u v Q row Tq E j (accDbl acc)) := by
  apply WP.seq
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.vk rfl (decRbx_ok s (by omega) (by omega) h.rbx)) fun x ⟨⟨xb, kx⟩, xv⟩ sx => ?_
  have ix := h.lk hL (LK.regs (Keeps.regs kx) kx.2.1) (by decide) sx (h.acc.vk xv kx.2.1 (Keeps.regs kx) (by decide)) xb
  exact WP.mono_syms (accDbl_ok ix.rdy ix.acc) fun y ⟨ly, Ay⟩ sy => ix.lk hL ly (by simp) sy Ay ((ly.keep.gpr .rbx (by simp)).trans xb)

/-- The test of the counter. -/
theorem jtest_ok (hL : JLay c a b) {j : Nat} (hj : j < 522) {acc : Acc3 p} {s : State} (h : JInv c base T a b u v Q row Tq E j acc s) :
    WP isa (.block [.alu .test .rbx (.reg .rbx)]) s fun t => JInv c base T a b u v Q row Tq E j acc t ∧ t.zf = some (decide (j = 0)) :=
  WP.mono_syms (VG.Proof.Fe48.X86_64.vk rfl (testRbx_ok s (by omega) h.rbx)) fun _ ⟨⟨fz, kf⟩, fv⟩ sf =>
    ⟨h.lk hL (LK.regs (Keeps.regs kf) kf.2.1) (by simp) sf (h.acc.vk fv kf.2.1 (Keeps.regs kf) (by simp)) ((kf.1 .rbx (by simp)).trans h.rbx), fz⟩

/-- A digit of each scalar, in two runs. -/
theorem jstep_relCT (hk : JChecks c M inv) (hL : JLay c a b) {j : Nat} (hj : j < 522) {acc : Acc3 p} :
    RelCT isa (fun s t => JInv c base T a b u v Q row Tq E (j + 1) acc s ∧ JInv c base T a b u v Q row Tq E (j + 1) acc t)
      (jstep c addOrSet).inline
      (fun s t => (JInv c base T a b u v Q row Tq E j (stepAcc 9 (gTab p c row) Tq u v j acc) s ∧ s.zf = some (decide (j = 0))) ∧
        JInv c base T a b u v Q row Tq E j (stepAcc 9 (gTab p c row) Tq u v j acc) t ∧ t.zf = some (decide (j = 0))) := by
  show RelCT isa _ (.seq (.block [.alu .sub .rbx (.imm 1)]) (.seq dbl.inline (.seq (qPass c addOrSet).inline
    (.seq (gPass c addOrSet).inline (.block [.alu .test .rbx (.reg .rbx)]))))) _
  apply RelCT.assoc
  refine RelCT.seq (rel_stage hk.head (fun s t hs ht r hr => hs.regs ht r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl <;> simp)) (fun s h => jhead_ok hL hj h)) ?_
  refine RelCT.seq (jq_relCT hk hL hj) ?_
  refine RelCT.seq (jg_relCT hk hL hj) ?_
  exact rel_stage hk.test (fun s t hs ht r hr => hs.regs ht r (by
    rw [List.mem_singleton] at hr; subst hr; simp)) (fun s h => jtest_ok hL hj h)

/-- The loop over the digits, in two runs. -/
theorem jloop_relCT (hk : JChecks c M inv) (hL : JLay c a b) :
    RelCT isa (fun s t => JInv c base T a b u v Q row Tq E 522 none s ∧ JInv c base T a b u v Q row Tq E 522 none t)
      (Code.loop (jstep c addOrSet) .ne).inline
      (fun s t => JInv c base T a b u v Q row Tq E 0 (accN 522 9 (gTab p c row) Tq u v 0) s ∧
        JInv c base T a b u v Q row Tq E 0 (accN 522 9 (gTab p c row) Tq u v 0) t) := by
  have := dloop_relCT (N := 522) (I := fun j => JInv c base T a b u v Q row Tq E j (accN 522 9 (gTab p c row) Tq u v j)) (by decide) fun j hj =>
    (jstep_relCT hk hL hj (acc := accN 522 9 (gTab p c row) Tq u v (j + 1))).mono (fun _ _ h => h) fun s t h => by
      rw [accN_step (gTab p c row) Tq u v hj] at h; exact h
  rw [accN_top] at this
  exact this

/-- `jwindow`, in two runs from the same scalars and point. -/
theorem jwI_relCT (hL : JWLay c M) (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv) (h1 : (1 : Fe Cv) ≠ 0) (h2 : (2 : Fe Cv) ≠ 0) {win : Prog isa}
    (hQ : onCurve Cv Q = true) (hQp : JPt c E Q) (hI : InvOk M inv base) (hk : JChecks (digitsAt c) M inv)
    (hcG : JointPrepGChecks (digitsAt c) 3016) (hcQ : JointPrepQChecks (digitsAt c) 3088)
    (hw : RelCT isa (fun s t => JS c base T 2512 2584 u v row E s ∧ JS c base T 2512 2584 u v row E t) win
      fun s t => s.gpr .rdi = base ∧ t.gpr .rdi = base) (hu : u < 2 ^ 521) (hv : v < 2 ^ 521) :
    RelCT isa (fun s t => JS c base T 2512 2584 u v row E s ∧ JS c base T 2512 2584 u v row E t)
      (jwI c M inv win) (fun s t => s.gpr .rdi = base ∧ t.gpr .rdi = base) := by
  have hn := hL.n
  have d1 {I : State → Prop} {Z : Nat} (hi : ∀ s, I s → Scr s base Z) (s t : State) (hs : I s) (ht : I t) : ∀ r ∈ [Reg.rdi], s.gpr r = t.gpr r := by
    intro r hr; rw [List.mem_singleton] at hr; subst hr
    exact (hi s hs).rdi.trans (hi t ht).rdi.symm
  refine RelCT.seq (rel_stage hk.copy (d1 fun _ h => h.field.scr) (fun s h => WP.mono (jcopied_ok hL h) fun _ x => x.1)) ?_
  apply RelCT.assoc
  refine RelCT.seq (rel_stage hk.tab (d1 fun _ h => h.field.scr) (fun s h => WP.mono (jtab_ok hL hC hM3 hO h1 h2 hQ hQp hI h) fun _ x => x.1.1)) ?_
  refine RelCT.seq (R := fun s t => JDg c base T u v Q row E s ∧ JDg c base T u v Q row E t) ?_ ?_
  · exact (((jointMulPrep_relCT (c := digitsAt c) (base := base) (u := u) (v := v) (row := row) (T := T) hL.prep hL.naf hQp.inv hQp.one hQp.zero hcG hcQ
      (fun _ => lt_nafCap9 hu) (fun _ => lt_nafCap9 hv)).mono
      (P' := fun s t => JTb c base T u v Q row E s ∧ JTb c base T u v Q row E t)
      (fun _ _ h => have hs := h.1.st.digits; have ht := h.2.st.digits; ⟨⟨hs.field, ht.field⟩, hs.gen, ht.gen, hs.u, hs.v, ht.u, ht.v⟩) (fun _ _ h => h)).wp
      (fun s t h => ⟨WP.mono (jprep_ok hL hQp hu hv h.1) fun _ x => x.1, WP.mono (jprep_ok hL hQp hu hv h.2) fun _ x => x.1⟩)).mono
      (fun _ _ h => h) (fun _ _ h => h.2)
  refine RelCT.seq (rel_stage hk.init (d1 fun _ h => h.core.field.scr) (fun s h => WP.mono (jinit_ok hL.jl h.core h.scr8 h.kok) fun _ x => x.1)) ?_
  refine RelCT.seq (jloop_relCT hk hL.jl) ?_
  apply RelCT.assoc
  apply RelCT.assoc
  refine RelCT.seq (rel_stage hk.out (fun s t hs ht r hr => hs.regs ht r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl <;> simp)) (fun s h => WP.mono (jout_ok hL h) fun _ x => x.1)) ?_
  refine RelCT.ite (fun s t h => ?_) ?_ ?_
  · show s.zf = t.zf
    exact h.1.2.trans h.2.2.symm
  · refine RelCT.seq ((rel_stage (I := fun s => JS c base T 3016 3088 u v row E s) hk.back (d1 fun _ h => h.field.scr)
      (fun s h => WP.mono (jback_ok hL h) fun _ x => x.1)).mono (fun s t h => ⟨h.1.1.1.st, h.1.2.1.st⟩) fun _ _ h => h) hw
  · exact RelCT.block_nil fun s t h => ⟨h.1.1.1.st.field.scr.rdi, h.1.2.1.st.field.scr.rdi⟩

end

end VG.Proof.Fe48.X86_64.P521.Avx2
