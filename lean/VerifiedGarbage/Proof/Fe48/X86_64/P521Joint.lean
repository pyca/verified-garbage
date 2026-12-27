module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Win
public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointMul
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointInvariant
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointGenerator
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointPrepFields
public import VerifiedGarbage.Proof.Weierstrass.FastNaf
public import VerifiedGarbage.Proof.Weierstrass.Joint
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointMulTiming
public import VerifiedGarbage.Proof.Weierstrass.X86_64.RegFieldTiming
public import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedLoad
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafDigitRead
import VerifiedGarbage.Proof.Weierstrass.X86_64.FastNaf16State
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
# P-521 on x86-64 with AVX512_IFMA: the joint multiplication
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb (sgn)
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-! ## The generator's entries -/

/-- `V 2^-55` modulo `p`. -/
def nnK (K V : Nat) : Nat := V / 2 ^ 55 + 2 ^ K * (V % 2 ^ 55)
def nn (V : Nat) : Nat := nnK 466 V

theorem nn_lt {V : Nat} (h : V < 2 ^ 521) : nn V < 2 ^ 521 := by unfold nn nnK; omega

theorem succ_of {a b : Nat} (h : b = a - 1) (h0 : 0 < a) : a = b + 1 := by omega

theorem low_lim {q r K e w k : Nat} (hK : K = e + w + k) : (q + 2 ^ K * r) / 2 ^ e % 2 ^ w = q / 2 ^ e % 2 ^ w := by
  subst hK
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]

theorem nine_lim {q r V K e w c k j : Nat} (hV : 2 ^ c * q + r = V) (hK : K = e + k) (hw : k + c = w + j) :
    (q + 2 ^ K * r) / 2 ^ e % 2 ^ w = (q / 2 ^ e + V * 2 ^ k) % 2 ^ w := by
  subst hK hV
  rw [Nat.pow_add, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul, Nat.mul_right_comm, ← Nat.pow_add, Nat.add_comm c, hw,
    Nat.pow_add, Nat.mul_assoc, Nat.add_left_comm, Nat.add_comm (2 ^ w * _), Nat.add_mul_mod_self_left, Nat.mul_comm r]

theorem ten_lim {q r V K c k w : Nat} (hq : q < 2 ^ K) (hV : 2 ^ c * q + r = V) (hc : c = k + w) : (q + 2 ^ K * r) / 2 ^ (K + k) % 2 ^ w = V / 2 ^ k % 2 ^ w := by
  subst hV hc
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hq, Nat.zero_add, Nat.pow_add,
    Nat.mul_assoc, Nat.add_comm (2 ^ k * _), Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]

theorem nn_lim {V : Nat} (h : V < 2 ^ 521) {i : Nat} (hi : i < 11) : lim (nn V) i = if i = 9 then (V / 2 ^ 482 + V * 2 ^ 39) % 2 ^ 47 else V / 2 ^ ge i % 2 ^ w i := by
  unfold lim nn
  obtain ⟨K, hK⟩ : ∃ K, K = 466 := ⟨_, rfl⟩
  rw [← hK]
  have hd := Nat.div_add_mod V (2 ^ 55)
  have dd (b c : Nat) (h : c = 55 + b) : V / 2 ^ c = V / 2 ^ 55 / 2 ^ b := by rw [h, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  by_cases h9 : i < 9
  · have : ∃ k, K = e i + w i + k ∧ ge i = 55 + e i := ⟨466 - (e i + w i), by subst hK; revert i; decide⟩
    obtain ⟨k, hk, hg⟩ := this
    rw [ite_eq_right (by omega), dd _ _ hg]
    exact low_lim hk
  · rcases (by omega : i = 9 ∨ i = 10) with rfl | rfl
    · rw [ite_eq_left rfl, dd (e 9) 482 rfl]
      exact nine_lim (e := e 9) (w := w 9) (k := 39) (j := 47) hd hK rfl
    · rw [ite_eq_right (by decide)]
      have hq : V / 2 ^ 55 < 2 ^ K := by subst hK; omega
      have := ten_lim (k := 8) (w := 47) hq hd rfl
      rw [show K + 8 = e 10 by subst hK; rfl] at this
      exact this

theorem nn_mod {q r P A c d n : Nat} (h : 2 ^ (d + c) = P + 1) (hA : 2 ^ c * q + r = A) (hn : n = c + (d + c)) :
    (q + 2 ^ d * r) * 2 ^ n % P = A * 1 % P := by
  subst hA hn
  have : (q + 2 ^ d * r) * 2 ^ (c + (d + c)) = (2 ^ c * q + r) * 1 + P * (2 ^ c * q + (P + 2) * r) := by
    have e2 : (2 ^ d * r) * (2 ^ c * 2 ^ (d + c)) = 2 ^ (d + c) * 2 ^ (d + c) * r := by
      have e3 : 2 ^ (d + c) = 2 ^ d * 2 ^ c := Nat.pow_add 2 d c
      generalize 2 ^ (d + c) = a at *
      generalize 2 ^ d = b at *
      generalize 2 ^ c = c at *
      subst e3; ac_rfl
    rw [Nat.pow_add 2 c, Nat.add_mul, e2, h]
    generalize 2 ^ c = c
    grind
  rw [this, Nat.add_mul_mod_self_left]

theorem p_one {n : Nat} (hn : n = 521) : 2 ^ n = p + 1 := by
  exact succ_of (a := 2 ^ n) (by rw [hn]; exact p_val) (Nat.pow_pos (by decide))

theorem nnK_val {n K : Nat} (hn : n = 576) (hK : K = 466) (V : Nat) : Fin.ofNat p (nnK K V) = toM p (2 ^ n) V :=
  toM_one_mul (unitP n) (nn_mod (c := 55) (d := K) (p_one (by omega)) (Nat.div_add_mod V (2 ^ 55)) (by omega))

theorem nn_val (V : Nat) : Fin.ofNat p (nn V) = toM p (2 ^ (64 * 9)) V := nnK_val (n := 64 * 9) (K := 466) rfl rfl V

theorem and_mask (x : BitVec 64) {w : Nat} (h : w < 64) : x &&& BitVec.ofNat 64 (2 ^ w - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have h2 : x.toNat % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ w - 1) (by omega), Nat.mod_eq_of_lt (Nat.lt_trans h2 h1), Nat.and_two_pow_sub_one_eq_mod]

/-- Limb `i` of an entry's number at `A + o`, before its mask. -/
def rawG (m : Mem) (A : Addr) (o i : Nat) : BitVec 64 :=
  if i = 9 then m.readW (A + BitVec.ofNat 64 (o + 60)) 64 >>> 2 + m.readW (A + BitVec.ofNat 64 o) 64 <<< 39
  else m.readW (A + BitVec.ofNat 64 (o + ge i / 8)) 64 >>> (ge i % 8)

theorem rawG_val {m : Mem} {A : Addr} {o : Nat} (hV : wordsVal m A o 9 < 2 ^ 521) {i : Nat} (hi : i < 11) :
    rawG m A o i &&& BitVec.ofNat 64 (2 ^ w i - 1) = BitVec.ofNat 64 (lim (nn (wordsVal m A o 9)) i) := by
  have hw : w i < 64 := by revert i; decide
  rw [and_mask _ hw, nn_lim hV hi]
  have rd (b : Nat) (hb : b + 8 ≤ 72) : (m.readW (A + BitVec.ofNat 64 (o + b)) 64).toNat = wordsVal m A o 9 / 2 ^ (8 * b) % 2 ^ 64 := uword hb
  unfold rawG
  congr 1
  by_cases h9 : i = 9
  · subst h9
    have r1 := rd 60 (by decide)
    have r2 := rd 0 (by decide)
    rw [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at r2
    rw [ite_eq_left rfl, ite_eq_left rfl, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, r1, r2, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show w 9 = 47 by decide]
    generalize wordsVal m A o 9 = V at *
    clear rd r1 r2
    have e (a b c : Nat) (h : c = a + b) : V / 2 ^ a / 2 ^ b = V / 2 ^ c := by rw [h, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have lt : V / 2 ^ (8 * 60) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt lt, e (8 * 60) 2 482 rfl]
    omega
  · rw [ite_eq_right h9, ite_eq_right h9, BitVec.toNat_ushiftRight, rd _ (by revert i; decide), Nat.shiftRight_eq_div_pow]
    have : ∃ k, 64 = ge i % 8 + w i + k := ⟨64 - (ge i % 8 + w i), by clear rd hw hV; revert i; decide⟩
    obtain ⟨k, hk⟩ := this
    have e : ge i = 8 * (ge i / 8) + ge i % 8 := (Nat.div_add_mod _ _).symm
    generalize ge i % 8 = b at *
    generalize ge i / 8 = a at *
    rw [e, hk, Nat.pow_add 2 (8 * a), ← Nat.div_div_eq_div_mul]
    generalize wordsVal m A o 9 / 2 ^ (8 * a) = W
    rw [Nat.add_assoc b, Nat.pow_add 2 b, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.mod_mul_right_mod]

/-- Lane `k` of limb `i` of the entry at `A`. -/
def limG (m : Mem) (A : Addr) (i k : Nat) : BitVec 64 :=
  if k = 0 then BitVec.ofNat 64 (lim (nn (wordsVal m A 0 9)) i) else if k = 1 then BitVec.ofNat 64 (lim (nn (wordsVal m A 72 9)) i) else 0

/-- After `n` limbs. -/
structure GI (n : Nat) (s₀ s : State) : Prop where
  gpr : s.gpr = s₀.gpr
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  m29 : ∀ k < 4, qv s (v 29) k = if k = 1 then BitVec.allOnes 64 else 0
  m27 : ∀ k < 4, qv s (v 27) k = if k < 2 then BitVec.ofNat 64 (2 ^ 47 - 1) else 0
  m28 : ∀ k < 4, qv s (v 28) k = if k < 2 then BitVec.ofNat 64 (2 ^ 48 - 1) else 0
  lim : ∀ i < n, ∀ k < 4, qv s (v i) k = limG s₀.mem (s₀.gpr .rdx) i k

/-- A step that writes a register above those done. -/
theorem GI.q1 {n d : Nat} {f : Nat → BitVec 64} {s₀ s t : State} (h : GI n s₀ s) (q : Q1 d f s t) (hd : n ≤ d ∧ d < 27) : GI n s₀ t :=
  ⟨q.gpr.trans h.gpr, q.mem.trans h.mem, q.rd.trans h.rd, q.wr.trans h.wr, fun k hk => by rw [q.old 29 (by decide) (by omega), h.m29 k hk],
    fun k hk => by rw [q.old 27 (by decide) (by omega), h.m27 k hk], fun k hk => by rw [q.old 28 (by decide) (by omega), h.m28 k hk],
    fun i hi k hk => by rw [q.old i (by omega) (by omega), h.lim i hi k hk]⟩

theorem bl_mask (a b : BitVec 64) (k : Nat) :
    ((if k = 1 then BitVec.allOnes 64 else 0) &&& a) ||| (~~~(if k = 1 then BitVec.allOnes 64 else 0) &&& b) = if k = 1 then a else b := by
  split
  · rw [BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.or_zero]
  · show 0#64 &&& a ||| ~~~0#64 &&& b = b
    rw [BitVec.zero_and, BitVec.zero_or, BitVec.not_zero, BitVec.allOnes_and]

/-- The end of a limb's step. -/
theorem glimb_end {i : Nat} (hi : i < 11) {s₀ s : State} (h : GI i s₀ s) (hx : wordsVal s₀.mem (s₀.gpr .rdx) 0 9 < 2 ^ 521) (hy : wordsVal s₀.mem (s₀.gpr .rdx) 72 9 < 2 ^ 521)
    (hr : ∀ k < 4, qv s (v i) k = if k = 1 then rawG s₀.mem (s₀.gpr .rdx) 72 i else rawG s₀.mem (s₀.gpr .rdx) 0 i) :
    WP isa (.block [pan i i (if w i = 47 then 27 else 28)]) s (GI (i + 1) s₀) := by
  refine wpan (by omega) fun s₁ q1 => WP.block_nil ?_
  have h1 := h.q1 q1 (by omega)
  have hm (k : Nat) (hk : k < 4) : qv s (v (if w i = 47 then 27 else 28)) k = if k < 2 then BitVec.ofNat 64 (2 ^ w i - 1) else 0 := by
    have : w i = 47 ∨ w i = 48 := by clear hr hx hy h h1 q1; revert i; decide
    rcases this with e | e
    · rw [e]; exact h.m27 k hk
    · rw [e]; exact h.m28 k hk
  refine ⟨h1.gpr, h1.mem, h1.rd, h1.wr, h1.m29, h1.m27, h1.m28, fun j hj k hk => ?_⟩
  by_cases e : j = i
  · subst e
    rw [q1.new k hk, hr k hk, hm k hk]
    unfold limG
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl
    · exact rawG_val hx hi
    · exact rawG_val hy hi
    · exact BitVec.and_zero
    · exact BitVec.and_zero
  · exact h1.lim j (by omega) k hk

theorem glimb_ok {i : Nat} (hi : i < 11) {s₀ s : State} (h : GI i s₀ s) (hx : wordsVal s₀.mem (s₀.gpr .rdx) 0 9 < 2 ^ 521) (hy : wordsVal s₀.mem (s₀.gpr .rdx) 72 9 < 2 ^ 521)
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdx + BitVec.ofNat 64 o) 8) : WP isa (.block (gLimb i)) s (GI (i + 1) s₀) := by
  have ea (t : State) (hg : t.gpr = s₀.gpr) (o : Nat) : t.ea (at_ .rdx o) = s₀.gpr .rdx + BitVec.ofNat 64 o := by rw [Fe48.X86_64.ea_at, hg]
  have rr (t : State) (hg : GI i s₀ t) (o : Nat) (ho : o + 8 ≤ 144) : InRegions (t.rd ++ t.wr) (t.ea (at_ .rdx o)) 8 := by
    rw [ea t hg.gpr, hg.rd, hg.wr]; exact hr o ho
  have hg : ge i / 8 + 8 ≤ 72 ∧ ge i % 8 < 64 := by clear hr hx hy h rr; revert i; decide
  unfold gLimb
  rw [List.append_assoc, WP.block_append_iff]
  refine wbcast (by omega) (rr s h _ (by omega)) fun s₁ q1 => ?_
  have h1 := h.q1 q1 (by omega)
  refine wbcast (by omega) (rr s₁ h1 _ (by omega)) fun s₂ q2 => ?_
  have h2 := h1.q1 q2 (by omega)
  refine wbl (by omega) fun s₃ q3 => ?_
  have h3 := h2.q1 q3 (by omega)
  have hn : (BitVec.ofNat 8 (ge i % 8)).toNat = ge i % 8 := by rw [BitVec.toNat_ofNat]; omega
  refine wshr (by omega) (by rw [hn]; exact hg.2) fun s₄ q4 => WP.block_nil ?_
  have h4 := h3.q1 q4 (by omega)
  have v4 (k : Nat) (hk : k < 4) : qv s₄ (v i) k = if k = 1 then s₀.mem.readW (s₀.gpr .rdx + BitVec.ofNat 64 (72 + ge i / 8)) 64 >>> (ge i % 8)
      else s₀.mem.readW (s₀.gpr .rdx + BitVec.ofNat 64 (ge i / 8)) 64 >>> (ge i % 8) := by
    rw [q4.new k hk, hn, q3.new k hk, h2.m29 k hk, bl_mask, q2.new k hk, q2.old i (by omega) (by omega), q1.new k hk, ea s h.gpr, ea s₁ h1.gpr, h.mem, h1.mem]
    split <;> rfl
  rw [WP.block_append_iff]
  by_cases h9 : i = 9
  · subst h9
    rw [ite_eq_left rfl]
    refine wbcast (by omega) (rr s₄ h4 _ (by omega)) fun s₅ q5 => ?_
    have h5 := h4.q1 q5 (by omega)
    refine wbcast (by omega) (rr s₅ h5 _ (by omega)) fun s₆ q6 => ?_
    have h6 := h5.q1 q6 (by omega)
    refine wbl (by omega) fun s₇ q7 => ?_
    have h7 := h6.q1 q7 (by omega)
    refine wshl (by omega) (by decide) fun s₈ q8 => wpad (by omega) fun s₉ q9 => WP.block_nil ?_
    have h8 := h7.q1 q8 (by omega)
    refine glimb_end hi (h8.q1 q9 (by omega)) hx hy fun k hk => ?_
    rw [q9.new k hk, q8.old 9 (by decide) (by decide), q7.old 9 (by decide) (by decide), q6.old 9 (by decide) (by decide), q5.old 9 (by decide) (by decide), v4 k hk,
      q8.new k hk, q7.new k hk, h6.m29 k hk, bl_mask, q6.new k hk, q6.old 18 (by decide) (by decide), q5.new k hk, ea s₄ h4.gpr, ea s₅ h5.gpr, h4.mem, h5.mem]
    unfold rawG
    rw [ite_eq_left rfl, ite_eq_left rfl]
    split <;> rfl
  · rw [ite_eq_right h9]
    refine WP.block_nil (glimb_end hi h4 hx hy fun k hk => ?_)
    rw [v4 k hk]
    unfold rawG
    rw [ite_eq_right h9, ite_eq_right h9, Nat.zero_add]

/-- A vector of the constants. -/
theorem kq {base : Addr} {kb : Nat} {s : State} (h10 : s.gpr .r10 = base + BitVec.ofNat 64 kb) (hk : KAt base kb s.mem) {i : Nat} (hi : i + 4 ≤ 30) {k : Nat} (hk4 : k < 4) :
    s.mem.readW (s.ea (at_ .r10 (8 * i)) + BitVec.ofNat 64 (8 * k)) 64 = BitVec.ofNat 64 (kwLit.getD (i + k) 0) := by
  rw [Fe48.X86_64.ea_at, h10, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← hk (i + k) (by omega), Nat.mul_add]

/-- The elements of an entry in the registers. -/
def EntR (x y : Fin p) (t : State) : Prop := Holds 0 11 t one4 (eX x y)

theorem lim_int (V : Nat) {i : Nat} (hi : i < 11) : (BitVec.ofNat 64 (lim V i)).toInt = (lim V i : Int) := by
  have := lim_lt V hi
  have e : (BitVec.ofNat 64 (lim V i)).toNat = lim V i := by rw [BitVec.toNat_ofNat]; omega
  rw [toInt48 (by rw [e]; exact this), e]

theorem hd_nat {m : Nat} [NeZero m] {t : State} {k V : Nat} (hV : V < 2 ^ 521) (h : ∀ i < 11, (envOf t).v (0 + i) k = (lim V i : Int)) :
    Hd 0 11 t ⟨0, k, 1⟩ (Fin.ofNat m V) := by
  refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [h j hj]; have := lim_lt V hj; have := le_un 11; omega, ?_⟩
  have hs : nR 11 t 0 k = (V : Nat) := by
    rw [← lim_sum hV]
    exact sumL_congr fun j hj => h j (List.mem_range.1 hj)
  rw [hs, ofI_natCast]

theorem hd_zero {m : Nat} [NeZero m] {t : State} {k : Nat} (h : ∀ i < 11, (envOf t).v (0 + i) k = 0) : Hd 0 11 t ⟨0, k, 1⟩ (0 : Fin m) := by
  refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [h j hj]; decide, ?_⟩
  have : nR 11 t 0 k = numL (fun _ => 0) 11 := sumL_congr fun j hj => h j (List.mem_range.1 hj)
  rw [this, show numL (fun _ => 0) 11 = 0 by decide]; exact ofI_zero

theorem entR_of {x y : Fin p} {t : State} (h0 : Hd 0 11 t ⟨0, 0, 1⟩ x) (h1 : Hd 0 11 t ⟨0, 1, 1⟩ y) (h2 : Hd 0 11 t ⟨0, 2, 1⟩ (eX x y 2))
    (h3 : Hd 0 11 t ⟨0, 3, 1⟩ (eX x y 3)) : EntR x y t := by
  intro i hi
  rcases VG.X86_64.cases4 hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

section
variable {base : Addr}

/-- The limbs of an entry of the generator's table. -/
theorem gEnt_ok {kb : Nat} (hkb : kb + 240 ≤ 8192) {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 kb)
    (hk : KAt base kb s.mem) (hx : wordsVal s.mem (s.gpr .rdx) 0 9 < 2 ^ 521) (hy : wordsVal s.mem (s.gpr .rdx) 72 9 < 2 ^ 521)
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) :
    WP isa (.block gEnt) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      EntR (toM p (2 ^ (64 * 9)) (wordsVal s.mem (s.gpr .rdx) 0 9)) (toM p (2 ^ (64 * 9)) (wordsVal s.mem (s.gpr .rdx) 72 9)) t := by
  have rr (t : State) (hg : t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr) (o : Nat) (ho : o + 32 ≤ 240) : InRegions (t.rd ++ t.wr) (t.ea (at_ .r10 o)) 32 := by
    rw [Fe48.X86_64.ea_at, hg.1, h10, Offset.add_add, hg.2.1, hg.2.2]; exact in_rd hs (by omega) (by decide)
  unfold gEnt
  rw [WP.block_append_iff]
  refine wld (by decide) (rr s ⟨rfl, rfl, rfl⟩ _ (by decide)) fun s₁ q1 => ?_
  refine wld (by decide) (rr s₁ ⟨q1.gpr, q1.rd, q1.wr⟩ _ (by decide)) fun s₂ q2 => ?_
  have g2 := q2.gpr.trans q1.gpr
  have m2 := q2.mem.trans q1.mem
  refine wld (by decide) (rr s₂ ⟨g2, q2.rd.trans q1.rd, q2.wr.trans q1.wr⟩ _ (by decide)) fun s₃ q3 => ?_
  have g3 := q3.gpr.trans g2
  have m3 := q3.mem.trans m2
  refine wld (by decide) (rr s₃ ⟨g3, q3.rd.trans (q2.rd.trans q1.rd), q3.wr.trans (q2.wr.trans q1.wr)⟩ _ (by decide)) fun s₄ q4 => ?_
  refine wpan (by decide) fun s₅ q5 => wpan (by decide) fun s₆ q6 => WP.block_nil ?_
  have k1 {k : Nat} (hk4 : k < 4) := kq h10 hk (i := 16 + maskAt 2) (by decide) hk4
  have k2 {k : Nat} (hk4 : k < 4) := kq (s := s₁) (q1.gpr ▸ h10) (q1.mem ▸ hk) (i := 16 + maskAt 3) (by decide) hk4
  have k3 {k : Nat} (hk4 : k < 4) := kq (s := s₂) (g2 ▸ h10) (m2 ▸ hk) (i := 8) (by decide) hk4
  have k4 {k : Nat} (hk4 : k < 4) := kq (s := s₃) (g3 ▸ h10) (m3 ▸ hk) (i := 12) (by decide) hk4
  have L0 : GI 0 s s₆ := by
    refine ⟨q6.gpr.trans (q5.gpr.trans (q4.gpr.trans g3)), q6.mem.trans (q5.mem.trans (q4.mem.trans m3)),
      q6.rd.trans (q5.rd.trans (q4.rd.trans (q3.rd.trans (q2.rd.trans q1.rd)))), q6.wr.trans (q5.wr.trans (q4.wr.trans (q3.wr.trans (q2.wr.trans q1.wr)))),
      fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [q6.old 29 (by decide) (by decide), q5.old 29 (by decide) (by decide), q4.old 29 (by decide) (by decide), q3.old 29 (by decide) (by decide),
        q2.old 29 (by decide) (by decide), q1.new k hk']
      refine Eq.trans (k1 hk') ?_
      clear k1 k2 k3 k4; revert k; decide
    · rw [q6.old 27 (by decide) (by decide), q5.new k hk', q4.old 27 (by decide) (by decide), q3.new k hk', q4.old 26 (by decide) (by decide),
        q3.old 26 (by decide) (by decide), q2.new k hk']
      refine Eq.trans (congr (congrArg _ (k3 hk')) (k2 hk')) ?_
      clear k1 k2 k3 k4; revert k; decide
    · rw [q6.new k hk', q5.old 28 (by decide) (by decide), q4.new k hk', q5.old 26 (by decide) (by decide), q4.old 26 (by decide) (by decide),
        q3.old 26 (by decide) (by decide), q2.new k hk']
      refine Eq.trans (congr (congrArg _ (k4 hk')) (k2 hk')) ?_
      clear k1 k2 k3 k4; revert k; decide
  have key : ∀ n ≤ 11, WP isa (.block ((List.range n).flatMap gLimb)) s₆ (GI n s) := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil L0
    | succ n ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ht => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact glimb_ok (by omega) ht hx hy hr
  refine WP.mono (key 11 (by decide)) fun t h => ⟨⟨h.gpr, h.mem, h.rd, h.wr⟩, ?_⟩
  have en (i : Nat) (hi : i < 11) (k : Nat) (hk : k < 4) : (envOf t).v (0 + i) k = (limG s.mem (s.gpr .rdx) i k).toInt := by
    rw [Nat.zero_add, ← h.lim i hi k hk]; rfl
  have h0 := hd_nat (m := p) (nn_lt hx) fun i hi => (en i hi 0 (by decide)).trans (lim_int _ hi)
  have h1 := hd_nat (m := p) (nn_lt hy) fun i hi => (en i hi 1 (by decide)).trans (lim_int _ hi)
  rw [nn_val] at h0 h1
  refine entR_of h0 h1 ?_ ?_
  · rw [(eX23 _ _).1]; exact hd_zero fun i hi => en i hi 2 (by decide)
  · rw [(eX23 _ _).2]; exact hd_zero fun i hi => en i hi 3 (by decide)

end

/-! ## An entry added to the accumulator -/

theorem sg_sint {x : BitVec 64} (h : -2 ^ 62 ≤ x.toInt ∧ x.toInt ≤ 2 ^ 62) (b : Bool) : ((x ^^^ sg b) - sg b).toInt = if b then -x.toInt else x.toInt := by
  cases b with
  | false => simp [sg]
  | true =>
    simp only [sg, ite_true]
    rw [show (x ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = -x by rw [BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]; congr 1, BitVec.toInt_neg]
    exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The sign of lane `k`. -/
def lsg (b : Bool) (k : Nat) : BitVec 64 := if k = 1 then sg b else 0

/-- The `y` of the element in the registers with a sign. -/
theorem sign_ok {s : State} {b : Bool} (h9 : s.gpr .r9 = sg b) {x y : Fin p} (hE : EntR x y s) :
    WP isa (.block (([.eop (.vmovq (v 30) .r9), prm 30 30 1 0 1 1] : List Instr) ++ (List.range 11).flatMap fun i => [.eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30])) s fun t =>
      (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ EntR x (sgn b y) t := by
  rw [WP.block_append_iff]
  refine wmovq (by decide) fun s₁ q1 => wprm (by decide) fun s₂ q2 => WP.block_nil ?_
  have m30 : ∀ k < 4, qv s₂ (v 30) k = lsg b k := fun k hk => by
    rw [q2.new k hk]
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl
    · exact q1.new 1 (by decide)
    · exact (q1.new 0 (by decide)).trans h9
    · exact q1.new 1 (by decide)
    · exact q1.new 1 (by decide)
  have key : ∀ n ≤ 11, WP isa (.block ((List.range n).flatMap fun i => [.eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30])) s₂ fun t =>
      (t.gpr = s₂.gpr ∧ t.mem = s₂.mem ∧ t.rd = s₂.rd ∧ t.wr = s₂.wr) ∧ (∀ k < 4, qv t (v 30) k = lsg b k) ∧
        (∀ i < n, ∀ k < 4, qv t (v i) k = (qv s₂ (v i) k ^^^ lsg b k) - lsg b k) ∧ ∀ i, n ≤ i → i < 11 → ∀ k < 4, qv t (v i) k = qv s₂ (v i) k := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, m30, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ _ _ => rfl⟩
    | succ n ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ⟨⟨tg, tm, tr, tw⟩, t30, tl, tn⟩ => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine wxor (by omega) fun u q3 => wpsb (by omega) fun u' q4 => WP.block_nil ?_
      refine ⟨⟨q4.gpr.trans (q3.gpr.trans tg), q4.mem.trans (q3.mem.trans tm), q4.rd.trans (q3.rd.trans tr), q4.wr.trans (q3.wr.trans tw)⟩,
        fun k hk => by rw [q4.old 30 (by decide) (by omega), q3.old 30 (by decide) (by omega), t30 k hk], fun i hi k hk => ?_,
        fun i hi hi' k hk => by rw [q4.old i (by omega) (by omega), q3.old i (by omega) (by omega), tn i (by omega) hi' k hk]⟩
      by_cases e : i = n
      · subst e
        rw [q4.new k hk, q3.new k hk, q3.old 30 (by decide) (by omega), t30 k hk, tn i (Nat.le_refl _) (by omega) k hk]
      · rw [q4.old i (by omega) e, q3.old i (by omega) e, tl i (by omega) k hk]
  refine WP.mono (key 11 (by decide)) fun t ⟨⟨tg, tm, tr, tw⟩, _, tl, _⟩ => ?_
  refine ⟨⟨tg.trans (q2.gpr.trans q1.gpr), tm.trans (q2.mem.trans q1.mem), tr.trans (q2.rd.trans q1.rd), tw.trans (q2.wr.trans q1.wr)⟩, ?_⟩
  have en (i : Nat) (hi : i < 11) (k : Nat) (hk : k < 4) : (envOf t).v (0 + i) k = ((qv s (v i) k ^^^ lsg b k) - lsg b k).toInt := by
    rw [Nat.zero_add, ← q1.old i (by omega) (by omega) k, ← q2.old i (by omega) (by omega) k, ← tl i hi k hk]; rfl
  have es (i k : Nat) : (envOf s).v (0 + i) k = (qv s (v i) k).toInt := by rw [Nat.zero_add]; rfl
  have same (k : Nat) (hk : k < 4) (h1 : k ≠ 1) {z : Fin p} (h : Hd 0 11 s ⟨0, k, 1⟩ z) : Hd 0 11 t ⟨0, k, 1⟩ z := by
    have e (i : Nat) (hi : i < 11) : (envOf t).v (0 + i) k = (envOf s).v (0 + i) k := by
      rw [en i hi k hk, es]; unfold lsg; rw [ite_eq_right h1]; congr 1; simp
    have h' := (hd_reg (by decide)).1 h
    exact (hd_reg (by decide)).2 ⟨fun j hj => by rw [e j hj]; exact h'.1 j hj, by
      rw [← h'.2]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))⟩
  have neg {m : Nat} [NeZero m] {z : Fin m} (h : Hd 0 11 s ⟨0, 1, 1⟩ z) : Hd 0 11 t ⟨0, 1, 1⟩ (sgn b z) := by
    have h' := (hd_reg (by decide)).1 h
    have bd (i : Nat) (hi : i < 11) := h'.1 i hi
    have e (i : Nat) (hi : i < 11) : (envOf t).v (0 + i) 1 = if b then -(envOf s).v (0 + i) 1 else (envOf s).v (0 + i) 1 := by
      have := bd i hi
      have u0 : un 11 = 3 * 2 ^ 55 := rfl
      have u1 : (1 - X86_64.nn 11) * un 11 = 3 * 2 ^ 55 := rfl
      rw [es] at this
      rw [en i hi 1 (by decide), es]; exact sg_sint (by omega) b
    refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [e j hj]; have := bd j hj; have u1 : (1 - X86_64.nn 11) * un 11 = un 11 := rfl; split <;> omega, ?_⟩
    cases b with
    | false => exact (congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))).trans h'.2
    | true =>
      have h1 : nR 11 t 0 1 = 0 + (-1) * nR 11 s 0 1 := by
        have := sumL_lin (fun _ => 0) (fun i => (envOf s).v (0 + i) 1) (-1) (wds 11) (List.range 11)
        refine Eq.trans ?_ this
        exact sumL_congr fun j hj => by rw [e j (List.mem_range.1 hj)]; simp only [ite_true]; omega
      rw [h1, show (0 : Int) + (-1) * nR 11 s 0 1 = 0 - nR 11 s 0 1 by omega, ofI_sub, h'.2, ofI_zero]
      show 0 - z = -z
      grind
  exact entR_of (same 0 (by decide) (by decide) (hE 0 (by decide))) (neg (hE 1 (by decide))) (same 2 (by decide) (by decide) (hE 2 (by decide)))
    (same 3 (by decide) (by decide) (hE 3 (by decide)))

section
variable {base : Addr}

theorem one_ok {s : State} (hs : Scr s base 8192) :
    WP isa (.block [.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax]) s fun t =>
      (word t.mem base 3352 = 1 ∧ Unch base [(3352, 8)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc (SLOTS + 24)) = t.gpr .rdi + BitVec.ofNat 64 3352 := ea_sc t _
  have w := in_wr hs (d := 3352) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, hdi, w]
  exact ⟨word_writeW_self .., (writeW_outside s.mem base _ (by omega)).unch⟩

end

/-! ## Digits -/

open VG.Impl.Weierstrass.X86_64 (Joint.Cfg)
open VG.Impl.Weierstrass.X86_64
open VG.Proof.X25519.X86_64 (Keeps)

/-- What the loop's blocks write, with any instruction set. -/
def jlW : List (Nat × Nat) := [(3328, 2560)]

/-- The loop's parts of the working space are apart, the scalars at `a` and `b` too. -/
structure JLay (c : Joint.Cfg) (a b : Nat) : Prop where
  n : c.K.M.n = 9
  g9 : c.gw = 9
  ap : JApart c 16384 jlW
  sc : ∀ x ∈ [a, b], (x + 72 ≤ 3328 ∨ 5888 ≤ x) ∧ x + 72 ≤ 8192

/-- The registers the passes change. -/
def pR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r15]

section
variable {c : Joint.Cfg} {base T : Addr} {a b u v : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {Tq : Nat → Fin p × Fin p} {E : Nat → Fe Cv}

/-- The sign and the magnitude of a digit of eight bits. -/
theorem mag_ok (w k j : Nat) (hw : w = 5 ∨ w = 7) {s : State} (h8 : s.gpr .r8 = (FastNaf.byte w k j).setWidth 64) :
    WP isa (.block (signMag 8)) s fun t => ((t.gpr .r8 = BitVec.ofNat 64 (FastNaf.magnitude w k j) ∧ t.gpr .r9 = sg (FastNaf.negative w k j)) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .r8, .r9] s t := by
  have h9 : w ≠ 9 := by omega
  have em := FastNaf.byte_magnitude w k j h9
  have en := FastNaf.byte_negative w k j h9
  have e8 : (s.gpr .r8).toNat = (FastNaf.byte w k j).toNat := by rw [h8, BitVec.toNat_setWidth]; have := (FastNaf.byte w k j).isLt; omega
  have sm := signMag_ok (Or.inl rfl) s (by rw [e8]; exact BitVec.isLt _)
  rw [e8, show 2 ^ (8 - 1) = 128 from rfl, show 2 ^ 8 = 256 from rfl, em, en] at sm
  exact sm

/-- The read of the generator's digit, in sixteen bits. -/
theorem gRead_ok (hL : JLay c a b) {s : State} (hs : Scr s base 16384) (hc : JIn c base T 16384 u v Q row E s) {j : Nat} (hj : j < 522)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) : WP isa (.block (Impl.Weierstrass.X86_64.Joint.fixedRead c)) s fun a =>
      a.gpr .r8 = (FastNaf.word u j).setWidth 64 ∧ a.zf = some (decide (FastNaf.magnitude 9 u j = 0)) ∧ Keeps [.r8] s a := by
  have h9 := hL.g9
  have hn := hL.n
  have hh := (hL.ap.bits (c.gBits, jointGLen c) (by simp)).2
  dsimp only at hh
  rw [Impl.Weierstrass.X86_64.Joint.fixedRead, ite_eq_left h9]
  have hl : jointGLen c = 2 * (64 * c.K.M.n + 1) := by rw [jointGLen, ite_eq_left h9]
  have g0 := hc.input.generator (2 * j) (by omega)
  have g1 := hc.input.generator (2 * j + 1) (by omega)
  rw [jointGByte, ite_eq_left h9, FastNaf.wbyte] at g0 g1
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, Nat.mul_zero] at g0
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, Nat.mul_one, ← Nat.add_assoc] at g1
  refine WP.mono (nafRead16_ok hs (by omega) hb g0 g1) fun a ⟨a8, az, ka⟩ => ⟨a8, ?_, ka⟩
  rw [az]
  congr 1
  exact decide_eq_decide.mpr (FastNaf.word_zero_iff u j)

end

/-! ## The whole of the joint multiplication

The working space and the copies around the window, which the AVX2 joint multiplication shares. -/

/-- The working space: where the field's constants, `Q` and the result are. -/
structure JWLay (c : Joint.Cfg) (M : Impl.Mont.Mod) : Prop where
  n : c.K.M.n = 9
  mp : MP M
  mod : ∀ {mem : Mem} {base : Addr}, ModOkW c.K.M 16384 p mem base → ModOkW M 8192 p mem base
  mo : c.K.M.mo = 64
  ro : ∀ x ∈ winRo c.K, x + 72 ≤ 1072 ∨ x = 2800 ∨ x = 2944 ∨ x = 3160
  pt : c.K.P.x = 2800 ∧ c.K.P.y = 3160 ∧ c.K.P.z = 424
  res : c.K.R.x = 1072 ∧ c.K.R.y = 1144 ∧ c.K.R.z = 1216
  jl : JLay (digitsAt c) 3016 3088
  prep : JointPrepLayout (digitsAt c) 16384 3016 3088
  rng : jointPrepRanges (digitsAt c) = [(8192, 1160), (1656, 584)]
  naf : Lay (digitsAt c).K.M 16384 (· ∈ nafSlots (digitsAt c).K)

/-- What the code writes, but for the other method. -/
def jwW : List (Nat × Nat) := [(1072, 1224), (2440, 272), (3016, 144), (3328, 4864), (8192, 1160)]

theorem tmv_tm {n : Nat} (h : n = 9) (base : Addr) (s : State) (x : Nat) : tmv Cv n base s x = tm base s.mem x := by subst h; rfl
theorem wv9 {n : Nat} (h : n = 9) (m : Mem) (base : Addr) (x : Nat) : wordsVal m base x n = wordsVal m base x 9 := by subst h; rfl

/-- What the code starts from: the state of the joint method, whose digits of the
generator are past the first 8 KiB of the working space, and those 8 KiB, where
the field's functions work. -/
structure JS (c : Joint.Cfg) (base T : Addr) (srcU srcV u v : Nat) {G : Point Cv} (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c))
    (E : Nat → Fe Cv) (s : State) : Prop extends JSt c base T 16384 srcU srcV u v row E s where
  scr8 : Scr s base 8192

/-- The working space at `rdi`, in a state that writes what another did. -/
theorem scr_move {base : Addr} {Z : Nat} {s t : State} (h : Scr s base Z) (hd : t.gpr .rdi = base) (hw : t.wr = s.wr) : Scr t base Z :=
  ⟨hd, by rw [hw]; exact h.wr, h.nowrap⟩

section
variable {c : Joint.Cfg} {M : Impl.Mont.Mod} {base T : Addr} {a b u v : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv}

/-- What the code starts from, with the scalars elsewhere. -/
theorem JS.move (hL : JWLay c M) {s t : State} (h : JS c base T a b u v row E s) (st : Scr t base 8192)
    (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) (hs : t.syms = s.syms) (U : Unch base jwW s.mem t.mem) {a' b' : Nat}
    (ha : wordsVal t.mem base a' 9 = u) (hb : wordsVal t.mem base b' 9 = v) : JS c base T a' b' u v row E t := by
  have hn := hL.n
  have hnw := h.field.scr.nowrap
  refine ⟨⟨Weierstrass.X86_64.Inv.of_unch h.field (scr_move h.field.scr st.rdi hwr) U (fun x hx => ?_) (fun x hx w hw => ?_) (fun w hw => ?_), fun a ha hb ho => ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := hL.ro x hx; rw [hn]; omega
  · have := hL.ro x hx
    rw [hn]
    simp only [jwW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · rw [hn, hL.mo]
    simp only [jwW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
  · refine (h.gen a ha hb ho).keep_of_mem hs hrd hwr fun z hz => U z fun w hw => ?_
    simp only [jwW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · rw [wv9 hn]; exact ha
  · rw [wv9 hn]; exact hb
  · exact ⟨by rw [hrd, hwr]; exact h.gtab.1, h.gtab.2⟩
  · exact st

/-- A pair of scalars copied. -/
theorem jcopy_ok {s : State} (hs : Scr s base 8192) {x y x' y' : Nat} (h : (x, y, x', y') = (2512, 2584, 3016, 3088) ∨ (x, y, x', y') = (3016, 3088, 2512, 2584)) :
    WP isa (.block (Impl.Weierstrass.X86_64.copy 9 x' x ++ Impl.Weierstrass.X86_64.copy 9 y' y)) s fun t =>
      (wordsVal t.mem base x' 9 = wordsVal s.mem base x 9 ∧ wordsVal t.mem base y' 9 = wordsVal s.mem base y 9) ∧ Scr t base 8192 ∧ KeepRegs [.rax] s t ∧
        Unch base jwW s.mem t.mem := by
  have hh : x' + 72 ≤ 8192 ∧ y' + 72 ≤ 8192 ∧ x + 72 ≤ 8192 ∧ y + 72 ≤ 8192 ∧ (x' ≤ x ∨ x + 72 ≤ x') ∧ (y' ≤ y ∨ y + 72 ≤ y') ∧
      (∀ w ∈ [(x', 8 * 9)], y + 8 * 9 ≤ w.1 ∨ w.1 + w.2 ≤ y) ∧ (∀ w ∈ [(y', 8 * 9)], x' + 8 * 9 ≤ w.1 ∨ w.1 + w.2 ≤ x') ∧
      ∀ w ∈ [(x', 8 * 9)] ++ [(y', 8 * 9)], ∃ w' ∈ jwW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hh
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 9 hs h1 h3 h5) fun d ⟨ex, kx, ox⟩ => ?_
  have sd := hs.of_keepRegs kx (by decide)
  refine WP.mono (copy_ok 9 sd h2 h4 h6) fun t ⟨ey, ky, oy⟩ => ?_
  exact ⟨⟨(oy.unch.wordsVal h8 (by omega)).trans ex, ey.trans (ox.unch.wordsVal h7 (by omega))⟩, sd.of_keepRegs ky (by decide), kx.trans ky,
    (ox.unch.trans oy.unch).cover h9⟩

theorem JS.digits {s : State} (h : JS c base T a b u v row E s) : JSt (digitsAt c) base T 16384 a b u v row E s :=
  ⟨h.field, h.gen, h.u, h.v, h.gtab⟩

end

/-! ### The result -/

theorem out_val {m : Nat} [NeZero m] (X Y : Fin m) : 2 * (2 * X) = 4 * X ∧ 2 * (4 * Y) = 8 * Y := by constructor <;> grind -lia

section
variable {c : Joint.Cfg} {M : Impl.Mont.Mod} {base T : Addr} {u v : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv}

/-- `R` as the accumulator in the vectors was. -/
structure JRes (c : Joint.Cfg) (base T : Addr) (u v : Nat) {G : Point Cv}
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (acc : Acc3 p) (t : State) : Prop where
  st : JS c base T 3016 3088 u v row E t
  lt : ∀ x ∈ [1072, 1144, 1216], wordsVal t.mem base x 9 < p
  x : tm base t.mem 1072 = 4 * (tr acc).1
  y : tm base t.mem 1144 = 8 * (tr acc).2.1
  z : tm base t.mem 1216 = 2 * (tr acc).2.2

theorem inv_eq {C : Curve} {X Y Z X' Y' Z' : Fe C} {A : Point C} (h : InvJ C X' Y' Z' A) (hx : X = X') (hy : Y = Y') (hz : Z = Z') : InvJ C X Y Z A := by
  subst hx hy hz; exact h

theorem jfin_of (hL : JWLay c M) (hC : Law Cv) (h2 : (2 : Fe Cv) ≠ 0) {acc : Acc3 p} {A : Point Cv} (h : AccPt (C := Cv) acc A) {t : State}
    (r : JRes c base T u v row E acc t) (hz : 2 * (tr acc).2.2 ≠ 0) : JFin c base 16384 A t := by
  have hn := hL.n
  obtain ⟨rx, ry, rz⟩ := hL.res
  have := accPt_out hC h2 h hz
  have ex := r.x
  have ey := r.y
  have ez := r.z
  refine ⟨r.st.field.scr, by rw [wv9 hn, rx]; exact r.lt _ (by simp), by rw [wv9 hn, rz]; exact r.lt _ (by simp), ?_⟩
  rw [tmv_tm hn, tmv_tm hn, tmv_tm hn, rx, ry, rz]
  exact inv_eq this ex ey ez

/-- The other method, for when the vectors' leaves `Z` zero. -/
def WinOk (c : Joint.Cfg) (base T : Addr) (u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (W : List (Nat × Nat)) (win : Prog isa) : Prop :=
  ∀ s, JS c base T 2512 2584 u v row E s → WP isa win s fun t => JFin c base 16384 (add (mul u G) (mul v Q)) t ∧ Unch base W s.mem t.mem

theorem jback_ok (hL : JWLay c M) {s : State} (h : JS c base T 3016 3088 u v row E s) :
    WP isa (.block (Impl.Weierstrass.X86_64.copy 9 2512 3016 ++ Impl.Weierstrass.X86_64.copy 9 2584 3088)) s fun t =>
      JS c base T 2512 2584 u v row E t ∧ Unch base jwW s.mem t.mem := by
  have hn := hL.n
  refine WP.mono_syms (jcopy_ok h.scr8 (Or.inr rfl)) fun t ⟨⟨eu, ev⟩, st, kt, ut⟩ sy => ?_
  exact ⟨h.move hL st kt.rd kt.wr sy ut (eu.trans (by rw [← wv9 hn]; exact h.u)) (ev.trans (by rw [← wv9 hn]; exact h.v)), ut⟩

theorem jcopied_ok (hL : JWLay c M) {s : State} (h : JS c base T 2512 2584 u v row E s) :
    WP isa (.block (Impl.Weierstrass.X86_64.copy 9 3016 2512 ++ Impl.Weierstrass.X86_64.copy 9 3088 2584)) s fun t =>
      JS c base T 3016 3088 u v row E t ∧ Unch base jwW s.mem t.mem := by
  have hn := hL.n
  refine WP.mono_syms (jcopy_ok h.scr8 (Or.inl rfl)) fun t ⟨⟨eu, ev⟩, st, kt, ut⟩ sy => ?_
  exact ⟨h.move hL st kt.rd kt.wr sy ut (eu.trans (by rw [← wv9 hn]; exact h.u)) (ev.trans (by rw [← wv9 hn]; exact h.v)), ut⟩

end

end VG.Proof.Fe48.X86_64.P521
