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

/-- The limbs of an entry of `Q`'s table. -/
theorem qEnt_ok {s : State} (hs : Scr s base 8192) {o : Nat} (ho : o + 352 ≤ 8192) (hd : s.gpr .rdx = base + BitVec.ofNat 64 o) {x y : Fin p}
    (he : ∀ c < 4, MEnt 11 base s.mem (o + 8 * c) 1 (eX x y c)) :
    WP isa (.block qEnt) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ EntR x y t := by
  have key : ∀ n ≤ 11, WP isa (.block ((List.range n).map fun i => .evLoad (v i) (at_ .rdx (32 * i)))) s fun t =>
      (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ ∀ i < n, ∀ k < 4, qv t (v i) k = word s.mem base (o + 32 * i + 8 * k) := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro h
      rw [List.range_succ, List.map_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ⟨⟨tg, tm, tr, tw⟩, tl⟩ => ?_
      have e : t.ea (at_ .rdx (32 * n)) = base + BitVec.ofNat 64 (o + 32 * n) := by rw [Fe48.X86_64.ea_at, tg, hd, Offset.add_add]
      refine wld (by omega) (by rw [e, tr, tw]; exact in_rd hs (by omega) (by decide)) fun u q => WP.block_nil ?_
      refine ⟨⟨q.gpr.trans tg, q.mem.trans tm, q.rd.trans tr, q.wr.trans tw⟩, fun i hi k hk => ?_⟩
      by_cases hin : i = n
      · subst hin
        rw [q.new k hk, e, tm, Offset.add_add]
      · rw [q.old i (by omega) hin]; exact tl i (by omega) k hk
  refine WP.mono (key 11 (by decide)) fun t ⟨h, hl⟩ => ⟨h, fun i hi => ?_⟩
  have hi : i < 4 := hi
  have en (j : Nat) (hj : j < 11) : (envOf t).v (0 + j) i = (word s.mem base (o + 8 * i + 32 * j)).toInt := by
    rw [Nat.zero_add, Nat.add_right_comm, ← hl j hj i hi]; rfl
  have : Hd 0 11 t ⟨0, i, 1⟩ (eX x y i) := (hd_reg (by decide)).2 ⟨fun j hj => by rw [en j hj]; exact (he i hi).bd j hj, by
    rw [← (he i hi).val]; exact congrArg _ (sumL_congr fun j hj => en j (List.mem_range.1 hj))⟩
  rcases VG.X86_64.cases4 hi with rfl | rfl | rfl | rfl <;> exact this

end

/-! ## An entry added to the accumulator -/

/-- The accumulator's slots after a doubling. -/
abbrev accT : List Ent := accK.drop 4

/-- The accumulator in the vectors. -/
structure AccR (s : State) (acc : Acc3 p) : Prop where
  r15 : s.gpr .r15 = flg acc
  h : Holds 0 11 s accK (accX (tr acc).1 (tr acc).2.1 (tr acc).2.2)

/-- The accumulator in its slots, where the registers hold something else. -/
structure AccM (s : State) (acc : Acc3 p) : Prop where
  r15 : s.gpr .r15 = flg acc
  h : Holds 0 11 s accT fun i => accX (tr acc).1 (tr acc).2.1 (tr acc).2.2 (i + 4)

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
def lW : List (Nat × Nat) := [(3328, 1952)]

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

def stO : List Out := [⟨136, 0, [⟨0, 1, false⟩]⟩, ⟨136, 1, [⟨1, 1, false⟩]⟩, ⟨136, 2, [⟨2, 1, false⟩]⟩, ⟨136, 3, [⟨3, 1, false⟩]⟩] ++
  (List.range 7).map fun i => ⟨(accT.getD i .zero).b, (accT.getD i .zero).k, [⟨4 + i, 1, false⟩]⟩
theorem st_chk : linChk par0 11 (one4 ++ accT) stO ((List.range 11).map fun i => sts 11 SLOTS SE i i) = some () := by decide +kernel

theorem holds_app {m : Nat} [NeZero m] {t : State} {f g : Nat → Fin m} {K : List Ent} (hf : Holds 0 11 t one4 f) (hg : Holds 0 11 t K g) :
    Holds 0 11 t (one4 ++ K) fun i => if i < 4 then f i else g (i - 4) := Holds.mk hf hg

theorem st_out {m : Nat} [NeZero m] {t : State} {X : Nat → Fin m} (h : Holds 0 11 t (outK (one4 ++ accT) stO) (outX X stO)) :
    Holds 0 11 t xyK X ∧ Holds 0 11 t accT fun i => X (4 + i) := by
  have h' : Holds 0 11 t (xyK ++ accT) X := holds_le h (by decide) fun i hi => by
    rcases lt11 (show i < 11 from hi) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact one_term _ _
  exact Holds.app h'

theorem saveE_ok {base : Addr} {s : State} (h : Rdy base s) {b : Bool} (h9 : s.gpr .r9 = sg b) {x y : Fin p} (hE : EntR x y s) {acc : Acc3 p} (hA : AccM s acc) :
    WP isa (.block saveE) s fun t => LK base [] s t ∧ EntL x (sgn b y) t ∧ AccM t acc := by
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
    WP isa (.block qAddr) s fun t => (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (5376 + 352 * (m - 1)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold qAddr
  have e : (BitVec.ofNat 32 TB).signExtend 64 = BitVec.ofNat 64 5376 := by decide
  have e2 : BitVec.ofNat 64 ((BitVec.ofNat 64 (2 * m - 1) >>> 1).toNat * ((352 : BitVec 32).setWidth 64).toNat) = BitVec.ofNat 64 (352 * (m - 1)) := by
    have : ∀ m < 9, 1 ≤ m → BitVec.ofNat 64 ((BitVec.ofNat 64 (2 * m - 1) >>> 1).toNat * ((352 : BitVec 32).setWidth 64).toNat) = BitVec.ofNat 64 (352 * (m - 1)) := by decide
    exact this m (by omega) h1
  xrun [e, hr]
  rw [e2, BitVec.add_comm (BitVec.ofNat 64 (352 * (m - 1))), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 5376]

section
variable {base : Addr}

/-- The limbs of the entry's last lane zero but the first. -/
theorem zl_ok {s : State} (hs : Scr s base 8192) (hax : s.gpr .rax = 0) : ∀ n ≤ 10,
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

/-- The element 1. -/
theorem ment_one {m : Nat} [NeZero m] {M : Mem} {o : Nat} (h0 : word M base o = 1) (h : ∀ i < 10, word M base (o + 32 * (i + 1)) = 0) : MEnt 11 base M o 1 (1 : Fin m) := by
  have e (j : Nat) (hj : j < 11) : (word M base (o + 32 * j)).toInt = if j = 0 then 1 else 0 := by
    cases j with
    | zero => rw [Nat.mul_zero, Nat.add_zero, h0]; rfl
    | succ j => rw [h j (by omega)]; rfl
  refine ⟨fun j hj => by rw [e j hj]; split <;> decide, ?_⟩
  rw [show numL (fun j => (word M base (o + 32 * j)).toInt) 11 = numL (fun j => if j = 0 then 1 else 0) 11 from sumL_congr fun j hj => e j (List.mem_range.1 hj),
    show numL (fun j => if j = 0 then 1 else 0) 11 = ((1 : Nat) : Int) by decide, ofI_natCast]
  rfl

theorem holds_xy {m : Nat} [NeZero m] {t : State} {x y : Fin m} (h0 : Hd 0 11 t ⟨136, 0, 1⟩ x) (h1 : Hd 0 11 t ⟨136, 1, 1⟩ y) (h2 : Hd 0 11 t ⟨136, 2, 1⟩ (0 : Fin m))
    (h3 : Hd 0 11 t ⟨136, 3, 1⟩ (1 : Fin m)) : Holds 0 11 t xyK (xyX x y) := by
  intro i hi
  rcases VG.X86_64.cases4 hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem jset_ok {s : State} (h : Rdy base s) {x y : Fin p} (hE : EntL x y s) :
    WP isa jset.inline s fun t => LK base [.rax, .r15] s t ∧ t.gpr .r15 = 1 ∧ Holds 0 11 t accK (accX x y 1) := by
  have hn := h.scr.nowrap
  have e0 : jset.inline = .seq (.block ((([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ (((List.range 10).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax) ++
    (([.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax] : List Instr) ++ getE)))))
    (.seq (.block (carI ++ sqrI)) (.block (set1 11 SLOTS ++ (([.mov32 .r15 (.imm 1)] : List Instr) ++ load 11 SLOTS)))) := by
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
  refine WP.mono (zl_ok sa ax 10 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (one_ok sb) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((3352, 8) :: (List.range 10).map fun i => (3352 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have hW : ∀ w ∈ ((3352, 8) :: (List.range 10).map fun i => (3352 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 3328 ≤ w.1 ∧ w.1 + w.2 ≤ 3680 := by decide
  have kl (l : Nat) (hl : l < 3) {z : Fin p} (h' : Hd 0 11 s ⟨136, l, 1⟩ z) : Hd 0 11 c ⟨136, l, 1⟩ z :=
    hd_unch h.scr.rdi sc'.rdi U ⟨(by decide : 32 ≤ 136), (by decide : 136 + 11 ≤ 2 ^ 20), (by dsimp only; omega)⟩ (fun w hw j hj => by
      have := hW w hw; dsimp only; omega) h'
  have Hc : Holds 0 11 c xyK (xyX x y) := by
    have e2 := hE 2 (by decide)
    rw [(eX23 x y).1] at e2
    exact holds_xy (kl 0 (by decide) (hE 0 (by decide))) (kl 1 (by decide) (hE 1 (by decide))) (kl 2 (by decide) e2)
      ((ment_hd sc'.rdi (by decide)).2 (ment_one c3 fun i hi => by rw [Uc.word (by simp; omega) (by omega)]; exact zb i hi))
  have lc : LK base [.rax] s c := ⟨(ka.trans (kb.mono (by simp))).trans kc, U.cover fun w hw => ⟨_, List.mem_singleton.2 rfl, by
    have := hW w hw; dsimp only; omega⟩⟩
  have rc := h.lk lc (by decide)
  refine WP.mono (getE_ok rc.ctx Hc) fun f ⟨vf, hf⟩ => ?_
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

theorem add_in' {m : Nat} [NeZero m] {t : State} {X Y Z x y : Fin m} {f : Nat → Fin m} (hA : Holds 0 11 t accT fun i => accX X Y Z (i + 4)) (hE : Holds 0 11 t xyK f)
    (h0 : f 0 = x) (h1 : f 1 = y) (h2 : f 2 = 0) (h3 : f 3 = 0) : Holds 0 11 t (entK 11 136) (addX X Y Z x y) := by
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

theorem addOrSet_ok {s : State} (h : Rdy base s) {x y : Fin p} (hE : EntL x y s) {acc : Acc3 p} (hA : AccM s acc) :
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
  have Ea : EntL x y a := holds_vk av am (ka.gpr _ (by decide)) hE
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

/-- What the loop's blocks write, with any instruction set. -/
def jlW : List (Nat × Nat) := [(3328, 2560)]

/-- The loop's parts of the working space are apart, the scalars at `a` and `b` too. -/
structure JLay (c : Joint.Cfg) (a b : Nat) : Prop where
  n : c.K.M.n = 9
  g9 : c.gw = 9
  ap : JApart c 16384 jlW
  sc : ∀ x ∈ [a, b], (x + 72 ≤ 3328 ∨ 5888 ≤ x) ∧ x + 72 ≤ 8192

/-- The table of `Q`'s odd multiples holds the points `Tq`. -/
def TabQ (base : Addr) (Tq : Nat → Fin p × Fin p) (m : Mem) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 8 → ∀ k < 4, MEnt 11 base m (5376 + 352 * (i - 1) + 8 * k) 1 (eX (Tq i).1 (Tq i).2 k)

theorem TabQ.unch {base : Addr} {Tq : Nat → Fin p × Fin p} {m m' : Mem} (h : TabQ base Tq m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 5376 ∨ 8192 ≤ w.1) : TabQ base Tq m' := fun i h1 h8 k hk => (h i h1 h8 k hk).congr fun j hj =>
  hU.word (fun w hw => (hW w hw).elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))) (by omega)

/-- What the loop reads: that, and the table of `Q`'s multiples, and the scalars, which it leaves. -/
structure JCore (c : Joint.Cfg) (base T : Addr) (a b u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p) (E : Nat → Fe Cv) (s : State) : Prop extends JIn c base T 16384 u v Q row E s where
  tab : TabQ base Tq s.mem
  su : wordsVal s.mem base a 9 = u
  sv : wordsVal s.mem base b 9 = v

/-- The registers the passes change. -/
def pR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r15]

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
    refine WP.mono (qEnt_ok rd.scr (o := 5376 + 352 * (m - 1)) (by omega) dd (x := (Tq m).1) (y := (Tq m).2) (by rw [dms]; exact hc.tab m (by omega) (by omega)))
      fun e ⟨⟨eg, em', er, ew⟩, He⟩ => ?_
    have le : LK base [] d e := .regs ⟨fun r _ => by rw [eg], er, ew⟩ em'
    have re := rd.lk le (by decide)
    refine WP.mono (saveE_ok re (b := N) (by rw [eg, kd.gpr _ (by decide)]; exact y9) He (Ad.mem em' le.keep (by decide))) fun f ⟨lf, Ef, Af⟩ => ?_
    have rf := re.lk lf (by decide)
    refine WP.mono (addOrSet_ok rf Ef Af) fun t ⟨lt, At⟩ => ⟨?_, At⟩
    exact ((((lx.trans ly).trans ld).trans (le.mono (by simp))).trans (lf.mono (by simp))).trans (lt.mono (by decide))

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
    obtain ⟨xv, yv⟩ : wordsVal s.mem (off T (144 * (gIdx true M - 1))) 0 9 = row.x M ∧
        wordsVal s.mem (off T (144 * (gIdx true M - 1))) 72 9 = row.y M := by
      have : ∀ n x y, n = 9 → wordsVal s.mem (off T (16 * n * (gIdx true M - 1))) 0 n = x →
          wordsVal s.mem (off T (16 * n * (gIdx true M - 1))) (8 * n) n = y →
          wordsVal s.mem (off T (144 * (gIdx true M - 1))) 0 9 = x ∧
            wordsVal s.mem (off T (144 * (gIdx true M - 1))) 72 9 = y := by
        intro n x y h h1 h2; subst h; exact ⟨h1, h2⟩
      exact this _ _ _ hn hrow.xval hrow.yval
    rw [hn] at dd
    refine WP.mono (gEnt_ok (by decide) rd.scr rd.r10 rd.kok (by rw [dd, dms, xv]; exact Nat.lt_trans hcan.1 p_lt) (by rw [dd, dms, yv]; exact Nat.lt_trans hcan.2 p_lt) (fun o ho' => by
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

theorem zeroA_chk : linChk par0 11 [] zeroJ (zeroA ++ load 11 SLOTS) = some () := by decide +kernel

theorem accX_zero {m : Nat} [NeZero m] (i : Nat) : accX (0 : Fin m) 0 0 i = 0 := by
  unfold accX
  split <;> grind -lia

theorem zero_acc {m : Nat} [NeZero m] {t : State} {x : Nat → Fin m} (h : Holds 0 11 t (outK [] zeroJ) (outX x zeroJ)) : Holds 0 11 t accK (accX (0 : Fin m) 0 0) :=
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

/-- With the table of `Q`'s odd multiples. -/
structure JTb (c : Joint.Cfg) (base T : Addr) (u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (s : State) : Prop where
  st : JS c base T 3016 3088 u v row E s
  tab : TabQ base (qTab Q) s.mem
  kok : KOk base s.mem

theorem tabQ_of (hC : Law Cv) (h1 : (1 : Fe Cv) ≠ 0) {m : Mem} (h : ∀ i < 8, EntA base Q m i) : TabQ base (qTab Q) m ∧ QPts (qTab Q) Q := by
  have key (i : Nat) (h1' : 1 ≤ i) (h8 : i ≤ 8) : InvJ Cv (qTab Q i).1 (qTab Q i).2 1 (mul (2 * i - 1) Q) ∧
      ∀ k < 4, MEnt 11 base m (5376 + 352 * (i - 1) + 8 * k) 1 (eX (qTab Q i).1 (qTab Q i).2 k) := by
    obtain ⟨x, y, hi, he⟩ := h (i - 1) (by omega)
    rw [show 2 * (i - 1) + 1 = 2 * i - 1 by omega] at hi
    obtain ⟨ex, ey, -⟩ := xyOf_inv (C := Cv) (x := x) (y := y) (A := mul (2 * i - 1) Q) hC hi h1
    have fin (X Y : Fin p) (ex : x = X) (ey : y = Y) : InvJ Cv X Y 1 (mul (2 * i - 1) Q) ∧
        ∀ k < 4, MEnt 11 base m (5376 + 352 * (i - 1) + 8 * k) 1 (eX X Y k) := by subst ex ey; exact ⟨hi, he⟩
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
  refine WP.seq (WP.mono_syms (vtab_ok (n := 7) (by decide) (by decide) (by decide) (by decide) hL.mp hI hC hO hM3 h2 hQ hQ0 h.scr8 h.field.scr (hL.mod h.field.mod) qx qy qi hone) fun d ⟨Fd, Cd, Ed⟩ sd => ?_)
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

theorem JS.digits {s : State} (h : JS c base T a b u v row E s) : JSt (digitsAt c) base T 16384 a b u v row E s :=
  ⟨h.field, h.gen, h.u, h.v, h.gtab⟩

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

theorem outT_chk : linChk par 11 accT out1O (out1 11 SLOTS) = some () := by decide +kernel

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

theorem JCore.st (hL : JWLay c M) {s : State} {Tq : Nat → Fin p × Fin p} (h : JCore (digitsAt c) base T 3016 3088 u v Q row Tq E s)
    (h8 : Scr s base 8192) : JS c base T 3016 3088 u v row E s :=
  ⟨⟨h.field, h.input.external, by rw [wv9 hL.n]; exact h.su, by rw [wv9 hL.n]; exact h.sv, h.gtab⟩, h8⟩

theorem jout_ok (hL : JWLay c M) {acc : Acc3 p} {s : State} {j : Nat} {Tq : Nat → Fin p × Fin p}
    (h : JInv (digitsAt c) base T 3016 3088 u v Q row Tq E j acc s) :
    WP isa (.seq (.seq (.block (out1 11 SLOTS)) (toW M).inline) (.block (Jacobian.zeroTest c.K.M.n 1216))) s fun t =>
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

/-- `jwindow` with its calls inlined. -/
def jwI (c : Joint.Cfg) (M : Impl.Mont.Mod) (inv win : Prog isa) : Prog isa :=
  .seq (.block (Impl.Weierstrass.X86_64.copy 9 3016 2512 ++ Impl.Weierstrass.X86_64.copy 9 3088 2584))
    (.seq (vtab M inv 7).inline (.seq (ent0 M).inline (.seq (Joint.prep (digitsAt c) 3016 3088) (.seq (.block jinit)
      (.seq (Code.loop (jstep (digitsAt c) addOrSet) .ne).inline
        (.seq (.block (out1 11 SLOTS)) (.seq (toW M).inline (.seq (.block (Jacobian.zeroTest c.K.M.n 1216))
          (.ite .e (.seq (.block (Impl.Weierstrass.X86_64.copy 9 2512 3016 ++ Impl.Weierstrass.X86_64.copy 9 2584 3088)) win) (.block []))))))))))

theorem jwindow_inline (c : Joint.Cfg) (M : Impl.Mont.Mod) (inv win : Prog isa) :
    (jwindow c M inv 2512 2584 3016 3088 win).inline = jwI c M inv win.inline := by
  simp only [jwindow, jwI, Code.inline, jointPrep_inline (c := digitsAt c), show RZ = 1216 from rfl]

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
  out : RegCT [.rdi, .r10] (.seq (.seq (.block (out1 11 SLOTS)) (toW M).inline) (.block (Jacobian.zeroTest c.K.M.n 1216)))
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

end VG.Proof.Fe48.X86_64.P521
