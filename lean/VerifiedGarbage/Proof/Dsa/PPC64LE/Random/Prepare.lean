module

public import VerifiedGarbage.Impl.Dsa.PPC64LE.Random
public import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
public import VerifiedGarbage.Proof.Dsa.DomainShape
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Random.Env
public import VerifiedGarbage.Proof.Dsa.RandomBytes
public import VerifiedGarbage.Proof.Dsa.RandomRange
public import VerifiedGarbage.Proof.Dsa.RandomResult
public import VerifiedGarbage.Spec.Dsa.Random
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Spec.RsaPss
public import VerifiedGarbage.TCB.Mem
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.PPC64LE.PreCheck
import VerifiedGarbage.Proof.Bignum.PPC64LE.PreLoad
import VerifiedGarbage.Proof.Dsa.PPC64LE.Sizes
import VerifiedGarbage.Proof.Dsa.RandomEncoding
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PowLit


/-! ### `Dsa.PPC64LE.Random.Copy`, which this module and modules that import it used -/

section

/-! ### `Dsa.PPC64LE.Random.Math`, which this module and modules that import it used -/

section

/-!
# DSA sampling on PPC64LE: the arithmetic of the registers

What the sampler's instructions compute, on 64-bit registers: the mask of
q's first significant octet (`smear_eq`, its bits smeared right), a masked
octet (`mask_byte`), the test of a short tape (`short_eq`), a step of the
borrow chain (`borrow_eq`), and the test of `q > 1` (`valid_eq`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Rnd

open VG

/-- The mask of the significant bits of a nonzero octet `n`. -/
abbrev maskOf (n : Nat) : Nat := 2 ^ (n.log2 + 1) - 1

/-- `x` with its bits smeared right, as the code computes it. -/
def smear (x : BitVec 64) : BitVec 64 :=
  ((x ||| x >>> 1) ||| (x ||| x >>> 1) >>> 2) ||| ((x ||| x >>> 1) ||| (x ||| x >>> 1) >>> 2) >>> 4

/-- The same on numbers. -/
def smearN (n : Nat) : Nat :=
  ((n ||| n >>> 1) ||| (n ||| n >>> 1) >>> 2) ||| ((n ||| n >>> 1) ||| (n ||| n >>> 1) >>> 2) >>> 4

theorem or_lt {a b : Nat} (ha : a < 256) (hb : b < 256) : a ||| b < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb

theorem shr_lt {a k : Nat} (ha : a < 256) : a >>> k < 256 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha

theorem ofNat_or {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

theorem ofNat_shr {a : Nat} (ha : a < 2 ^ 64) (k : Nat) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a >>> k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem smear_ofNat {n : Nat} (hn : n < 256) : smear (BitVec.ofNat 64 n) = BitVec.ofNat 64 (smearN n) := by
  have h1 : n ||| n >>> 1 < 256 := or_lt hn (shr_lt hn)
  have h2 : (n ||| n >>> 1) ||| (n ||| n >>> 1) >>> 2 < 256 := or_lt h1 (shr_lt h1)
  unfold smear smearN
  rw [ofNat_shr (by omega_using [hn]), ofNat_or (by omega_using [hn]) (by have := shr_lt (k := 1) hn; omega_using [this]),
    ofNat_shr (by omega_using [h1]), ofNat_or (by omega_using [h1]) (by have := shr_lt (k := 2) h1; omega_using [this]),
    ofNat_shr (by omega_using [h2]), ofNat_or (by omega_using [h2]) (by have := shr_lt (k := 4) h2; omega_using [this])]

theorem smearN_eq : ∀ n < 256, 0 < n → smearN n = maskOf n := by decide +kernel

/-- The mask of a nonzero octet. -/
theorem smear_eq {n : Nat} (hn : n < 256) (h0 : 0 < n) :
    smear (BitVec.ofNat 64 n) = BitVec.ofNat 64 (maskOf n) := by
  rw [smear_ofNat hn, smearN_eq n hn h0]

theorem maskOf_lt {n : Nat} (hn : n < 256) (h0 : 0 < n) : maskOf n < 256 := by
  have := (Nat.log2_lt (show n ≠ 0 by omega_using [h0])).mpr (show n < 2 ^ 8 by omega_using [hn])
  have : 2 ^ (n.log2 + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega_using [this])
  have := Nat.two_pow_pos (n.log2 + 1)
  simp only [maskOf]; omega_arith

/-- An octet masked in a register, stored as an octet. -/
theorem mask_byte (b : Byte) {M : Nat} (hM : M < 256) :
    (BitVec.ofNat 64 b.toNat &&& BitVec.ofNat 64 M).setWidth 8 = b &&& BitVec.ofNat 8 M := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b.toNat) (by have := b.isLt; omega_using []),
    Nat.mod_eq_of_lt (a := M) (by omega_using [hM]), Nat.mod_eq_of_lt (a := M) (by omega_using [hM]),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (by have := b.isLt; omega_using []))]

/-- An octet with all ones, stored as an octet. -/
theorem mask_byte_ff (b : Byte) : (BitVec.ofNat 64 b.toNat &&& BitVec.ofNat 64 255).setWidth 8 = b := by
  rw [mask_byte b (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) b.isLt

/-- The test of a short tape: 1 exactly when fewer than `w` octets are left. -/
theorem short_eq {x w : Nat} (hx : x < 2 ^ 64) (hw : w ≤ 32) :
    ((BitVec.ofNat 64 x >>> 63) ^^^ BitVec.ofNat 64 1) &&& ((BitVec.ofNat 64 x - BitVec.ofNat 64 w) >>> 63) =
      BitVec.ofNat 64 (if x < w then 1 else 0) := by
  have ha : BitVec.ofNat 64 x >>> 63 = BitVec.ofNat 64 (if x < 2 ^ 63 then 0 else 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow]
    split
    · rw [Nat.div_eq_of_lt (by omega_arith)]; rfl
    · rw [show x / 2 ^ 63 = 1 by omega_arith]; rfl
  have hb : (BitVec.ofNat 64 x - BitVec.ofNat 64 w) >>> 63 =
      BitVec.ofNat 64 (if x < w then 1 else if x < 2 ^ 63 then 0 else if x - w < 2 ^ 63 then 0 else 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (a := w) (by omega_using [hw]), Nat.shiftRight_eq_div_pow]
    split
    · rw [show (2 ^ 64 - w + x) % 2 ^ 64 = 2 ^ 64 - w + x by omega_arith,
        show (2 ^ 64 - w + x) / 2 ^ 63 = 1 by omega_arith]; rfl
    · rw [show (2 ^ 64 - w + x) % 2 ^ 64 = x - w by omega_arith]
      split
      · rw [Nat.div_eq_of_lt (by omega_arith)]; rfl
      · split
        · rw [Nat.div_eq_of_lt (by omega_arith)]; rfl
        · rw [show (x - w) / 2 ^ 63 = 1 by omega_arith]; rfl
  rw [ha, hb]
  by_cases h1 : x < w
  · rw [ite_eq_left (show x < 2 ^ 63 by omega_using [hw, h1]), ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : x < 2 ^ 63
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]; split <;> rfl

/-- A step of the borrow chain: the borrow out of `k − (q + b)`. -/
theorem borrow_eq {k q b : Nat} (hk : k < 256) (hq : q < 256) (hb : b ≤ 1) :
    (BitVec.ofNat 64 k - (BitVec.ofNat 64 q + BitVec.ofNat 64 b)) >>> 63 =
      BitVec.ofNat 64 (if k < q + b then 1 else 0) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := k) (by omega_using [hk]), Nat.mod_eq_of_lt (a := q + b) (by omega_using [hq, hb]), Nat.shiftRight_eq_div_pow]
  split
  · rw [show (2 ^ 64 - (q + b) + k) % 2 ^ 64 = 2 ^ 64 - (q + b) + k by omega_arith,
      show (2 ^ 64 - (q + b) + k) / 2 ^ 63 = 1 by omega_arith]
    rfl
  · rw [show (2 ^ 64 - (q + b) + k) % 2 ^ 64 = k - (q + b) by omega_arith, Nat.div_eq_of_lt (by omega_using [hk])]
    rfl

/-- `(0 − x) >> 63` for `x < 2⁶³`: whether `x` is not zero. -/
theorem nz_eq {x : Nat} (hx : x < 2 ^ 63) :
    (BitVec.ofNat 64 0 - BitVec.ofNat 64 x) >>> 63 = BitVec.ofNat 64 (if x = 0 then 0 else 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := x) (by omega_using [hx]), Nat.shiftRight_eq_div_pow]
  split
  · subst x; rfl
  · rw [show (2 ^ 64 - x + 0 % 2 ^ 64) % 2 ^ 64 = 2 ^ 64 - x by omega_arith,
      show (2 ^ 64 - x) / 2 ^ 63 = 1 by omega_arith]
    rfl

/-- The test of `q > 1` from its significant octets `w` and the first `t`:
`w ≠ 0`, and `w ≥ 2` or `t ≥ 2`. -/
theorem valid_eq {w t : Nat} (hw : w < 256) (ht : t < 256) :
    BitVec.ofNat 64 (if (w >>> 1 ||| t >>> 1) = 0 then 0 else 1) &&&
        BitVec.ofNat 64 (if w = 0 then 0 else 1) =
      BitVec.ofNat 64 (if w ≠ 0 ∧ (2 ≤ w ∨ 2 ≤ t) then 1 else 0) := by
  have e : (w >>> 1 ||| t >>> 1) = 0 ↔ w < 2 ∧ t < 2 := by
    rw [Nat.or_eq_zero_iff, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega_using []
  generalize (w >>> 1 ||| t >>> 1) = z at e ⊢
  have e1 := e.mp
  have e2 := e.mpr
  split <;> split <;> split <;> first | rfl | (exfalso; omega_arith)

end VG.Proof.Dsa.PPC64LE.Rnd

end

end

/-!
# DSA sampling on PPC64LE: a draw into the nonce

`copy_ok`: `copy` copies the `W` octets of the tape from `used` to the
nonce's last `W` octets, the first masked by `M` (`cpy`), changing memory
there only, and adds `W` to `used`.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Rnd

open VG VG.PPC64LE VG.Proof.Bignum.PPC64LE VG.Impl.Bignum.PPC64LE VG.Impl.Dsa.PPC64LE.Random
open VG.Proof.Mont

/-- The registers `copy` writes. -/
def copyRegs : List Reg := [.r0, .r3, .r4, .r5, .r6, .r25]

/-- The draw's octet `j` as the nonce gets it: the first masked. -/
def cpy (bs : List Byte) (M : Nat) (j : Nat) : Byte :=
  if j = 0 then bs.getD 0 0 &&& BitVec.ofNat 8 M else bs.getD j 0

/-- The frame's offset of the draw in the nonce. -/
abbrev SE.o (E : SE) : Nat := oNonce + (E.ql - E.W)

theorem copy_ok {E : SE} {R : List Byte} {s : State} {u : Nat} (hE : E.Ok) (h : SEnv E R s)
    (h25 : s.gpr .r25 = BitVec.ofNat 64 u) (hu : u + E.W ≤ E.rl) :
    WP isa copy s fun t =>
      (t.gpr .r25 = BitVec.ofNat 64 (u + E.W) ∧ Outside E.F E.o E.W s.mem t.mem ∧
        ∀ j < E.W, t.mem (off E.F (E.o + j)) = cpy (R.drop u) E.M j) ∧ Keep copyRegs s t := by
  have hf := hE.fnw
  have hW1 := hE.W1
  have hWq := hE.Wq
  have hql := hE.ql
  have hrn := hE.rnw
  have hM := hE.M
  simp only [frameBytes] at hf
  refine WP.keep copyRegs ?_ (by decide)
  unfold copy Precompute.countLoop
  have hi : WP isa (.block copyInit) s fun s₁ =>
      s₁.gpr .r3 = off E.rand u ∧ s₁.gpr .r4 = off E.F E.o ∧ s₁.gpr .r5 = BitVec.ofNat 64 E.W ∧
        s₁.gpr .r6 = BitVec.ofNat 64 E.M ∧ s₁.gpr .r25 = BitVec.ofNat 64 u ∧
        s₁.gpr .r28 = BitVec.ofNat 64 E.W ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    unfold copyInit
    prun [h.r23, h25, h.r21, h.r28, h.r29, h.sp, exec_addSp (show oNonce < 2 ^ 15 by decide), BitVec.add_zero]
    rw [VG.Offset.add_ofNat_sub _ (by simp only [oNonce]; omega_using [hWq])]
    rw [show oNonce + E.ql - E.W = oNonce + (E.ql - E.W) by omega_using [hWq]]
  refine WP.seq (WP.mono hi fun s₁ ⟨i3, i4, i5, i6, i25, i28, im, ird, iwr⟩ => ?_)
  let Inv : Nat → State → Prop := fun i t =>
    t.gpr .r3 = off E.rand (u + i) ∧ t.gpr .r4 = off E.F (E.o + i) ∧
      t.gpr .r6 = BitVec.ofNat 64 (if i = 0 then E.M else 255) ∧ t.gpr .r25 = BitVec.ofNat 64 u ∧
      t.gpr .r28 = BitVec.ofNat 64 E.W ∧ Outside E.F E.o E.W s.mem t.mem ∧
      (∀ j < i, t.mem (off E.F (E.o + j)) = cpy (R.drop u) E.M j) ∧ t.rd = s.rd ∧ t.wr = s.wr
  refine WP.seq (WP.mono (wp_countdown (body := .block (copyByte ++ ([.subi .r5 .r5 1] : List Instr)))
    (cnt := .r5) (N := E.W) (by omega_using [hWq, hql]) (by omega_using [hW1]) Inv
    (fun i hi t ⟨t3, t4, t6, t25, t28, tout, tb, trd, twr⟩ _ => ?_)
    ⟨by rw [i3, Nat.add_zero], by rw [i4, Nat.add_zero], by rw [i6]; rfl, i25, i28, by rw [im]; exact Outside.refl _ _ _ _,
      fun _ h => absurd h (by omega_using []), ird, iwr⟩ i5) fun t ht => ?_)
  · have hrd : InRegions (t.rd ++ t.wr) (off E.rand (u + i)) 1 := by
      rw [trd, twr]; exact h.rr _ (by omega_using [hu, hi])
    have hwr : InRegions t.wr (off E.F (E.o + i)) 1 := by
      have := (h.nw.congr (twr.trans rfl)).st (d := E.ql - E.W + i) (n := 1) (by omega_using [hWq, hql, hi])
      rwa [off_off, show oNonce + (E.ql - E.W + i) = E.o + i by simp only [SE.o]; omega_using []] at this
    have hb : t.mem (off E.rand (u + i)) = R.getD (u + i) 0 := by
      rw [tout _ (outside_of_disj hE hE.dR (VG.Offset.contains_base _ (by omega_using [hu, hi]) (by omega_using [hu, hrn, hi])) (o := E.ql - E.W)
        (n := E.W) (by omega_using [hWq, hql])), h.byte (by omega_using [hu, hi])]
    generalize hv : (BitVec.ofNat 64 (t.mem (off E.rand (u + i))).toNat &&&
      BitVec.ofNat 64 (if i = 0 then E.M else 255)).setWidth 8 = v
    have hst : WP isa (.block (copyByte ++ ([.subi .r5 .r5 1] : List Instr))) t fun t' =>
        t'.gpr .r3 = off E.rand (u + i + 1) ∧ t'.gpr .r4 = off E.F (E.o + i + 1) ∧
          t'.gpr .r6 = BitVec.ofNat 64 255 ∧ t'.gpr .r5 = t.gpr .r5 - BitVec.ofNat 64 1 ∧
          t'.gpr .r25 = t.gpr .r25 ∧ t'.gpr .r28 = t.gpr .r28 ∧
          t'.mem = t.mem.write (off E.F (E.o + i)) 1 v ∧ t'.rd = t.rd ∧ t'.wr = t.wr := by
      unfold copyByte
      prun [t3, t4, t6, exec_lbz' (show Reg.r3 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide),
        exec_stb (show Reg.r4 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide), hrd, hwr, BitVec.add_zero,
        read_byte64, hv]
    have hw1 := write1_outside t.mem E.F (d := E.o + i) v (by simp only [SE.o, oNonce]; omega_using [hWq, hql, hi])
    refine WP.mono hst fun t' ⟨a3, a4, a6, a5, a25, a28, am, ard, awr⟩ => ⟨⟨by rw [a3, Nat.add_assoc],
      by rw [a4, Nat.add_assoc], ?_, a25.trans t25, a28.trans t28, ?_, ?_, ard.trans trd, awr.trans twr⟩, a5⟩
    · rw [a6, ite_eq_right (by omega_using [])]
    · rw [am]; exact tout.trans (hw1.mono (by omega_using []) (by omega_using [hi]))
    · intro j hj
      rw [am]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [hw1 _ (by rw [Mont.ofs_off0 E.F (by simp only [SE.o, oNonce]; omega_arith)]; omega_using [hj])]; exact tb j hj
      · have hd : ∀ k, (R.drop u).getD k 0 = R.getD (u + k) 0 := fun k => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [write1_self, ← hv, hb, cpy, hd, hd]
        split
        · rename_i hj0; subst hj0
          exact mask_byte _ hM
        · rename_i hj0
          exact mask_byte_ff _
  · obtain ⟨-, -, -, t25, t28, tout, tb, -, -⟩ := ht
    prun [t25, t28, ← BitVec.ofNat_add]
    exact ⟨tout, tb⟩

end VG.Proof.Dsa.PPC64LE.Rnd

end

end

/-!
# DSA sampling on PPC64LE: the sampler's data of q

`SE.Q E qb`: the sampler's data are those of q's octets `qb`, for `q > 1`:
the width of a draw is `drawBytes q` (`Q.draw`), q's significant octets
decode to q (`Q.qs_val`), and a draw copied with its first octet masked
(`cpy`) decodes to the specification's candidate (`Q.cand`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Rnd

open VG
open VG.Proof.Dsa (significant qSigOf)

/-- `E` is the sampler's data for q's octets `qb`, and `q > 1`. -/
structure SE.Q (E : SE) (qb : List Byte) : Prop where
  len : qb.length = E.ql
  W : E.W = (significant qb).1
  M : E.M = maskOf (significant qb).2.toNat
  qs : E.qs = qSigOf qb
  gt : 1 < Spec.Dsa.decodeBE qb

theorem SE.Q.draw {E : SE} {qb : List Byte} (h : E.Q qb) :
    Spec.Dsa.Random.drawBytes (Spec.Dsa.decodeBE qb) = E.W := by
  rw [Dsa.random_drawBytes_scan, h.W]

theorem SE.Q.qs_val {E : SE} {qb : List Byte} (h : E.Q qb) :
    Spec.Dsa.decodeBE E.qs = Spec.Dsa.decodeBE qb := by
  rw [h.qs, qSigOf, Dsa.random_significant_drop]

theorem SE.Q.W_pos {E : SE} {qb : List Byte} (h : E.Q qb) : 0 < E.W := by
  have := (Dsa.random_valid_scan qb).mp h.gt
  rw [h.W]; omega_using [this]

/-- The draw as the nonce gets it. -/
abbrev cpyList (bs : List Byte) (M W : Nat) : List Byte := (List.range W).map (cpy bs M)

theorem cpyList_take (bs : List Byte) (M W : Nat) : cpyList (bs.take W) M W = cpyList bs M W := by
  simp only [cpyList, List.map_inj_left, List.mem_range]
  intro j hj
  simp only [cpy, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj]
  split
  · rename_i h0; subst h0; rw [ite_eq_left hj]
  · rfl

theorem cpyList_cons (b : Byte) (bs : List Byte) (M : Nat) :
    cpyList (b :: bs) M (bs.length + 1) = (b &&& BitVec.ofNat 8 M) :: bs := by
  apply List.ext_getElem
  · simp [cpyList]
  · intro i h₁ h₂
    simp only [cpyList, List.getElem_map, List.getElem_range, cpy]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_one_ne_zero, ite_false, List.getElem_cons_succ]
      simp only [List.length_cons] at h₂
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < bs.length by omega_using [h₂])]

/-- The copied draw decodes to the candidate. -/
theorem SE.Q.cand {E : SE} {qb : List Byte} (h : E.Q qb) {bs : List Byte} (hl : E.W ≤ bs.length) :
    Spec.Dsa.decodeBE (cpyList bs E.M E.W) = Spec.Dsa.Random.candidate (Spec.Dsa.decodeBE qb) (bs.take E.W) := by
  have hW := h.W_pos
  rw [← cpyList_take]
  obtain ⟨b, rest, he⟩ : ∃ b rest, bs.take E.W = b :: rest := by
    cases hc : bs.take E.W with
    | nil =>
      have := congrArg List.length hc
      rw [List.length_take, Nat.min_eq_left hl, List.length_nil] at this; omega
    | cons b rest => exact ⟨b, rest, rfl⟩
  have hrl : rest.length + 1 = E.W := by
    have := congrArg List.length he
    rw [List.length_take, List.length_cons, Nat.min_eq_left hl] at this; omega_using [this]
  rw [he, ← hrl, cpyList_cons, Dsa.random_candidate_mask qb b rest (by rw [hrl, h.W]), h.M]

end VG.Proof.Dsa.PPC64LE.Rnd

end

/-! ### `Dsa.PPC64LE.Random.Sample`, which the modules that import this one used -/

section

/-! ### `Dsa.PPC64LE.Random.Draw`, which this module and modules that import it used -/

section

/-! ### `Dsa.PPC64LE.Random.Range`, which this module and modules that import it used -/

section

/-!
# DSA sampling on PPC64LE: the candidate's range

`inRange_ok`: `inRange` compares the nonce's last `W` octets (the candidate
`cands`) with q's significant octets, from the least significant, by a
borrow chain (`randomBorrow`) and an or of the candidate's octets
(`randomOr`), and leaves in `r6` whether `0 < candidate < q`.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Rnd

open VG VG.PPC64LE VG.Proof.Bignum.PPC64LE VG.Impl.Bignum.PPC64LE VG.Impl.Dsa.PPC64LE.Random
open VG.Proof.Mont
open VG.Proof.Dsa (randomBorrow randomOr)

/-- The registers `inRange` writes. -/
def rangeRegs : List Reg := [.r0, .r3, .r4, .r5, .r6, .r7, .r8]

/-- The candidate: the nonce's last `W` octets. -/
abbrev cands (E : SE) (m : Mem) : List Byte := Spec.Rsa.bytesAt m (off E.F E.o) E.W

theorem randomOr_lt : ∀ bs : List Byte, (randomOr bs).toNat < 256
  | [] => by decide
  | b :: bs => by
    show (randomOr bs ||| b.setWidth 64).toNat < 256
    rw [BitVec.toNat_or, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega_using [])]
    exact or_lt (randomOr_lt bs) b.isLt

theorem setWidth_byte (b : Byte) : b.setWidth 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem drop_cons_getD {bs : List Byte} {k : Nat} (hk : k < bs.length) :
    bs.drop k = bs.getD k 0 :: bs.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

theorem inRange_ok {E : SE} {R : List Byte} {s : State} (hE : E.Ok) (h : SEnv E R s) :
    WP isa inRange s fun t =>
      (t.gpr .r6 = BitVec.ofNat 64 (if 0 < Spec.Dsa.decodeBE (cands E s.mem) ∧
          Spec.Dsa.decodeBE (cands E s.mem) < Spec.Dsa.decodeBE E.qs then 1 else 0) ∧ t.mem = s.mem) ∧
        Keep rangeRegs s t := by
  have hf := hE.fnw
  have hW1 := hE.W1
  have hWq := hE.Wq
  have hql := hE.ql
  have hqn := hE.qnw
  simp only [frameBytes] at hf
  refine WP.keep rangeRegs ?_ (by decide)
  unfold inRange Precompute.countLoop
  have hi : WP isa (.block rangeInit) s fun s₁ =>
      s₁.gpr .r3 = off E.F (E.o + E.W) ∧ s₁.gpr .r4 = off E.qp E.W ∧ s₁.gpr .r5 = BitVec.ofNat 64 E.W ∧
        s₁.gpr .r6 = BitVec.ofNat 64 0 ∧ s₁.gpr .r7 = 0 ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    unfold rangeInit
    prun [h.r21, h.r27, h.r28, h.sp, exec_addSp (show oNonce < 2 ^ 15 by decide), BitVec.add_zero]
    exact ⟨by rw [show oNonce + E.ql = E.o + E.W by simp only [SE.o]; omega_using [hWq]], rfl⟩
  refine WP.seq (WP.mono hi fun s₁ ⟨i3, i4, i5, i6, i7, im, ird, iwr⟩ => ?_)
  have hcl : (cands E s.mem).length = E.W := VG.Proof.Bignum.bytesAt_length _ _ _
  have hql' : E.qs.length = E.W := hE.qs
  have d1 : (cands E s.mem).drop E.W = [] := List.drop_eq_nil_of_le (by omega_using [hcl])
  have d2 : E.qs.drop E.W = [] := List.drop_eq_nil_of_le (by omega_using [hql'])
  have j6 : s₁.gpr .r6 = BitVec.ofNat 64 (randomBorrow ((cands E s.mem).drop (E.W - 0)) (E.qs.drop (E.W - 0))) := by
    rw [i6, Nat.sub_zero, d1, d2]; rfl
  have j7 : s₁.gpr .r7 = randomOr ((cands E s.mem).drop (E.W - 0)) := by
    rw [i7, Nat.sub_zero, d1]; rfl
  let Inv : Nat → State → Prop := fun i t =>
    t.gpr .r3 = off E.F (E.o + (E.W - i)) ∧ t.gpr .r4 = off E.qp (E.W - i) ∧
      t.gpr .r6 = BitVec.ofNat 64 (randomBorrow ((cands E s.mem).drop (E.W - i)) (E.qs.drop (E.W - i))) ∧
      t.gpr .r7 = randomOr ((cands E s.mem).drop (E.W - i)) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr
  refine WP.seq (WP.mono (wp_countdown (body := .block (rangeByte ++ ([.subi .r5 .r5 1] : List Instr)))
    (cnt := .r5) (N := E.W) (by omega_using [hWq, hql]) (by omega_using [hW1]) Inv
    (fun i hi t ⟨t3, t4, t6, t7, tm, trd, twr⟩ _ => ?_)
    ⟨by rw [i3, Nat.sub_zero], by rw [i4, Nat.sub_zero], j6, j7, im, ird, iwr⟩ i5)
    fun t ht => ?_)
  · have k1 : E.W - i - 1 < E.W := by omega_using [hW1]
    have hrd3 : InRegions (t.rd ++ t.wr) (off E.F (E.o + (E.W - i - 1))) 1 := by
      have := (h.nw.congr twr).ld (d := E.ql - E.W + (E.W - i - 1)) (n := 1) (by omega_using [hW1, hWq, hql])
      rw [off_off, show oNonce + (E.ql - E.W + (E.W - i - 1)) = E.o + (E.W - i - 1) by simp only [SE.o]; omega_using []] at this
      exact this
    have hrd4 : InRegions (t.rd ++ t.wr) (off E.qp (E.W - i - 1)) 1 := by
      rw [trd, twr]; exact h.qr _ k1
    have e3 : off E.F (E.o + (E.W - i)) - BitVec.ofNat 64 1 = off E.F (E.o + (E.W - i - 1)) := by
      rw [off_sub1 _ (by omega_using [hi])]; congr 2; omega_using [hi]
    have e4 : off E.qp (E.W - i) - BitVec.ofNat 64 1 = off E.qp (E.W - i - 1) := by
      rw [off_sub1 _ (by omega_using [hi])]
    have hc : t.mem (off E.F (E.o + (E.W - i - 1))) = (cands E s.mem).getD (E.W - i - 1) 0 := by
      rw [tm]; simp [Spec.Rsa.bytesAt, List.getD_eq_getElem?_getD, k1, off_add]
    have hq : t.mem (off E.qp (E.W - i - 1)) = E.qs.getD (E.W - i - 1) 0 := by
      rw [tm]; exact h.qbyte k1
    have hb := Dsa.randomBorrow_le ((cands E s.mem).drop (E.W - i)) (E.qs.drop (E.W - i))
    have hcb := ((cands E s.mem).getD (E.W - i - 1) 0).isLt
    have hqb := (E.qs.getD (E.W - i - 1) 0).isLt
    unfold rangeByte
    prun [t3, t4, t6, t7, e3, e4, exec_lbz' (show Reg.r3 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide),
      exec_lbz' (show Reg.r4 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide), hrd3, hrd4, BitVec.add_zero,
      read_byte64, hc, hq, borrow_eq hcb hqb hb]
    have e1 : E.W - (i + 1) = E.W - i - 1 := by omega_using []
    have e2 : E.W - i - 1 + 1 = E.W - i := by omega_using [hi]
    have hcd : (cands E s.mem).drop (E.W - i - 1) =
        (cands E s.mem).getD (E.W - i - 1) 0 :: (cands E s.mem).drop (E.W - i) := by
      rw [drop_cons_getD (by omega_using [hW1, hcl]), e2]
    have hqd : E.qs.drop (E.W - i - 1) = E.qs.getD (E.W - i - 1) 0 :: E.qs.drop (E.W - i) := by
      rw [drop_cons_getD (by omega_using [hW1, hql']), e2]
    refine ⟨by gsimp; rw [e1], by gsimp; rw [e1], ?_, ?_, by gsimp; exact tm, by gsimp; exact trd, by gsimp; exact twr⟩
    · gsimp
      (rw [e1, hcd, hqd]) <;> rfl
    · gsimp
      (rw [e1, hcd, ← setWidth_byte]) <;> rfl
  · obtain ⟨-, -, t6, t7, tm, -, -⟩ := ht
    simp only [Nat.sub_self, List.drop_zero] at t6 t7
    have hor := randomOr_lt (cands E s.mem)
    unfold rangeFinish
    rw [← VG.Proof.Bignum.ofNat_toNat64 (randomOr (cands E s.mem))] at t7
    prun [t6, t7, nz_eq (x := (randomOr (cands E s.mem)).toNat) (by omega_using [hor])]
    refine ⟨?_, tm⟩
    rw [Dsa.randomBorrow_eq _ _ (by rw [hcl, hql'])]
    have hz := Dsa.randomOr_zero (cands E s.mem)
    have hz' : (randomOr (cands E s.mem)).toNat = 0 ↔ Spec.Dsa.decodeBE (cands E s.mem) = 0 := by
      rw [← hz]
      exact ⟨fun e => BitVec.eq_of_toNat_eq e, fun e => by rw [e]; rfl⟩
    by_cases h1 : Spec.Dsa.decodeBE (cands E s.mem) = 0
    · rw [ite_eq_left (hz'.mpr h1), ite_eq_right (show ¬ (0 < Spec.Dsa.decodeBE (cands E s.mem) ∧ _) by omega_using [h1])]
      split <;> rfl
    · rw [ite_eq_right (fun e => h1 (hz'.mp e))]
      by_cases h2 : Spec.Dsa.decodeBE (cands E s.mem) < Spec.Dsa.decodeBE E.qs
      · rw [ite_eq_left h2, ite_eq_left ⟨by omega_using [h1], h2⟩]; rfl
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; rfl

end VG.Proof.Dsa.PPC64LE.Rnd

end

end

/-!
# DSA sampling on PPC64LE: a draw

* `shortTest_ok`: `r3 = 1` exactly when the tape has fewer than `W` octets
  left;
* `copyRange_ok`: `copy` then `inRange`, `r6 = 1` exactly when the draw's
  candidate is accepted, and the nonce's last `W` octets are the candidate;
* `drawFinish_ok`: the status after the candidate's test;
* `draw_ok`: a draw, against `Random.sample`: either the specification's
  sampling ends there (the status is its status), or it rejects the
  candidate and goes on with a draw fewer.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Rnd

open VG VG.PPC64LE VG.Proof.Bignum.PPC64LE VG.Impl.Bignum.PPC64LE VG.Impl.Dsa.PPC64LE.Random
open VG.Proof.Mont
open VG.Spec.Dsa.Random (sample candidate drawBytes)
open VG.Proof.Dsa.Random (sampleStatus)

theorem shortTest_ok {E : SE} {R : List Byte} {s : State} {u : Nat} (hE : E.Ok) (h : SEnv E R s)
    (h25 : s.gpr .r25 = BitVec.ofNat 64 u) (hu : u ≤ E.rl) :
    WP isa (.block shortTest) s fun t =>
      (t.gpr .r3 = BitVec.ofNat 64 (if E.rl - u < E.W then 1 else 0) ∧ t.mem = s.mem) ∧
        Keep [.r3, .r4, .r5] s t := by
  have hrn := hE.rl
  have hW := hE.Wq
  have hql := hE.ql
  refine WP.keep _ ?_ (by decide)
  unfold shortTest
  prun [h.r24, h25, h.r28, VG.Offset.ofNat_sub_ofNat hu, short_eq (x := E.rl - u) (w := E.W) (by omega_using [hrn]) (by omega_using [hW, hql])]

/-- What `drawFinish` decides. -/
theorem drawFinish_ok {s : State} {d : Nat} {a : Bool} (h17 : s.gpr .r17 = BitVec.ofNat 64 d) (hd : 1 ≤ d)
    (hd' : d < 2 ^ 64) (h6 : s.gpr .r6 = BitVec.ofNat 64 (if a then 1 else 0)) :
    WP isa drawFinish s fun t =>
      t.mem = s.mem ∧ Keep [.r17, .r31] s t ∧ (a = true → t.gpr .r31 = BitVec.ofNat 64 1) ∧
        (a = false → t.gpr .r17 = BitVec.ofNat 64 (d - 1) ∧ (d = 1 → t.gpr .r31 = BitVec.ofNat 64 0) ∧
          (d ≠ 1 → t.gpr .r31 = s.gpr .r31)) := by
  unfold drawFinish
  refine WP.ite (a == true) ?_ (fun ha => ?_) (fun ha => ?_)
  · rw [VG.PPC64LE.eval_nonzero, h6]; cases a <;> rfl
  · simp only [beq_iff_eq] at ha
    refine WP.mono (WP.keep [.r17, .r31] (Q := fun t => t.mem = s.mem ∧ t.gpr .r31 = BitVec.ofNat 64 1)
      (by prun) (by decide)) fun t ⟨⟨tm, t31⟩, k⟩ => ⟨tm, k, fun _ => t31, fun h => by rw [ha] at h; cases h⟩
  · have ha' : a = false := by cases a <;> simp_all
    subst ha'
    refine WP.seq (WP.mono (WP.keep [.r17] (Q := fun t => t.mem = s.mem ∧
      t.gpr .r17 = BitVec.ofNat 64 (d - 1)) (by prun [h17, VG.Offset.ofNat_sub_ofNat hd]) (by decide))
      fun t₁ ⟨⟨m1, a17⟩, k1⟩ => ?_)
    refine WP.ite (decide (d - 1 = 0)) (eval_zero_ofNat _ _ (by omega_using [hd']) a17) (fun hz => ?_) (fun hz => ?_)
    · simp only [decide_eq_true_eq] at hz
      refine WP.mono (WP.keep [.r31] (Q := fun t => t.mem = t₁.mem ∧ t.gpr .r31 = BitVec.ofNat 64 0)
        (by prun) (by decide)) fun t ⟨⟨tm, t31⟩, k⟩ => ⟨tm.trans m1, (k1.trans k).mono (by decide),
          (fun h => by cases h), fun _ => ⟨(k.gpr .r17 (by decide)).trans a17, fun _ => t31,
            fun h => absurd (by omega_using [hd, hz]) h⟩⟩
    · simp only [decide_eq_false_iff_not] at hz
      refine WP.mono (WP.block_nil rfl) fun t ht => ?_
      subst ht
      exact ⟨m1, k1.mono (by decide), (fun h => by cases h), fun _ => ⟨a17, fun h => absurd (by omega_using [h]) hz,
        fun _ => k1.gpr .r31 (by decide)⟩⟩

end VG.Proof.Dsa.PPC64LE.Rnd

namespace VG.Proof.Dsa.PPC64LE.Rnd

open VG VG.PPC64LE VG.Proof.Bignum.PPC64LE VG.Impl.Bignum.PPC64LE VG.Impl.Dsa.PPC64LE.Random
open VG.Proof.Mont
open VG.Spec.Dsa.Random (sample candidate drawBytes)
open VG.Proof.Dsa.Random (sampleStatus)

/-- Whether the draw at `u` is accepted. -/
abbrev acc (qb R : List Byte) (u W : Nat) : Prop :=
  0 < candidate (Spec.Dsa.decodeBE qb) ((R.drop u).take W) ∧
    candidate (Spec.Dsa.decodeBE qb) ((R.drop u).take W) < Spec.Dsa.decodeBE qb

/-- `copy` then `inRange`: the candidate in the nonce, and whether it is accepted. -/
theorem copyRange_ok {E : SE} {qb R : List Byte} {s : State} {u : Nat} (hE : E.Ok) (hQ : E.Q qb)
    (h : SEnv E R s) (h25 : s.gpr .r25 = BitVec.ofNat 64 u) (hu : u + E.W ≤ E.rl) :
    WP isa (.seq copy inRange) s fun t =>
      (SEnv E R t ∧ Outside E.F E.o E.W s.mem t.mem ∧ t.gpr .r25 = BitVec.ofNat 64 (u + E.W) ∧
        t.gpr .r6 = BitVec.ofNat 64 (if acc qb R u E.W then 1 else 0) ∧
        Spec.Dsa.decodeBE (cands E t.mem) = candidate (Spec.Dsa.decodeBE qb) ((R.drop u).take E.W)) ∧
      Keep (copyRegs ++ rangeRegs) s t := by
  have hRl := h.R_length
  refine WP.seq (WP.mono (copy_ok hE h h25 hu) fun s₁ ⟨⟨a25, o1, cb⟩, k1⟩ => ?_)
  have h1 : SEnv E R s₁ := h.step hE k1 (o := E.ql - E.W) (n := E.W) (by have := hE.ql; have := hE.Wq; omega_arith) o1
  have hc : cands E s₁.mem = cpyList (R.drop u) E.M E.W := by
    apply List.ext_getElem
    · simp [cands, VG.Proof.Bignum.bytesAt_length]
    · intro j hj _
      simp only [cands, Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range, cpyList]
      rw [← cb j (by simpa [VG.Proof.Bignum.bytesAt_length] using hj), off_add]
  have hcand : Spec.Dsa.decodeBE (cands E s₁.mem) = candidate (Spec.Dsa.decodeBE qb) ((R.drop u).take E.W) := by
    rw [hc, hQ.cand (by rw [List.length_drop]; omega_using [hu, hRl])]
  refine WP.mono (inRange_ok hE h1) fun t ⟨⟨a6, tm⟩, k2⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, k1.trans k2⟩
  · exact h1.step hE k2 (o := 0) (n := 0) (by omega_using []) (by rw [tm]; exact Outside.refl _ _ _ _)
  · rw [tm]; exact o1
  · rw [k2.gpr .r25 (by decide)]; exact a25
  · rw [a6, hcand, hQ.qs_val]
  · rw [tm]; exact hcand

/-- The registers a draw writes. -/
def drawRegs : List Reg := [.r0, .r3, .r4, .r5, .r6, .r7, .r8, .r17, .r25, .r31]

/-- A rejected draw of `W` octets, then `S`. -/
abbrev rejectOf (W : Nat) (S : Spec.Dsa.Random.Sample) : Spec.Dsa.Random.Sample :=
  { S with used := W + S.used, trace := 0 :: S.trace }

theorem draw_ok {E : SE} {qb R : List Byte} {s : State} {u d : Nat} (hE : E.Ok) (hQ : E.Q qb)
    (h : SEnv E R s) (h25 : s.gpr .r25 = BitVec.ofNat 64 u) (hu : u ≤ E.rl)
    (h17 : s.gpr .r17 = BitVec.ofNat 64 d) (hd : 1 ≤ d) (hd' : d ≤ 128) (h31 : s.gpr .r31 = BitVec.ofNat 64 4) :
    WP isa draw s fun t =>
      SEnv E R t ∧ Outside E.F E.o E.W s.mem t.mem ∧ Keep drawRegs s t ∧
        ((t.gpr .r31 = BitVec.ofNat 64 4 ∧ 2 ≤ d ∧ t.gpr .r17 = BitVec.ofNat 64 (d - 1) ∧
            t.gpr .r25 = BitVec.ofNat 64 (u + E.W) ∧ u + E.W ≤ E.rl ∧
            sample (Spec.Dsa.decodeBE qb) d (R.drop u) =
              rejectOf E.W (sample (Spec.Dsa.decodeBE qb) (d - 1) (R.drop (u + E.W)))) ∨
          (t.gpr .r31 = BitVec.ofNat 64 (sampleStatus (sample (Spec.Dsa.decodeBE qb) d (R.drop u))) ∧
            t.gpr .r25 = BitVec.ofNat 64 (u + (sample (Spec.Dsa.decodeBE qb) d (R.drop u)).used) ∧
            (∀ k, (sample (Spec.Dsa.decodeBE qb) d (R.drop u)).scalar = some k →
              Spec.Dsa.decodeBE (cands E t.mem) = k) ∧
            ((sample (Spec.Dsa.decodeBE qb) d (R.drop u)).trace.head? = some 0 → d = 1))) := by
  have hRl := h.R_length
  have hq := hQ.gt
  have hdw := hQ.draw
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega_using [hd]⟩
  have hlen : (R.drop u).length = E.rl - u := by rw [List.length_drop, hRl]
  unfold draw
  refine WP.seq (WP.mono (shortTest_ok hE h h25 hu) fun s₁ ⟨⟨a3, m1⟩, k1⟩ => ?_)
  have h1 : SEnv E R s₁ := h.step hE k1 (o := 0) (n := 0) (by omega_using []) (by rw [m1]; exact Outside.refl _ _ _ _)
  refine WP.ite (decide (E.rl - u < E.W)) ?_ (fun hs => ?_) (fun hs => ?_)
  · rw [eval_nonzero_ofNat' _ _ (by split <;> decide) a3]
    congr 1
    by_cases hc : E.rl - u < E.W <;> simp [hc]
  · simp only [decide_eq_true_eq] at hs
    refine WP.mono (WP.keep [.r31] (Q := fun t => t.mem = s₁.mem ∧ t.gpr .r31 = BitVec.ofNat 64 2)
      (by prun) (by decide)) fun t ⟨⟨tm, t31⟩, k2⟩ => ⟨h1.step hE k2 (o := 0) (n := 0) (by omega_using [])
        (by rw [tm]; exact Outside.refl _ _ _ _), by rw [tm, m1]; exact Outside.refl _ _ _ _,
        (k1.trans k2).mono (by decide), .inr ?_⟩
    have hS : sample (Spec.Dsa.decodeBE qb) (d' + 1) (R.drop u) = ⟨none, 0, [2]⟩ :=
      Dsa.Random.sample_short _ _ _ hq (by rw [hlen, hdw]; exact hs)
    rw [hS, t31, (k2.gpr .r25 (by decide)).trans ((k1.gpr .r25 (by decide)).trans h25)]
    exact ⟨rfl, rfl, (fun k hk => by cases hk), by simp⟩
  · simp only [decide_eq_false_iff_not, Nat.not_lt] at hs
    have h25' : s₁.gpr .r25 = BitVec.ofNat 64 u := (k1.gpr .r25 (by decide)).trans h25
    refine WP.seq (WP.mono (copyRange_ok hE hQ h1 h25' (by omega_using [hu, hs])) fun s₂ ⟨⟨h2, o2, a25, a6, hc⟩, k2⟩ => ?_)
    have a17 : s₂.gpr .r17 = BitVec.ofNat 64 (d' + 1) := (k2.gpr .r17 (by decide)).trans ((k1.gpr .r17 (by decide)).trans h17)
    have hs' : drawBytes (Spec.Dsa.decodeBE qb) ≤ (R.drop u).length := by rw [hlen, hdw]; exact hs
    refine WP.mono (drawFinish_ok (a := decide (acc qb R u E.W)) a17 (by omega_using []) (by omega_using [hd'])
      (by
        rw [a6]
        by_cases ha : acc qb R u E.W
        · rw [ite_eq_left ha, ite_eq_left (show decide (acc qb R u E.W) = true from decide_eq_true ha)]
        · rw [ite_eq_right ha, ite_eq_right (show ¬ decide (acc qb R u E.W) = true by simpa using ha)]))
      fun t ⟨tm, k3, hacc, hrej⟩ => ⟨h2.step hE k3 (o := 0) (n := 0) (by omega_using []) (by rw [tm]; exact Outside.refl _ _ _ _),
        by rw [tm, ← m1]; exact o2, ((k1.trans k2).trans k3).mono (by decide), ?_⟩
    have t25 : t.gpr .r25 = BitVec.ofNat 64 (u + E.W) := (k3.gpr .r25 (by decide)).trans a25
    by_cases ha : acc qb R u E.W
    · have hS := Dsa.Random.sample_accept _ d' _ hq hs' (by rw [hdw]; exact ha)
      rw [hdw] at hS
      refine .inr ⟨?_, ?_, ?_, ?_⟩
      · rw [hacc (by simp [ha]), hS]; rfl
      · rw [t25, hS]
      · intro k hk
        rw [hS] at hk
        cases hk
        rw [tm]; exact hc
      · rw [hS]; simp
    · have hS := Dsa.Random.sample_reject _ d' _ hq hs' (by rw [hdw]; exact ha)
      rw [hdw, List.drop_drop] at hS
      obtain ⟨r17', r31z, r31k⟩ := hrej (by simp [ha])
      by_cases hd1 : d' = 0
      · subst hd1
        refine .inr ⟨?_, ?_, ?_, fun _ => rfl⟩
        · rw [r31z rfl, hS]; rfl
        · rw [t25, hS]; rfl
        · intro k hk; rw [hS] at hk; cases hk
      · refine .inl ⟨?_, by omega_using [hd1], r17', t25, by omega_using [hu, hs], ?_⟩
        · rw [r31k (by omega_using [hd1]), (k2.gpr .r31 (by decide)).trans ((k1.gpr .r31 (by decide)).trans h31)]
        · rw [hS, Nat.add_sub_cancel]

end VG.Proof.Dsa.PPC64LE.Rnd

end

end

/-!
# DSA sampling on PPC64LE: up to 128 draws

`sample_ok`: `sample`, from the octets `u` of the tape on, is
`Random.sample q 128` on the tape from `u`: it leaves its status in `r31`,
`u` plus the octets it consumed in `r25`, and an accepted candidate in the
nonce's last `W` octets; it changes memory there only.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Rnd

open VG VG.PPC64LE VG.Proof.Bignum.PPC64LE VG.Impl.Bignum.PPC64LE VG.Impl.Dsa.PPC64LE.Random
open VG.Proof.Mont
open VG.Spec.Dsa.Random (sample)
open VG.Proof.Dsa.Random (sampleStatus)

theorem sampleStatus_le (S : Spec.Dsa.Random.Sample) : sampleStatus S ≤ 2 := by
  unfold sampleStatus
  split
  · decide
  · split <;> decide

theorem status_sub4 : ∀ st < 3, (BitVec.ofNat 64 st - BitVec.ofNat 64 4 == 0) = false := by decide

/-- What `sample` leaves, for `S = Random.sample q 128` from `u`. -/
structure SampleOut (E : SE) (R : List Byte) (u : Nat) (S : Spec.Dsa.Random.Sample) (s t : State) : Prop where
  env : SEnv E R t
  out : Outside E.F E.o E.W s.mem t.mem
  keep : Keep drawRegs s t
  r31 : t.gpr .r31 = BitVec.ofNat 64 (sampleStatus S)
  r25 : t.gpr .r25 = BitVec.ofNat 64 (u + S.used)
  cand : ∀ k, S.scalar = some k → Spec.Dsa.decodeBE (cands E t.mem) = k

theorem sampleLoop_ok {E : SE} {qb R : List Byte} {s₀ : State} {u₀ : Nat} {S₀ : Spec.Dsa.Random.Sample}
    (hE : E.Ok) (hQ : E.Q qb) :
    ∀ d s u, 1 ≤ d → d ≤ 128 → SEnv E R s → s.gpr .r25 = BitVec.ofNat 64 u → u ≤ E.rl →
      s.gpr .r17 = BitVec.ofNat 64 d → s.gpr .r31 = BitVec.ofNat 64 4 →
      Outside E.F E.o E.W s₀.mem s.mem → Keep drawRegs s₀ s →
      (sample (Spec.Dsa.decodeBE qb) d (R.drop u)).scalar = S₀.scalar →
      sampleStatus (sample (Spec.Dsa.decodeBE qb) d (R.drop u)) = sampleStatus S₀ →
      u + (sample (Spec.Dsa.decodeBE qb) d (R.drop u)).used = u₀ + S₀.used →
      WP isa (.loop (.seq draw (.block [.subi .r3 .r31 4])) (.zero .d .r3)) s (SampleOut E R u₀ S₀ s₀) := by
  intro d₀ s₁ u₁ hd₀ hd₀' h₀ h₀25 hu₀ h₀17 h₀31 ho₀ hk₀ hsc₀ hst₀ hus₀
  refine WP.loop (M := isa) (fun n (t : State) => ∃ d u, n = d ∧ 1 ≤ d ∧ d ≤ 128 ∧ SEnv E R t ∧ t.gpr .r25 = BitVec.ofNat 64 u ∧
      u ≤ E.rl ∧ t.gpr .r17 = BitVec.ofNat 64 d ∧ t.gpr .r31 = BitVec.ofNat 64 4 ∧
      Outside E.F E.o E.W s₀.mem t.mem ∧ Keep drawRegs s₀ t ∧
      (sample (Spec.Dsa.decodeBE qb) d (R.drop u)).scalar = S₀.scalar ∧
      sampleStatus (sample (Spec.Dsa.decodeBE qb) d (R.drop u)) = sampleStatus S₀ ∧
      u + (sample (Spec.Dsa.decodeBE qb) d (R.drop u)).used = u₀ + S₀.used) ?_ d₀ s₁
    ⟨d₀, u₁, rfl, hd₀, hd₀', h₀, h₀25, hu₀, h₀17, h₀31, ho₀, hk₀, hsc₀, hst₀, hus₀⟩
  rintro n t ⟨_, u, rfl, hd, hd', h, h25, hu, h17, h31, ho, hk, hsc, hst, hus⟩
  refine WP.seq (WP.mono (draw_ok hE hQ h h25 hu h17 hd hd' h31) fun t₁ ⟨h1, o1, k1, hc⟩ => ?_)
  refine WP.mono (WP.keep [.r3] (Q := fun t₂ => t₂.mem = t₁.mem ∧
    t₂.gpr .r3 = t₁.gpr .r31 - BitVec.ofNat 64 4) (by prun) (by decide)) fun t₂ ⟨⟨m2, a3⟩, k2⟩ => ?_
  have h2 : SEnv E R t₂ := h1.step hE k2 (o := 0) (n := 0) (by omega_using []) (by rw [m2]; exact Outside.refl _ _ _ _)
  have o2 : Outside E.F E.o E.W s₀.mem t₂.mem := by rw [m2]; exact ho.trans o1
  have k02 : Keep drawRegs s₀ t₂ := ((hk.trans k1).trans k2).mono (by decide)
  rcases hc with ⟨b31, h2d, b17, b25, hu', hrej⟩ | ⟨b31, b25, bc, -⟩
  · refine .inr ⟨?_, n - 1, by omega_using [hd], n - 1, u + E.W, rfl, by omega_using [h2d], by omega_using [hd'], h2,
      (k2.gpr .r25 (by decide)).trans b25, hu', (k2.gpr .r17 (by decide)).trans b17,
      (k2.gpr .r31 (by decide)).trans b31, o2, k02, ?_, ?_, ?_⟩
    · rw [eval_zero, a3, b31]; rfl
    · rw [← hsc, hrej]
    · rw [← hst, hrej, Dsa.Random.sampleStatus_reject]
    · rw [← hus, hrej]; dsimp only; omega_using []
  · refine .inl ⟨?_, ⟨h2, o2, k02, ?_, ?_, ?_⟩⟩
    · rw [eval_zero, a3, b31, status_sub4 _ (by have := sampleStatus_le (sample (Spec.Dsa.decodeBE qb) n (R.drop u)); omega_using [this])]
    · rw [(k2.gpr .r31 (by decide)).trans b31, hst]
    · rw [(k2.gpr .r25 (by decide)).trans b25, hus]
    · intro k hk'
      rw [m2]
      exact bc k (hsc.trans hk')

/-- `sample`: up to 128 draws from `u`. -/
theorem sample_ok {E : SE} {qb R : List Byte} {s : State} {u : Nat} (hE : E.Ok) (hQ : E.Q qb)
    (h : SEnv E R s) (h25 : s.gpr .r25 = BitVec.ofNat 64 u) (hu : u ≤ E.rl) :
    WP isa Impl.Dsa.PPC64LE.Random.sample s (SampleOut E R u (sample (Spec.Dsa.decodeBE qb) 128 (R.drop u)) s) := by
  unfold Impl.Dsa.PPC64LE.Random.sample
  refine WP.seq (WP.mono (WP.keep [.r17, .r31] (Q := fun t => t.mem = s.mem ∧
    t.gpr .r17 = BitVec.ofNat 64 128 ∧ t.gpr .r31 = BitVec.ofNat 64 4) (by prun) (by decide))
    fun t ⟨⟨tm, t17, t31⟩, k⟩ => ?_)
  exact sampleLoop_ok hE hQ 128 t u (by decide) (by decide)
    (h.step hE k (o := 0) (n := 0) (by omega_using []) (by rw [tm]; exact Outside.refl _ _ _ _))
    ((k.gpr .r25 (by decide)).trans h25) hu t17 t31 (by rw [tm]; exact Outside.refl _ _ _ _) (k.mono (by decide))
    rfl rfl rfl

end VG.Proof.Dsa.PPC64LE.Rnd

end

end

/-!
# DSA sampling on PPC64LE: the scan of q

`prepare_ok`: from q's `ql` octets at `r12` (`r6 = ql`), `prepare` leaves
the count `W` of its significant octets in `r28`, the address of the first
in `r27`, `r0 = 0` exactly when `q ≤ 1`, and, when `q > 1`, the mask of the
first's bits in `r29`. It reads the octet after q, which the key or the
domain holds (g's first).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Rnd

open VG VG.PPC64LE VG.Proof.Bignum.PPC64LE VG.Impl.Bignum.PPC64LE VG.Impl.Dsa.PPC64LE.Random
open VG.Proof.Mont
open VG.Proof.Dsa (significant)

/-- The registers `prepare` writes. -/
def prepRegs : List Reg := [.r0, .r3, .r4, .r5, .r14, .r15, .r16, .r17, .r27, .r28, .r29]

theorem prepare_ok {s : State} {Q : Addr} {ql : Nat} (h12 : s.gpr .r12 = Q) (h6 : s.gpr .r6 = BitVec.ofNat 64 ql)
    (hql : 1 ≤ ql) (hql' : ql ≤ 32) (hrd : ∀ i ≤ ql, InRegions (s.rd ++ s.wr) (off Q i) 1) :
    WP isa prepare s fun t =>
      (t.gpr .r28 = BitVec.ofNat 64 (significant (Spec.Rsa.bytesAt s.mem Q ql)).1 ∧
        t.gpr .r27 = off Q (ql - (significant (Spec.Rsa.bytesAt s.mem Q ql)).1) ∧
        (t.gpr .r0 = 0 ↔ ¬ 1 < Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem Q ql)) ∧
        (1 < Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem Q ql) →
          t.gpr .r29 = BitVec.ofNat 64 (maskOf (significant (Spec.Rsa.bytesAt s.mem Q ql)).2.toNat)) ∧
        t.mem = s.mem) ∧ Keep prepRegs s t := by
  refine WP.keep prepRegs ?_ (by decide)
  unfold prepare
  generalize hqb : Spec.Rsa.bytesAt s.mem Q ql = qb
  have hlen : qb.length = ql := by rw [← hqb, VG.Proof.Bignum.bytesAt_length]
  have hfit := Dsa.significant_fits qb
  refine WP.seq (WP.mono (sigLen_ok h12 h6 hql (by omega_using [hql']) fun i hi => hrd i (by omega_using [hi]))
    fun s₁ ⟨⟨a16, m1⟩, k1⟩ => ?_)
  rw [hqb] at a16
  generalize hW : (significant qb).1 = W at a16 hfit
  have hrd' : InRegions (s₁.rd ++ s₁.wr) (off Q (ql - W)) 1 := by rw [k1.rd, k1.wr]; exact hrd _ (by omega_using [])
  generalize ht : s₁.mem (off Q (ql - W)) = tb
  have htl := tb.isLt
  have e27 : off Q ql - BitVec.ofNat 64 W = off Q (ql - W) := VG.Offset.add_ofNat_sub Q (by omega_using [hlen, hfit])
  have hor : BitVec.ofNat 64 W >>> 1 ||| BitVec.ofNat 64 tb.toNat >>> 1 = BitVec.ofNat 64 (W >>> 1 ||| tb.toNat >>> 1) := by
    rw [ofNat_shr (by omega_using [hql', hlen, hfit]), ofNat_shr (by omega_using []), ofNat_or (by have := shr_lt (k := 1) (show W < 256 by omega_using [hql', hlen, hfit]); omega_using [this])
      (by have := shr_lt (k := 1) htl; omega_using [])]
  have hor' : (W >>> 1 ||| tb.toNat >>> 1) < 256 := or_lt (shr_lt (by omega_using [hql', hlen, hfit])) (shr_lt htl)
  prun [(k1.gpr .r12 (by decide)).trans h12, (k1.gpr .r6 (by decide)).trans h6, a16, off_add, e27,
    exec_lbz' (show Reg.r27 ≠ .r0 by decide) (show 0 < 2 ^ 15 by decide), hrd', BitVec.add_zero, read_byte64, ht,
    hor, nz_eq (x := W >>> 1 ||| tb.toNat >>> 1) (by omega_using [hor']), nz_eq (x := W) (by omega_using [hql', hlen, hfit]),
    valid_eq (w := W) (t := tb.toNat) (by omega_using [hql', hlen, hfit]) htl]
  have hq1 : 1 < Spec.Dsa.decodeBE qb → W ≠ 0 := fun h => by
    have := (Dsa.random_valid_scan qb).mp h; rw [hW] at this; exact this.1
  have htb : W ≠ 0 → tb = (significant qb).2 := fun hw => by
    have e1 := significant_get qb (by rw [hW]; exact hw)
    rw [hlen, hW, ← hqb, bytesAt_get s.mem Q (show ql - W < ql by omega_using [hql, hw]), hqb] at e1
    rw [← ht, m1]
    exact Option.some.inj e1
  refine ⟨?_, fun hq => ?_, m1⟩
  · by_cases hw : W = 0
    · rw [ite_eq_right (by omega_using [hw])]
      exact ⟨fun _ hq => hq1 hq hw, fun _ => rfl⟩
    · rw [htb hw, ← hW] at *
      have hv := Dsa.random_valid_scan_ge qb
      by_cases hc : 2 ≤ (significant qb).1 ∨ 2 ≤ (significant qb).2.toNat
      · rw [ite_eq_left ⟨by rw [hW]; exact hw, hc⟩]
        exact ⟨fun h => absurd h (by decide), fun h => absurd (hv.mpr hc) h⟩
      · rw [ite_eq_right (fun h => hc h.2)]
        exact ⟨fun _ h => hc (hv.mp h), fun _ => rfl⟩
  · have hw := hq1 hq
    have e := htb hw
    subst e
    have hpos : 0 < (significant qb).2.toNat := by
      have hn : (significant qb).2 ≠ 0 := fun h0 => hw (by rw [← hW]; exact (Dsa.significant_nonzero qb).mpr h0)
      exact Nat.pos_of_ne_zero fun h0 => hn (BitVec.eq_of_toNat_eq h0)
    exact smear_eq (significant qb).2.isLt hpos

end VG.Proof.Dsa.PPC64LE.Rnd
