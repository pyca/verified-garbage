module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Sel
public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Fe48.X86_64.FldS

-- separate module: the lookup's masks and selection, built in parallel with the constants' set-up

/-!
# P-384 on x86-64 with AVX512_IFMA: the choice of table entries by digits

`selCode tb j mk` leaves in lane `l` of `zmm0`–`zmm7` lane `j` of entry `f l`'s limbs, when the mask bytes at `mk`
say which lanes each entry is for (`MaskOk`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Sel

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P384Sel
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Fe48.X86_64 (Q1 q1_wp v_inj wbcast wld wpsb)
open VG.Impl.Fe48.X86_64 (v)

theorem ea_at (s : State) (d : Nat) : s.ea (at_ .rdi d) = s.gpr .rdi + BitVec.ofNat 64 d := by
  simp only [State.ea, at_, BitVec.ofInt_natCast]

/-- The masks: bit `l` of byte `mk + i - 1` is set when `f l = i`. -/
def MaskOk (s₀ : State) (mk : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, 1 ≤ i → i < 8 → ∀ l < 4, (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + i - 1))).getLsbD l = decide (f l = i)

section Hd
variable {m : Nat} [NeZero m]
open VG.Proof.Fe48.X86_64 (HdS EntS pl numL)
open VG.Proof.P256.X86_64.Ifma (envOf)

theorem numL8S (f : Nat → Int) : numL f 8 =
    f 0 + 2 ^ 48 * (f 1 + 2 ^ 48 * (f 2 + 2 ^ 48 * (f 3 + 2 ^ 48 * (f 4 + 2 ^ 48 * (f 5 + 2 ^ 48 * (f 6 + 2 ^ 48 *
      (f 7 + 2 ^ 48 * 0))))))) := rfl

theorem numL_congrS {f g : Nat → Int} (h : ∀ j < 8, f j = g j) : numL f 8 = numL g 8 := by
  rw [numL8S, numL8S, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

end Hd

/-! ## The digits' masks -/

section Dig

/-- The entry of a column whose four bits are `b0 … b3`. -/
def dIxB (b0 b1 b2 b3 : Bool) : Nat := (b0.toNat + 2 * b1.toNat + 4 * b2.toNat) ^^^ (if b3 then 0 else 7)

/-- The entries' bits of a part's first `n` lanes. -/
def accA (E : Nat → Nat) (n : Nat) : BitVec 64 := (List.range n).foldl (fun a l => a ||| (1 : BitVec 64) <<< (8 * E l + l)) 0

/-- The signs of a part's first `n` lanes. -/
def accS (S : Nat → Bool) (n : Nat) : BitVec 64 :=
  (List.range n).foldl (fun a l => a ||| (if S l then 1 else 0 : BitVec 64) <<< (56 + l)) 0

/-- The entry of lane `l` of a part whose bits are `B l k`. -/
def eOf (B : Nat → Nat → Bool) (l : Nat) : Nat := dIxB (B l 0) (B l 1) (B l 2) (B l 3)

theorem z0bit (k : Nat) : (0 : BitVec 64).getLsbD k = false := BitVec.getLsbD_zero

theorem one_shl_bit (n i : Nat) : ((1 : BitVec 64) <<< n).getLsbD i = (decide (i < 64) && decide (i = n)) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : i < 64 <;> by_cases h' : i < n <;> simp [h, h', BitVec.getLsbD_one] <;> omega

theorem b_shl_bit (b : Bool) (n i : Nat) :
    ((if b then 1 else 0 : BitVec 64) <<< n).getLsbD i = (b && decide (i < 64) && decide (i = n)) := by
  cases b
  · simp
  · exact (one_shl_bit n i).trans (by simp)

/-- The masks of a part's word: entry `i`'s in byte `i - 1`, the signs in byte 7. -/
theorem word_mask {E : Nat → Nat} (hE : ∀ l < 4, E l < 8) (S : Nat → Bool) {i l : Nat} (hi : 1 ≤ i) (hi' : i < 8)
    (hl : l < 4) : (accA E 4 >>> 8 ||| accS S 4).getLsbD (8 * (i - 1) + l) = decide (E l = i) := by
  have h0 := hE 0 (by decide); have h1 := hE 1 (by decide); have h2 := hE 2 (by decide); have h3 := hE 3 (by decide)
  simp only [accA, accS, List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, one_shl_bit, b_shl_bit, z0bit]
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := (by omega)
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or]
    constructor <;> intro h <;> omega

theorem word_sign (E : Nat → Nat) (S : Nat → Bool) {l : Nat} (hl : l < 4) :
    (accA E 4 >>> 8 ||| accS S 4).getLsbD (56 + l) = S l := by
  simp only [accA, accS, List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, one_shl_bit, b_shl_bit, z0bit]
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := (by omega)
  all_goals cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> simp

/-- Bit `k` of lane `l` of part `j` in group `v`. -/
def Bg (b : Nat → Bool) (v j l k : Nat) : Bool := b (1 + 96 * j + 16 * v + 4 * l + k)

/-- The masks' word of part `j` in group `v`. -/
def mw (b : Nat → Bool) (v j : Nat) : BitVec 64 := accA (eOf (Bg b v j)) 4 >>> 8 ||| accS (fun l => Bg b v j l 3) 4

/-- The loop's invariant after `v` groups. -/
structure DInv (wb mk : Nat) (b : Nat → Bool) (B0 : Addr) (s₀ s : State) (v : Nat) : Prop where
  rdi : s.gpr .rdi = B0
  rbx : s.gpr .rbx = BitVec.ofNat 64 (16 * v)
  r10 : s.gpr .r10 = 1
  keep : VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .r8, .r9, .r11, .rbx, .r10] s₀ s
  unch : ∀ d < 2 ^ 64, (d < mk ∨ mk + 32 * v ≤ d) → s.mem (B0 + BitVec.ofNat 64 d) = s₀.mem (B0 + BitVec.ofNat 64 d)
  done : ∀ v' < v, ∀ j < 4, ∀ k < 8,
    s.mem (B0 + BitVec.ofNat 64 (32 * v' + (mk + 8 * j) + k)) = (mw b v' j).extractLsb' (8 * k) 8

theorem dIxB_lt (b0 b1 b2 b3 : Bool) : dIxB b0 b1 b2 b3 < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- The masks that `selCode` and `selSign` read, after the digits: part `j` of group `v`. -/
theorem DInv.mask {wb mk : Nat} {b : Nat → Bool} {s₀ s : State} (h : DInv wb mk b (s₀.gpr .rdi) s₀ s 6)
    (hmk : mk + 192 < 2 ^ 62) {v j : Nat} (hv : v < 6) (hj : j < 4) :
    MaskOk s (32 * v + (mk + 8 * j)) (eOf (Bg b v j)) ∧
      ∀ l < 4, (s.mem (s.gpr .rdi + BitVec.ofNat 64 (32 * v + (mk + 8 * j) + 7))).getLsbD l = Bg b v j l 3 := by
  have byte : ∀ k < 8, ∀ l < 8, (s.mem (s.gpr .rdi + BitVec.ofNat 64 (32 * v + (mk + 8 * j) + k))).getLsbD l =
      (mw b v j).getLsbD (8 * k + l) := fun k hk l hl => by
    rw [h.rdi, h.done v hv j hj k hk, BitVec.getLsbD_extractLsb']
    simp only [hl, decide_true, Bool.true_and]
  refine ⟨fun i hi hi' l hl => ?_, fun l hl => ?_⟩
  · rw [show 32 * v + (mk + 8 * j) + i - 1 = 32 * v + (mk + 8 * j) + (i - 1) by omega, byte _ (by omega) _ (by omega)]
    exact word_mask (fun l _ => dIxB_lt _ _ _ _) _ hi hi' hl
  · rw [byte 7 (by decide) l (by omega), show 8 * 7 + l = 56 + l by omega]
    exact word_sign _ _ hl

end Dig

end VG.Proof.Fe48.X86_64.P384Sel
