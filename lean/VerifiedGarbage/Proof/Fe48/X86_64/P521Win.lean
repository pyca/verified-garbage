module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Loop
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddState
public import VerifiedGarbage.Proof.Weierstrass.CoZTable
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
import VerifiedGarbage.Proof.Ecdh.X86_64.Window
import VerifiedGarbage.Proof.Bignum.PackedRead
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Mont.X86_64.MulPX
import VerifiedGarbage.Proof.Mont.X86_64.Chain
import VerifiedGarbage.Proof.Weierstrass.PointContract
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.WindowJA
import VerifiedGarbage.Proof.Weierstrass.InvMask
import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.Comb
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.X86_64.Fprog
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst

/-!
# P-521 on x86-64 with AVX512_IFMA: the window method

`[k]P` for an odd `k` by odd 5-bit windows (`Impl/Fe48/X86_64/P521Window.lean`). The table's
proofs take its number of sums `n` and the length `Z` of the working space it reaches into: verification's
table (`n = 7`) is within the first 8 KiB, ECDH's (`n = 15`) is not, and everything else is.
-/

-- separate module: the window method's proofs, which a change to the function's literal or its checks does not rebuild

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521
open VG.Impl.Mont.X86_64 (sc)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Spec.P521 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.X25519.X86_64 (Keeps)

attribute [local irreducible] VG.Spec.P521.p

/-! ## Words into limbs -/

theorem shl_shr (x : BitVec 64) {a w r : Nat} (hw : 0 < w) (h : a + w + r = 64) : (x <<< a >>> (a + r)).toNat = x.toNat / 2 ^ r % 2 ^ w := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ (64 - a) * 2 ^ a by
    rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),
    show 64 - a = r + w by omega, Nat.pow_add, Nat.mod_mul_right_div_self]

/-- Limb `i` of a number. -/
def lim (N i : Nat) : Nat := N / 2 ^ e i % 2 ^ w i

theorem lim_lt (N : Nat) {i : Nat} (hi : i < 11) : lim N i < 2 ^ 48 := by
  have : w i ≤ 48 := by revert i; decide
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) this)

/-- The limbs' number. -/
theorem lim_sum {N : Nat} (h : N < 2 ^ 521) : numL (fun i => (lim N i : Int)) 11 = N := by
  show (lim N 0 : Int) + 2 ^ 48 * (lim N 1 + 2 ^ 47 * (lim N 2 + 2 ^ 48 * (lim N 3 + 2 ^ 47 * (lim N 4 + 2 ^ 47 * (lim N 5 + 2 ^ 48 * (lim N 6 +
    2 ^ 47 * (lim N 7 + 2 ^ 47 * (lim N 8 + 2 ^ 48 * (lim N 9 + 2 ^ 47 * (lim N 10 + 2 ^ 47 * 0))))))))))= _
  have st (i : Nat) (hi : i < 11) : N / 2 ^ e i = lim N i + 2 ^ w i * (N / 2 ^ e (i + 1)) := by
    have : e (i + 1) = e i + w i := by revert i; decide
    rw [this, Nat.pow_add, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ _).symm
  have h0 := st 0 (by decide); have h1 := st 1 (by decide); have h2 := st 2 (by decide); have h3 := st 3 (by decide); have h4 := st 4 (by decide)
  have h5 := st 5 (by decide); have h6 := st 6 (by decide); have h7 := st 7 (by decide); have h8 := st 8 (by decide); have h9 := st 9 (by decide)
  have h10 := st 10 (by decide)
  have z : N / 2 ^ e (10 + 1) = 0 := by rw [show e (10 + 1) = 521 by decide]; exact Nat.div_eq_of_lt h
  have z0 : N / 2 ^ e 0 = N := Nat.div_one N
  rw [z] at h10
  rw [z0] at h0
  clear z z0 st h
  generalize N / 2 ^ e (0 + 1) = d1 at *
  generalize N / 2 ^ e (1 + 1) = d2 at *
  generalize N / 2 ^ e (2 + 1) = d3 at *
  generalize N / 2 ^ e (3 + 1) = d4 at *
  generalize N / 2 ^ e (4 + 1) = d5 at *
  generalize N / 2 ^ e (5 + 1) = d6 at *
  generalize N / 2 ^ e (6 + 1) = d7 at *
  generalize N / 2 ^ e (7 + 1) = d8 at *
  generalize N / 2 ^ e (8 + 1) = d9 at *
  generalize N / 2 ^ e (9 + 1) = d10 at *
  generalize lim N 0 = l0 at *
  generalize lim N 1 = l1 at *
  generalize lim N 2 = l2 at *
  generalize lim N 3 = l3 at *
  generalize lim N 4 = l4 at *
  generalize lim N 5 = l5 at *
  generalize lim N 6 = l6 at *
  generalize lim N 7 = l7 at *
  generalize lim N 8 = l8 at *
  generalize lim N 9 = l9 at *
  generalize lim N 10 = l10 at *
  rw [show w 0 = 48 from rfl] at h0
  rw [show w 1 = 47 from rfl] at h1
  rw [show w 2 = 48 from rfl] at h2
  rw [show w 3 = 47 from rfl] at h3
  rw [show w 4 = 47 from rfl] at h4
  rw [show w 5 = 48 from rfl] at h5
  rw [show w 6 = 47 from rfl] at h6
  rw [show w 7 = 47 from rfl] at h7
  rw [show w 8 = 48 from rfl] at h8
  rw [show w 9 = 47 from rfl] at h9
  omega

/-! ## What code keeps -/

/-- What code keeps that writes the ranges `W`. -/
structure Fr (base : Addr) (W : List (Nat × Nat)) (s t : State) : Prop where
  scr : Scr t base 8192
  keep : KeepRegs (invClob 9) s t
  unch : Unch base W s.mem t.mem

section
variable {base : Addr} {W : List (Nat × Nat)}

theorem Fr.refl {s : State} (h : Scr s base 8192) : Fr base W s s := ⟨h, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩

/-- A longer working space, as the state before had it. -/
theorem Fr.scz {s t : State} (h : Fr base W s t) {Z : Nat} (hz : Scr s base Z) : Scr t base Z :=
  ⟨h.scr.rdi, by rw [h.keep.wr]; exact hz.wr, hz.nowrap⟩

theorem Fr.next {s t u : State} (h : Fr base W s t) {rs : List Reg} (k : KeepRegs rs t u) (hr : (∀ r ∈ rs, r ∈ invClob 9) ∧ .rdi ∉ rs) {W' : List (Nat × Nat)}
    (hU : Unch base W' t.mem u.mem) (hW : ∀ w ∈ W', ∃ w' ∈ W, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : Fr base W s u :=
  ⟨h.scr.of_keepRegs k hr.2, h.keep.trans (k.mono hr.1), (h.unch.trans hU).cover fun w hw => by
    rcases List.mem_append.1 hw with h' | h'
    · exact ⟨w, h', Nat.le_refl _, Nat.le_refl _⟩
    · exact hW w h'⟩

theorem Fr.fr {s t u : State} (h : Fr base W s t) {W' : List (Nat × Nat)} (h' : Fr base W' t u)
    (hW : ∀ w ∈ W', ∃ w' ∈ W, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : Fr base W s u := h.next h'.keep ⟨fun _ h => h, by decide⟩ h'.unch hW

/-- Code that writes no memory. -/
theorem Fr.regs {s t u : State} (h : Fr base W s t) {rs : List Reg} (k : KeepRegs rs t u) (hr : (∀ r ∈ rs, r ∈ invClob 9) ∧ .rdi ∉ rs)
    (hm : u.mem = t.mem) : Fr base W s u :=
  h.next k hr (W' := []) (by rw [hm]; exact Unch.refl _ _ _) (by simp)

/-- A range that code does not write. -/
theorem Fr.val {s t : State} (h : Fr base W s t) {d k : Nat} (hd : ∀ w ∈ W, d + 8 * k ≤ w.1 ∨ w.1 + w.2 ≤ d) (hd' : d + 8 * k ≤ 8192) :
    wordsVal t.mem base d k = wordsVal s.mem base d k := h.unch.wordsVal hd (by omega)

theorem ea_at (s : State) (r : Reg) (o : Nat) : s.ea (at_ r o) = s.gpr r + BitVec.ofNat 64 o := by
  show s.gpr r + BitVec.ofInt 64 ((o : Nat) : Int) = _
  rw [BitVec.ofInt_natCast]

theorem ea_off {s : State} {r : Reg} {d o : Nat} (h : s.gpr r = base + BitVec.ofNat 64 d) : s.ea (at_ r o) = base + BitVec.ofNat 64 (d + o) := by
  rw [ea_at, h, Offset.add_add]

/-! ## The numbers into their slots -/

theorem limb_ok {s : State} (hs : Scr s base 8192) {l i : Nat} (hl : l < 4) (hi : i < 11) (hc : s.gpr .rcx = base + BitVec.ofNat 64 (72 * l))
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 (8 * l)) :
    WP isa (.block (limb i)) s fun t => t.mem = s.mem.writeW (base + BitVec.ofNat 64 (3328 + 32 * i + 8 * l))
      (BitVec.ofNat 64 (lim (wordsVal s.mem base (1704 + 72 * l) 9) i)) ∧ KeepRegs [.rax] s t := by
  have hb : e i / 8 + 8 ≤ 8 * 9 := by revert i; decide
  have hw : 0 < w i ∧ (64 - w i - e i % 8) + w i + e i % 8 = 64 ∧ 0 < 64 - w i - e i % 8 := by revert i; decide
  have r1 := in_rd hs (d := 1704 + 72 * l + e i / 8) (n := 8) (by omega) (by decide)
  have r2 := in_wr hs (d := 3328 + 32 * i + 8 * l) (n := 8) (by omega) (by decide)
  have h1 : s.gpr .rcx + BitVec.ofNat 64 (S1 + e i / 8) = base + BitVec.ofNat 64 (1704 + 72 * l + e i / 8) := by
    rw [hc, Offset.add_add]; congr 2; unfold S1; omega
  have h2 : s.gpr .rdx + BitVec.ofNat 64 (SLOTS + 32 * i) = base + BitVec.ofNat 64 (3328 + 32 * i + 8 * l) := by
    rw [hd, Offset.add_add]; congr 2; unfold SLOTS; omega
  have hv : BitVec.ofNat 64 (lim (wordsVal s.mem base (1704 + 72 * l) 9) i) = (Mont.word s.mem base (1704 + 72 * l + e i / 8)) <<< (64 - w i - e i % 8) >>> (64 - w i) := by
    apply BitVec.eq_of_toNat_eq
    have h3 := shl_shr (Mont.word s.mem base (1704 + 72 * l + e i / 8)) hw.1 hw.2.1
    rw [show 64 - w i - e i % 8 + e i % 8 = 64 - w i by omega] at h3
    rw [h3, uword hb, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (lim_lt _ hi) (by decide)), lim]
    generalize wordsVal s.mem base (1704 + 72 * l) 9 = N
    have h4 : 2 ^ 64 = 2 ^ (e i % 8) * 2 ^ (64 - e i % 8) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h4, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 8 * (e i / 8) + e i % 8 = e i by omega]
  rw [hv]
  refine wpk _ ?_ rfl
  unfold limb
  have a1 : 1 ≤ 64 - w i - e i % 8 := hw.2.2
  have a2 : 64 - w i - e i % 8 ≤ 63 := by omega
  have b1 : 1 ≤ 64 - w i := by omega
  have b2 : 64 - w i ≤ 63 := by omega
  generalize 64 - w i - e i % 8 = a at a1 a2 ⊢
  generalize 64 - w i = b at b1 b2 ⊢
  xrun [ea_at, h1, h2, r1, r2, a1, a2, b1, b2]

/-- What slot `SE` takes. -/
theorem limbs_ok {s : State} (hs : Scr s base 8192) {l : Nat} (hl : l < 4) (hc : s.gpr .rcx = base + BitVec.ofNat 64 (72 * l))
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 (8 * l)) : ∀ n ≤ 11, WP isa (.block ((List.range n).flatMap limb)) s fun t =>
      (∀ i < n, Mont.word t.mem base (3328 + 32 * i + 8 * l) = BitVec.ofNat 64 (lim (wordsVal s.mem base (1704 + 72 * l) 9) i)) ∧
      (∀ i < 11, ∀ k < 4, k ≠ l → Mont.word t.mem base (3328 + 32 * i + 8 * k) = Mont.word s.mem base (3328 + 32 * i + 8 * k)) ∧
      Unch base [(3328, 352)] s.mem t.mem ∧ KeepRegs [.rax] s t
  | 0, _ => WP.block_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ _ _ => rfl, Unch.refl _ _ _, ⟨fun _ _ => rfl, rfl, rfl⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (limbs_ok hs hl hc hd n (by omega)) fun t ⟨tw, tk, Ut, kt⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (limb_ok (hs.of_keepRegs kt (by decide)) hl (i := n) (by omega) (by rw [kt.gpr _ (by decide)]; exact hc) (by rw [kt.gpr _ (by decide)]; exact hd))
      fun u ⟨um, ku⟩ => ?_
    have U : Outside base (3328 + 32 * n + 8 * l) 8 t.mem u.mem := by rw [um]; exact writeW_outside _ _ _ (by omega)
    refine ⟨fun i hi => ?_, fun i hi k hk hkl => ?_, (Ut.trans U.unch).cover (by simp; omega), kt.trans ku⟩
    · by_cases h : i = n
      · subst h
        rw [um, Ut.wordsVal (by simp; omega) (by omega)]; exact word_writeW_self ..
      · rw [U.word (by omega) (by omega)]; exact tw i (by omega)
    · rw [U.word (by omega) (by omega)]; exact tk i hi k hk hkl

/-- The limbs of the four numbers, exactly, and the constants' address. -/
theorem toV_okL {s : State} (hs : Scr s base 8192) :
    WP isa Impl.Fe48.X86_64.P521.toV.inline s fun t => Fr base [(3328, 352)] s t ∧ KeepRegs [.rax, .rcx, .rdx, .rsi, .r8, .r10] s t ∧ t.gpr .r10 = base + BitVec.ofNat 64 2440 ∧
      ∀ l < 4, ∀ j < 11, pl 0 t (136 + j) l = (lim (wordsVal s.mem base (1704 + 72 * l) 9) j : Int) := by
  have e0 : Impl.Fe48.X86_64.P521.toV.inline = .seq (.block [.movqR .rsi .xmm10, .mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB)), .mov .rcx (.reg .rdi), .mov .rdx (.reg .rdi), .mov32 .r8 (.imm 4)])
    (.loop (.block ((List.range 11).flatMap limb ++ [.alu .add .rcx (.imm 72), .alu .add .rdx (.imm 8), .alu .sub .r8 (.imm 1)])) .ne) := rfl
  have h0 : WP isa (.block [.movqR .rsi .xmm10, .mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB)), .mov .rcx (.reg .rdi), .mov .rdx (.reg .rdi), .mov32 .r8 (.imm 4)]) s
      fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2440 ∧ t.gpr .rcx = s.gpr .rdi ∧ t.gpr .rdx = s.gpr .rdi ∧ t.gpr .r8 = BitVec.ofNat 64 4 ∧ t.mem = s.mem) ∧
        KeepRegs [.rcx, .rdx, .rsi, .r8, .r10] s t := by
    refine wpk _ ?_ rfl
    have e : (BitVec.ofNat 32 KB).signExtend 64 = BitVec.ofNat 64 2440 := by decide
    xrun [e]
  rw [e0]
  refine WP.seq (WP.mono h0 fun a ⟨⟨a10, ac, ad, a8, am⟩, ka⟩ => ?_)
  rw [hs.rdi] at a10 ac ad
  have Fa := (Fr.refl (W := [(3328, 352)]) hs).regs ka (by decide) am
  refine countLoop_ok (n := 4) (Inv := fun j t => Fr base [(3328, 352)] s t ∧ KeepRegs [.rax, .rcx, .rdx, .rsi, .r8, .r10] s t ∧ t.gpr .r10 = base + BitVec.ofNat 64 2440 ∧
      t.gpr .r8 = BitVec.ofNat 64 j ∧ t.gpr .rcx = base + BitVec.ofNat 64 (72 * (4 - j)) ∧ t.gpr .rdx = base + BitVec.ofNat 64 (8 * (4 - j)) ∧
      ∀ l < 4 - j, ∀ i < 11, Mont.word t.mem base (3328 + 32 * i + 8 * l) = BitVec.ofNat 64 (lim (wordsVal s.mem base (1704 + 72 * l) 9) i))
    (fun j t h1 hj ⟨Ft, kt, t10, t8, tc, td, tw⟩ => ?_) (fun t ⟨Ft, kt, t10, _, _, _, tw⟩ => ⟨Ft, kt, t10, fun l hl => ?_⟩) (by decide)
    ⟨Fa, ka.mono (by decide), a10, a8, by rw [ac]; simp, by rw [ad]; simp, fun l hl => absurd hl (by omega)⟩
  · rw [WP.block_append_iff]
    refine WP.mono (limbs_ok Ft.scr (l := 4 - j) (by omega) tc td 11 (Nat.le_refl _)) fun b ⟨bw, bk, Ub, kb⟩ => ?_
    have Fb := Ft.next kb (by decide) Ub (by simp)
    have h2 : WP isa (.block [.alu .add .rcx (.imm 72), .alu .add .rdx (.imm 8), .alu .sub .r8 (.imm 1)]) b fun u =>
        (u.gpr .rcx = b.gpr .rcx + BitVec.ofNat 64 72 ∧ u.gpr .rdx = b.gpr .rdx + BitVec.ofNat 64 8 ∧ u.gpr .r8 = BitVec.ofNat 64 (j - 1) ∧
          u.zf = some (decide (j - 1 = 0)) ∧ u.mem = b.mem) ∧ KeepRegs [.rcx, .rdx, .r8] b u := by
      refine wpk _ ?_ rfl
      have e8 : b.gpr .r8 = BitVec.ofNat 64 j := by rw [kb.gpr _ (by decide)]; exact t8
      have i1 : (72 : BitVec 32).signExtend 64 = BitVec.ofNat 64 72 := by decide
      have i2 : (8 : BitVec 32).signExtend 64 = BitVec.ofNat 64 8 := by decide
      have i3 : (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 := by decide
      have i4 : BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) ∧ (BitVec.ofNat 64 (j - 1) == 0) = decide (j - 1 = 0) := by
        rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;> decide
      xrun [e8, i1, i2, i3, i4.1, i4.2]
    refine WP.mono h2 fun u ⟨⟨uc, ud, u8, uz, um⟩, ku⟩ => ?_
    have Fu := Fb.regs ku (by decide) um
    refine ⟨⟨Fu, (kt.trans (kb.mono (by decide))).trans (ku.mono (by decide)), ?_, u8, ?_, ?_, fun l hl i hi => ?_⟩, uz⟩
    · rw [ku.gpr _ (by decide), kb.gpr _ (by decide)]; exact t10
    · rw [uc, kb.gpr _ (by decide), tc, Offset.add_add]; congr 2; omega
    · rw [ud, kb.gpr _ (by decide), td, Offset.add_add]; congr 2; omega
    · rw [um]
      by_cases h : l = 4 - j
      · subst h
        rw [bw i hi, Ft.val (by simp; omega) (by omega)]
      · rw [bk i hi l (by omega) h]; exact tw l (by omega) i hi
  · intro j hj
    have hlt := lim_lt (wordsVal s.mem base (1704 + 72 * l) 9) hj
    rw [pl_slot Ft.scr.rdi (by omega), show 32 * (136 + j - 32) + 8 * l = 3328 + 32 * j + 8 * l by omega, tw l hl j hj, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega

/-- An element whose limbs are exactly a number's. -/
theorem hd_of_lim {t : State} {N l : Nat} (hb : N < 2 ^ 521) (ti : ∀ j < 11, pl 0 t (136 + j) l = (lim N j : Int)) :
    Hd 0 11 t ⟨136, l, 1⟩ (Fin.ofNat p N) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 t (136 + j) l ∧ pl 0 t (136 + j) l ≤ _
    have hlt := lim_lt N hj
    have := le_un 11; rw [ti j hj]; dsimp only; omega
  · have e : numL (fun j => pl 0 t (136 + j) l) 11 = ((N : Nat) : Int) := by
      rw [← lim_sum hb]
      exact sumL_congr fun j hj => ti j (List.mem_range.1 hj)
    show ofI p (numL (fun j => pl 0 t (136 + j) l) 11) = _
    rw [e, ofI_natCast]

/-- The limbs of the four numbers, and the constants' address. -/
theorem toV_ok {s : State} (hs : Scr s base 8192) (hb : ∀ l < 4, wordsVal s.mem base (1704 + 72 * l) 9 < 2 ^ 521) :
    WP isa Impl.Fe48.X86_64.P521.toV.inline s fun t => Fr base [(3328, 352)] s t ∧ KeepRegs [.rax, .rcx, .rdx, .rsi, .r8, .r10] s t ∧ t.gpr .r10 = base + BitVec.ofNat 64 2440 ∧
      ∀ l < 4, Hd 0 11 t ⟨136, l, 1⟩ (Fin.ofNat p (wordsVal s.mem base (1704 + 72 * l) 9)) :=
  WP.mono (toV_okL hs) fun _ ⟨F, k, t10, ht⟩ => ⟨F, k, t10, fun l hl => hd_of_lim (hb l hl) (ht l hl)⟩

/-! ## Lanes into words -/

theorem packE_val (a b c d f g : BitVec 64) (hb : b.toNat < 2 ^ 49) (hd : d.toNat < 2 ^ 49) :
    a.toNat + 2 ^ 64 * ((b <<< 31).toNat + 2 ^ 64 * ((b >>> 33 + c <<< 62).toNat + 2 ^ 64 * ((c >>> 2).toNat + 2 ^ 64 * ((d <<< 29).toNat +
      2 ^ 64 * ((d >>> 35 + f <<< 59).toNat + 2 ^ 64 * ((f >>> 5).toNat + 2 ^ 64 * ((g <<< 17 >>> 17 <<< 26).toNat + 2 ^ 64 * (g <<< 17 >>> 17 >>> 38).toNat))))))) =
    a.toNat + 2 ^ 95 * b.toNat + 2 ^ 190 * c.toNat + 2 ^ 285 * d.toNat + 2 ^ 379 * f.toNat + 2 ^ 474 * (g.toNat % 2 ^ 47) := by
  have ha := a.isLt; have hc := c.isLt; have hf := f.isLt; have hg := g.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  generalize a.toNat = a at *
  generalize b.toNat = b at *
  generalize c.toNat = c at *
  generalize d.toNat = d at *
  generalize f.toNat = f at *
  generalize g.toNat = g at *
  rw [show (g * 2 ^ 17 % 2 ^ 64) / 2 ^ 17 = g % 2 ^ 47 by omega]
  have hh : g % 2 ^ 47 < 2 ^ 47 := Nat.mod_lt _ (by decide)
  generalize g % 2 ^ 47 = h at *
  have e1 : b * 2 ^ 31 % 2 ^ 64 + 2 ^ 64 * (b / 2 ^ 33) = 2 ^ 31 * b := by omega
  have e2 : (b / 2 ^ 33 + c * 2 ^ 62 % 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * (c / 2 ^ 2) = b / 2 ^ 33 + 2 ^ 62 * c := by omega
  have e3 : d * 2 ^ 29 % 2 ^ 64 + 2 ^ 64 * (d / 2 ^ 35) = 2 ^ 29 * d := by omega
  have e4 : (d / 2 ^ 35 + f * 2 ^ 59 % 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * (f / 2 ^ 5) = d / 2 ^ 35 + 2 ^ 59 * f := by omega
  have e5 : h * 2 ^ 26 % 2 ^ 64 + 2 ^ 64 * (h / 2 ^ 38) = 2 ^ 26 * h := by omega
  omega

theorem packO_val (b c d f g k : BitVec 64) (hc : c.toNat < 2 ^ 49) (hf : f.toNat < 2 ^ 49) (hk : k.toNat < 2 ^ 49) :
    (b <<< 48 + k >>> 47).toNat + 2 ^ 64 * ((b >>> 16).toNat + 2 ^ 64 * ((c <<< 15).toNat + 2 ^ 64 * ((d <<< 45).toNat + 2 ^ 64 * ((d >>> 19).toNat +
      2 ^ 64 * ((f <<< 12).toNat + 2 ^ 64 * ((g <<< 43).toNat + 2 ^ 64 * (g >>> 21).toNat)))))) =
    2 ^ 48 * b.toNat + 2 ^ 143 * c.toNat + 2 ^ 237 * d.toNat + 2 ^ 332 * f.toNat + 2 ^ 427 * g.toNat + k.toNat / 2 ^ 47 := by
  have hb := b.isLt; have hd := d.isLt; have hg := g.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  generalize b.toNat = b at *
  generalize c.toNat = c at *
  generalize d.toNat = d at *
  generalize f.toNat = f at *
  generalize g.toNat = g at *
  generalize k.toNat = k at *
  have e1 : (b * 2 ^ 48 % 2 ^ 64 + k / 2 ^ 47) % 2 ^ 64 + 2 ^ 64 * (b / 2 ^ 16) = 2 ^ 48 * b + k / 2 ^ 47 := by omega
  have e2 : c * 2 ^ 15 % 2 ^ 64 = 2 ^ 15 * c := by omega
  have e3 : d * 2 ^ 45 % 2 ^ 64 + 2 ^ 64 * (d / 2 ^ 19) = 2 ^ 45 * d := by omega
  have e4 : f * 2 ^ 12 % 2 ^ 64 = 2 ^ 12 * f := by omega
  have e5 : g * 2 ^ 43 % 2 ^ 64 + 2 ^ 64 * (g / 2 ^ 21) = 2 ^ 43 * g := by omega
  omega

/-- The word of limb `i` of lane `l` of slot `ST`. -/
abbrev lw (base : Addr) (m : Mem) (l i : Nat) : BitVec 64 := laneW base m 169 l i

theorem lm_ea (s : State) (l i : Nat) : s.ea (sc (SLOTS + (352 * Impl.Fe48.X86_64.ST + 32 * i) + 8 * l)) = s.gpr .rdi + BitVec.ofNat 64 (32 * (169 - 32) + 32 * i + 8 * l) := by
  rw [ea_sc, show SLOTS + (352 * Impl.Fe48.X86_64.ST + 32 * i) + 8 * l = 32 * (169 - 32) + 32 * i + 8 * l by unfold SLOTS Impl.Fe48.X86_64.ST; omega]

/-- The even limbs' part. -/
def evn (f : Nat → Nat) : Nat := f 0 + 2 ^ 95 * f 2 + 2 ^ 190 * f 4 + 2 ^ 285 * f 6 + 2 ^ 379 * f 8 + 2 ^ 474 * (f 10 % 2 ^ 47)
def odd (f : Nat → Nat) : Nat := 2 ^ 48 * f 1 + 2 ^ 143 * f 3 + 2 ^ 237 * f 5 + 2 ^ 332 * f 7 + 2 ^ 427 * f 9 + f 10 / 2 ^ 47

theorem packE_ok {s : State} (hs : Scr s base 8192) {l : Nat} (hl : l < 4) (hb : ∀ i < 11, (lw base s.mem l i).toNat < 2 ^ 49) :
    WP isa (.block (packE l)) s fun t => (regsVal t words9 = evn (fun i => (lw base s.mem l i).toNat) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t := by
  have hdi := hs.rdi
  have r (i : Nat) (hi : i < 11) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 (32 * (169 - 32) + 32 * i + 8 * l)) 8 := in_rd hs (by omega) (by decide)
  obtain r0 := r 0 (by decide); obtain r2 := r 2 (by decide); obtain r4 := r 4 (by decide); obtain r6 := r 6 (by decide)
  obtain r8 := r 8 (by decide); obtain r10 := r 10 (by decide)
  refine wpk _ (WP.mono (Q := fun t : State => (t.gpr .r8 = lw base s.mem l 0 ∧ t.gpr .r9 = lw base s.mem l 2 <<< 31 ∧
    t.gpr .r10 = lw base s.mem l 2 >>> 33 + lw base s.mem l 4 <<< 62 ∧ t.gpr .r11 = lw base s.mem l 4 >>> 2) ∧ (t.gpr .r12 = lw base s.mem l 6 <<< 29 ∧
    t.gpr .r13 = lw base s.mem l 6 >>> 35 + lw base s.mem l 8 <<< 59 ∧ t.gpr .r14 = lw base s.mem l 8 >>> 5) ∧
    (t.gpr .rcx = lw base s.mem l 10 <<< 17 >>> 17 <<< 26 ∧ t.gpr .rbx = lw base s.mem l 10 <<< 17 >>> 17 >>> 38) ∧ t.mem = s.mem) ?_
    fun t ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, hm⟩ => ⟨?_, hm⟩) rfl
  · rw [packE]
    unfold lm
    xrun [lm_ea, hdi, r0, r2, r4, r6, r8, r10]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · unfold evn
    dsimp only
    rw [← packE_val (lw base s.mem l 0) (lw base s.mem l 2) (lw base s.mem l 4) (lw base s.mem l 6) (lw base s.mem l 8) (lw base s.mem l 10)
      (hb 2 (by decide)) (hb 6 (by decide))]
    simp only [words9, regsVal, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    omega

theorem packO_ok {s : State} (hs : Scr s base 8192) {l : Nat} (hl : l < 4) (hb : ∀ i < 11, (lw base s.mem l i).toNat < 2 ^ 49) :
    WP isa (.block (packO l)) s fun t => (regsVal t words9 = odd (fun i => (lw base s.mem l i).toNat) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t := by
  have hdi := hs.rdi
  have r (i : Nat) (hi : i < 11) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 (32 * (169 - 32) + 32 * i + 8 * l)) 8 := in_rd hs (by omega) (by decide)
  obtain r1 := r 1 (by decide); obtain r3 := r 3 (by decide); obtain r5 := r 5 (by decide); obtain r7 := r 7 (by decide)
  obtain r9 := r 9 (by decide); obtain r10 := r 10 (by decide)
  refine wpk _ (WP.mono (Q := fun t : State => (t.gpr .r8 = lw base s.mem l 1 <<< 48 + lw base s.mem l 10 >>> 47 ∧ t.gpr .r9 = lw base s.mem l 1 >>> 16 ∧
    t.gpr .r10 = lw base s.mem l 3 <<< 15 ∧ t.gpr .r11 = lw base s.mem l 5 <<< 45) ∧ (t.gpr .r12 = lw base s.mem l 5 >>> 19 ∧
    t.gpr .r13 = lw base s.mem l 7 <<< 12 ∧ t.gpr .r14 = lw base s.mem l 9 <<< 43) ∧
    (t.gpr .rcx = lw base s.mem l 9 >>> 21 ∧ t.gpr .rbx = 0) ∧ t.mem = s.mem) ?_
    fun t ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, hm⟩ => ⟨?_, hm⟩) rfl
  · rw [packO]
    unfold lm
    xrun [lm_ea, hdi, r1, r3, r5, r7, r9, r10]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
  · unfold odd
    dsimp only
    rw [← packO_val (lw base s.mem l 1) (lw base s.mem l 3) (lw base s.mem l 5) (lw base s.mem l 7) (lw base s.mem l 9) (lw base s.mem l 10)
      (hb 3 (by decide)) (hb 7 (by decide)) (hb 10 (by decide))]
    simp only [words9, regsVal, a1, a2, a3, a4, a5, a6, a7, a8, a9, show (0 : BitVec 64).toNat = 0 from rfl]
    omega

theorem p_val : p = 2 ^ 521 - 1 := by decide +kernel

theorem evn_lt {f : Nat → Nat} (hf : ∀ i < 11, f i < 2 ^ 49) : evn f < 2 ^ 521 - 1 := by
  have := hf 0 (by decide); have := hf 2 (by decide); have := hf 4 (by decide); have := hf 6 (by decide); have := hf 8 (by decide)
  unfold evn; omega

theorem odd_lt {f : Nat → Nat} (hf : ∀ i < 11, f i < 2 ^ 49) : odd f < 2 ^ 521 - 1 := by
  have := hf 1 (by decide); have := hf 3 (by decide); have := hf 5 (by decide); have := hf 7 (by decide); have := hf 9 (by decide); have := hf 10 (by decide)
  unfold odd; omega

theorem numL_nat (f : Nat → Nat) : numL (fun i => (f i : Int)) 11 = ((evn f + odd f + (2 ^ 521 - 1) * (f 10 / 2 ^ 47) : Nat) : Int) := by
  show (f 0 : Int) + 2 ^ 48 * (f 1 + 2 ^ 47 * (f 2 + 2 ^ 48 * (f 3 + 2 ^ 47 * (f 4 + 2 ^ 47 * (f 5 + 2 ^ 48 * (f 6 +
    2 ^ 47 * (f 7 + 2 ^ 47 * (f 8 + 2 ^ 48 * (f 9 + 2 ^ 47 * (f 10 + 2 ^ 47 * 0)))))))))) = _
  unfold evn odd
  omega

theorem ofI_lane (f : Nat → Nat) : ofI p (numL (fun i => (f i : Int)) 11) = Fin.ofNat p (evn f) + Fin.ofNat p (odd f) := by
  rw [numL_nat, ofI_natCast, ← ofNat_add']
  apply Fin.ext
  show _ % p = _ % p
  rw [← p_val, Nat.add_mul_mod_self_left]

/-- A lane's element as a sum. -/
theorem pack_ok {s : State} (hs : Scr s base 8192) {l a b : Nat} (hl : l < 4) (hb : ∀ i < 11, (lw base s.mem l i).toNat < 2 ^ 49) (ha : a + 72 ≤ 3328)
    (hb' : b + 72 ≤ 3328) (hab : a + 72 ≤ b ∨ b + 72 ≤ a) :
    WP isa (.block (pack l a b)) s fun t => (wordsVal t.mem base a 9 = evn (fun i => (lw base s.mem l i).toNat) ∧
        wordsVal t.mem base b 9 = odd (fun i => (lw base s.mem l i).toNat)) ∧ Unch base [(a, 72), (b, 72)] s.mem t.mem ∧
      KeepRegs [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t := by
  simp only [pack, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (packE_ok hs hl hb) fun t ⟨⟨t1, tm⟩, kt⟩ => ?_
  have ht := hs.of_keepRegs kt (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (stores_ok words9 ht (o := a) (by simp only [words9, List.length]; omega) (by decide)) fun u ⟨u1, ku, Ou⟩ => ?_
  have hu := ht.of_keepRegs ku (by decide)
  have Uu : Unch base [(a, 72)] s.mem u.mem := by rw [← tm]; exact Ou.unch
  have el (i : Nat) (hi : i < 11) : lw base u.mem l i = lw base s.mem l i := Uu.word (by simp; omega) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (packO_ok hu hl fun i hi => by rw [el i hi]; exact hb i hi) fun v ⟨⟨v1, vm⟩, kv⟩ => ?_
  have hv := hu.of_keepRegs kv (by decide)
  refine WP.mono (stores_ok words9 hv (o := b) (by simp only [words9, List.length]; omega) (by decide)) fun w ⟨w1, kw, Ow⟩ => ?_
  have Uw : Unch base [(b, 72)] u.mem w.mem := by rw [← vm]; exact Ow.unch
  refine ⟨⟨?_, ?_⟩, Uu.trans Uw, (((kt.trans (ku.mono (by decide))).trans kv).trans (kw.mono (by decide)))⟩
  · rw [Uw.wordsVal (by simp; omega) (by omega), ← t1]; exact u1
  · refine w1.trans (v1.trans ?_)
    unfold odd
    dsimp only
    rw [el 1 (by decide), el 3 (by decide), el 5 (by decide), el 7 (by decide), el 9 (by decide), el 10 (by decide)]

/-! ## Numbers modulo `p` -/

/-- The slots of the numbers that programs modulo `p` are about. -/
def slL : List Nat := [1072, 1144, 1216, 1288, 1704, 1776, 1848, 1920, 1992, 2064, 2152, 2224, 2800, 3160]

/-- Where the modulus and its products' own space are. -/
structure MP (M : Impl.Mont.Mod) : Prop where
  n : M.n = 9
  mo : M.mo = 64
  tmp : M.tmp = 4024

theorem MP.lay {M : Impl.Mont.Mod} (h : MP M) : Lay M 8192 (· ∈ slL) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.n]; decide
  · rw [h.n]; exact fun x y hx hy => (by decide : ∀ x ∈ slL, ∀ y ∈ slL, x ≠ y → x + 8 * 9 ≤ y ∨ y + 8 * 9 ≤ x) x hx y hy
  · rw [h.n, h.mo]; decide
  · rw [h.n, h.tmp]; decide

theorem unitP (k : Nat) : UnitMod p (2 ^ k) := unitMod_pow_two (by decide +kernel) k
theorem unitR : UnitMod p (2 ^ (64 * 9)) := by apply unitP

/-- The element that the number at `x` is in Montgomery's form. -/
def tm (base : Addr) (m : Mem) (x : Nat) : Fin p := toM p (2 ^ (64 * 9)) (wordsVal m base x 9)

theorem one_word {m R w : Nat} [NeZero m] (hR : UnitMod m R) (hw : w < m) (h : toM m R w = 1) : w = R % m := by
  unfold toM at h
  have hu := mul_rinv hR
  have e : Fin.ofNat m w = Fin.ofNat m R := by grind
  have := congrArg Fin.val e
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hw] at this

theorem tm_word {m : Mem} {x : Nat} (hw : wordsVal m base x 9 < p) (h : tm base m x = 1) : wordsVal m base x 9 = 2 ^ (64 * 9) % p := by
  have u := unitR
  unfold tm at h
  generalize 2 ^ (64 * 9) = R at u h ⊢
  exact one_word u hw h

theorem tm_zero {m : Mem} {x : Nat} (hw : wordsVal m base x 9 < p) : tm base m x = 0 ↔ wordsVal m base x 9 = 0 := by
  have u := unitR
  unfold tm
  generalize 2 ^ (64 * 9) = R at u ⊢
  exact toM_eq_zero_iff u hw

theorem fp_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (ops : List FOp) (V : List Nat)
    (hV : ∀ x ∈ V, x ∈ slL) (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, x ∈ slL) (hR : readsOk ops V = true) (hl : ∀ x ∈ V, wordsVal s.mem base x 9 < p) :
    WP isa (fprogB M ops).inline s fun t => Fr base (ops.map (fun o => (o.out, 72)) ++ [(4024, 72)]) s t ∧ KeepRegs (clob 9) s t ∧ ModOkW M 8192 p t.mem base ∧
      ∀ x ∈ validAfter ops V, wordsVal t.mem base x 9 < p ∧ tm base t.mem x = runOps ops (tm base s.mem) x := by
  refine WP.mono (fprogB_ok h.lay (by rw [h.n]; exact unitR) ops (V := V) (E := tm base s.mem)
    ⟨hs, hM, hV, by rw [h.n]; exact hl, by rw [h.n]; exact fun _ _ => rfl⟩ hS hR) fun t ⟨k, I⟩ => ?_
  have kr : KeepRegs (clob 9) s t := by rw [← h.n]; exact ⟨k.gpr, k.rd, k.wr⟩
  have hU := k.unch
  rw [h.n, h.tmp] at hU
  have hU' : Unch base (ops.map (fun o => (o.out, 72)) ++ [(4024, 72)]) s.mem t.mem := by rw [List.map_map] at hU; exact hU
  refine ⟨(Fr.refl hs).next kr ⟨fun r hr => ?_, rdi_not_clob 9⟩ hU' fun w hw => ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩, kr, I.mod, fun x hx => ?_⟩
  · revert r; decide
  · have h1 := I.lt x hx; have h2 := I.val x hx
    rw [h.n] at h1 h2
    exact ⟨h1, h2⟩

/-! ## The vectors' elements as numbers -/

theorem carOut : check par p (bd 11 (-(31 * 2 ^ 57)) (-2 ^ 63)) (bd 11 (31 * 2 ^ 57) (2 ^ 63 - 1)) (linR (p - 1) (wds 11) (rg 0 11)) (wds 11) (rg 0 11)
    ivO (ivO + 2 ^ 48 + 2 ^ 17) carI = some () := by decide +kernel

theorem save_chk : linChk par 1 (saveK 11) (saveO 11 169) save = some () := by decide +kernel

theorem evn_congr {f g : Nat → Nat} (h : ∀ i < 11, f i = g i) : evn f = evn g := by
  unfold evn; rw [h 0 (by decide), h 2 (by decide), h 4 (by decide), h 6 (by decide), h 8 (by decide), h 10 (by decide)]
theorem odd_congr {f g : Nat → Nat} (h : ∀ i < 11, f i = g i) : odd f = odd g := by
  unfold odd; rw [h 1 (by decide), h 3 (by decide), h 5 (by decide), h 7 (by decide), h 9 (by decide), h 10 (by decide)]

theorem c2_val : 2 ^ 111 = 2 * (2 ^ (64 * 9) * 2 ^ (64 * 9)) % p := by decide +kernel

theorem mul_in2 {R c : Nat} (hR : UnitMod p R) (hc : c = 2 * (R * R) % p) (v w : Nat) :
    (toM p R v + toM p R w) * toM p R c = 2 * (Fin.ofNat p v + Fin.ofNat p w) := by
  have h1 := toM_in (v := v) hR
  have h2 := toM_in (v := w) hR
  rw [← hc] at h1 h2
  grind

theorem mul_c2 (v w : Nat) : (toM p (2 ^ (64 * 9)) v + toM p (2 ^ (64 * 9)) w) * toM p (2 ^ (64 * 9)) (2 ^ 111) = 2 * (Fin.ofNat p v + Fin.ofNat p w) :=
  mul_in2 unitR c2_val v w

/-- The field operations of `toW`. -/
def wOps : List FOp := [.add 1072 1072 1992, .add 1144 1144 2064, .add 1216 1216 1288, .mul 1072 1072 2224, .mul 1144 1144 2224, .mul 1216 1216 2224]

theorem wOps_run {F : Type} [Lean.Grind.CommRing F] (E : Nat → F) : runOps wOps E 1072 = (E 1072 + E 1992) * E 2224 ∧ runOps wOps E 1144 = (E 1144 + E 2064) * E 2224 ∧
    runOps wOps E 1216 = (E 1216 + E 1288) * E 2224 := ⟨rfl, rfl, rfl⟩

/-- What `toW` writes. -/
def wW : List (Nat × Nat) := [(1072, 288), (1992, 144), (2224, 72), (3680, 1600)]

theorem toW_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hc : Ctx par s) {x : Nat → Fin p} {K : List Ent}
    (hK : 4 ≤ K.length ∧ ∀ i < 4, (K.getD i .zero).b = 0 ∧ (K.getD i .zero).k = i ∧ (K.getD i .zero).u ≤ 41) (hH : Holds 0 11 s K x) :
    WP isa (toW M).inline s fun t => Fr base wW s t ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      tm base t.mem 1072 = 2 * x 0 ∧ tm base t.mem 1144 = 2 * x 1 ∧ tm base t.mem 1216 = 2 * x 2 := by
  have e0 : (toW M).inline = .seq (.block ((carI ++ save) ++ (vzOut ++ (pack 0 1072 1992 ++ (pack 1 1144 2064 ++ (pack 2 1216 1288 ++ setConst 9 2224 (2 ^ 111)))))))
      (fprogB M wOps).inline := by
    simp only [toW, words, Code.inline, List.append_assoc]; rfl
  have h4 : Holds 0 11 s [⟨0, 0, 41⟩, ⟨0, 1, 41⟩, ⟨0, 2, 41⟩, ⟨0, 3, 41⟩] x := holds_le hH ⟨hK.1, fun i hi => by
    have hi : i < 4 := hi
    obtain ⟨a, b, c⟩ := hK.2 i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact ⟨a, b, c⟩⟩ fun _ _ => rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (lanes_ok (q := 169) (yb := 11) (P := par) (zs := [(4736, 544)]) (ys := [(3680, 1600)]) (H := 2 ^ 48 + 2 ^ 17) rfl (by decide) (by decide) (by decide) (by decide) (by decide) carOut save_chk (by decide) hc hs.rdi
    (by decide) h4) fun a ⟨va, ha⟩ => ?_
  have Fa : Fr base wW s a := (Fr.refl hs).next (rs := []) ⟨fun r _ => by rw [va.gpr], va.rd, va.wr⟩ (by decide) (W' := [(3680, 1600)])
    (by have := va.mem; rw [hs.rdi] at this; exact this) (by simp [wW])
  rw [WP.block_append_iff]
  refine WP.mono (vzOut_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by decide) bm
  rw [← bm] at ha
  have hb (l : Nat) (hl : l < 4) : ∀ i < 11, (lw base b.mem l i).toNat < 2 ^ 49 := fun i hi => Nat.lt_of_le_of_lt ((ha l hl).1 i hi) (by decide)
  have eq {m' : Mem} {W : List (Nat × Nat)} (hU : Unch base W b.mem m') (hW : ∀ w ∈ W, w.1 + w.2 ≤ 3328) {l : Nat} (hl : l < 4) :
      ∀ i < 11, lw base m' l i = lw base b.mem l i := fun i hi => hU.word (fun w hw => by have := hW w hw; omega) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (pack_ok Fb.scr (l := 0) (a := 1072) (b := 1992) (by decide) (hb 0 (by decide)) (by decide) (by decide) (by decide)) fun c ⟨⟨c1, c2⟩, Uc, kc⟩ => ?_
  have Fc := Fb.next kc (by decide) Uc (by simp [wW])
  rw [WP.block_append_iff]
  refine WP.mono (pack_ok Fc.scr (l := 1) (a := 1144) (b := 2064) (by decide) (fun i hi => by rw [eq Uc (by simp) (by decide) i hi]; exact hb 1 (by decide) i hi)
    (by decide) (by decide) (by decide)) fun d ⟨⟨d1, d2⟩, Ud, kd⟩ => ?_
  have Fd := Fc.next kd (by decide) Ud (by simp [wW])
  rw [WP.block_append_iff]
  refine WP.mono (pack_ok Fd.scr (l := 2) (a := 1216) (b := 1288) (by decide) (fun i hi => by rw [eq (Uc.trans Ud) (by simp) (by decide) i hi]; exact hb 2 (by decide) i hi)
    (by decide) (by decide) (by decide)) fun e ⟨⟨e1, e2⟩, Ue, ke⟩ => ?_
  have Fe := Fd.next ke (by decide) Ue (by simp [wW])
  refine WP.mono (setConst_ok Fe.scr (n := 9) (o := 2224) (x := 2 ^ 111) (by decide) (by decide +kernel)) fun f ⟨f1, kf, Of⟩ => ?_
  have Uf := Of.unch
  have Ff := Fe.next kf (by decide) Uf (by simp [wW])
  have hM' := hM.unch Ff.unch (by rw [h.n, h.mo]; decide) hs.nowrap
  have lt (l : Nat) (hl : l < 4) := And.intro (evn_lt (hb l hl)) (odd_lt (hb l hl))
  have qd := fun i hi => congrArg BitVec.toNat (eq Uc (by simp) (l := 1) (by decide) i hi)
  have qe := fun i hi => congrArg BitVec.toNat (eq (Uc.trans Ud) (by simp) (l := 2) (by decide) i hi)
  have g1 := ((Ud.trans (Ue.trans Uf)).wordsVal (d := 1072) (k := 9) (by simp) (by decide)).trans c1
  have g2 := ((Ud.trans (Ue.trans Uf)).wordsVal (d := 1992) (k := 9) (by simp) (by decide)).trans c2
  have g3 := (((Ue.trans Uf).wordsVal (d := 1144) (k := 9) (by simp) (by decide)).trans d1).trans (evn_congr qd)
  have g4 := (((Ue.trans Uf).wordsVal (d := 2064) (k := 9) (by simp) (by decide)).trans d2).trans (odd_congr qd)
  have g5 := ((Uf.wordsVal (d := 1216) (k := 9) (by simp) (by decide)).trans e1).trans (evn_congr qe)
  have g6 := ((Uf.wordsVal (d := 1288) (k := 9) (by simp) (by decide)).trans e2).trans (odd_congr qe)
  refine WP.mono (fp_ok h Ff.scr hM' _ [1072, 1144, 1216, 1992, 2064, 1288, 2224] (by decide) (by decide) (by decide) ?_) fun t ⟨Ft, _, Mt, ht⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [g1, g2, g3, g4, g5, g6, f1, p_val]
    exact ⟨(lt 0 (by decide)).1, (lt 1 (by decide)).1, (lt 2 (by decide)).1, (lt 0 (by decide)).2, (lt 1 (by decide)).2, (lt 2 (by decide)).2, by decide +kernel⟩
  · have hx (l : Nat) (hl : l < 4) : Fin.ofNat p (evn fun i => (lw base b.mem l i).toNat) + Fin.ofNat p (odd fun i => (lw base b.mem l i).toNat) = x l :=
      (ofI_lane fun i => (lw base b.mem l i).toNat).symm.trans (ha l hl).2
    have V1 := ht 1072 (by decide); have V2 := ht 1144 (by decide); have V3 := ht 1216 (by decide)
    refine ⟨Ff.fr Ft (by decide), Mt, ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨V1.1, V2.1, V3.1⟩
    · rw [V1.2, (wOps_run _).1]
      unfold tm
      rw [g1, g2, f1, mul_c2, hx 0 (by decide)]
    · rw [V2.2, (wOps_run _).2.1]
      unfold tm
      rw [g3, g4, f1, mul_c2, hx 1 (by decide)]
    · rw [V3.2, (wOps_run _).2.2]
      unfold tm
      rw [g5, g6, f1, mul_c2, hx 2 (by decide)]

/-! ## The constants -/

/-- The constants at `kb`. -/
def KAt (base : Addr) (kb : Nat) (m : Mem) : Prop := ∀ i < 30, word m base (kb + 8 * i) = BitVec.ofNat 64 (kwLit.getD i 0)

abbrev KOk (base : Addr) (m : Mem) : Prop := KAt base 2440 m

theorem KAt.unch {kb : Nat} {m m' : Mem} (h : KAt base kb m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, kb + 240 ≤ w.1 ∨ w.1 + w.2 ≤ kb) (hkb : kb + 240 ≤ 8192 := by decide) : KAt base kb m' := fun i hi => by
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega), h i hi]

/-- The blocks' context, with any constants there are. -/
theorem ctxG_ok {base : Addr} {kb : Nat} {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 kb) {cst : List Nat} (hl : (kb + 8 * cst.length ≤ 3328 ∨ 5280 ≤ kb) ∧ kb + 8 * cst.length ≤ 8192)
    (hk : ∀ i < cst.length, word s.mem base (kb + 8 * i) = BitVec.ofNat 64 (cst.getD i 0)) : Ctx { par0 with cst } s := by
  have hn := hs.nowrap
  refine ⟨fun d hd => ?_, (by decide : 5280 < 2 ^ 62), fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega),
    fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), fun d hd => ?_, fun d hd => all1 ?_, fun i hi => ?_, (by decide : Reg.r10 ≠ .rdi)⟩
  · rw [hs.rdi]; exact in_wr hs (by have : d + 32 ≤ 5280 := hd; omega) (by decide)
  · dsimp only at hd
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10, Offset.add_add]
    exact in_rd hs (by omega) (by decide)
  · dsimp only at hd
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + BitVec.ofNat 64 3328) 1952
    rw [h10, hs.rdi, Offset.add_add]
    exact Offset.sep base (by omega) (by omega) (by omega)
  · show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, Offset.add_add]; exact hk i hi

theorem ctxC_ok {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) {cst : List Nat} (hl : cst.length ≤ 34)
    (hk : ∀ i < cst.length, word s.mem base (2440 + 8 * i) = BitVec.ofNat 64 (cst.getD i 0)) : Ctx { par0 with cst } s :=
  ctxG_ok hs h10 (by omega) hk

theorem ctx0_ok {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) (hk : KOk base s.mem) : Ctx par0 s :=
  ctxC_ok hs h10 (cst := kwLit) (by decide) hk

theorem ctx_ok {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) (hk : KOk base s.mem) : Ctx par s :=
  (ctx0_ok hs h10 hk).zs (by decide) (by decide)

/-- The constants, as a number. -/
theorem kat_of {kb : Nat} {m : Mem} (h : wordsVal m base kb 34 = knum) : KAt base kb m := by
  intro i hi
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := kb) (n := 34) (by omega), h, BitVec.toNat_ofNat]
  have : ∀ i < 30, knum / 2 ^ (64 * i) % 2 ^ 64 = kwLit.getD i 0 % 2 ^ 64 := by decide +kernel
  exact this i hi

theorem vs_next {W : List (Nat × Nat)} {s t u : State} (h : Fr base W s t) (v : Vs par t u) (hW : (3328, 1952) ∈ W) : Fr base W s u :=
  h.next (rs := []) ⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩ (by decide) (W' := [(3680, 1600)]) (by have := v.mem; rw [h.scr.rdi] at this; exact this)
    fun w hw => ⟨_, hW, by simp at hw; subst hw; decide⟩

/-! ## The table's sums -/

/-- `rdx` at sum `i`. -/
theorem tptr_ok (s : State) {i : Nat} (hi : i < 16) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block tptr) s fun t => (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (5728 + 352 * i) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rdx] s t := by
  refine wpk _ ?_ rfl
  have e : (BitVec.ofNat 32 (TB + 352)).signExtend 64 = BitVec.ofNat 64 5728 := by decide
  have e2 : ((BitVec.ofNat 64 i) <<< 5) <<< 1 <<< 2 + ((BitVec.ofNat 64 i) <<< 5 + (BitVec.ofNat 64 i) <<< 5 <<< 1) = BitVec.ofNat 64 (352 * i) := by
    have : ∀ i < 16, ((BitVec.ofNat 64 i) <<< 5) <<< 1 <<< 2 + ((BitVec.ofNat 64 i) <<< 5 + (BitVec.ofNat 64 i) <<< 5 <<< 1) = BitVec.ofNat 64 (352 * i) := by decide
    exact this i hi
  unfold tptr
  xrun [e, hb]
  rw [e2, BitVec.add_comm (BitVec.ofNat 64 (352 * i)), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 5728]

theorem sl_ea {s t : State} {Z : Nat} (hs : Scr s base Z) (i : Nat) (ht : t.gpr = s.gpr) :
    t.ea (sl 11 SLOTS Impl.Fe48.X86_64.ST i) = base + BitVec.ofNat 64 (4384 + 32 * i) := by
  have e : sl 11 SLOTS Impl.Fe48.X86_64.ST i = sc (4384 + 32 * i) := by
    have : SLOTS + (352 * Impl.Fe48.X86_64.ST + 32 * i) = 4384 + 32 * i := by unfold SLOTS Impl.Fe48.X86_64.ST; omega
    rw [← this]; rfl
  rw [e, ea_sc, congrFun ht, hs.rdi]

/-- Slot `ST` to where `rdx` is. -/
theorem tput_ok {Z : Nat} {s : State} (hs : Scr s base Z) (hZ : 8192 ≤ Z) {o : Nat} (ho : o + 352 ≤ Z) (ho' : 4736 ≤ o)
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 o) :
    WP isa (.block tput) s fun t => Cp s t ∧ Unch base [(o, 352)] s.mem t.mem ∧
      ∀ i < 11, ∀ k < 4, word t.mem base (o + 32 * i + 8 * k) = word s.mem base (4384 + 32 * i + 8 * k) :=
  vc_ok (A := .ifma) hs (by omega) ho (by omega) (fun i => (sl 11 SLOTS Impl.Fe48.X86_64.ST i, at_ .rdx (32 * i))) (fun i hi t ht => ⟨sl_ea hs i ht, by
    rw [ea_at, congrFun ht, hd, Offset.add_add]⟩) 11 (Nat.le_refl _)

/-- And from there. -/
theorem tget_ok {Z : Nat} {s : State} (hs : Scr s base Z) (hZ : 8192 ≤ Z) {o : Nat} (ho : o + 352 ≤ Z) (ho' : 4736 ≤ o)
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 o) :
    WP isa (.block tget) s fun t => Cp s t ∧ Unch base [(4384, 352)] s.mem t.mem ∧
      ∀ i < 11, ∀ k < 4, word t.mem base (4384 + 32 * i + 8 * k) = word s.mem base (o + 32 * i + 8 * k) :=
  vc_ok (A := .ifma) hs ho (by omega) (by omega) (fun i => (at_ .rdx (32 * i), sl 11 SLOTS Impl.Fe48.X86_64.ST i)) (fun i hi t ht => ⟨by
    rw [ea_at, congrFun ht, hd, Offset.add_add], sl_ea hs i ht⟩) 11 (Nat.le_refl _)

/-- The sums `j < i`, as the slot was. -/
def Sums (base : Addr) (m : Mem) (t : Nat → CoZ p) (i : Nat) : Prop :=
  ∀ j < i, ∀ c < 4, MEnt 11 base m (5728 + 352 * j + 8 * c) 13 (sumX (t j) c)

theorem Sums.unch {m m' : Mem} {t : Nat → CoZ p} {i : Nat} (h : Sums base m t i) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, 5728 + 352 * i ≤ w.1 ∨ w.1 + w.2 ≤ 5728) (hi : i ≤ 15) : Sums base m' t i := fun j hj c hc =>
  (h j hj c hc).congr fun k hk => hU.word (fun w hw => by have := hW w hw; omega) (by omega)

/-- Elements in the registers of the products and in slots `SA` and `SB`, after a copy. -/
theorem holds_cp {s t : State} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hv : ∀ r < 22, ∀ k, (envOf t).v r k = (envOf s).v r k) (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 4384 ≤ w.1 ∨ w.1 + w.2 ≤ 3680)
    {K : List Ent} (hK : ∀ a ∈ K, (a.b ≤ 11 ∨ 147 ≤ a.b ∧ a.b ≤ 158) ∧ a.k < 4) {x : Nat → Fin p} (h : Holds 0 11 s K x) : Holds 0 11 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h3⟩ := hK _ ha
  rcases h1 with h1 | h1
  · have e (j : Nat) (hj : j < 11) : pl 0 t ((K.getD i .zero).b + j) (K.getD i .zero).k = pl 0 s ((K.getD i .zero).b + j) (K.getD i .zero).k := by
      rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega), hv _ (by omega)]
    have h' := h i hi
    exact ⟨fun j hj => by rw [e j hj]; exact h'.bd j hj, by
      rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))⟩
  · exact hd_unch hs ht hU ⟨by omega, by omega, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)

abbrev stK : List Ent := Fe48.X86_64.stK 11 136
abbrev sumK : List Ent := Fe48.X86_64.sumK 11 136
abbrev xyK : List Ent := Fe48.X86_64.xyK 136

def fstO : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨136, 0, [⟨0, 1, false⟩]⟩, ⟨136, 1, [⟨1, 1, false⟩]⟩, ⟨136, 2, [⟨2, 1, false⟩]⟩, ⟨136, 3, [⟨3, 1, false⟩]⟩]
theorem fst_chk : linChk par 11 xyK fstO getE = some () := by decide +kernel

/-- Slot `SE` in the registers. -/
theorem getE_ok {s : State} (hc : Ctx par s) {x y : Fin p} (hH : Holds 0 11 s xyK (xyX x y)) :
    WP isa (.block getE) s fun t => Vs par s t ∧ Holds 0 11 t (one4 ++ xyK) fun i => xyX x y (if i < 4 then i else i - 4) :=
  WP.mono (lin_ok (by decide) hc hH fst_chk) fun t ⟨⟨_, r⟩, h⟩ => ⟨r.vs hc.small, holds_le h (by decide) fun i hi => by
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact one_term _ _⟩

/-- The blocks, with their products in place. -/
def tdblC : Prog isa := seqC (carI ++ sqrI) (car2I ++ mulI) (tdblB 11 136 P521.base)
def taddC : Prog isa := seqC (carI ++ sqrI) (car2I ++ mulI) (taddB 11 136 P521.base)

/-- What the forward pass writes, for `n` sums. -/
def fW (n : Nat) : List (Nat × Nat) := [(3328, 1952), (5728, 352 * n)]

/-- After `i` sums. -/
structure FInv (n : Nat) (base : Addr) (x y : Fin p) (s₀ : State) (i : Nat) (t : State) : Prop where
  fr : Fr base (fW n) s₀ t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  ptr : t.gpr .r10 = base + BitVec.ofNat 64 2440
  st : Holds 0 11 t stK (stX (cz x y i))
  sums : Sums base t.mem (cz x y) i

theorem tfwd_ok {n Z : Nat} (h1 : 1 ≤ n) (hn : n ≤ 15) (hZ : 8192 ≤ Z) (hnZ : 5728 + 352 * n ≤ Z) {s : State} (hs : Scr s base 8192)
    (hz : Scr s base Z) (hk : KOk base s.mem) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) {x y : Fin p}
    (hH : Holds 0 11 s xyK (xyX x y)) : WP isa (tfwd n).inline s (FInv n base x y s n) := by
  have hc {t : State} (h : Fr base (fW n) s t) (h10 : t.gpr .r10 = base + BitVec.ofNat 64 2440) : Ctx par t :=
    ctx_ok h.scr h10 (hk.unch h.unch (by simp [fW] <;> omega))
  have e0 : (tfwd n).inline = .seq (.block getE) (.seq tdblC (.seq (.block [.alu32 .xor .rbx (.reg .rbx)])
    (.loop (.seq taddC (.block (tptr ++ (tput ++ [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 n))])))) .ne))) := rfl
  rw [e0]
  refine WP.seq (WP.mono (getE_ok (hc (Fr.refl hs) h10) hH) fun a ⟨va, ha⟩ => ?_)
  have Fa := vs_next (Fr.refl (W := fW n) hs) va (by simp [fW] <;> omega)
  refine WP.seq (WP.mono (pts.tdbl_ok (x := x) (y := y) (hc Fa (by rw [va.gpr]; exact h10)) ha) fun b ⟨vb, _, hb⟩ => ?_)
  have Fb := vs_next Fa vb (by simp [fW] <;> omega)
  refine WP.seq (WP.mono (vk rfl (xrbx_ok b)) fun c ⟨⟨⟨c0, cm⟩, kc⟩, cv⟩ => ?_)
  have Fc := Fb.regs kc (by decide) cm
  refine countLoop_ok (Inv := fun j t => FInv n base x y s (n - j) t) (n := n) (fun j t h1' hj I => ?_) (fun t h => by rw [Nat.sub_zero] at h; exact h) h1
    ⟨Fc, by rw [Nat.sub_self]; exact c0, by rw [kc.gpr _ (by decide), vb.gpr, va.gpr]; exact h10, by rw [Nat.sub_self]; exact holds_vk cv cm (kc.gpr _ (by decide)) hb,
      fun j hj => absurd hj (by omega)⟩
  rw [show n - (j - 1) = n - j + 1 by omega]
  generalize hi : n - j = i at I
  have hin : i < n := by omega
  have ez : (decide (j - 1 = 0)) = decide (n - (i + 1) = 0) := decide_eq_decide.2 (by omega)
  rw [ez]
  clear ez hi hj h1'
  refine WP.seq (WP.mono (pts.tadd_ok (hc I.fr I.ptr) I.st) fun d ⟨vd, _, hst, hsum⟩ => ?_)
  have Fd := vs_next I.fr vd (by simp [fW] <;> omega)
  rw [WP.block_append_iff]
  refine WP.mono (vk rfl (tptr_ok d (i := i) (by omega) (by rw [vd.gpr]; exact I.rbx))) fun e ⟨⟨⟨e1, em⟩, ke⟩, ev⟩ => ?_
  have Fe := Fd.regs ke (by decide) em
  rw [Fd.scr.rdi] at e1
  rw [WP.block_append_iff]
  refine WP.mono (tput_ok (Fe.scz hz) hZ (o := 5728 + 352 * i) (by omega) (by omega) e1) fun f ⟨cf, Uf, ef⟩ => ?_
  have Ff := Fe.next cf.keep (by simp) Uf (by simp [fW] <;> omega)
  refine WP.mono (vk rfl (cnt_ok f hin hn (by rw [cf.keep.gpr _ (by simp), ke.gpr _ (by decide), vd.gpr]; exact I.rbx))) fun t ⟨⟨⟨⟨t1, tz⟩, tm⟩, kt⟩, tv⟩ => ?_
  have Ft := Ff.regs kt (by decide) tm
  have hv' : ∀ r < 22, ∀ k, (envOf t).v r k = (envOf d).v r k := fun r hr k => by rw [tv, cf.v r hr, ev]
  have Udt : Unch base [(5728 + 352 * i, 352)] d.mem t.mem := by rw [tm, ← em]; exact Uf
  have Uid := vd.mem
  rw [I.fr.scr.rdi] at Uid
  refine ⟨⟨Ft, t1, by rw [kt.gpr _ (by decide), cf.keep.gpr _ (by simp), ke.gpr _ (by decide), vd.gpr]; exact I.ptr,
    holds_cp Fd.scr.rdi Ft.scr.rdi hv' Udt (by simp; omega) (by decide) hst, fun j hj c hc => ?_⟩, tz⟩
  by_cases hji : j = i
  · subst hji
    have h := (ment_hd Fd.scr.rdi (b := 169) (k := c) (u := 13) (by decide)).1 (show Hd 0 11 d ⟨169, c, 13⟩ (sumX (cz x y j) c) by
      have := hsum c hc
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact this)
    refine h.congr fun k hk => ?_
    rw [tm]
    have := ef k hk c hc
    rw [em] at this
    rw [show 5728 + 352 * j + 8 * c + 32 * k = 5728 + 352 * j + 32 * k + 8 * c by omega, this]
    exact congrArg _ (by omega)
  · refine (I.sums j (by omega) c hc).congr fun k hk => ?_
    rw [Udt.word (by simp; omega) (by omega)]
    exact Unch.word Uid (by intro w hw; have : w = (3680, 1600) := List.mem_singleton.1 hw; subst this; dsimp only; omega) (by omega)

/-! ## Affine coordinates -/

abbrev Cv : Curve := Spec.P521.curve

def entO : List Out := [⟨169, 0, [⟨0, 1, false⟩]⟩, ⟨169, 1, [⟨1, 1, false⟩]⟩, ⟨169, 2, []⟩, ⟨169, 3, []⟩]
theorem ent_chk : linChk par 11 one4 entO Impl.Fe48.X86_64.P521.ent = some () := by decide +kernel

/-- An entry's lanes. -/
def eX (x y : Fin p) (i : Nat) : Fin p :=
  match i with
  | 0 => x
  | 1 => y
  | _ => 0

/-- Entry `i` is `[2 i + 1]P`. -/
def EntA (base : Addr) (P : Point Cv) (m : Mem) (i : Nat) : Prop :=
  ∃ x y : Fin p, InvJ Cv x y 1 (mul (2 * i + 1) P) ∧ ∀ c < 4, MEnt 11 base m (5376 + 352 * i + 8 * c) 1 (eX x y c)

theorem EntA.unch {P : Point Cv} {m m' : Mem} {i : Nat} (h : EntA base P m i) {W : List (Nat × Nat)} (hU : Unch base W m m') (hi : i < 16)
    (hW : ∀ w ∈ W, 5376 + 352 * i + 352 ≤ w.1 ∨ w.1 + w.2 ≤ 5376 + 352 * i) : EntA base P m' i := by
  obtain ⟨x, y, hj, he⟩ := h
  exact ⟨x, y, hj, fun c hc => (he c hc).congr fun k hk => hU.word (fun w hw => by have := hW w hw; omega) (by omega)⟩

/-- The registers' `x` and `y`, into slot `ST`. -/
theorem ent_ok {s : State} (hc : Ctx par s) (hdi : s.gpr .rdi = base) {r : Nat → Fin p} (hH : Holds 0 11 s one4 r) :
    WP isa (.block Impl.Fe48.X86_64.P521.ent) s fun t => Vs par s t ∧ ∀ c < 4, MEnt 11 base t.mem (4384 + 8 * c) 1 (eX (r 0) (r 1) c) := by
  refine WP.mono (lin_ok (by decide) hc hH ent_chk) fun t ⟨⟨_, rt⟩, h⟩ => ?_
  have v := rt.vs hc.small
  have hd : t.gpr .rdi = base := by rw [v.gpr]; exact hdi
  have h' : Holds 0 11 t [⟨169, 0, 1⟩, ⟨169, 1, 1⟩, ⟨169, 2, 1⟩, ⟨169, 3, 1⟩] (eX (r 0) (r 1)) := holds_le h (by decide) fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact one_term _ _
    · exact one_term _ _
    · rfl
    · rfl
  refine ⟨v, fun c hc => ?_⟩
  have := h' c hc
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact (ment_hd hd (by decide)).1 this

def taffC : Prog isa := seqC (carI ++ sqrI) (car2I ++ mulI) (taffB 11 136 P521.base)

/-- Before the sums `j - 1`, …: the inverse of the `Z` of the last of them, and the entries of the others. -/
structure BInv (n : Nat) (base : Addr) (P : Point Cv) (x y : Fin p) (s₀ : State) (j : Nat) (t : State) : Prop where
  fr : Fr base (fW n) s₀ t
  rbx : t.gpr .rbx = BitVec.ofNat 64 j
  ptr : t.gpr .r10 = base + BitVec.ofNat 64 2440
  w : ∃ w : Fin p, Hd 0 11 t ⟨136, 0, 1⟩ w ∧ w * (cz x y j).Z = 1
  sums : Sums base t.mem (cz x y) j
  ent : ∀ m, j + 1 ≤ m → m < n + 1 → EntA base P t.mem m

theorem tback_ok {n Z : Nat} (h1 : 1 ≤ n) (hn : n ≤ 15) (hZ : 8192 ≤ Z) (hnZ : 5728 + 352 * n ≤ Z) {s : State} (hs : Scr s base 8192) (hzs : Scr s base Z)
    (hk : KOk base s.mem) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) (hC : Law Cv) {P : Point Cv} {x y : Fin p}
    (hz : ∀ k ≤ 15, CzOk P k (cz x y k)) (hwz : ∃ w : Fin p, Hd 0 11 s ⟨136, 0, 1⟩ w ∧ w * (cz x y n).Z = 1) (hS : Sums base s.mem (cz x y) n) :
    WP isa (tback n).inline s fun t => Fr base (fW n) s t ∧ KOk base t.mem ∧ ∀ m, 1 ≤ m → m < n + 1 → EntA base P t.mem m := by
  have hk' {t : State} (h : Fr base (fW n) s t) : KOk base t.mem := hk.unch h.unch (by simp [fW] <;> omega)
  have e0 : (tback n).inline = .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))]) (.loop (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ (tptr ++ tget))) (.seq taffC
    (.block (Impl.Fe48.X86_64.P521.ent ++ (tput ++ [.alu .test .rbx (.reg .rbx)]))))) .ne) := rfl
  rw [e0]
  refine WP.seq (WP.mono (mov32Rbx_ok s (j := n) (by omega)) fun a ⟨a1, ka⟩ => ?_)
  have Fa := (Fr.refl (W := fW n) hs).regs (Keeps.regs ka) (by decide) ka.2.1
  have wa : ∃ w : Fin p, Hd 0 11 a ⟨136, 0, 1⟩ w ∧ w * (cz x y n).Z = 1 := by
    obtain ⟨w, hw, e⟩ := hwz
    exact ⟨w, (ment_hd Fa.scr.rdi (by decide)).2 (by rw [ka.2.1]; exact (ment_hd hs.rdi (by decide)).1 hw), e⟩
  refine countLoop_ok (Inv := BInv n base P x y s) (n := n) (fun j t h1' hj I => ?_) (fun t I => ⟨I.fr, hk' I.fr, fun m h2 hm => I.ent m h2 hm⟩) h1
    ⟨Fa, a1, by rw [ka.1 _ (by decide)]; exact h10, wa, fun j hj c hc => by rw [ka.2.1]; exact hS j hj c hc, fun m h2 hm => absurd hm (by omega)⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨w, hw, ew⟩ := I.w
  -- the sum into its slot
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (drbx_ok t (j := i + 1) (by omega) I.rbx) fun b ⟨⟨b1, bm⟩, kb⟩ => ?_
  rw [Nat.add_sub_cancel] at b1
  have Fb := I.fr.regs kb (by decide) bm
  rw [WP.block_append_iff]
  refine WP.mono (tptr_ok b (i := i) (by omega) b1) fun d ⟨⟨d1, dm⟩, kd⟩ => ?_
  have Fd := Fb.regs kd (by decide) dm
  rw [Fb.scr.rdi] at d1
  have tm : d.mem = t.mem := by rw [dm, bm]
  refine WP.mono (tget_ok (Fd.scz hzs) hZ (o := 5728 + 352 * i) (by omega) (by omega) d1) fun e ⟨ce, Ue, ee⟩ => ?_
  have Fe := Fd.next ce.keep (by simp) Ue (by simp [fW] <;> omega)
  rw [tm] at Ue ee
  have hSe : Holds 0 11 e sumK (sumX (cz x y i)) := fun c hc => by
    have hc : c < 4 := hc
    have h := (ment_hd Fe.scr.rdi (b := 169) (k := c) (u := 13) (by decide)).2 ((I.sums i (Nat.lt_succ_self i) c hc).congr fun k hk => by
      have := ee k hk c hc
      rw [show 5728 + 352 * i + 8 * c + 32 * k = 5728 + 352 * i + 32 * k + 8 * c by omega, ← this]
      exact congrArg _ (by omega))
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact h
  have hwe : Hd 0 11 e ⟨136, 0, 1⟩ w := hd_unch I.fr.scr.rdi Fe.scr.rdi Ue (by decide) (by simp; omega) hw
  -- its coordinates
  apply WP.seq
  have e10 : e.gpr .r10 = base + BitVec.ofNat 64 2440 := by rw [ce.keep.gpr _ (by simp), kd.gpr _ (by decide), kb.gpr _ (by decide)]; exact I.ptr
  refine WP.mono (pts.aff_ok (ctx0_ok Fe.scr e10 (hk' Fe)) hwe hSe) fun f ⟨vf, _, wf, r, hr, r0, r1⟩ => ?_
  have Uf : Unch base [(3328, 1952)] e.mem f.mem := by have := vf.mem; rw [Fe.scr.rdi] at this; exact this
  have Ff := Fe.next (rs := []) ⟨fun r _ => by rw [vf.gpr], vf.rd, vf.wr⟩ (by decide) Uf (by simp [fW] <;> omega)
  have f10 : f.gpr .r10 = base + BitVec.ofNat 64 2440 := by rw [vf.gpr]; exact e10
  rw [WP.block_append_iff]
  refine WP.mono (ent_ok (ctx_ok Ff.scr f10 (hk' Ff)) Ff.scr.rdi hr) fun g ⟨vg, hg⟩ => ?_
  have Fg := vs_next Ff vg (by simp [fW])
  have Ug : Unch base [(3680, 1600)] f.mem g.mem := by have := vg.mem; rw [Ff.scr.rdi] at this; exact this
  rw [WP.block_append_iff]
  refine WP.mono (tput_ok (Fg.scz hzs) hZ (o := 5728 + 352 * i) (by omega) (by omega) (by rw [vg.gpr, vf.gpr, ce.keep.gpr _ (by simp)]; exact d1)) fun h ⟨ch, Uh, eh⟩ => ?_
  have Fh := Fg.next ch.keep (by simp) Uh (by simp [fW] <;> omega)
  have hb : h.gpr .rbx = BitVec.ofNat 64 i := by rw [ch.keep.gpr _ (by simp), vg.gpr, vf.gpr, ce.keep.gpr _ (by simp), kd.gpr _ (by decide)]; exact b1
  refine WP.mono (testRbx_ok h (j := i) (by omega) hb) fun v ⟨vz, kv⟩ => ?_
  have Fv := Fh.regs (Keeps.regs kv) (by simp) kv.2.1
  have Ufv : Unch base [(3680, 1600), (5728 + 352 * i, 352)] f.mem v.mem := by rw [kv.2.1]; exact Ug.trans Uh
  have Utv : Unch base [(3328, 1952), (5728 + 352 * i, 352)] t.mem v.mem := ((Ue.trans Uf).trans Ufv).cover (by simp)
  refine ⟨⟨Fv, by rw [kv.1 _ (by simp)]; exact hb, by rw [kv.1 _ (by simp), ch.keep.gpr _ (by simp), vg.gpr]; exact f10,
    ⟨w * (cz x y i).u, hd_unch Ff.scr.rdi Fv.scr.rdi Ufv (by decide) (fun w hw j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega) wf, ?_⟩,
    Sums.unch (fun j hj => I.sums j (by omega)) Utv (by simp) (by omega), fun m h2 hm => ?_⟩, vz⟩
  · have e : (cz x y (i + 1)).Z = (cz x y i).Z * (cz x y i).u := rfl
    rw [e] at ew
    rw [← ew]; grind -lia
  · by_cases hmi : m = i + 1
    · subst hmi
      refine ⟨r 0, r 1, ?_, fun c hc => (hg c hc).congr fun k hk => ?_⟩
      · rw [r0, r1]
        exact aff_pt hC (hz (i + 1) (by omega)).odd ew
      · rw [kv.2.1]
        have := eh k hk c hc
        rw [show 5376 + 352 * (i + 1) + 8 * c + 32 * k = 5728 + 352 * i + 32 * k + 8 * c by omega, this]
        rw [Nat.add_right_comm]
    · exact (I.ent m (by omega) hm).unch Utv (by omega) (by simp; omega)

/-! ## The table -/

/-- What the caller's inversion writes. -/
def invW : List (Nat × Nat) := [(1288, 144), (2152, 144), (3328, 2400)]

/-- The inverse of `RZ` into `ACC`. -/
def InvOk (M : Impl.Mont.Mod) (inv : Prog isa) (base : Addr) : Prop :=
  ∀ s, Scr s base 8192 → ModOkW M 8192 p s.mem base → wordsVal s.mem base 1216 9 < p → wordsVal s.mem base 424 9 = 2 ^ (64 * 9) % p →
    WP isa inv.inline s fun t => KeepRegs (invClob 9) s t ∧ Unch base invW s.mem t.mem ∧ wordsVal t.mem base 2152 9 < p ∧
      tm base t.mem 2152 = tm base s.mem 1216 ^ (p - 2)

theorem p_lt : p < 2 ^ 521 := by decide +kernel
theorem one_lt_p : 1 < p := by decide +kernel

/-- The four lanes, for any modulus, so that its numerals are not evaluated. -/
theorem xy_holds {m : Nat} [NeZero m] {t : State} {X Y : Fin m} (h0 : Hd 0 11 t ⟨136, 0, 1⟩ X) (h1 : Hd 0 11 t ⟨136, 1, 1⟩ Y) (h2 : Hd 0 11 t ⟨136, 2, 1⟩ (0 : Fin m))
    (h3 : Hd 0 11 t ⟨136, 3, 1⟩ (1 : Fin m)) : Holds 0 11 t (Fe48.X86_64.xyK 136) (xyX X Y) := lt4 h0 h1 h2 h3

def ptOps : List FOp := [.mul 1704 2800 1920, .mul 1776 3160 1920]
theorem ptOps_run {F : Type} [Lean.Grind.CommRing F] (E : Nat → F) : runOps ptOps E 1704 = E 2800 * E 1920 ∧ runOps ptOps E 1776 = E 3160 * E 1920 := ⟨rfl, rfl⟩

/-- What `point` writes. -/
def pW : List (Nat × Nat) := [(1704, 144), (3328, 1952)]

/-- The point at `PX` and `PY` into the entry's slot, as `(x, y, 0, 1)`. -/
theorem point_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hx : wordsVal s.mem base 2800 9 < p)
    (hy : wordsVal s.mem base 3160 9 < p) (h3 : wordsVal s.mem base 1848 9 = 0) (h4 : wordsVal s.mem base 1920 9 = 1) :
    WP isa (point M).inline s fun t => Fr base pW s t ∧ ModOkW M 8192 p t.mem base ∧ t.gpr .r10 = base + BitVec.ofNat 64 2440 ∧ wordsVal t.mem base 1776 9 < p ∧
      Holds 0 11 t xyK (xyX (tm base s.mem 2800) (tm base s.mem 3160)) := by
  have e0 : (point M).inline = .seq (fprogB M ptOps).inline Impl.Fe48.X86_64.P521.toV.inline := by
    simp only [point, Code.inline]; rfl
  rw [e0]
  refine WP.seq (WP.mono (fp_ok h hs hM _ [2800, 3160, 1920] (by decide) (by decide) (by decide) ?_) fun a ⟨Fa, _, Ma, ha⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hx, hy, by rw [h4]; exact one_lt_p⟩
  have V1 := ha 1704 (by decide); have V2 := ha 1776 (by decide)
  have u1 : tm base s.mem 1920 = toM p (2 ^ (64 * 9)) 1 := by unfold tm; rw [h4]
  have v1 : tm base a.mem 1704 = tm base s.mem 2800 * toM p (2 ^ (64 * 9)) 1 := by rw [V1.2, (ptOps_run _).1, u1]
  have v2 : tm base a.mem 1776 = tm base s.mem 3160 * toM p (2 ^ (64 * 9)) 1 := by rw [V2.2, (ptOps_run _).2, u1]
  have w1 := toM_out unitR v1
  have w2 := toM_out unitR v2
  have a3 : wordsVal a.mem base 1848 9 = 0 := (Fa.val (d := 1848) (k := 9) (by decide) (by decide)).trans h3
  have a4 : wordsVal a.mem base 1920 9 = 1 := (Fa.val (d := 1920) (k := 9) (by decide) (by decide)).trans h4
  refine WP.mono (toV_ok Fa.scr (lt4 (Nat.lt_trans V1.1 p_lt) (Nat.lt_trans V2.1 p_lt) (by rw [a3]; decide) (by rw [a4]; decide))) fun t ⟨Ft, _, t10, ht⟩ => ?_
  have F : Fr base pW s t := ((Fr.refl hs).fr Fa (by decide)).fr Ft (by decide)
  refine ⟨F, hM.unch F.unch (by rw [h.n, h.mo]; decide) hs.nowrap, t10, by rw [Ft.val (d := 1776) (k := 9) (by decide) (by decide)]; exact V2.1, ?_⟩
  have h0 := ht 0 (by decide); have h1 := ht 1 (by decide); have h2 := ht 2 (by decide); have h3' := ht 3 (by decide)
  rw [show 1704 + 72 * 0 = 1704 from rfl, w1] at h0
  rw [show 1704 + 72 * 1 = 1776 from rfl, w2] at h1
  rw [show 1704 + 72 * 2 = 1848 from rfl, a3, show Fin.ofNat p 0 = 0 from rfl] at h2
  rw [show 1704 + 72 * 3 = 1920 from rfl, a4, show Fin.ofNat p 1 = 1 from rfl] at h3'
  exact xy_holds h0 h1 h2 h3'

theorem xyX_zero {m : Nat} [NeZero m] (x y : Fin m) : xyX x y 0 = x := rfl
theorem xyX_one {m : Nat} [NeZero m] (x y : Fin m) : xyX x y 1 = y := rfl
theorem xyX_two {m : Nat} [NeZero m] (x y : Fin m) : xyX x y 2 = 0 := rfl
theorem xyX_three {m : Nat} [NeZero m] (x y : Fin m) : xyX x y 3 = 1 := rfl
theorem ofNat_zeroG {m : Nat} [NeZero m] : Fin.ofNat m 0 = 0 := rfl
theorem ofNat_oneG {m : Nat} [NeZero m] : Fin.ofNat m 1 = 1 := rfl

/-- `point_ok`'s limbs exactly: in each lane `l`, those of a number below `2^521` whose element is `xyX x y l`. -/
theorem point_okL {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hx : wordsVal s.mem base 2800 9 < p)
    (hy : wordsVal s.mem base 3160 9 < p) (h3 : wordsVal s.mem base 1848 9 = 0) (h4 : wordsVal s.mem base 1920 9 = 1) :
    WP isa (point M).inline s fun t => Fr base pW s t ∧ ModOkW M 8192 p t.mem base ∧ t.gpr .r10 = base + BitVec.ofNat 64 2440 ∧ wordsVal t.mem base 1776 9 < p ∧
      ∀ l < 4, ∃ N, N < 2 ^ 521 ∧ Fin.ofNat p N = xyX (tm base s.mem 2800) (tm base s.mem 3160) l ∧
        ∀ j < 11, pl 0 t (136 + j) l = (lim N j : Int) := by
  have e0 : (point M).inline = .seq (fprogB M ptOps).inline Impl.Fe48.X86_64.P521.toV.inline := by
    simp only [point, Code.inline]; rfl
  rw [e0]
  refine WP.seq (WP.mono (fp_ok h hs hM _ [2800, 3160, 1920] (by decide) (by decide) (by decide) ?_) fun a ⟨Fa, _, Ma, ha⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hx, hy, by rw [h4]; exact one_lt_p⟩
  have V1 := ha 1704 (by decide); have V2 := ha 1776 (by decide)
  have u1 : tm base s.mem 1920 = toM p (2 ^ (64 * 9)) 1 := by unfold tm; rw [h4]
  have v1 : tm base a.mem 1704 = tm base s.mem 2800 * toM p (2 ^ (64 * 9)) 1 := by rw [V1.2, (ptOps_run _).1, u1]
  have v2 : tm base a.mem 1776 = tm base s.mem 3160 * toM p (2 ^ (64 * 9)) 1 := by rw [V2.2, (ptOps_run _).2, u1]
  have w1 := toM_out unitR v1
  have w2 := toM_out unitR v2
  have a3 : wordsVal a.mem base 1848 9 = 0 := (Fa.val (d := 1848) (k := 9) (by decide) (by decide)).trans h3
  have a4 : wordsVal a.mem base 1920 9 = 1 := (Fa.val (d := 1920) (k := 9) (by decide) (by decide)).trans h4
  have hb : ∀ l < 4, wordsVal a.mem base (1704 + 72 * l) 9 < 2 ^ 521 := lt4 (Nat.lt_trans V1.1 p_lt) (Nat.lt_trans V2.1 p_lt) (by rw [a3]; decide) (by rw [a4]; decide)
  refine WP.mono (toV_okL Fa.scr) fun t ⟨Ft, _, t10, ht⟩ => ?_
  have F : Fr base pW s t := ((Fr.refl hs).fr Fa (by decide)).fr Ft (by decide)
  refine ⟨F, hM.unch F.unch (by rw [h.n, h.mo]; decide) hs.nowrap, t10, by rw [Ft.val (d := 1776) (k := 9) (by decide) (by decide)]; exact V2.1,
    fun l hl => ⟨wordsVal a.mem base (1704 + 72 * l) 9, hb l hl, ?_, ht l hl⟩⟩
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  · rw [show 1704 + 72 * 0 = 1704 from rfl, w1, xyX_zero]
  · rw [show 1704 + 72 * 1 = 1776 from rfl, w2, xyX_one]
  · rw [show 1704 + 72 * 2 = 1848 from rfl, a3, xyX_two, ofNat_zeroG]
  · rw [show 1704 + 72 * 3 = 1920 from rfl, a4, xyX_three, ofNat_oneG]

theorem tz_chk : linChk par 11 (stK.drop 8) tzO (tz 11 SLOTS) = some () := by decide +kernel

theorem fin_inv {C : Curve} (hC : Law C) {z w : Fe C} (h2 : (2 : Fe C) ≠ 0) (hz : z ≠ 0) (hw : w = (2 * z) ^ (C.p - 2)) : (w + w) * z = 1 := by
  have hf := hC.fermat (hC.mul_ne_zero h2 hz)
  rw [← hw] at hf
  grind

theorem stZ {m : Nat} [NeZero m] (z : CoZ m) (l : Nat) (hl : l < 4) : outX (fun i => stX z (i + 8)) tzO l = z.Z := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> exact one_term (fun i => stX z (i + 8)) 3

def ivOps : List FOp := [.mul 1704 2152 1920, .add 1704 1704 1704]
theorem ivOps_run {F : Type} [Lean.Grind.CommRing F] (E : Nat → F) : runOps ivOps E 1704 = E 2152 * E 1920 + E 2152 * E 1920 := rfl

/-- What the inversion's part writes. -/
def zW : List (Nat × Nat) := [(1072, 360), (1704, 72), (1992, 144), (2152, 144), (3328, 1952), (3328, 2400)]

/-- The inverse of the last sum's `Z`, into the entry's slot. -/
theorem tinv_ok {M : Impl.Mont.Mod} (h : MP M) {inv : Prog isa} (hI : InvOk M inv base) (hC : Law Cv) (h2 : (2 : Fe Cv) ≠ 0) {s : State} (hs : Scr s base 8192)
    (hM : ModOkW M 8192 p s.mem base) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) (hk : KOk base s.mem) {z : CoZ p} (hH : Holds 0 11 s stK (stX z))
    (hZ : z.Z ≠ 0) (hone : wordsVal s.mem base 424 9 = 2 ^ (64 * 9) % p) (hS2 : wordsVal s.mem base 1776 9 < p) (h3 : wordsVal s.mem base 1848 9 = 0)
    (h4 : wordsVal s.mem base 1920 9 = 1) {rest : Prog isa} {Q : State → Prop}
    (hr : ∀ t, Fr base zW s t → ModOkW M 8192 p t.mem base → t.gpr .r10 = base + BitVec.ofNat 64 2440 → (∃ w : Fin p, Hd 0 11 t ⟨136, 0, 1⟩ w ∧ w * z.Z = 1) →
      WP isa rest t Q) :
    WP isa (.seq (.block (tz 11 SLOTS)) <| .seq (toW M).inline <| .seq inv.inline <| .seq (fprogB M ivOps).inline <| .seq Impl.Fe48.X86_64.P521.toV.inline rest) s Q := by
  have hH' : Holds 0 11 s (stK.drop 8) fun i => stX z (i + 8) := fun i hi => hH (i + 8) (by revert hi; simp [stK]; omega)
  refine WP.seq (WP.mono (lin_ok (by decide) (ctx_ok hs h10 hk) hH' tz_chk) fun a ⟨⟨_, ra⟩, ha⟩ => ?_)
  have va := ra.vs (ctx_ok hs h10 hk).small
  have Fa := vs_next (Fr.refl (W := zW) hs) va (by decide)
  have hm {t : State} (F : Fr base zW s t) : ModOkW M 8192 p t.mem base := hM.unch F.unch (by rw [h.n, h.mo]; decide) hs.nowrap
  refine WP.seq (WP.mono (toW_ok h Fa.scr (hm Fa) (ctx_ok Fa.scr (by rw [va.gpr]; exact h10) (hk.unch Fa.unch (by decide))) (by decide) ha) fun b ⟨Fb, Mb, lb, _, _, zb⟩ => ?_)
  rw [stZ z 2 (by decide)] at zb
  have Gb := Fa.fr Fb (by decide)
  refine WP.seq (WP.mono (hI b Gb.scr Mb (lb 1216 (by decide)) ((Gb.val (d := 424) (k := 9) (by decide) (by decide)).trans hone)) fun c ⟨kc, Uc, lc, vc⟩ => ?_)
  have Gc := Gb.next kc (by decide) Uc (by decide)
  rw [zb] at vc
  have c4 : wordsVal c.mem base 1920 9 = 1 := (Gc.val (d := 1920) (k := 9) (by decide) (by decide)).trans h4
  refine WP.seq (WP.mono (fp_ok h Gc.scr (hm Gc) ivOps [2152, 1920] (by decide) (by decide) (by decide) ?_) fun d ⟨Fd, _, Md, hd⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨lc, by rw [c4]; exact one_lt_p⟩
  have Gd := Gc.fr Fd (by decide)
  have V := hd 1704 (by decide)
  have u1 : tm base c.mem 1920 = toM p (2 ^ (64 * 9)) 1 := by unfold tm; rw [c4]
  have v1 : tm base d.mem 1704 = (tm base c.mem 2152 + tm base c.mem 2152) * toM p (2 ^ (64 * 9)) 1 := by
    rw [V.2, ivOps_run, u1]; exact (Lean.Grind.Semiring.right_distrib _ _ _).symm
  have w1 := toM_out unitR v1
  have e := fun o (ho : o = 1776 ∨ o = 1848 ∨ o = 1920) => Gd.val (d := o) (k := 9) (by rcases ho with rfl | rfl | rfl <;> decide) (by omega)
  refine WP.seq (WP.mono (toV_ok Gd.scr (lt4 (Nat.lt_trans V.1 p_lt) (Nat.lt_trans (by rw [e 1776 (by decide)]; exact hS2) p_lt)
    (by rw [e 1848 (by decide), h3]; decide) (by rw [e 1920 (by decide), h4]; decide))) fun t ⟨Ft, _, t10, ht⟩ => ?_)
  have Gt := Gd.fr Ft (by decide)
  refine hr t Gt (hm Gt) t10 ⟨_, ht 0 (by decide), ?_⟩
  rw [show 1704 + 72 * 0 = 1704 from rfl, w1]
  exact fin_inv hC h2 hZ vc

theorem split01 {R a b : Nat} (ha : a < R) (_ : b < R) (h : R = a + R * b) : a = 0 ∧ b = 1 := by
  have hb : b = 1 := by
    rcases Nat.lt_trichotomy b 1 with h1 | h1 | h1
    · have : b = 0 := by omega
      subst this; omega
    · exact h1
    · have : R * 2 ≤ R * b := Nat.mul_le_mul_left R h1
      omega
  subst hb
  omega

/-- What the table's code writes. -/
def tabW (n : Nat) : List (Nat × Nat) := [(1072, 1064), (2152, 144), (2440, 272), (3328, 2400 + 352 * n)]

/-- Facts about the areas code writes, some of whose lengths depend on the table's. -/
local macro "tw" : tactic => `(tactic| first | decide | (simp [tabW, fW, pW, zW, invW] <;> omega))

/-- The zeros about the mask. -/
def KZ (base : Addr) (m : Mem) : Prop := ∀ i ∈ [30, 32, 33], word m base (2440 + 8 * i) = 0

theorem KZ.unch {m m' : Mem} (h : KZ base m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, 2712 ≤ w.1 ∨ w.1 + w.2 ≤ 2680 ∨ w = (2688, 8)) : KZ base m' := fun i hi => by
  have h' := h i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rw [hU.word (fun w hw => by
    rcases hW w hw with h | h | rfl
    · omega
    · omega
    · dsimp only; omega) (by omega), h']

theorem kz_of {m : Mem} (h : wordsVal m base 2440 34 = knum) : KZ base m := by
  intro i hi
  have h34 : i < 34 := by revert hi i; decide
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := 2440) (n := 34) (by omega), h]
  have : ∀ i ∈ [30, 32, 33], knum / 2 ^ (64 * i) % 2 ^ 64 = 0 := by decide +kernel
  exact this i hi

/-- What the table's code leaves: the numbers 0 and 1, the constants and the modulus. -/
structure Cs (M : Impl.Mont.Mod) (base : Addr) (t : State) : Prop where
  mod : ModOkW M 8192 p t.mem base
  z : wordsVal t.mem base 1848 9 = 0
  o : wordsVal t.mem base 1920 9 = 1
  k : KOk base t.mem
  kz : KZ base t.mem

theorem vtab_ok {n Z : Nat} (h1 : 1 ≤ n) (hn : n ≤ 15) (hZ : 8192 ≤ Z) (hnZ : 5728 + 352 * n ≤ Z) {M : Impl.Mont.Mod} (h : MP M) {inv : Prog isa} (hI : InvOk M inv base) (hC : Law Cv) (hO : PrimeOrder Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0)
    {P : Point Cv} (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {s : State} (hs : Scr s base 8192) (hzs : Scr s base Z)
    (hM : ModOkW M 8192 p s.mem base) (hx : wordsVal s.mem base 2800 9 < p) (hy : wordsVal s.mem base 3160 9 < p)
    (hj : InvJ Cv (tm base s.mem 2800) (tm base s.mem 3160) 1 P) (hone : wordsVal s.mem base 424 9 = 2 ^ (64 * 9) % p) :
    WP isa (vtab M inv n).inline s fun t => Fr base (tabW n) s t ∧ Cs M base t ∧ ∀ m, 1 ≤ m → m < n + 1 → EntA base P t.mem m := by
  have e0 : (vtab M inv n).inline = .seq (.block (setConst 18 1848 (2 ^ 576) ++ setConst 34 2440 knum)) (.seq (point M).inline (.seq (tfwd n).inline (.seq (.block (tz 11 SLOTS)) <|
      .seq (toW M).inline <| .seq inv.inline <| .seq (fprogB M ivOps).inline <| .seq Impl.Fe48.X86_64.P521.toV.inline (tback n).inline))) := by
    simp only [vtab, Code.inline]; rfl
  have hm {t : State} (F : Fr base (tabW n) s t) : ModOkW M 8192 p t.mem base := hM.unch F.unch (by rw [h.n, h.mo]; tw) hs.nowrap
  rw [e0]
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs (n := 18) (o := 1848) (x := 2 ^ 576) (by tw) (by decide +kernel)) fun a ⟨a1, ka, Oa⟩ => ?_
  have Fa := (Fr.refl (W := tabW n) hs).next ka (by tw) Oa.unch (by tw)
  refine WP.mono (setConst_ok Fa.scr (n := 34) (o := 2440) (x := knum) (by tw) (by decide +kernel)) fun b ⟨b1, kb, Ob⟩ => ?_
  have Fb := Fa.next kb (by tw) Ob.unch (by tw)
  have sp := wordsVal_split a.mem base 1848 9 9
  have l1 := wordsVal_lt a.mem base 1848 9
  have l2 := wordsVal_lt a.mem base (1848 + 8 * 9) 9
  rw [show 9 + 9 = 18 from rfl, a1, show 576 = 64 * 9 from rfl] at sp
  have b3 : wordsVal b.mem base 1848 9 = 0 := by
    rw [Ob.unch.wordsVal (by tw) (by tw)]; exact (split01 l1 l2 sp).1
  have b4 : wordsVal b.mem base 1920 9 = 1 := by
    rw [Ob.unch.wordsVal (by tw) (by tw)]; exact (split01 l1 l2 sp).2
  have kkb := kat_of b1
  have eb (o : Nat) (ho : o = 2800 ∨ o = 3160 ∨ o = 424) : wordsVal b.mem base o 9 = wordsVal s.mem base o 9 :=
    Fb.val (d := o) (k := 9) (by rcases ho with rfl | rfl | rfl <;> tw) (by omega)
  have ex : tm base b.mem 2800 = tm base s.mem 2800 := by unfold tm; rw [eb _ (by tw)]
  have ey : tm base b.mem 3160 = tm base s.mem 3160 := by unfold tm; rw [eb _ (by tw)]
  refine WP.seq (WP.mono (point_ok h Fb.scr (hm Fb) (by rw [eb _ (by tw)]; exact hx) (by rw [eb _ (by tw)]; exact hy) b3 b4) fun c ⟨Fc, Mc, c10, c2, hc⟩ => ?_)
  rw [ex, ey] at hc
  have kkc := kkb.unch Fc.unch (by tw)
  have cc (o : Nat) (ho : o = 1848 ∨ o = 1920 ∨ o = 424) : wordsVal c.mem base o 9 = wordsVal b.mem base o 9 :=
    Fc.val (d := o) (k := 9) (by rcases ho with rfl | rfl | rfl <;> tw) (by omega)
  have z := cz_ok hC hO ha (by decide +kernel) hP hP0 hj
  generalize (tm base s.mem 2800 : Fin p) = X at hc z
  generalize (tm base s.mem 3160 : Fin p) = Y at hc z
  refine WP.seq (WP.mono (tfwd_ok h1 hn hZ hnZ Fc.scr (Fc.scz (Fb.scz hzs)) kkc c10 hc) fun d I => ?_)
  have Gc := Fb.fr Fc (by tw)
  have dd (o : Nat) (ho : o = 1776 ∨ o = 1848 ∨ o = 1920 ∨ o = 424) : wordsVal d.mem base o 9 = wordsVal c.mem base o 9 :=
    I.fr.val (d := o) (k := 9) (by rcases ho with rfl | rfl | rfl | rfl <;> tw) (by omega)
  have Gd := Gc.fr I.fr (by tw)
  refine tinv_ok h hI hC h2 I.fr.scr (hm Gd) I.ptr (kkc.unch I.fr.unch (by tw)) I.st (z n hn).z (by rw [dd _ (by tw), cc _ (by tw), eb _ (by tw)]; exact hone)
    (by rw [dd _ (by tw)]; exact c2) (by rw [dd _ (by tw), cc _ (by tw)]; exact b3) (by rw [dd _ (by tw), cc _ (by tw)]; exact b4)
    fun e Fe Me e10 we => ?_
  have Ge := Gd.fr Fe (by tw)
  have kke := (kkc.unch I.fr.unch (by tw)).unch Fe.unch (by tw)
  refine WP.mono (tback_ok h1 hn hZ hnZ Fe.scr (Fe.scz (I.fr.scz (Fc.scz (Fb.scz hzs)))) kke e10 hC z we (Sums.unch I.sums Fe.unch (by tw) hn)) fun t ⟨Ft, kt, ht⟩ => ?_
  have Gt := Ge.fr Ft (by tw)
  have tt (o : Nat) (ho : o = 1848 ∨ o = 1920) : wordsVal t.mem base o 9 = wordsVal b.mem base o 9 := by
    rw [Ft.val (d := o) (k := 9) (by rcases ho with rfl | rfl <;> tw) (by omega), Fe.val (d := o) (k := 9) (by rcases ho with rfl | rfl <;> tw) (by omega),
      dd o (by omega), cc o (by omega)]
  exact ⟨Gt, ⟨hm Gt, (tt _ (by tw)).trans b3, (tt _ (by tw)).trans b4, kt,
    (((kz_of b1).unch Fc.unch (by tw)).unch I.fr.unch (by tw)).unch Fe.unch (by tw) |>.unch Ft.unch (by tw)⟩, ht⟩

/-! ## The accumulator -/

abbrev accS : List Ent := Fe48.X86_64.accS 11 136
abbrev accK : List Ent := Fe48.X86_64.accK 11 136

/-- The accumulator in the slots: `Q`, where `v` holds. -/
def AccS (v : Prop) (Q : Point Cv) (t : State) : Prop :=
  ∃ X Y Z : Fin p, Holds 0 11 t accS (fun i => accX X Y Z (i + 4)) ∧ (v → InvJ Cv X Y Z Q)

/-- `rdx` at the table. -/
theorem rdxT_ok (s : State) : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 TB))]) s fun t =>
    (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 5376 ∧ t.mem = s.mem) ∧ KeepRegs [.rdx] s t := by
  refine wpk _ ?_ rfl
  have e : (BitVec.ofNat 32 TB).signExtend 64 = BitVec.ofNat 64 5376 := by decide
  xrun [e]

/-- A point's lanes, in the registers and in their slot. -/
theorem xy_app {m : Nat} [NeZero m] {t : State} {X Y : Fin m} (h : Holds 0 11 t (one4 ++ Fe48.X86_64.xyK 136) fun i => xyX X Y (if i < 4 then i else i - 4)) :
    Holds 0 11 t one4 (xyX X Y) ∧ Holds 0 11 t (Fe48.X86_64.xyK 136) (xyX X Y) :=
  ⟨(Holds.app h).1.congr fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl, (Holds.app h).2.congr fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl⟩

theorem xyX01 {m : Nat} [NeZero m] (X Y : Fin m) : xyX X Y 0 = X ∧ xyX X Y 1 = Y := ⟨rfl, rfl⟩

/-- Elements in slots between `lo` and `hi` are kept where nothing is written there. -/
theorem holds_un (lo hi : Nat) {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, hi ≤ w.1 ∨ w.1 + w.2 ≤ lo) {K : List Ent} (hK : ∀ a ∈ K, 32 ≤ a.b ∧ a.b + 11 ≤ 2 ^ 20 ∧ lo ≤ 32 * (a.b - 32) ∧ 32 * (a.b - 32) + 352 ≤ hi ∧ a.k < 4)
    {x : Nat → Fin p} (h : Holds 0 11 s K x) : Holds 0 11 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK _ ha
  exact hd_unch hs ht hU ⟨h1, h2, h5⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)

def fiW : List (Nat × Nat) := [(1704, 144), (3328, 1952), (5376, 352)]

theorem ent0_ok {M : Impl.Mont.Mod} (h : MP M) {P : Point Cv} {s : State} (hs : Scr s base 8192) (hc : Cs M base s)
    (hx : wordsVal s.mem base 2800 9 < p) (hy : wordsVal s.mem base 3160 9 < p) (hj : InvJ Cv (tm base s.mem 2800) (tm base s.mem 3160) 1 P) :
    WP isa (ent0 M).inline s fun t => Fr base fiW s t ∧ ModOkW M 8192 p t.mem base ∧ t.gpr .r10 = base + BitVec.ofNat 64 2440 ∧ EntA base P t.mem 0 ∧
      Holds 0 11 t xyK (xyX (tm base s.mem 2800) (tm base s.mem 3160)) := by
  have e0 : (ent0 M).inline = .seq (point M).inline (.block (getE ++ (Impl.Fe48.X86_64.P521.ent ++ ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 TB))] ++
      tput)))) := by
    simp only [ent0, Code.inline, List.append_assoc]
  rw [e0]
  refine WP.seq (WP.mono (point_ok h hs hc.mod hx hy hc.z hc.o) fun a ⟨Fa, Ma, a10, _, ha⟩ => ?_)
  generalize (tm base s.mem 2800 : Fin p) = X at ha hj ⊢
  generalize (tm base s.mem 3160 : Fin p) = Y at ha hj ⊢
  have Ga := (Fr.refl (W := fiW) hs).fr Fa (by decide)
  have hk {t : State} (F : Fr base fiW s t) : KOk base t.mem := hc.k.unch F.unch (by decide)
  have hm {t : State} (F : Fr base fiW s t) : ModOkW M 8192 p t.mem base := hc.mod.unch F.unch (by rw [h.n, h.mo]; decide) hs.nowrap
  rw [WP.block_append_iff]
  refine WP.mono (getE_ok (ctx_ok Ga.scr a10 (hk Ga)) ha) fun b ⟨vb, hb⟩ => ?_
  have Gb := vs_next Ga vb (by decide)
  have b10 : b.gpr .r10 = base + BitVec.ofNat 64 2440 := by rw [vb.gpr]; exact a10
  have ⟨hb1, hb2⟩ := xy_app hb
  rw [WP.block_append_iff]
  refine WP.mono (ent_ok (ctx_ok Gb.scr b10 (hk Gb)) Gb.scr.rdi hb1) fun c ⟨vc, hc'⟩ => ?_
  rw [(xyX01 X Y).1, (xyX01 X Y).2] at hc'
  have Gc := vs_next Gb vc (by decide)
  have Uc : Unch base [(3680, 1600)] b.mem c.mem := by have := vc.mem; rw [Gb.scr.rdi] at this; exact this
  rw [WP.block_append_iff]
  refine WP.mono (rdxT_ok c) fun d ⟨⟨d1, dm⟩, kd⟩ => ?_
  have Gd := Gc.regs kd (by decide) dm
  rw [Gc.scr.rdi] at d1
  refine WP.mono (tput_ok Gd.scr (Nat.le_refl _) (o := 5376) (by decide) (by decide) d1) fun e ⟨ce, Ue, ee⟩ => ?_
  have Ge := Gd.next ce.keep (by simp) Ue (by decide)
  have e10 : e.gpr .r10 = base + BitVec.ofNat 64 2440 := by rw [ce.keep.gpr _ (by simp), kd.gpr _ (by decide), vc.gpr]; exact b10
  rw [dm] at Ue ee
  have he2 : Holds 0 11 e xyK (xyX X Y) := holds_un 3328 3680 Gb.scr.rdi Ge.scr.rdi (Uc.trans Ue) (by simp) (by decide) hb2
  have Ee : EntA base P e.mem 0 := ⟨X, Y, by rw [show 2 * 0 + 1 = 1 from rfl, mul_one_pt]; exact hj, fun c hc => (hc' c hc).congr fun k hk => by
    have := ee k hk c hc
    rw [show 5376 + 352 * 0 + 8 * c + 32 * k = 5376 + 32 * k + 8 * c by omega, this, Nat.add_right_comm]⟩
  exact ⟨Ge, hm Ge, e10, Ee, he2⟩

theorem first_ok {M : Impl.Mont.Mod} (h : MP M) {P : Point Cv} {s : State} (hs : Scr s base 8192) (hc : Cs M base s)
    (hx : wordsVal s.mem base 2800 9 < p) (hy : wordsVal s.mem base 3160 9 < p) (hj : InvJ Cv (tm base s.mem 2800) (tm base s.mem 3160) 1 P) :
    WP isa (first M).inline s fun t => Fr base fiW s t ∧ ModOkW M 8192 p t.mem base ∧ t.gpr .rbx = BitVec.ofNat 64 104 ∧ EntA base P t.mem 0 ∧ AccS True P t := by
  have e0 : (first M).inline = .seq (ent0 M).inline (.seq (.block getE) (.seq (.block (carI ++ sqrI)) (.block (set1 11 SLOTS ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 104))])))) := rfl
  rw [e0]
  refine WP.seq (WP.mono (ent0_ok h hs hc hx hy hj) fun e ⟨Ge, Me, e10, Ee, he2⟩ => ?_)
  generalize (tm base s.mem 2800 : Fin p) = X at he2 hj
  generalize (tm base s.mem 3160 : Fin p) = Y at he2 hj
  have hk {t : State} (F : Fr base fiW s t) : KOk base t.mem := hc.k.unch F.unch (by decide)
  have hm {t : State} (F : Fr base fiW s t) : ModOkW M 8192 p t.mem base := hc.mod.unch F.unch (by rw [h.n, h.mo]; decide) hs.nowrap
  apply WP.seq
  refine WP.mono (getE_ok (ctx_ok Ge.scr e10 (hk Ge)) he2) fun f ⟨vf, hf⟩ => ?_
  have Gf := vs_next Ge vf (by decide)
  have f10 : f.gpr .r10 = base + BitVec.ofNat 64 2440 := by rw [vf.gpr]; exact e10
  have W1 := WP.seq_iff.1 (pts.set_ok (ctx_ok Gf.scr f10 (hk Gf)) hf)
  refine WP.seq (WP.mono W1 fun g hg => ?_)
  rw [WP.block_append_iff]
  refine WP.mono hg fun i ⟨vi, _, hi⟩ => ?_
  have Gi := vs_next Gf vi (by decide)
  refine WP.mono (vk rfl (mov32Rbx_ok i (j := 104) (by decide))) fun t ⟨⟨tb, kt⟩, tv⟩ => ?_
  have Gt := Gi.regs (Keeps.regs kt) (by decide) kt.2.1
  have U : Unch base [(3680, 1600)] e.mem t.mem := by
    have u1 := vf.mem; rw [Ge.scr.rdi] at u1
    have u2 := vi.mem; rw [Gf.scr.rdi] at u2
    rw [kt.2.1]; exact (Unch.trans u1 u2).cover (by decide)
  exact ⟨Gt, hm Gt, tb, Ee.unch U (by decide) (by decide), X, Y, 1, holds_vk tv kt.2.1 (kt.1 _ (by decide)) hi, fun _ => hj⟩

/-! ## A digit -/

/-- The mask of a negative digit. -/
def msk (e : Nat) : Nat := if 16 ≤ e then 0 else 2 ^ 64 - 1

def digitA : List Instr :=
  [.mov .rcx (.reg .rbx), .shift .shl .rcx 2, .alu .add .rcx (.reg .rbx), .alu .add .rcx (.imm 1),
    .mov .rdx (.reg .rcx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx DG)),
    .alu .and .rcx (.imm 7), .shiftx .shrx .rax .rax .rcx, .alu .and .rax (.imm 31)]
def digitB : List Instr :=
  [.mov .r9 (.reg .rax), .shift .shr .r9 4, .alu .sub .r9 (.imm 1), .alu .xor .rax (.reg .r9),
    .alu .and .rax (.imm 15), .alu .add .rax (.imm 1), .mov .r8 (.reg .rax), .mov .rdx (.reg .rdi),
    .alu .add .rdx (.imm (BitVec.ofNat 32 TB)), .store (sc (KB + 248)) .r9]

theorem digitB_ok {s : State} (hs : Scr s base 8192) {e : Nat} (he : e < 32) (ha : s.gpr .rax = BitVec.ofNat 64 e) :
    WP isa (.block digitB) s fun t => (t.gpr .r8 = BitVec.ofNat 64 (OddWin.ix e + 1) ∧ t.gpr .rdx = base + BitVec.ofNat 64 5376 ∧
      t.mem = s.mem.writeW (base + BitVec.ofNat 64 2688) (BitVec.ofNat 64 (msk e))) ∧ KeepRegs [.rax, .rdx, .r8, .r9] s t := by
  refine wpk _ ?_ rfl
  have e1 : (BitVec.ofNat 32 TB).signExtend 64 = BitVec.ofNat 64 5376 := by decide
  have e2 : ∀ e < 32, BitVec.ofNat 64 e >>> 4 - 1 = BitVec.ofNat 64 (msk e) := by decide
  have e3 : ∀ e < 32, (BitVec.ofNat 64 e ^^^ BitVec.ofNat 64 (msk e)) &&& 15 = BitVec.ofNat 64 (OddWin.ix e) := by decide
  have w := in_wr hs (d := 2688) (n := 8) (by decide) (by decide)
  unfold digitB
  have k0 : KB + 248 = 2688 := rfl
  have e2' := e2 e he
  have e3' := e3 e he
  have e4 : BitVec.ofNat 64 (OddWin.ix e) + 1 = BitVec.ofNat 64 (OddWin.ix e + 1) := by rw [BitVec.ofNat_add]; rfl
  have e5 : BitVec.signExtend 64 (15 : BitVec 32) = 15 := by decide
  xrun [e1, ha, hs.rdi, ea_sc, k0, e2', w]
  rw [e5, e3', e4]

theorem dig_num (N j : Nat) : N / 2 ^ (8 * ((5 * j + 1) / 8)) % 2 ^ 64 / 2 ^ ((5 * j + 1) % 8) % 2 ^ 5 = N / 2 / 32 ^ j % 32 := by
  have h4 : 2 ^ 64 = 2 ^ ((5 * j + 1) % 8) * 2 ^ (64 - (5 * j + 1) % 8) := by rw [← Nat.pow_add]; congr 1; omega
  have h5 : 32 ^ j = 2 ^ (5 * j) := (Nat.pow_mul 2 5 j).symm
  have h6 : 2 * 2 ^ (5 * j) = 2 ^ (8 * ((5 * j + 1) / 8)) * 2 ^ ((5 * j + 1) % 8) := by
    rw [Nat.mul_comm, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  rw [h4, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, h5, h6]

theorem digitA_ok {s : State} (hs : Scr s base 8192) {j N : Nat} (hj : j < 105) (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 1288 10 = N) :
    WP isa (.block digitA) s fun t => (t.gpr .rax = BitVec.ofNat 64 (N / 2 / 32 ^ j % 32) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  have r := in_rd hs (d := 1288 + (5 * j + 1) / 8) (n := 8) (by omega) (by decide)
  have u := uword (m := s.mem) (base := base) (d := 1288) (b := (5 * j + 1) / 8) (n := 10) (by omega)
  rw [hN] at u
  have e1 : ∀ j < 105, BitVec.ofNat 64 j <<< 2 + BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (5 * j + 1) := by decide
  have e2 : ∀ j < 105, BitVec.ofNat 64 (5 * j + 1) >>> 3 = BitVec.ofNat 64 ((5 * j + 1) / 8) := by decide
  have e2b : ∀ j < 105, BitVec.ofNat 64 (5 * j + 1) &&& 7 = BitVec.ofNat 64 ((5 * j + 1) % 8) := by decide
  have e1' := e1 j hj
  have e2' := e2 j hj
  have e2b' := e2b j hj
  have e3 : ∀ (a : BitVec 64), a + base + BitVec.ofNat 64 1288 = base + (a + BitVec.ofNat 64 1288) := fun a => by rw [BitVec.add_comm a, BitVec.add_assoc]
  have e4 : BitVec.ofNat 64 ((5 * j + 1) / 8) + BitVec.ofNat 64 1288 = BitVec.ofNat 64 (1288 + (5 * j + 1) / 8) := by rw [← BitVec.ofNat_add, Nat.add_comm]
  have hv : word s.mem base (1288 + (5 * j + 1) / 8) >>> ((5 * j + 1) % 8) &&& 31 = BitVec.ofNat 64 (N / 2 / 32 ^ j % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, u, Nat.shiftRight_eq_div_pow, show (31 : BitVec 64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := N / 2 / 32 ^ j % 32) (by omega)]
    exact dig_num N j
  refine wpk _ ?_ rfl
  unfold digitA
  have k0 : DG = 1288 := rfl
  have e5 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  have e6 : BitVec.signExtend 64 (31 : BitVec 32) = 31 := by decide
  have e7 : BitVec.signExtend 64 (7 : BitVec 32) = 7 := by decide
  xrun [ea_at, hs.rdi, hb, k0, e5, e1', e2', e3, e4, r, execShiftx, e6, e7, e2b']
  rw [← hv, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (a := (5 * j + 1) % 8) (by omega)]
  rfl

theorem digit_ok {s : State} (hs : Scr s base 8192) {j N : Nat} (hj : j < 105) (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 1288 10 = N) :
    WP isa (.block digit) s fun t => (t.gpr .r8 = BitVec.ofNat 64 (OddWin.ix (N / 2 / 32 ^ j % 32) + 1) ∧ t.gpr .rdx = base + BitVec.ofNat 64 5376 ∧
      t.mem = s.mem.writeW (base + BitVec.ofNat 64 2688) (BitVec.ofNat 64 (msk (N / 2 / 32 ^ j % 32)))) ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r9] s t := by
  have e0 : digit = digitA ++ digitB := rfl
  rw [e0, WP.block_append_iff]
  refine WP.mono (digitA_ok hs hj hb hN) fun a ⟨⟨a1, am⟩, ka⟩ => ?_
  refine WP.mono (digitB_ok (hs.of_keepRegs ka (by decide)) (Nat.mod_lt _ (by decide)) a1) fun t ⟨⟨t8, td, tm⟩, kt⟩ => ?_
  exact ⟨⟨t8, td, by rw [tm, am]⟩, (ka.mono (by decide)).trans (kt.mono (by decide))⟩

def negO (m : Bool) : List Out := [⟨136, 0, [⟨0, 1, false⟩]⟩, ⟨136, 1, [⟨1, 1, m⟩]⟩, ⟨136, 2, [⟨2, 1, false⟩]⟩, ⟨136, 3, [⟨3, 1, false⟩]⟩] ++
  (List.range 7).map fun i => ⟨(accS.getD i .zero).b, (accS.getD i .zero).k, [⟨4 + i, 1, false⟩]⟩
def negPar (m : Nat) : Par := { par0 with cst := kwLit ++ [0, m, 0, 0] }
theorem neg_chk0 : linChk (negPar 0) 11 (xyK ++ accS) (negO false) neg = some () := by decide +kernel
theorem neg_chk1 : linChk (negPar (2 ^ 64 - 1)) 11 (xyK ++ accS) (negO true) neg = some () := by decide +kernel

/-- The lanes of an entry's slot. -/
def EntL (x y : Fin p) (t : State) : Prop := Holds 0 11 t xyK (eX x y)

theorem passKey {t₀ t : State} {o d0 n i : Nat} (hi : i < 16)
    (hv : ∀ c < n, t.mem.readW (off base (o + 16 * c)) 128 =
      accVal t₀.mem (base + BitVec.ofNat 64 d0) 352 (16 * ·) (i + 1) 16 c)
    {g : Nat} (hg : g < n) {b : Nat} (hb : b = 0 ∨ b = 8) :
    word t.mem base (o + 16 * g + b) = word t₀.mem base (d0 + 352 * i + 16 * g + b) := by
  have := hv g hg
  rw [accVal, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), Nat.add_sub_cancel] at this
  have h2 := congrArg (BitVec.extractLsb' (8 * b) (8 * 8)) this
  rw [readW_extract _ _ (by omega), readW_extract _ _ (by omega)] at h2
  unfold off at h2
  rw [Offset.add_add, Offset.add_add, Offset.add_add, ← Nat.add_assoc, ← Nat.add_assoc] at h2
  exact h2

theorem rdxAdd_ok {s : State} {X : Addr} (hd : s.gpr .rdx = X) :
    WP isa (.block [.alu .add .rdx (.imm 320)]) s fun t =>
      (t.gpr .rdx = X + BitVec.ofNat 64 320 ∧ t.mem = s.mem) ∧ KeepRegs [.rdx] s t := by
  refine wpk _ ?_ rfl
  have e : (320 : BitVec 32).signExtend 64 = BitVec.ofNat 64 320 := by decide
  xrun [hd, e]

theorem rdxSub_ok {s : State} {X : Addr} (hd : s.gpr .rdx = X + BitVec.ofNat 64 320) :
    WP isa (.block [.alu .sub .rdx (.imm 320)]) s fun t =>
      (t.gpr .rdx = X ∧ t.mem = s.mem) ∧ KeepRegs [.rdx] s t := by
  refine wpk _ ?_ rfl
  have e : (320 : BitVec 32).signExtend 64 = BitVec.ofNat 64 320 := by decide
  xrun [hd, e, BitVec.add_sub_cancel]

theorem sel_ok {s : State} (hs : Scr s base 8192) (hz : Scr s base 16384) {i : Nat} (hi : i < 16) (h8 : s.gpr .r8 = BitVec.ofNat 64 (i + 1)) (hd : s.gpr .rdx = base + BitVec.ofNat 64 5376)
    {x y : Fin p} (he : ∀ c < 4, MEnt 11 base s.mem (5376 + 352 * i + 8 * c) 1 (eX x y c)) :
    WP isa (.block selW) s fun t => Unch base [(3328, 352)] s.mem t.mem ∧ KeepRegs [.rcx] s t ∧ EntL x y t := by
  unfold selW
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (selPassYSt_ok hz (X := base + BitVec.ofNat 64 5376) (a := i + 1) (o := 3328) (n := 20) (st := 352) (H := 16) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
    h8 hd (in_rd hz (by decide) (by decide)) (by decide)) fun t₁ ⟨hv₁, O₁, k₁⟩ => ?_
  have hz₁ := hz.of_keepRegs k₁ (by decide)
  refine WP.mono (rdxAdd_ok (X := base + BitVec.ofNat 64 5376) (by rw [k₁.gpr .rdx (by decide), hd])) fun t₂ ⟨⟨d₂, m₂⟩, k₂⟩ => ?_
  have hz₂ := hz₁.of_keepRegs k₂ (by decide)
  have d₂' : t₂.gpr .rdx = base + BitVec.ofNat 64 5696 := by rw [d₂, Offset.add_add]
  refine WP.mono (selPassYSt_ok hz₂ (X := base + BitVec.ofNat 64 5696) (a := i + 1) (o := 3648) (n := 2) (st := 352) (H := 16) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
    (by rw [k₂.gpr .r8 (by decide), k₁.gpr .r8 (by decide), h8]) d₂' (in_rd hz₂ (by decide) (by decide)) (by decide))
    fun t₃ ⟨hv₃, O₃, k₃⟩ => ?_
  refine WP.mono (rdxSub_ok (X := base + BitVec.ofNat 64 5376) (by rw [k₃.gpr .rdx (by decide), d₂])) fun t ⟨⟨d₄, m₄⟩, k₄⟩ => ?_
  have k : KeepRegs [.rcx] s t :=
    ⟨fun r hr => by
      by_cases h : r = .rdx
      · subst h; rw [d₄, hd]
      · rw [k₄.gpr r (by simp [h]), k₃.gpr r hr, k₂.gpr r (by simp [h]), k₁.gpr r hr],
     k₄.rd.trans (k₃.rd.trans (k₂.rd.trans k₁.rd)), k₄.wr.trans (k₃.wr.trans (k₂.wr.trans k₁.wr))⟩
  have ht := hs.of_keepRegs k (by decide)
  have U₃ : Unch base [(3648, 32)] t₁.mem t.mem := by
    rw [m₄]; exact (m₂ ▸ O₃).unch
  have key (g : Nat) (hg : g < 22) (b : Nat) (hb : b = 0 ∨ b = 8) :
      word t.mem base (3328 + 16 * g + b) = word s.mem base (5376 + 352 * i + 16 * g + b) := by
    by_cases hg' : g < 20
    · rw [U₃.word (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)]
      exact passKey hi hv₁ hg' hb
    · have e := passKey (t₀ := t₂) (t := t₃) hi hv₃ (g := g - 20) (by omega) hb
      rw [show 3648 + 16 * (g - 20) + b = 3328 + 16 * g + b by omega,
        show 5696 + 352 * i + 16 * (g - 20) + b = 5376 + 352 * i + 16 * g + b by omega, m₂] at e
      rw [m₄, e]
      exact O₁.unch.word (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega)
  refine ⟨?_, k, fun c hc => ?_⟩
  · rw [m₄]
    exact ((O₁.mono (o' := 3328) (n' := 352) (by decide) (by decide)).unch.trans
      ((m₂ ▸ O₃).mono (o' := 3328) (n' := 352) (by decide) (by decide)).unch).mono
      fun w hw => (List.mem_append.mp hw).elim id id
  have hc : c < 4 := hc
  have h := (ment_hd ht.rdi (b := 136) (k := c) (u := 1) (by decide)).2 ((he c hc).congr fun k hk => by
    have e := key (2 * k + c / 2) (by omega) (8 * (c % 2)) (by omega)
    rw [show 3328 + 16 * (2 * k + c / 2) + 8 * (c % 2) = 32 * (136 - 32) + 8 * c + 32 * k by omega,
      show 5376 + 352 * i + 16 * (2 * k + c / 2) + 8 * (c % 2) = 5376 + 352 * i + 8 * c + 32 * k by omega] at e
    exact e)
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact h

theorem neg_ctx {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) (hk : KOk base s.mem) (hz : KZ base s.mem) {m : Nat}
    (hm : word s.mem base 2688 = BitVec.ofNat 64 m) : Ctx (negPar m) s :=
  ctxC_ok hs h10 (cst := kwLit ++ [0, m, 0, 0]) (show 34 ≤ 34 from Nat.le_refl _) fun i hi => by
    have hi : i < 34 := hi
    by_cases h : i < 30
    · rw [hk i h]
      exact congrArg _ (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h])
    · rcases (by omega : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33) with rfl | rfl | rfl | rfl
      · exact hz 30 (by decide)
      · exact hm
      · exact hz 32 (by decide)
      · exact hz 33 (by decide)

theorem neg_term {m : Nat} [NeZero m] (x : Nat → Fin m) (i : Nat) : evF x [⟨i, 1, true⟩] = -x i := by
  simp only [evF, fin1, Bool.cond_true]; grind -lia

theorem neg_out {m : Nat} [NeZero m] {t : State} {b : Bool} {X : Nat → Fin m} {y : Fin m} (h : Holds 0 11 t (outK (xyK ++ accS) (negO b)) (outX X (negO b)))
    (h1 : evF X [⟨1, 1, b⟩] = y) : Holds 0 11 t xyK (fun i => if i = 1 then y else X i) ∧ Holds 0 11 t accS fun i => X (4 + i) := by
  have h' : Holds 0 11 t (xyK ++ accS) fun i => if i = 1 then y else X i := holds_le h (by cases b <;> decide) fun i hi => by
    rcases lt11 (show i < 11 from hi) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_term _ _
    · exact h1
    all_goals exact one_term _ _
  refine ⟨(Holds.app h').1, (Holds.app h').2.congr fun i _ => ?_⟩
  exact ite_eq_right_of_eq_false _ _ (eq_false (by show ¬ 4 + i = 1; omega))

theorem neg_ok {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) (hk : KOk base s.mem) (hz : KZ base s.mem) {e : Nat}
    (hm : word s.mem base 2688 = BitVec.ofNat 64 (msk e)) {x y : Fin p} (hE : EntL x y s) {f : Nat → Fin p} (hA : Holds 0 11 s accS f) :
    WP isa (.block neg) s fun t => Unch base [(3328, 1952)] s.mem t.mem ∧ KeepRegs [] s t ∧ EntL x (if 16 ≤ e then y else -y) t ∧ Holds 0 11 t accS f := by
  have hc := neg_ctx hs h10 hk hz hm
  have hH := Holds.mk hE hA
  have key {m : Nat} {b : Bool} (hc : Ctx (negPar m) s) (chk : linChk (negPar m) 11 (xyK ++ accS) (negO b) neg = some ()) {y' : Fin p}
      (hy : evF (fun i => if i < 4 then eX x y i else f (i - 4)) [⟨1, 1, b⟩] = y') :
      WP isa (.block neg) s fun t => Unch base [(3328, 1952)] s.mem t.mem ∧ KeepRegs [] s t ∧ EntL x y' t ∧ Holds 0 11 t accS f := by
    refine WP.mono (lin_ok (P := negPar m) (Nat.zero_lt_succ 31) hc hH chk) fun t ⟨⟨_, rt⟩, h⟩ => ?_
    have v := rt.vs hc.small
    have ⟨o1, o2⟩ := neg_out h hy
    refine ⟨by
      have := v.mem
      rw [hs.rdi, show (negPar m).zs = [(3328, 1952)] from rfl] at this
      exact this, ⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, o1.congr fun i hi => ?_, o2.congr fun i hi => ?_⟩
    · have hi : i < 4 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
    · have e1 : 4 + i - 4 = i := by omega
      show (if 4 + i < 4 then _ else f (4 + i - 4)) = f i
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), e1]
  by_cases he : 16 ≤ e
  · have m0 : msk e = 0 := by unfold msk; exact ite_eq_left_of_eq_true _ _ (eq_true he)
    rw [m0] at hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
    exact key hc neg_chk0 (one_term _ _)
  · have m0 : msk e = 2 ^ 64 - 1 := by unfold msk; exact ite_eq_right_of_eq_false _ _ (eq_false he)
    rw [m0] at hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    exact key hc neg_chk1 (neg_term _ _)

/-! ## The loop -/

/-- What the loop writes. -/
def loW : List (Nat × Nat) := [(2688, 8), (3328, 1952)]

/-- What the loop reads. -/
structure LFix (base : Addr) (P : Point Cv) (k : Nat) (m : Mem) : Prop where
  kk : KOk base m
  kz : KZ base m
  dg : wordsVal m base 1288 10 = k + (32 ^ 105 - 1)
  ent : ∀ i < 16, EntA base P m i

theorem LFix.unch {P : Point Cv} {k : Nat} {s t : State} (h : LFix base P k s.mem) (F : Fr base loW s t) : LFix base P k t.mem :=
  ⟨h.kk.unch F.unch (by decide), h.kz.unch F.unch (by decide), (F.val (d := 1288) (k := 10) (by decide) (by decide)).trans h.dg,
    fun i hi => (h.ent i hi).unch F.unch hi (by simp [loW]; omega)⟩

/-- What is known of the scalar at the end: odd, and below `n`. -/
def KIn (k : Nat) : Prop := k % 2 = 1 ∧ k < Cv.n

/-- Before iteration `j - 1`. -/
structure LInv (base : Addr) (P : Point Cv) (k : Nat) (s₀ : State) (j : Nat) (t : State) : Prop where
  fr : Fr base loW s₀ t
  rbx : t.gpr .rbx = BitVec.ofNat 64 j
  ptr : t.gpr .r10 = base + BitVec.ofNat 64 2440
  acc : AccS (KIn k) (mul (OddWin.oS 105 k j) P) t

def dblC : Prog isa := seqC (carI ++ sqrI) (car2I ++ mulI) (dblB 11 136 P521.base)
def addC : Prog isa := seqC (carI ++ sqrI) (car2I ++ mulI) (addB 11 136 P521.base)

/-- The accumulator in the registers and slots, as a doubling takes it. -/
def AccK (v : Prop) (Q : Point Cv) (t : State) : Prop :=
  ∃ X Y Z : Fin p, Holds 0 11 t accK (accX X Y Z) ∧ (v → InvJ Cv X Y Z Q)

theorem Vs.un {s t : State} (hs : s.gpr .rdi = base) (v : Vs par s t) : Unch base [(3680, 1600)] s.mem t.mem := by
  have := v.mem; rw [hs] at this; exact this

/-- Five doublings. -/
theorem dbls_ok (hC : Law Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0) {P : Point Cv} (hP : onCurve Cv P = true) {s₀ s : State} {k : Nat} (hf : LFix base P k s₀.mem)
    {v : Prop} {e : Nat} (h : Fr base loW s₀ s) {x y : Fin p} (hz : EntL x y s)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 2440) (h11 : s.gpr .r11 = BitVec.ofNat 64 5) (hA : AccK v (mul e P) s) :
    WP isa (.loop (.seq dblC (.block [.alu .sub .r11 (.imm 1)])) .ne) s fun t => Fr base loW s₀ t ∧ EntL x y t ∧
      t.gpr .r10 = base + BitVec.ofNat 64 2440 ∧ t.gpr .rbx = s.gpr .rbx ∧ AccK v (mul (32 * e) P) t := by
  refine countLoop_ok (n := 5) (Inv := fun i t => Fr base loW s₀ t ∧ EntL x y t ∧ t.gpr .r10 = base + BitVec.ofNat 64 2440 ∧
    t.gpr .rbx = s.gpr .rbx ∧ t.gpr .r11 = BitVec.ofNat 64 i ∧ AccK v (mul (2 ^ (5 - i) * e) P) t)
    (fun i a h1 h5 ⟨Fa, za, a10, ab, a11, X, Y, Z, hX, hQ⟩ => ?_)
    (fun t ⟨Ft, zt, t10, tb, _, h⟩ => ⟨Ft, zt, t10, tb, h⟩) (by decide)
    ⟨h, hz, h10, rfl, h11, by rw [show 2 ^ (5 - 5) * e = e by omega]; exact hA⟩
  refine WP.seq (WP.mono (pts.dbl_ok (ctx_ok Fa.scr a10 (hf.unch Fa).kk) hX rfl rfl rfl) fun b ⟨vb, _, hb⟩ => ?_)
  have Fb := vs_next Fa vb (by decide)
  refine WP.mono (vk rfl (dec11_ok b h1 (by omega) (by rw [vb.gpr]; exact a11))) fun t ⟨⟨⟨t11, tz, tm⟩, kt⟩, tv⟩ => ?_
  have Ft := Fb.regs kt (by decide) tm
  refine ⟨⟨Ft, ?_, by rw [kt.gpr _ (by decide), vb.gpr]; exact a10, by rw [kt.gpr _ (by decide), vb.gpr]; exact ab, t11, _, _, _,
    holds_vk tv tm (kt.gpr _ (by decide)) hb, fun hv => ?_⟩, tz⟩
  · exact holds_vk tv tm (kt.gpr _ (by decide)) (holds_un 3328 3680 Fa.scr.rdi Fb.scr.rdi (Vs.un Fa.scr.rdi vb) (by simp) (by decide) za)
  · have := dbl_pt hC ha h2 (hC.onCurve_mul hP (2 ^ (5 - i) * e)) (hQ hv) rfl rfl rfl
    rwa [hC.add_mul_mul hP, show 2 ^ (5 - i) * e + 2 ^ (5 - i) * e = 2 ^ (5 - (i - 1)) * e by
      rw [show 5 - (i - 1) = 5 - i + 1 by omega, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]] at this

theorem r11_ok (s : State) : WP isa (.block [.mov32 .r11 (.imm 5)]) s fun t => (t.gpr .r11 = BitVec.ofNat 64 5 ∧ t.mem = s.mem) ∧ KeepRegs [.r11] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- The accumulator and the entry, as the addition takes them. -/
theorem add_in {m : Nat} [NeZero m] {t : State} {X Y Z x y : Fin m} {f : Nat → Fin m} (hA : Holds 0 11 t accK (accX X Y Z)) (hE : Holds 0 11 t xyK f)
    (h0 : f 0 = x) (h1 : f 1 = y) (h2 : f 2 = 0) (h3 : f 3 = 0) : Holds 0 11 t (entK 11 136) (addX X Y Z x y) := by
  subst h0 h1
  intro i hi
  rcases lt11 (show i < 11 from hi) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hA 4 (by decide)
  · exact hA 5 (by decide)
  · exact hA 6 (by decide)
  · exact hA 7 (by decide)
  · exact hA 8 (by decide)
  · exact hA 9 (by decide)
  · exact hA 10 (by decide)
  · exact hE 0 (by decide)
  · exact hE 1 (by decide)
  · exact (by have := hE 2 (by decide); rw [h2] at this; exact this)
  · exact (by have := hE 3 (by decide); rw [h3] at this; exact this)

theorem accK_S {m : Nat} [NeZero m] {t : State} {X Y Z : Fin m} (h : Holds 0 11 t accK (accX X Y Z)) : Holds 0 11 t accS fun i => accX X Y Z (i + 4) := fun i hi => by
  have hi : i < 7 := hi
  have := h (i + 4) (show i + 4 < 11 by omega)
  rwa [show accK.getD (i + 4) .zero = accS.getD i .zero from rfl] at this

/-- The digit's point in its slot. -/
theorem pick_ok {P : Point Cv} {k : Nat} {s₀ s : State} (hz : Scr s₀ base 16384) (hf : LFix base P k s₀.mem) {j : Nat} (hj1 : 1 ≤ j) (hj : j < 105) (h : LInv base P k s₀ j s)
    {f : Nat → Fin p} (hA : Holds 0 11 s accS f) {l : List Instr} {Q : State → Prop}
    (hr : ∀ t, Fr base loW s₀ t → t.gpr .rbx = BitVec.ofNat 64 (j - 1) → t.gpr .r10 = base + BitVec.ofNat 64 2440 → Holds 0 11 t accS f →
      (∃ x y, EntL x y t ∧ InvJ Cv x y 1 (OddWin.oddPt Cv P 105 k (j - 1))) → WP isa (.block l) t Q) :
    WP isa (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ (digit ++ (selW ++ (neg ++ l))))) s Q := by
  rw [WP.block_append_iff]
  refine WP.mono (drbx_ok s (j := j) (by omega) h.rbx) fun a ⟨⟨a1, am⟩, ka⟩ => ?_
  have Fa := h.fr.regs ka (by decide) am
  rw [WP.block_append_iff]
  refine WP.mono (digit_ok Fa.scr (j := j - 1) (by omega) a1 (hf.unch Fa).dg) fun b ⟨⟨b8, bd, bm⟩, kb⟩ => ?_
  rw [show (k + (32 ^ 105 - 1)) / 2 / 32 ^ (j - 1) % 32 = OddWin.oe 105 k (j - 1) from rfl] at b8 bm
  have hlt := OddWin.oe_lt 105 k (j - 1)
  have O : Outside base 2688 8 a.mem b.mem := by rw [bm]; exact writeW_outside _ _ _ (by omega)
  have Fb := Fa.next kb (by decide) O.unch (by decide)
  have bw : word b.mem base 2688 = BitVec.ofNat 64 (msk (OddWin.oe 105 k (j - 1))) := by rw [bm]; exact word_writeW_self ..
  have hi : OddWin.ix (OddWin.oe 105 k (j - 1)) < 16 := by unfold OddWin.ix; split <;> omega
  obtain ⟨x, y, hJ, hM⟩ := (hf.unch Fb).ent _ hi
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok Fb.scr (Fb.scz hz) hi b8 bd hM) fun c ⟨Uc, kc, hc⟩ => ?_
  have Fc := Fb.next kc (by decide) Uc (by decide)
  have hAc : Holds 0 11 c accS f := holds_un 3680 4736 h.fr.scr.rdi Fc.scr.rdi (by rw [← am]; exact O.unch.trans Uc) (by simp) (by decide) hA
  rw [WP.block_append_iff]
  refine WP.mono (neg_ok Fc.scr (by rw [kc.gpr _ (by decide), kb.gpr _ (by decide), ka.gpr _ (by decide)]; exact h.ptr) (hf.unch Fc).kk (hf.unch Fc).kz
    ((Uc.word (by simp) (by decide)).trans bw) hc hAc) fun d ⟨Ud, kd, hd, hAd⟩ => ?_
  have Fd := Fc.next kd (by decide) Ud (by decide)
  refine hr d Fd ?_ ?_ hAd ⟨_, _, hd, OddWin.ent_pt rfl hJ⟩
  · rw [kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a1
  · rw [kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide), ka.gpr _ (by decide)]; exact h.ptr

theorem eX23 (x y : Fin p) : eX x y 2 = 0 ∧ eX x y 3 = 0 := ⟨rfl, rfl⟩

theorem step_ok (hC : Law Cv) (hO : PrimeOrder Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0) {P : Point Cv} (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    {k : Nat} {s₀ s : State} (hz : Scr s₀ base 16384) (hf : LFix base P k s₀.mem) {j : Nat} (hj1 : 1 ≤ j) (hj : j < 105) (h : LInv base P k s₀ j s) :
    WP isa step.inline s fun t => LInv base P k s₀ (j - 1) t ∧ t.zf = some (decide (j - 1 = 0)) := by
  obtain ⟨X, Y, Z, hA, hQ⟩ := h.acc
  have e0 : step.inline = .seq (.block ([.alu .sub .rbx (.imm 1)] ++ (digit ++ (selW ++ (neg ++ (load 11 SLOTS ++ [.mov32 .r11 (.imm 5)]))))))
      (.seq (.loop (.seq dblC (.block [.alu .sub .r11 (.imm 1)])) .ne) (.seq addC (.block [.alu .test .rbx (.reg .rbx)]))) := by
    simp only [step, Code.inline, List.append_assoc]; rfl
  rw [e0]
  apply WP.seq
  refine pick_ok hz hf hj1 hj h hA fun a Fa ab a10 hAa ⟨x, y, hE, hp⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pts.load_ok (ctx_ok Fa.scr a10 (hf.unch Fa).kk) hAa) fun b ⟨vb, _, hb⟩ => ?_
  have Fb := vs_next Fa vb (by decide)
  refine WP.mono (vk rfl (r11_ok b)) fun c ⟨⟨⟨c11, cm⟩, kc⟩, cv⟩ => ?_
  have Fc := Fb.regs kc (by decide) cm
  have Kc := holds_vk cv cm (kc.gpr _ (by decide)) hb
  have Ec : EntL x y c := holds_vk cv cm (kc.gpr _ (by decide)) (holds_un 3328 3680 Fa.scr.rdi Fb.scr.rdi (Vs.un Fa.scr.rdi vb) (by simp) (by decide) hE)
  apply WP.seq
  refine WP.mono (dbls_ok hC ha h2 hP hf Fc Ec (by rw [kc.gpr _ (by decide), vb.gpr]; exact a10) c11 ⟨X, Y, Z, Kc, hQ⟩) fun d ⟨Fd, Ed, d10, db, X1, Y1, Z1, Kd, Qd⟩ => ?_
  apply WP.seq
  refine WP.mono (pts.add_ok (ctx_ok Fd.scr d10 (hf.unch Fd).kk) (add_in Kd Ed rfl rfl (eX23 x y).1 (eX23 x y).2) rfl rfl rfl rfl rfl) fun e ⟨ve, _, he⟩ => ?_
  have Fe' := vs_next Fd ve (by decide)
  have eb : e.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [ve.gpr, db, kc.gpr _ (by decide), vb.gpr]; exact ab
  refine WP.mono (vk rfl (testRbx_ok e (by omega) eb)) fun t ⟨⟨tz, kt⟩, tv⟩ => ?_
  have Ft := Fe'.regs (Keeps.regs kt) (by decide) kt.2.1
  refine ⟨⟨Ft, (kt.1 _ (by decide)).trans eb, by rw [kt.1 _ (by decide), ve.gpr]; exact d10, _, _, _, accK_S (holds_vk tv kt.2.1 (kt.1 _ (by decide)) he), fun ⟨hk, hkn⟩ => ?_⟩, tz⟩
  obtain ⟨n0, n1, _⟩ := OddWin.loop_noexc (J := 105) (j := j - 1) hC hO hP hP0 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk hkn (by omega)
  rw [← OddWin.win_add hC hP hk (by omega)]
  rw [show j - 1 + 1 = j by omega] at n0 n1 ⊢
  exact Fe48.X86_64.add_pt hC ha h2 (hC.onCurve_mul hP _) (OddWin.onCurve_oddPt hC hP 105 k (j - 1)) n0 n1 (Qd ⟨hk, hkn⟩) hp rfl rfl rfl rfl rfl

/-! ## The method -/

theorem out1_chk : linChk par 11 accS out1O (out1 11 SLOTS) = some () := by decide +kernel

theorem outV {m : Nat} [NeZero m] (X Y Z : Fin m) : outX (fun i => accX X Y Z (i + 4)) out1O 0 = 2 * X ∧ outX (fun i => accX X Y Z (i + 4)) out1O 1 = 4 * Y ∧
    outX (fun i => accX X Y Z (i + 4)) out1O 2 = Z := by
  have f2 : Fin.ofNat m 2 = 2 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [outX, out1O, evF, List.getD_cons_zero, List.getD_cons_succ, accX, Bool.cond_true, Bool.cond_false, fin1, f2] <;> grind -lia

theorem r10K_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB))]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2440 ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  have e : (BitVec.ofNat 32 KB).signExtend 64 = BitVec.ofNat 64 2440 := by decide
  xrun [e]

/-- The result in projective coordinates. -/
def pjOps : List FOp := [.mul 1072 1072 1216, .mul 1704 1216 1216, .mul 1216 1704 1216]
theorem pjOps_run {F : Type} [Lean.Grind.CommRing F] (E : Nat → F) : runOps pjOps E 1072 = E 1072 * E 1216 ∧ runOps pjOps E 1144 = E 1144 ∧
    runOps pjOps E 1216 = E 1216 * E 1216 * E 1216 := ⟨rfl, rfl, rfl⟩

theorem pw105 : 32 ^ 105 - 1 = 2 ^ 525 - 1 := by decide +kernel

/-- `[k]P` where `k` is odd and below `n`. -/
theorem vwindow_ok {M : Impl.Mont.Mod} (h : MP M) {inv : Prog isa} (hI : InvOk M inv base) (hC : Law Cv) (hO : PrimeOrder Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0)
    {P : Point Cv} (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {s : State} (hs : Scr s base 8192) (hz : Scr s base 16384)
    (hM : ModOkW M 8192 p s.mem base) (hx : wordsVal s.mem base 2800 9 < p) (hy : wordsVal s.mem base 3160 9 < p)
    (hj : InvJ Cv (tm base s.mem 2800) (tm base s.mem 3160) 1 P) (hone : wordsVal s.mem base 424 9 = 2 ^ (64 * 9) % p)
    {k : Nat} (hK : wordsVal s.mem base 2296 9 = k) :
    WP isa (vwindow M inv).inline s fun t => Fr base (tabW 15) s t ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (KIn k → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k P)) := by
  have e0 : (vwindow M inv).inline = .seq (vtab M inv 15).inline (.seq (.block [.xop (.movq .xmm10 .rsi)]) (.seq (first M).inline (.seq (.block (WinCfg.addConst 9 2296 1288 (2 ^ 525 - 1) ++
      [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB))])) (.seq (.loop step.inline .ne) (.seq (.block (out1 11 SLOTS)) (.seq (toW M).inline (fprogB M pjOps).inline)))))) := by
    simp only [vwindow, Code.inline]; rfl
  rw [e0]
  have hm {t : State} (F : Fr base (tabW 15) s t) : ModOkW M 8192 p t.mem base := hM.unch F.unch (by rw [h.n, h.mo]; decide) hs.nowrap
  refine WP.seq (WP.mono (vtab_ok (by decide) (by decide) (by decide) (by decide) h hI hC hO ha h2 hP hP0 hs hz hM hx hy hj hone) fun a₀ ⟨Fa₀, Ca₀, Ea₀⟩ => ?_)
  have hxr : WP isa (.block [.xop (.movq .xmm10 .rsi)]) a₀ fun t => t.mem = a₀.mem ∧ KeepRegs [] a₀ t := by
    rw [WP.block_cons_iff]; exact ⟨_, rfl, WP.block_nil ⟨rfl, fun _ _ => rfl, rfl, rfl⟩⟩
  refine WP.seq (WP.mono hxr fun a ⟨am, ka⟩ => ?_)
  have Fa := Fa₀.regs ka (by decide) am
  have Ca : Cs M base a := ⟨by rw [am]; exact Ca₀.mod, by rw [am]; exact Ca₀.z, by rw [am]; exact Ca₀.o, by rw [am]; exact Ca₀.k,
    by rw [am]; exact Ca₀.kz⟩
  have Ea : ∀ m, 1 ≤ m → m < 15 + 1 → EntA base P a.mem m := fun m h1 h2 => by rw [am]; exact Ea₀ m h1 h2
  have aa (o : Nat) (ho : o = 2800 ∨ o = 3160 ∨ o = 2296) : wordsVal a.mem base o 9 = wordsVal s.mem base o 9 :=
    Fa.val (d := o) (k := 9) (by rcases ho with rfl | rfl | rfl <;> decide) (by omega)
  refine WP.seq (WP.mono (first_ok (P := P) h Fa.scr Ca (by rw [aa _ (by decide)]; exact hx) (by rw [aa _ (by decide)]; exact hy) (by
    unfold tm; rw [aa _ (by decide), aa _ (by decide)]; exact hj)) fun b ⟨Fb, Mb, bb, Eb, Ab⟩ => ?_)
  have Gb := Fa.fr Fb (by decide)
  apply WP.seq
  rw [WP.block_append_iff]
  have bk : wordsVal b.mem base 2296 9 = k := ((Fb.val (d := 2296) (k := 9) (by decide) (by decide)).trans (aa _ (by decide))).trans hK
  refine WP.mono (addConst_ok Gb.scr (n := 9) (src := 2296) (dst := 1288) (c := 2 ^ 525 - 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by
    have : 2 ^ (64 * 9) + 2 ^ 525 < 2 ^ (64 * (9 + 1)) := by decide +kernel
    have := wordsVal_lt b.mem base 2296 9
    omega)) fun c ⟨c1, kc, Oc⟩ => ?_
  have Gc := Gb.next kc (by decide) Oc.unch (by decide)
  refine WP.mono (r10K_ok c) fun d ⟨⟨d1, dm⟩, kd⟩ => ?_
  have Gd := Gc.regs kd (by decide) dm
  rw [Gc.scr.rdi] at d1
  rw [bk, ← pw105] at c1
  have Uad : Unch base (fiW ++ [(1288, 8 * (9 + 1))]) a.mem d.mem := by rw [dm]; exact Fb.unch.trans Oc.unch
  have hf : LFix base P k d.mem := ⟨Ca.k.unch Uad (by decide), Ca.kz.unch Uad (by decide), by rw [dm]; exact c1, fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [dm]; exact Eb.unch Oc.unch (by decide) (by decide)
    · exact (Ea i (by omega) hi).unch Uad hi (by simp [fiW]; omega)⟩
  have hkJ : Cv.n ≤ 2 * 32 ^ (105 - 1) := by decide +kernel
  have Ld : LInv base P k d 104 d := by
    obtain ⟨X, Y, Z, hA, hQ⟩ := Ab
    refine ⟨Fr.refl Gd.scr, by rw [kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact bb, d1, X, Y, Z,
      holds_un 3680 4736 Gb.scr.rdi Gd.scr.rdi (by rw [dm]; exact Oc.unch) (by simp) (by decide) hA, fun hv => ?_⟩
    rw [show (104 : Nat) = 105 - 1 from rfl, (OddWin.oe_top (J := 105) hv.1 (by decide) (Nat.le_trans (Nat.le_of_lt hv.2) hkJ)).2, mul_one_pt]; exact hQ trivial
  refine WP.seq (WP.mono (countLoop_ok (Q := LInv base P k d 0) (Inv := LInv base P k d) (n := 104)
    (fun j t h1 hj hi => step_ok hC hO ha h2 hP hP0 (Gd.scz hz) hf h1 (by omega) hi) (fun _ h => h) (by decide) Ld) fun e Le => ?_)
  obtain ⟨X, Y, Z, hA, hQ⟩ := Le.acc
  have ce := ctx_ok Le.fr.scr Le.ptr (hf.unch Le.fr).kk
  refine WP.seq (WP.mono (lin_ok (by decide) ce hA out1_chk) fun f ⟨⟨_, rf⟩, hf'⟩ => ?_)
  have vf := rf.vs ce.small
  have Ff := vs_next Le.fr vf (by decide)
  have Gf := Gd.fr Ff (by decide)
  refine WP.seq (WP.mono (toW_ok h Ff.scr (hm Gf) (ctx_ok Ff.scr (by rw [vf.gpr]; exact Le.ptr) (hf.unch Ff).kk) (by decide) hf') fun g ⟨Fg, Mg, lg, gx, gy, gz⟩ => ?_)
  have Gg := Gf.fr Fg (by decide)
  obtain ⟨o0, o1, o2⟩ := outV X Y Z
  rw [o0] at gx
  rw [o1] at gy
  rw [o2] at gz
  refine WP.mono (fp_ok h Gg.scr Mg pjOps [1072, 1144, 1216] (by decide) (by decide) (by decide) lg) fun t ⟨Ft, _, Mt, ht⟩ => ?_
  have v0 := ht 1072 (by decide)
  have v1 := ht 1144 (by decide)
  have v2 := ht 1216 (by decide)
  refine ⟨Gg.fr Ft (by decide), Mt, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨v0.1, v1.1, v2.1⟩, fun ⟨hk, hkn⟩ => ?_⟩
  obtain ⟨r0, r1, r2⟩ := pjOps_run (tm base g.mem)
  have J := InvJ2 hC h2 (hQ ⟨hk, hkn⟩)
  rw [OddWin.oS_zero hk (by decide)] at J
  have q0 : mul k P ≠ .infinity := fun h0 => by
    have := Nat.le_of_dvd (by omega) (hO P hP hP0 k h0)
    omega
  have e : tm base g.mem 1072 = 4 * X ∧ tm base g.mem 1144 = 8 * Y := ⟨gx.trans (by grind -lia), gy.trans (by grind -lia)⟩
  rw [v0.2, v1.2, v2.2, r0, r1, r2, e.1, e.2, gz]
  exact J.resolve_left fun h => q0 h.1

end

end VG.Proof.Fe48.X86_64.P521
