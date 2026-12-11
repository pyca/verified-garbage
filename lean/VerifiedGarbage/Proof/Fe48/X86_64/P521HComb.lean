module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Proof.Weierstrass.HambTwo
public import VerifiedGarbage.Proof.P521.HComb6Safe
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep

-- separate module: the signed comb for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX512_IFMA: `[k]G` by Hamburg's signed comb

The comb of `Impl/Fe48/X86_64/P521HComb.lean`: `44` combs of `6` teeth in `2`
rounds, one round in each half of the vectors (`Wide.allH_ok`). Digit `j`
reads comb `j mod 44` of round `j / 44` from the words of `B` (`digit_ok`).
No addition fails for any `k < n` (`Proof/P521/HComb6Safe.lean`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.HComb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.HComb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Wide (Rd EntOk Sep RhoL RhoM pX eR En sX SumOk WideOk)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P521.Comb (geo CR cr_iff wok sok stok one_l one_of eW sel2_ok)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)
open VG.Impl.Fe48.X86_64.P521.Comb (EN KD KC RI E4 mul8)

attribute [local irreducible] VG.Spec.P521.p

/-! ## The digits -/

/-- The window of digit `j`: the bit `12 (j mod 44) + j / 44`. -/
def off (j : Nat) : Nat := 12 * (j % 44) + j / 44

theorem d1_ok {s : State} {j : Nat} (hj : j < 88) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.mov .rax (.reg .rbx), .alu .sub .rax (.imm 44), .alu .sbb .rcx (.reg .rcx), .mov .rdx (.reg .rcx),
      .alu .add .rdx (.imm 1), .alu .and .rcx (.imm 44), .alu .add .rax (.reg .rcx),
      .mov .rcx (.reg .rax), .shift .shl .rcx 1, .alu .add .rcx (.reg .rax), .shift .shl .rcx 2, .alu .add .rcx (.reg .rdx)]) s fun t =>
      (t.gpr .rcx = BitVec.ofNat 64 (off j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  xrun [hb]
  clear hb
  revert hj
  revert j
  decide +kernel

theorem win_eq (B b r : Nat) (hr : r < 8) :
    B / 2 ^ (8 * b) % 2 ^ 64 / 2 ^ r &&& 0x555 = B / 2 ^ (8 * b + r) % 4096 &&& 0x555 := by
  rw [show (4096 : Nat) = 2 ^ 12 from rfl]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 12
  · have h1 : i + r < 64 := by omega
    simp only [h1, hi, decide_true, Bool.true_and, show i + r + 8 * b = i + (8 * b + r) by omega]
  · have : (0x555 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x555 < 2 ^ 12 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem d2_ok {s : State} {base : Addr} (hs : Scr s base 8192) {B j : Nat} (hj : j < 88) (hc : s.gpr .rcx = BitVec.ofNat 64 (off j))
    (hB : wordsVal s.mem base KD 10 = B) :
    WP isa (.block [.mov .rdx (.reg .rcx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx KD)),
      .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 0x555)]) s fun t =>
      (t.gpr .rax = BitVec.ofNat 64 (B / 2 ^ off j % 4096 &&& 0x555) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  have ho : off j ≤ 12 * 43 + 1 := by unfold off; omega
  have r := in_rd hs (d := KD + off j / 8) (n := 8) (by unfold KD; omega) (by decide)
  have u := uword (m := s.mem) (base := base) (d := KD) (b := off j / 8) (n := 10) (by omega)
  rw [hB] at u
  have e3 : ∀ j < 88, (BitVec.ofNat 64 (off j)) >>> 3 = BitVec.ofNat 64 (off j / 8) ∧ BitVec.ofNat 64 (off j) &&& 7 = BitVec.ofNat 64 (off j % 8) := by
    decide +kernel
  obtain ⟨e3', e2'⟩ := e3 j hj
  have e3 : ∀ (a : BitVec 64), a + base + BitVec.ofNat 64 KD = base + (a + BitVec.ofNat 64 KD) := fun a => by rw [BitVec.add_comm a, BitVec.add_assoc]
  have e4 : BitVec.ofNat 64 (off j / 8) + BitVec.ofNat 64 KD = BitVec.ofNat 64 (KD + off j / 8) := by rw [← BitVec.ofNat_add, Nat.add_comm]
  have hv : word s.mem base (KD + off j / 8) >>> (off j % 8) &&& 0x555 = BitVec.ofNat 64 (B / 2 ^ off j % 4096 &&& 0x555) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, u, Nat.shiftRight_eq_div_pow, show (0x555 : BitVec 64).toNat = 0x555 from rfl,
      BitVec.toNat_ofNat, win_eq B _ _ (Nat.mod_lt _ (by decide)), show 8 * (off j / 8) + off j % 8 = off j by omega,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (7 : BitVec 32) = 7 := by decide
  have e7 : BitVec.signExtend 64 (0x555 : BitVec 32) = 0x555 := by decide
  xrun [ea_at, hs.rdi, hc, e3, e4, r, execShiftCl, e6, e7, e2', e3']
  rw [← hv, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (a := off j % 8) (by omega)]
  rfl

theorem d3_ok {s : State} {w : Nat} (hw : w < 4096) (ha : s.gpr .rax = BitVec.ofNat 64 (w &&& 0x555)) :
    WP isa (.block [.mov .rdx (.reg .rax), .shift .shr .rdx 1, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x333),
      .mov .rdx (.reg .rax), .shift .shr .rdx 2, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0xF0F),
      .mov .rdx (.reg .rax), .shift .shr .rdx 4, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0xFF),
      .mov .rdx (.reg .rax), .shift .shr .rdx 5, .alu .sub .rdx (.imm 1), .mov .r9 (.reg .rdx),
      .alu .and .rdx (.imm 31), .alu .and .rax (.imm 31), .alu .xor .rax (.reg .rdx), .alu .add .rax (.imm 1)]) s fun t =>
      (t.gpr .rax = BitVec.ofNat 64 (hIdx w 6 2 0 0 + 1) ∧ t.gpr .r9 = sg (!hTop w 6 2 0 0) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rdx, .r9] s t := by
  refine wpk _ ?_ rfl
  have e1 : BitVec.signExtend 64 (0x333 : BitVec 32) = 0x333 := by decide
  have e2 : BitVec.signExtend 64 (0xF0F : BitVec 32) = 0xF0F := by decide
  have e3 : BitVec.signExtend 64 (0xFF : BitVec 32) = 0xFF := by decide
  have e4 : BitVec.signExtend 64 (31 : BitVec 32) = 31 := by decide
  have e5 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  xrun [ha, e1, e2, e3, e4, e5]
  clear ha e1 e2 e3 e4 e5
  rw [show w = 64 * (w / 64) + w % 64 by omega]
  generalize hb : w % 64 = b
  have hb' : b < 64 := hb ▸ Nat.mod_lt _ (by decide)
  have ha' : w / 64 < 64 := by omega
  generalize w / 64 = a at ha'
  clear hb hw w
  revert hb'; revert b; revert ha'; revert a
  decide +kernel

theorem bits_w (B o : Nat) {q : Nat} (hq : q < 12) : (B / 2 ^ o % 4096).testBit q = B.testBit (o + q) := by
  rw [show (4096 : Nat) = 2 ^ 12 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hq, Bool.true_and, Nat.add_comm]

/-- Comb `c`'s digit of round `i` is that of the twelve bits from `12 c + i`. -/
theorem idx_w (B c i : Nat) : hIdx B 6 2 c i = hIdx (B / 2 ^ (12 * c + i) % 4096) 6 2 0 0 ∧
    hTop B 6 2 c i = hTop (B / 2 ^ (12 * c + i) % 4096) 6 2 0 0 := by
  have hT : hTop B 6 2 c i = hTop (B / 2 ^ (12 * c + i) % 4096) 6 2 0 0 := by
    unfold hTop
    rw [show 0 * 6 * 2 + 0 + (6 - 1) * 2 = 10 from rfl, bits_w _ _ (by decide)]
    congr 1; omega
  have hL : hLow B 6 2 c i = hLow (B / 2 ^ (12 * c + i) % 4096) 6 2 0 0 := by
    unfold hLow
    exact hornerS_congr fun j hj => by
      unfold hBitN
      rw [bits_w _ _ (by omega)]
      congr 2; omega
  unfold hIdx
  rw [hT, hL]
  exact ⟨rfl, rfl⟩

theorem digit_eq : HComb.digit = ([.mov .rax (.reg .rbx), .alu .sub .rax (.imm 44), .alu .sbb .rcx (.reg .rcx), .mov .rdx (.reg .rcx),
      .alu .add .rdx (.imm 1), .alu .and .rcx (.imm 44), .alu .add .rax (.reg .rcx),
      .mov .rcx (.reg .rax), .shift .shl .rcx 1, .alu .add .rcx (.reg .rax), .shift .shl .rcx 2, .alu .add .rcx (.reg .rdx)] : List Instr) ++
    (([.mov .rdx (.reg .rcx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx KD)),
      .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 0x555)] : List Instr) ++
    ([.mov .rdx (.reg .rax), .shift .shr .rdx 1, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x333),
      .mov .rdx (.reg .rax), .shift .shr .rdx 2, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0xF0F),
      .mov .rdx (.reg .rax), .shift .shr .rdx 4, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0xFF),
      .mov .rdx (.reg .rax), .shift .shr .rdx 5, .alu .sub .rdx (.imm 1), .mov .r9 (.reg .rdx),
      .alu .and .rdx (.imm 31), .alu .and .rax (.imm 31), .alu .xor .rax (.reg .rdx), .alu .add .rax (.imm 1)] : List Instr)) := rfl

/-- Digit `j`: its entry plus one, and `r9` all ones where its top tooth is clear. -/
theorem digit_ok {s : State} {base : Addr} (hs : Scr s base 8192) {B j : Nat} (hj : j < 88) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hB : wordsVal s.mem base KD 10 = B) :
    WP isa (.block HComb.digit) s fun t => (t.gpr .rax = BitVec.ofNat 64 (hIdx B 6 2 (j % 44) (j / 44) + 1) ∧
      t.gpr .r9 = sg (!hTop B 6 2 (j % 44) (j / 44)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx, .r9] s t := by
  rw [digit_eq, WP.block_append_iff]
  refine WP.mono (d1_ok hj hb) fun a ⟨⟨a1, am⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (d2_ok (B := B) ha hj a1 (by rw [am]; exact hB)) fun b ⟨⟨b1, bm⟩, kb⟩ => ?_
  refine WP.mono (d3_ok (w := B / 2 ^ off j % 4096) (Nat.mod_lt _ (by decide)) b1) fun t ⟨⟨t1, t9, tm⟩, kt⟩ => ?_
  obtain ⟨i1, i2⟩ := idx_w B (j % 44) (j / 44)
  refine ⟨⟨by rw [t1, i1]; rfl, by rw [t9, i2]; rfl, tm.trans (bm.trans am)⟩, (ka.mono (by decide)).trans ((kb.mono (by decide)).trans (kt.mono (by decide)))⟩
