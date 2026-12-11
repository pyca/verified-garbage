module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb
public import VerifiedGarbage.Proof.Weierstrass.HambInc
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Ecdh.X86_64.Window
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy

-- separate module: the comb in vectors, whose kernel checks take most of the signature's build, built in parallel with the rest of it

/-!
# P-521 on x86-64 with AVX512_IFMA: Hamburg's signed comb, its incomplete part

`Impl/Fe48/X86_64/P521HComb.lean`: the digits of `B` (each comb's teeth, `hIdx` and `hTop`), the entries, and the
loop of the two rounds' sums (`Wide.all2_ok`), whose additions hold by `hamb_next`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.HComb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.HComb
open VG.Impl.Fe48.X86_64.P521.Comb (KC EN KD RI E4 select)
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Fe48.X86_64.Wide (Rd EntOk Sep pX eR En Chain SumQ)
open VG.Proof.Fe48.X86_64.P521.Comb (TabS CR CR.ctx CR.next cr_iff eW select_ok entry_ok zero_ok ptr_ok oneL one_of)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-! ## The digits -/

/-- The bits `p + 2 j` (`j < 7`) of `B` gathered: the low six teeth and the top one. -/
def teethN (B p : Nat) : Nat := hornerS (hBitN B) 2 p 7

/-- The compaction of every other bit of the low 13: `x` first, then `x` at `x & 0x1555`, and so on. -/
def cmp1 (x : BitVec 64) : BitVec 64 := (x ||| x >>> 1) &&& 0x1333
def cmp2 (x : BitVec 64) : BitVec 64 := (x ||| x >>> 2) &&& 0x0F0F
def cmp3 (x : BitVec 64) : BitVec 64 := (x ||| x >>> 4) &&& 0x7F

theorem compact_ok' : ∀ a < 128, ∀ b < 64, cmp3 (cmp2 (cmp1 (BitVec.ofNat 64 (64 * a + b) &&& 0x1555))) = BitVec.ofNat 64 (teethN (64 * a + b) 0) := by
  decide +kernel

theorem compact_ok {v : Nat} (hv : v < 8192) : cmp3 (cmp2 (cmp1 (BitVec.ofNat 64 v &&& 0x1555))) = BitVec.ofNat 64 (teethN v 0) := by
  have := compact_ok' (v / 64) (by omega) (v % 64) (by omega)
  rwa [Nat.div_add_mod] at this

/-- The entry from 1 and the sign of a digit's teeth `t`: `l + 1` for the low six `l` and a set top one, else `64 - l`,
negated. -/
theorem hb_ok : ∀ t < 128,
    (((BitVec.ofNat 64 t ^^^ (BitVec.ofNat 64 t >>> 6) - 1) &&& 63) + 1 = BitVec.ofNat 64 ((if t / 64 = 1 then t % 64 else 63 - t % 64) + 1) ∧
      (BitVec.ofNat 64 t >>> 6) - 1 = sg (decide (t / 64 ≠ 1))) := by
  decide +kernel

/-- The teeth of `B` from bit `p`, from the 13 bits there. -/
theorem teethN_low (B p : Nat) : teethN B p = teethN (B / 2 ^ p % 2 ^ 13) 0 := by
  unfold teethN
  refine hornerS_congr fun j hj => ?_
  unfold hBitN
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.zero_add, Nat.add_comm]

theorem teethN_lt (B p : Nat) : teethN B p < 128 := hornerS_lt (hBitN_le B) 2 p 7

/-- Horner's rule with a stride, from the top digit. -/
theorem hornerS_top (v : Nat → Nat) (s : Nat) : ∀ d k, hornerS v s d (k + 1) = hornerS v s d k + 2 ^ k * v (d + k * s)
  | d, 0 => by simp [hornerS]
  | d, k + 1 => by
    rw [hornerS, hornerS_top v s (d + s) k, hornerS, show d + s + k * s = d + (k + 1) * s by rw [Nat.succ_mul]; omega, Nat.pow_succ]
    grind

/-- The teeth of comb `c` in round `i` (`hLow`, `hTop`). -/
theorem teethN_eq (B c i : Nat) :
    teethN B (14 * c + i) = hLow B 7 2 c i + 64 * (hTop B 7 2 c i).toNat := by
  unfold teethN hLow hTop
  rw [hornerS_top, show c * 7 * 2 + i = 14 * c + i by omega, show 14 * c + i + 6 * 2 = 14 * c + i + (7 - 1) * 2 by rfl]
  rfl

/-! ## The digit's code -/

/-- Digit `j` (`j < 74`) is of round `j / 37` and comb `j % 37`. -/
theorem round_ok {s : State} {j : Nat} (hj : j < 74) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block round) s fun t => (t.gpr .rcx = BitVec.ofNat 64 (j / 37) ∧ t.gpr .rax = BitVec.ofNat 64 (j % 37) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold round
  xrun [hb]
  have e : ∀ j < 74, (BitVec.setWidth 64 (36 : BitVec 32) - BitVec.ofNat 64 j) >>> 63 = BitVec.ofNat 64 (j / 37) ∧
      BitVec.setWidth 64 (0 : BitVec 32) - ((BitVec.setWidth 64 (0 : BitVec 32) - (BitVec.setWidth 64 (36 : BitVec 32) - BitVec.ofNat 64 j) >>> 63 &&&
        BitVec.signExtend 64 (37 : BitVec 32)) - BitVec.ofNat 64 j) = BitVec.ofNat 64 (j % 37) := by decide +kernel
  exact e j hj

/-- The 64 bits from bit `14 c + r` on, from their byte, shifted to bit 0. -/
def tA (d : Nat) : List Instr :=
  [.mov .rdx (.reg .rax), .shift .shl .rdx 4, .shift .shl .rax 1, .alu .sub .rdx (.reg .rax), .alu .add .rdx (.reg .rcx),
    .mov .rcx (.reg .rdx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx (d + 8))), .alu .and .rcx (.imm 7),
    .shiftCl .shr .rax]

/-- Every other bit of the low 13, gathered. -/
def tB : List Instr :=
  [.alu .and .rax (.imm 0x1555), .mov .rdx (.reg .rax), .shift .shr .rdx 1, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x1333),
    .mov .rdx (.reg .rax), .shift .shr .rdx 2, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x0F0F),
    .mov .rdx (.reg .rax), .shift .shr .rdx 4, .alu .or .rax (.reg .rdx), .alu .and .rax (.imm 0x7F)]

theorem teeth_eq (d : Nat) : teeth d = round ++ tA d ++ tB := rfl

section
variable {base : Addr}

theorem tA_ok {s : State} (hs : Scr s base 8192) {d N c r B : Nat} (hd : d + 8 * N ≤ 8192) (hN : 80 ≤ 8 * N) (hc : c < 37) (hr : r < 2)
    (ha : s.gpr .rax = BitVec.ofNat 64 c) (hx : s.gpr .rcx = BitVec.ofNat 64 r) (hB : wordsVal s.mem base d N = 2 ^ 64 * B) :
    WP isa (.block (tA d)) s fun t => (t.gpr .rax &&& 0x1555 = BitVec.ofNat 64 (B / 2 ^ (14 * c + r) % 2 ^ 13) &&& 0x1555 ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rcx, .rdx] s t := by
  have hp : (14 * c + r) / 8 ≤ 63 := by omega
  have rd := in_rd hs (d := d + 8 + (14 * c + r) / 8) (n := 8) (by omega) (by decide)
  have u := uword (m := s.mem) (base := base) (d := d) (b := 8 + (14 * c + r) / 8) (n := N) (by omega)
  rw [hB] at u
  have e1 : ∀ c < 37, ∀ r < 2, BitVec.ofNat 64 c <<< 4 - BitVec.ofNat 64 c <<< 1 + BitVec.ofNat 64 r = BitVec.ofNat 64 (14 * c + r) ∧
      BitVec.ofNat 64 (14 * c + r) >>> 3 = BitVec.ofNat 64 ((14 * c + r) / 8) ∧
      BitVec.ofNat 64 (14 * c + r) &&& BitVec.signExtend 64 (7 : BitVec 32) = BitVec.ofNat 64 ((14 * c + r) % 8) := by decide +kernel
  obtain ⟨e1, e2, e3⟩ := e1 c hc r hr
  have e4 : ∀ (a : BitVec 64), a + base + BitVec.ofNat 64 (d + 8) = base + (a + BitVec.ofNat 64 (d + 8)) := fun a => by rw [BitVec.add_comm a, BitVec.add_assoc]
  have e5 : BitVec.ofNat 64 ((14 * c + r) / 8) + BitVec.ofNat 64 (d + 8) = BitVec.ofNat 64 (d + 8 + (14 * c + r) / 8) := by rw [← BitVec.ofNat_add, Nat.add_comm]
  -- the 13 bits
  have hw : (word s.mem base (d + (8 + (14 * c + r) / 8)) >>> ((14 * c + r) % 8)) &&& 0x1555 = BitVec.ofNat 64 (B / 2 ^ (14 * c + r) % 2 ^ 13) &&& 0x1555 := by
    have m : ∀ x : BitVec 64, x &&& 0x1555 = (x &&& 0x1FFF) &&& 0x1555 := fun x => by rw [BitVec.and_assoc]; rfl
    rw [m, m (BitVec.ofNat 64 _)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight, u, Nat.shiftRight_eq_div_pow, show (0x1FFF : BitVec 64).toNat = 2 ^ 13 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 13
    · rw [Nat.testBit_two_pow_mul]
      simp only [hi, decide_true, Bool.true_and, show i + (14 * c + r) % 8 < 64 by omega, show i < 64 by omega,
        show 64 ≤ i + (14 * c + r) % 8 + 8 * (8 + (14 * c + r) / 8) by omega]
      congr 1
      omega
    · simp only [hi, decide_false, Bool.false_and]
  refine wpk _ ?_ rfl
  unfold tA
  have i7 : BitVec.signExtend 64 (7 : BitVec 32) = 7 := by decide
  xrun [ha, hx, ea_at, hs.rdi, e1, e2, e4, e5, rd, execShiftCl]
  rw [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (14 * c + r) % 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (14 * c + r) % 8 < 64 by omega),
    Nat.add_assoc]
  exact hw

theorem tB_ok {s : State} {v : Nat} (hv : v < 8192) (ha : s.gpr .rax &&& 0x1555 = BitVec.ofNat 64 v &&& 0x1555) :
    WP isa (.block tB) s fun t => (t.gpr .rax = BitVec.ofNat 64 (teethN v 0) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold tB
  have c1 : BitVec.signExtend 64 (5461 : BitVec 32) = 0x1555 := by decide
  have c2 : BitVec.signExtend 64 (4915 : BitVec 32) = 0x1333 := by decide
  have c3 : BitVec.signExtend 64 (3855 : BitVec 32) = 0x0F0F := by decide
  have c4 : BitVec.signExtend 64 (127 : BitVec 32) = 0x7F := by decide
  xrun [c1, c2, c3, c4]
  show cmp3 (cmp2 (cmp1 (s.gpr .rax &&& 0x1555))) = _
  rw [ha]
  exact compact_ok hv

/-- The teeth of digit `j`: comb `j % 37`'s in round `j / 37`. -/
theorem teeth_ok {s : State} (hs : Scr s base 8192) {d N j B : Nat} (hd : d + 8 * N ≤ 8192) (hN : 80 ≤ 8 * N) (hj : j < 74)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hB : wordsVal s.mem base d N = 2 ^ 64 * B) :
    WP isa (.block (teeth d)) s fun t => (t.gpr .rax = BitVec.ofNat 64 (teethN B (14 * (j % 37) + j / 37)) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rcx, .rdx] s t := by
  rw [teeth_eq, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (round_ok hj hb) fun a ⟨⟨ac, aa, am⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  refine WP.mono (tA_ok ha hd hN (B := B) (c := j % 37) (r := j / 37) (by omega) (by omega) aa ac (by rw [am]; exact hB)) fun b ⟨⟨b1, bm⟩, kb⟩ => ?_
  refine WP.mono (tB_ok (Nat.mod_lt _ (by decide)) b1) fun t ⟨⟨t1, tm⟩, kt⟩ => ⟨⟨?_, tm.trans (bm.trans am)⟩, (ka.trans (kb.mono (by decide))).trans (kt.mono (by decide))⟩
  rw [t1, ← teethN_low]

/-- The entry from 1 and the sign, from the teeth `t`. -/
theorem hb2_ok {s : State} {t : Nat} (ht : t < 128) (ha : s.gpr .rax = BitVec.ofNat 64 t) :
    WP isa (.block [.mov .rdx (.reg .rax), .shift .shr .rdx 6, .alu .sub .rdx (.imm 1), .mov .r9 (.reg .rdx), .alu .xor .rax (.reg .r9),
      .alu .and .rax (.imm 63), .alu .add .rax (.imm 1)]) s fun u => (u.gpr .rax = BitVec.ofNat 64 ((if t / 64 = 1 then t % 64 else 63 - t % 64) + 1) ∧
        u.gpr .r9 = sg (decide (t / 64 ≠ 1)) ∧ u.mem = s.mem) ∧ KeepRegs [.rax, .rdx, .r9] s u := by
  refine wpk _ ?_ rfl
  xrun [ha]
  rw [show BitVec.signExtend 64 (63 : BitVec 32) = 63 by decide]
  exact hb_ok t ht

/-- Digit `j`'s entry from 1 in `rax`, and `r9` all ones if its `y` is negated. -/
theorem hbooth_ok {s : State} (hs : Scr s base 8192) {d N j B : Nat} (hd : d + 8 * N ≤ 8192) (hN : 80 ≤ 8 * N) (hj : j < 74)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hB : wordsVal s.mem base d N = 2 ^ 64 * B) :
    WP isa (.block (hbooth d)) s fun t => (t.gpr .rax = BitVec.ofNat 64 (hIdx B 7 2 (j % 37) (j / 37) + 1) ∧
      t.gpr .r9 = sg (!hTop B 7 2 (j % 37) (j / 37)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx, .r9] s t := by
  unfold hbooth
  rw [WP.block_append_iff]
  refine WP.mono (teeth_ok hs hd hN hj hb hB) fun a ⟨⟨a1, am⟩, ka⟩ => ?_
  refine WP.mono (hb2_ok (teethN_lt B _) a1) fun t ⟨⟨t1, t9, tm⟩, kt⟩ => ⟨⟨?_, ?_, tm.trans am⟩, (ka.mono (by decide)).trans (kt.mono (by decide))⟩
  · rw [t1, teethN_eq]
    have hl := hLow_lt B 7 2 (j % 37) (j / 37)
    unfold hIdx
    generalize hLow B 7 2 (j % 37) (j / 37) = L at hl ⊢
    cases hTop B 7 2 (j % 37) (j / 37)
    · have e1 : (L + 64 * (false).toNat) / 64 = 0 := by simp only [Bool.toNat_false]; omega
      have e2 : (L + 64 * (false).toNat) % 64 = L := by simp only [Bool.toNat_false]; omega
      rw [e1, e2, ite_eq_right (by decide), ite_eq_right (by decide)]
    · have e1 : (L + 64 * (true).toNat) / 64 = 1 := by simp only [Bool.toNat_true]; omega
      have e2 : (L + 64 * (true).toNat) % 64 = L := by simp only [Bool.toNat_true]; omega
      rw [e1, e2, ite_eq_left rfl, ite_eq_left rfl]
  · rw [t9, teethN_eq]
    have hl := hLow_lt B 7 2 (j % 37) (j / 37)
    generalize hLow B 7 2 (j % 37) (j / 37) = L at hl ⊢
    cases hTop B 7 2 (j % 37) (j / 37)
    · have e1 : (L + 64 * (false).toNat) / 64 = 0 := by simp only [Bool.toNat_false]; omega
      rw [e1]; rfl
    · have e1 : (L + 64 * (true).toNat) / 64 = 1 := by simp only [Bool.toNat_true]; omega
      rw [e1]; rfl

theorem htab2_ok {s : State} {c : Nat} (hc : c < 37) (ha : s.gpr .rax = BitVec.ofNat 64 c) :
    WP isa (.block [.mov32 .rcx (.imm 9216), .mul .rcx, .leaSym .rdx "VG_P521_HCOMB", .alu .add .rdx (.reg .rax)]) s fun t =>
      (t.gpr .rdx = s.syms "VG_P521_HCOMB" + BitVec.ofNat 64 (9216 * c) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  xrun [ha]
  have e : (BitVec.ofNat 64 c).toNat * (BitVec.setWidth 64 (9216 : BitVec 32)).toNat = 9216 * c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]; rfl
  rw [e]
  rfl

/-- The digit's table: comb `j % 37`'s. -/
theorem htable_ok {s : State} {j : Nat} (hj : j < 74) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block HComb.table) s fun t => (t.gpr .rdx = s.syms "VG_P521_HCOMB" + BitVec.ofNat 64 (9216 * (j % 37)) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rcx, .rdx] s t := by
  unfold HComb.table
  rw [WP.block_append_iff]
  refine WP.mono_syms (round_ok hj hb) fun a ⟨⟨_, aa, am⟩, ka⟩ sa => ?_
  refine WP.mono (htab2_ok (by omega) aa) fun t ⟨⟨td, tm⟩, kt⟩ => ⟨⟨by rw [td, sa], tm.trans am⟩, ka.trans kt⟩

end

/-! ## The entries -/

/-- Comb `j % 37`'s entry of round `j / 37`, of `B`, signed; never zero. -/
def hdg (B : Nat) (xy : Nat → Nat → Fin p × Fin p) : Wide.Dig P521.Cv :=
  ⟨fun _ => false, fun j => ((xy (j % 37) (hIdx B 7 2 (j % 37) (j / 37))).1,
    sgn (!hTop B 7 2 (j % 37) (j / 37)) (xy (j % 37) (hIdx B 7 2 (j % 37) (j / 37))).2)⟩

section
variable {base T : Addr}

/-- What making an entry needs: the tables, and `B` after a word of zeros at `KD`. -/
structure HEnt (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (B : Nat) (s : State) : Prop where
  tab : TabS "VG_P521_HCOMB" 38 base T xy s
  dg : wordsVal s.mem base 3024 10 = 2 ^ 64 * B

theorem hpoint_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {j : Nat} (hj : j < 74)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa HComb.point.inline s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧ t.gpr .r12 = sg ((hdg B xy).z j) ∧
      ∃ x y, Holds 0 11 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ En (C := P521.Cv) (hdg B xy) 1 j x y := by
  have hs := hc.scr
  have hT := hI.tab
  have nw := hs.nowrap
  have he := hIdx_lt B 7 2 (j % 37) (j / 37)
  have he' : hIdx B 7 2 (j % 37) (j / 37) < 64 := he
  have e0 : HComb.point.inline = .seq (.block (hbooth KD ++ index ++ HComb.table)) (.seq select
    (.block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ (gEnt ++ signE)))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (hbooth_ok hs (N := 10) (by decide) (by omega) hj hb hI.dg) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  refine WP.mono_syms (index_ok (by omega) a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  rw [ite_eq_right (by omega), Nat.add_sub_cancel] at b8
  refine WP.mono (htable_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ => ?_
  have k0 : KeepRegs eR s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  refine WP.seq (WP.mono (select_ok hc' he' (by rw [kc.gpr _ (by decide)]; exact b8) cd (sub_in (by rw [k0.rd, k0.wr]; rw [sb, sa, hT.sym]; exact hT.rd) (by omega))
    fun i hi => by rw [sb, sa, hT.sym, Offset.add_add]; exact hT.far _ (by omega)) fun d ⟨kd, ud, wd⟩ => ?_)
  rw [sb, sa, hT.sym, m0] at wd
  have hd := hc'.of_keepRegs kd (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))]) d fun u =>
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 2880 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 EN).signExtend 64 = BitVec.ofNat 64 2880 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : KeepRegs eR s f := (k0.trans (kd.mono (by decide))).trans (kf.mono (by decide))
  have u1 : Unch base eW s.mem f.mem := by rw [fm, ← m0]; exact ud
  have hf := hc.next k1 (by decide) u1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 2880 := by rw [fd, hd.rdi]
  refine WP.mono (entry_ok hf (hT.val (j % 37) (by omega) _ he') (fun i hi => ?_) (b := !hTop B 7 2 (j % 37) (j / 37)) ?_ fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, x, y, H, hx, hy⟩ => ?_
  · have := wd i hi
    rw [← fm, Offset.add_add, ← Nat.add_assoc] at this
    rw [fd', Mont.word, off, Offset.add_add]
    exact this
  · rw [kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  · exact ⟨⟨fun r hr => by rw [gg]; exact k1.gpr r hr, gr.trans k1.rd, gw.trans k1.wr⟩, by rw [gm]; exact u1,
      by rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), b12]; rfl, x, y, H, hx, hy⟩

theorem hent_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} : EntOk (C := P521.Cv) par0 11 P521.Comb.geo base HComb.point.inline eW (HEnt base T xy B) 74 (hdg B xy) 1 where
  run _ _ hj r hI hb := hpoint_ok (cr_iff.2 r) hI hj hb
  keep s t h k hU hs := ⟨h.tab.next k hU (by decide) hs, (hU.wordsVal (by decide) (by omega)).trans h.dg⟩
  sep := by unfold Wide.Sep; decide

end

/-! ## The sums -/

section
variable {P : Point P521.Cv} {xy : Nat → Nat → Fin p × Fin p} {B : Nat}

/-- What the sums need: the group law, `a = -3`, the prime order, and the tables' entries `[hVal c e]P`. -/
structure HV (P : Point P521.Cv) (xy : Nat → Nat → Fin p × Fin p) : Prop where
  law : Law P521.Cv
  am3 : AM3 P521.Cv
  prime : PrimeOrder P521.Cv
  onP : onCurve P521.Cv P = true
  ne : P ≠ .infinity
  tab : ∀ c < 38, ∀ e < 64, zmul (hVal 7 2 c e) P = .affine (xy c e).1 (xy c e).2

/-- Round `h`'s sum up to comb `i`. -/
def hS (B : Nat) (P : Point P521.Cv) (h i : Nat) : Point P521.Cv := zmul (hRound B 7 2 (i + 1) h) P

theorem hdg_pt (v : HV P xy) {j : Nat} (hj : j < 74) :
    zmul (hDig B 7 2 (j % 37) (j / 37)) P = Point.affine ((hdg B xy).pt j).1 ((hdg B xy).pt j).2 := by
  rw [hDig_eq (by decide)]
  have e := v.tab (j % 37) (by omega) _ (hIdx_lt B 7 2 (j % 37) (j / 37))
  show _ = Point.affine _ (sgn (!hTop B 7 2 (j % 37) (j / 37)) _)
  cases hTop B 7 2 (j % 37) (j / 37)
  · rw [show ((if false = true then 1 else -1 : Int) * hVal 7 2 (j % 37) (hIdx B 7 2 (j % 37) (j / 37))) = -hVal 7 2 (j % 37) (hIdx B 7 2 (j % 37) (j / 37)) by simp,
      zmul_neg, e]
    rfl
  · rw [show ((if true = true then 1 else -1 : Int) * hVal 7 2 (j % 37) (hIdx B 7 2 (j % 37) (j / 37))) = hVal 7 2 (j % 37) (hIdx B 7 2 (j % 37) (j / 37)) by simp, e]
    rfl

theorem rep_aff (v : HV P xy) (x y : Fin p) : Rep P521.Cv x y 1 (.affine x y) := ⟨v.law.one_ne_zero, (Fin.mul_one x).symm, (Fin.mul_one y).symm⟩

theorem n518 : 2 ^ (37 * 7 * 2) ≤ P521.Cv.n := by decide +kernel

theorem nle {c : Nat} (hc : c ≤ 37) : 2 ^ (c * 7 * 2) ≤ P521.Cv.n :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) n518

/-- The additions of the loop. -/
theorem hchain : Chain (HV P xy) 36 37 (hdg B xy) (hS B P) := by
  intro v h hh i h1 hi A hA
  have jm : (i + 1 + h * 37) % 37 = i + 1 := by omega
  have jd : (i + 1 + h * 37) / 37 = h := by omega
  have he : Rep P521.Cv ((hdg B xy).pt (i + 1 + h * 37)).1 ((hdg B xy).pt (i + 1 + h * 37)).2 1 (zmul (hDig B 7 2 (i + 1) h) P) := by
    have := hdg_pt (B := B) v (j := i + 1 + h * 37) (by omega)
    rw [jm, jd] at this
    rw [this]; exact rep_aff v _ _
  exact hamb_next v.law v.am3 v.prime v.onP v.ne (c := i + 1) (by decide) (by decide) (nle (by omega)) (by omega) hA he

/-- The first additions, of comb 1's entries to comb 0's. -/
theorem hstart : HV P xy → ∀ h < 2, ∀ x y x' y' : Fin p, En (C := P521.Cv) (hdg B xy) 1 (h * 37) x y → En (C := P521.Cv) (hdg B xy) 1 (1 + h * 37) x' y' →
    SumQ ((hdg B xy).z (1 + h * 37)) ⟨x * 1, y * 1, 1⟩ (y' * 1 - y * 1) (x' * 1 - x * 1) (hS B P h 1) := by
  intro v h hh x y x' y' e e'
  have p0 := hdg_pt (B := B) v (j := h * 37) (by omega)
  have p1 := hdg_pt (B := B) v (j := 1 + h * 37) (by omega)
  rw [show h * 37 % 37 = 0 by omega, show h * 37 / 37 = h by omega, ← e.x, ← e.y] at p0
  rw [show (1 + h * 37) % 37 = 1 by omega, show (1 + h * 37) / 37 = h by omega, ← e'.x, ← e'.y] at p1
  have hA : InvJ P521.Cv (x * (1 : Fin p)) (y * (1 : Fin p)) 1 (zmul (hRound B 7 2 1 h) P) := by
    rw [show hRound B 7 2 1 h = hDig B 7 2 0 h by simp [hRound, isum], p0]; exact InvJ.affine v.law _ _
  have := hamb_next v.law v.am3 v.prime v.onP v.ne (c := 1) (A := ⟨x * (1 : Fin p), y * (1 : Fin p), 1⟩) (by decide) (by decide) (nle (by omega)) (by omega) hA (by rw [p1]; exact rep_aff v _ _)
  simp only [Fin.one_mul] at this
  exact this

/-! ## The scalar and the constants -/

section
variable {base : Addr}

/-- What the start writes. -/
def hiW : List (Nat × Nat) := [(2560, 272), (3024, 168)]

theorem c0_lt : c0 < 2 ^ 531 := by unfold c0; decide +kernel

theorem nc0_le : P521.Cv.n + c0 ≤ 2 ^ (64 * 9) := by unfold c0; decide +kernel

/-- `B = k + c₀` (below `2^576`) after a word of zeros at `KD`, `ρ = 1` at `RI`, the constants at `KC` and `r10`,
`rbx = 0`. -/
theorem hinit_ok {s : State} (hs : Scr s base 8192) : WP isa (.block HComb.init) s fun t => CR base t ∧ Wide.RhoM 11 3104 oneL base t.mem ∧
    t.gpr .rbx = 0 ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base hiW s.mem t.mem ∧
    ∃ B, wordsVal t.mem base 3024 10 = 2 ^ 64 * B ∧ (wordsVal s.mem base 2296 9 < P521.Cv.n → B = wordsVal s.mem base 2296 9 + c0) := by
  have hn := hs.nowrap
  unfold HComb.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zero_ok hs) fun a ⟨⟨az, Ua⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  have kl := wordsVal_lt a.mem base 2296 9
  refine WP.mono (addConst_ok ha (n := 9) (src := 2296) (dst := 3032) (c := c0) (by decide) (by decide) (by decide) (by decide)
    (by have := c0_lt; omega) (by have := c0_lt; omega)) fun b ⟨bv, kb, Ob⟩ => ?_
  have hb := ha.of_keepRegs kb (by decide)
  rw [Ua.wordsVal (by decide) (by omega)] at bv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hb (n := 11) (o := 3104) (x := 1) (by decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := hb.of_keepRegs kg (by decide)
  have Ug := Og.unch
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg (n := 34) (o := 2560) (x := knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hg.of_keepRegs kd (by decide)
  have Ud := Od'.unch
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have Ugd := Ug.trans Ud
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans
    (((kg.mono (by decide)).trans (kd.mono (by decide))).trans (ke.mono (by decide)))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact P521.kat_of dv, by rw [e10, hd.rdi]⟩, ?_, eb, K, ?_, ?_⟩
  · rw [em]; exact one_of ((Ud.wordsVal (by decide) (by omega)).trans gv)
  · rw [em]; exact ((Ua.trans Ob.unch).trans Ugd).cover (by decide)
  · have z : Mont.word e.mem base 3024 = 0 := by rw [em, Ugd.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az
    have w9 : wordsVal e.mem base 3032 9 = wordsVal b.mem base 3032 9 := by rw [em]; exact Ugd.wordsVal (by decide) (by omega)
    refine ⟨wordsVal b.mem base 3032 9, by rw [wordsVal, z, w9]; exact Nat.zero_add _, fun hk => ?_⟩
    rw [wordsVal_succ_top] at bv
    have h9 := nc0_le
    generalize (Mont.word b.mem base (3032 + 8 * 9)).toNat = w at bv
    generalize (2 : Nat) ^ (64 * 9) = X at bv h9
    rcases Nat.eq_zero_or_pos w with h0 | hp
    · subst h0; omega
    · have := Nat.le_mul_of_pos_right X hp
      omega

end

end

/-! ## The conversion of a sum -/

/-- The accumulator's elements `[ZZ, ZZZ, Y, X]` in slot `f` of 32 bytes. -/
def cvK (f : Nat) : List Ent := [⟨136 + 11 * f, 0, 1⟩, ⟨136 + 11 * f, 1, 1⟩, ⟨136 + 11 * f, 2, 2⟩, ⟨136 + 11 * f, 3, 4⟩]

/-- `[X, Y, ZZ, ZZ]` by `[ZZZ, ZZ, ZZZ, ZZZ]`. -/
def cvO : List Out := [⟨0, 0, t1 3⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 0⟩, ⟨0, 3, t1 0⟩, ⟨11, 0, t1 1⟩, ⟨11, 1, t1 0⟩, ⟨11, 2, t1 1⟩, ⟨11, 3, t1 1⟩]

def cvB (f : Nat) : List Blk := [.lin cvO (HComb.proj f), .mul]

theorem cvA : Run P521.par 11 11 [(4736, 544)] (cvK SA) (cvB SA) one4 := by decide +kernel
theorem cvE : Run P521.par 11 11 [(4736, 544)] (cvK SE) (cvB SE) one4 := by decide +kernel

section
variable {base : Addr}

/-- An element moved from slot `b` to slot `b'`. -/
theorem hd_move {m : Nat} [NeZero m] {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {n b b' k u : Nat} (hb : 32 ≤ b) (hb' : 32 ≤ b') {x : Fin m}
    (hw : ∀ j < n, Mont.word t.mem base (32 * (b' + j - 32) + 8 * k) = Mont.word s.mem base (32 * (b + j - 32) + 8 * k)) (h : Hd 0 n s ⟨b, k, u⟩ x) :
    Hd 0 n t ⟨b', k, u⟩ x := by
  have e : ∀ j < n, pl 0 t (b' + j) k = pl 0 s (b + j) k := fun j hj => by rw [pl_slot ht (by omega), pl_slot hs (by omega), hw j hj]
  refine ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, ?_⟩
  rw [← h.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- Round 1's sum, slot `SB` of 32 bytes, also in slot `SE`. -/
theorem keep1_ok {s : State} (hs : Scr s base 8192) {x : Nat → Fin p} (H : Holds 0 11 s (cvK SB) x) :
    WP isa (.block keep1) s fun t => Holds 0 11 t (cvK SE) x ∧ KeepRegs [.rax] s t ∧ Outside base 3328 352 s.mem t.mem := by
  have hn := hs.nowrap
  refine WP.mono (copy_ok 44 hs (o := 3328) (a := 4032) (by decide) (by decide) (by decide)) fun t ⟨tv, kt, Ot⟩ => ⟨fun i hi => ?_, kt, Ot⟩
  have ew : ∀ w < 44, Mont.word t.mem base (3328 + 8 * w) = Mont.word s.mem base (4032 + 8 * w) := fun w hw =>
    BitVec.eq_of_toNat_eq (by rw [uword (n := 44) (by omega), uword (n := 44) (by omega), tv])
  have hi : i < 4 := hi
  have ht : t.gpr .rdi = base := by rw [kt.gpr _ (by decide)]; exact hs.rdi
  have mv (k : Nat) (hk : k < 4) (u : Nat) (h : Hd 0 11 s ⟨158, k, u⟩ (x k)) : Hd 0 11 t ⟨136 + 11 * SE, k, u⟩ (x k) := by
    refine hd_move hs.rdi ht (by decide) (by unfold SE; omega) (fun j hj => ?_) h
    have := ew (4 * j + k) (by omega)
    rw [show 32 * (136 + 11 * SE + j - 32) + 8 * k = 3328 + 8 * (4 * j + k) by unfold SE; omega,
      show 32 * (158 + j - 32) + 8 * k = 4032 + 8 * (4 * j + k) by omega]
    exact this
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact mv 0 (by decide) 1 (H 0 (by decide))
  · exact mv 1 (by decide) 1 (H 1 (by decide))
  · exact mv 2 (by decide) 2 (H 2 (by decide))
  · exact mv 3 (by decide) 4 (H 3 (by decide))

end

section
variable {base : Addr}

/-- The projective coordinates of `A`, by the elements of slot `f`. -/
def pjX (A : J3 p) (i : Nat) : Fin p := if i = 0 then A.X * (A.Z * A.Z * A.Z) else if i = 1 then A.Y * (A.Z * A.Z) else A.Z * A.Z * (A.Z * A.Z * A.Z)

theorem cv_val (A : J3 p) (f : Nat) : ∀ i < 4, seqX (cX 1 A 0 0 0 0) (cvB f) i = pjX A i := fun i hi => by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [cvB, seqX, Blk.val, outX, cvO, t1, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_false, Nat.reduceLT, ite_true, ite_false,
      Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul, Fin.mul_one, cX, pjX, Nat.reduceEqDiff]

/-- A sum in projective coordinates. -/
theorem conv_ok {s : State} (hc : CR base s) {f : Nat} (r : Run P521.par 11 11 [(4736, 544)] (cvK f) (cvB f) one4) {A : J3 p}
    (H : Holds 0 11 s (cvK f) (cX 1 A 0 0 0 0)) :
    WP isa (.seq (.block (HComb.proj f)) (.block (car2I ++ mulI))) s fun t => CR base t ∧ KeepRegs [] s t ∧ Unch base [(3680, 1600)] s.mem t.mem ∧
      Holds 0 11 t one4 (pjX A) := by
  have h1 := run_ok P521.fld.prods (by decide) r (hc.ctx.zs (by decide) (by decide)) H (y := pjX A) (cv_val A f)
  refine WP.mono h1 fun t ⟨vt, _, Ht⟩ => ?_
  have hm := vt.mem
  rw [hc.scr.rdi] at hm
  have k : KeepRegs [] s t := ⟨fun _ _ => by rw [← vt.eq]; rfl, by rw [← vt.eq]; rfl, by rw [← vt.eq]; rfl⟩
  exact ⟨hc.next k (by decide) hm (by decide), k, hm, Ht⟩

end

section
variable {base T : Addr} {P : Point P521.Cv} {xy : Nat → Nat → Fin p × Fin p} {B : Nat}

/-- The two rounds' sums of combs 0 to 36. -/
theorem hloop_ok {s : State} (r : Rd P521.par0 P521.Comb.geo base s) (hI : HEnt base T xy B s) (hr : Wide.RhoM 11 3104 oneL base s.mem)
    (hb : s.gpr .rbx = 0) :
    WP isa (.seq (.seq (pair 11 SLOTS 37 HComb.point.inline ST) (.block [.alu .add .rbx (.imm 1)]))
      (.seq (.seq (pair 11 SLOTS 37 HComb.point.inline) (.block (start1 11 SLOTS ++ rhoZ 11 RI ++ start2 11 SLOTS)))
        (.loop (stepD 11 SLOTS 36 HComb.point P521.Comb.mul8 37).inline .ne))) s
      (Wide.LI (HV P xy) P521.par0 11 136 P521.Comb.geo base eW (HEnt base T xy B) 36 (hS B P) 1 s 37) := by
  have hd : Wide.Dr 11 3104 P521.Comb.geo := by constructor <;> decide
  refine Wide.all2_ok P521.Comb.wok (by decide) (mul8 := P521.Comb.mul8) rfl hent_ok (by decide) (by decide) (by decide) hchain hstart
    (fun t x y x' y' rt Ut h1 h2 => Wide.start_ok P521.Comb.wok P521.Comb.stok rfl (by decide) hd P521.Comb.one_l rfl rt (fun i hi => ?_) h1 h2) r hI hb
  rw [Ut.word (fun w hw => ?_) (by omega)]
  · exact hr i hi
  · simp only [Wide.lW, eW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have : i < 11 := hi
    have gk : P521.Comb.geo.k = 2560 := rfl
    have gw : P521.Comb.geo.w = 3328 := rfl
    have gl : P521.Comb.geo.l = 1952 := rfl
    rcases hw with rfl | rfl | rfl | rfl <;> (dsimp only; omega)

end

section
variable {base : Addr}

/-- The two accumulators in slots of 32 bytes: round 0's in `SA`, round 1's in `SE`. -/
theorem psplit_ok {s : State} (r : Rd P521.par0 P521.Comb.geo base s) {A : Nat → J3 p} {R P' x y : Nat → Fin p}
    (hH : ∀ h < 2, Holds 0 11 (Wide.view P521.Comb.geo base h s) (cK 11 136) (cX 1 (A h) (R h) (P' h) (x h) (y h))) :
    WP isa (.block (part2 11 SLOTS SLOTS ++ keep1)) s fun t => CR base t ∧ KeepRegs [.rax] s t ∧ Unch base [(3328, 3904)] s.mem t.mem ∧
      Holds 0 11 t (cvK SA) (cX 1 (A 0) 0 0 0 0) ∧ Holds 0 11 t (cvK SE) (cX 1 (A 1) 0 0 0 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (Wide.part_ok P521.Comb.wok P521.Comb.sok (by decide) r hH) fun a ⟨⟨ka, Ua⟩, Ha⟩ => ?_
  have ca : CR base a := (cr_iff.2 r).next ka (by decide) Ua (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> decide)
  have HA : Holds 0 11 a (cvK SA) (cX 1 (A 0) 0 0 0 0) := fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact Ha 0 (by decide)
    · exact Ha 1 (by decide)
    · exact Ha 2 (by decide)
    · exact Ha 3 (by decide)
  have HB : Holds 0 11 a (cvK SB) (cX 1 (A 1) 0 0 0 0) := fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact Ha 4 (by decide)
    · exact Ha 5 (by decide)
    · exact Ha 6 (by decide)
    · exact Ha 7 (by decide)
  refine WP.mono (keep1_ok ca.scr HB) fun t ⟨Ht, kt, Ot⟩ => ?_
  have ct : CR base t := ca.next kt (by decide) Ot.unch (by intro w hw; simp at hw; subst hw; decide)
  refine ⟨ct, (ka.mono (by decide)).trans kt, (Ua.trans Ot.unch).cover (by decide), fun i hi => ?_, Ht⟩
  have hi : i < 4 := hi
  refine hd_unch ca.scr.rdi ct.scr.rdi Ot.unch ⟨?_, ?_, ?_⟩ (fun w hw j hj => ?_) (HA i hi)
  all_goals rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  all_goals simp only [cvK, SA, List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton] at *
  all_goals (try subst hw) <;> omega

end

section
variable {base : Addr}

theorem r10_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC))]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2560 ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 KC).signExtend 64 = BitVec.ofNat 64 2560 := by decide
  xrun [i1]

/-- What the conversions write. -/
def cvW : List (Nat × Nat) := [(1072, 288), (1992, 144), (2224, 72), (3680, 1600), (7232, 216)]

/-- Both rounds' sums, twice their projective coordinates in Montgomery's form: round 0's at `7232`, `7304` and `7376`,
round 1's at `RX`, `RY` and `RZ`. -/
theorem hconv_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {A0 A1 : J3 p}
    (H0 : Holds 0 11 s (cvK SA) (cX 1 A0 0 0 0 0)) (H1 : Holds 0 11 s (cvK SE) (cX 1 A1 0 0 0 0)) :
    WP isa (.seq (.seq (.block (HComb.proj SA)) (.block (car2I ++ mulI))) (.seq (toW M).inline
      (.seq (.block (Impl.Weierstrass.X86_64.copy 9 7232 RX ++ Impl.Weierstrass.X86_64.copy 9 (7232 + 72) RY ++ Impl.Weierstrass.X86_64.copy 9 (7232 + 144) RZ ++
        ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC))] : List Instr) ++ HComb.proj SE))
        (.seq (.block (car2I ++ mulI)) (toW M).inline)))) s fun t =>
      Scr t base 8192 ∧ KeepRegs (invClob 9) s t ∧ Unch base cvW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [1072, 1144, 1216, 7232, 7304, 7376], wordsVal t.mem base a 9 < p) ∧
      tm base t.mem 7232 = 2 * pjX A0 0 ∧ tm base t.mem 7304 = 2 * pjX A0 1 ∧ tm base t.mem 7376 = 2 * pjX A0 2 ∧
      tm base t.mem 1072 = 2 * pjX A1 0 ∧ tm base t.mem 1144 = 2 * pjX A1 1 ∧ tm base t.mem 1216 = 2 * pjX A1 2 := by
  have nw := hc.scr.nowrap
  refine WP.seq (WP.mono (conv_ok hc cvA H0) fun c ⟨cc, kc, Uc, Hc⟩ => ?_)
  refine WP.seq (WP.mono (toW_ok h cc.scr (hM.unch Uc (by rw [h.n, h.mo]; decide) nw) (cc.ctx.zs (by decide) (by decide)) (by decide) Hc)
    fun e ⟨Fe, Me, le, ex, ey, ez⟩ => ?_)
  have Ue := Fe.unch
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copy_ok 9 Fe.scr (o := 7232) (a := 1072) (by decide) (by decide) (by decide)) fun f1 ⟨v1, k1, O1⟩ => ?_
  have s1 := Fe.scr.of_keepRegs k1 (by decide)
  refine WP.mono (copy_ok 9 s1 (o := 7232 + 72) (a := 1144) (by decide) (by decide) (by decide)) fun f2 ⟨v2, k2, O2⟩ => ?_
  have s2 := s1.of_keepRegs k2 (by decide)
  refine WP.mono (copy_ok 9 s2 (o := 7232 + 144) (a := 1216) (by decide) (by decide) (by decide)) fun f3 ⟨v3, k3, O3⟩ => ?_
  have s3 := s2.of_keepRegs k3 (by decide)
  refine WP.mono (r10_ok f3) fun f4 ⟨⟨f10, fm⟩, k4⟩ => ?_
  have s4 := s3.of_keepRegs k4 (by decide)
  have Uef : Unch base [(7232, 216)] e.mem f4.mem := by
    rw [fm]; exact ((O1.unch.trans O2.unch).trans O3.unch).cover (by decide)
  have Ucf : Unch base [(1072, 288), (1992, 144), (2224, 72), (3680, 1600), (7232, 216)] c.mem f4.mem := (Ue.trans Uef).cover (by decide)
  have cf : CR base f4 := ⟨s4, cc.kok.unch Ucf (by decide), by rw [f10, s3.rdi]⟩
  have Usf : Unch base cvW s.mem f4.mem := (Uc.trans Ucf).cover (by decide)
  have H1' : Holds 0 11 f4 (cvK SE) (cX 1 A1 0 0 0 0) := fun i hi => by
    have hi : i < 4 := hi
    refine hd_unch hc.scr.rdi cf.scr.rdi Usf ⟨?_, ?_, ?_⟩ (fun w hw j hj => ?_) (H1 i hi)
    all_goals rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    all_goals simp only [cvK, SE, cvW, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at *
    all_goals (try rcases hw with rfl | rfl | rfl | rfl | rfl) <;> omega
  refine WP.mono (WP.seq_iff.1 (conv_ok cf cvE H1')) fun u hu => WP.seq_iff.2 (WP.mono hu fun g ⟨cg, kg, Ug, Hg⟩ => ?_)
  refine WP.mono (toW_ok h cg.scr (hM.unch (show Unch base cvW s.mem g.mem from (Usf.trans Ug).cover (by decide)) (by rw [h.n, h.mo]; decide) nw) (cg.ctx.zs (by decide) (by decide)) (by decide) Hg)
    fun t ⟨Ft, Mt, lt, tx, ty, tz⟩ => ?_
  have Ugt : Unch base [(1072, 288), (1992, 144), (2224, 72), (3680, 1600)] f4.mem t.mem := (Ug.trans Ft.unch).cover (by decide)
  have U0 : Unch base cvW s.mem t.mem := (Usf.trans Ugt).cover (by decide)
  -- round 0's sum, kept at `7232`
  have w (o a : Nat) (ho : o = 7232 ∨ o = 7304 ∨ o = 7376) (hv : wordsVal f4.mem base o 9 = wordsVal e.mem base a 9) : wordsVal t.mem base o 9 = wordsVal e.mem base a 9 :=
    (Ugt.wordsVal (by rcases ho with rfl | rfl | rfl <;> decide) (by omega)).trans hv
  have w1 : wordsVal t.mem base 7232 9 = wordsVal e.mem base 1072 9 := w _ _ (Or.inl rfl) (by
    rw [fm, O3.wordsVal (by decide) (by omega), O2.wordsVal (by decide) (by omega)]; exact v1)
  have w2 : wordsVal t.mem base 7304 9 = wordsVal e.mem base 1144 9 := w _ _ (Or.inr (Or.inl rfl)) (by
    rw [fm, O3.wordsVal (by decide) (by omega)]; exact v2.trans (O1.wordsVal (by decide) (by omega)))
  have w3 : wordsVal t.mem base 7376 9 = wordsVal e.mem base 1216 9 := w _ _ (Or.inr (Or.inr rfl)) (by
    rw [fm]; exact v3.trans ((O2.wordsVal (by decide) (by omega)).trans (O1.wordsVal (by decide) (by omega))))
  have kst : KeepRegs (invClob 9) s t := ((((kc.mono (by decide)).trans Fe.keep).trans
    (((k1.mono (by decide)).trans (k2.mono (by decide))).trans ((k3.mono (by decide)).trans (k4.mono (by decide))))).trans (kg.mono (by decide))).trans Ft.keep
  refine ⟨Ft.scr, kst, U0, Mt, ?_, by unfold tm; rw [w1]; exact ex, by unfold tm; rw [w2]; exact ey, by unfold tm; rw [w3]; exact ez, tx, ty, tz⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨lt _ (by simp), lt _ (by simp), lt _ (by simp), by rw [w1]; exact le _ (by simp), by rw [w2]; exact le _ (by simp), by rw [w3]; exact le _ (by simp)⟩

end

section
variable {base T : Addr} {P : Point P521.Cv} {xy : Nat → Nat → Fin p × Fin p}

theorem seq3 {A B L R : Prog isa} {s : State} {Q Q' : State → Prop} (h : WP isa (.seq A (.seq B L)) s Q') (k : ∀ t, Q' t → WP isa R t Q) :
    WP isa (.seq A (.seq B (.seq L R))) s Q := by
  rw [WP.seq_iff] at h ⊢
  refine WP.mono h fun t ht => ?_
  rw [WP.seq_iff] at ht ⊢
  refine WP.mono ht fun u hu => ?_
  rw [WP.seq_iff]
  exact WP.mono hu k

/-- What the comb writes. -/
def hfW : List (Nat × Nat) := [(1072, 288), (1992, 144), (2224, 72), (2560, 304), (2880, 144), (3024, 168), (3328, 3904), (7232, 576)]


/-- `[k]G`'s incomplete part (`HComb.comb`): with `B = k + c₀`, after a word of zeros at `KD`, each round's sum of combs
0 to 36, twice its projective coordinates in Montgomery's form, round 0's at `7232`, `7304` and `7376` and round 1's at
`RX`, `RY` and `RZ`. -/
theorem hcomb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base)
    (hT : TabS "VG_P521_HCOMB" 38 base T xy s) (h2 : (2 : Fe P521.Cv) ≠ 0) :
    WP isa (HComb.comb M 7232).inline s fun t => Scr t base 8192 ∧ KeepRegs (invClob 9 ++ ([.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .rbx] : List Reg)) s t ∧
      Unch base hfW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216, 7232, 7304, 7376], wordsVal t.mem base a 9 < p) ∧
      ∃ B, wordsVal t.mem base 3024 10 = 2 ^ 64 * B ∧ (wordsVal s.mem base 2296 9 < P521.Cv.n → B = wordsVal s.mem base 2296 9 + c0) ∧
        (HV P xy → Rep P521.Cv (tm base t.mem 7232) (tm base t.mem 7304) (tm base t.mem 7376) (zmul (hRound B 7 2 37 0) P) ∧
          Rep P521.Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (zmul (hRound B 7 2 37 1) P)) := by
  have nw := hs.nowrap
  rw [show (HComb.comb M 7232).inline = .seq (.block HComb.init)
    (.seq (.seq (pair 11 SLOTS 37 HComb.point.inline ST) (.block [.alu .add .rbx (.imm 1)]))
      (.seq (.seq (pair 11 SLOTS 37 HComb.point.inline) (.block (start1 11 SLOTS ++ rhoZ 11 RI ++ start2 11 SLOTS)))
        (.seq (.loop (stepD 11 SLOTS 36 HComb.point P521.Comb.mul8 37).inline .ne)
          (.seq (.block (part2 11 SLOTS SLOTS ++ keep1 ++ HComb.proj SA)) (.seq (.block (car2I ++ mulI)) (.seq (toW M).inline
            (.seq (.block (Impl.Weierstrass.X86_64.copy 9 7232 RX ++ Impl.Weierstrass.X86_64.copy 9 (7232 + 72) RY ++
              Impl.Weierstrass.X86_64.copy 9 (7232 + 144) RZ ++ ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC))] : List Instr) ++
                HComb.proj SE)) (.seq (.block (car2I ++ mulI)) (toW M).inline)))))))) from rfl]
  refine WP.seq (WP.mono_syms (hinit_ok hs) fun a ⟨ca, Ra, ab, ka, Ua, B, dB, hB⟩ sa => ?_)
  have Ta := hT.next ka Ua (by decide) sa
  refine seq3 (hloop_ok (P := P) (cr_iff.1 ca) ⟨Ta, dB⟩ Ra ab) fun d L => ?_
  obtain ⟨z, A, R, P', x, y, HA, _, hA⟩ := L.acc
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (psplit_ok L.rdy HA) fun e ⟨ce, ke, Ue, H0, H1⟩ => ?_
  have Ude : Unch base hfW a.mem e.mem := (L.unch.trans Ue).cover (by decide)
  have Use : Unch base hfW s.mem e.mem := (Ua.trans Ude).cover (by decide)
  have hc := hconv_ok h ce (hM.unch Use (by rw [h.n, h.mo]; decide) nw) H0 H1
  rw [WP.seq_iff, WP.seq_iff] at hc
  refine WP.mono hc fun u hu => WP.seq_iff.2 (WP.mono hu fun v hv => WP.mono hv fun t ⟨st, kt, Ut, Mt, lt, t0, t1, t2, t3, t4, t5⟩ => ?_)
  have Ust : Unch base hfW s.mem t.mem := (Use.trans Ut).cover (by decide)
  refine ⟨st, ?_, Ust, Mt, lt, B, ?_, hB, fun v => ?_⟩
  · exact (((ka.mono (by decide)).trans (L.keep.mono (by decide))).trans (ke.mono (by decide))).trans (kt.mono (by decide))
  · rw [((L.unch.trans Ue).trans Ut).wordsVal (by decide) (by omega)]
    exact dB
  · have I := hA rfl v
    simp only [pjX, ite_true, Nat.one_ne_zero, ite_false, Nat.reduceEqDiff] at t0 t1 t2 t3 t4 t5
    exact ⟨out_rep (c := (2 : Fin p)) v.law h2 (I 0 (by decide)) (hamb_ne_inf v.law v.prime v.onP v.ne (by decide) (by decide) (by decide) (nle (c := 37) (Nat.le_refl _)) B 0) t0 t1 t2,
      out_rep (c := (2 : Fin p)) v.law h2 (I 1 (by decide)) (hamb_ne_inf v.law v.prime v.onP v.ne (by decide) (by decide) (by decide) (nle (c := 37) (Nat.le_refl _)) B 1) t3 t4 t5⟩

end

end VG.Proof.Fe48.X86_64.P521.HComb
