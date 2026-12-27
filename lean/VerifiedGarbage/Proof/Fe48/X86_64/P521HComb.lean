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
import VerifiedGarbage.Proof.Framework.X86_64.Syms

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
open VG.Proof.Fe48.X86_64.P521.Comb (geo CR cr_iff wok sok stok oneL one_l one_of eW mul1 mul1')
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)
open VG.Impl.Fe48.X86_64.P521.Comb (EN KD KC RI E4 mul8)

attribute [local irreducible] VG.Spec.P521.p

/-! ## The digits -/

/-- The window of digit `j`: the bit `12 (j mod 44) + j / 44`. -/
def dOff (j : Nat) : Nat := 12 * (j % 44) + j / 44

theorem d1_ok {s : State} {j : Nat} (hj : j < 88) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.mov .rax (.reg .rbx), .alu .sub .rax (.imm 44), .alu .sbb .rcx (.reg .rcx), .mov .rdx (.reg .rcx),
      .alu .add .rdx (.imm 1), .alu .and .rcx (.imm 44), .alu .add .rax (.reg .rcx),
      .mov .rcx (.reg .rax), .shift .shl .rcx 1, .alu .add .rcx (.reg .rax), .shift .shl .rcx 2, .alu .add .rcx (.reg .rdx)]) s fun t =>
      (t.gpr .rcx = BitVec.ofNat 64 (dOff j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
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

theorem d2_ok {s : State} {base : Addr} (hs : Scr s base 8192) {B j : Nat} (hj : j < 88) (hc : s.gpr .rcx = BitVec.ofNat 64 (dOff j))
    (hB : wordsVal s.mem base KD 10 = B) :
    WP isa (.block [.mov .rdx (.reg .rcx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx KD)),
      .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 0x555)]) s fun t =>
      (t.gpr .rax = BitVec.ofNat 64 (B / 2 ^ dOff j % 4096 &&& 0x555) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  have ho : dOff j ≤ 12 * 43 + 1 := by unfold dOff; omega
  have r := in_rd hs (d := KD + dOff j / 8) (n := 8) (by unfold KD; omega) (by decide)
  have u := uword (m := s.mem) (base := base) (d := KD) (b := dOff j / 8) (n := 10) (by omega)
  rw [hB] at u
  have e3 : ∀ j < 88, (BitVec.ofNat 64 (dOff j)) >>> 3 = BitVec.ofNat 64 (dOff j / 8) ∧ BitVec.ofNat 64 (dOff j) &&& 7 = BitVec.ofNat 64 (dOff j % 8) := by
    decide +kernel
  obtain ⟨e3', e2'⟩ := e3 j hj
  have e3 : ∀ (a : BitVec 64), a + base + BitVec.ofNat 64 KD = base + (a + BitVec.ofNat 64 KD) := fun a => by rw [BitVec.add_comm a, BitVec.add_assoc]
  have e4 : BitVec.ofNat 64 (dOff j / 8) + BitVec.ofNat 64 KD = BitVec.ofNat 64 (KD + dOff j / 8) := by rw [← BitVec.ofNat_add, Nat.add_comm]
  have hv : word s.mem base (KD + dOff j / 8) >>> (dOff j % 8) &&& 0x555 = BitVec.ofNat 64 (B / 2 ^ dOff j % 4096 &&& 0x555) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, u, Nat.shiftRight_eq_div_pow, show (0x555 : BitVec 64).toNat = 0x555 from rfl,
      BitVec.toNat_ofNat, win_eq B _ _ (Nat.mod_lt _ (by decide)), show 8 * (dOff j / 8) + dOff j % 8 = dOff j by omega,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (7 : BitVec 32) = 7 := by decide
  have e7 : BitVec.signExtend 64 (0x555 : BitVec 32) = 0x555 := by decide
  xrun [ea_at, hs.rdi, hc, e3, e4, r, execShiftCl, e6, e7, e2', e3']
  rw [← hv, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (a := dOff j % 8) (by omega)]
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
  refine WP.mono (d3_ok (w := B / 2 ^ dOff j % 4096) (Nat.mod_lt _ (by decide)) b1) fun t ⟨⟨t1, t9, tm⟩, kt⟩ => ?_
  obtain ⟨i1, i2⟩ := idx_w B (j % 44) (j / 44)
  refine ⟨⟨by rw [t1, i1]; rfl, by rw [t9, i2]; rfl, tm.trans (bm.trans am)⟩, (ka.mono (by decide)).trans ((kb.mono (by decide)).trans (kt.mono (by decide)))⟩

/-! ## The entries -/

section
variable {base : Addr}

/-- A column of the entry that the low bits choose. -/
theorem sel2_ok {s : State} (hs : Scr s base 8192) {e c : Nat} (hc : c ≤ 80) (hd : s.gpr .rdx = base + BitVec.ofNat 64 7232) (hM : Msk 10 5 e s) :
    WP isa (.block (tree 144 10 2 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(2880 + c, 64)] s.mem t.mem ∧ Msk 10 5 e t) ∧
      ∀ k < 8, word t.mem base (2880 + c + 8 * k) = word s.mem base (7232 + (e % 4 * 144 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := 2880 + c) (e := e) (A := base + BitVec.ofNat 64 7232) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]; rfl) hd (hM.lo (a := 2) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 3) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3; omega⟩

theorem select_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 32) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 4608) (hT : Far base T 4608) :
    WP isa HComb.select s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(2880, 144), (7232, 576)] s.mem t.mem ∧
      ∀ i < 18, word t.mem base (2880 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (144 * e + 8 * i)) 64 := by
  unfold HComb.select
  refine WP.seq (WP.mono (rowsN_ok (nb := 5) (a := 2) (c := 9) (d := 7232) (by decide) (by decide) (by decide) (by decide) hs he h8 hd hr hT) fun t ⟨kt, ut, mt, vt⟩ => ?_)
  have ht := hs.of_keepRegs kt (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E4))]) t fun u =>
      (u.gpr .rdx = t.gpr .rdi + BitVec.ofNat 64 7232 ∧ u.mem = t.mem) ∧ KeepRegs [.rdx] t u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E4).signExtend 64 = BitVec.ofNat 64 7232 := by decide
    xrun [i1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl h3) fun u ⟨⟨⟨ud, um⟩, ku⟩, zu⟩ => ?_
  have hu := ht.of_keepRegs ku (by decide)
  have mu : Msk 10 5 e u := mt.keep (a := 0) (b := 0) (fun r _ _ i _ => zu _ _) (by decide) (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hu (c := 0) (by decide) (by rw [ud, ht.rdi]) mu) fun v ⟨⟨kv, uv, mv⟩, wv⟩ => ?_
  have hv := hu.of_keepRegs kv (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hv (c := 64) (by decide) (by rw [kv.gpr _ (by decide), ud, ht.rdi]) mv) fun w ⟨⟨kw, uw, mw⟩, ww⟩ => ?_
  have hw := hv.of_keepRegs kw (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hw (c := 80) (by decide) (by rw [kw.gpr _ (by decide), kv.gpr _ (by decide), ud, ht.rdi]) mw) fun x ⟨⟨kx, ux, _⟩, wx⟩ => ?_
  refine WP.mono (vz_ok x) fun y ⟨ym, ky⟩ => ?_
  have nw := hs.nowrap
  refine ⟨((((kt.trans (ku.mono (by decide))).trans (kv.mono (by decide))).trans (kw.mono (by decide))).trans (kx.mono (by decide))).trans (ky.mono (by decide)), ?_, fun i hi => ?_⟩
  · rw [ym]
    refine ((((um ▸ ut).trans uv).trans uw).trans ux).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), by decide, by decide⟩
    all_goals exact ⟨_, List.mem_cons_self, by decide, by decide⟩
  · have key (i : Nat) (hi : i < 18) : word u.mem base (7232 + (e % 4 * 144 + 8 * i)) = s.mem.readW (T + BitVec.ofNat 64 (144 * e + 8 * i)) 64 := by
      rw [um, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega, vt _ (by omega)]
      congr 3; omega
    have kv (m : Nat) (hm : m < 72) : word v.mem base (7232 + 8 * m) = word u.mem base (7232 + 8 * m) :=
      uv.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    have kw (m : Nat) (hm : m < 72) : word w.mem base (7232 + 8 * m) = word v.mem base (7232 + 8 * m) :=
      uw.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    rw [ym, ← key i hi, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega]
    by_cases h : 10 ≤ i
    · have := wx (i - 10) (by omega)
      rw [show 2880 + 80 + 8 * (i - 10) = 2880 + 8 * i by omega, show e % 4 * 144 + 80 + 8 * (i - 10) = 8 * (e % 4 * 18 + i) by omega] at this
      rw [this, kw _ (by omega), kv _ (by omega)]
    · rw [ux.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      by_cases h8 : 8 ≤ i
      · have := ww (i - 8) (by omega)
        rw [show 2880 + 64 + 8 * (i - 8) = 2880 + 8 * i by omega, show e % 4 * 144 + 64 + 8 * (i - 8) = 8 * (e % 4 * 18 + i) by omega] at this
        rw [this, kv _ (by omega)]
      · rw [uw.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
        have := wv i (by omega)
        rw [Nat.add_zero, Nat.add_zero, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega] at this
        exact this

/-- The digit's comb's table. -/
theorem table_ok {s : State} {j : Nat} (hj : j < 88) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block HComb.table) s fun t => (t.gpr .rdx = s.syms "VG_P521_HCOMB6" + BitVec.ofNat 64 (4608 * (j % 44)) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold HComb.table
  xrun [hb]
  have e : ∀ j < 88, (BitVec.ofNat 64 j - BitVec.signExtend 64 (44 : BitVec 32) + (0#64 - BitVec.setWidth 64 (BitVec.ofBool (decide ((BitVec.ofNat 64 j).toNat <
      (BitVec.signExtend 64 (44 : BitVec 32)).toNat))) &&& BitVec.signExtend 64 (44 : BitVec 32))).toNat * (BitVec.setWidth 64 (4608 : BitVec 32)).toNat =
      4608 * (j % 44) := by decide +kernel
  rw [e j hj]
  rfl
end

section
variable {base T : Addr}

/-- The tables: entry `e` of comb `c` is `xy c e`. -/
structure HTab (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P521_HCOMB6" = T
  rd : InRegions (s.rd ++ s.wr) T 202752
  far : Far base T 202752
  val : ∀ c < 44, ∀ e < 32, (wordsVal s.mem T (4608 * c + 144 * e) 9 < p ∧ wordsVal s.mem T (4608 * c + 144 * e + 72) 9 < p) ∧
    xy c e = (toM p (2 ^ (64 * 9)) (wordsVal s.mem T (4608 * c + 144 * e) 9), toM p (2 ^ (64 * 9)) (wordsVal s.mem T (4608 * c + 144 * e + 72) 9))

theorem HTab.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : HTab base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {a n : Nat} (ha : a + 8 * n ≤ 202752) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem HTab.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : HTab base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hs : t.syms = s.syms) : HTab base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩

/-- Digit `j`'s point: comb `j mod 44`'s entry of round `j / 44`, negated where its top tooth is clear. -/
def hpt (xy : Nat → Nat → Fin p × Fin p) (B j : Nat) : Fin p × Fin p :=
  ((xy (j % 44) (hIdx B 6 2 (j % 44) (j / 44))).1, sgn (!hTop B 6 2 (j % 44) (j / 44)) (xy (j % 44) (hIdx B 6 2 (j % 44) (j / 44))).2)

/-- What making an entry needs: the tables, and `B` at `KD`. -/
structure HEnt (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (B : Nat) (s : State) : Prop where
  tab : HTab base T xy s
  dg : wordsVal s.mem base 3024 10 = B

/-- The vector of the entry at `rdx`, from the table's words at `a`. -/
theorem entryA_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) {j e a : Nat} {m : Mem} {T : Addr}
    (tv : (wordsVal m T a 9 < p ∧ wordsVal m T (a + 72) 9 < p) ∧
      xy j e = (toM p (2 ^ (64 * 9)) (wordsVal m T a 9), toM p (2 ^ (64 * 9)) (wordsVal m T (a + 72) 9)))
    (hw : ∀ i < 18, word s.mem (s.gpr .rdx) (8 * i) = word m T (a + 8 * i)) {b : Bool} (h9 : s.gpr .r9 = sg b)
    (hr : ∀ o, o + 8 ≤ 144 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) : WP isa (.block (gEnt ++ signE)) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      ∃ x y, Holds 0 11 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ x * 1 = (xy j e).1 ∧ y * 1 = sgn b (xy j e).2 := by
  have wv (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal s.mem (s.gpr .rdx) (8 * o) 9 = wordsVal m T (a + 8 * o) 9 :=
    words_eq 9 _ _ fun i hi => by
      have := hw (o + i) (by omega)
      rwa [Nat.mul_add, ← Nat.add_assoc] at this
  have w0 : wordsVal s.mem (s.gpr .rdx) 0 9 = wordsVal m T a 9 := wv 0 (Or.inl rfl)
  have w1 : wordsVal s.mem (s.gpr .rdx) 72 9 = wordsVal m T (a + 72) 9 := wv 9 (Or.inr rfl)
  rw [WP.block_append_iff]
  refine WP.mono (gEnt_ok (by decide) hc.scr hc.r10 hc.kok (by rw [w0]; exact Nat.lt_trans tv.1.1 p_lt) (by rw [w1]; exact Nat.lt_trans tv.1.2 p_lt) hr) fun a ⟨⟨ag, am, ar, aw⟩, He⟩ => ?_
  have hx := congrArg Prod.fst tv.2
  have hy := congrArg Prod.snd tv.2
  dsimp only at hx hy
  rw [w0, w1, ← hx, ← hy] at He
  refine WP.mono (sign_ok (b := b) (by rw [ag]; exact h9) He) fun t ⟨⟨tg, tm, tr, tw⟩, H⟩ => ?_
  refine ⟨⟨tg.trans ag, tm.trans am, tr.trans ar, tw.trans aw⟩, (xy j e).1, sgn b (xy j e).2, fun i hi => ?_, Fin.mul_one _, Fin.mul_one _⟩
  have hi : i < 2 := hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact H 0 (by decide)
  · exact H 1 (by decide)

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} (hc : CR base s) (hI : HEnt base T xy B s) {j : Nat} (hj : j < 88)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa HComb.point.inline s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧ t.gpr .r12 = sg false ∧
      ∃ x y, Holds 0 11 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ En (C := Cv) (hpt xy B) 1 j x y := by
  have hs := hc.scr
  have hT := hI.tab
  have nw := hs.nowrap
  have he : hIdx B 6 2 (j % 44) (j / 44) < 32 := hIdx_lt B 6 2 _ _
  have hc44 : j % 44 < 44 := Nat.mod_lt _ (by decide)
  have e0 : HComb.point.inline = .seq (.block (HComb.digit ++ index ++ HComb.table)) (.seq HComb.select
    (.block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ (gEnt ++ signE)))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (digit_ok hs hj hb hI.dg) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  refine WP.mono_syms (index_ok (m := hIdx B 6 2 (j % 44) (j / 44) + 1) (by omega) a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  rw [ite_eq_right (by omega : ¬ hIdx B 6 2 (j % 44) (j / 44) + 1 = 0), Nat.add_sub_cancel] at b8
  rw [decide_eq_false (by omega)] at b12
  refine WP.mono (table_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ => ?_
  have k0 : KeepRegs eR s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  have o44 : 4608 * (j % 44) + 4608 ≤ 202752 := by omega
  refine WP.seq (WP.mono (select_ok hc' he (by rw [kc.gpr _ (by decide)]; exact b8) cd (sub_in (by rw [k0.rd, k0.wr]; rw [sb, sa, hT.sym]; exact hT.rd) o44)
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
  refine WP.mono (entryA_ok hf (hT.val (j % 44) hc44 _ he) (fun i hi => ?_) (b := !hTop B 6 2 (j % 44) (j / 44)) ?_ fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, x, y, H, hx, hy⟩ => ?_
  · have := wd i hi
    rw [← fm, Offset.add_add, ← Nat.add_assoc] at this
    rw [fd', Mont.word, off, Offset.add_add]
    exact this
  · rw [kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  · exact ⟨⟨fun r hr => by rw [gg]; exact k1.gpr r hr, gr.trans k1.rd, gw.trans k1.wr⟩, by rw [gm]; exact u1,
      by rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12, x, y, H, ⟨hx, hy⟩⟩

theorem ent_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} :
    EntOk (C := Cv) par0 11 geo base HComb.point.inline eW (HEnt base T xy B) (2 * 44) 1 (hpt xy B) (fun _ => false) where
  run _ _ hj r hI hb := point_ok (cr_iff.2 r) hI hj hb
  keep s t h k hU hs := ⟨h.tab.next k hU (by decide) hs, (hU.wordsVal (by decide) (by omega)).trans h.dg⟩
  sep := by unfold Wide.Sep; decide
end

/-! ## The set-up -/

section
variable {base : Addr}

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(2560, 272), (3024, 80), (3104, 88)]

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 2560 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 KC).signExtend 64 = BitVec.ofNat 64 2560 := by decide
  xrun [i1]

theorem c0_lt : c0 < 2 ^ (64 * (9 + 1)) := by decide +kernel

theorem k_c0 {w : Nat} (hw : w < 2 ^ (64 * 9)) : w + c0 < 2 ^ (64 * (9 + 1)) := by
  have : c0 < 2 ^ (64 * 9) := by decide +kernel
  have : 2 * 2 ^ (64 * 9) ≤ 2 ^ (64 * (9 + 1)) := by decide +kernel
  omega

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block HComb.init) s fun t => CR base t ∧ RhoM 11 3104 oneL base t.mem ∧ t.gpr .rbx = 0 ∧
    KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧ wordsVal t.mem base 3024 10 = wordsVal s.mem base 2296 9 + c0 := by
  have hn := hs.nowrap
  unfold HComb.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (addConst_ok hs (n := 9) (src := 2296) (dst := 3024) (c := c0) (by decide) (by decide) (by decide) (Or.inl (by decide))
    c0_lt (k_c0 (wordsVal_lt s.mem base 2296 9))) fun a ⟨av, ka, Oa⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok ha (n := 11) (o := 3104) (x := 1) (by decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := ha.of_keepRegs kg (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg (n := 34) (o := 2560) (x := knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hg.of_keepRegs kd (by decide)
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have Ugd := Og.unch.trans Od'.unch
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := (((ka.mono (by decide)).trans (kg.mono (by decide))).trans (kd.mono (by decide))).trans (ke.mono (by decide))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kat_of dv, by rw [e10, hd.rdi]⟩, ?_, eb, K, ?_, ?_⟩
  · rw [em]; exact one_of ((Od'.unch.wordsVal (by decide) (by omega)).trans gv)
  · rw [em]; exact (Oa.unch.trans Ugd).cover (by decide)
  · rw [em, Ugd.wordsVal (by decide) (by omega)]; exact av
end

/-! ## The digits' sums -/

section
variable {C : Spec.Weierstrass.Curve}

/-- A step of the comb's sum, from facts about its digits. -/
theorem hamb2_nextU (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {B t i j : Nat} (u0 : ¬ (C.n : Int) ∣ hLo B t i j) (u1 : ¬ (C.n : Int) ∣ (hLo B t i j - hDig B t 2 j i))
    {A : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul (hLo B t i j) P)) {x y : Fe C} (he : Rep C x y 1 (zmul (hDig B t 2 j i) P)) :
    let A' := A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X); InvJ C A'.X A'.Y A'.Z (zmul (hLo B t i (j + 1)) P) := by
  intro A'
  have r := rep1 hC he
  have ne : zmul (hLo B t i j) P ≠ .affine x y := fun e => by
    rw [← r] at e
    exact u1 (Window5.zmul_dvd hC hO hP hP0 e)
  have on : onCurve C (Point.affine x y) = true := by rw [← r]; exact hC.onCurve_zmul hP _
  have := InvJ.madd hC ha (hC.onCurve_zmul hP _) on hA (hz_ne hC hO hP hP0 u0 hA) ne
  have e' := J3.next_eq A x y
  rw [← e', ← r, hC.add_zmul hP, ← hLo_succ] at this
  exact this
end

theorem hpt_lo (xy : Nat → Nat → Fin p × Fin p) {B c : Nat} (hc : c < 44) :
    hpt xy B c = ((xy c (hIdx B 6 2 c 0)).1, sgn (!hTop B 6 2 c 0) (xy c (hIdx B 6 2 c 0)).2) := by
  unfold hpt; rw [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc]

theorem hpt_hi (xy : Nat → Nat → Fin p × Fin p) {B c : Nat} (hc : c < 44) :
    hpt xy B (c + 44) = ((xy c (hIdx B 6 2 c 1)).1, sgn (!hTop B 6 2 c 1) (xy c (hIdx B 6 2 c 1)).2) := by
  unfold hpt; rw [show (c + 44) % 44 = c by omega, show (c + 44) / 44 = 1 by omega]

section
variable {P : Point Cv} {xy : Nat → Nat → Fin p × Fin p}

/-- A digit's point, from its comb's entry. -/
theorem dig_rep (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) {B c : Nat} (i : Nat) (hc : c < 44) :
    Rep Cv (xy c (hIdx B 6 2 c i)).1 (sgn (!hTop B 6 2 c i) (xy c (hIdx B 6 2 c i)).2) 1 (zmul (hDig B 6 2 c i) P) := by
  have r := hent c hc _ (hIdx_lt B 6 2 c i)
  rw [hDig_eq (by decide)]
  cases hTop B 6 2 c i
  · simp only [sgn, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul]
    rw [zmul_neg]
    exact r.negY
  · simp only [sgn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    exact r

/-- The digits as the loop's. -/
theorem dm_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) (B : Nat) :
    Wide.Dm Cv 44 44 (hpt xy B) (fun _ => false) P (fun i => hLo B 6 0 (i + 1)) (fun i => hLo B 6 1 (i + 1)) := by
  refine ⟨fun i hi A hA => ?_, fun i hi A hA => ?_⟩
  · show InvJ Cv _ _ _ _
    rw [hpt_lo xy (by omega)]
    obtain ⟨u0, u1⟩ := Proof.P521.hcomb6Up B 0 (j := i + 1) (by omega) (by omega)
    exact hamb2_nextU hC ha hO hP hP0 u0 (u1 (by omega)) hA (dig_rep hent 0 (by omega))
  · show InvJ Cv _ _ _ _
    rw [hpt_hi xy (by omega)]
    obtain ⟨u0, u1⟩ := Proof.P521.hcomb6Up B 1 (j := i + 1) (by omega) (by omega)
    exact hamb2_nextU hC ha hO hP hP0 u0 (u1 (by omega)) hA (dig_rep hent 1 (by omega))

theorem f0_ok (hC : Law Cv) (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) (B : Nat) :
    InvJ Cv (hpt xy B 0).1 (hpt xy B 0).2 1 (zmul (hLo B 6 0 (0 + 1)) P) := by
  rw [hpt_lo xy (by decide)]
  exact hamb2_first hC (dig_rep hent 0 (by decide))

theorem f1_ok (hC : Law Cv) (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) (B : Nat) :
    InvJ Cv (hpt xy B 44).1 (hpt xy B 44).2 1 (zmul (hLo B 6 1 (0 + 1)) P) := by
  rw [show (44 : Nat) = 0 + 44 from rfl, hpt_hi xy (by decide)]
  exact hamb2_first hC (dig_rep hent 1 (by decide))
end

/-! ## The last addition -/

theorem c0_eq : c0 = Proof.P521.hc0 := rfl
theorem cn : 2 * c0 + 1 + Cv.n = 2 ^ (44 * 6 * 2) := by decide +kernel
theorem n_odd : Cv.n % 2 = 1 := by decide +kernel

theorem sum_eq {n c k M : Nat} (hc : 2 * c + 1 + n = 2 ^ M) (hk : k < n) :
    2 * (((k + c) % 2 ^ M : Nat) : Int) + 1 - 2 ^ M = 2 * k - n := by
  rw [Nat.mod_eq_of_lt (by omega)]
  have := congrArg (fun x : Nat => (x : Int)) hc
  push_cast at this
  omega

section
variable {P : Point Cv}

/-- The comb's sum, for every `0 < k < n`. -/
theorem sum_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (h2 : Spec.Weierstrass.add P P = G Cv) (hn : mul Cv.n P = .infinity) {k : Nat} (h0 : 0 < k) (h1 : k < Cv.n)
    {A0 A1 : J3 Cv.p} (hA : InvJ Cv A0.X A0.Y A0.Z (zmul (hLo (k + c0) 6 0 44) P)) (hB : InvJ Cv A1.X A1.Y A1.Z (zmul (hLo (k + c0) 6 1 44) P)) :
    InvJ Cv (A0.add A1.dbl).X (A0.add A1.dbl).Y (A0.add A1.dbl).Z (mul k (G Cv)) ∧ mul k (G Cv) ≠ .infinity := by
  have e2 : hLo (k + c0) 6 0 44 + 2 * hLo (k + c0) 6 1 44 = 2 * k - Cv.n := by
    rw [hLo_round, hLo_round, hamb2_two, hHi_zero]
    have c := cn; generalize 44 * 6 * 2 = M at c ⊢; exact sum_eq c h1
  have h4 : ¬ (Cv.n : Int) ∣ hLo (k + c0) 6 0 44 + 2 * hLo (k + c0) 6 1 44 := fun d => by
    rw [e2] at d
    have d' : (Cv.n : Int) ∣ 2 * k := by
      have := Int.dvd_add d (Int.dvd_refl (Cv.n : Int)); rwa [Int.sub_add_cancel] at this
    obtain ⟨m, hm⟩ := hdvd_two n_odd d'
    have : (0 : Int) < m := by
      rcases Int.lt_or_le 0 m with h | h
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg Cv.n); omega
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ m by omega) (Int.natCast_nonneg Cv.n)
    omega
  have h3 := Proof.P521.hcomb6Diff h1
  have hs := hamb2_sum hC ha hO hP hP0 n_odd (Proof.P521.hcomb6Up (k + c0) 0 (j := 44) (by decide) (by decide)).1
    (Proof.P521.hcomb6Up (k + c0) 1 (j := 44) (by decide) (by decide)).1 h3 h4 hA hB
  have hf : zmul (hLo (k + c0) 6 0 44 + 2 * hLo (k + c0) 6 1 44) P = mul k (G Cv) := by
    rw [hLo_round, hLo_round, hamb2_two, hHi_zero]
    have c := cn
    generalize 44 * 6 * 2 = M at c ⊢
    have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h => by subst h; have := n_odd; rw [Nat.pow_zero] at c; omega
    rw [show c0 = (2 ^ M - 1 - Cv.n) / 2 by omega]
    exact hamb_final hC hP h2 hn h1 (by omega) hM n_odd
  refine ⟨hf ▸ hs, fun e => h4 ?_⟩
  have := Window5.zmul_dvd hC hO hP hP0 ((hf.trans e).trans (zmul_zero' P).symm)
  rwa [Int.sub_zero] at this
end

/-! ## The comb -/

theorem dok : Wide.DblOk par0 11 136 [(4736, 544)] geo where
  run := by decide +kernel

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv}

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hT : HTab base T xy s)
    (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) (h2 : Spec.Weierstrass.add P P = G Cv)
    (hn : mul Cv.n P = .infinity) (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) {k : Nat} (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (HComb.comb M).inline s fun t => KeepRegs (powClob 9) s t ∧ Unch base Comb.fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have e0 : (HComb.comb M).inline = .seq (.block HComb.init) (.seq (.seq (pairF 11 SLOTS 44 Impl.Fe48.X86_64.ST HComb.point.inline) (.block [.alu .add .rbx (.imm 1)]))
      (.seq (.seq (pair 11 SLOTS 44 HComb.point.inline) (.block (start1 11 SLOTS ++ rhoZ 11 RI ++ start2 11 SLOTS)))
      (.seq (.loop (stepE 11 SLOTS 44 44 HComb.point mul8).inline .ne) (.seq (hsum 11 SLOTS mul4 SLOTS RI RI).inline (toW M).inline)))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, Ra, ab, ka, Ua, dk⟩ sa => ?_)
  rw [hk] at dk
  have Ta := hT.next ka Ua (by decide) sa
  have hd : Wide.Dr 11 3104 geo := by constructor <;> decide
  refine Wide.allH_ok wok sok dok (by decide) (mul8 := mul8) (mul4 := mul4) rfl rfl one_l one_l (Fin.mul_one 1) hd hd (by decide)
    (ent_ok (T := T) (xy := xy) (B := k + c0)) (by decide) (V := True) (fun _ => dm_ok hC ha hO hP hP0 hent (k + c0))
    (fun _ => f0_ok hC hent _) (fun _ => f1_ok hC hent _)
    (fun s x y x' y' r hr h1 h2 => Wide.start_ok wok stok rfl (by decide) hd one_l rfl r hr h1 h2) (cr_iff.1 ra) ⟨Ta, dk⟩ Ra Ra ab fun d A0 A1 kd Ud HA hA => ?_
  obtain ⟨hA0, hA1⟩ := hA trivial
  have Uad : Unch base Comb.fW s.mem d.mem := (Ua.trans Ud).cover (by decide)
  have kad : KeepRegs (powClob 9) s d := (ka.mono (by decide)).trans (kd.mono (by decide))
  have rd := ra.next kd (by decide) Ud (by decide)
  refine WP.mono (toW_ok h rd.scr (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) (rd.ctx.zs (by decide) (by decide)) (by decide) HA) fun t ⟨Ft, Mt, lt, ex, ey, ez⟩ => ?_
  have Ut : Unch base Comb.fW s.mem t.mem := (Uad.trans Ft.unch).cover (by decide)
  refine ⟨kad.trans (Ft.keep.mono (by decide)), Ut, Mt, lt, fun h0 h1 => ?_⟩
  obtain ⟨hJ, hne⟩ := sum_ok hC ha hO hP hP0 h2 hn h0 h1 hA0 hA1
  exact OddComb.out_rep hC (c := 2) (by decide +kernel) hJ hne (ex.trans (mul1 _)) (ey.trans (mul1 _)) (ez.trans (mul1' _))
end

end VG.Proof.Fe48.X86_64.P521.HComb
