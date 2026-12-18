module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sz
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Xmss
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Omega

/-! # SLH-DSA on RISC-V 64: the WOTS⁺ digits of a layer's message

`Xmss.digits`, which `xmssTree` and `xmssPk` both run: the base-16 digits of
the `n` bytes at `oMsg`, a byte at a time in a loop (`bytes_ok`), and of
their checksum (`tail_ok`), to `oDigits` (`digits_ok`). -/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64

/-! ## Bytes and numbers -/

private theorem setw8 (v : Nat) : (BitVec.ofNat 64 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd v (by decide)

private theorem shr_ofNat (v k : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v >>> k : BitVec 64) = BitVec.ofNat 64 (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

private theorem andm (v k : Nat) (hv : v < 2 ^ 64) (hk : k ≤ 64) :
    (BitVec.ofNat 64 v &&& BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 (v % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hv)).symm

private theorem byte64 (x : Byte) : (x.setWidth 64 : BitVec 64) = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem w8_self (m : Mem) (a : Addr) (b : Byte) : (m.writeW a b) a = b := by
  rw [WriteBytes.writeW8_apply]; simp

private theorem w8_other (m : Mem) {a x : Addr} (b : Byte) (h : x ≠ a) : (m.writeW a b) x = m x := by
  rw [WriteBytes.writeW8_apply, ite_eq_right_iff.mpr (fun e => absurd e h)]

private theorem at_ne (S : Addr) {a c : Nat} (ha : a < 65536) (hc : c < 65536) (h : a ≠ c) : at' S a ≠ at' S c :=
  Offset.add_ofNat_ne S (by omega) (by omega) h

private theorem sub_ofNat' {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The digits of the message at `oMsg` -/

/-- Byte `b` of the message at `S + oMsg`. -/
def msgByte (m : Mem) (S : Addr) (b : Nat) : Nat := (m (at' S (Layout.oMsg + b))).toNat

/-- Digit `j` of the message's bytes. -/
def nibD (m : Mem) (S : Addr) (j : Nat) : Nat :=
  if j % 2 = 0 then msgByte m S (j / 2) / 16 else msgByte m S (j / 2) % 16

/-- The sum of the digits of the first `b` bytes. -/
def dsum (m : Mem) (S : Addr) : Nat → Nat
  | 0 => 0
  | b + 1 => dsum m S b + (msgByte m S b / 16 + msgByte m S b % 16)

theorem dsum_le (m : Mem) (S : Addr) : ∀ b, dsum m S b ≤ 30 * b
  | 0 => Nat.le_refl _
  | b + 1 => by
    have := dsum_le m S b
    have := (m (at' S (Layout.oMsg + b))).isLt
    simp only [dsum, msgByte]; omega

/-- The registers the digits write. -/
abbrev DRegs (r : Reg) : Prop := r ≠ .t0 ∧ r ≠ .t1 ∧ r ≠ .t2 ∧ r ≠ .t3 ∧ r ≠ .t4 ∧ r ≠ .t5 ∧ r ≠ .t6

/-- After the digits of `b` of the `n` bytes, from `s₀`. -/
structure DInv (s₀ : State) (S : Addr) (n b : Nat) (s : State) : Prop where
  s2 : s.gpr .s2 = S
  t1 : s.gpr .t1 = at' S b
  t3 : s.gpr .t3 = BitVec.ofNat 64 15
  t4 : s.gpr .t4 = BitVec.ofNat 64 (dsum s₀.mem S b)
  t5 : s.gpr .t5 = at' S n
  t6 : s.gpr .t6 = at' S (2 * b)
  other : ∀ r, DRegs r → s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  dig : ∀ j < 2 * b, s.mem (at' S (Layout.oDigits + j)) = BitVec.ofNat 8 (nibD s₀.mem S j)
  frame : Frame [⟨at' S Layout.oDigits, 2 * b⟩] s₀.mem s.mem

theorem dig_region (S : Addr) {b : Nat} (hb : b ≤ 32) {o : Nat} (ho : o < 65536)
    (h : o < Layout.oDigits ∨ Layout.oDigits + 2 * b ≤ o) :
    ∀ r ∈ [(⟨at' S Layout.oDigits, 2 * b⟩ : Region)], Region.Disjoint ⟨at' S o, 1⟩ r := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr
  exact disj_scr S (by omega) (by omega) (by simp only [Layout.oDigits]; omega)

/-- Byte `b` of the message: its halves to digits `2b` and `2b + 1`. -/
theorem digitByte_ok {s₀ : State} {S : Addr} {n b : Nat} (hn : n ≤ 32) (hb : b < n) {s : State}
    (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr) (hI : DInv s₀ S n b s) :
    WP isa (.block Xmss.digitByte) s (DInv s₀ S n (b + 1)) := by
  have eD : Layout.oDigits = 832 := rfl
  have eM : Layout.oMsg = 960 := rfl
  have hws : (⟨S, 65536⟩ : Region) ∈ s.wr := by rw [hI.wr]; exact hw
  have hmb : s.mem (at' S (Layout.oMsg + b)) = s₀.mem (at' S (Layout.oMsg + b)) :=
    byte_frame hI.frame (dig_region S (by omega) (by omega) (.inr (by omega)))
  obtain ⟨x, hx⟩ : ∃ x, x = msgByte s₀.mem S b := ⟨_, rfl⟩
  have hx256 : x < 256 := by rw [hx]; exact (s₀.mem _).isLt
  simp only [Xmss.digitByte]
  refine wp_lbu (a := at' S (Layout.oMsg + b)) (by omega) (by rw [hI.t1, at_add, Nat.add_comm])
    (in_scr' hws (by omega)) fun s₁ u₁ => ?_
  have r1 : s₁.gpr .t0 = BitVec.ofNat 64 x := by rw [u₁.gpr, hmb, byte64, hx]; rfl
  refine wp_srl (by decide) fun s₂ u₂ => wp_and fun s₃ u₃ => ?_
  have r2 : s₃.gpr .t2 = BitVec.ofNat 64 (x / 16) := by
    rw [u₃.other _ (by decide), u₂.gpr, r1, shr_ofNat _ _ (by omega)]
  have r3 : s₃.gpr .t0 = BitVec.ofNat 64 (x % 16) := by
    rw [u₃.gpr, u₂.other _ (by decide), r1, u₂.other _ (by decide), u₁.other _ (by decide), hI.t3,
      show (15 : Nat) = 2 ^ 4 - 1 from rfl, andm _ _ (by omega) (by decide)]
  have g3 : ∀ r, r ≠ .t0 → r ≠ .t2 → s₃.gpr r = s.gpr r := fun r h0 h2 => by
    rw [u₃.other _ h0, u₂.other _ h2, u₁.other _ h0]
  have w3 : s₃.wr = s₀.wr := by rw [u₃.wr, u₂.wr, u₁.wr, hI.wr]
  refine wp_sb (a := at' S (Layout.oDigits + 2 * b)) (by omega)
    (by rw [g3 _ (by decide) (by decide), hI.t6, at_add, Nat.add_comm])
    (in_scr (by rw [w3]; exact hw) (by omega)) fun s₄ u₄ => ?_
  refine wp_sb (a := at' S (Layout.oDigits + 2 * b + 1)) (by omega)
    (by rw [u₄.gpr, g3 _ (by decide) (by decide), hI.t6, at_add,
      show 2 * b + (Layout.oDigits + 1) = Layout.oDigits + 2 * b + 1 by omega])
    (in_scr (by rw [u₄.wr, w3]; exact hw) (by omega)) fun s₅ u₅ => ?_
  refine wp_add fun s₆ u₆ => wp_add fun s₇ u₇ => wp_addi (imm := 1) (by decide) fun s₈ u₈ =>
    wp_addi (imm := 2) (by decide) fun s₉ u₉ => WP.block_nil ?_
  have hm₉ : s₉.mem = (s.mem.writeW (at' S (Layout.oDigits + 2 * b)) (BitVec.ofNat 8 (x / 16))).writeW
      (at' S (Layout.oDigits + 2 * b + 1)) (BitVec.ofNat 8 (x % 16)) := by
    rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.gpr, r3, u₄.mem, r2, u₃.mem, u₂.mem, u₁.mem, setw8, setw8]
  have hg : ∀ r, DRegs r → s₉.gpr r = s.gpr r := fun r ⟨h0, h1, h2, _, h4, _, h6⟩ => by
    rw [u₉.other _ h6, u₈.other _ h1, u₇.other _ h4, u₆.other _ h4, u₅.gpr, u₄.gpr, g3 _ h0 h2]
  have g8 : ∀ r, r ≠ .t1 → r ≠ .t6 → r ≠ .t4 → s₉.gpr r = s₅.gpr r := fun r h1 h6 h4 => by
    rw [u₉.other _ h6, u₈.other _ h1, u₇.other _ h4, u₆.other _ h4]
  have g5 : ∀ r, r ≠ .t0 → r ≠ .t2 → s₅.gpr r = s.gpr r := fun r h0 h2 => by
    rw [u₅.gpr, u₄.gpr, g3 _ h0 h2]
  refine ⟨by rw [hg _ (by decide), hI.s2], ?_, by rw [g8 _ (by decide) (by decide) (by decide), g5 _ (by decide) (by decide), hI.t3], ?_,
    by rw [g8 _ (by decide) (by decide) (by decide), g5 _ (by decide) (by decide), hI.t5], ?_,
    fun r hr => by rw [hg r hr, hI.other r hr],
    by rw [u₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, hI.sp],
    by rw [u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, hI.rd],
    by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, w3], fun j hj => ?_, ?_⟩
  · rw [u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide),
      g5 _ (by decide) (by decide), hI.t1, at_add]
  · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, u₆.gpr, u₆.other _ (by decide), u₅.gpr, u₄.gpr,
      r2, r3, g3 _ (by decide) (by decide), hI.t4, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    simp only [dsum, msgByte] at hx ⊢; rw [hx]
  · rw [u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
      g5 _ (by decide) (by decide), hI.t6, at_add, Nat.mul_succ]
  · rw [hm₉]
    by_cases h1 : j = 2 * b + 1
    · subst h1; rw [← Nat.add_assoc, w8_self]; simp only [nibD]
      rw [ite_eq_right (by omega), show (2 * b + 1) / 2 = b by omega, ← hx]
    · rw [w8_other _ _ (at_ne S (by omega) (by omega) (by omega))]
      by_cases h0 : j = 2 * b
      · subst h0; rw [w8_self]; simp only [nibD]
        rw [ite_eq_left (by omega), show 2 * b / 2 = b by omega, ← hx]
      · rw [w8_other _ _ (at_ne S (by omega) (by omega) (by omega)), hI.dig j (by omega)]
  · rw [hm₉]
    have hc : ∀ i < 2, Region.Contains ⟨at' S Layout.oDigits, 2 * (b + 1)⟩ (at' S (Layout.oDigits + 2 * b + i)) 1 :=
      fun i hi => Offset.contains S (by omega) (by omega) (by omega)
    refine ((hI.frame.sub fun r hr => ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
      (List.mem_singleton_self _) _ (hc 1 (by decide))
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
    · have := hc 0 (by decide); rwa [Nat.add_zero] at this

/-- The loop over the `n` bytes of the message, from `b = 0`. -/
theorem bytes_ok {s₀ : State} {S : Addr} {n : Nat} (hn0 : 0 < n) (hn : n ≤ 32)
    (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr) {s : State} (hI : DInv s₀ S n 0 s) :
    WP isa (.loop (.block Xmss.digitByte) (.ne .t1 .t5)) s (DInv s₀ S n n) := by
  refine wpLoop (I := fun m u => 0 < m ∧ m ≤ n ∧ DInv s₀ S n (n - m) u) (fun m => !decide (m = 1)) (fun m => m - 1)
    (fun m u ⟨hm0, hmn, hu⟩ => ?_) n ⟨hn0, Nat.le_refl _, by rw [Nat.sub_self]; exact hI⟩
  refine WP.mono (digitByte_ok hn (b := n - m) (by omega) hw hu) fun u' hu' => ?_
  refine ⟨?_, fun hc => ?_, fun hc => ⟨by omega, ?_⟩⟩
  · show some (u'.gpr .t1 != u'.gpr .t5) = _
    rw [hu'.t1, hu'.t5]
    by_cases e : m = 1
    · subst e; rw [show n - 1 + 1 = n by omega]; simp
    · have := Offset.add_ofNat_ne S (a := n - m + 1) (b := n) (by omega) (by omega) (by omega)
      simp [at', this, e]
  · have hm : m = 1 := by simpa using hc
    subst hm; rwa [show n - 1 + 1 = n by omega] at hu'
  · have hm : m ≠ 1 := by simpa using hc
    exact ⟨by omega, by omega, by rwa [show n - (m - 1) = n - m + 1 by omega]⟩

/-- After the digits and the checksum, from `s₀`. -/
structure DOut (s₀ : State) (S : Addr) (n : Nat) (s : State) : Prop where
  other : ∀ r, DRegs r → s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  dig : ∀ j < 2 * n, s.mem (at' S (Layout.oDigits + j)) = BitVec.ofNat 8 (nibD s₀.mem S j)
  csum : ∀ j < 3, s.mem (at' S (Layout.oDigits + 2 * n + j)) =
    BitVec.ofNat 8 ((Proof.SlhDsa.csumDigits (30 * n - dsum s₀.mem S n)).getD j 0)
  frame : Frame [⟨at' S Layout.oDigits, 2 * n + 3⟩] s₀.mem s.mem

/-- The checksum's three digits. -/
theorem tail_ok {s₀ : State} {S : Addr} {n : Nat} (hn : n ≤ 32) (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr)
    {s : State} {is : List Instr} {Q : State → Prop} (hI : DInv s₀ S n n s)
    (k : ∀ s', DOut s₀ S n s' → WP isa (.block is) s' Q) :
    WP isa (.block (([.li .t5 ((30 * n : Nat) : Int), .sub .t5 .t5 .t4,
      .shift .srl .d .t2 .t5 8, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * n),
      .shift .srl .d .t2 .t5 4, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * n + 1),
      .logic .and .t2 .t5 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * n + 2)] : List Instr) ++ is)) s Q := by
  have eD : Layout.oDigits = 832 := rfl
  have hws : (⟨S, 65536⟩ : Region) ∈ s.wr := by rw [hI.wr]; exact hw
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = 30 * n - dsum s₀.mem S n := ⟨_, rfl⟩
  have hd := dsum_le s₀.mem S n
  have hcs64 : cs < 2 ^ 64 := by omega
  have h15 : (BitVec.ofNat 64 15 : BitVec 64) = BitVec.ofNat 64 (2 ^ 4 - 1) := rfl
  simp only [List.cons_append, List.nil_append]
  refine wp_li (by omega) fun s₁ u₁ => wp_sub fun s₂ u₂ => ?_
  have r2 : s₂.gpr .t5 = BitVec.ofNat 64 cs := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), hI.t4, hcs, sub_ofNat' (by omega) (by omega)]
  have g2 : ∀ r, r ≠ .t5 → s₂.gpr r = s.gpr r := fun r h => by rw [u₂.other _ h, u₁.other _ h]
  refine wp_srl (by decide) fun s₃ u₃ => wp_and fun s₄ u₄ => ?_
  have a4 : s₄.gpr .t2 = BitVec.ofNat 64 (cs / 2 ^ 8 % 16) := by
    rw [u₄.gpr, u₃.gpr, r2, u₃.other _ (by decide), g2 _ (by decide), hI.t3, shr_ofNat _ _ hcs64, h15,
      andm _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcs64) (by decide)]
  refine wp_sb (a := at' S (Layout.oDigits + 2 * n)) (by omega)
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), g2 _ (by decide), hI.s2])
    (in_scr (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hws) (by omega)) fun s₅ u₅ => ?_
  refine wp_srl (by decide) fun s₆ u₆ => wp_and fun s₇ u₇ => ?_
  have t5₅ : s₅.gpr .t5 = BitVec.ofNat 64 cs := by
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), r2]
  have a7 : s₇.gpr .t2 = BitVec.ofNat 64 (cs / 2 ^ 4 % 16) := by
    rw [u₇.gpr, u₆.gpr, t5₅, u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      g2 _ (by decide), hI.t3, shr_ofNat _ _ hcs64, h15,
      andm _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcs64) (by decide)]
  have b7 : s₇.gpr .s2 = S := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      g2 _ (by decide), hI.s2]
  refine wp_sb (a := at' S (Layout.oDigits + 2 * n + 1)) (by omega) (by rw [b7])
    (in_scr (by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hws) (by omega)) fun s₈ u₈ => ?_
  refine wp_and fun s₉ u₉ => ?_
  have a9 : s₉.gpr .t2 = BitVec.ofNat 64 (cs % 16) := by
    rw [u₉.gpr, u₈.gpr, u₇.other .t5 (by decide), u₆.other .t5 (by decide), t5₅, u₇.other .t3 (by decide),
      u₆.other .t3 (by decide), u₅.gpr, u₄.other .t3 (by decide), u₃.other .t3 (by decide), g2 .t3 (by decide),
      hI.t3, h15, andm _ _ hcs64 (by decide)]
  refine wp_sb (a := at' S (Layout.oDigits + 2 * n + 2)) (by omega)
    (by rw [u₉.other _ (by decide), u₈.gpr, b7])
    (in_scr (by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hws) (by omega))
    fun s₁₀ u₁₀ => k s₁₀ ?_
  have hm : s₁₀.mem = ((s.mem.writeW (at' S (Layout.oDigits + 2 * n)) (BitVec.ofNat 8 (cs / 2 ^ 8 % 16))).writeW
      (at' S (Layout.oDigits + 2 * n + 1)) (BitVec.ofNat 8 (cs / 2 ^ 4 % 16))).writeW
      (at' S (Layout.oDigits + 2 * n + 2)) (BitVec.ofNat 8 (cs % 16)) := by
    rw [u₁₀.mem, a9, u₉.mem, u₈.mem, a7, u₇.mem, u₆.mem, u₅.mem, a4, u₄.mem, u₃.mem,
      u₂.mem, u₁.mem, setw8, setw8, setw8]
  have hg : ∀ r, DRegs r → s₁₀.gpr r = s.gpr r := fun r ⟨h0, _, h2, h3, h4, h5, _⟩ => by
    rw [u₁₀.gpr, u₉.other _ h2, u₈.gpr, u₇.other _ h2, u₆.other _ h2, u₅.gpr, u₄.other _ h2,
      u₃.other _ h2, g2 _ h5]
  refine ⟨fun r hr => by rw [hg r hr, hI.other r hr],
    by rw [u₁₀.sp, u₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, hI.sp],
    by rw [u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, hI.rd],
    by rw [u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, hI.wr], fun j hj => ?_,
    fun j hj => ?_, ?_⟩
  · rw [hm, w8_other _ _ (at_ne S (by omega) (by omega) (by omega)),
      w8_other _ _ (at_ne S (by omega) (by omega) (by omega)),
      w8_other _ _ (at_ne S (by omega) (by omega) (by omega)), hI.dig j hj]
  · rw [hm, ← hcs]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [w8_other _ _ (at_ne S (by omega) (by omega) (by omega)),
        w8_other _ _ (at_ne S (by omega) (by omega) (by omega)), Nat.add_zero, w8_self]; rfl
    · rw [w8_other _ _ (at_ne S (by omega) (by omega) (by omega)), w8_self]; rfl
    · rw [w8_self]; rfl
  · rw [hm]
    have hc : ∀ i < 3, Region.Contains ⟨at' S Layout.oDigits, 2 * n + 3⟩ (at' S (Layout.oDigits + 2 * n + i)) 1 :=
      fun i hi => Offset.contains S (by omega) (by omega) (by omega)
    refine (((hI.frame.sub fun r hr => ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
      (List.mem_singleton_self _) _ (hc 1 (by decide))).writeW (List.mem_singleton_self _) _ (hc 2 (by decide))
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
    · have := hc 0 (by decide); rwa [Nat.add_zero] at this

theorem getD_app_l {l l' : List Nat} {i : Nat} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r {l l' : List Nat} {i : Nat} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem nibbles_length (X : List Byte) (n : Nat) : (Proof.SlhDsa.nibbles X n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Proof.SlhDsa.nibbles] at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]
    omega

theorem nibbles_snoc (X : List Byte) (n : Nat) :
    Proof.SlhDsa.nibbles X (n + 1) = Proof.SlhDsa.nibbles X n ++ [(X.getD n 0).toNat / 16, (X.getD n 0).toNat % 16] := by
  simp only [Proof.SlhDsa.nibbles]
  rw [List.range_succ, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem nibbles_getD (X : List Byte) {n c : Nat} (hc : c < 2 * n) :
    (Proof.SlhDsa.nibbles X n).getD c 0 =
      if c % 2 = 0 then (X.getD (c / 2) 0).toNat / 16 else (X.getD (c / 2) 0).toNat % 16 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [nibbles_snoc]
    by_cases h : c < 2 * n
    · rw [getD_app_l (by rw [nibbles_length]; exact h), ih h]
    · rw [getD_app_r (by rw [nibbles_length]; omega), nibbles_length]
      rcases (show c - 2 * n = 0 ∨ c - 2 * n = 1 by omega) with h2 | h2
      · rw [h2, ite_eq_left (by omega), show c / 2 = n by omega]; rfl
      · rw [h2, ite_eq_right (by omega), show c / 2 = n by omega]; rfl

theorem nibbles_csum (m : Mem) (S : Addr) {N : Nat} (hN : N ≤ 32) :
    ∀ n ≤ N, ((Proof.SlhDsa.nibbles (bytesAt m (at' S Layout.oMsg) N) n).map (fun mi => 15 - mi)).sum =
      30 * n - dsum m S n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nibbles_snoc, List.map_append, List.sum_append, ih (by omega), bytesAt_getD _ _ (by omega), at_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dsum]
    have := dsum_le m S n
    have := (m (at' S (Layout.oMsg + n))).isLt
    simp only [msgByte] at *
    omega

variable {p : Params}

theorem digits_eq (p : Params) : Xmss.digits ⟨p.n, p.len⟩ =
    .seq (.block [.li .t4 0, .li .t3 15, Thash4.mov .t1 .s2, Thash4.mov .t6 .s2, .addi .t5 .s2 p.n])
      (.seq (.loop (.block Xmss.digitByte) (.ne .t1 .t5))
        (.block (([.li .t5 ((30 * p.n : Nat) : Int), .sub .t5 .t5 .t4,
          .shift .srl .d .t2 .t5 8, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n),
          .shift .srl .d .t2 .t5 4, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n + 1),
          .logic .and .t2 .t5 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n + 2)] : List Instr) ++ []))) := by
  simp only [Xmss.digits, List.append_nil]
  rw [show ((15 : Int) * 2 * (p.n : Int)) = ((30 * p.n : Nat) : Int) by omega]

/-- `Xmss.digits`: from the `n` bytes at `S + oMsg` (`s2 = S`), their WOTS⁺
digits to the `len` bytes at `S + oDigits`; only `t0`–`t6` change. -/
theorem digits_ok {p : Params} (hz : Sz p) {s : State} {S : Addr} {Q : State → Prop}
    (hS : s.gpr .s2 = S) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr)
    (k : ∀ s', (∀ i < p.len, digitAt s'.mem S i = (wotsDigits p (bytesAt s.mem (at' S Layout.oMsg) p.n)).getD i 0) →
      Frame [⟨at' S Layout.oDigits, p.len⟩] s.mem s'.mem → (∀ r, DRegs r → s'.gpr r = s.gpr r) →
      s'.sp = s.sp → s'.rd = s.rd → s'.wr = s.wr → Q s') :
    WP isa (Xmss.digits ⟨p.n, p.len⟩) s Q := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  have hl := hz.len
  rw [digits_eq]
  refine WP.seq (wp_li (by decide) fun s₁ u₁ => wp_li (by decide) fun s₂ u₂ => wp_mv fun s₃ u₃ =>
    wp_mv fun s₄ u₄ => wp_addi (imm := p.n) (by omega) fun s₅ u₅ => WP.block_nil ?_)
  have O : Only [.t4, .t3, .t1, .t6, .t5] s s₅ :=
    ((upd_only u₁).trans ((upd_only u₂).trans ((upd_only u₃).trans ((upd_only u₄).trans (upd_only u₅))))).mono
      (by decide)
  have g2 : s₄.gpr .s2 = S := by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
    u₁.other _ (by decide), hS]
  have h0 : DInv s S p.n 0 s₅ := ⟨by rw [O.get _ (by decide), hS],
    by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide),
      hS]; show S = S + BitVec.ofNat 64 0; rw [BitVec.add_zero],
    by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr],
    by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl,
    by rw [u₅.gpr, g2],
    by rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      hS]; show S = S + BitVec.ofNat 64 (2 * 0); rw [Nat.mul_zero, BitVec.add_zero],
    fun r ⟨_, h1, _, h3, h4, h5, h6⟩ => O.get r (by simp [h1, h3, h4, h5, h6]),
    O.sp, O.rd, O.wr, fun j hj => absurd hj (by omega), by rw [O.mem]; exact Frame.refl _ _⟩
  refine WP.seq (WP.mono (bytes_ok (by omega) hn32 hw h0) fun s₆ h₆ => ?_)
  refine tail_ok hn32 hw h₆ fun s' h' => WP.block_nil (k s' (fun i hi => ?_) (by rw [hl]; exact h'.frame)
    h'.other h'.sp h'.rd h'.wr)
  rw [Proof.SlhDsa.wotsDigits_eq p hz.lgw hz.nv]
  simp only [digitAt]
  by_cases h : i < 2 * p.n
  · rw [h'.dig i h, getD_app_l (by rw [nibbles_length]; exact h), nibbles_getD _ h,
      bytesAt_getD _ _ (by omega), at_add]
    have hlt : nibD s.mem S i < 256 := by
      have := (s.mem (at' S (Layout.oMsg + i / 2))).isLt
      simp only [nibD, msgByte]; split <;> omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    simp only [nibD, msgByte]
  · rw [getD_app_r (by rw [nibbles_length]; omega), nibbles_length, nibbles_csum s.mem S hn32 p.n (Nat.le_refl _),
      show Layout.oDigits + i = Layout.oDigits + 2 * p.n + (i - 2 * p.n) by omega, h'.csum _ (by omega),
      BitVec.toNat_ofNat]
    have : (Proof.SlhDsa.csumDigits (30 * p.n - dsum s.mem S p.n)).getD (i - 2 * p.n) 0 < 16 := by
      simp only [Proof.SlhDsa.csumDigits]
      rcases (show i - 2 * p.n = 0 ∨ i - 2 * p.n = 1 ∨ i - 2 * p.n = 2 by omega) with e | e | e <;>
        rw [e] <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
    omega

end VG.Proof.SlhDsa.RISCV64
