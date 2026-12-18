module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsMain
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.LevelsMain
public import VerifiedGarbage.Proof.SlhDsa.XmssSpec
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Xmss
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: `XmssCT` runs the taint analysis, which needs a `meta import` of each of its imports;
-- keeping the correctness proofs here keeps them out of that.

/-!
# SLH-DSA on RISC-V: `xmssTree` meets its contract

`xmssTree(scratch = a0, idx = a1, sig = a2)` (`Impl/SlhDsa/RISCV64/Xmss.lean`)
meets `xmssContract` (`xmss_correct`) for any `thash` of four lanes that
meets `thash4Contract (famOf p) 4 p.n` within `t4Stack` bytes of stack, as on
AArch64 (`Proof/SlhDsa/AArch64/XmssDigits.lean`, `XmssLeaves.lean`,
`XmssMain.lean`):

* the digits of the message at `oMsg` (`digits_ok`), as `xmssPk`'s
  (`Proof/SlhDsa/RISCV64/VerifyXmss.lean`);
* the prologue, which saves `s2`–`s5` and `ra` in frame 1, and the digits:
  the leaves' invariant before the first group (`entry_ok`);
* the loop of the leaves, four at a time, each group a call of
  `wotsLeaves4` by its contract (`leaf_step`, `leaves_ok`), which also
  writes the WOTS⁺ signature of the group that holds `idx`;
* the authentication path, at any address, zeroed a byte at a time, and
  `levels`'s parameters in frame 3 (`hblock_ok`); the call of `levels` by its
  contract (`heights_ok`), which leaves the root at `oN` and the path at
  `sig + len·n`;
* the root copied to `oMsg`, the saved registers restored (`xmss_wp`).

It takes the stack its callees take (`xmss_sdepth`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.XmssTree

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa.X86_64.XmssTree (leaf leaf_eq upNodes_xmss pick_xmss xorB_zero)

/-! ## Bytes and numbers -/

theorem setw8 (v : Nat) : (BitVec.ofNat 64 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd v (by decide)

theorem shr_ofNat (v k : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v >>> k : BitVec 64) = BitVec.ofNat 64 (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

theorem andm (v k : Nat) (hv : v < 2 ^ 64) (hk : k ≤ 64) :
    (BitVec.ofNat 64 v &&& BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 (v % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hv)).symm

theorem byte64 (x : Byte) : (x.setWidth 64 : BitVec 64) = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem w8_self (m : Mem) (a : Addr) (b : Byte) : (m.writeW a b) a = b := by
  rw [WriteBytes.writeW8_apply]; simp

theorem w8_other (m : Mem) {a x : Addr} (b : Byte) (h : x ≠ a) : (m.writeW a b) x = m x := by
  rw [WriteBytes.writeW8_apply, ite_eq_right_iff.mpr (fun e => absurd e h)]

theorem at_ne (S : Addr) {a c : Nat} (ha : a < 65536) (hc : c < 65536) (h : a ≠ c) : at' S a ≠ at' S c :=
  Offset.add_ofNat_ne S (by omega) (by omega) h

theorem sub_ofNat' {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bytesAt_add (m : Mem) (a : Addr) (k l : Nat) :
    bytesAt m a (k + l) = bytesAt m a k ++ bytesAt m (a + BitVec.ofNat 64 k) l := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, addr_add]

theorem xmssSigLen_eq (p : Params) : p.xmssSigLen = p.len * p.n + p.hp * p.n := by
  simp only [Params.xmssSigLen]; rw [Nat.add_mul]

/-! ## The digits of the message at `oMsg`, as `xmssPk`'s -/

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
abbrev DRegs (r : Reg) : Prop := r ≠ .t0 ∧ r ≠ .t2 ∧ r ≠ .t3 ∧ r ≠ .t4 ∧ r ≠ .t5

/-- After the digits of `b` bytes, from `s₀`. -/
structure DInv (s₀ : State) (S : Addr) (b : Nat) (s : State) : Prop where
  s2 : s.gpr .s2 = S
  t3 : s.gpr .t3 = BitVec.ofNat 64 15
  t4 : s.gpr .t4 = BitVec.ofNat 64 (dsum s₀.mem S b)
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
theorem digitByte_ok {s₀ : State} {S : Addr} {b : Nat} (hb : b < 32) {is : List Instr} {s : State}
    {Q : State → Prop} (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr) (hI : DInv s₀ S b s)
    (k : ∀ s', DInv s₀ S (b + 1) s' → WP isa (.block is) s' Q) :
    WP isa (.block (Xmss.digitByte b ++ is)) s Q := by
  have eD : Layout.oDigits = 832 := rfl
  have eM : Layout.oMsg = 960 := rfl
  have hws : (⟨S, 65536⟩ : Region) ∈ s.wr := by rw [hI.wr]; exact hw
  have hmb : s.mem (at' S (Layout.oMsg + b)) = s₀.mem (at' S (Layout.oMsg + b)) :=
    byte_frame hI.frame (dig_region S (by omega) (by omega) (.inr (by omega)))
  obtain ⟨x, hx⟩ : ∃ x, x = msgByte s₀.mem S b := ⟨_, rfl⟩
  have hx256 : x < 256 := by rw [hx]; exact (s₀.mem _).isLt
  simp only [Xmss.digitByte, List.cons_append, List.nil_append]
  refine wp_lbu (a := at' S (Layout.oMsg + b)) (by omega) (by rw [hI.s2])
    (in_scr' hws (by omega)) fun s₁ u₁ => ?_
  have r1 : s₁.gpr .t0 = BitVec.ofNat 64 x := by rw [u₁.gpr, hmb, byte64, hx]; rfl
  refine wp_srl (by decide) fun s₂ u₂ => wp_and fun s₃ u₃ => ?_
  have r2 : s₃.gpr .t2 = BitVec.ofNat 64 (x / 16) := by
    rw [u₃.other _ (by decide), u₂.gpr, r1, shr_ofNat _ _ (by omega)]
  have r3 : s₃.gpr .t0 = BitVec.ofNat 64 (x % 16) := by
    rw [u₃.gpr, u₂.other _ (by decide), r1, u₂.other _ (by decide), u₁.other _ (by decide), hI.t3,
      show (15 : Nat) = 2 ^ 4 - 1 from rfl, andm _ _ (by omega) (by decide)]
  have b3 : s₃.gpr .s2 = S := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hI.s2]
  have w3 : s₃.wr = s₀.wr := by rw [u₃.wr, u₂.wr, u₁.wr, hI.wr]
  refine wp_sb (a := at' S (Layout.oDigits + 2 * b)) (by omega) (by rw [b3])
    (in_scr (by rw [w3]; exact hw) (by omega)) fun s₄ u₄ => ?_
  refine wp_sb (a := at' S (Layout.oDigits + 2 * b + 1)) (by omega) (by rw [u₄.gpr, b3])
    (in_scr (by rw [u₄.wr, w3]; exact hw) (by omega)) fun s₅ u₅ => ?_
  refine wp_add fun s₆ u₆ => wp_add fun s₇ u₇ => k s₇ ?_
  have hm₇ : s₇.mem = (s.mem.writeW (at' S (Layout.oDigits + 2 * b)) (BitVec.ofNat 8 (x / 16))).writeW
      (at' S (Layout.oDigits + 2 * b + 1)) (BitVec.ofNat 8 (x % 16)) := by
    rw [u₇.mem, u₆.mem, u₅.mem, u₄.gpr, r3, u₄.mem, r2, u₃.mem, u₂.mem, u₁.mem, setw8, setw8]
  have hg : ∀ r, r ≠ .t0 → r ≠ .t2 → r ≠ .t4 → s₇.gpr r = s.gpr r := fun r h0 h2 h4 => by
    rw [u₇.other _ h4, u₆.other _ h4, u₅.gpr, u₄.gpr, u₃.other _ h0, u₂.other _ h2, u₁.other _ h0]
  refine ⟨by rw [hg _ (by decide) (by decide) (by decide), hI.s2],
    by rw [hg _ (by decide) (by decide) (by decide), hI.t3], ?_,
    fun r ⟨h0, h2, _, h4, _⟩ => by rw [hg r h0 h2 h4, hI.other r (by assumption)],
    by rw [u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, hI.sp],
    by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, hI.rd],
    by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, w3], fun j hj => ?_, ?_⟩
  · rw [u₇.gpr, u₆.gpr, u₆.other _ (by decide), u₅.gpr, u₄.gpr, r2, r3, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hI.t4, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    simp only [dsum, msgByte] at hx ⊢; rw [hx]
  · rw [hm₇]
    by_cases h1 : j = 2 * b + 1
    · subst h1; rw [← Nat.add_assoc, w8_self]; simp only [nibD]
      rw [ite_eq_right (by omega), show (2 * b + 1) / 2 = b by omega, ← hx]
    · rw [w8_other _ _ (at_ne S (by omega) (by omega) (by omega))]
      by_cases h0 : j = 2 * b
      · subst h0; rw [w8_self]; simp only [nibD]
        rw [ite_eq_left (by omega), show 2 * b / 2 = b by omega, ← hx]
      · rw [w8_other _ _ (at_ne S (by omega) (by omega) (by omega)), hI.dig j (by omega)]
  · rw [hm₇]
    have hc : ∀ i < 2, Region.Contains ⟨at' S Layout.oDigits, 2 * (b + 1)⟩ (at' S (Layout.oDigits + 2 * b + i)) 1 :=
      fun i hi => Offset.contains S (by omega) (by omega) (by omega)
    refine ((hI.frame.sub fun r hr => ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
      (List.mem_singleton_self _) _ (hc 1 (by decide))
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
    · have := hc 0 (by decide); rwa [Nat.add_zero] at this

/-- Bytes `b` to `b + c - 1` of the message. -/
theorem bytes_ok {s₀ : State} {S : Addr} (n : Nat) (hn : n ≤ 32) (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr) :
    ∀ c b, b + c = n → ∀ {s : State} {is : List Instr} {Q : State → Prop}, DInv s₀ S b s →
      (∀ s', DInv s₀ S n s' → WP isa (.block is) s' Q) →
      WP isa (.block ((List.range' b c).flatMap Xmss.digitByte ++ is)) s Q
  | 0, b, hbc, s, is, Q, hI, k => by
    have : b = n := by omega
    subst this; exact k s hI
  | c + 1, b, hbc, s, is, Q, hI, k => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    exact digitByte_ok (by omega) hw hI fun s' hI' => bytes_ok n hn hw c (b + 1) (by omega) hI' k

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
    {s : State} {is : List Instr} {Q : State → Prop} (hI : DInv s₀ S n s)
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
  have hg : ∀ r, DRegs r → s₁₀.gpr r = s.gpr r := fun r ⟨h0, h2, h3, h4, h5⟩ => by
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
    ([.li .t4 0, .li .t3 15] : List Instr) ++ (List.range' 0 p.n).flatMap Xmss.digitByte ++
    ([.li .t5 ((30 * p.n : Nat) : Int), .sub .t5 .t5 .t4,
      .shift .srl .d .t2 .t5 8, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n),
      .shift .srl .d .t2 .t5 4, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n + 1),
      .logic .and .t2 .t5 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n + 2)] : List Instr) := by
  simp only [Xmss.digits, List.range_eq_range']
  rw [show ((15 : Int) * 2 * (p.n : Int)) = ((30 * p.n : Nat) : Int) by omega]

/-- `Xmss.digits`: from the `n` bytes at `S + oMsg` (`s2 = S`), their WOTS⁺
digits to the `len` bytes at `S + oDigits`; only `t0`, `t2`–`t5` change. -/
theorem digits_ok (hz : Sz p) {s : State} {S : Addr} {is : List Instr} {Q : State → Prop}
    (hS : s.gpr .s2 = S) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr)
    (k : ∀ s', (∀ i < p.len, digitAt s'.mem S i = (wotsDigits p (bytesAt s.mem (at' S Layout.oMsg) p.n)).getD i 0) →
      Frame [⟨at' S Layout.oDigits, p.len⟩] s.mem s'.mem → (∀ r, DRegs r → s'.gpr r = s.gpr r) →
      s'.sp = s.sp → s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (Xmss.digits ⟨p.n, p.len⟩ ++ is)) s Q := by
  have hn32 := hz.n32
  have hl := hz.len
  rw [digits_eq, List.append_assoc, List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  refine wp_li (by decide) fun s₁ u₁ => wp_li (by decide) fun s₂ u₂ => ?_
  have h0 : DInv s S 0 s₂ := ⟨by rw [u₂.other _ (by decide), u₁.other _ (by decide), hS], u₂.gpr,
    by rw [u₂.other _ (by decide), u₁.gpr]; rfl,
    fun r ⟨_, _, h3, h4, _⟩ => by rw [u₂.other _ h3, u₁.other _ h4],
    by rw [u₂.sp, u₁.sp], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr],
    fun j hj => absurd hj (by omega), by rw [u₂.mem, u₁.mem]; exact Frame.refl _ _⟩
  refine bytes_ok p.n hn32 hw p.n 0 (by omega) h0 fun s₃ h₃ => ?_
  refine tail_ok hn32 hw h₃ fun s' h' => k s' (fun i hi => ?_) (by rw [hl]; exact h'.frame)
    h'.other h'.sp h'.rd h'.wr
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

/-! ## The prologue -/

/-- The registers `xmssTree` saves in frame 1 are there: slot `i` at
`128 + 8i`. -/
def Saved (σ : State) (S : Addr) (m : Mem) : Prop :=
  ∀ i (h : i < 5), m.readW (at' S (128 + 8 * i)) 64 = σ.gpr (Xmss.saved[i]'h)

theorem Saved.frame {σ : State} {S : Addr} {m m' : Mem} {rs : List Region} (hs : Saved σ S m)
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S 128, 40⟩ r) : Saved σ S m' := fun i h => by
  rw [readW_frame hf fun r hr => (hd r hr).sub_left (Offset.sub S (by omega) (by omega))]
  exact hs i h

/-- The callee-saved registers `xmssTree` neither saves nor writes; its
callees keep them. -/
abbrev KR : List Reg := [.s0, .s1, .s6, .s7, .s8, .s9, .s10, .s11]

theorem pro_eq : Xmss.pro = saveRegsAt 128 .a0 Xmss.saved ++ [Thash4.mov .s2 .a0, Thash4.mov .s3 .a1,
    Thash4.mov .s4 .a2] := rfl

/-- The parts of `scratch` `Env` reads are past the message. -/
theorem env_range {p : Params} (hz : Sz p) {o l : Nat} (h : EnvRange p o l) : 1024 ≤ o ∧ o + l ≤ 12320 := by
  have := hz.n32
  rcases h with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [laneA_eq, laneB_eq, oW_eq, oMid_eq] <;> omega

/-! ## The leaves -/

variable {p : Params}

/-- The leaves' invariant after `j` groups of four, from the entry state `σ`. -/
structure LInv (p : Params) (σ : State) (S sig : Addr) (pk a sk M : List Byte) (j : Nat) (u : State) : Prop where
  s2 : u.gpr .s2 = S
  s3 : u.gpr .s3 = σ.gpr .a1
  s4 : u.gpr .s4 = sig
  s5 : u.gpr .s5 = BitVec.ofNat 64 (4 * j)
  keep : ∀ r ∈ KR, u.gpr r = σ.gpr r
  sp : u.sp = σ.sp
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  env : Env p u.mem S pk a
  skat : SkAt p u.mem S sk
  saved : Saved σ S u.mem
  dig : ∀ i < p.len, digitAt u.mem S i = (wotsDigits p M).getD i 0
  nodes : ∀ k < 4 * j, bytesAt u.mem (at' S (Layout.oN + k * p.n)) p.n = leaf p sk pk a k
  wsig : (σ.gpr .a1).toNat < 4 * j →
    bytesAt u.mem sig (p.len * p.n) = wotsSign p M sk pk (wotsAdrs a (σ.gpr .a1).toNat)
  frame : Frame (changes p S ++ [⟨sig, p.xmssSigLen⟩, below σ.sp t4Stack]) σ.mem u.mem

/-- The prologue and the digits, from `xmssTree`'s precondition: the leaves'
invariant before the first group. -/
theorem entry_ok (hz : Sz p) {σ : State} {S : Addr} (hS : σ.gpr .a0 = S)
    (hR : Regions σ S [] ⟨σ.gpr .a2, p.xmssSigLen⟩) {pk a sk : List Byte} (hE : Env p σ.mem S pk a)
    (hsk : SkAt p σ.mem S sk) :
    WP isa (.block (Xmss.pro ++ Xmss.digits ⟨p.n, p.len⟩ ++ ([.li .s5 0] : List Instr))) σ
      (LInv p σ S (σ.gpr .a2) pk a sk (bytesAt σ.mem (at' S Layout.oMsg) p.n) 0) := by
  have hn32 := hz.n32
  have hl := hz.len
  have eD : Layout.oDigits = 832 := rfl
  have eM : Layout.oMsg = 960 := rfl
  have eK : Layout.oSkSeed = 640 := rfl
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  have hwS := regions_scr hR
  rw [pro_eq, List.append_assoc, List.append_assoc]
  refine saveRegsAt_ok (by decide) (by rw [hS]; exact al_at hR.scr_al (by omega) (by decide))
    (by rw [hS]; exact in_scr hwS (by decide)) fun s₁ k₁ sv₁ f₁ => ?_
  rw [hS] at sv₁ f₁
  have f₁' : Frame [⟨at' S 128, 40⟩] σ.mem s₁.mem := f₁
  simp only [List.cons_append, List.nil_append]
  refine wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ => ?_
  have g₄ : ∀ r, r ≠ .s2 → r ≠ .s3 → r ≠ .s4 → s₄.gpr r = σ.gpr r := fun r h2 h3 h4 => by
    rw [u₄.other _ h4, u₃.other _ h3, u₂.other _ h2, k₁.get r (by simp)]
  have h2 : s₄.gpr .s2 = S := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, k₁.get _ (by simp), hS]
  have hw₄ : (⟨S, 65536⟩ : Region) ∈ s₄.wr := by rw [u₄.wr, u₃.wr, u₂.wr, k₁.wr]; exact hwS
  have m₄ : s₄.mem = s₁.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
  refine digits_ok hz h2 hw₄ fun s₅ hdig hfd hg₅ hsp₅ hrd₅ hwr₅ => ?_
  refine wp_li (by decide) fun s₆ u₆ => WP.block_nil ?_
  rw [m₄] at hdig hfd
  have hg₆ : ∀ r, r ≠ .s5 → DRegs r → s₆.gpr r = s₄.gpr r := fun r h5 hd => by rw [u₆.other _ h5, hg₅ r hd]
  have hd₁ : ∀ {o l : Nat}, (o + l ≤ 128 ∨ 168 ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S 128, 40⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by decide)
  have hd₂ : ∀ {o l : Nat}, (o + l ≤ Layout.oDigits ∨ Layout.oDigits + p.len ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S Layout.oDigits, p.len⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by rw [eD, hl]; omega)
  have hM : bytesAt s₁.mem (at' S Layout.oMsg) p.n = bytesAt σ.mem (at' S Layout.oMsg) p.n :=
    bytesAt_frame f₁' (hd₁ (by rw [eM]; omega) (by rw [eM]; omega)) (by omega)
  have hF : Frame ([(⟨at' S 128, 40⟩ : Region)] ++ [⟨at' S Layout.oDigits, p.len⟩]) σ.mem s₆.mem := by
    rw [u₆.mem]
    exact (f₁'.mono fun r hr => List.mem_append_left _ hr).trans (hfd.mono fun r hr => List.mem_append_right _ hr)
  have hkeep : ∀ {o l : Nat}, (168 ≤ o ∧ o + l ≤ Layout.oDigits) ∨ (Layout.oDigits + p.len ≤ o ∧ o + l ≤ 65536) →
      ∀ r ∈ [(⟨at' S 128, 40⟩ : Region)] ++ [⟨at' S Layout.oDigits, p.len⟩], Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l ho r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hd₁ (by omega) (by rw [eD] at ho; omega) r hr
    · exact hd₂ (by omega) (by rw [eD] at ho; omega) r hr
  refine ⟨?_, ?_, ?_, by rw [u₆.gpr], fun r hr => ?_, ?_, ?_, ?_,
    env_frame hn32 hE hF fun he => hkeep (.inr ⟨by have := env_range hz he; rw [eD, hl]; omega,
      by have := env_range hz he; omega⟩), ?_, ?_, fun i hi => ?_,
    fun k hk => absurd hk (by omega), fun hk => absurd hk (by omega), ?_⟩
  · rw [hg₆ _ (by decide) (by decide), h2]
  · rw [hg₆ _ (by decide) (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), k₁.get _ (by simp)]
  · rw [hg₆ _ (by decide) (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), k₁.get _ (by simp)]
  · simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hg₆ _ (by decide) (by decide)).trans (g₄ _ (by decide) (by decide) (by decide))
  · rw [u₆.sp, hsp₅, u₄.sp, u₃.sp, u₂.sp, k₁.sp]
  · rw [u₆.rd, hrd₅, u₄.rd, u₃.rd, u₂.rd, k₁.rd]
  · rw [u₆.wr, hwr₅, u₄.wr, u₃.wr, u₂.wr, k₁.wr]
  · unfold SkAt at hsk ⊢
    rw [← hsk]
    exact bytesAt_frame hF (hkeep (.inl ⟨by rw [eK]; omega, by rw [eK, eD]; omega⟩)) (by omega)
  · refine Saved.frame (m := s₁.mem) (fun i hi => ?_) (by rw [u₆.mem]; exact hfd)
      fun r hr => hd₂ (by rw [eD]; omega) (by omega) r hr
    exact sv₁ i hi
  · simp only [digitAt]; rw [u₆.mem]
    have := hdig i hi
    simp only [digitAt] at this
    rw [this, hM]
  · refine hF.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, List.mem_append_left _ (by simp [changes]),
        Offset.sub S (by simp [Layout.oVars]) (by simp [Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oDigits, 128⟩, List.mem_append_left _ (by simp [changes]),
        Region.sub_prefix (by rw [hl]; omega)⟩


/-! ## A call of `wotsLeaves4` -/

/-- The parts of `scratch` a call of `wotsLeaves4` on the key pairs from `kp` keeps. -/
theorem wc_disj (hn32 : p.n ≤ 32) {S sig : Addr} {kp o l X : Nat}
    (hsig : Region.Disjoint ⟨sig, X⟩ ⟨S, Layout.oSigTmp⟩) (hX : p.len * p.n ≤ X)
    (hkp : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots) {sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, scratchLen⟩)
    (ho : (128 ≤ o ∧ o + l ≤ 1024) ∨ (Layout.oN ≤ o ∧ o + l ≤ Layout.oN + kp * p.n)) :
    ∀ r ∈ wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below sp t4Stack], Region.Disjoint ⟨at' S o, l⟩ r := by
  have eT : Layout.oSigTmp = 29984 := rfl
  have eN : Layout.oN = 12320 := rfl
  have eS : Layout.nodeSlots = 520 := rfl
  rw [eS, Nat.add_mul] at hkp
  have hol : o + l ≤ Layout.oSigTmp := by omega
  intro r hr
  simp only [wotsChanges, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl) | rfl | rfl
  · exact disj_scr S (by rw [oW_eq]; simp only [workUsed]; omega) (by omega)
      (by rw [oW_eq]; simp only [workUsed]; omega)
  · exact disj_scr S (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega) (by omega)
      (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
  · exact disj_scr S (by rw [laneA_eq]; simp only [Layout.strideA]; omega) (by omega)
      (by rw [laneA_eq]; simp only [Layout.strideA]; omega)
  · exact disj_scr S (by rw [laneB_eq]; simp only [Layout.strideB]; omega) (by omega)
      (by rw [laneB_eq]; simp only [Layout.strideB]; omega)
  · exact disj_scr S (by omega) (by omega) (by omega)
  · exact ((hsig.sub_left (Region.sub_prefix hX)).sub_right (Offset.sub_base S hol)).symm
  · exact (hstk.sub_right (Offset.sub_base S (by simp only [scratchLen]; omega))).symm

/-- The regions a call of `wotsLeaves4` changes are among `xmssTree`'s. -/
theorem wc_sub {S sig : Addr} {kp X : Nat} (hkp : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots)
    (hX : p.len * p.n ≤ X) {sp : Addr} :
    ∀ r ∈ wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below sp t4Stack],
      ∃ R ∈ changes p S ++ [⟨sig, X⟩, below sp t4Stack], Region.Sub r R := by
  intro r hr
  simp only [wotsChanges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | hr) | rfl) | rfl | rfl
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
      Offset.sub S (by simp [Layout.oFrame]) (by simp [Layout.oFrame, Layout.oVars, Layout.frameLen])⟩
  · exact ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)), fun _ h => h⟩
  · rw [show Layout.nodeSlots = 520 from rfl, Nat.add_mul] at hkp
    exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [changes],
      Offset.sub S (by omega) (by rw [show Layout.nodeSlots = 520 from rfl]; omega)⟩
  · exact ⟨_, by simp, Region.sub_prefix hX⟩
  · exact ⟨_, by simp, fun _ h => h⟩

/-- The regions of a call on `scratch` and the part `O'` of `σ`'s buffer. -/
theorem regions_call {σ v : State} {S : Addr} {O O' : Region} (hR : Regions σ S [] O)
    (hsub : Region.Sub O' O) (hfit : O'.base.toNat + O'.len ≤ 2 ^ 64) (hsp : v.sp = σ.sp) :
    Regions (v.callEntry.withRegions [] [⟨S, scratchLen⟩, O']) S [] O' := by
  have e : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, O']).sp = σ.sp := by
    rw [State.withRegions_sp, State.callEntry_sp, hsp]
  exact ⟨rfl, rfl, hR.scr_fit, hR.scr_al, by rw [e]; exact hR.sp_al, hfit, hR.out_scr.sub_left hsub,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, by rw [e]; exact hR.sp_le,
    by rw [e]; exact hR.stk_scr, by rw [e]; exact hR.stk_out.sub_right hsub, fun _ h => absurd h List.not_mem_nil⟩

theorem covers_call {v σ : State} {S : Addr} {O O' : Region} (hR : Regions σ S [] O) (hwr : v.wr = σ.wr)
    {d : Nat} (hO : O'.base = O.base + BitVec.ofNat 64 d) (hl : d + O'.len ≤ O.len) :
    Covers ([] ++ [⟨S, scratchLen⟩, O']) (v.rd ++ v.wr) ∧ Covers [⟨S, scratchLen⟩, O'] v.wr := by
  have hc : Covers [⟨S, scratchLen⟩, O'] v.wr := Covers.of_sub fun r hr => by
    rw [hwr, hR.wr_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, 0, scr0 S, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, d, hO, hl⟩
  exact ⟨by rw [List.nil_append]; exact Covers.right hc, hc⟩

/-- `wotsLeaves4`'s precondition at a call from `v`, for the key pairs from `4j`. -/
theorem wots_pre (hz : Sz p) {σ v : State} {S sig : Addr} {X : Nat} (hR : Regions σ S [] ⟨sig, X⟩)
    (hX : p.len * p.n ≤ X) {j : Nat} (hj : 4 * j + 4 ≤ 512) (h1 : v.gpr .a0 = S)
    (h2 : v.gpr .a1 = BitVec.ofNat 64 (4 * j)) (h3 : (v.gpr .a2).toNat < 2 ^ 32) (h4 : v.gpr .a3 = sig)
    (hwr : v.wr = σ.wr) (hsp : v.sp = σ.sp) {pk a : List Byte} (he : Env p v.mem S pk a)
    (hd : ∀ i < p.len, digitAt v.mem S i < 16) :
    (wots4Contract p).pre (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩]) ∧
      Covers ([] ++ [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩]) (v.rd ++ v.wr) ∧
      Covers [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩] v.wr := by
  have hn32 := hz.n32
  have h4j : (BitVec.ofNat 64 (4 * j)).toNat = 4 * j := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨?_, ⟨pk, a, ?_⟩, ?_, ?_, ?_, fun i hi => ?_⟩, covers_call hR hwr (d := 0) (scr0 sig) (by simpa using hX)⟩
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), h1, h4]
    exact regions_call hR (Region.sub_prefix hX) (by have := hR.out_fit; simp only at this ⊢; omega) hsp
  · rw [Wots4.ce_gpr _ _ (by decide), h1, State.withRegions_mem, State.callEntry_mem]; exact he
  · rw [Wots4.ce_gpr _ _ (by decide), h2, h4j]; omega
  · rw [Wots4.ce_gpr _ _ (by decide), h2, h4j, show Layout.nodeSlots = 520 from rfl]
    have := Nat.mul_le_mul hj hn32; omega
  · rw [Wots4.ce_gpr _ _ (by decide)]; exact h3
  · rw [Wots4.ce_gpr _ _ (by decide), h1, State.withRegions_mem, State.callEntry_mem]; exact hd i hi

theorem wotsSign_eq (M skSeed pkSeed a16 : List Byte) (idx : Nat) :
    wotsSign p M skSeed pkSeed (wotsAdrs a16 idx) =
      (List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 idx i ((wotsDigits p M).getD i 0) := rfl

/-- The arguments of a call of `wotsLeaves4`, after the moves. -/
structure Call1 (p : Params) (σ : State) (S sig : Addr) (j : Nat) (v : State) : Prop where
  a0 : v.gpr .a0 = S
  a1 : v.gpr .a1 = BitVec.ofNat 64 (4 * j)
  a2 : v.gpr .a2 = σ.gpr .a1
  a3 : v.gpr .a3 = sig
  pre : (wots4Contract p).pre (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩])
  c₁ : Covers ([] ++ [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩]) (v.rd ++ v.wr)
  c₂ : Covers [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩] v.wr

/-- The registers the moves before a call of `wotsLeaves4` write. -/
abbrev AR : List Reg := [.a0, .a1, .a2, .a3]

/-- The moves before a call of `wotsLeaves4`. -/
theorem args_ok (hz : Sz p) (hhp9 : p.hp ≤ 9) {σ : State} {S sig : Addr} {pk a sk M : List Byte}
    (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩) (hidx : (σ.gpr .a1).toNat < 2 ^ 32)
    {j : Nat} (hj : 4 * (j + 1) ≤ 2 ^ p.hp) {u : State} (hI : LInv p σ S sig pk a sk M j u) :
    WP isa (.block [Thash4.mov .a0 .s2, Thash4.mov .a1 .s5, Thash4.mov .a2 .s3, Thash4.mov .a3 .s4]) u
      fun v => Call1 p σ S sig j v ∧ Only AR u v := by
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp9
      _ = 512 := rfl
  have hX : p.len * p.n ≤ p.xmssSigLen := by rw [xmssSigLen_eq]; omega
  refine wp_mv fun u₁ e₁ => wp_mv fun u₂ e₂ => wp_mv fun u₃ e₃ => wp_mv fun u₄ e₄ => WP.block_nil ?_
  have O : Only AR u u₄ :=
    (((upd_only e₁).trans (upd_only e₂)).trans ((upd_only e₃).trans (upd_only e₄))).mono (by simp)
  have a1 : u₄.gpr .a0 = S := by
    rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide), e₁.gpr, hI.s2]
  have a2 : u₄.gpr .a1 = BitVec.ofNat 64 (4 * j) := by
    rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide), hI.s5]
  have a3 : u₄.gpr .a2 = σ.gpr .a1 := by
    rw [e₄.other _ (by decide), e₃.gpr, e₂.other _ (by decide), e₁.other _ (by decide), hI.s3]
  have a4 : u₄.gpr .a3 = sig := by
    rw [e₄.gpr, e₃.other _ (by decide), e₂.other _ (by decide), e₁.other _ (by decide), hI.s4]
  have hdig : ∀ i < p.len, digitAt u₄.mem S i < 16 := fun i hi => by
    rw [O.mem, hI.dig i hi]
    have := Proof.SlhDsa.wotsDigits_getD_lt (p := p) M i
    simp only [Params.w, hz.lgw] at this; exact this
  obtain ⟨hpre, hc, hw⟩ := wots_pre hz hR hX (by omega) a1 a2 (by rw [a3]; exact hidx) a4
    (by rw [O.wr, hI.wr]) (by rw [O.sp, hI.sp]) (by rw [O.mem]; exact hI.env) hdig
  exact ⟨⟨a1, a2, a3, a4, hpre, hc, hw⟩, O⟩

theorem pres_AR : ∀ r ∈ preserved, r ∉ AR := by decide

theorem KR_pres : ∀ r ∈ KR, r ∈ preserved ∧ r ≠ .s5 := by decide

/-- A group of four leaves, from the invariant after `j` groups. -/
theorem leaf_step (hz : Sz p) {t4 : Prog isa} (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name wn : String) (hhp9 : p.hp ≤ 9) {σ : State} {S sig : Addr}
    {pk a sk M : List Byte} (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩) (hidx : (σ.gpr .a1).toNat < 2 ^ 32)
    {j : Nat} (hj : 4 * (j + 1) ≤ 2 ^ p.hp) {u : State} (hI : LInv p σ S sig pk a sk M j u) :
    WP isa (Xmss.leafBody ⟨p.n, p.len⟩ p.hp t4name wn t4) u fun u' =>
      isa.eval (.nonzero .t0) u' = some (!decide (4 * (j + 1) = 2 ^ p.hp)) ∧
        LInv p σ S sig pk a sk M (j + 1) u' := by
  have hn32 := hz.n32
  have eK : Layout.oSkSeed = 640 := rfl
  have eD : Layout.oDigits = 832 := rfl
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp9
      _ = 512 := rfl
  have hX : p.len * p.n ≤ p.xmssSigLen := by rw [xmssSigLen_eq]; omega
  have hsigd : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, Layout.oSigTmp⟩ := hR.out_scr
  have hkp : (4 * j + 4) * p.n ≤ 32 * Layout.nodeSlots := by
    rw [show Layout.nodeSlots = 520 from rfl]; have := Nat.mul_le_mul (show 4 * j + 4 ≤ 512 by omega) hn32; omega
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  unfold Xmss.leafBody
  refine WP.seq (WP.mono (args_ok hz hhp9 hR hidx hj hI) fun v ⟨c1, O⟩ => ?_)
  refine WP.seq (WP.callAny (k := wots4Contract p) (Wots4.wots4_correct hz hV.1 hd t4name) c1.pre c1.c₁ c1.c₂
    (fun s' h₁ h₂ h₃ _ h₅ hpost => ?_) (by rw [Wots4.wots4_sdepth]; unfold t4Stack at hd; omega))
  -- what the call did
  have e0 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩]).gpr .a0 = S := by
    rw [Wots4.ce_gpr _ _ (by decide), c1.a0]
  have e1 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩]).gpr .a1 =
      BitVec.ofNat 64 (4 * j) := by
    rw [Wots4.ce_gpr _ _ (by decide), c1.a1]
  have e2 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩]).gpr .a2 = σ.gpr .a1 := by
    rw [Wots4.ce_gpr _ _ (by decide), c1.a2]
  have e3 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨sig, p.len * p.n⟩]).gpr .a3 = sig := by
    rw [Wots4.ce_gpr _ _ (by decide), c1.a3]
  have hvsp : v.sp = σ.sp := by rw [O.sp, hI.sp]
  simp only [wots4Contract, e0, e1, e2, e3, State.withRegions_mem, State.callEntry_mem, O.mem,
    State.withRegions_sp, State.callEntry_sp, hvsp] at hpost
  have h4j : (BitVec.ofNat 64 (4 * j)).toNat = 4 * j := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨env₂, nodes₂, sigIn, sigOut, fr₂⟩ := hpost pk a sk hI.env hI.skat
  rw [h4j] at nodes₂ sigIn sigOut fr₂
  have hkeep : ∀ {o l : Nat}, ((128 ≤ o ∧ o + l ≤ 1024) ∨ (Layout.oN ≤ o ∧ o + l ≤ Layout.oN + 4 * j * p.n)) →
      ∀ r ∈ wotsChanges p S (4 * j) ++ [⟨sig, p.len * p.n⟩, below σ.sp t4Stack], Region.Disjoint ⟨at' S o, l⟩ r :=
    fun ho => wc_disj hn32 hsigd hX hkp hR.stk_scr ho
  -- the tail: the next key pair, and the condition
  have hs5 : s'.gpr .s5 = BitVec.ofNat 64 (4 * j) := by
    rw [h₅ _ (by decide), O.get _ (by decide), hI.s5]
  refine wp_addi (imm := 4) (by decide) fun t₁ f₁ => wp_subi (imm := 2 ^ p.hp) (by omega) fun t₂ f₂ =>
    WP.block_nil ?_
  have h5 : t₂.gpr .s5 = BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [f₂.other _ (by decide), f₁.gpr, hs5, ← BitVec.ofNat_add, Nat.mul_succ]
  have hm₂ : t₂.mem = s'.mem := by rw [f₂.mem, f₁.mem]
  have hcs : ∀ r ∈ preserved, r ≠ .s5 → t₂.gpr r = u.gpr r := fun r hr h5' => by
    have h0 : r ≠ .t0 := by intro e; subst e; simp [preserved] at hr
    rw [f₂.other _ h0, f₁.other _ h5', h₅ r hr, O.get r (pres_AR r hr)]
  have hkt : ∀ r ∈ KR, t₂.gpr r = σ.gpr r := fun r hr => by
    rw [hcs r (KR_pres r hr).1 (KR_pres r hr).2, hI.keep r hr]
  refine ⟨?_, by rw [hcs _ (by decide) (by decide), hI.s2], by rw [hcs _ (by decide) (by decide), hI.s3],
    by rw [hcs _ (by decide) (by decide), hI.s4], h5, hkt,
    by rw [f₂.sp, f₁.sp, h₃, hvsp], by rw [f₂.rd, f₁.rd, h₁, O.rd, hI.rd], by rw [f₂.wr, f₁.wr, h₂, O.wr, hI.wr],
    by rw [hm₂]; exact env₂, ?_, ?_, fun i hi => ?_, fun k hk => ?_, fun hk => ?_, ?_⟩
  · rw [Levels.eval_nz (a := 4 * (j + 1)) (b := 2 ^ p.hp)
      (by rw [f₂.gpr, f₁.gpr, hs5, ← BitVec.ofNat_add, Nat.mul_succ]) (by omega) (by omega)]
  · have h0 := hI.skat
    unfold SkAt at h0 ⊢
    rw [← h0, hm₂, bytesAt_frame fr₂ (hkeep (.inl ⟨by rw [eK]; omega, by rw [eK]; omega⟩)) (by omega)]
  · rw [hm₂]
    exact Saved.frame hI.saved fr₂ fun r hr => hkeep (o := 128) (l := 40) (.inl ⟨by omega, by omega⟩) r hr
  · simp only [digitAt]
    rw [hm₂, byte_frame fr₂ (hkeep (.inl ⟨by rw [eD]; omega, by rw [eD]; rw [hz.len] at hi; omega⟩))]
    exact hI.dig i hi
  · rw [hm₂]
    by_cases hk' : k < 4 * j
    · rw [bytesAt_frame fr₂ (hkeep (.inr ⟨by omega, by
        have := Nat.mul_le_mul_right p.n (show k + 1 ≤ 4 * j by omega); rw [Nat.add_mul, Nat.one_mul] at this
        omega⟩)) (by omega)]
      exact hI.nodes k hk'
    · obtain ⟨c, hc4, rfl⟩ : ∃ c, c < 4 ∧ k = 4 * j + c := ⟨k - 4 * j, by omega, by omega⟩
      rw [nodes₂ c hc4, leaf_eq]
  · rw [hm₂]
    by_cases hin : 4 * j ≤ (σ.gpr .a1).toNat ∧ (σ.gpr .a1).toNat < 4 * j + 4
    · rw [Wots4.sig_flat, wotsSign_eq]
      exact Proof.SlhDsa.flatMap_range_congr fun i hi => by rw [sigIn hin i hi, hI.dig i hi]
    · rw [sigOut hin]
      exact hI.wsig (by omega)
  · rw [hm₂]
    exact hI.frame.trans (fr₂.sub (wc_sub hkp hX))

/-- The loop's invariant, `m` groups before the end. -/
def LI (p : Params) (σ : State) (S sig : Addr) (pk a sk M : List Byte) (m : Nat) (s : State) : Prop :=
  ∃ j, m = 2 ^ (p.hp - 2) - j ∧ j < 2 ^ (p.hp - 2) ∧ LInv p σ S sig pk a sk M j s

theorem pow_hp (hhp : 2 ≤ p.hp) : 2 ^ p.hp = 4 * 2 ^ (p.hp - 2) := by
  rw [show p.hp = p.hp - 2 + 2 by omega, Nat.pow_add, Nat.add_sub_cancel]; omega

/-- A pass of the leaves' loop. -/
theorem leaves_step (hz : Sz p) {t4 : Prog isa} (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name wn : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) {σ : State}
    {S sig : Addr} {pk a sk M : List Byte} (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩)
    (hidx : (σ.gpr .a1).toNat < 2 ^ 32) :
    ∀ m s, LI p σ S sig pk a sk M m s →
      WP isa (Xmss.leafBody ⟨p.n, p.len⟩ p.hp t4name wn t4) s fun s' =>
        isa.eval (.nonzero .t0) s' = some (!decide (m = 1)) ∧
        ((!decide (m = 1)) = false → LInv p σ S sig pk a sk M (2 ^ (p.hp - 2)) s') ∧
        ((!decide (m = 1)) = true → m - 1 < m ∧ LI p σ S sig pk a sk M (m - 1) s') := by
  have h4 := pow_hp hhp
  intro m s ⟨j, hm, hj, hI⟩
  refine WP.mono (leaf_step hz hV hd t4name wn hhp9 hR hidx (by omega) hI) fun s' ⟨he, hI'⟩ =>
    ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · rw [he]; congr 2; subst hm; simp only [decide_eq_decide]; omega
  · have : j + 1 = 2 ^ (p.hp - 2) := by simp only [Bool.not_eq_false', decide_eq_true_eq] at hc; omega
    rw [← this]; exact hI'
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨by omega, j + 1, by omega, by omega, hI'⟩

/-- The leaves' loop: `2^h′ / 4` groups of four. -/
theorem leaves_ok (hz : Sz p) {t4 : Prog isa} (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name wn : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) {σ : State}
    {S sig : Addr} {pk a sk M : List Byte} (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩)
    (hidx : (σ.gpr .a1).toNat < 2 ^ 32) {u : State} (h0 : LInv p σ S sig pk a sk M 0 u) :
    WP isa (.loop (Xmss.leafBody ⟨p.n, p.len⟩ p.hp t4name wn t4) (.nonzero .t0)) u
      (LInv p σ S sig pk a sk M (2 ^ (p.hp - 2))) :=
  wpLoop (fun m => !decide (m = 1)) (fun m => m - 1) (leaves_step hz hV hd t4name wn hhp hhp9 hR hidx)
    (2 ^ (p.hp - 2)) ⟨0, by omega, Nat.one_le_two_pow, h0⟩


/-! ## The heights -/

/-- The heights block, as `heights` has it. -/
abbrev hbList (p : Params) : List Instr :=
  lea .t2 .s4 (p.len * p.n) ++ zeroBytesU .t2 0 (p.hp * p.n) ++
    Tree.setParams (.imm 0) (.imm 0) (.imm 2) (.imm 0) ++
    ([Thash4.mov .a0 .s2] : List Instr) ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ p.hp) ++
    ([.li .a3 0, Thash4.mov .a4 .t2, Thash4.mov .a5 .s3] : List Instr)

/-- The registers the heights block writes. -/
abbrev hbRegs : List Reg := [.t2, .a5, .t0, .a0, .a1, .a2, .a3, .a4]

theorem oVar3 (i : Nat) : Layout.oVar 3 i = 472 + 8 * i := rfl

/-- After the heights block, before the call of `levels`. -/
structure HB (p : Params) (u v : State) (S AU : Addr) : Prop where
  a0 : v.gpr .a0 = S
  a1 : v.gpr .a1 = at' S Layout.oN
  a2 : v.gpr .a2 = BitVec.ofNat 64 (2 ^ p.hp)
  a3 : v.gpr .a3 = BitVec.ofNat 64 0
  a4 : v.gpr .a4 = AU
  a5 : v.gpr .a5 = u.gpr .s3
  keep : Keep hbRegs u v
  zero : bytesAt v.mem AU (p.hp * p.n) = List.replicate (p.hp * p.n) 0
  vars : ∀ i < 4, varAt v.mem S 3 i = if i = 2 then BitVec.ofNat 64 2 else BitVec.ofNat 64 0
  frame : Frame [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩] u.mem v.mem

theorem readW_write_other (m : Mem) {a b : Addr} (v : BitVec 64) (h : Mem.Sep a 8 b 8) :
    (m.writeW b v).readW a 64 = m.readW a 64 :=
  Mem.readW_writeW_sep h (by decide)

/-- The heights block: the authentication path zeroed, `levels`'s parameters
and arguments. -/
theorem hblock_ok (hz : Sz p) (hhp9 : p.hp ≤ 9) {u : State} {S sig : Addr}
    (h2 : u.gpr .s2 = S) (h4 : u.gpr .s4 = sig) (hwS : (⟨S, 65536⟩ : Region) ∈ u.wr)
    (hws : (⟨sig, p.xmssSigLen⟩ : Region) ∈ u.wr) (hfS : S.toNat + 65536 ≤ 2 ^ 64) (hSa : S.toNat % 8 = 0)
    (hAd : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, Layout.oSigTmp⟩) {Q : State → Prop}
    (k : ∀ v, HB p u v S (sig + BitVec.ofNat 64 (p.len * p.n)) → Q v) :
    WP isa (.block (hbList p)) u Q := by
  have hn32 := hz.n32
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp9
      _ = 512 := rfl
  have hpn : p.hp * p.n ≤ 288 := Nat.mul_le_mul hhp9 hn32
  obtain ⟨AU, hAU⟩ : ∃ AU, AU = sig + BitVec.ofNat 64 (p.len * p.n) := ⟨_, rfl⟩
  rw [← hAU] at k
  have hSL := xmssSigLen_eq p
  simp only [hbList, List.append_assoc]
  refine lea_ok (.inr (by decide)) (by omega) fun t₁ o₁ e₁ => ?_
  have h10 : t₁.gpr .t2 = AU := by rw [e₁, h4, hAU]
  refine zeroBytesU_ok (t := .t2) (by decide) (by omega) (by omega) (by
      rw [o₁.wr, h10, Wots4.add0]
      refine ⟨_, hws, ?_⟩
      rw [hAU]
      exact Offset.contains_base sig (by rw [hSL]) (by omega)) fun t₂ k₂ f₂ z₂ => ?_
  rw [h10, Wots4.add0] at f₂ z₂
  have h2₂ : t₂.gpr .s2 = S := by rw [k₂.get _ (by decide), o₁.get _ (by decide), h2]
  have hwS₂ : (⟨S, 65536⟩ : Region) ∈ t₂.wr := by rw [k₂.wr, o₁.wr]; exact hwS
  have hal : ∀ i < 4, (at' S (Layout.oVar 3 i)).toNat % 8 = 0 := fun i hi =>
    al_at hSa (by rw [oVar3]; omega) (by rw [oVar3]; omega)
  -- `setParams`
  simp only [Tree.setParams, Tree.Src.mov, Tree.var, List.append_assoc, List.cons_append, List.nil_append]
  refine movV_ok (by decide) fun t₃ o₃ e₃ => wp_sd (a := at' S (Layout.oVar 3 0)) (by decide)
    (by rw [o₃.get _ (by decide), h2₂]) (hal 0 (by decide))
    (by rw [o₃.wr]; exact in_scr hwS₂ (by decide)) fun t₄ m₄ => ?_
  refine movV_ok (by decide) fun t₅ o₅ e₅ => wp_sd (a := at' S (Layout.oVar 3 1)) (by decide)
    (by rw [o₅.get _ (by decide), m₄.gpr, o₃.get _ (by decide), h2₂]) (hal 1 (by decide))
    (by rw [o₅.wr, m₄.wr, o₃.wr]; exact in_scr hwS₂ (by decide)) fun t₆ m₆ => ?_
  refine movV_ok (by decide) fun t₇ o₇ e₇ => wp_sd (a := at' S (Layout.oVar 3 2)) (by decide)
    (by rw [o₇.get _ (by decide), m₆.gpr, o₅.get _ (by decide), m₄.gpr, o₃.get _ (by decide), h2₂])
    (hal 2 (by decide))
    (by rw [o₇.wr, m₆.wr, o₅.wr, m₄.wr, o₃.wr]; exact in_scr hwS₂ (by decide)) fun t₈ m₈ => ?_
  refine movV_ok (by decide) fun t₉ o₉ e₉ => wp_sd (a := at' S (Layout.oVar 3 3)) (by decide)
    (by rw [o₉.get _ (by decide), m₈.gpr, o₇.get _ (by decide), m₆.gpr, o₅.get _ (by decide), m₄.gpr,
      o₃.get _ (by decide), h2₂]) (hal 3 (by decide))
    (by rw [o₉.wr, m₈.wr, o₇.wr, m₆.wr, o₅.wr, m₄.wr, o₃.wr]; exact in_scr hwS₂ (by decide))
    fun t₁₀ m₁₀ => ?_
  have K₁₀ : Keep [.t0] t₂ t₁₀ := (((((((o₃.keep.trans (mupd_keep m₄)).trans o₅.keep).trans (mupd_keep m₆)).trans
    o₇.keep).trans (mupd_keep m₈)).trans o₉.keep).trans (mupd_keep m₁₀)).mono (by simp)
  have hm₁₀ : t₁₀.mem = (((t₂.mem.writeW (at' S (Layout.oVar 3 0)) (BitVec.ofNat 64 0)).writeW
      (at' S (Layout.oVar 3 1)) (BitVec.ofNat 64 0)).writeW (at' S (Layout.oVar 3 2)) (BitVec.ofNat 64 2)).writeW
      (at' S (Layout.oVar 3 3)) (BitVec.ofNat 64 0) := by
    rw [m₁₀.mem, e₉, o₉.mem, m₈.mem, e₇, o₇.mem, m₆.mem, e₅, o₅.mem, m₄.mem, e₃, o₃.mem]
  have hc : ∀ i < 4, (⟨at' S (Layout.oVar 3 0), 32⟩ : Region).Contains (at' S (Layout.oVar 3 i)) (64 / 8) :=
    fun i hi => Offset.contains S (by rw [oVar3, oVar3]; omega) (by rw [oVar3, oVar3]; omega) (by rw [oVar3]; omega)
  have hfw : Frame [⟨at' S (Layout.oVar 3 0), 32⟩] t₂.mem t₁₀.mem := by
    rw [hm₁₀]
    exact ((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hc 0 (by decide))).writeW
      (List.mem_singleton_self _) _ (hc 1 (by decide))).writeW (List.mem_singleton_self _) _
      (hc 2 (by decide))).writeW (List.mem_singleton_self _) _ (hc 3 (by decide))
  -- the arguments
  refine wp_mv fun t₁₁ o₁₁ => ?_
  refine lea_ok (off := Layout.oN) (.inr (by decide)) (by decide) fun t₁₂ o₁₂ e₁₂ => ?_
  refine movV_ok (by omega) fun t₁₃ o₁₃ e₁₃ => ?_
  refine wp_li (by decide) fun t₁₄ o₁₄ => wp_mv fun t₁₅ o₁₅ => wp_mv fun t₁₆ o₁₆ => WP.block_nil (k t₁₆ ?_)
  have O : Only [.a0, .a1, .a2, .a3, .a4, .a5] t₁₀ t₁₆ :=
    ((((((upd_only o₁₁).trans o₁₂).trans o₁₃).trans (upd_only o₁₄)).trans (upd_only o₁₅)).trans
      (upd_only o₁₆)).mono (by simp)
  have g2 : t₁₀.gpr .t2 = AU := by rw [K₁₀.get _ (by decide), k₂.get _ (by decide), h10]
  have g19 : t₁₀.gpr .s2 = S := by rw [K₁₀.get _ (by decide), h2₂]
  have hsep : ∀ i j, i < 4 → j < 4 → i ≠ j → Mem.Sep (at' S (Layout.oVar 3 i)) 8 (at' S (Layout.oVar 3 j)) 8 :=
    fun i j hi hj hij => Offset.sep S (by rw [oVar3, oVar3]; omega) (by rw [oVar3]; omega) (by rw [oVar3]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_⟩
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get _ (by decide),
      o₁₂.get _ (by decide), o₁₁.gpr, g19]
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get _ (by decide), e₁₂,
      o₁₁.other _ (by decide), g19]
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), e₁₃]
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.gpr]
  · rw [o₁₆.other _ (by decide), o₁₅.gpr, o₁₄.other _ (by decide), o₁₃.get _ (by decide), o₁₂.get _ (by decide),
      o₁₁.other _ (by decide), g2]
  · rw [o₁₆.gpr, o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get _ (by decide), o₁₂.get _ (by decide),
      o₁₁.other _ (by decide), K₁₀.get _ (by decide), k₂.get _ (by decide), o₁.get _ (by decide)]
  · exact ((o₁.keep.trans k₂).trans (K₁₀.trans O.keep)).mono (by simp)
  · rw [O.mem, bytesAt_frame hfw (fun r hr => ?_) (by omega), z₂]
    simp only [List.mem_singleton] at hr; subst hr
    rw [hAU]
    exact (hAd.sub_left (Offset.sub_base sig (by rw [hSL]))).sub_right
      (Offset.sub_base S (by rw [oVar3, show Layout.oSigTmp = 29984 from rfl]; omega))
  · simp only [varAt]
    rw [O.mem, hm₁₀]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [readW_write_other _ _ (hsep 0 3 (by decide) (by decide) (by decide)),
        readW_write_other _ _ (hsep 0 2 (by decide) (by decide) (by decide)),
        readW_write_other _ _ (hsep 0 1 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]; rfl
    · rw [readW_write_other _ _ (hsep 1 3 (by decide) (by decide) (by decide)),
        readW_write_other _ _ (hsep 1 2 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]; rfl
    · rw [readW_write_other _ _ (hsep 2 3 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]; rfl
    · rw [Mem.readW_writeW_self64]; rfl
  · rw [O.mem]
    have f₁ : Frame [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩] u.mem t₂.mem := by
      rw [← o₁.mem]; exact f₂.mono fun r hr => by simp at hr ⊢; simp [hr]
    exact f₁.trans (hfw.mono fun r hr => by simp at hr ⊢; simp [hr])

/-- `levels`'s precondition at a call from `v`: the `2^h′` leaves at `oN`,
the authentication path at `AU`. -/
theorem levels_pre (hz : Sz p) (hhp : 1 ≤ p.hp) (hhp9 : p.hp ≤ 9) {σ u v : State} {S sig AU : Addr}
    (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩) (hAU : AU = sig + BitVec.ofNat 64 (p.len * p.n))
    (hv : HB p u v S AU) (h5 : (v.gpr .a5).toNat < 2 ^ 32) (hwr : v.wr = σ.wr) (hsp : v.sp = σ.sp)
    {pk a : List Byte} (he : Env p v.mem S pk a) :
    (levelsContract p).pre (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]) ∧
      Covers ([] ++ [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]) (v.rd ++ v.wr) ∧
      Covers [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩] v.wr := by
  have hn32 := hz.n32
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp9
      _ = 512 := rfl
  have hSL := xmssSigLen_eq p
  have h2h : (BitVec.ofNat 64 (2 ^ p.hp)).toNat = 2 ^ p.hp := by rw [BitVec.toNat_ofNat]; omega
  have hlog : heightsOf (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]) = p.hp := by
    simp only [heightsOf]; rw [Wots4.ce_gpr _ _ (by decide), hv.a2, h2h, Nat.log2_two_pow]
  have hsub : Region.Sub ⟨AU, p.hp * p.n⟩ ⟨sig, p.xmssSigLen⟩ := by
    rw [hAU]; exact Offset.sub_base sig (by rw [hSL])
  have hvm : ∀ i < 4, varAt (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).mem S 3 i =
      varAt v.mem S 3 i := fun i _ => rfl
  refine ⟨⟨?_, ⟨pk, a, ?_⟩, by rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hv.a0, hv.a1],
    by rw [hlog]; exact hhp, by rw [hlog, Wots4.ce_gpr _ _ (by decide), hv.a3]; simp; omega,
    by rw [hlog, Wots4.ce_gpr _ _ (by decide), hv.a2, h2h],
    by rw [Wots4.ce_gpr _ _ (by decide), hv.a2, h2h, show Layout.nodeSlots = 520 from rfl]
       have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega) hn32; omega,
    by rw [Wots4.ce_gpr _ _ (by decide)]; exact h5, ?_, ?_, ?_, ?_⟩,
    covers_call hR hwr (d := p.len * p.n) hAU (by rw [hSL])⟩
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hv.a0, hv.a4, hlog]
    exact regions_call hR hsub (by
      have := hR.out_fit
      have h16 : 1 ≤ p.hp * p.n := Nat.mul_pos hhp (by have := hz.n16; omega)
      simp only at this ⊢
      rw [hAU, BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hSL] at this
      have : sig.toNat + p.len * p.n < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt (by omega : p.len * p.n < 2 ^ 64), Nat.mod_eq_of_lt this]; omega) hsp
  · rw [Wots4.ce_gpr _ _ (by decide), hv.a0, State.withRegions_mem, State.callEntry_mem]; exact he
  all_goals rw [Wots4.ce_gpr _ _ (by decide), hv.a0, hvm _ (by decide), hv.vars _ (by decide)]; decide

/-- After the heights. -/
structure HPost (p : Params) (σ : State) (S sig : Addr) (pk a sk M : List Byte) (w : State) : Prop where
  s2 : w.gpr .s2 = S
  keep : ∀ r ∈ KR, w.gpr r = σ.gpr r
  sp : w.sp = σ.sp
  rd : w.rd = σ.rd
  wr : w.wr = σ.wr
  env : Env p w.mem S pk a
  saved : Saved σ S w.mem
  root : bytesAt w.mem (at' S Layout.oN) p.n = xmssNode p sk 0 p.hp pk (treeAdrs a)
  xsig : (σ.gpr .a1).toNat < 2 ^ p.hp →
    bytesAt w.mem sig p.xmssSigLen = xmssSign p M sk (σ.gpr .a1).toNat pk (treeAdrs a)
  frame : Frame (changes p S ++ [⟨sig, p.xmssSigLen⟩, below σ.sp t4Stack]) σ.mem w.mem

/-- `Env` after the heights block. -/
theorem hb_env (hz : Sz p) {σ u v : State} {S sig AU : Addr} {pk a : List Byte}
    (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩) (hAU : AU = sig + BitVec.ofNat 64 (p.len * p.n))
    (he : Env p u.mem S pk a) (hv : HB p u v S AU) : Env p v.mem S pk a := by
  have hSL := xmssSigLen_eq p
  refine env_frame hz.n32 he hv.frame fun ho r hr => ?_
  have := env_range hz ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hAU]
    exact ((hR.out_scr.sub_left (Offset.sub_base sig (by rw [hSL]))).sub_right
      (Offset.sub_base S (by rw [show Layout.oSigTmp = 29984 from rfl]; omega))).symm
  · exact disj_scr S (by rw [oVar3]; omega) (by omega) (by rw [oVar3]; omega)

theorem pres_hb : ∀ r ∈ preserved, r ∉ hbRegs := by decide

/-- The heights: the call of `levels` on the leaves. -/
theorem heights_ok (hz : Sz p) {t4 : Prog isa} (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name ln : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) {σ : State}
    {S sig : Addr} {pk a sk M : List Byte} (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩)
    (hidx : (σ.gpr .a1).toNat < 2 ^ 32) {u : State} (hI : LInv p σ S sig pk a sk M (2 ^ (p.hp - 2)) u) :
    WP isa (Xmss.heights ⟨p.n, p.len⟩ p.hp t4name ln t4) u (HPost p σ S sig pk a sk M) := by
  have hn32 := hz.n32
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp9
      _ = 512 := rfl
  have h4 := pow_hp hhp
  have ha : a.length = 16 := env_a16 hI.env
  have eN : Layout.oN = 12320 := rfl
  have eT : Layout.oSigTmp = 29984 := rfl
  have hwS := regions_scr hR
  have hws := regions_out hR
  have hsigd : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, Layout.oSigTmp⟩ := hR.out_scr
  have hSL := xmssSigLen_eq p
  have hfS : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  have hpn : p.hp * p.n ≤ 288 := Nat.mul_le_mul hhp9 hn32
  have hcap : (2 ^ p.hp + 8) * p.n ≤ 16640 := by
    have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega) hn32; omega
  obtain ⟨AU, hAU⟩ : ∃ AU, AU = sig + BitVec.ofNat 64 (p.len * p.n) := ⟨_, rfl⟩
  unfold Xmss.heights
  refine WP.seq (hblock_ok hz hhp9 hI.s2 hI.s4 (by rw [hI.wr]; exact hwS) (by rw [hI.wr]; exact hws) hfS
    hR.scr_al hsigd fun v hv => ?_)
  rw [← hAU] at hv
  have hvfr : ∀ {o l : Nat}, o + l ≤ Layout.oVar 3 0 ∨ Layout.oVar 3 0 + 32 ≤ o → o + l ≤ Layout.oSigTmp →
      ∀ r ∈ [(⟨AU, p.hp * p.n⟩ : Region), ⟨at' S (Layout.oVar 3 0), 32⟩], Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l h₁ h₂ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hAU]
      exact ((hsigd.sub_left (Offset.sub_base sig (by rw [hSL]))).sub_right (Offset.sub_base S h₂)).symm
    · exact disj_scr S h₁ (by rw [eT] at h₂; omega) (by rw [oVar3]; omega)
  have hvenv : Env p v.mem S pk a := hb_env hz hR hAU hI.env hv
  have h5 : v.gpr .a5 = σ.gpr .a1 := by rw [hv.a5, hI.s3]
  obtain ⟨hpre, hc, hw⟩ := levels_pre hz (by omega) hhp9 hR hAU hv (by rw [h5]; exact hidx)
    (by rw [hv.keep.wr, hI.wr]) (by rw [hv.keep.sp, hI.sp]) hvenv
  have hvsp : v.sp = σ.sp := by rw [hv.keep.sp, hI.sp]
  refine WP.callAny (k := levelsContract p) (Levels.levels_correct hz hV hd t4name) hpre hc hw
    (fun s' h₁ h₂ h₃ _ h₅ hpost => ?_) (by rw [Levels.levels_sdepth]; unfold t4Stack at hd; omega)
  -- what the call did
  have E0 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .a0 = S := by
    rw [Wots4.ce_gpr _ _ (by decide), hv.a0]
  have E1 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .a1 = at' S Layout.oN := by
    rw [Wots4.ce_gpr _ _ (by decide), hv.a1]
  have h2h : (BitVec.ofNat 64 (2 ^ p.hp)).toNat = 2 ^ p.hp := by rw [BitVec.toNat_ofNat]; omega
  have E2 : ((v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .a2).toNat = 2 ^ p.hp := by
    rw [Wots4.ce_gpr _ _ (by decide), hv.a2, h2h]
  have E3 : ((v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .a3).toNat = 0 := by
    rw [Wots4.ce_gpr _ _ (by decide), hv.a3]; rfl
  have E4 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .a4 = AU := by
    rw [Wots4.ce_gpr _ _ (by decide), hv.a4]
  have E5 : ((v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .a5).toNat =
      (σ.gpr .a1).toNat := by
    rw [Wots4.ce_gpr _ _ (by decide), h5]
  have hlog : heightsOf (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]) = p.hp := by
    simp only [heightsOf]; rw [E2, Nat.log2_two_pow]
  have hV0 : (varAt v.mem S 3 0).toNat = 0 := by rw [hv.vars 0 (by decide)]; rfl
  have hV1 : (varAt v.mem S 3 1).toNat = 0 := by rw [hv.vars 1 (by decide)]; rfl
  have hV2 : (varAt v.mem S 3 2).toNat = TREE := by rw [hv.vars 2 (by decide)]; rfl
  have hV3 : (varAt v.mem S 3 3).toNat = 0 := by rw [hv.vars 3 (by decide)]; rfl
  simp only [levelsContract, E0, E1, E2, E3, E4, E5, hlog, State.withRegions_mem, State.callEntry_mem,
    hV0, hV1, hV2, hV3, State.withRegions_sp, State.callEntry_sp, hvsp] at hpost
  obtain ⟨env₂, root₂, auth₂, fr₂⟩ := hpost pk a hvenv
  -- the regions, and what each frame keeps
  have hAUs : Region.Sub ⟨AU, p.hp * p.n⟩ ⟨sig, p.xmssSigLen⟩ := by
    rw [hAU]; exact Offset.sub_base sig (by rw [hSL])
  have hW0 : Region.Sub ⟨sig, p.len * p.n⟩ ⟨sig, p.xmssSigLen⟩ := Region.sub_prefix (by omega)
  have hWA : Region.Disjoint ⟨sig, p.len * p.n⟩ ⟨AU, p.hp * p.n⟩ := by
    have h := Offset.disjoint sig (d := 0) (n := p.len * p.n) (e := p.len * p.n) (k := p.hp * p.n) (.inl (by omega))
      (by have := hR.out_fit; simp only at this; omega) (by have := hR.out_fit; simp only at this; omega)
    rwa [← scr0 sig, ← hAU] at h
  have FU : Frame (levelsChanges p S (at' S Layout.oN) (2 ^ p.hp) ++
      [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩, below σ.sp t4Stack]) u.mem s'.mem := by
    refine (hv.frame.sub fun r hr => ?_).trans (fr₂.sub fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨_, by simp, fun _ h => h⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact ⟨_, by simp, fun _ h => h⟩
  -- the parts of `scratch` the heights keep
  have hkeep : ∀ {o l : Nat}, 128 ≤ o → o + l ≤ 384 →
      ∀ r ∈ levelsChanges p S (at' S Layout.oN) (2 ^ p.hp) ++ [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩,
        below σ.sp t4Stack], Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l h₁ h₂ r hr
    simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact disj_scr S (by rw [laneA_eq]; omega) (by omega) (by rw [laneA_eq]; omega)
    · exact disj_scr S (by rw [oW_eq]; omega) (by omega) (by rw [oW_eq]; simp only [workUsed]; omega)
    · exact disj_scr S (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega) (by omega)
        (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
    · exact disj_scr S (by rw [eN]; omega) (by omega) (by rw [eN]; omega)
    · rw [hAU]
      exact ((hsigd.sub_left (Offset.sub_base sig (by rw [hSL]))).sub_right
        (Offset.sub_base S (by rw [eT]; omega))).symm
    · exact disj_scr S (by rw [oVar3]; omega) (by omega) (by rw [oVar3]; omega)
    · exact (hR.stk_scr.sub_right (Offset.sub_base S (by simp only [scratchLen]; omega))).symm
  -- the WOTS⁺ signature, outside what the heights change
  have hsigK : bytesAt s'.mem sig (p.len * p.n) = bytesAt u.mem sig (p.len * p.n) := by
    refine bytesAt_frame FU (fun r hr => ?_) (by omega)
    simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have hlow : ∀ {o l : Nat}, o + l ≤ Layout.oSigTmp → Region.Disjoint ⟨sig, p.len * p.n⟩ ⟨at' S o, l⟩ :=
      fun h => (hsigd.sub_left hW0).sub_right (Offset.sub_base S h)
    rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact hlow (by rw [laneA_eq, eT]; omega)
    · exact hlow (by rw [eT, oW_eq]; simp only [workUsed]; omega)
    · exact hlow (by rw [eT]; simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
    · exact hlow (by rw [eT, eN]; omega)
    · exact hWA
    · exact hlow (by rw [eT, oVar3]; omega)
    · exact (hR.stk_out.sub_right hW0).symm
  -- the leaves, as `levels` read them
  have hL : nodesAt p v.mem (at' S Layout.oN) (2 ^ p.hp) =
      (List.range (2 ^ p.hp)).map fun j => xmssNode p sk j 0 pk (treeAdrs a) := by
    simp only [nodesAt]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hin : (i + 1) * p.n ≤ 16384 := by have := Nat.mul_le_mul (show i + 1 ≤ 512 by omega) hn32; omega
    rw [at_add, bytesAt_frame hv.frame (hvfr (by rw [oVar3, eN]; omega)
      (by rw [eT, eN]; rw [Nat.add_mul, Nat.one_mul] at hin; omega)) (by omega)]
    exact hI.nodes i (by omega)
  have hup : ∀ r ≤ p.hp, upNodes p pk a TREE 0 0 0 (nodesAt p v.mem (at' S Layout.oN) (2 ^ p.hp)) r =
      (List.range (2 ^ (p.hp - r))).map fun j => xmssNode p sk j (0 + r) pk (treeAdrs a) := fun r hr => by
    rw [hL, show (List.range (2 ^ p.hp)).map (fun j => xmssNode p sk j 0 pk (treeAdrs a)) =
      (List.range (2 ^ (p.hp - r + r))).map (fun j => xmssNode p sk j 0 pk (treeAdrs a)) by
        rw [Nat.sub_add_cancel hr], upNodes_xmss ha sk pk r 0 (p.hp - r)]
  have hcs : ∀ r ∈ preserved, s'.gpr r = u.gpr r := fun r hr => by
    rw [h₅ r hr, hv.keep.gpr r (pres_hb r hr)]
  have hsub : ∀ r ∈ levelsChanges p S (at' S Layout.oN) (2 ^ p.hp) ++ [⟨AU, p.hp * p.n⟩,
      ⟨at' S (Layout.oVar 3 0), 32⟩, below σ.sp t4Stack],
      ∃ R ∈ changes p S ++ [⟨sig, p.xmssSigLen⟩, below σ.sp t4Stack], Region.Sub r R := by
    intro r hr
    simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · refine ⟨⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩, ?_, Region.sub_prefix (by
        simp only [Layout.strideA]; omega)⟩
      simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact .inl (.inl (.inr ⟨k, hk, .inl rfl⟩))
    · exact ⟨_, by simp [changes], fun _ h => h⟩
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
        Offset.sub S (by simp [Layout.oFrame]) (by simp [Layout.oFrame, Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [changes], Region.sub_prefix (by
        rw [show Layout.nodeSlots = 520 from rfl]; omega)⟩
    · exact ⟨⟨sig, p.xmssSigLen⟩, by simp, hAUs⟩
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
        Offset.sub S (by rw [oVar3]; simp [Layout.oVars]) (by rw [oVar3]; simp [Layout.oVars, Layout.frameLen])⟩
    · exact ⟨_, by simp, fun _ h => h⟩
  refine ⟨by rw [hcs _ (by decide), hI.s2], fun r hr => by rw [hcs r (KR_pres r hr).1, hI.keep r hr],
    by rw [h₃, hvsp], by rw [h₁, hv.keep.rd, hI.rd], by rw [h₂, hv.keep.wr, hI.wr], env₂,
    Saved.frame hI.saved FU fun r hr => hkeep (by omega) (by omega) r hr, ?_, fun hidx' => ?_,
    hI.frame.trans (FU.sub hsub)⟩
  · rw [root₂, hup p.hp (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, List.range_one, List.map_cons, List.map_nil,
      List.getD_cons_zero, Nat.zero_add]
  · rw [hSL, bytesAt_add, ← hAU, Wots4.sig_flat s'.mem AU p.n p.hp, xmssSign_eq, hsigK, hI.wsig (by omega)]
    refine congrArg _ (Proof.SlhDsa.flatMap_range_congr fun r hr => ?_)
    have hz0 : bytesAt v.mem (AU + BitVec.ofNat 64 (r * p.n)) p.n = List.replicate p.n 0 := by
      refine bytesAt_eq_of (by simp) fun i hi => ?_
      have hrn : r * p.n + i < p.hp * p.n := by
        have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.hp by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      have := congrArg (·.getD (r * p.n + i) 0) hv.zero
      rw [bytesAt_getD _ _ hrn] at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
      simp [hi, hrn]
    rw [auth₂ r hr, hz0, hup r (by omega), pick_xmss hr hidx', xorB_zero (xmssNode_length hn32 _ _ _ _ _),
      Nat.zero_add]


/-! ## The whole function -/

theorem restore1_eq : restoreRegs 1 Xmss.saved = restoreRegsAt 128 Xmss.saved := rfl

theorem pres_cases : ∀ r ∈ preserved, r ∈ KR ∨ r = .s2 ∨ r = .s3 ∨ r = .s4 ∨ r = .s5 := by decide

/-- `xmssTree`, from its precondition: its postcondition and the calling convention. -/
theorem xmss_wp (hz : Sz p) {t4 : Prog isa} (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name wn ln : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) {s : State}
    (hpre : (xmssContract p).pre s) :
    WP isa (Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln t4) s fun s' =>
      abiPreserved s s' ∧ (xmssContract p).post s s' := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eN : Layout.oN = 12320 := rfl
  have eM : Layout.oMsg = 960 := rfl
  obtain ⟨hR, ⟨pk, a, hE⟩, hidx⟩ := hpre
  generalize hS : s.gpr .a0 = S at hR hE
  have hwS := regions_scr hR
  have hfS : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  have hsk : SkAt p s.mem S (bytesAt s.mem (at' S Layout.oSkSeed) p.n) := rfl
  unfold Xmss.xmssTree
  refine WP.seq (WP.mono (entry_ok hz hS hR hE hsk) fun u hu => ?_)
  refine WP.seq (WP.mono (leaves_ok hz hV hd t4name wn hhp hhp9 hR hidx hu) fun u' hu' => ?_)
  refine WP.seq (WP.mono (heights_ok hz hV hd t4name ln hhp hhp9 hR hidx hu') fun w hw => ?_)
  have hw8 : 8 * (p.n / 8) = p.n := by omega
  have hwS' : (⟨S, 65536⟩ : Region) ∈ w.wr := by rw [hw.wr]; exact hwS
  rw [restore1_eq, ← List.append_nil (restoreRegsAt 128 Xmss.saved)]
  refine lea_ok (d := .t2) (b := .s2) (off := Layout.oN) (.inr (by decide)) (by decide) fun w₀ o₀ e₀ => ?_
  have hsrc : w₀.gpr .t2 + BitVec.ofNat 64 0 = at' S Layout.oN := by rw [Wots4.add0, e₀, hw.s2]
  have h2₀ : w₀.gpr .s2 = S := by rw [o₀.get _ (by decide), hw.s2]
  have hwS₀ : (⟨S, 65536⟩ : Region) ∈ w₀.wr := by rw [o₀.wr]; exact hwS'
  refine copyWords_ok (t := .s2) (sr := .t2) (d₁ := 0) (d₂ := Layout.oMsg) (w := p.n / 8) (by decide) (by decide)
    (by omega) (by rw [eM]; omega) (by rw [hsrc]; exact al_at hR.scr_al (by omega) (by decide))
    (by rw [h2₀]; exact al_at hR.scr_al (by omega) (by decide))
    ⟨by rw [hsrc, hw8]; exact in_scr' hwS₀ (by omega), by rw [h2₀, hw8]; exact in_scr hwS₀ (by omega),
      by rw [hsrc, h2₀, hw8]; exact disj_scr S (by omega) (by omega) (by omega), by omega⟩
    fun w₁ k₁ f₁ c₁ => ?_
  rw [h2₀, hw8] at f₁ c₁
  rw [hsrc] at c₁
  have h2₁ : w₁.gpr .s2 = S := by rw [k₁.get _ (by decide), h2₀]
  refine restoreRegsAt_ok (by decide) (by decide)
    (by rw [h2₁]; exact al_at hR.scr_al (by omega) (by decide))
    (by rw [h2₁, k₁.rd, k₁.wr, o₀.rd, o₀.wr]; exact in_scr' hwS' (by decide)) fun w₂ o₂ g₂ => WP.block_nil ?_
  -- the saved registers
  have hfm : Frame [⟨at' S Layout.oMsg, p.n⟩] w.mem w₁.mem := by rw [← o₀.mem]; exact f₁
  have hsv : Saved s S w₁.mem := Saved.frame hw.saved hfm fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S (by rw [eM]; omega) (by omega) (by rw [eM]; omega)
  have hg : ∀ (i : Nat) (h : i < 5), w₂.gpr (Xmss.saved[i]'h) = s.gpr (Xmss.saved[i]'h) := fun i h => by
    rw [g₂ i h, h2₁]; exact hsv i h
  have hF : Frame (changes p S ++ [⟨s.gpr .a2, p.xmssSigLen⟩, below s.sp t4Stack]) s.mem w₂.mem := by
    rw [o₂.mem]
    exact hw.frame.trans (hfm.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨at' S Layout.oMsg, 64⟩, by simp [changes], Region.sub_prefix (by omega)⟩)
  refine ⟨⟨fun r hr => ?_, by rw [o₂.sp, k₁.sp, o₀.sp, hw.sp], hg 4 (by decide)⟩, fun pk' a' sk' hE' hsk' => ?_⟩
  · rcases pres_cases r hr with hk | rfl | rfl | rfl | rfl
    · rw [o₂.gpr r (by revert hk; revert r; decide), k₁.get r (by revert hk; revert r; decide),
        o₀.get r (by revert hk; revert r; decide), hw.keep r hk]
    · exact hg 0 (by decide)
    · exact hg 1 (by decide)
    · exact hg 2 (by decide)
    · exact hg 3 (by decide)
  -- the postcondition
  simp only [hS] at hE' hsk' ⊢
  obtain ⟨rfl, rfl⟩ := env_unique hE hE'
  have e₃ : sk' = bytesAt s.mem (at' S Layout.oSkSeed) p.n := hsk'.symm
  subst e₃
  refine ⟨?_, ?_, fun hi => ?_, hF⟩
  · rw [o₂.mem]
    exact env_frame hn32 hw.env hfm fun he r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by have := env_range hz he; rw [eM]; omega) (by have := env_range hz he; omega)
        (by rw [eM]; omega)
  · rw [o₂.mem, c₁, o₀.mem, hw.root]
  · rw [o₂.mem, bytesAt_frame hfm (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hR.out_scr.sub_right (Offset.sub_base S (by rw [eM, show Layout.oSigTmp = 29984 from rfl]; omega)))
      (by have := hR.out_fit; simp only at this; omega)]
    exact hw.xsig hi

/-- The first part of `Verified`: from every state of the precondition,
`xmssTree`, calling `wotsLeaves4` and `levels` with a `thash` of four lanes
that meets `thash4Contract (famOf p) 4 p.n` and takes at most `t4Stack`
bytes of stack, returns, keeping what the calling convention keeps, in a
state of the postcondition. -/
theorem xmss_correct (hz : Sz p) {t4 : Prog isa}
    (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack)
    (t4name wn ln : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) :
    ∀ s, (xmssContract p).pre s → ∃ t s',
      Exec isa (Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln t4) s t s' ∧ abiPreserved s s' ∧
        (xmssContract p).post s s' :=
  fun s h => by
    obtain ⟨t, s', e, abi, post⟩ := xmss_wp hz hV hd t4name wn ln hhp hhp9 h
    exact ⟨t, s', e, abi, post⟩

/-- The stack `xmssTree` takes: its `thash`'s. -/
theorem xmss_sdepth (L : Layout) (hp : Nat) (t4name wn ln : String) (t4 : Prog isa) :
    sdepth (Xmss.xmssTree L hp t4name wn ln t4) = sdepth t4 := by
  simp only [Xmss.xmssTree, Xmss.leafBody, Xmss.heights, sdepth, Wots4.wots4_sdepth, Levels.levels_sdepth]
  omega

end VG.Proof.SlhDsa.RISCV64.XmssTree
