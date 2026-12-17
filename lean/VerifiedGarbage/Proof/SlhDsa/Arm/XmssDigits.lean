module

-- separate module: the digits block, which xmssTree and xmssPk share

public import VerifiedGarbage.Proof.SlhDsa.Arm.Blocks
public import VerifiedGarbage.Proof.SlhDsa.Arm.Contracts
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
public import VerifiedGarbage.Impl.SlhDsa.Arm.Xmss
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on ARMv7: the digits of a message

`Xmss.digits` (`Impl/SlhDsa/Arm/Xmss.lean`), which `xmssTree` and `xmssPk`
share, as on AArch64 (`Proof/SlhDsa/AArch64/XmssDigits.lean`): it stores the
two halves of each of the `n` bytes at `S + oMsg` (`r4 = S`), high first, to
the bytes from `S + oDigits` (`digitByte_ok`, one byte at a time), summing
them in `r2`; then the three digits of the checksum (`tail_ok`). So the
`len` bytes there are the WOTS⁺ digits of the message (`digits_ok`, through
`wotsDigits_eq`). It writes `r0` to `r3` alone, and keeps `sp`, `rd`, `wr`,
`syms` and the flags Z and C (`Keep`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Xmss

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)

/-! ## Bytes -/

theorem wb_self (m : Mem) (a : Addr) (v : BitVec 8) : (m.writeW a v) a = v := by
  simp [Mem.writeW, Mem.write]

theorem wb_other (m : Mem) {a x : Addr} (v : BitVec 8) (h : x ≠ a) : (m.writeW a v) x = m x := by
  simp only [Mem.writeW]
  refine Mem.write_apply fun h' => h ?_
  have : (x - a).toNat = 0 := by omega
  have e : x - a = 0 := BitVec.eq_of_toNat_eq (by rw [this]; rfl)
  rw [← BitVec.sub_add_cancel x a, e]; simp

theorem frame_wb (m : Mem) (a : Addr) (v : BitVec 8) : Frame [⟨a, 1⟩] m (m.writeW a v) :=
  frame_write m a (n := 1) _ (by decide)

theorem at_ne (S : BitVec 32) {a c : Nat} (ha : a < 65536) (hc : c < 65536) (h : a ≠ c) : at' S a ≠ at' S c :=
  Offset.add_ofNat_ne _ (by omega) (by omega) h

theorem setw8 (v : Nat) : (BitVec.ofNat 32 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd v (by decide)

theorem shr_ofNat (v k : Nat) (hv : v < 2 ^ 32) :
    (BitVec.ofNat 32 v >>> k : BitVec 32) = BitVec.ofNat 32 (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

theorem and15 (v : Nat) (hv : v < 2 ^ 32) : (BitVec.ofNat 32 v &&& (15 : BitVec 32)) = BitVec.ofNat 32 (v % 16) := by
  rw [show (15 : BitVec 32) = BitVec.ofNat 32 (2 ^ 4 - 1) by decide]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show 2 ^ 4 - 1 < 2 ^ 32 by decide), Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem byte32 (x : Byte) : (x.setWidth 32 : BitVec 32) = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem sub_ofNat32 {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem frame_byte {rs : List Region} {m m' : Mem} (h : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 1⟩ r) : m' a = m a :=
  h a fun r hr => hd r hr a (Region.contains_self a 1)

/-- Byte `i` of `bytesAt`. -/
theorem getD_bytesAt' (m : Mem) (a : Addr) {L i : Nat} (hi : i < L) :
    (bytesAt m a L).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hi]

/-! ## The bytes of the message -/

/-- Byte `b` of the message at `S + oMsg`. -/
def msgByte (m : Mem) (S : BitVec 32) (b : Nat) : Nat := (m (at' S (Layout.oMsg + b))).toNat

/-- Digit `j` of the message's bytes: the high half of byte `j / 2` for an
even `j`, the low half for an odd one. -/
def nibD (m : Mem) (S : BitVec 32) (j : Nat) : Nat :=
  if j % 2 = 0 then msgByte m S (j / 2) / 16 else msgByte m S (j / 2) % 16

/-- The sum of the digits of the first `b` bytes. -/
def dsum (m : Mem) (S : BitVec 32) : Nat → Nat
  | 0 => 0
  | b + 1 => dsum m S b + (msgByte m S b / 16 + msgByte m S b % 16)

theorem dsum_le (m : Mem) (S : BitVec 32) : ∀ b, dsum m S b ≤ 30 * b
  | 0 => Nat.le_refl _
  | b + 1 => by
    have := dsum_le m S b
    have := (m (at' S (Layout.oMsg + b))).isLt
    simp only [dsum, msgByte]; omega

/-- After the digits of `b` bytes, from `s₀`. -/
structure DInv (s₀ : State) (S : BitVec 32) (b : Nat) (s : State) : Prop where
  r4 : s.gpr .r4 = S
  r2 : s.gpr .r2 = BitVec.ofNat 32 (dsum s₀.mem S b)
  other : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → s.gpr r = s₀.gpr r
  keep : Keep s₀ s
  dig : ∀ j < 2 * b, s.mem (at' S (Layout.oDigits + j)) = BitVec.ofNat 8 (nibD s₀.mem S j)
  frame : Frame [⟨at' S Layout.oDigits, 2 * b⟩] s₀.mem s.mem

/-- What the digits need of `scratch`. -/
structure Scr (s : State) (S : BitVec 32) : Prop where
  fit : S.toNat + 65536 ≤ 2 ^ 32
  wr : (⟨State.addr S, 65536⟩ : Region) ∈ s.wr

theorem Scr.inW {s : State} {S : BitVec 32} (h : Scr s S) {o n : Nat} (ho : o + n ≤ 65536) :
    InRegions s.wr (at' S o) n :=
  ⟨_, h.wr, Offset.contains_base _ ho (by omega)⟩

theorem Scr.inR {s : State} {S : BitVec 32} (h : Scr s S) {o n : Nat} (ho : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n :=
  inRegions_wr (h.inW ho)

theorem Scr.addr {s : State} {S : BitVec 32} (h : Scr s S) {o : Nat} (ho : o < 65536) :
    State.addr (S + BitVec.ofNat 32 o) = at' S o :=
  addr_at' (by have := h.fit; omega)

theorem Scr.keep {s t : State} {S : BitVec 32} (h : Scr s S) (k : Keep s t) : Scr t S :=
  ⟨h.fit, by rw [k.wr]; exact h.wr⟩

/-- The stores of byte `b` of the message: its halves to digits `2b` and `2b + 1`. -/
theorem digitByte_ok {s₀ : State} {S : BitVec 32} {b : Nat} (hb : b < 32) {is : List Instr} {s : State}
    {Q : State → Prop} (hw : Scr s₀ S) (hI : DInv s₀ S b s)
    (k : ∀ s', DInv s₀ S (b + 1) s' → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.Xmss.digitByte b ++ is)) s Q := by
  have eD : Layout.oDigits = 1536 := rfl
  have eM : Layout.oMsg = 1664 := rfl
  have hws : Scr s S := hw.keep hI.keep
  have hmb : s.mem (at' S (Layout.oMsg + b)) = s₀.mem (at' S (Layout.oMsg + b)) :=
    frame_byte hI.frame fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (.inr (by omega)) (by omega) (by omega)
  obtain ⟨x, hx⟩ : ∃ x, x = msgByte s₀.mem S b := ⟨_, rfl⟩
  have hx256 : x < 256 := by rw [hx]; exact (s₀.mem _).isLt
  simp only [Impl.SlhDsa.Arm.Xmss.digitByte, List.cons_append, List.nil_append]
  refine wp_ldrb (a := at' S (Layout.oMsg + b)) (by omega) (by rw [hI.r4]; exact hws.addr (by omega))
    (hws.inR (by omega)) fun s₁ u₁ => ?_
  have r1 : s₁.gpr .r0 = BitVec.ofNat 32 x := by rw [u₁.gpr, hmb, byte32, hx]; rfl
  refine wp_mov (eval_lsr (by decide)) fun s₂ u₂ => wp_dp (op := .and) (eval_imm (by decide)) fun s₃ u₃ => ?_
  have r2 : s₃.gpr .r1 = BitVec.ofNat 32 (x / 16) := by
    rw [u₃.other _ (by decide), u₂.gpr, r1, shr_ofNat _ _ (by omega)]
  have r3 : s₃.gpr .r0 = BitVec.ofNat 32 (x % 16) := by
    rw [u₃.gpr, u₂.other _ (by decide), r1]; exact and15 _ (by omega)
  have b3 : s₃.gpr .r4 = S := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hI.r4]
  have k3 : Keep s s₃ := ((upd_keep u₁).trans (upd_keep u₂)).trans (upd_keep u₃)
  refine wp_strb (a := at' S (Layout.oDigits + 2 * b)) (by omega) (by rw [b3]; exact hws.addr (by omega))
    (by rw [k3.wr]; exact hws.inW (by omega)) fun s₄ u₄ => ?_
  refine wp_strb (a := at' S (Layout.oDigits + 2 * b + 1)) (by omega) (by rw [u₄.gpr, b3]; exact hws.addr (by omega))
    (by rw [u₄.wr, k3.wr]; exact hws.inW (by omega)) fun s₅ u₅ => ?_
  refine wp_addr fun s₆ u₆ => wp_addr fun s₇ u₇ => k s₇ ?_
  have hm₇ : s₇.mem = (s.mem.writeW (at' S (Layout.oDigits + 2 * b)) (BitVec.ofNat 8 (x / 16))).writeW
      (at' S (Layout.oDigits + 2 * b + 1)) (BitVec.ofNat 8 (x % 16)) := by
    rw [u₇.mem, u₆.mem, u₅.mem, u₄.gpr, r3, u₄.mem, r2, u₃.mem, u₂.mem, u₁.mem, setw8, setw8]
  have hg : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → s₇.gpr r = s.gpr r := fun r h0 h1 h2 => by
    rw [u₇.other _ h2, u₆.other _ h2, u₅.gpr, u₄.gpr, u₃.other _ h0, u₂.other _ h1, u₁.other _ h0]
  have k7 : Keep s s₇ := ((k3.trans (mupd_keep u₄)).trans ((mupd_keep u₅).trans (upd_keep u₆))).trans (upd_keep u₇)
  refine ⟨by rw [hg _ (by decide) (by decide) (by decide), hI.r4], ?_,
    fun r h0 h1 h2 h3 => by rw [hg r h0 h1 h2, hI.other r h0 h1 h2 h3], hI.keep.trans k7, fun j hj => ?_, ?_⟩
  · rw [u₇.gpr, u₆.gpr, u₆.other _ (by decide), u₅.gpr, u₄.gpr, r2, r3, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hI.r2, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    simp only [dsum, msgByte] at hx ⊢; rw [hx]
  · rw [hm₇]
    by_cases h1 : j = 2 * b + 1
    · subst h1; rw [← Nat.add_assoc, wb_self]; simp only [nibD]
      rw [ite_eq_right (by omega), show (2 * b + 1) / 2 = b by omega, ← hx]
    · rw [wb_other _ _ (at_ne S (by omega) (by omega) (by omega))]
      by_cases h0 : j = 2 * b
      · subst h0; rw [wb_self]; simp only [nibD]
        rw [ite_eq_left (by omega), show 2 * b / 2 = b by omega, ← hx]
      · rw [wb_other _ _ (at_ne S (by omega) (by omega) (by omega)), hI.dig j (by omega)]
  · rw [hm₇]
    have hc : ∀ i < 2, Region.Sub ⟨at' S (Layout.oDigits + 2 * b + i), 1⟩ ⟨at' S Layout.oDigits, 2 * (b + 1)⟩ :=
      fun i hi => Offset.sub _ (by omega) (by omega)
    refine ((hI.frame.sub fun r hr => ?_).trans ((frame_wb _ _ _).sub fun r hr => ?_)).trans
      ((frame_wb _ _ _).sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, by have := hc 0 (by decide); rwa [Nat.add_zero] at this⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, hc 1 (by decide)⟩

/-- The stores of bytes `b` to `b + c - 1` of the message. -/
theorem bytes_ok {s₀ : State} {S : BitVec 32} (n : Nat) (hn : n ≤ 32) (hw : Scr s₀ S) :
    ∀ c b, b + c = n → ∀ {s : State} {is : List Instr} {Q : State → Prop}, DInv s₀ S b s →
      (∀ s', DInv s₀ S n s' → WP isa (.block is) s' Q) →
      WP isa (.block ((List.range' b c).flatMap Impl.SlhDsa.Arm.Xmss.digitByte ++ is)) s Q
  | 0, b, hbc, s, is, Q, hI, k => by
    have : b = n := by omega
    subst this; exact k s hI
  | c + 1, b, hbc, s, is, Q, hI, k => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    exact digitByte_ok (by omega) hw hI fun s' hI' => bytes_ok n hn hw c (b + 1) (by omega) hI' k

/-- After the digits and the checksum, from `s₀`. -/
structure DOut (s₀ : State) (S : BitVec 32) (n : Nat) (s : State) : Prop where
  other : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → s.gpr r = s₀.gpr r
  keep : Keep s₀ s
  dig : ∀ j < 2 * n, s.mem (at' S (Layout.oDigits + j)) = BitVec.ofNat 8 (nibD s₀.mem S j)
  csum : ∀ j < 3, s.mem (at' S (Layout.oDigits + 2 * n + j)) =
    BitVec.ofNat 8 ((Proof.SlhDsa.csumDigits (30 * n - dsum s₀.mem S n)).getD j 0)
  frame : Frame [⟨at' S Layout.oDigits, 2 * n + 3⟩] s₀.mem s.mem

/-- The tail of `Xmss.digits`: the checksum's three digits. -/
abbrev tailCode (n : Nat) : List Instr :=
  Impl.SlhDsa.Arm.movI .r3 (15 * 2 * n) ++ [.dp .sub .r3 .r3 (.reg .r2),
    .mov .r1 (.shifted .r3 .lsr 8), .dp .and .r1 .r1 (.imm 15), .strb .r1 .r4 (Layout.oDigits + 2 * n),
    .mov .r1 (.shifted .r3 .lsr 4), .dp .and .r1 .r1 (.imm 15), .strb .r1 .r4 (Layout.oDigits + 2 * n + 1),
    .dp .and .r1 .r3 (.imm 15), .strb .r1 .r4 (Layout.oDigits + 2 * n + 2)]

theorem tail_ok {s₀ : State} {S : BitVec 32} {n : Nat} (hn : n ≤ 32) (hw : Scr s₀ S)
    {s : State} {is : List Instr} {Q : State → Prop} (hI : DInv s₀ S n s)
    (k : ∀ s', DOut s₀ S n s' → WP isa (.block is) s' Q) :
    WP isa (.block (tailCode n ++ is)) s Q := by
  have eD : Layout.oDigits = 1536 := rfl
  have hws : Scr s S := hw.keep hI.keep
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = 30 * n - dsum s₀.mem S n := ⟨_, rfl⟩
  have hd := dsum_le s₀.mem S n
  have hcs32 : cs < 2 ^ 32 := by omega
  simp only [tailCode, List.append_assoc, List.cons_append, List.nil_append]
  refine movI_ok fun s₁ u₁ => wp_subr fun s₂ u₂ => ?_
  have r2 : s₂.gpr .r3 = BitVec.ofNat 32 cs := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), hI.r2, hcs, sub_ofNat32 (by omega) (by omega),
      show 15 * 2 * n = 30 * n by omega]
  have g2 : ∀ r, r ≠ .r3 → s₂.gpr r = s.gpr r := fun r h => by rw [u₂.other _ h, u₁.other _ h]
  have k2 : Keep s s₂ := (upd_keep u₁).trans (upd_keep u₂)
  refine wp_mov (eval_lsr (by decide)) fun s₃ u₃ => wp_dp (op := .and) (eval_imm (by decide)) fun s₄ u₄ => ?_
  have a4 : s₄.gpr .r1 = BitVec.ofNat 32 (cs / 2 ^ 8 % 16) := by
    rw [u₄.gpr, u₃.gpr, r2, shr_ofNat _ _ hcs32]
    exact and15 _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcs32)
  have b4 : s₄.gpr .r4 = S := by rw [u₄.other _ (by decide), u₃.other _ (by decide), g2 _ (by decide), hI.r4]
  have k4 : Keep s s₄ := (k2.trans (upd_keep u₃)).trans (upd_keep u₄)
  refine wp_strb (a := at' S (Layout.oDigits + 2 * n)) (by omega) (by rw [b4]; exact hws.addr (by omega))
    (by rw [k4.wr]; exact hws.inW (by omega)) fun s₅ u₅ => ?_
  refine wp_mov (eval_lsr (by decide)) fun s₆ u₆ => wp_dp (op := .and) (eval_imm (by decide)) fun s₇ u₇ => ?_
  have x3₅ : s₅.gpr .r3 = BitVec.ofNat 32 cs := by
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), r2]
  have a7 : s₇.gpr .r1 = BitVec.ofNat 32 (cs / 2 ^ 4 % 16) := by
    rw [u₇.gpr, u₆.gpr, x3₅, shr_ofNat _ _ hcs32]
    exact and15 _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcs32)
  have b7 : s₇.gpr .r4 = S := by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, b4]
  have k7 : Keep s s₇ := ((k4.trans (mupd_keep u₅)).trans (upd_keep u₆)).trans (upd_keep u₇)
  refine wp_strb (a := at' S (Layout.oDigits + 2 * n + 1)) (by omega) (by rw [b7]; exact hws.addr (by omega))
    (by rw [k7.wr]; exact hws.inW (by omega)) fun s₈ u₈ => ?_
  refine wp_dp (op := .and) (eval_imm (by decide)) fun s₉ u₉ => ?_
  have a9 : s₉.gpr .r1 = BitVec.ofNat 32 (cs % 16) := by
    rw [u₉.gpr, u₈.gpr, u₇.other .r3 (by decide), u₆.other .r3 (by decide), x3₅]
    exact and15 _ hcs32
  have k9 : Keep s s₉ := (k7.trans (mupd_keep u₈)).trans (upd_keep u₉)
  refine wp_strb (a := at' S (Layout.oDigits + 2 * n + 2)) (by omega)
    (by rw [u₉.other _ (by decide), u₈.gpr, b7]; exact hws.addr (by omega))
    (by rw [k9.wr]; exact hws.inW (by omega)) fun s₁₀ u₁₀ => k s₁₀ ?_
  have hm : s₁₀.mem = ((s.mem.writeW (at' S (Layout.oDigits + 2 * n)) (BitVec.ofNat 8 (cs / 2 ^ 8 % 16))).writeW
      (at' S (Layout.oDigits + 2 * n + 1)) (BitVec.ofNat 8 (cs / 2 ^ 4 % 16))).writeW
      (at' S (Layout.oDigits + 2 * n + 2)) (BitVec.ofNat 8 (cs % 16)) := by
    rw [u₁₀.mem, a9, u₉.mem, u₈.mem, a7, u₇.mem, u₆.mem, u₅.mem, a4, u₄.mem, u₃.mem, u₂.mem, u₁.mem,
      setw8, setw8, setw8]
  have hg : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → s₁₀.gpr r = s.gpr r := fun r _ h1 _ h3 => by
    rw [u₁₀.gpr, u₉.other _ h1, u₈.gpr, u₇.other _ h1, u₆.other _ h1, u₅.gpr, u₄.other _ h1,
      u₃.other _ h1, g2 _ h3]
  refine ⟨fun r h0 h1 h2 h3 => by rw [hg r h0 h1 h2 h3, hI.other r h0 h1 h2 h3],
    hI.keep.trans (k9.trans (mupd_keep u₁₀)), fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [hm, wb_other _ _ (at_ne S (by omega) (by omega) (by omega)),
      wb_other _ _ (at_ne S (by omega) (by omega) (by omega)),
      wb_other _ _ (at_ne S (by omega) (by omega) (by omega)), hI.dig j hj]
  · rw [hm, ← hcs]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [wb_other _ _ (at_ne S (by omega) (by omega) (by omega)),
        wb_other _ _ (at_ne S (by omega) (by omega) (by omega)), Nat.add_zero, wb_self]; rfl
    · rw [wb_other _ _ (at_ne S (by omega) (by omega) (by omega)), wb_self]; rfl
    · rw [wb_self]; rfl
  · rw [hm]
    have hc : ∀ i < 3, Region.Sub ⟨at' S (Layout.oDigits + 2 * n + i), 1⟩ ⟨at' S Layout.oDigits, 2 * n + 3⟩ :=
      fun i hi => Offset.sub _ (by omega) (by omega)
    refine (((hI.frame.sub fun r hr => ?_).trans ((frame_wb _ _ _).sub fun r hr => ?_)).trans
      ((frame_wb _ _ _).sub fun r hr => ?_)).trans ((frame_wb _ _ _).sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, by have := hc 0 (by decide); rwa [Nat.add_zero] at this⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, hc 1 (by decide)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, hc 2 (by decide)⟩

/-! ## The digits -/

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
    Proof.SlhDsa.nibbles X (n + 1) =
      Proof.SlhDsa.nibbles X n ++ [(X.getD n 0).toNat / 16, (X.getD n 0).toNat % 16] := by
  simp only [Proof.SlhDsa.nibbles]
  rw [List.range_succ, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Digit `c` of the nibbles. -/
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

/-- The checksum's sum over the nibbles of the message: `30n − dsum`. -/
theorem nibbles_csum (m : Mem) (S : BitVec 32) {N : Nat} (hN : N ≤ 32) :
    ∀ n ≤ N, ((Proof.SlhDsa.nibbles (bytesAt m (at' S Layout.oMsg) N) n).map (fun mi => 15 - mi)).sum =
      30 * n - dsum m S n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nibbles_snoc, List.map_append, List.sum_append, ih (by omega), getD_bytesAt' _ _ (by omega), ← at'_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dsum]
    have := dsum_le m S n
    have := (m (at' S (Layout.oMsg + n))).isLt
    simp only [msgByte] at *
    omega

variable {p : Params}

/-- `Xmss.digits`: from the `n` bytes at `S + oMsg` (`r4 = S`), their WOTS⁺
digits to the `len` bytes at `S + oDigits`; only `r0` to `r3` change. -/
theorem digits_ok (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hlg : p.lgw = 4)
    {s : State} {S : BitVec 32} {is : List Instr} {Q : State → Prop} (hS : s.gpr .r4 = S) (hw : Scr s S)
    (k : ∀ s', (∀ i < p.len, digitAt s'.mem S i = (wotsDigits p (bytesAt s.mem (at' S Layout.oMsg) p.n)).getD i 0) →
      Frame [⟨at' S Layout.oDigits, p.len⟩] s.mem s'.mem →
      (∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → s'.gpr r = s.gpr r) → Keep s s' →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.Xmss.digits ⟨p.n, p.len⟩ ++ is)) s Q := by
  have hn32 : p.n ≤ 32 := by rcases hn with e | e | e <;> rw [e] <;> decide
  rw [show Impl.SlhDsa.Arm.Xmss.digits ⟨p.n, p.len⟩ ++ is = .mov .r2 (.imm 0) ::
      ((List.range' 0 p.n).flatMap Impl.SlhDsa.Arm.Xmss.digitByte ++ (tailCode p.n ++ is)) by
    simp only [Impl.SlhDsa.Arm.Xmss.digits, tailCode, List.range_eq_range', List.append_assoc, List.cons_append,
      List.nil_append]]
  refine wp_mov (eval_imm (by decide)) fun s₁ u₁ => ?_
  have h0 : DInv s S 0 s₁ := ⟨by rw [u₁.other _ (by decide), hS], by rw [u₁.gpr]; rfl,
    fun r _ _ h2 _ => u₁.other _ h2, upd_keep u₁,
    fun j hj => absurd hj (by omega), by rw [u₁.mem]; exact Frame.refl _ _⟩
  refine bytes_ok p.n hn32 hw p.n 0 (by omega) h0 fun s₃ h₃ => ?_
  refine tail_ok hn32 hw h₃ fun s' h' => k s' (fun i hi => ?_) (by rw [hl]; exact h'.frame)
    (fun r h0 h1 h2 h3 => h'.other r h0 h1 h2 h3) h'.keep
  rw [Proof.SlhDsa.wotsDigits_eq p hlg hn]
  simp only [digitAt]
  by_cases h : i < 2 * p.n
  · rw [h'.dig i h, getD_app_l (by rw [nibbles_length]; exact h), nibbles_getD _ h,
      getD_bytesAt' _ _ (by omega), ← at'_add]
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

end VG.Proof.SlhDsa.Arm.Xmss
