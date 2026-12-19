module

-- separate module: the digits block, which xmssTree and xmssPk share

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sz
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Xmss
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
public import VerifiedGarbage.Proof.X25519.PPC64LE.Instr
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: the digits of a message

`Xmss.digits` (`Impl/SlhDsa/PPC64LE/Xmss.lean`), which `xmssTree` and
`xmssPk` share, as on AArch64 (`Proof/SlhDsa/AArch64/XmssDigits.lean`):
it stores the two halves of each of the `n` bytes at `S + oMsg`
(`r19 = S`), high first, to the bytes from `S + oDigits` (`digitByte_ok`,
one byte at a time), summing them in `r12`; then the three digits of the
checksum (`tail_ok`). So the `len` bytes there are the WOTS⁺ digits of the
message (`digits_ok`, through `wotsDigits_eq`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Xmss

open VG VG.PPC64LE
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_lbz wp_stb wp_lsr wp_and wp_add wp_sub wp_li wp_addi wp_subi eval_nonzero)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa.PPC64LE.TreeBase

/-! ## Bytes -/

theorem at_ne (S : Addr) {a c : Nat} (ha : a < 65536) (hc : c < 65536) (h : a ≠ c) : at' S a ≠ at' S c :=
  Offset.add_ofNat_ne S (by omega) (by omega) h

theorem setw8 (v : Nat) : (BitVec.ofNat 64 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd v (by decide)

theorem shr_ofNat (v k : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v >>> k : BitVec 64) = BitVec.ofNat 64 (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

theorem and15 (v : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v &&& BitVec.ofNat 64 15) = BitVec.ofNat 64 (v % 16) := by
  rw [show (BitVec.ofNat 64 15 : BitVec 64) = BitVec.ofNat 64 (2 ^ 4 - 1) by decide]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show 2 ^ 4 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## The bytes of the message -/

/-- Byte `b` of the message at `S + oMsg`. -/
def msgByte (m : Mem) (S : Addr) (b : Nat) : Nat := (m (at' S (Layout.oMsg + b))).toNat

/-- Digit `j` of the message's bytes: the high half of byte `j / 2` for an
even `j`, the low half for an odd one. -/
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

/-- The registers a block of the digits writes. -/
abbrev DRegs (r : Reg) : Prop := r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r9 ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r12

/-- After the digits of `b` bytes, from `s₀`. -/
structure DInv (s₀ : State) (S : Addr) (b : Nat) (s : State) : Prop where
  r19 : s.gpr .r19 = S
  r11 : s.gpr .r11 = BitVec.ofNat 64 15
  r12 : s.gpr .r12 = BitVec.ofNat 64 (dsum s₀.mem S b)
  r8 : s.gpr .r8 = BitVec.ofNat 64 b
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

theorem ne_sub {a n : Nat} (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 n != 0) = decide (a ≠ n) := by
  by_cases h : a = n
  · subst h; simp
  · have e : BitVec.ofNat 64 a - BitVec.ofNat 64 n ≠ 0 := fun e => h (by
      have := congrArg BitVec.toNat e
      have z : (0 : BitVec 64).toNat = 0 := rfl
      rw [z, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hn] at this
      omega)
    simp only [bne_iff_ne, ne_eq, e, not_false_eq_true, h, decide_true]

/-- A pass of the loop: the halves of byte `b` (`r8`) of the message to digits
`2b` and `2b + 1`, then `b + 1`, with `r10 = 0` after the last byte. -/
theorem digitStep_ok {s₀ : State} {S : Addr} {L : Impl.SlhDsa.PPC64LE.Layout} {b : Nat} (hn : L.n ≤ 32)
    (hb : b < L.n) {s : State} (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr) (hI : DInv s₀ S b s) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Xmss.digitStep L)) s fun s' =>
      DInv s₀ S (b + 1) s' ∧ s'.gpr .r10 = BitVec.ofNat 64 (b + 1) - BitVec.ofNat 64 L.n := by
  have eD : Layout.oDigits = 1856 := rfl
  have eM : Layout.oMsg = 1984 := rfl
  have hws : (⟨S, 65536⟩ : Region) ∈ s.wr := by rw [hI.wr]; exact hw
  have hmb : s.mem (at' S (Layout.oMsg + b)) = s₀.mem (at' S (Layout.oMsg + b)) :=
    byte_frame hI.frame (dig_region S (by omega) (by omega) (.inr (by omega)))
  obtain ⟨x, hx⟩ : ∃ x, x = msgByte s₀.mem S b := ⟨_, rfl⟩
  have hx256 : x < 256 := by rw [hx]; exact (s₀.mem _).isLt
  simp only [Impl.SlhDsa.PPC64LE.Xmss.digitStep]
  refine wp_add fun s₀' u₀ => ?_
  have a7 : s₀'.gpr .r7 = S + BitVec.ofNat 64 b := by rw [u₀.gpr, hI.r19, hI.r8]
  refine wp_lbz (a := at' S (Layout.oMsg + b)) (by decide) (by omega)
    (by rw [a7, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]) (by rw [u₀.rd, u₀.wr]; exact in_scr' hws (by omega))
    fun s₁ u₁ => ?_
  have r1 : s₁.gpr .r9 = BitVec.ofNat 64 x := by rw [u₁.gpr, u₀.mem, hmb, hx]; rfl
  refine wp_add fun s₁' u₁' => ?_
  have a7' : s₁'.gpr .r7 = S + BitVec.ofNat 64 (2 * b) := by
    rw [u₁'.gpr, u₁.other _ (by decide), a7, u₁.other _ (by decide), u₀.other _ (by decide), hI.r8,
      BitVec.add_assoc, ← BitVec.ofNat_add, show b + b = 2 * b by omega]
  refine wp_lsr (by decide) fun s₂ u₂ => wp_and fun s₃ u₃ => ?_
  have r2 : s₃.gpr .r10 = BitVec.ofNat 64 (x / 16) := by
    rw [u₃.other _ (by decide), u₂.gpr, u₁'.other _ (by decide), r1, shr_ofNat _ _ (by omega)]
  have r3 : s₃.gpr .r9 = BitVec.ofNat 64 (x % 16) := by
    rw [u₃.gpr, u₂.other _ (by decide), u₁'.other _ (by decide), r1, u₂.other _ (by decide),
      u₁'.other _ (by decide), u₁.other _ (by decide), u₀.other _ (by decide), hI.r11, and15 _ (by omega)]
  have a3 : s₃.gpr .r7 = S + BitVec.ofNat 64 (2 * b) := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), a7']
  have w3 : s₃.wr = s₀.wr := by rw [u₃.wr, u₂.wr, u₁'.wr, u₁.wr, u₀.wr, hI.wr]
  refine wp_stb (a := at' S (Layout.oDigits + 2 * b)) (by decide) (by omega)
    (by rw [a3, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]) (in_scr (by rw [w3]; exact hw) (by omega))
    fun s₄ u₄ => ?_
  refine wp_stb (a := at' S (Layout.oDigits + 2 * b + 1)) (by decide) (by omega)
    (by rw [u₄.gpr, a3, BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * b + (Layout.oDigits + 1) =
      Layout.oDigits + 2 * b + 1 by omega]) (in_scr (by rw [u₄.wr, w3]; exact hw) (by omega)) fun s₅ u₅ => ?_
  refine wp_add fun s₆ u₆ => wp_add fun s₇ u₇ => wp_addi (by decide) (by decide) fun s₈ u₈ =>
    wp_subi (by decide) (by omega) fun s₉ u₉ => WP.block_nil ⟨?_, ?_⟩
  · have hm₉ : s₉.mem = (s.mem.writeW (at' S (Layout.oDigits + 2 * b)) (BitVec.ofNat 8 (x / 16))).writeW
        (at' S (Layout.oDigits + 2 * b + 1)) (BitVec.ofNat 8 (x % 16)) := by
      rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.gpr, r3, u₄.mem, r2, u₃.mem, u₂.mem, u₁'.mem, u₁.mem, u₀.mem,
        setw8, setw8]
    have hg : ∀ r, DRegs r → s₉.gpr r = s.gpr r := fun r ⟨h7, h8, h9, h10, _, h12⟩ => by
      rw [u₉.other _ h10, u₈.other _ h8, u₇.other _ h12, u₆.other _ h12, u₅.gpr, u₄.gpr, u₃.other _ h9,
        u₂.other _ h10, u₁'.other _ h7, u₁.other _ h9, u₀.other _ h7]
    refine ⟨by rw [hg _ ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, hI.r19],
      by rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide),
        u₅.gpr, u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁'.other _ (by decide),
        u₁.other _ (by decide), u₀.other _ (by decide), hI.r11], ?_, ?_,
      fun r hr => by rw [hg r hr, hI.other r hr],
      by rw [u₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁'.sp, u₁.sp, u₀.sp, hI.sp],
      by rw [u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁'.rd, u₁.rd, u₀.rd, hI.rd],
      by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, w3], fun j hj => ?_, ?_⟩
    · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, u₆.gpr, u₆.other _ (by decide), u₅.gpr, u₄.gpr,
        r2, r3, u₃.other _ (by decide), u₂.other _ (by decide), u₁'.other _ (by decide), u₁.other _ (by decide),
        u₀.other _ (by decide), hI.r12, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      simp only [dsum, msgByte] at hx ⊢; rw [hx]
    · rw [u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.gpr,
        u₃.other _ (by decide), u₂.other _ (by decide), u₁'.other _ (by decide), u₁.other _ (by decide),
        u₀.other _ (by decide), hI.r8, ← BitVec.ofNat_add]
    · rw [hm₉, WriteBytes.writeW8_apply, WriteBytes.writeW8_apply]
      by_cases h1 : j = 2 * b + 1
      · subst h1; rw [← Nat.add_assoc, ite_eq_left rfl]; simp only [nibD]
        rw [ite_eq_right (by omega), show (2 * b + 1) / 2 = b by omega, ← hx]
      · rw [ite_eq_right (at_ne S (by omega) (by omega) (by omega))]
        by_cases h0 : j = 2 * b
        · subst h0; rw [ite_eq_left rfl]; simp only [nibD]
          rw [ite_eq_left (by omega), show 2 * b / 2 = b by omega, ← hx]
        · rw [ite_eq_right (at_ne S (by omega) (by omega) (by omega)), hI.dig j (by omega)]
    · rw [hm₉]
      have hc : ∀ i < 2, Region.Contains ⟨at' S Layout.oDigits, 2 * (b + 1)⟩ (at' S (Layout.oDigits + 2 * b + i)) 1 :=
        fun i hi => Offset.contains S (by omega) (by omega) (by omega)
      refine ((hI.frame.sub fun r hr => ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
        (List.mem_singleton_self _) _ ?_
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
      · have := hc 0 (by decide); rwa [Nat.add_zero] at this
      · exact hc 1 (by decide)
  · rw [u₉.gpr, u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁'.other _ (by decide), u₁.other _ (by decide), u₀.other _ (by decide), hI.r8,
      ← BitVec.ofNat_add]

/-- The loop over the message's bytes. -/
theorem digitsLoop_ok {s₀ : State} {S : Addr} {L : Impl.SlhDsa.PPC64LE.Layout} (hn : L.n ≤ 32) (hn1 : 1 ≤ L.n)
    (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr) {s : State} (hI : DInv s₀ S 0 s) :
    WP isa (.loop (.block (Impl.SlhDsa.PPC64LE.Xmss.digitStep L)) (.nonzero .d .r10)) s (DInv s₀ S L.n) := by
  refine WP.loop (M := isa) (Q := DInv s₀ S L.n)
    (fun (m : Nat) (t : State) => ∃ b, m = L.n - b ∧ b + 1 ≤ L.n ∧ DInv s₀ S b t) ?_ L.n s ⟨0, rfl, hn1, hI⟩
  rintro m t ⟨b, rfl, hb, hIb⟩
  refine WP.mono (digitStep_ok hn hb hw hIb) fun t' ⟨h1, h10⟩ => ?_
  have ev : isa.eval (.nonzero .d .r10) t' = some (decide (b + 1 ≠ L.n)) := by
    rw [eval_nonzero, h10, ne_sub (by omega) (by omega)]
  by_cases e : b + 1 = L.n
  · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp [e], _, by omega, b + 1, rfl, by omega, h1⟩

theorem sub_ofNat' {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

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

/-- The tail of `Xmss.digits`: the checksum's three digits. -/
theorem tail_ok {s₀ : State} {S : Addr} {n : Nat} (hn : n ≤ 32) (hw : (⟨S, 65536⟩ : Region) ∈ s₀.wr)
    {s : State} {is : List Instr} {Q : State → Prop} (hI : DInv s₀ S n s)
    (k : ∀ s', DOut s₀ S n s' → WP isa (.block is) s' Q) :
    WP isa (.block (([.li .r8 (15 * 2 * n), .sub .r8 .r8 .r12,
      .lsr .d .r10 .r8 8, .logic .and .r10 .r10 .r11, .stb .r10 .r19 (Layout.oDigits + 2 * n),
      .lsr .d .r10 .r8 4, .logic .and .r10 .r10 .r11, .stb .r10 .r19 (Layout.oDigits + 2 * n + 1),
      .logic .and .r10 .r8 .r11, .stb .r10 .r19 (Layout.oDigits + 2 * n + 2)] : List Instr) ++ is)) s Q := by
  have eD : Layout.oDigits = 1856 := rfl
  have hws : (⟨S, 65536⟩ : Region) ∈ s.wr := by rw [hI.wr]; exact hw
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = 30 * n - dsum s₀.mem S n := ⟨_, rfl⟩
  have hd := dsum_le s₀.mem S n
  have hcs64 : cs < 2 ^ 64 := by omega
  simp only [List.cons_append, List.nil_append]
  refine wp_li (by omega) fun s₁ u₁ => wp_sub fun s₂ u₂ => ?_
  have r2 : s₂.gpr .r8 = BitVec.ofNat 64 cs := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), hI.r12, hcs, ← sub_ofNat' (by omega) (by omega)]
  have g2 : ∀ r, r ≠ .r8 → s₂.gpr r = s.gpr r := fun r h => by rw [u₂.other _ h, u₁.other _ h]
  refine wp_lsr (by decide) fun s₃ u₃ => wp_and fun s₄ u₄ => ?_
  have a4 : s₄.gpr .r10 = BitVec.ofNat 64 (cs / 2 ^ 8 % 16) := by
    rw [u₄.gpr, u₃.gpr, r2, u₃.other _ (by decide), g2 _ (by decide), hI.r11, shr_ofNat _ _ hcs64,
      and15 _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcs64)]
  refine wp_stb (a := at' S (Layout.oDigits + 2 * n)) (by decide) (by omega)
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), g2 _ (by decide), hI.r19])
    (in_scr (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hws) (by omega)) fun s₅ u₅ => ?_
  refine wp_lsr (by decide) fun s₆ u₆ => wp_and fun s₇ u₇ => ?_
  have r8₅ : s₅.gpr .r8 = BitVec.ofNat 64 cs := by
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), r2]
  have a7 : s₇.gpr .r10 = BitVec.ofNat 64 (cs / 2 ^ 4 % 16) := by
    rw [u₇.gpr, u₆.gpr, r8₅, u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      g2 _ (by decide), hI.r11, shr_ofNat _ _ hcs64, and15 _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcs64)]
  have b7 : s₇.gpr .r19 = S := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      g2 _ (by decide), hI.r19]
  refine wp_stb (a := at' S (Layout.oDigits + 2 * n + 1)) (by decide) (by omega) (by rw [b7])
    (in_scr (by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hws) (by omega)) fun s₈ u₈ => ?_
  refine wp_and fun s₉ u₉ => ?_
  have a9 : s₉.gpr .r10 = BitVec.ofNat 64 (cs % 16) := by
    rw [u₉.gpr, u₈.gpr, u₇.other .r8 (by decide), u₆.other .r8 (by decide), r8₅, u₇.other .r11 (by decide),
      u₆.other .r11 (by decide), u₅.gpr, u₄.other .r11 (by decide), u₃.other .r11 (by decide), g2 .r11 (by decide),
      hI.r11, and15 _ hcs64]
  refine wp_stb (a := at' S (Layout.oDigits + 2 * n + 2)) (by decide) (by omega)
    (by rw [u₉.other _ (by decide), u₈.gpr, b7])
    (in_scr (by rw [u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hws) (by omega))
    fun s₁₀ u₁₀ => k s₁₀ ?_
  have hm : s₁₀.mem = ((s.mem.writeW (at' S (Layout.oDigits + 2 * n)) (BitVec.ofNat 8 (cs / 2 ^ 8 % 16))).writeW
      (at' S (Layout.oDigits + 2 * n + 1)) (BitVec.ofNat 8 (cs / 2 ^ 4 % 16))).writeW
      (at' S (Layout.oDigits + 2 * n + 2)) (BitVec.ofNat 8 (cs % 16)) := by
    rw [u₁₀.mem, a9, u₉.mem, u₈.mem, a7, u₇.mem, u₆.mem, u₅.mem, a4, u₄.mem, u₃.mem, u₂.mem, u₁.mem,
      setw8, setw8, setw8]
  have hg : ∀ r, DRegs r → s₁₀.gpr r = s.gpr r := fun r ⟨h7, h8, h9, h10, h11, h12⟩ => by
    rw [u₁₀.gpr, u₉.other _ h10, u₈.gpr, u₇.other _ h10, u₆.other _ h10, u₅.gpr, u₄.other _ h10,
      u₃.other _ h10, g2 _ h8]
  have ne : ∀ {a c : Nat}, a < 65536 → c < 65536 → a ≠ c → at' S a ≠ at' S c := fun ha hc h => at_ne S ha hc h
  refine ⟨fun r hr => by rw [hg r hr, hI.other r hr],
    by rw [u₁₀.sp, u₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, hI.sp],
    by rw [u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, hI.rd],
    by rw [u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, hI.wr], fun j hj => ?_,
    fun j hj => ?_, ?_⟩
  · rw [hm, WriteBytes.writeW8_apply, WriteBytes.writeW8_apply, WriteBytes.writeW8_apply,
      ite_eq_right (ne (by omega) (by omega) (by omega)), ite_eq_right (ne (by omega) (by omega) (by omega)),
      ite_eq_right (ne (by omega) (by omega) (by omega)), hI.dig j hj]
  · rw [hm, ← hcs, WriteBytes.writeW8_apply, WriteBytes.writeW8_apply, WriteBytes.writeW8_apply]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [Nat.add_zero, ite_eq_right (ne (by omega) (by omega) (by omega)),
        ite_eq_right (ne (by omega) (by omega) (by omega)), ite_eq_left rfl]; rfl
    · rw [ite_eq_right (ne (by omega) (by omega) (by omega)), ite_eq_left rfl]; rfl
    · rw [ite_eq_left rfl]; rfl
  · rw [hm]
    have hc : ∀ i < 3, Region.Contains ⟨at' S Layout.oDigits, 2 * n + 3⟩ (at' S (Layout.oDigits + 2 * n + i)) 1 :=
      fun i hi => Offset.contains S (by omega) (by omega) (by omega)
    refine (((hI.frame.sub fun r hr => ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
      (List.mem_singleton_self _) _ (hc 1 (by decide))).writeW (List.mem_singleton_self _) _ (hc 2 (by decide))
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩
    · have := hc 0 (by decide); rwa [Nat.add_zero] at this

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
    Proof.SlhDsa.nibbles X (n + 1) = Proof.SlhDsa.nibbles X n ++ [(X.getD n 0).toNat / 16, (X.getD n 0).toNat % 16] := by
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
theorem nibbles_csum (m : Mem) (S : Addr) {N : Nat} (hN : N ≤ 32) :
    ∀ n ≤ N, ((Proof.SlhDsa.nibbles (bytesAt m (at' S Layout.oMsg) N) n).map (fun mi => 15 - mi)).sum =
      30 * n - dsum m S n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nibbles_snoc, List.map_append, List.sum_append, ih (by omega), getD_bytesAt _ _ (by omega), at_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dsum]
    have := dsum_le m S n
    have := (m (at' S (Layout.oMsg + n))).isLt
    simp only [msgByte] at *
    omega

variable {p : Params}

/-- `Xmss.digits`: from the `n` bytes at `S + oMsg` (`r19 = S`), their WOTS⁺
digits to the `len` bytes at `S + oDigits`; only `r7` to `r12` change. -/
theorem digits_ok (hz : Sz p) {s : State} {S : Addr} (hS : s.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr) :
    WP isa (Impl.SlhDsa.PPC64LE.Xmss.digits ⟨p.n, p.len⟩) s fun s' =>
      (∀ i < p.len, digitAt s'.mem S i = (wotsDigits p (bytesAt s.mem (at' S Layout.oMsg) p.n)).getD i 0) ∧
      Frame [⟨at' S Layout.oDigits, p.len⟩] s.mem s'.mem ∧
      (∀ r, DRegs r → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hn32 := hz.n32
  have hl := hz.len
  unfold Impl.SlhDsa.PPC64LE.Xmss.digits
  refine WP.seq (wp_li (by decide) fun s₁ u₁ => wp_li (by decide) fun s₂ u₂ => wp_li (by decide) fun s₃ u₃ =>
    WP.block_nil (WP.seq (WP.mono (digitsLoop_ok (L := ⟨p.n, p.len⟩) hn32 (by show 1 ≤ p.n; have := hz.n16; omega) hw ?_)
      fun s₄ h₄ => ?_)))
  · exact ⟨by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hS],
      by rw [u₃.other _ (by decide), u₂.gpr], by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl,
      u₃.gpr, fun r ⟨_, h8, _, _, h11, h12⟩ => by rw [u₃.other _ h8, u₂.other _ h11, u₁.other _ h12],
      by rw [u₃.sp, u₂.sp, u₁.sp], by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr],
      fun j hj => absurd hj (by omega), by rw [u₃.mem, u₂.mem, u₁.mem]; exact Frame.refl _ _⟩
  rw [← List.append_nil (Impl.SlhDsa.PPC64LE.Xmss.digitsTail _)]
  refine tail_ok hn32 hw h₄ fun s' h' => WP.block_nil ⟨fun i hi => ?_, by rw [hl]; exact h'.frame,
    h'.other, h'.sp, h'.rd, h'.wr⟩
  rw [Proof.SlhDsa.wotsDigits_eq p hz.lgw hz.nv]
  simp only [digitAt]
  by_cases h : i < 2 * p.n
  · rw [h'.dig i h, getD_app_l (by rw [nibbles_length]; exact h), nibbles_getD _ h,
      getD_bytesAt _ _ (by omega), at_add]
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

end VG.Proof.SlhDsa.PPC64LE.Xmss
