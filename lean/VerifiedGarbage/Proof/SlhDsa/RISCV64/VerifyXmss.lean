module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sz
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Verify
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V: `xmssPk`

`xmssPk(scratch = a0, idx = a1, sig = a2)` (`Impl/SlhDsa/RISCV64/Verify.lean`)
meets `xmssPkContract` for any single-lane `thash` `t1` that meets
`thash4Contract (famOf p) 1 p.n` (`xmssPk_correct`). It saves the caller's
`s2`–`s9` and `ra` in frame 1, keeps `scratch`, `idx` and `sig` in `s2`–`s4`
and computes the digits of the message at `oMsg` (`entry_ok`, through
`digits_ok`). Throughout (`XK`), it keeps those, the caller's `s0`, `s1`,
`s10` and `s11`, the stack pointer, the permissions, `Env`, the saved
registers and the digits, and changes memory only in `changes p S` and the
`t4Stack` bytes below the stack pointer: in lane 0 of `A` and of `B` past
their `PK.seed` and `a16`, in `work[0..workUsed)` and at `oMsg` (`Safe`).

Each chain `c` (`s5`) runs alone in lane 0 of `A`, from its digit to step 14
(`chain_ok`), its end then copied to lane 0 of `B` at `c·n`; `T_len` of the
ends in lane 0 of `B` is the WOTS⁺ public key (`wotsPk_ok`); the `h′` heights
of the authentication path, in lane 0 of `A` (`path_ok`), give the root,
copied to `oMsg`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.XmssPk

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (layout)
open VG.Proof.SlhDsa (adrsOf)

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

theorem and1 (v : Nat) (hv : v < 2 ^ 64) : (BitVec.ofNat 64 v &&& BitVec.ofNat 64 1) = BitVec.ofNat 64 (v % 2) :=
  andm v 1 hv (by decide)

theorem byte64 (x : Byte) : (x.setWidth 64 : BitVec 64) = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem w8_self (m : Mem) (a : Addr) (b : Byte) : (m.writeW a b) a = b := by
  rw [WriteBytes.writeW8_apply]; simp

theorem w8_other (m : Mem) {a x : Addr} (b : Byte) (h : x ≠ a) : (m.writeW a b) x = m x := by
  rw [WriteBytes.writeW8_apply, ite_eq_right_iff.mpr (fun e => absurd e h)]

theorem at_ne (S : Addr) {a c : Nat} (ha : a < 65536) (hc : c < 65536) (h : a ≠ c) : at' S a ≠ at' S c :=
  Offset.add_ofNat_ne S (by omega) (by omega) h

theorem frame_w8 (m : Mem) (a : Addr) (b : Byte) : Frame [⟨a, 1⟩] m (m.writeW a b) := frame_writeW m a b

theorem sub_ofNat' {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sub_ne0 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : a ≠ b) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
  intro e
  have e2 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have := congrArg (· + BitVec.ofNat 64 b) e
    simp only [BitVec.sub_add_cancel] at this
    rw [this]; simp
  have := congrArg BitVec.toNat e2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact h this

/-- `a - b ≠ 0` of two counters. -/
theorem sub_bne {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = true from bne_iff_ne.mpr (sub_ne0 ha hb h)]
    simp [h]

theorem sub_beq {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = false from beq_eq_false_iff_ne.mpr (sub_ne0 ha hb h)]
    simp [h]

theorem bytesAt_add (m : Mem) (a : Addr) (k l : Nat) :
    bytesAt m a (k + l) = bytesAt m a k ++ bytesAt m (a + BitVec.ofNat 64 k) l := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, addr_add]

theorem bytesAt_take' (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  have e := bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.take_left' (by simp [bytesAt])]

theorem bytesAt_drop_take (m : Mem) (a : Addr) {d k L : Nat} (h : d + k ≤ L) :
    ((bytesAt m a L).drop d).take k = bytesAt m (a + BitVec.ofNat 64 d) k := by
  have e := bytesAt_add m a d (L - d)
  rw [Nat.add_sub_cancel' (by omega)] at e
  rw [e, List.drop_left' (by simp [bytesAt]), bytesAt_take' _ _ (by omega)]

theorem bytesAt_flat (m : Mem) (b : Addr) (n : Nat) : ∀ k, bytesAt m b (k * n) =
    (List.range k).flatMap fun c => bytesAt m (b + BitVec.ofNat 64 (c * n)) n
  | 0 => by simp [bytesAt]
  | k + 1 => by
    rw [Nat.succ_mul, bytesAt_add, bytesAt_flat m b n k, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

theorem xmssSigLen_eq (p : Params) : p.xmssSigLen = p.len * p.n + p.hp * p.n := by
  simp only [Params.xmssSigLen]; rw [Nat.add_mul]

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

theorem digits_eq (p : Params) : Xmss.digits (layout p) =
    ([.li .t4 0, .li .t3 15] : List Instr) ++ (List.range' 0 p.n).flatMap Xmss.digitByte ++
    ([.li .t5 ((30 * p.n : Nat) : Int), .sub .t5 .t5 .t4,
      .shift .srl .d .t2 .t5 8, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n),
      .shift .srl .d .t2 .t5 4, .logic .and .t2 .t2 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n + 1),
      .logic .and .t2 .t5 .t3, .store .b .t2 .s2 (Layout.oDigits + 2 * p.n + 2)] : List Instr) := by
  simp only [Xmss.digits, layout, List.range_eq_range']
  rw [show ((15 : Int) * 2 * (p.n : Int)) = ((30 * p.n : Nat) : Int) by omega]

/-- `Xmss.digits`: from the `n` bytes at `S + oMsg` (`s2 = S`), their WOTS⁺
digits to the `len` bytes at `S + oDigits`; only `t0`, `t2`–`t5` change. -/
theorem digits_ok (hz : Sz p) {s : State} {S : Addr} {is : List Instr} {Q : State → Prop}
    (hS : s.gpr .s2 = S) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr)
    (k : ∀ s', (∀ i < p.len, digitAt s'.mem S i = (wotsDigits p (bytesAt s.mem (at' S Layout.oMsg) p.n)).getD i 0) →
      Frame [⟨at' S Layout.oDigits, p.len⟩] s.mem s'.mem → (∀ r, DRegs r → s'.gpr r = s.gpr r) →
      s'.sp = s.sp → s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (Xmss.digits (layout p) ++ is)) s Q := by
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

/-! ## What `xmssPk` may write, and what it keeps -/

/-- An offset range of `scratch` the code writes after its entry: `thash`'s
work, the message at `oMsg`, or lane 0 of `A` or `B` past its `PK.seed` and
`a16`. -/
def Safe (p : Params) (o l : Nat) : Prop :=
  (Layout.oW ≤ o ∧ o + l ≤ Layout.oW + workUsed) ∨ (Layout.oMsg ≤ o ∧ o + l ≤ Layout.oMsg + 64) ∨
    (Layout.laneA 0 + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneA 0 + Layout.strideA) ∨
    (Layout.laneB 0 + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneB 0 + Layout.strideB)

/-- What it keeps: the saved registers and the digits (below `oMsg`), the
lanes' `PK.seed` and `a16`, and the hash value at `oW + oMid`. -/
def Prot (p : Params) (o l : Nat) : Prop :=
  o + l ≤ Layout.oMsg ∨ (∃ k < 4, (Layout.laneA k ≤ o ∧ o + l ≤ Layout.laneA k + p.n + 16) ∨
      (Layout.laneB k ≤ o ∧ o + l ≤ Layout.laneB k + p.n + 16)) ∨ (3456 ≤ o ∧ o + l ≤ 3488)

theorem Safe.apart (hz : Sz p) {o l o' l' : Nat} (h : Safe p o l) (h' : Prot p o' l') :
    o + l ≤ o' ∨ o' + l' ≤ o := by
  have hn32 := hz.n32
  simp only [Safe, Prot, workUsed, Layout.oW, Layout.oMsg, laneA_eq, laneB_eq, Layout.strideA,
    Layout.strideB] at h h'
  rcases h' with h' | ⟨k, hk, h'⟩ | h'
  · omega
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
  · omega

theorem Safe.lt (hz : Sz p) {o l : Nat} (h : Safe p o l) : o + l ≤ 65536 := by
  have hn32 := hz.n32
  simp only [Safe, workUsed, Layout.oW, Layout.oMsg, laneA_eq, laneB_eq, Layout.strideA, Layout.strideB] at h
  omega

theorem Prot.lt (hz : Sz p) {o l : Nat} (h : Prot p o l) : o + l ≤ 65536 := by
  have hn32 := hz.n32
  simp only [Prot, Layout.oMsg, laneA_eq, laneB_eq] at h
  omega

theorem Safe.sub (hz : Sz p) {o l : Nat} (h : Safe p o l) (S : Addr) :
    ∃ R ∈ changes p S, Region.Sub ⟨at' S o, l⟩ R := by
  have hn32 := hz.n32
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨at' S Layout.oW, workUsed⟩, by simp [changes], Offset.sub S h₁ h₂⟩
  · exact ⟨⟨at' S Layout.oMsg, 64⟩, by simp [changes], Offset.sub S h₁ h₂⟩
  · refine ⟨⟨at' S (Layout.laneA 0 + p.n + 16), Layout.strideA - p.n - 16⟩, ?_, Offset.sub S h₁ (by
      simp only [Layout.strideA] at h₂ ⊢; omega)⟩
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_cons_self⟩))
  · refine ⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, ?_, Offset.sub S h₁ (by
      simp only [Layout.strideB] at h₂ ⊢; omega)⟩
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_cons_of_mem _ List.mem_cons_self⟩))

theorem env_prot {o l : Nat} (h : EnvRange p o l) : Prot p o l := by
  rcases h with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨k, hk, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
  · exact .inr (.inl ⟨k, hk, .inr ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
  · exact .inr (.inr ⟨by decide, by decide⟩)

/-- Every part of `scratch` the functions may change is in it. -/
theorem changes_sub (hz : Sz p) (S : Addr) : ∀ r ∈ changes p S, Region.Sub r ⟨S, 65536⟩ := by
  have hn32 := hz.n32
  intro r hr
  have hs : ∀ {o l : Nat}, o + l ≤ 65536 → Region.Sub ⟨at' S o, l⟩ ⟨S, 65536⟩ := fun h => sub_scr S h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hs (by decide)
      · exact hs (by decide)
    · obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
      have hk' := List.mem_range.mp hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hs (by simp only [laneA_eq, Layout.strideA]; omega)
      · exact hs (by simp only [laneB_eq, Layout.strideB]; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals exact hs (by decide)

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- What holds throughout `xmssPk`, from its entry state `σ`, with `scratch`
at `S`, the signature at `sig`, and the digits `D`. -/
structure XK (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (t : State) : Prop where
  reg : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩
  s2 : t.gpr .s2 = S
  s3 : t.gpr .s3 = σ.gpr .a1
  s4 : t.gpr .s4 = sig
  kept : ∀ r ∈ [Reg.s0, .s1, .s10, .s11], t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  env : Env p t.mem S pk a
  saved : ∀ i (h : i < Verify.xsaved.length), t.mem.readW (at' S (128 + 8 * i)) 64 = σ.gpr Verify.xsaved[i]
  dig : ∀ i < p.len, digitAt t.mem S i = D.getD i 0
  frame : Frame (changes p S ++ [below σ.sp t4Stack]) σ.mem t.mem

/-- The registers `XK` speaks of. -/
abbrev XR : List Reg := [.s0, .s1, .s2, .s3, .s4, .s10, .s11]

theorem XK.wS {t : State} (hx : XK p σ S sig pk a D t) : (⟨S, 65536⟩ : Region) ∈ t.wr := by
  rw [hx.wr]; exact regions_scr hx.reg

theorem XK.fit {t : State} (hx : XK p σ S sig pk a D t) : S.toNat + 65536 ≤ 2 ^ 64 := by
  have := hx.reg.scr_fit; simpa [scratchLen] using this

/-- A range apart from every safe one and from the stack. -/
theorem prot_disj (hz : Sz p) (hstk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩) {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack)
    {o' l' : Nat} (h' : Prot p o' l') : ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r := by
  intro r hr
  rcases hW r hr with ⟨o, l, rfl, hs⟩ | rfl
  · exact Offset.disjoint S (hs.apart hz h').symm (by have := h'.lt hz; omega) (by have := hs.lt hz; omega)
  · exact (hstk.sub_right (sub_scr S (h'.lt hz))).symm

/-- `XK` past code that keeps the registers `XR` and writes safe ranges and the stack only. -/
theorem XK.ofFrame (hz : Sz p) {t t' : State} (hx : XK p σ S sig pk a D t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ XR, t'.gpr r = t.gpr r)
    {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack) : XK p σ S sig pk a D t' := by
  have hn32 := hz.n32
  have hl := hz.len
  have hD : ∀ {o' l' : Nat}, Prot p o' l' → ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r :=
    fun h' => prot_disj hz hx.reg.stk_scr hW h'
  refine ⟨hx.reg, by rw [hg _ (by simp), hx.s2], by rw [hg _ (by simp), hx.s3], by rw [hg _ (by simp), hx.s4],
    fun r hr => by rw [hg r ((by decide : ∀ r ∈ [Reg.s0, .s1, .s10, .s11], r ∈ XR) r hr), hx.kept r hr],
    by rw [hsp, hx.sp], by rw [hrd, hx.rd], by rw [hwr, hx.wr],
    env_frame hn32 hx.env hf fun he => hD (env_prot he), fun i hi => ?_, fun i hi => ?_,
    hx.frame.trans (hf.sub fun r hr => ?_)⟩
  · have hi' : i < 9 := hi
    rw [readW_frame hf (hD (o' := 128 + 8 * i) (l' := 8) (.inl (by simp only [Layout.oMsg]; omega)))]
    exact hx.saved i hi
  · simp only [digitAt]
    rw [byte_frame hf (hD (o' := Layout.oDigits + i) (l' := 1) (.inl (by simp only [Layout.oMsg, Layout.oDigits]; omega)))]
    exact hx.dig i hi
  · rcases hW r hr with ⟨o, l, rfl, hs⟩ | rfl
    · obtain ⟨R, hR', hs'⟩ := hs.sub hz S
      exact ⟨R, List.mem_append_left _ hR', hs'⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩

/-- `XK` past a block that writes registers outside `XR` and safe ranges only. -/
theorem XK.step (hz : Sz p) {t t' : State} (hx : XK p σ S sig pk a D t) {R : List Reg}
    (hR : ∀ r ∈ XR, r ∉ R) (hk : Keep R t t') {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) : XK p σ S sig pk a D t' :=
  hx.ofFrame hz hk.rd hk.wr hk.sp (fun r hr => hk.get r (hR r hr)) hf fun r hr => .inl (hW r hr)

/-- The signature's bytes are the entry's. -/
theorem XK.sigB (hz : Sz p) {t : State} (hx : XK p σ S sig pk a D t) {o l : Nat} (h : o + l ≤ p.xmssSigLen) :
    bytesAt t.mem (sig + BitVec.ofNat 64 o) l = bytesAt σ.mem (sig + BitVec.ofNat 64 o) l := by
  have hsig : (⟨sig, p.xmssSigLen⟩ : Region) ∈ [(⟨sig, p.xmssSigLen⟩ : Region)] := List.mem_singleton_self _
  have hsl : sig.toNat + p.xmssSigLen ≤ 2 ^ 64 := hx.reg.rd_fit _ hsig
  refine bytesAt_frame hx.frame (fun r hr => ?_) (by omega)
  rcases List.mem_append.mp hr with hr | hr
  · exact ((hx.reg.rd_scr _ hsig).sub_left (Offset.sub_base sig h)).sub_right (changes_sub hz S r hr)
  · simp only [List.mem_singleton] at hr; subst hr
    exact (hx.reg.stk_rd _ hsig).symm.sub_left (Offset.sub_base sig h)

/-- The signature is readable. -/
theorem XK.inSig {t : State} (hx : XK p σ S sig pk a D t) {o l : Nat} (h : o + l ≤ p.xmssSigLen) (hl : 0 < l) :
    InRegions (t.rd ++ t.wr) (sig + BitVec.ofNat 64 o) l := by
  have hsig : (⟨sig, p.xmssSigLen⟩ : Region) ∈ [(⟨sig, p.xmssSigLen⟩ : Region)] := List.mem_singleton_self _
  have hsl : sig.toNat + p.xmssSigLen ≤ 2 ^ 64 := hx.reg.rd_fit _ hsig
  refine ⟨_, List.mem_append_left _ (by rw [hx.rd, hx.reg.rd_eq]; exact hsig),
    Offset.contains_base sig (by omega) (by omega)⟩

/-- The signature is apart from `scratch`. -/
theorem XK.dsig {t : State} (hx : XK p σ S sig pk a D t) {o l o' l' : Nat} (h : o + l ≤ p.xmssSigLen)
    (h' : o' + l' ≤ 65536) : Region.Disjoint ⟨at' S o', l'⟩ ⟨sig + BitVec.ofNat 64 o, l⟩ :=
  ((hx.reg.rd_scr _ (List.mem_singleton_self _)).sub_left (Offset.sub_base sig h)).symm.sub_left (sub_scr S h')

end

/-! ## The prologue and the digits -/

theorem xpro_eq : Verify.xpro = saveRegsAt 128 .a0 Verify.xsaved ++
    [Thash4.mov .s2 .a0, Thash4.mov .s3 .a1, Thash4.mov .s4 .a2] := rfl

/-- The prologue and the digits. -/
theorem entry_ok (hz : Sz p) {σ : State} {S : Addr} (hS : σ.gpr .a0 = S)
    (hR : Regions σ S [⟨σ.gpr .a2, p.xmssSigLen⟩] ⟨S, 0⟩) {pk a : List Byte} (hE : Env p σ.mem S pk a) :
    WP isa (.block (Verify.xpro ++ Xmss.digits (layout p) ++ ([.li .s5 0] : List Instr))) σ fun t =>
      XK p σ S (σ.gpr .a2) pk a (wotsDigits p (bytesAt σ.mem (at' S Layout.oMsg) p.n)) t ∧
        t.gpr .s5 = BitVec.ofNat 64 0 := by
  have hn32 := hz.n32
  have hl := hz.len
  have eD : Layout.oDigits = 832 := rfl
  have eM : Layout.oMsg = 960 := rfl
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  have hwS := regions_scr hR
  rw [xpro_eq, List.append_assoc, List.append_assoc]
  refine saveRegsAt_ok (by decide) (by rw [hS]; exact al_at hR.scr_al (by omega) (by decide))
    (by rw [hS]; exact in_scr hwS (by decide)) fun s₁ k₁ sv₁ f₁ => ?_
  rw [hS] at sv₁ f₁
  have f₁' : Frame [⟨at' S 128, 72⟩] σ.mem s₁.mem := f₁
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
  have hd₁ : ∀ {o l : Nat}, (o + l ≤ 128 ∨ 200 ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S 128, 72⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by decide)
  have hd₂ : ∀ {o l : Nat}, (o + l ≤ Layout.oDigits ∨ Layout.oDigits + p.len ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S Layout.oDigits, p.len⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by rw [eD, hl]; omega)
  have hM : bytesAt s₁.mem (at' S Layout.oMsg) p.n = bytesAt σ.mem (at' S Layout.oMsg) p.n :=
    bytesAt_frame f₁' (hd₁ (by rw [eM]; omega) (by rw [eM]; omega)) (by omega)
  have hF : Frame ([(⟨at' S 128, 72⟩ : Region)] ++ [⟨at' S Layout.oDigits, p.len⟩]) σ.mem s₆.mem := by
    rw [u₆.mem]
    exact (f₁'.mono fun r hr => List.mem_append_left _ hr).trans (hfd.mono fun r hr => List.mem_append_right _ hr)
  refine ⟨⟨hR, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩, ?_⟩
  · rw [hg₆ _ (by decide) (by decide), h2]
  · rw [hg₆ _ (by decide) (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), k₁.get _ (by simp)]
  · rw [hg₆ _ (by decide) (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), k₁.get _ (by simp)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (hg₆ _ (by decide) (by decide)).trans (g₄ _ (by decide) (by decide) (by decide))
  · rw [u₆.sp, hsp₅, u₄.sp, u₃.sp, u₂.sp, k₁.sp]
  · rw [u₆.rd, hrd₅, u₄.rd, u₃.rd, u₂.rd, k₁.rd]
  · rw [u₆.wr, hwr₅, u₄.wr, u₃.wr, u₂.wr, k₁.wr]
  · refine env_frame hn32 hE hF fun he r hr => ?_
    have hp := (env_prot he)
    rcases List.mem_append.mp hr with hr | hr
    · refine hd₁ ?_ (hp.lt hz) r hr
      rcases he with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [laneA_eq, laneB_eq, oW_eq, oMid_eq] <;> omega
    · refine hd₂ ?_ (hp.lt hz) r hr
      rcases he with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [laneA_eq, laneB_eq, oW_eq, oMid_eq, eD] <;> omega
  · have hi' : i < 9 := hi
    rw [u₆.mem, readW_frame hfd (hd₂ (o := 128 + 8 * i) (l := 8) (by rw [eD]; omega) (by omega))]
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
  · rw [u₆.gpr]


/-! ## Calling the single-lane `thash` -/

/-- The contract of the single-lane `thash`. -/
abbrev t1K (p : Params) : Contract isa := thash4Contract (famOf p) 1 p.n

/-- Code that meets it, as `WP.callAny` takes it. -/
abbrev T1Ok (p : Params) (t1 : Prog isa) : Prop :=
  ∀ s, (t1K p).pre s → ∃ t s', Exec isa t1 s t s' ∧ abiPreserved s s' ∧ (t1K p).post s s'

/-- Lane 0 of `A` or of `B`. -/
def Lane1 (o st : Nat) : Prop := (o = 1024 ∧ st = 128) ∨ (o = 3488 ∧ st = 2208)

theorem Lane1.facts {o st : Nat} (h : Lane1 o st) :
    1024 ≤ o ∧ o + st ≤ 5696 ∧ (o + st ≤ 2048 ∨ 3488 ≤ o) ∧ o % 8 = 0 ∧ st % 8 = 0 ∧ st < 4096 ∧ o < 4096 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem ceg {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

/-- The regions a call of `thash` on the lane at `S + o` is given. -/
def t1wr (S : Addr) (o st : Nat) : List Region := [⟨at' S o, 1 * st⟩, ⟨at' S Layout.oW, workLen⟩]

theorem t1cov {s : State} {S : Addr} {o st : Nat} (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hl : Lane1 o st) :
    Covers ([] ++ t1wr S o st) (s.rd ++ s.wr) ∧ Covers (t1wr S o st) s.wr := by
  obtain ⟨-, hol, -⟩ := hl.facts
  have h : Covers (t1wr S o st) s.wr := Covers.of_sub fun r hr => by
    simp only [t1wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hscr, o, rfl, by show o + 1 * st ≤ 65536; omega⟩
    · exact ⟨_, hscr, Layout.oW, rfl, by show Layout.oW + workLen ≤ 65536; simp only [workLen, oW_eq]; decide⟩
  exact ⟨by rw [List.nil_append]; exact fun a n hi => InRegions.rdwr (h a n hi), h⟩

/-- The callee's precondition, at the entry of a call of `thash` on the lane at `S + o`. -/
theorem t1pre {F : Thash4Fam} {n : Nat} {s : State} {S : Addr} {o st len : Nat}
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0) (hl : Lane1 o st)
    (h0 : s.gpr .a0 = at' S o) (h1 : s.gpr .a1 = BitVec.ofNat 64 st) (h2 : s.gpr .a2 = BitVec.ofNat 64 len)
    (h3 : s.gpr .a3 = at' S (o + n + 32)) (h4 : s.gpr .a4 = at' S Layout.oW)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : n + 32 + n ≤ st) (hlo : F.LenOk n len)
    (hspa : s.sp.toNat % 16 = 0) (hsp : t4Stack ≤ s.sp.toNat) (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hr : F.Ready s.mem (at' S Layout.oW) (bytesAt s.mem (at' S o) n)) :
    (thash4Contract F 1 n).pre (s.callEntry.withRegions [] (t1wr S o st)) := by
  obtain ⟨ho, hol, hdis, ho8, hs8, hst, -⟩ := hl.facts
  have hst' : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega
  have g0 := ceg (s := s) [] (t1wr S o st) (r := .a0) (by decide)
  have g1 := ceg (s := s) [] (t1wr S o st) (r := .a1) (by decide)
  have g2 := ceg (s := s) [] (t1wr S o st) (r := .a2) (by decide)
  have g3 := ceg (s := s) [] (t1wr S o st) (r := .a3) (by decide)
  have g4 := ceg (s := s) [] (t1wr S o st) (r := .a4) (by decide)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [g0, g1, g2, g3, g4, h0, h1, h2, h3, h4, hst', hlen', State.withRegions_sp,
    State.callEntry_sp, State.withRegions_mem, State.callEntry_mem, oW_eq, workLen]
  · rfl
  · exact disj_scr S (by omega) (by omega) (by decide)
  · rw [toNat_at (by omega)]; omega
  · rw [toNat_at (by omega)]; omega
  · exact al_at hS (by omega) ho8
  · exact hs8
  · exact al_at hS (by omega) (by decide)
  · exact hlp
  · exact hlm
  · exact hll
  · rw [at_add, Nat.add_assoc]
  · exact hno
  · exact hspa
  · exact hsp
  · exact hstk.sub_right (sub_scr S (by omega))
  · exact hstk.sub_right (sub_scr S (by decide))
  · exact hlo
  · rw [← oW_eq]; exact hr

/-- A call of the single-lane `thash` on the lane at `S + o`. -/
theorem t1call_ok {p : Params} {t1 : Prog isa} (hv : T1Ok p t1) (hd : sdepth t1 ≤ t4Stack) (name : String)
    {s : State} {S : Addr} {o st len : Nat}
    (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0)
    (hl : Lane1 o st)
    (h0 : s.gpr .a0 = at' S o) (h1 : s.gpr .a1 = BitVec.ofNat 64 st) (h2 : s.gpr .a2 = BitVec.ofNat 64 len)
    (h3 : s.gpr .a3 = at' S (o + p.n + 32)) (h4 : s.gpr .a4 = at' S Layout.oW)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : p.n + 32 + p.n ≤ st)
    (hlo : (famOf p).LenOk p.n len)
    (hspa : s.sp.toNat % 16 = 0) (hsp : t4Stack ≤ s.sp.toNat) (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hr : (famOf p).Ready s.mem (at' S Layout.oW) (bytesAt s.mem (at' S o) p.n)) {Q : State → Prop}
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      bytesAt s'.mem (at' S (o + p.n + 32)) p.n =
        (famOf p).th (bytesAt s.mem (at' S o) p.n) (bytesAt s.mem (at' S o) len) p.n →
      Frame [⟨at' S (o + p.n + 32), p.n⟩, ⟨at' S Layout.oW, workUsed⟩, below s.sp t4Stack] s.mem s'.mem →
      Q s') :
    WP isa (.call name t1) s Q := by
  obtain ⟨-, -, -, -, -, hst, -⟩ := hl.facts
  have hst' : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega
  have hpre := t1pre (F := famOf p) (n := p.n) hfit hS hl h0 h1 h2 h3 h4 hlp hlm hll hno hlo hspa hsp hstk hr
  have hcov := t1cov (s := s) hscr hl
  refine WP.callAny (k := t1K p) hv hpre hcov.1 hcov.2 (fun s' hrd hwr hsp' _ hpr hpost =>
    k s' hrd hwr hsp' hpr ?_ ?_) (by unfold t4Stack at hd; omega)
  · obtain ⟨hout, _⟩ := hpost
    have e1 := hout 0 (by decide)
    simp only [outAt, msg, key, ceg _ _ (show Reg.a0 ∉ linkRegs by decide),
      ceg _ _ (show Reg.a1 ∉ linkRegs by decide), ceg _ _ (show Reg.a2 ∉ linkRegs by decide),
      ceg _ _ (show Reg.a3 ∉ linkRegs by decide), h0, h1, h2, h3, hst', hlen', Nat.zero_mul, BitVec.add_zero,
      State.withRegions_mem, State.callEntry_mem] at e1
    exact e1
  · obtain ⟨_, hfr⟩ := hpost
    simp only [State.withRegions_mem, State.callEntry_mem] at hfr
    refine hfr.sub fun r hr => ?_
    simp only [thash4Changes, List.range_one, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, State.withRegions_sp, State.callEntry_sp] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨⟨at' S (o + p.n + 32), p.n⟩, List.mem_cons_self, ?_⟩
      simp only [outAt, ceg _ _ (show Reg.a3 ∉ linkRegs by decide), h3, Nat.zero_mul, BitVec.add_zero]
      exact fun _ h => h
    · refine ⟨⟨at' S Layout.oW, workUsed⟩, by simp, ?_⟩
      simp only [ceg _ _ (show Reg.a4 ∉ linkRegs by decide), h4]; exact fun _ h => h
    · exact ⟨below s.sp t4Stack, by simp, fun _ h => h⟩

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- The registers the arguments of a call of `thash` set. -/
abbrev AR : List Reg := [.a0, .a1, .a2, .a3, .a4]

/-- What the arguments of a call of `thash` on the lane at `o` leave, from `t`. -/
def ArgsPost (p : Params) (S : Addr) (t : State) (o st len : Nat) (u : State) : Prop :=
  Only AR t u ∧ u.gpr .a0 = at' S o ∧ u.gpr .a1 = BitVec.ofNat 64 st ∧
    u.gpr .a2 = BitVec.ofNat 64 len ∧ u.gpr .a3 = at' S (o + p.n + 32) ∧ u.gpr .a4 = at' S Layout.oW

/-- The arguments of a call of `thash` on the lane at `o`. -/
theorem targs1_ok (hz : Sz p) {o st len : Nat} (hl : Lane1 o st) (hll : len ≤ st) {t : State} {S : Addr}
    (h2 : t.gpr .s2 = S) :
    WP isa (.block (thashArgs (layout p) o st len)) t (ArgsPost p S t o st len) := by
  have hn := hz.n32
  obtain ⟨hol, hoh, -, -, -, hst, ho⟩ := hl.facts
  simp only [thashArgs, List.append_assoc, List.cons_append, List.nil_append, Layout.msgOff, layout]
  rw [← List.append_nil (lea .a4 .s2 Layout.oW)]
  refine lea_ok (Or.inr (by decide)) (by omega) fun t₁ o₁ e₁ => ?_
  refine movV_ok (by omega) fun t₂ o₂ e₂ => ?_
  refine movV_ok (by omega) fun t₃ o₃ e₃ => ?_
  refine wp_addi (by omega) fun t₄ u₄ => ?_
  refine lea_ok (Or.inr (by decide)) (by rw [oW_eq]; decide) fun t₅ o₅ e₅ => WP.block_nil ?_
  refine ⟨((((o₁.trans o₂).trans o₃).trans (upd_only u₄)).trans o₅).mono (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide), e₁, h2]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), e₂]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), e₃]
  · rw [o₅.get _ (by decide), u₄.gpr, o₃.get _ (by decide), o₂.get _ (by decide), e₁, h2, at_add,
      Nat.add_assoc]
  · rw [e₅, u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide), o₁.get _ (by decide), h2]

/-- A call of the single-lane `thash` on lane 0 of `A` or `B` (`o`), with
messages of `len` bytes: the output, at `o + n + 32`, is the tweakable hash
of the lane's message with the key `PK.seed`; the rest of the lanes and of
`scratch` below `oW` is as it was. -/
theorem th1_ok (hz : Sz p) {t1 : Prog isa} (hv : T1Ok p t1) (hd : sdepth t1 ≤ t4Stack) (name : String)
    {o st len : Nat} (hl : Lane1 o st) (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st)
    (hlo : (famOf p).LenOk p.n len) {t : State} (hx : XK p σ S sig pk a D t) {Q : State → Prop}
    (k : ∀ t', XK p σ S sig pk a D t' → (∀ r ∈ preserved, t'.gpr r = t.gpr r) →
      bytesAt t'.mem (at' S (o + p.n + 32)) p.n = (famOf p).th pk (bytesAt t.mem (at' S o) len) p.n →
      (∀ o' l', (o' + l' ≤ 2048 ∨ 3488 ≤ o') → o' + l' ≤ 65536 →
        (o' + l' ≤ o + p.n + 32 ∨ o + p.n + 32 + p.n ≤ o') →
        bytesAt t'.mem (at' S o') l' = bytesAt t.mem (at' S o') l') → Q t') :
    WP isa (thashCall (layout p) name t1 o st len) t Q := by
  have hn := hz.n32
  have hn16 := hz.n16
  obtain ⟨hol, hoh, -, -, -, hst, ho⟩ := hl.facts
  refine WP.seq (WP.mono (targs1_ok hz hl hll hx.s2) fun u hu => ?_)
  obtain ⟨ou, u0, u1, u2, u3, u4⟩ := hu
  have xu : XK p σ S sig pk a D u := hx.step hz (by decide) ou.keep (W := []) (by rw [ou.mem]; exact Frame.refl _ _)
    fun r hr => absurd hr List.not_mem_nil
  have hkey : bytesAt u.mem (at' S o) p.n = pk := by
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact xu.env.seedA 0 (by decide)
    · exact xu.env.seedB 0 (by decide)
  refine t1call_ok hv hd name (s := u) (S := S) (o := o) (st := st) (len := len)
    xu.wS xu.fit xu.reg.scr_al hl u0 u1 u2 u3 u4 hlp hlm hll
    (by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) hlo
    (by rw [xu.sp]; exact xu.reg.sp_al) (by rw [xu.sp]; exact xu.reg.sp_le) (by rw [xu.sp]; exact xu.reg.stk_scr)
    (by rw [hkey]; exact xu.env.ready) fun t' h₁ h₂ h₃ h₄ h₆ h₇ => ?_
  rw [hkey, ou.mem] at h₆
  rw [ou.mem, xu.sp] at h₇
  have hW : ∀ r ∈ [(⟨at' S (o + p.n + 32), p.n⟩ : Region), ⟨at' S Layout.oW, workUsed⟩, below σ.sp t4Stack],
      (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine .inl ⟨_, _, rfl, ?_⟩
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inl ⟨by simp only [laneA_eq]; omega, by simp only [laneA_eq, Layout.strideA]; omega⟩))
      · exact .inr (.inr (.inr ⟨by simp only [laneB_eq]; omega, by simp only [laneB_eq, Layout.strideB]; omega⟩))
    · exact .inl ⟨_, _, rfl, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
    · exact .inr rfl
  refine k t' (hx.ofFrame hz (h₁.trans ou.rd) (h₂.trans ou.wr) (h₃.trans ou.sp) (fun r hr => by
      rw [h₄ r (by revert hr; revert r; decide)]; exact ou.get _ (by revert hr; revert r; decide)) h₇ hW)
    (fun r hr => by rw [h₄ r hr]; exact ou.get _ (by revert hr; revert r; decide)) h₆
    fun o' l' h₁' h₂' h₃' => ?_
  refine bytesAt_frame (n := l') h₇ (fun r hr => ?_) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact disj_scr S h₃' h₂' (by omega)
  · exact disj_scr S (by simp only [oW_eq, workUsed]; omega) h₂' (by decide)
  · exact (xu.reg.stk_scr.sub_right (sub_scr S h₂')).symm

end

/-! ## The chains -/

/-- Chain `c`'s value from the signature. -/
abbrev Xc (p : Params) (σ : State) (sig : Addr) (c : Nat) : List Byte :=
  bytesAt σ.mem (sig + BitVec.ofNat 64 (c * p.n)) p.n

/-- Chain `c`'s end, `chain(sig_c, d_c, 15 - d_c)`. -/
def chainEnd (p : Params) (σ : State) (sig : Addr) (pk a : List Byte) (D : List Nat) (c : Nat) : List Byte :=
  chain p (Xc p σ sig c) (D.getD c 0) (15 - D.getD c 0) pk (adrsOf a 0 (σ.gpr .a1).toNat c 0)

/-- Where chain `c`'s end goes: lane 0 of `B`'s message, at `c·n`. -/
def endAt (p : Params) (c : Nat) : Nat := Layout.laneB 0 + p.n + 32 + c * p.n

theorem digit_byte (m : Mem) (S : Addr) (i : Nat) :
    (m (at' S (Layout.oDigits + i))).setWidth 64 = BitVec.ofNat 64 (digitAt m S i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [digitAt, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- A write of 4 bytes at `a` keeps the 4 bytes at `b`, apart from it. -/
theorem keep4 {m m' : Mem} {S : Addr} {a b : Nat} (hf : Frame [⟨at' S a, 4⟩] m m') (h : a + 4 ≤ b ∨ b + 4 ≤ a)
    (ha : a + 4 ≤ 65536) (hb : b + 4 ≤ 65536) : bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S (by omega) hb ha) (by decide)

/-- Writes below `oW` keep the lanes `B`. -/
theorem keepLow {m m' : Mem} {S : Addr} {W : List Region} (hf : Frame W m m')
    (hW : ∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ o + l ≤ 2048) {o' l' : Nat} (h₁ : 3488 ≤ o') (h₂ : o' + l' ≤ 65536) :
    bytesAt m' (at' S o') l' = bytesAt m (at' S o') l' :=
  bytesAt_frame hf (fun r hr => by
    obtain ⟨o, l, rfl, h⟩ := hW r hr
    exact disj_scr S (by omega) h₂ (by omega)) (by omega)

theorem len_n (hz : Sz p) : p.len * p.n + p.n + 32 ≤ 2208 := by
  rcases hz.nv with e | e | e <;> rw [hz.len, e] <;> decide

theorem fokX (hz : Sz p) : FamOk p := FamOk.of_fam7 hz.fam

theorem chain_zero (X pk : List Byte) (i : Nat) (adrs : Adrs) : chain p X i 0 pk adrs = X := by
  simp [chain]

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- Before chain `c`: the ends of the chains before it in lane 0 of `B`. -/
structure CI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (c : Nat) (t : State) :
    Prop where
  xk : XK p σ S sig pk a D t
  s5 : t.gpr .s5 = BitVec.ofNat 64 c
  ends : ∀ c' < c, bytesAt t.mem (at' S (endAt p c')) p.n = chainEnd p σ sig pk a D c'

/-- Before step `j` of chain `c`: lane 0 of `A`'s address fields and value. -/
structure SI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (c j : Nat) (t : State) :
    Prop where
  xk : XK p σ S sig pk a D t
  s5 : t.gpr .s5 = BitVec.ofNat 64 c
  s6 : t.gpr .s6 = BitVec.ofNat 64 j
  fld : bytesAt t.mem (at' S (Layout.laneA 0 + p.n + 16)) 12 =
    toByte 0 4 ++ toByte (σ.gpr .a1).toNat 4 ++ toByte c 4
  val : bytesAt t.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
    chain p (Xc p σ sig c) (D.getD c 0) (j - D.getD c 0) pk (adrsOf a 0 (σ.gpr .a1).toNat c 0)
  ends : ∀ c' < c, bytesAt t.mem (at' S (endAt p c')) p.n = chainEnd p σ sig pk a D c'

theorem sig_c {c : Nat} (hc : c < p.len) : c * p.n + p.n ≤ p.xmssSigLen := by
  have := Nat.mul_le_mul_right p.n (show c + 1 ≤ p.len by omega)
  rw [Nat.succ_mul] at this
  rw [xmssSigLen_eq]; omega

/-- The start of chain `c`: its digit to `s6`, lane 0 of `A`'s address
fields, and the signature's value as its message. -/
theorem chainStart_ok (hz : Sz p) {c : Nat} (hc : c < p.len) {t : State} (hI : CI p σ S sig pk a D c t) :
    WP isa (.block (Verify.chainStart p)) t fun u => SI p σ S sig pk a D c (D.getD c 0) u ∧
      u.gpr .t0 = BitVec.ofNat 64 (D.getD c 0) - BitVec.ofNat 64 15 := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  have hn8 := hz.n8
  have hl := hz.len
  have hx := hI.xk
  have eA : Layout.laneA 0 = 1024 := rfl
  have eD : Layout.oDigits = 832 := rfl
  have h8n : 8 * (p.n / 8) = p.n := by omega
  have hcn := sig_c hc
  have hfit := hx.fit
  simp only [Verify.chainStart, layout, Layout.adrsOff, Layout.msgOff, List.append_assoc, List.cons_append,
    List.nil_append]
  refine wp_add fun t₁ u₁ => ?_
  have e1 : t₁.gpr .t3 = S + BitVec.ofNat 64 c := by rw [u₁.gpr, hx.s2, hI.s5]
  refine wp_lbu (a := at' S (Layout.oDigits + c)) (by decide) (by rw [e1, addr_add, Nat.add_comm])
    (by rw [u₁.rd, u₁.wr]; exact in_scr' hx.wS (by rw [eD]; omega)) fun t₂ u₂ => ?_
  have d2 : t₂.gpr .s6 = BitVec.ofNat 64 (D.getD c 0) := by
    rw [u₂.gpr, u₁.mem, digit_byte, hx.dig c hc]
  have g2 : t₂.gpr .s2 = S := by rw [u₂.other _ (by decide), u₁.other _ (by decide), hx.s2]
  have w2 : t₂.wr = t.wr := by rw [u₂.wr, u₁.wr]
  refine setField_ok (b := .s2) (by decide) (by rw [eA]; omega)
    (by rw [g2]; exact al4_at hx.reg.scr_al (by rw [eA]; omega) (by rw [eA]; omega))
    (by rw [g2, w2]; exact in_scr hx.wS (by rw [eA]; omega)) fun t₃ P₃ => ?_
  have g3 : t₃.gpr .s2 = S := by rw [P₃.keep.get _ (by decide), g2]
  refine setFieldR_ok (b := .s2) (r := .s3) (by decide) (by decide) (by rw [eA]; omega)
    (by rw [g3, P₃.keep.wr, w2]; exact in_scr hx.wS (by rw [eA]; omega)) fun t₄ P₄ => ?_
  have g4 : t₄.gpr .s2 = S := by rw [P₄.keep.get _ (by decide), g3]
  refine setFieldR_ok (b := .s2) (r := .s5) (by decide) (by decide) (by rw [eA]; omega)
    (by rw [g4, P₄.keep.wr, P₃.keep.wr, w2]; exact in_scr hx.wS (by rw [eA]; omega)) fun t₅ P₅ => ?_
  refine wp_mv fun t₆ u₆ => mulN_ok hz.nv (r := .t4) (tmp := .t5) (by decide) fun t₇ o₇ e₇ =>
    wp_add fun t₈ u₈ => ?_
  have K5 : Keep [.t0] t₂ t₅ := ((P₃.keep.trans P₄.keep).trans P₅.keep).mono (by decide)
  have K8 : Keep [.t3, .s6, .t0, .t4, .t5] t t₈ :=
    (((((upd_only u₁).trans (upd_only u₂)).keep.trans K5).trans
      (((upd_only u₆).trans o₇).trans (upd_only u₈)).keep)).mono (by decide)
  have m8 : t₈.mem = t₅.mem := by rw [u₈.mem, o₇.mem, u₆.mem]
  have f₃ := P₃.frame
  have f₄ := P₄.frame
  have f₅ := P₅.frame
  rw [g2] at f₃
  rw [g3] at f₄
  rw [g4] at f₅
  have F8 : Frame [⟨at' S (Layout.laneA 0 + p.n + 16), 4⟩, ⟨at' S (Layout.laneA 0 + p.n + 20), 4⟩,
      ⟨at' S (Layout.laneA 0 + p.n + 24), 4⟩] t.mem t₈.mem := by
    rw [m8, ← u₁.mem, ← u₂.mem]
    exact ((f₃.mono (by simp)).trans (f₄.mono (by simp))).trans (f₅.mono (by simp))
  have sfA : ∀ {o l : Nat}, Layout.laneA 0 + p.n + 16 ≤ o → o + l ≤ Layout.laneA 0 + Layout.strideA →
      ∃ o' l', (⟨at' S o, l⟩ : Region) = ⟨at' S o', l'⟩ ∧ Safe p o' l' :=
    fun h₁ h₂ => ⟨_, _, rfl, .inr (.inr (.inl ⟨h₁, h₂⟩))⟩
  have X₈ : XK p σ S sig pk a D t₈ := hx.step hz (by decide) K8 F8 fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact sfA (by omega) (by rw [Layout.strideA]; omega)
  have g8 : t₈.gpr .s2 = S := by rw [K8.get _ (by decide), hx.s2]
  have e8 : t₈.gpr .t4 = sig + BitVec.ofNat 64 (c * p.n) := by
    have s4₇ : t₇.gpr .s4 = sig := by rw [← u₈.other _ (by decide)]; exact X₈.s4
    have s5₅ : t₅.gpr .s5 = BitVec.ofNat 64 c := by
      rw [K5.get _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hI.s5]
    rw [u₈.gpr, e₇, u₆.gpr, s5₅, s4₇, ← BitVec.ofNat_mul, BitVec.add_comm]
  refine copyWordsU_ok (t := .s2) (sr := .t4) (by decide) (by decide) (d₁ := 0)
    (d₂ := Layout.laneA 0 + (p.n + 32)) (w := p.n / 8) (by omega) (by rw [eA]; omega)
    (by rw [g8]; exact al_at hx.reg.scr_al (by rw [eA]; omega) (by rw [eA]; omega))
    ⟨by rw [e8, BitVec.add_zero, h8n]; exact X₈.inSig hcn (by omega),
      by rw [g8, h8n]; exact in_scr X₈.wS (by rw [eA]; omega),
      by rw [g8, e8, BitVec.add_zero, h8n]; exact X₈.dsig hcn (by rw [eA]; omega), by omega⟩
    fun t₉ k₉ f₉ b₉ => ?_
  rw [g8, h8n] at f₉ b₉
  rw [e8, BitVec.add_zero, X₈.sigB hz hcn] at b₉
  refine wp_subi (imm := 15) (by decide) fun t₁₀ u₁₀ => WP.block_nil ?_
  have X₉ : XK p σ S sig pk a D t₉ := X₈.step hz (by decide) k₉ f₉ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact sfA (by omega) (by rw [Layout.strideA, eA]; omega)
  have X₁₀ : XK p σ S sig pk a D t₁₀ := X₉.step hz (by decide) (upd_only u₁₀).keep (W := [])
    (by rw [u₁₀.mem]; exact Frame.refl _ _) fun r hr => absurd hr List.not_mem_nil
  have s6₉ : t₉.gpr .s6 = BitVec.ofNat 64 (D.getD c 0) := by
    rw [k₉.get _ (by decide), u₈.other _ (by decide), o₇.get _ (by decide), u₆.other _ (by decide),
      P₅.keep.get _ (by decide), P₄.keep.get _ (by decide), P₃.keep.get _ (by decide), d2]
  have s5₉ : t₉.gpr .s5 = BitVec.ofNat 64 c := by
    rw [k₉.get _ (by decide), K8.get _ (by decide), hI.s5]
  have m10 : t₁₀.mem = t₉.mem := u₁₀.mem
  -- the fields
  have b3 := P₃.bytes
  have b4 := P₄.bytes
  have b5 := P₅.bytes
  rw [g2] at b3
  rw [g3, P₃.keep.get _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hx.s3] at b4
  rw [g4, P₄.keep.get _ (by decide), P₃.keep.get _ (by decide), u₂.other _ (by decide),
    u₁.other _ (by decide), hI.s5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at b5
  have hfld : bytesAt t₅.mem (at' S (Layout.laneA 0 + p.n + 16)) 12 =
      toByte 0 4 ++ toByte (σ.gpr .a1).toNat 4 ++ toByte c 4 := by
    rw [show (12 : Nat) = 4 + (4 + 4) from rfl, bytesAt_add, bytesAt_add, addr_add, addr_add,
      show Layout.laneA 0 + p.n + 16 + 4 = Layout.laneA 0 + p.n + 20 by omega,
      show Layout.laneA 0 + p.n + 16 + (4 + 4) = Layout.laneA 0 + p.n + 24 by omega,
      show Layout.laneA 0 + p.n + 20 + 4 = Layout.laneA 0 + p.n + 24 by omega]
    rw [keep4 f₅ (by omega) (by rw [eA]; omega) (by rw [eA]; omega),
      keep4 f₄ (by omega) (by rw [eA]; omega) (by rw [eA]; omega), b3,
      keep4 f₅ (by omega) (by rw [eA]; omega) (by rw [eA]; omega), b4, b5, List.append_assoc]
  refine ⟨⟨X₁₀, by rw [u₁₀.other _ (by decide), s5₉], by rw [u₁₀.other _ (by decide), s6₉], ?_, ?_,
    fun c' hc' => ?_⟩, by rw [u₁₀.gpr, s6₉]⟩
  · rw [m10, bytesAt_frame f₉ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), m8, hfld]
  · rw [m10, show Layout.laneA 0 + p.n + 32 = Layout.laneA 0 + (p.n + 32) by omega, b₉, Nat.sub_self,
      chain_zero]
  · have hcl : c' * p.n + p.n ≤ p.len * p.n := by
      have := Nat.mul_le_mul_right p.n (show c' + 1 ≤ p.len by omega); rw [Nat.succ_mul] at this; exact this
    have hln := len_n hz
    have hE : endAt p c' = 3488 + p.n + 32 + c' * p.n := by simp only [endAt, laneB_eq]
    rw [m10, keepLow (W := [⟨at' S (Layout.laneA 0 + (p.n + 32)), p.n⟩]) f₉ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, _, rfl, by rw [eA]; omega⟩)
        (by rw [hE]; omega) (by rw [hE]; omega),
      keepLow F8 (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨_, _, rfl, by rw [eA]; omega⟩)
        (by rw [hE]; omega) (by rw [hE]; omega), hI.ends c' hc']

end

theorem chain_step {X pk : List Byte} {a : List Byte} (ha : a.length = 16) {idx c d j : Nat} (h : d ≤ j) :
    chain p X d (j + 1 - d) pk (adrsOf a 0 idx c 0) =
      F p pk (adrsOf a 0 idx c j) (chain p X d (j - d) pk (adrsOf a 0 idx c 0)) := by
  rw [show j + 1 - d = (j - d) + 1 by omega, ← Proof.SlhDsa.chain_add, show d + (j - d) = j by omega]
  simp only [chain, List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero,
    Proof.SlhDsa.setHashAddress_adrsOf ha]

/-- The bytes of lane 0 of `A` (or `B`), `PK.seed ‖ a16 ‖ fields ‖ M`. -/
theorem lane_bytes (m : Mem) (S : Addr) (o n lf lm : Nat) :
    bytesAt m (at' S o) (n + (16 + (lf + lm))) = bytesAt m (at' S o) n ++ (bytesAt m (at' S (o + n)) 16 ++
      bytesAt m (at' S (o + n + 16)) lf) ++ bytesAt m (at' S (o + n + 16 + lf)) lm := by
  rw [bytesAt_add, bytesAt_add, bytesAt_add, addr_add, addr_add, addr_add]
  simp only [List.append_assoc, Nat.add_assoc]

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- Step `j` of chain `c`: the hash address `j`, one `F`. -/
theorem stepBody_ok (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    {c j : Nat} (hc : c < p.len) (hdj : D.getD c 0 ≤ j) (hj : j < 15) {t : State}
    (hI : SI p σ S sig pk a D c j t) :
    WP isa (Verify.stepBody p f) t fun u => SI p σ S sig pk a D c (j + 1) u ∧
      u.gpr .t0 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 15 := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  have hn8 := hz.n8
  have hx := hI.xk
  have eA : Layout.laneA 0 = 1024 := rfl
  have ha := env_a16 hx.env
  have hpk := env_pk hx.env
  unfold Verify.stepBody
  simp only [layout, Layout.adrsOff]
  refine WP.seq ?_
  rw [← List.append_nil (setFieldR .s2 _ .s6)]
  refine setFieldR_ok (b := .s2) (r := .s6) (by decide) (by decide) (by rw [eA]; omega)
    (by rw [hx.s2]; exact in_scr hx.wS (by rw [eA]; omega)) fun t₁ P₁ => WP.block_nil ?_
  have f₁ := P₁.frame
  have b₁ := P₁.bytes
  rw [hx.s2] at f₁ b₁
  rw [hI.s6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at b₁
  have X₁ : XK p σ S sig pk a D t₁ := hx.step hz (by decide) P₁.keep f₁ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, _, rfl, .inr (.inr (.inl ⟨by omega, by rw [Layout.strideA, eA]; omega⟩))⟩
  have kA : ∀ {o' l' : Nat}, (o' + l' ≤ 1024 + p.n + 28 ∨ 1024 + p.n + 32 ≤ o') → o' + l' ≤ 65536 →
      bytesAt t₁.mem (at' S o') l' = bytesAt t.mem (at' S o') l' := fun h₁ h₂ =>
    bytesAt_frame f₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by rw [eA]; omega) h₂ (by rw [eA]; omega)) (by omega)
  have hmsg : bytesAt t₁.mem (at' S Layout.oA) (2 * p.n + 32) =
      pk ++ adrsOf a 0 (σ.gpr .a1).toNat c j ++
        chain p (Xc p σ sig c) (D.getD c 0) (j - D.getD c 0) pk (adrsOf a 0 (σ.gpr .a1).toNat c 0) := by
    rw [show 2 * p.n + 32 = p.n + (16 + (12 + (4 + p.n))) by omega, bytesAt_add, bytesAt_add, bytesAt_add,
      bytesAt_add, addr_add, addr_add, addr_add, addr_add]
    rw [show Layout.oA = Layout.laneA 0 from rfl, X₁.env.seedA 0 (by decide), X₁.env.adrsA 0 (by decide),
      kA (by rw [eA]; omega) (by rw [eA]; omega), hI.fld,
      show Layout.laneA 0 + p.n + 16 + 12 = Layout.laneA 0 + p.n + 28 by omega, b₁,
      show Layout.laneA 0 + p.n + 28 + 4 = Layout.laneA 0 + p.n + 32 by omega,
      kA (by rw [eA]; omega) (by rw [eA]; omega), hI.val]
    simp only [adrsOf, List.append_assoc]
  refine WP.seq (th1_ok hz hv hd f.t1name (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩)
    (by omega) (by omega) (by simp only [Layout.strideA]; omega) (fokX hz).lenF X₁
    fun t₂ X₂ pr₂ out₂ keep₂ => ?_)
  rw [hmsg, (fokX hz).tw.F _ _ _ hpk (Proof.SlhDsa.adrsOf_length ha _ _ _ _)] at out₂
  refine wp_addi (by decide) fun t₃ u₃ => wp_subi (imm := 15) (by decide) fun t₄ u₄ => WP.block_nil ?_
  have X₄ : XK p σ S sig pk a D t₄ := (X₂.step hz (by decide) (upd_only u₃).keep (W := [])
    (by rw [u₃.mem]; exact Frame.refl _ _) fun r hr => absurd hr List.not_mem_nil).step hz (by decide)
    (upd_only u₄).keep (W := []) (by rw [u₄.mem]; exact Frame.refl _ _) fun r hr => absurd hr List.not_mem_nil
  have m4 : t₄.mem = t₂.mem := by rw [u₄.mem, u₃.mem]
  have s6₃ : t₃.gpr .s6 = BitVec.ofNat 64 (j + 1) := by
    rw [u₃.gpr, pr₂ _ (by decide), P₁.keep.get _ (by decide), hI.s6, BitVec.ofNat_add]
  refine ⟨⟨X₄, ?_, by rw [u₄.other _ (by decide), s6₃], ?_, ?_, fun c' hc' => ?_⟩, by rw [u₄.gpr, s6₃]⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), pr₂ _ (by decide), P₁.keep.get _ (by decide), hI.s5]
  · rw [m4, keep₂ _ _ (.inl (by rw [eA]; omega)) (by rw [eA]; omega) (.inl (by simp only [Layout.oA]; omega)),
      kA (by rw [eA]; omega) (by rw [eA]; omega), hI.fld]
  · rw [m4, show Layout.laneA 0 + p.n + 32 = Layout.oA + p.n + 32 from rfl, out₂, chain_step ha hdj]
  · have hcl : c' * p.n + p.n ≤ p.len * p.n := by
      have := Nat.mul_le_mul_right p.n (show c' + 1 ≤ p.len by omega); rw [Nat.succ_mul] at this; exact this
    have hln := len_n hz
    have hE : endAt p c' = 3488 + p.n + 32 + c' * p.n := by simp only [endAt, laneB_eq]
    rw [m4, keep₂ _ _ (.inr (by rw [hE]; omega)) (by rw [hE]; omega) (.inr (by simp only [Layout.oA]; rw [hE]; omega)),
      kA (by rw [hE]; omega) (by rw [hE]; omega), hI.ends c' hc']

end

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- The invariant of chain `c`'s steps, `m` steps before its end. -/
def StI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (c m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ 15 - D.getD c 0 ∧ SI p σ S sig pk a D c (15 - m) u

/-- A pass of chain `c`'s steps, as `wpLoop` and `relLoop` take it. -/
theorem steps_step (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    {c : Nat} (hc : c < p.len) (m : Nat) (u : State) (hu : StI p σ S sig pk a D c m u) :
    WP isa (Verify.stepBody p f) u fun u' => isa.eval (.nonzero .t0) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → SI p σ S sig pk a D c 15 u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ StI p σ S sig pk a D c (m - 1) u') := by
  obtain ⟨h1, h2, hu⟩ := hu
  refine WP.mono (stepBody_ok hz hv hd hc (by omega) (by omega) hu) fun u' ⟨hu', ht0⟩ =>
    ⟨?_, fun hc' => ?_, fun hc' => ?_⟩
  · rw [Steps.eval_nonzero, ht0, sub_bne (by omega) (by decide)]
    simp only [Option.some.injEq, decide_eq_decide]
    constructor <;> intro h h' <;> apply h <;> omega
  · have : m = 1 := by simpa using hc'
    subst this; exact hu'
  · have : m ≠ 1 := by simpa using hc'
    exact ⟨by omega, by omega, by omega, by rw [show 15 - (m - 1) = 15 - m + 1 by omega]; exact hu'⟩

/-- Chain `c`'s steps, from its digit to 14. -/
theorem steps_ok (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    {c : Nat} (hc : c < p.len) (hD : D.getD c 0 < 16) {t : State}
    (hI : SI p σ S sig pk a D c (D.getD c 0) t)
    (h0 : t.gpr .t0 = BitVec.ofNat 64 (D.getD c 0) - BitVec.ofNat 64 15) :
    WP isa (.ite (.zero .t0) (.block []) (.loop (Verify.stepBody p f) (.nonzero .t0))) t
      (SI p σ S sig pk a D c 15) := by
  refine WP.ite _ (Steps.eval_zero _ _) (fun hb => ?_) (fun hb => ?_)
  · rw [h0, sub_beq (by omega) (by decide)] at hb
    have e : D.getD c 0 = 15 := of_decide_eq_true hb
    rw [e] at hI
    exact WP.block_nil hI
  · rw [h0, sub_beq (by omega) (by decide)] at hb
    have e : D.getD c 0 ≠ 15 := of_decide_eq_false hb
    exact wpLoop (I := StI p σ S sig pk a D c) (fun m => decide (m ≠ 1)) (fun m => m - 1)
      (steps_step hz hv hd hc) (15 - D.getD c 0)
      ⟨by omega, Nat.le_refl _, by rw [show 15 - (15 - D.getD c 0) = D.getD c 0 by omega]; exact hI⟩

/-- Chain `c`: its steps, its end to lane 0 of `B`, then `c + 1`. -/
theorem chainBody_ok (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    (hD : ∀ i < p.len, D.getD i 0 < 16) {c : Nat} (hc : c < p.len) {t : State}
    (hI : CI p σ S sig pk a D c t) :
    WP isa (Verify.chainBody p f) t fun u => CI p σ S sig pk a D (c + 1) u ∧
      u.gpr .t0 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 p.len := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  have hn8 := hz.n8
  have hl := hz.len
  have hln := len_n hz
  have eA : Layout.laneA 0 = 1024 := rfl
  have eB : Layout.laneB 0 = 3488 := rfl
  have h8n : 8 * (p.n / 8) = p.n := by omega
  have hcn8 : c * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero, Nat.zero_mod]
  have hcl : c * p.n + p.n ≤ p.len * p.n := by
    have := Nat.mul_le_mul_right p.n (show c + 1 ≤ p.len by omega); rw [Nat.succ_mul] at this; exact this
  have hE : endAt p c = 3488 + p.n + 32 + c * p.n := by simp only [endAt, laneB_eq]
  unfold Verify.chainBody
  refine WP.seq (WP.mono (chainStart_ok hz hc hI) fun u ⟨hu, h0⟩ => ?_)
  refine WP.seq (WP.mono (steps_ok hz hv hd hc (hD c hc) hu h0) fun w hw => ?_)
  have hx := hw.xk
  simp only [layout, Layout.msgOff, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mv fun t₁ u₁ => mulN_ok hz.nv (r := .t4) (tmp := .t5) (by decide) fun t₂ o₂ e₂ =>
    wp_add fun t₃ u₃ => lea_ok (Or.inr (by decide)) (by rw [eB]; omega) fun t₄ o₄ e₄ => ?_
  have K4 : Keep [.t4, .t5, .a4] w t₄ :=
    ((((upd_only u₁).trans o₂).trans (upd_only u₃)).trans o₄).keep.mono (by decide)
  have m4 : t₄.mem = w.mem := by rw [o₄.mem, u₃.mem, o₂.mem, u₁.mem]
  have X₄ : XK p σ S sig pk a D t₄ := hx.step hz (by decide) K4 (W := []) (by rw [m4]; exact Frame.refl _ _)
    fun r hr => absurd hr List.not_mem_nil
  have s2₂ : t₂.gpr .s2 = S := by rw [o₂.get _ (by decide), u₁.other _ (by decide), hx.s2]
  have a4 : t₄.gpr .a4 = at' S (endAt p c) := by
    rw [e₄, u₃.gpr, e₂, u₁.gpr, s2₂, hw.s5, ← BitVec.ofNat_mul, BitVec.add_comm (BitVec.ofNat 64 (c * p.n)) S,
      addr_add, hE]
    show S + BitVec.ofNat 64 _ = S + BitVec.ofNat 64 _
    congr 2; rw [eB]; omega
  have g4 : t₄.gpr .s2 = S := X₄.s2
  refine copyWords_ok (t := .a4) (sr := .s2) (by decide) (by decide) (d₁ := Layout.laneA 0 + (p.n + 32))
    (d₂ := 0) (w := p.n / 8) (by rw [eA]; omega) (by omega)
    (by rw [g4]; exact al_at hx.reg.scr_al (by have := hx.fit; rw [eA]; omega) (by rw [eA]; omega))
    (by rw [a4, BitVec.add_zero]; exact al_at hx.reg.scr_al (by have := hx.fit; rw [hE]; omega) (by rw [hE]; omega))
    ⟨by rw [g4, h8n]; exact in_scr' X₄.wS (by rw [eA]; omega),
      by rw [a4, BitVec.add_zero, h8n]; exact in_scr X₄.wS (by rw [hE]; omega),
      (by rw [a4, g4, BitVec.add_zero, h8n]
          exact disj_scr S (o := endAt p c) (l := p.n) (o' := Layout.laneA 0 + (p.n + 32)) (l' := p.n)
            (by rw [hE, eA]; omega) (by rw [hE]; omega) (by rw [eA]; omega)), by omega⟩
    fun t₅ k₅ f₅ b₅ => ?_
  rw [a4, BitVec.add_zero, h8n] at f₅ b₅
  rw [g4, m4, show Layout.laneA 0 + (p.n + 32) = Layout.laneA 0 + p.n + 32 by omega, hw.val] at b₅
  refine wp_addi (by decide) fun t₆ u₆ => wp_subi (imm := p.len) (by omega) fun t₇ u₇ => WP.block_nil ?_
  have X₇ : XK p σ S sig pk a D t₇ :=
    ((X₄.step hz (by decide) k₅ f₅ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, _, rfl, .inr (.inr (.inr ⟨by rw [hE, eB]; omega, by rw [hE, eB, Layout.strideB]; omega⟩))⟩).step
      hz (by decide) (upd_only u₆).keep (W := []) (by rw [u₆.mem]; exact Frame.refl _ _)
      fun r hr => absurd hr List.not_mem_nil).step hz (by decide) (upd_only u₇).keep (W := [])
      (by rw [u₇.mem]; exact Frame.refl _ _) fun r hr => absurd hr List.not_mem_nil
  have s5₆ : t₆.gpr .s5 = BitVec.ofNat 64 (c + 1) := by
    rw [u₆.gpr, k₅.get _ (by decide), K4.get _ (by decide), hw.s5, BitVec.ofNat_add]
  have m7 : t₇.mem = t₅.mem := by rw [u₇.mem, u₆.mem]
  refine ⟨⟨X₇, by rw [u₇.other _ (by decide), s5₆], fun c' hc' => ?_⟩, by rw [u₇.gpr, s5₆]⟩
  rw [m7]
  by_cases e : c' = c
  · subst e; rw [b₅]; rfl
  · have hc'' : c' < c := by omega
    have hcl' : c' * p.n + p.n ≤ c * p.n := by
      have := Nat.mul_le_mul_right p.n (show c' + 1 ≤ c by omega); rw [Nat.succ_mul] at this; exact this
    have hE' : endAt p c' = 3488 + p.n + 32 + c' * p.n := by simp only [endAt, laneB_eq]
    rw [bytesAt_frame f₅ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by rw [hE, hE']; omega) (by rw [hE']; omega) (by rw [hE]; omega)) (by omega),
      m4, hw.ends c' hc'']

/-- The invariant of the chains, `m` chains before the last's end. -/
def ChI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ p.len ∧ CI p σ S sig pk a D (p.len - m) u

/-- A pass of the chains, as `wpLoop` and `relLoop` take it. -/
theorem chains_step (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    (hD : ∀ i < p.len, D.getD i 0 < 16) (m : Nat) (u : State) (hu : ChI p σ S sig pk a D m u) :
    WP isa (Verify.chainBody p f) u fun u' => isa.eval (.nonzero .t0) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → CI p σ S sig pk a D p.len u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ ChI p σ S sig pk a D (m - 1) u') := by
  have hl := hz.len
  have hn32 := hz.n32
  obtain ⟨h1, h2, hu⟩ := hu
  refine WP.mono (chainBody_ok hz hv hd hD (by omega) hu) fun u' ⟨hu', ht0⟩ => ⟨?_, fun hc' => ?_, fun hc' => ?_⟩
  · rw [Steps.eval_nonzero, ht0, sub_bne (by omega) (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]
    constructor <;> intro h h' <;> apply h <;> omega
  · have : m = 1 := by simpa using hc'
    subst this; rw [show p.len - 1 + 1 = p.len by omega] at hu'; exact hu'
  · have : m ≠ 1 := by simpa using hc'
    exact ⟨by omega, by omega, by omega, by rw [show p.len - (m - 1) = p.len - m + 1 by omega]; exact hu'⟩

/-- The chains, from chain 0: their ends in lane 0 of `B`. -/
theorem chains_ok (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    (hD : ∀ i < p.len, D.getD i 0 < 16) {t : State} (hI : CI p σ S sig pk a D 0 t) :
    WP isa (.loop (Verify.chainBody p f) (.nonzero .t0)) t (CI p σ S sig pk a D p.len) := by
  have hl := hz.len
  exact wpLoop (I := ChI p σ S sig pk a D) (fun m => decide (m ≠ 1)) (fun m => m - 1)
    (chains_step hz hv hd hD) p.len ⟨by omega, Nat.le_refl _, by rw [Nat.sub_self]; exact hI⟩

end

/-! ## The WOTS⁺ public key -/

theorem split16 (m : Mem) (S : Addr) (o : Nat) : bytesAt m (at' S o) 16 =
    bytesAt m (at' S o) 4 ++ bytesAt m (at' S (o + 4)) 4 ++ bytesAt m (at' S (o + 8)) 4 ++
      bytesAt m (at' S (o + 12)) 4 := by
  have e : ∀ k, bytesAt m (at' S o) (k + 4) = bytesAt m (at' S o) k ++ bytesAt m (at' S (o + k)) 4 := fun k => by
    rw [bytesAt_add, addr_add]
  rw [show (16 : Nat) = 12 + 4 from rfl, e, show (12 : Nat) = 8 + 4 from rfl, e, show (8 : Nat) = 4 + 4 from rfl, e]

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- The WOTS⁺ public key, `T_len` of the chains' ends, to lane 0 of `A`'s message. -/
theorem wotsPk_ok (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack) {t : State} (hI : CI p σ S sig pk a D p.len t) :
    WP isa (Verify.wotsPk p f) t fun u => XK p σ S sig pk a D u ∧
      bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
        T p pk (adrsOf a 1 (σ.gpr .a1).toNat 0 0) ((List.range p.len).flatMap (chainEnd p σ sig pk a D)) := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  have hn8 := hz.n8
  have hl := hz.len
  have hln := len_n hz
  have hx := hI.xk
  have eA : Layout.laneA 0 = 1024 := rfl
  have eB : Layout.laneB 0 = 3488 := rfl
  have h8n : 8 * (p.n / 8) = p.n := by omega
  have hm8 : p.len * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero, Nat.zero_mod]
  have ha := env_a16 hx.env
  have hpk := env_pk hx.env
  have hfit := hx.fit
  unfold Verify.wotsPk
  simp only [layout, Layout.adrsOff, Layout.msgOff]
  refine WP.seq ?_
  rw [← List.append_nil (setField .t2 28 0)]
  simp only [List.append_assoc]
  refine lea_ok (Or.inr (by decide)) (by rw [eB]; omega) fun t₁ o₁ e₁ => ?_
  have e₁' : t₁.gpr .t2 = at' S (Layout.laneB 0 + p.n) := by rw [e₁, hx.s2]
  have al : ∀ i, i % 4 = 0 → i ≤ 28 → (t₁.gpr .t2 + BitVec.ofNat 64 i).toNat % 4 = 0 := fun i h₁ h₂ => by
    rw [e₁', at_add]; exact al4_at hx.reg.scr_al (by rw [eB]; omega) (by rw [eB]; omega)
  have inB : ∀ i, i ≤ 28 → InRegions t.wr (t₁.gpr .t2 + BitVec.ofNat 64 i) 4 := fun i h => by
    rw [e₁', at_add]; exact in_scr hx.wS (by rw [eB]; omega)
  refine setField_ok (b := .t2) (by decide) (d := 16) (v := 1) (by decide) (al 16 rfl (by decide))
    (by rw [o₁.wr]; exact inB 16 (by decide)) fun t₂ P₂ => ?_
  have g₂ : t₂.gpr .t2 = t₁.gpr .t2 := P₂.keep.get _ (by decide)
  refine setFieldR_ok (b := .t2) (r := .s3) (by decide) (by decide) (d := 20) (by decide)
    (by rw [g₂, P₂.keep.wr, o₁.wr]; exact inB 20 (by decide)) fun t₃ P₃ => ?_
  have g₃ : t₃.gpr .t2 = t₁.gpr .t2 := by rw [P₃.keep.get _ (by decide), g₂]
  refine setField_ok (b := .t2) (by decide) (d := 24) (v := 0) (by decide) (by rw [g₃]; exact al 24 rfl (by decide))
    (by rw [g₃, P₃.keep.wr, P₂.keep.wr, o₁.wr]; exact inB 24 (by decide)) fun t₄ P₄ => ?_
  have g₄ : t₄.gpr .t2 = t₁.gpr .t2 := by rw [P₄.keep.get _ (by decide), g₃]
  refine setField_ok (b := .t2) (by decide) (d := 28) (v := 0) (by decide) (by rw [g₄]; exact al 28 rfl (by decide))
    (by rw [g₄, P₄.keep.wr, P₃.keep.wr, P₂.keep.wr, o₁.wr]; exact inB 28 (by decide)) fun t₅ P₅ => WP.block_nil ?_
  have f₂ := P₂.frame
  have f₃ := P₃.frame
  have f₄ := P₄.frame
  have f₅ := P₅.frame
  have b₂ := P₂.bytes
  have b₃ := P₃.bytes
  have b₄ := P₄.bytes
  have b₅ := P₅.bytes
  rw [e₁', at_add] at f₂ b₂
  rw [g₂, e₁', at_add] at f₃ b₃
  rw [g₃, e₁', at_add] at f₄ b₄
  rw [g₄, e₁', at_add] at f₅ b₅
  rw [P₂.keep.get _ (by decide), o₁.get _ (by decide), hx.s3] at b₃
  rw [o₁.mem] at f₂
  have hW : ∀ r ∈ [(⟨at' S (Layout.laneB 0 + p.n + 16), 4⟩ : Region), ⟨at' S (Layout.laneB 0 + p.n + 20), 4⟩,
      ⟨at' S (Layout.laneB 0 + p.n + 24), 4⟩, ⟨at' S (Layout.laneB 0 + p.n + 28), 4⟩],
      ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l ∧ Layout.laneB 0 + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneB 0 + p.n + 32 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, .inr (.inr (.inr ⟨by omega, by rw [Layout.strideB, eB]; omega⟩)), by omega, by omega⟩
  have F5 : Frame [(⟨at' S (Layout.laneB 0 + p.n + 16), 4⟩ : Region), ⟨at' S (Layout.laneB 0 + p.n + 20), 4⟩,
      ⟨at' S (Layout.laneB 0 + p.n + 24), 4⟩, ⟨at' S (Layout.laneB 0 + p.n + 28), 4⟩] t.mem t₅.mem :=
    (((f₂.mono (by simp)).trans (f₃.mono (by simp))).trans (f₄.mono (by simp))).trans (f₅.mono (by simp))
  have K5 : Keep [.t2, .t0] t t₅ := ((o₁.keep.trans ((P₂.keep.trans P₃.keep).trans (P₄.keep.trans P₅.keep)))).mono
    (by decide)
  have X₅ : XK p σ S sig pk a D t₅ := hx.step hz (by decide) K5 F5 fun r hr => by
    obtain ⟨o, l, h₁, h₂, -⟩ := hW r hr; exact ⟨o, l, h₁, h₂⟩
  have kB : ∀ {o' l' : Nat}, Layout.laneB 0 + p.n + 32 ≤ o' → o' + l' ≤ 65536 →
      bytesAt t₅.mem (at' S o') l' = bytesAt t.mem (at' S o') l' := fun h₁ h₂ =>
    bytesAt_frame F5 (fun r hr => by
      obtain ⟨o, l, rfl, -, h₃, h₄⟩ := hW r hr
      exact disj_scr S (by omega) h₂ (by rw [eB] at h₄; omega)) (by omega)
  have hfl : bytesAt t₅.mem (at' S (Layout.laneB 0 + p.n + 16)) 16 =
      toByte 1 4 ++ toByte (σ.gpr .a1).toNat 4 ++ toByte 0 4 ++ toByte 0 4 := by
    rw [split16, show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega,
      show Layout.laneB 0 + p.n + 16 + 8 = Layout.laneB 0 + p.n + 24 by omega,
      show Layout.laneB 0 + p.n + 16 + 12 = Layout.laneB 0 + p.n + 28 by omega]
    rw [keep4 f₅ (by omega) (by rw [eB]; omega) (by rw [eB]; omega),
      keep4 f₄ (by omega) (by rw [eB]; omega) (by rw [eB]; omega),
      keep4 f₃ (by omega) (by rw [eB]; omega) (by rw [eB]; omega), b₂,
      keep4 f₅ (by omega) (by rw [eB]; omega) (by rw [eB]; omega),
      keep4 f₄ (by omega) (by rw [eB]; omega) (by rw [eB]; omega), b₃,
      keep4 f₅ (by omega) (by rw [eB]; omega) (by rw [eB]; omega), b₄, b₅]
  have hends : bytesAt t₅.mem (at' S (Layout.laneB 0 + p.n + 16 + 16)) (p.len * p.n) =
      (List.range p.len).flatMap (chainEnd p σ sig pk a D) := by
    rw [bytesAt_flat]
    refine Proof.SlhDsa.flatMap_range_congr fun c hc => ?_
    have hcl : c * p.n + p.n ≤ p.len * p.n := by
      have := Nat.mul_le_mul_right p.n (show c + 1 ≤ p.len by omega); rw [Nat.succ_mul] at this; exact this
    rw [at_add, show Layout.laneB 0 + p.n + 16 + 16 + c * p.n = endAt p c by unfold endAt; omega,
      kB (by unfold endAt; omega) (by unfold endAt; rw [eB]; omega), hI.ends c hc]
  have hmsg : bytesAt t₅.mem (at' S Layout.oB) (p.n + 32 + p.len * p.n) =
      pk ++ adrsOf a 1 (σ.gpr .a1).toNat 0 0 ++ (List.range p.len).flatMap (chainEnd p σ sig pk a D) := by
    rw [show p.n + 32 + p.len * p.n = p.n + (16 + (16 + p.len * p.n)) by omega, lane_bytes,
      show Layout.oB = Layout.laneB 0 from rfl, X₅.env.seedB 0 (by decide), X₅.env.adrsB 0 (by decide), hfl, hends]
    simp only [adrsOf, List.append_assoc]
  refine WP.seq (th1_ok hz hv hd f.t1name (o := Layout.oB) (st := Layout.strideB) (.inr ⟨rfl, rfl⟩)
    (by omega) (by omega) (by simp only [Layout.strideB]; omega) (fokX hz).lenT X₅
    fun t₆ X₆ pr₆ out₆ keep₆ => ?_)
  rw [hmsg, (fokX hz).tw.T _ _ _ hpk (Proof.SlhDsa.adrsOf_length ha _ _ _ _)] at out₆
  rw [← List.append_nil (copyWords _ _ _ _ _)]
  refine lea_ok (Or.inr (by decide)) (by rw [eB]; omega) fun t₇ o₇ e₇ => ?_
  have e₇' : t₇.gpr .t2 = at' S (Layout.laneB 0 + (p.n + 32)) := by rw [e₇, X₆.s2]
  have X₇ : XK p σ S sig pk a D t₇ := X₆.step hz (by decide) o₇.keep (W := []) (by rw [o₇.mem]; exact Frame.refl _ _)
    fun r hr => absurd hr List.not_mem_nil
  refine copyWords_ok (t := .s2) (sr := .t2) (by decide) (by decide) (d₁ := 0) (d₂ := Layout.laneA 0 + (p.n + 32))
    (w := p.n / 8) (by omega) (by rw [eA]; omega)
    (by rw [e₇', BitVec.add_zero]; exact al_at hx.reg.scr_al (by rw [eB]; omega) (by rw [eB]; omega))
    (by rw [X₇.s2]; exact al_at hx.reg.scr_al (by rw [eA]; omega) (by rw [eA]; omega))
    ⟨by rw [e₇', BitVec.add_zero, h8n]; exact in_scr' X₇.wS (by rw [eB]; omega),
      by rw [X₇.s2, h8n]; exact in_scr X₇.wS (by rw [eA]; omega),
      (by rw [X₇.s2, e₇', BitVec.add_zero, h8n]
          exact disj_scr S (o := Layout.laneA 0 + (p.n + 32)) (l := p.n) (o' := Layout.laneB 0 + (p.n + 32))
            (l' := p.n) (by rw [eA, eB]; omega) (by rw [eA]; omega) (by rw [eB]; omega)), by omega⟩
    fun t₈ k₈ f₈ b₈ => WP.block_nil ?_
  rw [X₇.s2, h8n] at f₈ b₈
  rw [e₇', BitVec.add_zero, o₇.mem, show Layout.laneB 0 + (p.n + 32) = Layout.oB + p.n + 32 by
    simp only [Layout.oB, laneB_eq, Layout.oW, Layout.workLen]; omega, out₆] at b₈
  refine ⟨X₇.step hz (by decide) k₈ f₈ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, _, rfl, .inr (.inr (.inl ⟨by omega, by rw [Layout.strideA, eA]; omega⟩))⟩, ?_⟩
  rw [show Layout.laneA 0 + p.n + 32 = Layout.laneA 0 + (p.n + 32) by omega, b₈]

end

/-! ## The path -/

/-- The authentication path of the signature at `sig`. -/
abbrev auth (p : Params) (σ : State) (sig : Addr) : List Byte := (bytesAt σ.mem sig p.xmssSigLen).drop (p.len * p.n)

/-- Node `z` of the authentication path. -/
theorem chunk_auth (m : Mem) (sig : Addr) {z : Nat} (h : p.len * p.n + p.n * z + p.n ≤ p.xmssSigLen) :
    chunk ((bytesAt m sig p.xmssSigLen).drop (p.len * p.n)) p.n z =
      bytesAt m (sig + BitVec.ofNat 64 (p.len * p.n + p.n * z)) p.n := by
  simp only [chunk, List.drop_drop]
  exact bytesAt_drop_take m sig (by omega)

theorem sig_z {z : Nat} (hz : z < p.hp) : p.len * p.n + p.n * z + p.n ≤ p.xmssSigLen := by
  rw [xmssSigLen_eq, Nat.mul_comm p.n z]
  have := Nat.mul_le_mul_right p.n (show z + 1 ≤ p.hp by omega); rw [Nat.succ_mul] at this; omega

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- Before height `z` of the path, from the WOTS⁺ public key `node0`. -/
structure PI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (node0 : List Byte) (z : Nat)
    (t : State) : Prop where
  xk : XK p σ S sig pk a D t
  s8 : t.gpr .s8 = BitVec.ofNat 64 z
  s9 : t.gpr .s9 = BitVec.ofNat 64 ((σ.gpr .a1).toNat / 2 ^ z)
  node : bytesAt t.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
    path p pk a 2 0 (σ.gpr .a1).toNat (auth p σ sig) z node0

/-- After the branch of height `z`: the message of lane 0 of `A`. -/
structure P2 (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (node0 : List Byte) (z : Nat)
    (u : State) : Prop where
  xk : XK p σ S sig pk a D u
  s8 : u.gpr .s8 = BitVec.ofNat 64 z
  s9 : u.gpr .s9 = BitVec.ofNat 64 ((σ.gpr .a1).toNat / 2 ^ z)
  msg : bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) (p.n + p.n) =
    (if (σ.gpr .a1).toNat / 2 ^ z % 2 = 0 then
      path p pk a 2 0 (σ.gpr .a1).toNat (auth p σ sig) z node0 ++ chunk (auth p σ sig) p.n z
    else chunk (auth p σ sig) p.n z ++ path p pk a 2 0 (σ.gpr .a1).toNat (auth p σ sig) z node0)

/-- After the first block of height `z`: `t4` the path's node `z`, `t0` bit `z` of `idx`. -/
structure P1 (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (node0 : List Byte) (z : Nat)
    (t : State) : Prop where
  xk : XK p σ S sig pk a D t
  s8 : t.gpr .s8 = BitVec.ofNat 64 z
  s9 : t.gpr .s9 = BitVec.ofNat 64 ((σ.gpr .a1).toNat / 2 ^ z)
  t0 : t.gpr .t0 = BitVec.ofNat 64 ((σ.gpr .a1).toNat / 2 ^ z % 2)
  t4 : t.gpr .t4 = sig + BitVec.ofNat 64 (p.len * p.n + p.n * z)
  node : bytesAt t.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
    path p pk a 2 0 (σ.gpr .a1).toNat (auth p σ sig) z node0

/-- The first block of height `z`: the address of the path's node `z`, and bit `z` of `idx`. -/
theorem pb1_ok (hz : Sz p) (hidx : (σ.gpr .a1).toNat < 2 ^ 32) {node0 : List Byte} {z : Nat}
    {t : State} (hI : PI p σ S sig pk a D node0 z t) :
    WP isa (.block ([Thash4.mov .t4 .s8] ++ mulN p.n .t4 .t5 ++
      ([.add .t4 .t4 .s4] : List Instr) ++ movV .t5 (p.len * p.n) ++ ([.add .t4 .t4 .t5, .li .t0 1, .logic .and .t0 .s9 .t0] : List Instr))) t
      (P1 p σ S sig pk a D node0 z) := by
  have hn32 := hz.n32
  have hl := hz.len
  have hln := len_n hz
  have hx := hI.xk
  obtain ⟨q, eq⟩ : ∃ q, (σ.gpr .a1).toNat / 2 ^ z = q := ⟨_, rfl⟩
  have hq : q < 2 ^ 32 := eq ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidx
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mv fun t₁ u₁ => mulN_ok hz.nv (r := .t4) (tmp := .t5) (by decide) fun t₂ o₂ e₂ =>
    wp_add fun t₃ u₃ => movV_ok (by omega) fun t₄ o₄ e₄ => wp_add fun t₅ u₅ => wp_li (by decide) fun t₆ u₆ =>
    wp_and fun t₇ u₇ => WP.block_nil ?_
  have K7 : Keep [.t4, .t5, .t0] t t₇ :=
    (((((((upd_only u₁).trans o₂).trans (upd_only u₃)).trans o₄).trans (upd_only u₅)).trans (upd_only u₆)).trans
      (upd_only u₇)).keep.mono (by decide)
  have m7 : t₇.mem = t.mem := by rw [u₇.mem, u₆.mem, u₅.mem, o₄.mem, u₃.mem, o₂.mem, u₁.mem]
  refine ⟨hx.step hz (by decide) K7 (W := []) (by rw [m7]; exact Frame.refl _ _)
    (fun r hr => absurd hr List.not_mem_nil), by rw [K7.get _ (by decide), hI.s8],
    by rw [K7.get _ (by decide), hI.s9], ?_, ?_, by rw [m7]; exact hI.node⟩
  · rw [u₇.gpr, u₆.gpr, u₆.other _ (by decide), u₅.other _ (by decide), o₄.get _ (by decide), u₃.other _ (by decide),
      o₂.get _ (by decide), u₁.other _ (by decide), hI.s9, eq, and1 _ (by omega)]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, o₄.get _ (by decide), e₄, u₃.gpr, e₂, u₁.gpr,
      o₂.get _ (by decide), u₁.other _ (by decide), hI.s8, hx.s4, ← BitVec.ofNat_mul,
      BitVec.add_comm (BitVec.ofNat 64 (z * p.n)) sig, addr_add, Nat.mul_comm z, Nat.add_comm (p.n * z)]

/-- The branch of height `z`: the node and the path's node `z`, in the order
bit `z` of `idx` says. -/
theorem pite_ok (hz : Sz p) (hidx : (σ.gpr .a1).toNat < 2 ^ 32) {node0 : List Byte} {z : Nat} (hzh : z < p.hp)
    {t₇ : State} (hP : P1 p σ S sig pk a D node0 z t₇) :
    WP isa (.ite (.zero .t0)
        (.block (copyWordsU .s2 (Layout.laneA 0 + (p.n + 32) + p.n) .t4 0 (p.n / 8)))
        (.block (copyWords .s2 (Layout.laneA 0 + (p.n + 32) + p.n) .s2 (Layout.laneA 0 + (p.n + 32)) (p.n / 8) ++
          copyWordsU .s2 (Layout.laneA 0 + (p.n + 32)) .t4 0 (p.n / 8)))) t₇
      (P2 p σ S sig pk a D node0 z) := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  have hn8 := hz.n8
  have hl := hz.len
  have hln := len_n hz
  have X₇ := hP.xk
  have hx := hP.xk
  have eA : Layout.laneA 0 = 1024 := rfl
  have h8n : 8 * (p.n / 8) = p.n := by omega
  have hzn := sig_z hzh
  obtain ⟨q, eq⟩ : ∃ q, (σ.gpr .a1).toNat / 2 ^ z = q := ⟨_, rfl⟩
  have hq : q < 2 ^ 32 := eq ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidx
  have e4 := hP.t4
  have e0 : t₇.gpr .t0 = BitVec.ofNat 64 (q % 2) := by rw [hP.t0, eq]
  have s8₇ : t₇.gpr .s8 = BitVec.ofNat 64 z := hP.s8
  have s9₇ : t₇.gpr .s9 = BitVec.ofNat 64 q := by rw [hP.s9, eq]
  obtain ⟨nd, end_⟩ : ∃ nd, path p pk a 2 0 (σ.gpr .a1).toNat (auth p σ sig) z node0 = nd := ⟨_, rfl⟩
  have hau : chunk (auth p σ sig) p.n z = bytesAt σ.mem (sig + BitVec.ofNat 64 (p.len * p.n + p.n * z)) p.n :=
    chunk_auth σ.mem sig hzn
  have nd₇ : bytesAt t₇.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n = nd := by rw [hP.node, end_]
  have sfA : ∀ {o l : Nat}, Layout.laneA 0 + p.n + 16 ≤ o → o + l ≤ Layout.laneA 0 + Layout.strideA →
      Safe p o l := fun h₁ h₂ => .inr (.inr (.inl ⟨h₁, h₂⟩))
  refine WP.mono (Q := fun (u : State) => XK p σ S sig pk a D u ∧ u.gpr .s8 = BitVec.ofNat 64 z ∧
      u.gpr .s9 = BitVec.ofNat 64 q ∧ bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) (p.n + p.n) =
        (if q % 2 = 0 then nd ++ chunk (auth p σ sig) p.n z else chunk (auth p σ sig) p.n z ++ nd)) ?_
    fun u ⟨X, h8, h9, hm⟩ => ⟨X, h8, by rw [h9, eq], by rw [hm, eq, end_]⟩
  refine WP.ite _ (Steps.eval_zero_ofNat _ _ (by omega) e0) (fun hb => ?_) (fun hb => ?_)
  · have h0 : q % 2 = 0 := of_decide_eq_true hb
    rw [← List.append_nil (copyWordsU _ _ _ _ _)]
    refine copyWordsU_ok (t := .s2) (sr := .t4) (by decide) (by decide) (d₁ := 0)
      (d₂ := Layout.laneA 0 + (p.n + 32) + p.n) (w := p.n / 8) (by omega) (by rw [eA]; omega)
      (by rw [X₇.s2]; exact al_at hx.reg.scr_al (by have := hx.fit; rw [eA]; omega) (by rw [eA]; omega))
      ⟨by rw [e4, BitVec.add_zero, h8n]; exact X₇.inSig hzn (by omega),
        by rw [X₇.s2, h8n]; exact in_scr X₇.wS (by rw [eA]; omega),
        by rw [X₇.s2, e4, BitVec.add_zero, h8n]; exact X₇.dsig hzn (by rw [eA]; omega), by omega⟩
      fun t₈ k₈ f₈ b₈ => WP.block_nil ?_
    rw [X₇.s2, h8n] at f₈ b₈
    rw [e4, BitVec.add_zero, X₇.sigB hz hzn, ← hau] at b₈
    refine ⟨X₇.step hz (by decide) k₈ f₈ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, _, rfl, sfA (by omega) (by rw [Layout.strideA, eA]; omega)⟩,
      by rw [k₈.get _ (by decide), s8₇], by rw [k₈.get _ (by decide), s9₇], ?_⟩
    simp only [h0, ↓reduceIte]
    rw [bytesAt_add, at_add, show Layout.laneA 0 + p.n + 32 + p.n = Layout.laneA 0 + (p.n + 32) + p.n by omega, b₈,
      bytesAt_frame f₈ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), nd₇]
  · have h1 : ¬ q % 2 = 0 := of_decide_eq_false hb
    refine copyWords_ok (t := .s2) (sr := .s2) (by decide) (by decide) (d₁ := Layout.laneA 0 + (p.n + 32))
      (d₂ := Layout.laneA 0 + (p.n + 32) + p.n) (w := p.n / 8) (by rw [eA]; omega) (by rw [eA]; omega)
      (by rw [X₇.s2]; exact al_at hx.reg.scr_al (by have := hx.fit; rw [eA]; omega) (by rw [eA]; omega))
      (by rw [X₇.s2]; exact al_at hx.reg.scr_al (by have := hx.fit; rw [eA]; omega) (by rw [eA]; omega))
      ⟨by rw [X₇.s2, h8n]; exact in_scr' X₇.wS (by rw [eA]; omega),
        by rw [X₇.s2, h8n]; exact in_scr X₇.wS (by rw [eA]; omega),
        (by rw [X₇.s2, h8n]
            exact disj_scr S (o := Layout.laneA 0 + (p.n + 32) + p.n) (l := p.n) (o' := Layout.laneA 0 + (p.n + 32))
              (l' := p.n) (by omega) (by rw [eA]; omega) (by rw [eA]; omega)), by omega⟩
      fun t₈ k₈ f₈ b₈ => ?_
    rw [X₇.s2, h8n] at f₈ b₈
    have X₈ : XK p σ S sig pk a D t₈ := X₇.step hz (by decide) k₈ f₈ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, _, rfl, sfA (by omega) (by rw [Layout.strideA, eA]; omega)⟩
    have e4₈ : t₈.gpr .t4 = sig + BitVec.ofNat 64 (p.len * p.n + p.n * z) := by rw [k₈.get _ (by decide), e4]
    rw [← List.append_nil (copyWordsU .s2 _ .t4 _ _)]
    refine copyWordsU_ok (t := .s2) (sr := .t4) (by decide) (by decide) (d₁ := 0)
      (d₂ := Layout.laneA 0 + (p.n + 32)) (w := p.n / 8) (by omega) (by rw [eA]; omega)
      (by rw [X₈.s2]; exact al_at hx.reg.scr_al (by have := hx.fit; rw [eA]; omega) (by rw [eA]; omega))
      ⟨by rw [e4₈, BitVec.add_zero, h8n]; exact X₈.inSig hzn (by omega),
        by rw [X₈.s2, h8n]; exact in_scr X₈.wS (by rw [eA]; omega),
        by rw [X₈.s2, e4₈, BitVec.add_zero, h8n]; exact X₈.dsig hzn (by rw [eA]; omega), by omega⟩
      fun t₉ k₉ f₉ b₉ => WP.block_nil ?_
    rw [X₈.s2, h8n] at f₉ b₉
    rw [e4₈, BitVec.add_zero, X₈.sigB hz hzn, ← hau] at b₉
    refine ⟨X₈.step hz (by decide) k₉ f₉ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, _, rfl, sfA (by omega) (by rw [Layout.strideA, eA]; omega)⟩,
      by rw [k₉.get _ (by decide), k₈.get _ (by decide), s8₇], by rw [k₉.get _ (by decide), k₈.get _ (by decide), s9₇],
      ?_⟩
    simp only [h1, ↓reduceIte]
    rw [bytesAt_add, at_add, show Layout.laneA 0 + p.n + 32 = Layout.laneA 0 + (p.n + 32) by omega, b₉,
      bytesAt_frame f₉ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), b₈,
      show Layout.laneA 0 + (p.n + 32) = Layout.laneA 0 + p.n + 32 by omega, nd₇]

end

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- The fields of a height's address: type `TREE`, height `z + 1`, index `⌊idx / 2^(z+1)⌋`. -/
theorem pfields_ok (hz : Sz p) (hidx : (σ.gpr .a1).toNat < 2 ^ 32) {node0 : List Byte} {z : Nat} (hzh : z < p.hp)
    (hh : p.hp ≤ 9) {u : State} (hP : P2 p σ S sig pk a D node0 z u) :
    WP isa (.block (setField .s2 (Layout.laneA 0 + p.n + 16) 2 ++ setField .s2 (Layout.laneA 0 + p.n + 20) 0 ++
      ([.addi .t2 .s8 1] : List Instr) ++ setFieldR .s2 (Layout.laneA 0 + p.n + 24) .t2 ++ ([.shift .srl .d .s9 .s9 1] : List Instr) ++
      setFieldR .s2 (Layout.laneA 0 + p.n + 28) .s9)) u fun w => XK p σ S sig pk a D w ∧
        w.gpr .s8 = BitVec.ofNat 64 z ∧ w.gpr .s9 = BitVec.ofNat 64 ((σ.gpr .a1).toNat / 2 ^ (z + 1)) ∧
        bytesAt w.mem (at' S (Layout.laneA 0 + p.n + 16)) 16 =
          toByte 2 4 ++ toByte 0 4 ++ toByte (z + 1) 4 ++ toByte ((σ.gpr .a1).toNat / 2 ^ (z + 1)) 4 ∧
        bytesAt w.mem (at' S (Layout.laneA 0 + p.n + 32)) (p.n + p.n) =
          bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) (p.n + p.n) := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hx := hP.xk
  have eA : Layout.laneA 0 = 1024 := rfl
  have hfit := hx.fit
  obtain ⟨q, eq⟩ : ∃ q, (σ.gpr .a1).toNat / 2 ^ z = q := ⟨_, rfl⟩
  have hq : q < 2 ^ 32 := eq ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidx
  have eq2 : (σ.gpr .a1).toNat / 2 ^ (z + 1) = q / 2 := by rw [← eq, Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [eq2]
  rw [← List.append_nil (setFieldR .s2 (Layout.laneA 0 + p.n + 28) .s9)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have inA : ∀ {o : Nat}, o + 4 ≤ 65536 → ∀ {w : State}, w.wr = u.wr → InRegions w.wr (at' S o) 4 := fun h w hw => by
    rw [hw]; exact in_scr hx.wS h
  refine setField_ok (b := .s2) (by decide) (by rw [eA]; omega)
    (by rw [hx.s2]; exact al4_at hx.reg.scr_al (by rw [eA]; omega) (by rw [eA]; omega))
    (by rw [hx.s2]; exact inA (by rw [eA]; omega) rfl) fun t₁ P₁ => ?_
  have g₁ : t₁.gpr .s2 = S := by rw [P₁.keep.get _ (by decide), hx.s2]
  refine setField_ok (b := .s2) (by decide) (by rw [eA]; omega)
    (by rw [g₁]; exact al4_at hx.reg.scr_al (by rw [eA]; omega) (by rw [eA]; omega))
    (by rw [g₁]; exact inA (by rw [eA]; omega) P₁.keep.wr) fun t₂ P₂ => ?_
  have g₂ : t₂.gpr .s2 = S := by rw [P₂.keep.get _ (by decide), g₁]
  refine wp_addi (by decide) fun t₃ u₃ => ?_
  have g₃ : t₃.gpr .s2 = S := by rw [u₃.other _ (by decide), g₂]
  have v₃ : (t₃.gpr .t2).toNat = z + 1 := by
    rw [u₃.gpr, P₂.keep.get _ (by decide), P₁.keep.get _ (by decide), hP.s8, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  refine setFieldR_ok (b := .s2) (r := .t2) (by decide) (by decide) (by rw [eA]; omega)
    (by rw [g₃]; exact inA (by rw [eA]; omega) (by rw [u₃.wr, P₂.keep.wr, P₁.keep.wr])) fun t₄ P₄ => ?_
  refine wp_srl (by decide) fun t₅ u₅ => ?_
  have g₅ : t₅.gpr .s2 = S := by rw [u₅.other _ (by decide), P₄.keep.get _ (by decide), g₃]
  have s9₅ : t₅.gpr .s9 = BitVec.ofNat 64 (q / 2) := by
    rw [u₅.gpr, P₄.keep.get _ (by decide), u₃.other _ (by decide), P₂.keep.get _ (by decide),
      P₁.keep.get _ (by decide), hP.s9, eq, shr_ofNat _ _ (by omega), Nat.pow_one]
  have v₅ : (t₅.gpr .s9).toNat = q / 2 := by rw [s9₅, BitVec.toNat_ofNat]; omega
  refine setFieldR_ok (b := .s2) (r := .s9) (by decide) (by decide) (by rw [eA]; omega)
    (by rw [g₅]; exact inA (by rw [eA]; omega) (by rw [u₅.wr, P₄.keep.wr, u₃.wr, P₂.keep.wr, P₁.keep.wr]))
    fun t₆ P₆ => WP.block_nil ?_
  have f₁ := P₁.frame
  have f₂ := P₂.frame
  have f₄ := P₄.frame
  have f₆ := P₆.frame
  have b₁ := P₁.bytes
  have b₂ := P₂.bytes
  have b₄ := P₄.bytes
  have b₆ := P₆.bytes
  rw [hx.s2] at f₁ b₁
  rw [g₁] at f₂ b₂
  rw [g₃, v₃] at b₄
  rw [g₃, u₃.mem] at f₄
  rw [g₅, v₅] at b₆
  rw [g₅, u₅.mem] at f₆
  have hW : ∀ r ∈ [(⟨at' S (Layout.laneA 0 + p.n + 16), 4⟩ : Region), ⟨at' S (Layout.laneA 0 + p.n + 20), 4⟩,
      ⟨at' S (Layout.laneA 0 + p.n + 24), 4⟩, ⟨at' S (Layout.laneA 0 + p.n + 28), 4⟩],
      ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l ∧ Layout.laneA 0 + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneA 0 + p.n + 32 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, .inr (.inr (.inl ⟨by omega, by rw [Layout.strideA, eA]; omega⟩)), by omega, by omega⟩
  have F6 : Frame [(⟨at' S (Layout.laneA 0 + p.n + 16), 4⟩ : Region), ⟨at' S (Layout.laneA 0 + p.n + 20), 4⟩,
      ⟨at' S (Layout.laneA 0 + p.n + 24), 4⟩, ⟨at' S (Layout.laneA 0 + p.n + 28), 4⟩] u.mem t₆.mem :=
    (((f₁.mono (by simp)).trans (f₂.mono (by simp))).trans (f₄.mono (by simp))).trans (f₆.mono (by simp))
  have K6 : Keep [.t0, .t2, .s9] u t₆ := (((P₁.keep.trans P₂.keep).trans ((upd_only u₃).keep.trans P₄.keep)).trans
    ((upd_only u₅).keep.trans P₆.keep)).mono (by decide)
  refine ⟨hx.step hz (by decide) K6 F6 (fun r hr => by obtain ⟨o, l, h₁, h₂, -⟩ := hW r hr; exact ⟨o, l, h₁, h₂⟩),
    by rw [K6.get _ (by decide), hP.s8], by rw [P₆.keep.get _ (by decide), s9₅], ?_, ?_⟩
  · rw [split16, show Layout.laneA 0 + p.n + 16 + 4 = Layout.laneA 0 + p.n + 20 by omega,
      show Layout.laneA 0 + p.n + 16 + 8 = Layout.laneA 0 + p.n + 24 by omega,
      show Layout.laneA 0 + p.n + 16 + 12 = Layout.laneA 0 + p.n + 28 by omega]
    rw [keep4 f₆ (by omega) (by rw [eA]; omega) (by rw [eA]; omega),
      keep4 f₄ (by omega) (by rw [eA]; omega) (by rw [eA]; omega),
      keep4 f₂ (by omega) (by rw [eA]; omega) (by rw [eA]; omega), b₁,
      keep4 f₆ (by omega) (by rw [eA]; omega) (by rw [eA]; omega),
      keep4 f₄ (by omega) (by rw [eA]; omega) (by rw [eA]; omega), b₂,
      keep4 f₆ (by omega) (by rw [eA]; omega) (by rw [eA]; omega), b₄, b₆]
    simp only [List.append_assoc]
  · exact bytesAt_frame F6 (fun r hr => by
      obtain ⟨o, l, rfl, -, h₃, h₄⟩ := hW r hr
      exact disj_scr S (by omega) (by rw [eA]; omega) (by rw [eA] at h₄; omega)) (by omega)

/-- Height `z` of the path: the node `z + 1`. -/
theorem pathBody_ok (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    (hidx : (σ.gpr .a1).toNat < 2 ^ 32) {node0 : List Byte} {z : Nat} (hzh : z < p.hp) (hh : p.hp ≤ 9)
    {t : State} (hI : PI p σ S sig pk a D node0 z t) :
    WP isa (Verify.pathBody p f) t fun u => PI p σ S sig pk a D node0 (z + 1) u ∧
      u.gpr .t0 = BitVec.ofNat 64 (z + 1) - BitVec.ofNat 64 p.hp := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eA : Layout.laneA 0 = 1024 := rfl
  have ha := env_a16 hI.xk.env
  have hpk := env_pk hI.xk.env
  unfold Verify.pathBody
  simp only [layout, Layout.msgOff, Layout.adrsOff]
  refine WP.seq (WP.mono (pb1_ok hz hidx hI) fun u hu => WP.seq (WP.mono (pite_ok hz hidx hzh hu) fun w hw => ?_))
  refine WP.seq (WP.mono (pfields_ok hz hidx hzh hh hw) fun v ⟨X, h8, h9, hfl, hm⟩ => ?_)
  have hmsg : bytesAt v.mem (at' S Layout.oA) (3 * p.n + 32) =
      pk ++ adrsOf a 2 0 (z + 1) ((σ.gpr .a1).toNat / 2 ^ (z + 1)) ++
        (if (σ.gpr .a1).toNat / 2 ^ z % 2 = 0 then
          path p pk a 2 0 (σ.gpr .a1).toNat (auth p σ sig) z node0 ++ chunk (auth p σ sig) p.n z
        else chunk (auth p σ sig) p.n z ++ path p pk a 2 0 (σ.gpr .a1).toNat (auth p σ sig) z node0) := by
    rw [show 3 * p.n + 32 = p.n + (16 + (16 + (p.n + p.n))) by omega, lane_bytes,
      show Layout.oA = Layout.laneA 0 from rfl, X.env.seedA 0 (by decide), X.env.adrsA 0 (by decide), hfl,
      show Layout.laneA 0 + p.n + 16 + 16 = Layout.laneA 0 + p.n + 32 by omega, hm, hw.msg]
    simp only [adrsOf, List.append_assoc]
  refine WP.seq (th1_ok hz hv hd f.t1name (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩)
    (by omega) (by omega) (by simp only [Layout.strideA]; omega) (fokX hz).lenH X
    fun t₁ X₁ pr₁ out₁ keep₁ => ?_)
  rw [hmsg, (fokX hz).tw.H _ _ _ hpk (Proof.SlhDsa.adrsOf_length ha _ _ _ _)] at out₁
  refine wp_addi (by decide) fun t₂ u₂ => wp_subi (imm := p.hp) (by omega) fun t₃ u₃ => WP.block_nil ?_
  have s8₂ : t₂.gpr .s8 = BitVec.ofNat 64 (z + 1) := by rw [u₂.gpr, pr₁ _ (by decide), h8, BitVec.ofNat_add]
  refine ⟨⟨(X₁.step hz (by decide) (upd_only u₂).keep (W := []) (by rw [u₂.mem]; exact Frame.refl _ _)
      fun r hr => absurd hr List.not_mem_nil).step hz (by decide) (upd_only u₃).keep (W := [])
      (by rw [u₃.mem]; exact Frame.refl _ _) fun r hr => absurd hr List.not_mem_nil,
    by rw [u₃.other _ (by decide), s8₂],
    by rw [u₃.other _ (by decide), u₂.other _ (by decide), pr₁ _ (by decide), h9], ?_⟩, by rw [u₃.gpr, s8₂]⟩
  rw [u₃.mem, u₂.mem, show Layout.laneA 0 + p.n + 32 = Layout.oA + p.n + 32 from rfl, out₁]
  rfl

/-- The invariant of the path, `m` heights before its root. -/
def PaI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (node0 : List Byte) (m : Nat)
    (u : State) : Prop :=
  1 ≤ m ∧ m ≤ p.hp ∧ PI p σ S sig pk a D node0 (p.hp - m) u

/-- A pass of the path, as `wpLoop` and `relLoop` take it. -/
theorem path_step (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    (hidx : (σ.gpr .a1).toNat < 2 ^ 32) {node0 : List Byte} (hh : p.hp ≤ 9) (m : Nat) (u : State)
    (hu : PaI p σ S sig pk a D node0 m u) :
    WP isa (Verify.pathBody p f) u fun u' => isa.eval (.nonzero .t0) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → PI p σ S sig pk a D node0 p.hp u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ PaI p σ S sig pk a D node0 (m - 1) u') := by
  obtain ⟨h1, h2, hu⟩ := hu
  refine WP.mono (pathBody_ok hz hv hd hidx (by omega) hh hu) fun u' ⟨hu', ht0⟩ => ⟨?_, fun hc' => ?_, fun hc' => ?_⟩
  · rw [Steps.eval_nonzero, ht0, sub_bne (by omega) (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]
    constructor <;> intro h h' <;> apply h <;> omega
  · have : m = 1 := by simpa using hc'
    subst this; rw [show p.hp - 1 + 1 = p.hp by omega] at hu'; exact hu'
  · have : m ≠ 1 := by simpa using hc'
    exact ⟨by omega, by omega, by omega, by rw [show p.hp - (m - 1) = p.hp - m + 1 by omega]; exact hu'⟩

/-- The `h′` heights of the path, from the WOTS⁺ public key `node0`. -/
theorem path_ok (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    (hidx : (σ.gpr .a1).toNat < 2 ^ 32) {node0 : List Byte} (hh1 : 1 ≤ p.hp) (hh : p.hp ≤ 9)
    {t : State} (hI : PI p σ S sig pk a D node0 0 t) :
    WP isa (.loop (Verify.pathBody p f) (.nonzero .t0)) t (PI p σ S sig pk a D node0 p.hp) :=
  wpLoop (I := PaI p σ S sig pk a D node0) (fun m => decide (m ≠ 1)) (fun m => m - 1)
    (path_step hz hv hd hidx hh) p.hp ⟨hh1, Nat.le_refl _, by rw [Nat.sub_self]; exact hI⟩

end

/-! ## The whole function -/

theorem restore_eq : restoreRegs 1 Verify.xsaved = restoreRegsAt 128 Verify.xsaved := rfl

/-- The WOTS⁺ public key the code computes is the specification's. -/
theorem node0_eq (hz : Sz p) {σ : State} {sig : Addr} {pk a M : List Byte} (ha : a.length = 16)
    (hidx : (σ.gpr .a1).toNat < 2 ^ 32) :
    T p pk (adrsOf a 1 (σ.gpr .a1).toNat 0 0) ((List.range p.len).flatMap (chainEnd p σ sig pk a (wotsDigits p M))) =
      wotsPkFromSig p ((bytesAt σ.mem sig p.xmssSigLen).take (p.len * p.n)) M pk
        (adrsOf a 0 (σ.gpr .a1).toNat 0 0) := by
  have hsl : p.len * p.n ≤ p.xmssSigLen := by rw [xmssSigLen_eq]; omega
  rw [Proof.SlhDsa.wotsPkFromSig_eq p ha hidx, bytesAt_take' _ _ hsl]
  refine congrArg (T p pk (adrsOf a 1 (σ.gpr .a1).toNat 0 0)) (Proof.SlhDsa.flatMap_range_congr fun c hc => ?_)
  have hw : p.w - 1 = 15 := by simp only [Params.w, hz.lgw]
  have hcn : p.n * c + p.n ≤ p.len * p.n := by
    have := Nat.mul_le_mul_right p.n (show c + 1 ≤ p.len by omega); rw [Nat.succ_mul] at this
    rw [Nat.mul_comm p.n c]; exact this
  simp only [chainEnd, Xc, chunk, hw]
  rw [bytesAt_drop_take _ _ hcn, Nat.mul_comm p.n c]

/-- `xmssPk`, from its precondition: its postcondition and the calling convention. -/
theorem xmssPk_wp (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1) (hd : sdepth f.t1 ≤ t4Stack)
    (hh1 : 1 ≤ p.hp) (hh : p.hp ≤ 9) {s : State} (hpre : (xmssPkContract p).pre s) :
    WP isa (Verify.xmssPk p f) s fun s' => abiPreserved s s' ∧ (xmssPkContract p).post s s' := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eA : Layout.laneA 0 = 1024 := rfl
  have eM : Layout.oMsg = 960 := rfl
  have h8n : 8 * (p.n / 8) = p.n := by omega
  obtain ⟨hR, ⟨pk, a, hE⟩, hidx⟩ := hpre
  generalize hS : s.gpr .a0 = S at hR hE
  have hidx32 : (s.gpr .a1).toNat < 2 ^ 32 :=
    Nat.lt_of_lt_of_le hidx (Nat.le_trans (Nat.pow_le_pow_right (by decide) hh) (by decide))
  have ha := env_a16 hE
  obtain ⟨M, eM'⟩ : ∃ M, bytesAt s.mem (at' S Layout.oMsg) p.n = M := ⟨_, rfl⟩
  have hD : ∀ i < p.len, (wotsDigits p M).getD i 0 < 16 := fun i _ => by
    have := Proof.SlhDsa.wotsDigits_getD_lt (p := p) M i
    simp only [Params.w, hz.lgw] at this; exact this
  unfold Verify.xmssPk
  refine WP.seq (WP.mono (entry_ok hz hS hR hE) fun u ⟨hu, h5⟩ => ?_)
  rw [eM'] at hu
  refine WP.seq (WP.mono (chains_ok hz hv hd hD ⟨hu, h5, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩)
    fun u₁ h₁ => ?_)
  refine WP.seq (WP.mono (wotsPk_ok hz hv hd h₁) fun u₂ ⟨X₂, hW⟩ => ?_)
  refine WP.seq (wp_li (imm := 0) (by decide) fun u₃ v₃ => wp_mv fun u₄ v₄ => WP.block_nil ?_)
  have K4 : Keep [.s8, .s9] u₂ u₄ := ((upd_only v₃).trans (upd_only v₄)).keep.mono (by decide)
  have m4 : u₄.mem = u₂.mem := by rw [v₄.mem, v₃.mem]
  have P₀ : PI p s S (s.gpr .a2) pk a (wotsDigits p M) (T p pk (adrsOf a 1 (s.gpr .a1).toNat 0 0)
      ((List.range p.len).flatMap (chainEnd p s (s.gpr .a2) pk a (wotsDigits p M)))) 0 u₄ :=
    ⟨X₂.step hz (by decide) K4 (W := []) (by rw [m4]; exact Frame.refl _ _) (fun r hr => absurd hr List.not_mem_nil),
      by rw [v₄.other _ (by decide), v₃.gpr],
      by rw [v₄.gpr, v₃.other _ (by decide), X₂.s3, Nat.pow_zero, Nat.div_one]; exact ofNat_of_toNat rfl,
      by rw [m4, hW]; rfl⟩
  refine WP.seq (WP.mono (path_ok hz hv hd hidx32 hh1 hh P₀) fun w hw => ?_)
  have X := hw.xk
  rw [restore_eq]
  refine copyWords_ok (t := .s2) (sr := .s2) (d₂ := Layout.oMsg) (d₁ := Layout.laneA 0 + (p.n + 32)) (w := p.n / 8)
    (by decide) (by decide) (by rw [eA]; omega) (by rw [eM]; omega)
    (by rw [X.s2]; exact al_at X.reg.scr_al (by have := X.fit; rw [eA]; omega) (by rw [eA]; omega))
    (by rw [X.s2]; exact al_at X.reg.scr_al (by have := X.fit; rw [eM]; omega) (by decide))
    ⟨by rw [X.s2, h8n]; exact in_scr' X.wS (by rw [eA]; omega),
      by rw [X.s2, h8n]; exact in_scr X.wS (by rw [eM]; omega),
      (by rw [X.s2, h8n]
          exact disj_scr S (o := Layout.oMsg) (l := p.n) (o' := Layout.laneA 0 + (p.n + 32)) (l' := p.n)
            (by rw [eA, eM]; omega) (by rw [eM]; omega) (by rw [eA]; omega)), by omega⟩
    fun w₁ k₁ f₁ c₁ => ?_
  rw [X.s2, h8n] at f₁ c₁
  have X₅ : XK p s S (s.gpr .a2) pk a (wotsDigits p M) w₁ := X.step hz (by decide) k₁ f₁ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, _, rfl, .inr (.inl ⟨Nat.le_refl _, by omega⟩)⟩
  rw [← List.append_nil (restoreRegsAt _ _)]
  refine restoreRegsAt_ok (by decide) (by decide)
    (by rw [X₅.s2]; exact al_at X.reg.scr_al (by have := X.fit; omega) (by decide))
    (by rw [X₅.s2]; exact in_scr' X₅.wS (by decide))
    fun t' o' g' => WP.block_nil ?_
  have hg : ∀ (i : Nat) (h : i < 9), t'.gpr (Verify.xsaved[i]'h) = s.gpr (Verify.xsaved[i]'h) := fun i h => by
    rw [g' i h, X₅.s2]; exact X₅.saved i h
  refine ⟨⟨fun r hr => ?_, by rw [o'.sp, X₅.sp], hg 8 (by decide)⟩, fun pk' a' hE' => ?_⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [o'.gpr _ (by decide)]; exact X₅.kept _ (by decide)
    · rw [o'.gpr _ (by decide)]; exact X₅.kept _ (by decide)
    · exact hg 0 (by decide)
    · exact hg 1 (by decide)
    · exact hg 2 (by decide)
    · exact hg 3 (by decide)
    · exact hg 4 (by decide)
    · exact hg 5 (by decide)
    · exact hg 6 (by decide)
    · exact hg 7 (by decide)
    · rw [o'.gpr _ (by decide)]; exact X₅.kept _ (by decide)
    · rw [o'.gpr _ (by decide)]; exact X₅.kept _ (by decide)
  simp only [hS] at hE' ⊢
  obtain ⟨rfl, rfl⟩ := env_unique hE hE'
  refine ⟨by rw [o'.mem]; exact X₅.env, ?_, by rw [o'.mem]; exact X₅.frame⟩
  rw [o'.mem, c₁, show Layout.laneA 0 + (p.n + 32) = Layout.laneA 0 + p.n + 32 by omega, hw.node, eM',
    Proof.SlhDsa.xmssPkFromSig_eq p ha hidx32, node0_eq hz ha hidx32]

/-- **`xmssPk` meets `xmssPkContract`**, for any single-lane `thash` meeting
`thash4Contract (famOf p) 1 p.n` with at most `t4Stack` bytes of stack. -/
theorem xmssPk_correct (hz : Sz p) {f : Shake.Fns}
    (ht1 : Verified RISCV64.target f.t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth f.t1 ≤ 608)
    (hh1 : 1 ≤ p.hp) (hh : p.hp ≤ 9) :
    ∀ s, (xmssPkContract p).pre s → ∃ t s', Exec isa (Verify.xmssPk p f) s t s' ∧ abiPreserved s s' ∧
      (xmssPkContract p).post s s' := fun s hs => by
  obtain ⟨t, s', he, hq⟩ := xmssPk_wp hz ht1.1 hd1 hh1 hh hs
  exact ⟨t, s', he, hq⟩

/-- The stack `xmssPk` and its calls take: the single-lane `thash`'s. -/
theorem xmssPk_sdepth (f : Shake.Fns) : sdepth (Verify.xmssPk p f) = sdepth f.t1 := by
  simp [sdepth, Verify.xmssPk, Verify.chainBody, Verify.stepBody, Verify.wotsPk, Verify.pathBody, thashCall]

theorem xmssPk_sdepth_le {f : Shake.Fns} (hd1 : sdepth f.t1 ≤ 608) : sdepth (Verify.xmssPk p f) ≤ 608 := by
  rw [xmssPk_sdepth]; exact hd1

end VG.Proof.SlhDsa.RISCV64.XmssPk
