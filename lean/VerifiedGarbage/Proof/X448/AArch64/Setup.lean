module

public import VerifiedGarbage.Proof.X448.AArch64.Env
public import VerifiedGarbage.Spec.X448.Contract
import VerifiedGarbage.Proof.X448.Bytes
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Impl.X448.AArch64
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Mem
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.X448.AArch64.Swap
import VerifiedGarbage.Proof.X448.AArch64.Step
public import VerifiedGarbage.Proof.X448.Limbs
public import VerifiedGarbage.Proof.X25519.Bytes
import VerifiedGarbage.Proof.Framework.Omega

/-! ### `X448.AArch64.DecodeAll`, which this module and modules that import it used -/

section

/-! ### `X448.AArch64.DecodeStore`, which this module and modules that import it used -/

section

/-! ### `X448.AArch64.Decode`, which this module and modules that import it used -/

section

/-! ### `X448.Pairs`, which this module and modules that import it used -/

section

/-!
# X448: seven-byte chunks and limb pairs

A seven-byte chunk contains exactly two 28-bit limbs. Reading eight chunks
uses all 56 input bytes.
-/

@[expose] public section

namespace VG.Proof.X448

open VG VG.Spec.X448
open VG.Proof.X25519 (leNum leNum_append leNum_lt)

abbrev chunk (m : Mem) (p : Addr) (i : Nat) : Nat :=
  leNum (bytesAt m (p + BitVec.ofNat 64 (7 * i)) 7)

def decoded (m : Mem) (p : Addr) (i : Nat) : Nat :=
  if i % 2 = 0 then chunk m p (i / 2) % radix else chunk m p (i / 2) / radix

theorem chunk_lt (m : Mem) (p : Addr) (i : Nat) : chunk m p i < radix * radix := by
  have h := leNum_lt (bytesAt m (p + BitVec.ofNat 64 (7 * i)) 7)
  rw [length_bytesAt] at h
  exact h

theorem decoded_even (m : Mem) (p : Addr) (i : Nat) : decoded m p (2 * i) = chunk m p i % radix := by
  rw [decoded, show 2 * i % 2 = 0 by omega_using [], ite_eq_left rfl, show 2 * i / 2 = i by omega_using []]

theorem decoded_odd (m : Mem) (p : Addr) (i : Nat) : decoded m p (2 * i + 1) = chunk m p i / radix := by
  have hd : (2 * i + 1) / 2 = i := by omega_using []
  have hm : (2 * i + 1) % 2 = 1 := by omega_using []
  rw [decoded, hd, hm, ite_eq_right (by decide)]

theorem decoded_bound (m : Mem) (p : Addr) (i : Nat) : decoded m p i < radix := by
  unfold decoded
  split
  · exact Nat.mod_lt _ (by decide)
  · have h := chunk_lt m p (i / 2)
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h

theorem byte_power (n : Nat) : 256 ^ (7 * n) = radix ^ (2 * n) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  exact congrArg (fun b => b ^ n) (by decide)

theorem decoded_val (m : Mem) (p : Addr) (n : Nat) :
    valN (decoded m p) (2 * n) = leNum (bytesAt m p (7 * n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega_using [], valN, valN, ih, decoded_even, decoded_odd,
      Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
    rw [show 7 * (n + 1) = 7 * n + 7 by omega_using [], bytesAt_add, leNum_append, length_bytesAt, byte_power]

/-- Accumulating a seven-byte chunk from its highest byte downwards. -/
def suffix (m : Mem) (p : Addr) (i n : Nat) : Nat :=
  leNum (bytesAt m (p + BitVec.ofNat 64 (7 * i + (7 - n))) n)

theorem suffix_bound (m : Mem) (p : Addr) (i n : Nat) : suffix m p i n < 256 ^ n := by
  have h := leNum_lt (bytesAt m (p + BitVec.ofNat 64 (7 * i + (7 - n))) n)
  rw [length_bytesAt] at h
  exact h

theorem suffix_succ (m : Mem) (p : Addr) (i : Nat) {n : Nat} (hn : n < 7) :
    suffix m p i (n + 1) = 256 * suffix m p i n + (m (p + BitVec.ofNat 64 (7 * i + (6 - n)))).toNat := by
  unfold suffix
  have bs : ∀ (q : Addr) (n : Nat), bytesAt m q (n + 1) = m q :: bytesAt m (q + 1) n :=
    VG.Proof.X25519.bytesAt_succ m
  rw [bs, leNum]
  have he : p + BitVec.ofNat 64 (7 * i + (7 - (n + 1))) + 1 =
      p + BitVec.ofNat 64 (7 * i + (7 - n)) := by
    change p + BitVec.ofNat 64 (7 * i + (7 - (n + 1))) + BitVec.ofNat 64 1 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega_using [hn]
  rw [he, show 7 - (n + 1) = 6 - n by omega_using [], Nat.add_comm]

end VG.Proof.X448

end

end

/-!
# X448 on AArch64: decoding the u-coordinate

Each 56-bit limb is seven bytes of one unaligned word; no load extends past the
56-byte input.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64

open VG VG.AArch64 VG.Impl.X448.AArch64

/-- Equal input bytes give equal seven-byte chunks. -/
theorem chunk_congr {m m' : Mem} {p : Addr} {i : Nat} (hi : i < 8)
    (h : ∀ j < 56, m' (off p j) = m (off p j)) : chunk m' p i = chunk m p i := by
  apply congrArg VG.Proof.X25519.leNum
  simp only [Spec.X448.bytesAt]
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.mp hj
  rw [Offset.add_add]
  exact h _ (by omega_using [hi, hj])

/-- The bytes of words that may be read may be read. -/
theorem inRegions_byte {rs : List Region} {p : Addr} {n j : Nat}
    (h : ∀ i < n, InRegions rs (p + BitVec.ofNat 64 i) 8) (hn : 0 < n) (hj : j < n + 7) :
    InRegions rs (p + BitVec.ofNat 64 j) 1 := by
  obtain ⟨i, d, hi, hd, rfl⟩ : ∃ i d, i < n ∧ d < 8 ∧ j = i + d := by
    by_cases hjn : j < n
    · exact ⟨j, 0, hjn, by decide, rfl⟩
    · exact ⟨n - 1, j - (n - 1), by omega_using [hn], by omega_using [hj, hjn, hn], by omega_using [hjn]⟩
  obtain ⟨r, hr, hc⟩ := h i hi
  refine ⟨r, hr, ?_⟩
  rw [Region.Contains] at hc ⊢
  rw [← Offset.add_add, show ∀ a b c : BitVec 64, a + b - c = a - c + b from fun a b c => by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm b, ← BitVec.add_assoc],
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hd (by decide))]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) 1) (by omega_using [hc, hd])

/-- The seven bytes of a chunk, from a word that starts at them. -/
theorem chunk_word (m : Mem) (q : Addr) :
    ((m.readW q 64 <<< 8) >>> 8).toNat = VG.Proof.X25519.leNum (Spec.X448.bytesAt m q 7) := by
  have h8 : (m.readW q 64).toNat = VG.Proof.X25519.leNum (Spec.X448.bytesAt m q (7 + 1)) :=
    (VG.Proof.X25519.leNum_bytesAt_64 m q).symm
  rw [bytesAt_add, VG.Proof.X25519.leNum_append, length_bytesAt] at h8
  have h7 := VG.Proof.X25519.leNum_lt (Spec.X448.bytesAt m q 7)
  rw [length_bytesAt] at h7
  have hw := (m.readW q 64).isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega_using [h8, h7, hw]

/-- The seven bytes of a chunk, from a word that starts one byte before them. -/
theorem chunk_word' (m : Mem) (q : Addr) :
    (m.readW q 64 >>> 8).toNat = VG.Proof.X25519.leNum (Spec.X448.bytesAt m (q + BitVec.ofNat 64 1) 7) := by
  have h8 : (m.readW q 64).toNat = VG.Proof.X25519.leNum (Spec.X448.bytesAt m q (1 + 7)) :=
    (VG.Proof.X25519.leNum_bytesAt_64 m q).symm
  rw [bytesAt_add, VG.Proof.X25519.leNum_append, length_bytesAt] at h8
  have h1 := VG.Proof.X25519.leNum_lt (Spec.X448.bytesAt m q 1)
  rw [length_bytesAt] at h1
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega_using [h8, h1]

theorem limb56_ok {s : State} {p : Addr} (hp : s.gpr .x2 = p) {i : Nat} (hi : i < 8)
    (hr : ∀ j ≤ 48, InRegions (s.rd ++ s.wr) (off p j) 8) :
    WP isa (.block (limb56 i)) s fun t =>
      (t.gpr .x4).toNat = chunk s.mem p i ∧ t.mem = s.mem ∧ Keeps [.x4, .x7] s t := by
  unfold limb56
  split
  · have ha : 7 * i < 4096 := by omega_using [hi]
    have hr' : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (7 * i)) 8 := hr (7 * i) (by omega_arith)
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Size.bits, State.read, State.load,
      ha, hp, hr', Nat.zero_mod, Nat.reduceMul, Nat.reduceLT, and_self, BitVec.add_zero, BitVec.setWidth_eq,
      RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, ite_true, ite_false, reduceCtorEq,
      Option.bind_some, Option.map_some, read8_eq, Option.some.injEq, exists_eq_left']
    refine ⟨chunk_word _ _, trivial, (fun r h => ?_), rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [RegUpd.gpr_write, h.1, h.2, ite_false]
  · have hr' : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 48) 8 := hr 48 (by decide)
    obtain rfl : i = 7 := by omega_arith
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Size.bits, State.read, State.load,
      hp, hr', Nat.reduceMod, Nat.reduceMul, Nat.reduceLT, and_self, BitVec.setWidth_eq,
      RegUpd.gpr_write, RegUpd.mem_write, ite_true,
      Option.bind_some, Option.map_some, read8_eq, Option.some.injEq, exists_eq_left']
    refine ⟨?_, trivial, (fun r h => ?_), rfl, rfl⟩
    · rw [chunk_word', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp only [RegUpd.gpr_write, h.1, ite_false]

theorem decode_ok {s : State} {base p : Addr} (hs : Scr s base) (hp : s.gpr .x2 = p)
    (hr : ∀ j ≤ 48, InRegions (s.rd ++ s.wr) (off p j) 8)
    (hd : ∀ j < 56, 8192 ≤ ofs base (off p j)) :
    WP isa (.block decode) s fun t =>
      (∀ j < 8, limbs t.mem base X1 j = chunk s.mem p j) ∧
      (∀ j < 8, limbs t.mem base X3 j = chunk s.mem p j) ∧
      Outside2 base X1 64 X3 64 s.mem t.mem ∧ Keeps [.x4, .x7] s t := by
  let inv := fun n (t : State) =>
    (∀ j < n, limbs t.mem base X1 j = chunk s.mem p j) ∧
    (∀ j < n, limbs t.mem base X3 j = chunk s.mem p j) ∧
    Outside2 base X1 64 X3 64 s.mem t.mem ∧ Keeps [.x4, .x7] s t
  have step : ∀ n t, n < 8 → inv n t → WP isa (.block (limb56 n ++ ([st .x4 (X1 + 8 * n), st .x4 (X3 + 8 * n)] : List Instr))) t
      (inv (n + 1)) := by
    intro n t hn ⟨tx, ty, tm, tk⟩
    have hts := hs.of_keeps tk (by decide)
    have byte : ∀ j < 56, t.mem (off p j) = s.mem (off p j) := by
      intro j hj
      have h := hd j hj
      exact tm _ (Or.inr (by simp only [X1, slot]; omega_using [h])) (Or.inr (by simp only [X3, slot]; omega_using [h]))
    rw [WP.block_append_iff]
    refine WP.mono (limb56_ok ((tk.1 .x2 (by decide)).trans hp) hn (by rw [tk.2.1, tk.2.2]; exact hr)) fun u ⟨u4, um, uk⟩ => ?_
    rw [chunk_congr hn byte] at u4
    have hus := hts.of_keeps uk (by decide)
    rw [show ([st .x4 (X1 + 8 * n), st .x4 (X3 + 8 * n)] : List Instr) =
      ([st .x4 (X1 + 8 * n)] : List Instr) ++ ([st .x4 (X3 + 8 * n)] : List Instr) from rfl, WP.block_append_iff]
    refine WP.mono (store_ok hus (d := X1 + 8 * n) (by simp only [X1, slot]; omega_arith)
      (by simp only [X1, slot]; omega_arith) .x4) fun v ⟨vm, vk⟩ => ?_
    refine WP.mono (store_ok (hus.of_keeps vk (by decide)) (d := X3 + 8 * n) (by simp only [X3, slot]; omega_arith)
      (by simp only [X3, slot]; omega_arith) .x4) fun w ⟨wm, wk⟩ => ?_
    rw [vm, vk.1 _ (by decide), um] at wm
    have hw : ∀ d, d + 8 ≤ 8192 → d % 8 = 0 → word w.mem base d =
        if d = X3 + 8 * n then u.gpr .x4 else if d = X1 + 8 * n then u.gpr .x4 else word t.mem base d := by
      intro d h1 h2
      rw [wm, word_write_aligned _ base (by simp only [X3, slot]; omega_arith) h1 (by simp only [X3, slot]; omega_arith) h2]
      split
      · rfl
      · rw [word_write_aligned _ base (by simp only [X1, slot]; omega_arith) h1 (by simp only [X1, slot]; omega_arith) h2]
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, tk.trans (uk.trans ((vk.mono (by simp)).trans (wk.mono (by simp))))⟩
    · show (word w.mem base (X1 + 8 * j)).toNat = _
      rw [hw _ (by simp only [X1, slot]; omega_arith) (by simp only [X1, slot]; omega_arith),
        ite_eq_right (by simp only [X1, X3, slot]; omega_arith)]
      by_cases h : j = n
      · rw [ite_eq_left (by rw [h]), u4, h]
      · rw [ite_eq_right (by omega_arith)]; exact tx j (by omega_arith)
    · show (word w.mem base (X3 + 8 * j)).toNat = _
      rw [hw _ (by simp only [X3, slot]; omega_arith) (by simp only [X3, slot]; omega_arith)]
      by_cases h : j = n
      · rw [ite_eq_left (by rw [h]), u4, h]
      · rw [ite_eq_right (by omega_arith), ite_eq_right (by simp only [X1, X3, slot]; omega_arith)]
        exact ty j (by omega_arith)
    · refine tm.trans fun x h1 h2 => ?_
      rw [wm, writeW_outside _ _ _ (by simp only [X3, slot]; omega_arith) x (by simp only [X3, slot] at h2 ⊢; omega_arith),
        writeW_outside _ _ _ (by simp only [X1, slot]; omega_arith) x (by simp only [X1, slot] at h1 ⊢; omega_arith)]
  exact wp_range_flatMap (M := isa) (N := 8) inv step 8 (by decide) s
    ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _), Outside2.refl _ _ _ _ _ _, Keeps.refl _ _⟩


end VG.Proof.X448.AArch64

end

end

/-!
# X448 on AArch64: reading the arguments

Setup saves the two callee-saved registers, and zeroes every slot.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64

open VG VG.AArch64 VG.Impl.X448.AArch64

def Saved (base : Addr) (g : Reg → BitVec 64) (m : Mem) : Prop :=
  word m base 0 = g .x19 ∧ word m base 8 = g .x20

theorem Saved.outside {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : Saved base g m)
    {o n : Nat} (ho : Outside base o n m m') (h16 : 16 ≤ o) : Saved base g m' :=
  ⟨(ho.word (Or.inl (by omega_using [h16])) (by decide)).trans h.1,
    (ho.word (Or.inl h16) (by decide)).trans h.2⟩

theorem Saved.outside2 {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : Saved base g m)
    {x nx y ny : Nat} (ho : Outside2 base x nx y ny m m') (hx : 16 ≤ x) (hy : 16 ≤ y) :
    Saved base g m' :=
  ⟨(ho.word (Or.inl (by omega_using [hx])) (Or.inl (by omega_using [hy])) (by decide)).trans h.1,
    (ho.word (Or.inl hx) (Or.inl hy) (by decide)).trans h.2⟩

theorem setupHead_ok {s : State} {base : Addr} (hc : s.gpr .x3 = base)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) (hn : base.toNat + 8192 ≤ 2 ^ 64) :
    WP isa (.block setupHead) s fun t =>
      Scr t base ∧ t.gpr .x20 = s.gpr .x0 ∧ t.gpr .x2 = s.gpr .x2 ∧
      Saved base s.gpr t.mem ∧ Outside base 0 16 s.mem t.mem ∧ Keeps [.x20, .x12] s t := by
  have w : ∀ d, d + 8 ≤ 8192 → InRegions s.wr (off base d) 8 :=
    fun _ hd => ⟨_, hw, contains_sc hd⟩
  apply WP.of_runBlock
  simp only [setupHead, st, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes,
    Size.bits, State.read, State.store, hc, w 0 (by decide), w 8 (by decide),
    Nat.reduceMod, Nat.reduceLT, Nat.reduceMul, and_self, BitVec.setWidth_eq,
    BitVec.shiftLeft_zero, RegUpd.gpr_write,
    ite_true, ite_false, reduceCtorEq, Option.bind_some, write8_eq,
    Option.some.injEq, exists_eq_left']
  refine ⟨⟨hc, ?_, hw, hn⟩, BitVec.add_zero _, trivial, ?_, ?_, (fun r hr => ?_), rfl, rfl⟩
  · rw [RegUpd.gpr_write_self]; decide
  · change Saved base s.gpr ((s.mem.writeW (off base 0) (s.gpr .x19)).writeW (off base 8) (s.gpr .x20))
    constructor
    · rw [word_write_aligned _ base (by decide) (by decide) (by decide) (by decide),
        ite_eq_right (by decide)]
      exact Mem.readW_writeW_self64 _ _ _
    · exact Mem.readW_writeW_self64 _ _ _
  · exact ((writeW_outside s.mem base _ (d := 0) (by decide)).mono (by decide) (by decide)).trans
      ((writeW_outside _ base _ (d := 8) (by decide)).mono (by decide) (by decide))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-! ## Zeroing the slots -/

/-- A store of `z` at `x4 + 8 i`, with `x4` at offset `d` of the working space. -/
theorem zstore_ok {z : Reg} {s : State} {base : Addr} (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) {d i : Nat}
    (h4 : s.gpr .x4 = off base d) (hi : i < 8) (hd : d + 64 ≤ 8192) :
    WP isa (.block [.str .x z .x4 (8 * i)]) s fun t =>
      t.mem = s.mem.writeW (off base (d + 8 * i)) (s.gpr z) ∧ Keeps [] s t := by
  have enc : (8 * i) % 8 = 0 ∧ 8 * i < 4096 * 8 := ⟨by omega, by omega⟩
  have hwr : InRegions s.wr (off base (d + 8 * i)) 8 :=
    ⟨_, hw, contains_sc (by omega)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Nat.reduceMul,
    enc, and_self, h4, Offset.add_add, State.store, State.read, BitVec.setWidth_eq,
    hwr, ite_true, Option.bind_some, write8_eq, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun _ _ => rfl, rfl, rfl⟩

/-- The end of a pass: `x4` moved on by 64 bytes, and `c` its distance from the end of the slots. -/
theorem zeroTail_ok {c : Reg} (hc4 : c ≠ .x4) {s : State} {base : Addr} (h3 : s.gpr .x3 = base) {d : Nat} (h4 : s.gpr .x4 = off base d) :
    WP isa (.block [.addImm .x .x4 .x4 64, .sub .x c .x4 .x3, .subImm .x c c (slot 22)]) s fun t =>
      t.gpr .x4 = off base (d + 64) ∧ t.gpr c = BitVec.ofNat 64 (d + 64) - BitVec.ofNat 64 2880 ∧
      t.mem = s.mem ∧ Keeps [.x4, c] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, slot,
    Nat.reduceMul, Nat.reduceAdd, show (64 : Nat) < 4096 from by decide, show (2880 : Nat) < 4096 from by decide,
    ite_true, RegUpd.gpr_write_self, RegUpd.gpr_write, BitVec.setWidth_eq, h4, h3, reduceCtorEq, ite_false, Ne.symm hc4,
    Offset.add_add, Offset.add_sub_cancel_left, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, rfl, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- A pass of the loop: the eight words at offset `d` zeroed. -/
theorem zeroPass_ok {z c : Reg} (hc4 : c ≠ .x4) {s : State} {base : Addr} (h3 : s.gpr .x3 = base) (hw : (⟨base, 8192⟩ : Region) ∈ s.wr)
    (hz : s.gpr z = 0) {d : Nat} (hd : d + 64 ≤ 8192) (h4 : s.gpr .x4 = off base d) :
    WP isa (.block (zeroPass z c)) s fun t =>
      t.gpr .x4 = off base (d + 64) ∧ t.gpr c = BitVec.ofNat 64 (d + 64) - BitVec.ofNat 64 2880 ∧
      (∀ i < 8, word t.mem base (d + 8 * i) = 0) ∧ Outside base d 64 s.mem t.mem ∧ Keeps [.x4, c] s t := by
  rw [zeroPass, WP.block_append_iff, List.map_eq_flatMap]
  let inv := fun k (u : State) =>
    (∀ i < k, word u.mem base (d + 8 * i) = 0) ∧ Outside base d 64 s.mem u.mem ∧ Keeps [] s u
  have step : ∀ k u, k < 8 → inv k u →
      WP isa (.block [.str .x z .x4 (8 * k)]) u (inv (k + 1)) := by
    intro k u hk ⟨uf, um, uk⟩
    refine WP.mono (zstore_ok (base := base) (by rw [uk.2.2]; exact hw) (by rw [uk.1 _ (by decide)]; exact h4) hk hd)
      fun v ⟨vm, vk⟩ => ?_
    rw [uk.1 _ (by simp), hz] at vm
    have out : Outside base (d + 8 * k) 8 u.mem v.mem := by
      rw [vm]; exact writeW_outside _ _ _ (by omega)
    refine ⟨fun i hi => ?_, um.trans (out.mono (by omega) (by omega)), uk.trans vk⟩
    rw [vm, word_write u.mem base (by omega) (by omega)]
    by_cases h : i = k
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact uf i (by omega)
  refine WP.mono (wp_range_flatMap (M := isa) (N := 8) inv step 8 (by decide) s
    ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), Outside.refl _ _ _ _, Keeps.refl _ _⟩) fun u ⟨uf, um, uk⟩ => ?_
  refine WP.mono (zeroTail_ok hc4 (by rw [uk.1 _ (by decide)]; exact h3) (by rw [uk.1 _ (by decide)]; exact h4))
    fun t ⟨t4, t12, tm, tk⟩ => ⟨t4, t12, fun i hi => by rw [tm]; exact uf i hi, by rw [tm]; exact um,
      (uk.mono (by simp)).trans tk⟩

theorem zeroExit (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 44) :
    (BitVec.ofNat 64 (64 + 64 * (44 - n) + 64) - BitVec.ofNat 64 2880 != 0) = decide (n ≠ 1) := by
  have : ∀ n < 45, 1 ≤ n →
      (BitVec.ofNat 64 (64 + 64 * (44 - n) + 64) - BitVec.ofNat 64 2880 != 0) = decide (n ≠ 1) := by decide
  exact this n (by omega) h1

/-- The loop: the 352 words of the slots zeroed, 44 passes of `zeroPass`. -/
theorem zeroLoop_ok {z c : Reg} (hz4 : z ≠ .x4) (hzc : z ≠ c) (hc4 : c ≠ .x4) (hc3 : c ≠ .x3) {s : State} {base : Addr} (h3 : s.gpr .x3 = base) (hw : (⟨base, 8192⟩ : Region) ∈ s.wr)
    (hz : s.gpr z = 0) (h4 : s.gpr .x4 = off base (slot 0)) :
    WP isa (.loop (.block (zeroPass z c)) (.nonzero .x c)) s fun t =>
      (∀ i < 352, word t.mem base (slot 0 + 8 * i) = 0) ∧ Outside base (slot 0) 2816 s.mem t.mem ∧
      Keeps [.x4, c] s t := by
  refine WP.loop (M := isa) (fun n (t : State) => 1 ≤ n ∧ n ≤ 44 ∧
      t.gpr .x4 = off base (64 + 64 * (44 - n)) ∧ (∀ i < 8 * (44 - n), word t.mem base (64 + 8 * i) = 0) ∧
      Outside base 64 2816 s.mem t.mem ∧ Keeps [.x4, c] s t) ?_ 44 s
    ⟨by decide, by decide, h4, fun _ hi => absurd hi (by omega), Outside.refl _ _ _ _, Keeps.refl _ _⟩
  intro n t ⟨hn1, hn2, t4, tz, tm, tk⟩
  refine WP.mono (zeroPass_ok hc4 (by rw [tk.1 _ (by simp [Ne.symm hc3])]; exact h3) (by rw [tk.2.2]; exact hw)
    (by rw [tk.1 _ (by simp [hz4, hzc])]; exact hz) (by omega) t4) fun u ⟨u4, u12, uz, um, uk⟩ => ?_
  have uz' : ∀ i < 8 * (44 - n) + 8, word u.mem base (64 + 8 * i) = 0 := fun i hi => by
    by_cases h : i < 8 * (44 - n)
    · rw [um.word (Or.inl (by omega)) (by omega)]; exact tz i h
    · have := uz (i - 8 * (44 - n)) (by omega)
      rwa [show 64 + 64 * (44 - n) + 8 * (i - 8 * (44 - n)) = 64 + 8 * i by omega] at this
  have uM : Outside base 64 2816 s.mem u.mem := tm.trans (um.mono (by omega) (by omega))
  have uK : Keeps [.x4, c] s u := tk.trans uk
  simp only [eval, State.read, BitVec.setWidth_eq, u12, zeroExit n hn1 hn2]
  by_cases h : n = 1
  · subst h
    refine .inl ⟨rfl, fun i hi => uz' i (by omega), uM, uK⟩
  · refine .inr ⟨by simp only [ne_eq, h, not_false_eq_true, decide_true], n - 1, by omega, by omega, by omega,
      by rw [u4, show 64 + 64 * (44 - n) + 64 = 64 + 64 * (44 - (n - 1)) by omega], fun i hi => uz' i (by omega), uM, uK⟩

end VG.Proof.X448.AArch64
