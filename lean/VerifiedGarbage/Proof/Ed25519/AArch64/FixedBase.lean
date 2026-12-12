module

public import VerifiedGarbage.Impl.Ed25519.AArch64.FixedBase
public import VerifiedGarbage.Proof.Ed25519.AArch64.Pairs
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
public import VerifiedGarbage.Proof.Ed25519.AArch64.ScalarMemory
public import VerifiedGarbage.Proof.Ed25519.AArch64.PointPowers
public import VerifiedGarbage.Proof.Ed25519.Comb26
import VerifiedGarbage.Proof.Ed25519.Group.Double
import VerifiedGarbage.Proof.Ed25519.AArch64.FixedBaseLit
public import VerifiedGarbage.Proof.Ed25519.Group.Extended
import VerifiedGarbage.Proof.Ed25519.AArch64.Bits
import VerifiedGarbage.Proof.Ed25519.AArch64.PointEncode
import VerifiedGarbage.Proof.Ed25519.AArch64.Points
import VerifiedGarbage.Proof.Ed25519.ScalarBytes
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.X25519.AArch64.Ops
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range

/-!
# Ed25519's base-point multiplication on AArch64: the comb

The static's words as a contract states them (`CombHeld`) and as the code reads them (`TblAt`);
the scalar's nibbles (`scalarNibbles_ok`) and bits (`combBits_ok`); the entry of a digit (`entry_ok`),
which the target-independent `Comb26.combEntry_ok` represents; the addition (`addEntry_ok`); the
step, a function (`combStepCall_ok`); the start (`startSel_ok`); and the loops of odd digits, doublings and
even digits, which leave `[s]B` in slots 0–3 (`combMultiply_ok`), by `Comb26.combValS_sum`.
-/

@[expose] public section

namespace VG.Proof.Ed25519.AArch64

open VG VG.AArch64 VG.Impl.Ed25519 VG.Impl.Ed25519.AArch64 VG.Impl.Ed25519.AArch64.Pairs
open VG.Proof.Ed25519.AArch64.Pairs VG.Proof.Ed25519 VG.Proof.Ed25519.Word64 VG.Proof.X25519

/-! ## The tables -/

theorem combWords_length : combWords.length = 4992 := by simp [combWords]

theorem combWords_getD {q : Nat} (hq : q < 4992) : combWords.getD q 0 = combWord q := by
  simp [combWords, List.getD_eq_getElem?_getD, hq]

theorem combConsts_eq : combConsts = [(combSym, combWords)] := rfl

/-- The region of the tables at `T`. -/
abbrev TBL (T : Addr) : Region := ⟨T, 8 * combWords.length⟩

/-- The region of the tables. -/
abbrev tblRegion (s : State) : Region := TBL (s.syms combSym)

/-- The tables' words at `T`. -/
def TblWords (T : Addr) (m : Mem) : Prop :=
  ∀ i < combWords.length, m.readW (T + BitVec.ofNat 64 (8 * i)) 64 = combWords.getD i 0

/-- The static, in `s`, as a contract states it: its words, not wrapping around, apart from the
regions `wr`. -/
def CombHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < combWords.length, s.mem.readW (s.syms combSym + BitVec.ofNat 64 (8 * i)) 64 = combWords.getD i 0) ∧
  (s.syms combSym).toNat + 8 * combWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms combSym, 8 * combWords.length⟩ r

/-- The static at `T`: readable, beyond the working space at `base`, word `i` its `combWord i`. -/
structure TblAt (s : State) (base T : Addr) : Prop where
  rd : ∀ i < 4992, InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (8 * i)) 8
  far : ∀ i < 39936, 8192 ≤ ofs base (T + BitVec.ofNat 64 i)
  val : ∀ i < 4992, s.mem.readW (T + BitVec.ofNat 64 (8 * i)) 64 = combWord i

/-- The static survives what keeps the regions and the memory beyond the working space. -/
theorem TblAt.of_far {s t : State} {base T : Addr} (h : TblAt s base T)
    (hrw : t.rd ++ t.wr = s.rd ++ s.wr) (hm : ∀ x, 8192 ≤ ofs base x → t.mem x = s.mem x) :
    TblAt t base T :=
  ⟨fun i hi => hrw ▸ h.rd i hi, h.far, fun i hi => by
    rw [← h.val i hi]
    refine Mem.readW_congr fun b hb => hm _ ?_
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact h.far _ (by omega_using [hi, hb])⟩

/-- The static, from a contract's facts: readable, and apart from the working space at `base`,
one of the regions `wr`. -/
theorem CombHeld.tblAt {s : State} {wr : List Region} {base : Addr} (h : CombHeld s wr)
    (hrd : tblRegion s ∈ s.rd) (hsc : (⟨base, 8192⟩ : Region) ∈ wr) : TblAt s base (s.syms combSym) := by
  obtain ⟨held, fit, dj⟩ := h
  have hl := combWords_length
  refine ⟨fun i hi => ⟨_, List.mem_append_left _ hrd, Offset.contains_base _ (by omega_using [hi, hl])
    (by omega_using [hi])⟩, fun i hi => ?_, fun i hi => by rw [held i (by omega_using [hi, hl]), combWords_getD hi]⟩
  refine Nat.le_of_not_lt fun hlt => dj _ hsc _
    (Offset.contains_base _ (d := i) (n := 1) (k := 8 * combWords.length) (by omega_using [hi, hl]) (by omega_using [hi])) ?_
  simp only [Region.Contains]; simp only [ofs] at hlt; omega_using [hlt]

/-- The memory of the contracts' witnesses: the static at `0x100000` (irreducible: unfolding it
in a definitional check would evaluate the table). -/
@[irreducible] def satMem : Mem := constMem 0x100000 combWords

theorem satMem_held : ∀ i < combWords.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = combWords.getD i 0 := by
  unfold satMem
  intro i hi
  exact constMem_held _ _ (by rw [combWords_length]; omega_using []) i hi

/-! ## The scalar's nibbles -/

/-- Nibble `i` of the bytes at `k`. -/
def nibAt (m : Mem) (k : Addr) (i : Nat) : Nat := (m (off k (i / 2))).toNat / 16 ^ (i % 2) % 16

theorem nibAt_eq (m : Mem) (k : Addr) {i : Nat} (hi : i < 64) :
    nibAt m k i = nib (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt m k 32)) i := by
  rw [nib, decodeLE_nibble, nibbleOf, nibAt]
  obtain hg : (Spec.Ed25519.bytesAt m k 32).getD (i / 2) 0 = m (off k (i / 2)) := by
    simp [Spec.Ed25519.bytesAt, List.getD_eq_getElem?_getD, show i / 2 < 32 by omega_using [hi]]
  rw [hg]
  have := (m (off k (i / 2))).isLt
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h, ite_eq_right (by decide), Nat.pow_zero, Nat.div_one]
  · rw [h, ite_eq_left rfl, Nat.pow_one]; omega_using []

/-- The first `n` nibbles of the scalar `S` in the working space. -/
def NibAt (m : Mem) (base : Addr) (n S : Nat) : Prop :=
  ∀ i < n, m (off base (NIB + i)) = BitVec.ofNat 8 (nib S i)

private theorem nib_lo (b : BitVec 8) :
    (((b.setWidth 64 &&& (15 : BitVec 64)).setWidth 32).setWidth 8 : BitVec 8) = BitVec.ofNat 8 (b.toNat / 16 ^ 0 % 16) := by
  revert b; decide +kernel

private theorem nib_hi (b : BitVec 8) :
    (((b.setWidth 64 >>> 4).setWidth 32).setWidth 8 : BitVec 8) = BitVec.ofNat 8 (b.toNat / 16 ^ 1 % 16) := by
  revert b; decide +kernel

theorem nibbleByte_ok {s : State} {base k : Addr} (hs : Scr s base) (hk : s.gpr .x1 = k) (h11 : s.gpr .x11 = 15)
    {j : Nat} (hj : j < 32) (hr : InRegions (s.rd ++ s.wr) (off k j) 1) :
    WP isa (.block (nibbleByte j)) s fun t =>
      t.mem = (s.mem.write (off base (NIB + 2 * j)) 1 (BitVec.ofNat 8 ((s.mem (off k j)).toNat / 16 ^ 0 % 16))).write
        (off base (NIB + (2 * j + 1))) 1 (BitVec.ofNat 8 ((s.mem (off k j)).toNat / 16 ^ 1 % 16)) ∧
      (∀ r, r ∉ [Reg.x8, .x9] → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  have hN : NIB = 768 := rfl
  have hw : ∀ d, d < 8192 → InRegions s.wr (off base d) 1 := fun d hd =>
    ⟨_, hs.wr, Offset.contains_base _ hd (by omega_using [hd])⟩
  have w0 := hw (NIB + 2 * j) (by omega_using [hj, hN])
  have w1 := hw (NIB + (2 * j + 1)) (by omega_using [hj, hN])
  have l0 : NIB + 2 * j < 4096 * 1 := by omega_using [hj, hN]
  have l1 : NIB + (2 * j + 1) < 4096 * 1 := by omega_using [hj, hN]
  have lj : j < 4096 * 1 := by omega_using [hj]
  have hb : ∀ (m : Mem) (a : Addr), ((m.read a 1).setWidth 32).setWidth 64 = (m a).setWidth 64 :=
    VG.Proof.X25519.AArch64.read1_toNat
  apply WP.of_runBlock
  simp only [nibbleByte, runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.load, State.store,
    RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, Nat.mod_one, l0, l1, lj, and_self,
    show (4 : Nat) < Size.x.bits from by decide, State.read, Size.bits,
    BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq, hs.x0, hk, h11, hr, w0, w1, hb, nib_lo, nib_hi,
    Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, fun r hr => ?_, trivial, trivial, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.1, hr.2, ite_false]

private theorem write1 (m : Mem) (a x : Addr) (w : BitVec 8) : (m.write a 1 w) x = if x = a then w else m x := by
  by_cases h : x = a
  · subst h; simp [Mem.write]
  · simp only [Mem.write, sub_toNat_lt_one, h, ite_false]

/-- The nibbles, from the scalar at `k`, apart from the working space. -/
theorem scalarNibbles_ok {s : State} {base k : Addr} (hs : Scr s base) (hk : s.gpr .x1 = k)
    (hr : ∀ q < 32, InRegions (s.rd ++ s.wr) (off k q) 1) (hd : ∀ q < 32, 8192 ≤ ofs base (off k q)) :
    WP isa (.block scalarNibbles) s fun t => PowersKeep base NIB 64 s t ∧
      NibAt t.mem base 64 (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem k 32)) := by
  have hN : NIB = 768 := rfl
  rw [scalarNibbles, WP.block_append_iff]
  obtain h15 : WP isa (.block [.movz .x .x11 15 0]) s fun t => t.gpr .x11 = 15 ∧ Keeps [.x11] s t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide,
      ite_true, Option.some.injEq, exists_eq_left', RegUpd.gpr_write_self]
    refine ⟨by decide, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
    exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hq)
  refine WP.mono h15 fun a ⟨a11, ka⟩ => ?_
  obtain hsa := hs.of_keeps ka (by decide)
  refine WP.mono (wp_range_flatMap (M := isa) (fun n t => Scr t base ∧ t.gpr .x1 = k ∧ t.gpr .x11 = 15 ∧
      (∀ r, r ∉ [Reg.x8, .x9] → t.gpr r = a.gpr r) ∧ t.rd = a.rd ∧ t.wr = a.wr ∧ t.sp = a.sp ∧
      Outside base NIB 64 a.mem t.mem ∧ ∀ i < 2 * n, t.mem (off base (NIB + i)) = BitVec.ofNat 8 (nibAt a.mem k i))
    (fun j t hj ⟨ht, t1, t11, tg, trd, twr, tsp, tm, tn⟩ => ?_) 32 (Nat.le_refl _) a
    ⟨hsa, (ka.gpr _ (by decide)).trans hk, a11, fun _ _ => rfl, rfl, rfl, rfl, Outside.refl _ _ _ _,
      fun i hi => absurd hi (by omega_using [])⟩) fun t ⟨_, _, _, tg, trd, twr, tsp, tm, tn⟩ => ⟨⟨fun r h19 h1 hc => ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
  · refine WP.mono (nibbleByte_ok ht t1 t11 hj (by rw [trd, twr, ka.rd, ka.wr]; exact hr j hj))
      fun u ⟨um, ug, urd, uwr, usp⟩ => ?_
    obtain e : t.mem (off k j) = a.mem (off k j) := tm _ (Or.inr (by have := hd j hj; omega_using [this, hN]))
    rw [e] at um
    obtain w : ∀ (m : Mem) (d : Nat) (x : BitVec 8) (y : Addr), (m.write (off base d) 1 x) y =
        if y = off base d then x else m y := fun m d x y => write1 m _ y x
    refine ⟨⟨(ug _ (by decide)).trans ht.x0, uwr ▸ ht.wr, ht.nowrap⟩, (ug _ (by decide)).trans t1,
      (ug _ (by decide)).trans t11, fun r hr => (ug r hr).trans (tg r hr), urd.trans trd, uwr.trans twr,
      usp.trans tsp, fun x hx => ?_, fun i hi => ?_⟩
    · obtain n0 : x ≠ off base (NIB + 2 * j) := fun h => by
        rw [h, ofs_off' base (by omega_using [hj, hN])] at hx; omega_using [hx, hj]
      obtain n1 : x ≠ off base (NIB + (2 * j + 1)) := fun h => by
        rw [h, ofs_off' base (by omega_using [hj, hN])] at hx; omega_using [hx, hj]
      rw [um, w, w, ite_eq_right n1, ite_eq_right n0]
      exact tm x hx
    · rw [um, w, w]
      rcases (by omega_using [hi] : i < 2 * j ∨ i = 2 * j ∨ i = 2 * j + 1) with h | h | h
      · rw [ite_eq_right fun h' => by
            have := (off_eq_iff base (by omega_using [hj, hN, h]) (by omega_using [hj, hN])).mp h'; omega_using [this, h],
          ite_eq_right fun h' => by
            have := (off_eq_iff base (by omega_using [hj, hN, h]) (by omega_using [hj, hN])).mp h'; omega_using [this, h]]
        exact tn i h
      · subst h
        rw [ite_eq_right fun h' => by
            have := (off_eq_iff base (by omega_using [hj, hN]) (by omega_using [hj, hN])).mp h'; omega_using [this],
          ite_eq_left rfl, nibAt, show 2 * j / 2 = j by omega_using [], show 2 * j % 2 = 0 by omega_using []]
      · subst h
        rw [ite_eq_left rfl, nibAt, show (2 * j + 1) / 2 = j by omega_using [], show (2 * j + 1) % 2 = 1 by omega_using []]
  · rw [tg r (fun h => hc ((by decide : ∀ q ∈ [Reg.x8, .x9], q ∈ clob) r h)),
      ka.gpr r (fun h => hc ((by decide : ∀ q ∈ [Reg.x11], q ∈ clob) r h))]
  · rw [trd, ka.rd]
  · rw [twr, ka.wr]
  · rw [tsp, ka.sp]
  · rw [← ka.mem]; exact TableFrame.table tm
  · rw [tn i hi, nibAt_eq _ _ hi, ka.mem]

/-! ## The scalar's bits -/

/-- The scalar `S`'s 256 bits, one to a byte at `BIT`. -/
def BitAt (m : Mem) (base : Addr) (S : Nat) : Prop :=
  ∀ i < 256, m (off base (BIT + i)) = BitVec.ofNat 8 (S / 2 ^ i % 2)

/-- Bit `b < 4` of nibble `k` is bit `4 k + b`. -/
theorem nib_bit (S k b : Nat) (hb : b < 4) : nib S k / 2 ^ b % 2 = S / 2 ^ (4 * k + b) % 2 := by
  obtain e : S / 2 ^ (4 * k + b) = S / 16 ^ k / 2 ^ b := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, pow_mul, show (2 : Nat) ^ 4 = 16 from rfl]
  rw [e, nib]
  generalize S / 16 ^ k = x
  rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.div_one] <;> omega_using []

/-- One nibble's bits. -/
theorem bitsBody_ok {s : State} {base : Addr} (hs : Scr s base) {k : Nat} (hk : k < 64) (h2 : s.gpr .x2 = BitVec.ofNat 64 k)
    (h11 : s.gpr .x11 = 1) (n : Nat) (hn : n < 16) (hm : s.mem (off base (NIB + k)) = BitVec.ofNat 8 n) :
    WP isa (.block bitsBody) s fun t =>
      t.mem = (((s.mem.write (off base (BIT + 4 * k)) 1 (BitVec.ofNat 8 (n / 2 ^ 0 % 2))).write
        (off base (BIT + 4 * k + 1)) 1 (BitVec.ofNat 8 (n / 2 ^ 1 % 2))).write
        (off base (BIT + 4 * k + 2)) 1 (BitVec.ofNat 8 (n / 2 ^ 2 % 2))).write
        (off base (BIT + 4 * k + 3)) 1 (BitVec.ofNat 8 (n / 2 ^ 3 % 2)) ∧
      t.gpr .x2 = BitVec.ofNat 64 (k + 1) ∧ (t.gpr .x8 != 0) = decide (k + 1 ≠ 64) ∧
      (∀ r, r ∉ [Reg.x2, .x3, .x4, .x5, .x6, .x7, .x8] → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.sp = s.sp := by
  have hN : NIB = 768 := rfl
  have hB : BIT = 544 := rfl
  have hw : ∀ d, d < 8192 → InRegions s.wr (off base d) 1 := fun d hd =>
    ⟨_, hs.wr, Offset.contains_base _ hd (by omega_using [hd])⟩
  have hb : ∀ (m : Mem) (a : Addr), ((m.read a 1).setWidth 32).setWidth 64 = (m a).setWidth 64 :=
    VG.Proof.X25519.AArch64.read1_toNat
  have ha : base + BitVec.ofNat 64 k + BitVec.ofNat 64 NIB = off base (NIB + k) := by
    rw [Offset.add_add, Nat.add_comm]
  have hr : InRegions (s.rd ++ s.wr) (off base (NIB + k)) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base _ (by show _ ≤ 8192; omega_using [hk, hN])
      (by omega_using [hk, hN])⟩
  have hsh : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) :=
    (by decide : ∀ k < 64, BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k)) k hk
  have hab : ∀ b, base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (BIT + b) = off base (BIT + 4 * k + b) :=
    fun b => by rw [Offset.add_add]; congr 2; omega_using []
  have hab0 : base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 BIT = off base (BIT + 4 * k) := by
    rw [Offset.add_add]; congr 2; omega_using []
  have hwb : ∀ b < 4, InRegions s.wr (off base (BIT + 4 * k + b)) 1 := fun b hb => hw _ (by omega_using [hb, hk, hB])
  have hw0 : InRegions s.wr (off base (BIT + 4 * k)) 1 := hw _ (by omega_using [hk, hB])
  have hbit : ∀ b < 4, BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 8 n) >>> b &&& 1)) =
      BitVec.ofNat 8 (n / 2 ^ b % 2) :=
    (by decide : ∀ n < 16, ∀ b < 4, BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 8 n) >>> b &&& 1)) =
      BitVec.ofNat 8 (n / 2 ^ b % 2)) n hn
  have hcnt : (BitVec.ofNat 64 (k + 1) - 64#64 != 0) = decide (k + 1 ≠ 64) ∧
      BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) :=
    (by decide : ∀ k < 64, (BitVec.ofNat 64 (k + 1) - 64#64 != 0) = decide (k + 1 ≠ 64) ∧
      BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1)) k hk
  apply WP.of_runBlock
  simp only [bitsBody, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.load, State.store,
    RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, Nat.mod_one, and_self,
    State.read, Size.bits, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq, hs.x0, h2, h11, hb, ha, hr, hm, hsh,
    hab, hab0, Nat.add_zero, show NIB < 4096 * 1 from by decide, show BIT < 4096 * 1 from by decide,
    show BIT + 1 < 4096 * 1 from by decide, show BIT + 2 < 4096 * 1 from by decide,
    show BIT + 3 < 4096 * 1 from by decide, true_and, Nat.reduceLT, hw0, hbit 0 (by decide), hbit 1 (by decide),
    hbit 2 (by decide), hbit 3 (by decide), hcnt.1, hcnt.2, hwb 1 (by decide), hwb 2 (by decide), hwb 3 (by decide),
    Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨fun r hr => ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, ite_false]

/-- The bits loop's invariant after `k` nibbles, from `s₀`. -/
structure CombBitsInv (s₀ : State) (base : Addr) (S k : Nat) (t : State) : Prop where
  x0 : t.gpr .x0 = base
  x2 : t.gpr .x2 = BitVec.ofNat 64 k
  x11 : t.gpr .x11 = 1
  bits : ∀ i < 4 * k, t.mem (off base (BIT + i)) = BitVec.ofNat 8 (S / 2 ^ i % 2)
  out : Outside base BIT (4 * k) s₀.mem t.mem
  gpr : ∀ r, r ∉ [Reg.x2, .x3, .x4, .x5, .x6, .x7, .x8, .x11] → t.gpr r = s₀.gpr r
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sp : t.sp = s₀.sp

private theorem write4_at (m : Mem) (base : Addr) {d e : Nat} (hd : d + 4 ≤ 8192) (he : e < 8192)
    (v0 v1 v2 v3 : BitVec 8) :
    ((((m.write (off base d) 1 v0).write (off base (d + 1)) 1 v1).write (off base (d + 2)) 1 v2).write
      (off base (d + 3)) 1 v3) (off base e) =
      if e = d + 3 then v3 else if e = d + 2 then v2 else if e = d + 1 then v1 else if e = d then v0 else m (off base e) := by
  have h0 := off_eq_iff base (d := e) (e := d) (by omega_using [he]) (by omega_using [hd])
  have h1 := off_eq_iff base (d := e) (e := d + 1) (by omega_using [he]) (by omega_using [hd])
  have h2 := off_eq_iff base (d := e) (e := d + 2) (by omega_using [he]) (by omega_using [hd])
  have h3 := off_eq_iff base (d := e) (e := d + 3) (by omega_using [he]) (by omega_using [hd])
  simp only [write1, h0, h1, h2, h3]

private theorem write4_out (m : Mem) (base : Addr) {d : Nat} (hd : d + 4 ≤ 8192) (v0 v1 v2 v3 : BitVec 8) {x : Addr}
    (hx : ofs base x < d ∨ d + 4 ≤ ofs base x) :
    ((((m.write (off base d) 1 v0).write (off base (d + 1)) 1 v1).write (off base (d + 2)) 1 v2).write
      (off base (d + 3)) 1 v3) x = m x := by
  have o : ∀ b, b < 4 → x ≠ off base (d + b) := fun b hb h => by
    rw [h, ofs_off' base (by omega_using [hd, hb])] at hx; omega_using [hx, hb]
  rw [write1, write1, write1, write1, ite_eq_right (o 3 (by decide)), ite_eq_right (o 2 (by decide)),
    ite_eq_right (o 1 (by decide)), ite_eq_right (by simpa using o 0 (by decide))]

theorem bitsStep_ok {s₀ t : State} {base : Addr} (hs : Scr s₀ base) {S k : Nat} (hb : NibAt s₀.mem base 64 S)
    (hk : k < 64) (h : CombBitsInv s₀ base S k t) :
    WP isa (.block bitsBody) t fun u => isa.eval (.nonzero .x .x8) u = some (decide (k + 1 ≠ 64)) ∧
      CombBitsInv s₀ base S (k + 1) u := by
  have hN : NIB = 768 := rfl
  have hB : BIT = 544 := rfl
  have hst : Scr t base := ⟨h.x0, h.wr ▸ hs.wr, hs.nowrap⟩
  have hn : t.mem (off base (NIB + k)) = BitVec.ofNat 8 (nib S k) := by
    rw [h.out _ (Or.inr (by rw [ofs_off' base (by omega_using [hk, hN])]; omega_using [hk, hN, hB])), hb k hk]
  have hd : BIT + 4 * k + 4 ≤ 8192 := by omega_using [hk, hB]
  refine WP.mono (bitsBody_ok hst hk h.x2 h.x11 (nib S k) (nib_lt S k) hn)
    fun u ⟨um, u2, u8, ug, urd, uwr, usp⟩ => ⟨?_, ⟨(ug _ (by decide)).trans h.x0, u2, (ug _ (by decide)).trans h.x11,
      fun i hi => ?_, fun x hx => ?_, fun r hr => ?_, urd.trans h.rd, uwr.trans h.wr, usp.trans h.sp⟩⟩
  · show some (u.read .x .x8 != 0) = _
    rw [read_x, u8]
  · rw [um, write4_at _ _ hd (by omega_using [hi, hk, hB])]
    rcases (by omega_using [hi] : i < 4 * k ∨ i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3) with
      h' | rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by omega_using [h']), ite_eq_right (by omega_using [h']), ite_eq_right (by omega_using [h']),
        ite_eq_right (by omega_using [h'])]
      exact h.bits i h'
    · rw [ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), ite_eq_left rfl,
        nib_bit S k 0 (by decide), Nat.add_zero]
    · rw [ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), ite_eq_left (by omega_using []), nib_bit S k 1 (by decide)]
    · rw [ite_eq_right (by omega_using []), ite_eq_left (by omega_using []), nib_bit S k 2 (by decide)]
    · rw [ite_eq_left (by omega_using []), nib_bit S k 3 (by decide)]
  · rw [um, write4_out _ _ hd _ _ _ _ (by omega_using [hx])]
    exact h.out x (by omega_using [hx])
  · refine (ug r fun hm => hr ?_).trans (h.gpr r hr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]

theorem combBits_ok {s : State} {base : Addr} (hs : Scr s base) {S : Nat} (hb : NibAt s.mem base 64 S) :
    WP isa combBits s fun t => BitAt t.mem base S ∧ Outside base BIT 256 s.mem t.mem ∧
      (∀ r, r ∉ [Reg.x2, .x3, .x4, .x5, .x6, .x7, .x8, .x11] → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  rw [combBits]
  obtain h0 : WP isa (.block [.movz .w .x11 1 0, .movz .w .x2 0 0]) s fun t =>
      t.gpr .x11 = 1 ∧ t.gpr .x2 = BitVec.ofNat 64 0 ∧ Keeps [.x11, .x2] s t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.w.bits from by decide,
      RegUpd.gpr_write, ite_true, ite_false, reduceCtorEq, Option.some.injEq, exists_eq_left']
    refine ⟨by decide, by decide, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]
  refine WP.seq (WP.mono h0 fun a ⟨a11, a2, ka⟩ => ?_)
  apply WP.loop (fun n t => CombBitsInv s base S (64 - n) t ∧ 0 < n ∧ n ≤ 64) (n := 64)
  · intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
    refine WP.mono (bitsStep_ok hs hb (by omega_using []) ht) fun u ⟨ue, hu⟩ => ?_
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨by rw [ue]; rfl, hu.bits, hu.out, hu.gpr, hu.rd, hu.wr, hu.sp⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 64 - (k + 1) + 1 ≠ 64 by omega_using [hk], ne_eq,
        not_false_eq_true, decide_true], k, by omega_using [], ?_, by omega_using [hk], by omega_using [hn]⟩
      rw [show 64 - k = 64 - (k + 1) + 1 by omega_using [hn]]; exact hu
  · refine ⟨⟨(ka.gpr _ (by decide)).trans hs.x0, a2, a11, fun i hi => absurd hi (by omega_using []),
      fun x _ => by rw [ka.mem], fun r hr => ka.gpr r fun hm => hr ?_, ka.rd, ka.wr, ka.sp⟩, by decide, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h <;> simp only [h, true_or, or_true]

/-! ## The digit -/

private def hstep (x b : BitVec 64) : BitVec 64 := x + x + b

private theorem horner_fact : ∀ n < 32,
    hstep (hstep (hstep (hstep (BitVec.setWidth 64 (BitVec.ofNat 8 (n / 2 ^ 4 % 2)))
      (BitVec.setWidth 64 (BitVec.ofNat 8 (n / 2 ^ 3 % 2)))) (BitVec.setWidth 64 (BitVec.ofNat 8 (n / 2 ^ 2 % 2))))
      (BitVec.setWidth 64 (BitVec.ofNat 8 (n / 2 ^ 1 % 2)))) (BitVec.setWidth 64 (BitVec.ofNat 8 (n / 2 ^ 0 % 2))) =
      BitVec.ofNat 64 n := by decide

private theorem sign_fact : ∀ n < 32,
    (0 : BitVec 64) - ((BitVec.ofNat 64 n - BitVec.ofNat 64 16) >>> 63) = mask (decide (n < 16)) ∧
      ((BitVec.ofNat 64 n - BitVec.ofNat 64 16) ^^^ mask (decide (n < 16))) - mask (decide (n < 16)) =
        BitVec.ofNat 64 (Comb26.mag n) := by decide

/-- The chunk `n` of five bits from bit `p` as its digit's magnitude and sign. -/
theorem digit_ok {s : State} {base : Addr} (hs : Scr s base) {p n : Nat} (hp : p + 5 ≤ 256) (hn : n < 32)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 p) (h10 : s.gpr .x10 = 0)
    (hm : ∀ t < 5, s.mem (off base (BIT + p + t)) = BitVec.ofNat 8 (n / 2 ^ t % 2)) :
    WP isa (.block digit) s fun t => t.gpr .x8 = BitVec.ofNat 64 (Comb26.mag n) ∧ t.gpr .x9 = mask (decide (n < 16)) ∧
      Keeps [.x2, .x8, .x9] s t := by
  have hB : BIT = 544 := rfl
  have ha : ∀ t, base + BitVec.ofNat 64 p + BitVec.ofNat 64 (BIT + t) = off base (BIT + p + t) := fun t => by
    rw [Offset.add_add]; congr 2; omega_using []
  have ha0 : base + BitVec.ofNat 64 p + BitVec.ofNat 64 BIT = off base (BIT + p) := by
    rw [Offset.add_add]; congr 2; omega_using []
  have hr : ∀ t < 5, InRegions (s.rd ++ s.wr) (off base (BIT + p + t)) 1 := fun t ht =>
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base _ (by show _ ≤ 8192; omega_using [hp, ht, hB])
      (by omega_using [hp, ht, hB])⟩
  have hr0 : InRegions (s.rd ++ s.wr) (off base (BIT + p)) 1 := hr 0 (by decide)
  have hm0 : s.mem (off base (BIT + p)) = BitVec.ofNat 8 (n / 2 ^ 0 % 2) := hm 0 (by decide)
  have hb : ∀ (m : Mem) (a : Addr), ((m.read a 1).setWidth 32).setWidth 64 = (m a).setWidth 64 :=
    VG.Proof.X25519.AArch64.read1_toNat
  obtain hh := horner_fact n hn
  simp only [hstep] at hh
  apply WP.of_runBlock
  simp only [digit, mov, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    runBlock_cons, runStep_some, runBlock_nil, exec, read_x, addr, State.load,
    RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, Nat.mod_one, Nat.add_zero,
    Nat.reduceLT, and_self, true_and, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq, hs.x0, h19, h10, ha, ha0,
    hb, hr0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide), hr 4 (by decide),
    hm0, hm 1 (by decide), hm 2 (by decide), hm 3 (by decide), hm 4 (by decide), hh,
    show BIT + 4 < 4096 * 1 from by decide, show BIT + 3 < 4096 * 1 from by decide,
    show BIT + 2 < 4096 * 1 from by decide, show BIT + 1 < 4096 * 1 from by decide,
    show BIT < 4096 * 1 from by decide, (sign_fact n hn).1, (sign_fact n hn).2,
    show (63 : Nat) < Size.x.bits from by decide, show (16 : Nat) < 4096 from by decide, Size.bits, BitVec.add_zero,
    Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- Bit `t < 5` of digit `j` of `S` in radix 32 is bit `5 j + t` of `S`. -/
theorem chunk_bit (S j t : Nat) (ht : t < 5) : Comb26.nib S j / 2 ^ t % 2 = S / 2 ^ (5 * j + t) % 2 := by
  obtain e : S / 2 ^ (5 * j + t) = S / 32 ^ j / 2 ^ t := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, pow_mul, show (2 : Nat) ^ 5 = 32 from rfl]
  rw [e, Comb26.nib]
  generalize S / 32 ^ j = x
  rcases (by omega_using [ht] : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.div_one] <;> omega_using []

/-- Digit `j < 51`'s bits. -/
theorem BitAt.chunk {m : Mem} {base : Addr} {S : Nat} (h : BitAt m base S) {j : Nat} (hj : j < 51) :
    ∀ t < 5, m (off base (BIT + 5 * j + t)) = BitVec.ofNat 8 (Comb26.nib S j / 2 ^ t % 2) := fun t ht => by
  rw [chunk_bit S j t ht, show BIT + 5 * j + t = BIT + (5 * j + t) by omega_using []]
  exact h _ (by omega_using [hj, ht])

/-! ## The selection -/

/-- Word `q < 12` of entry `a` of table `i`: the identity's `[1, 1, 0]` for `a = 0`. -/
def selWord (i a q : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((combCoord (Comb26.combCached i a) (q / 4)).val / 2 ^ (64 * (q % 4)) % 2 ^ 64)

theorem selWord_succ {i m q : Nat} (hm : m < 16) (hq : q < 12) :
    combWord (192 * i + 12 * m + q) = selWord i (m + 1) q := by
  unfold combWord selWord combPart
  rw [show (192 * i + 12 * m + q) / 192 = i by omega_using [hm, hq],
    show (192 * i + 12 * m + q) % 192 / 12 = m by omega_using [hm, hq],
    show (192 * i + 12 * m + q) % 12 = q by omega_using [hq], show (192 * i + 12 * m + q) % 4 = q % 4 by omega_using []]

private theorem selWord_zero_fact : ∀ q < 12,
    BitVec.ofNat 64 ((combCoord ⟨1, 1, 0, 2⟩ (q / 4)).val / 2 ^ (64 * (q % 4)) % 2 ^ 64) =
      (if q = 0 ∨ q = 4 then 1 else 0 : BitVec 64) := by decide

theorem selWord_zero (i q : Nat) (hq : q < 12) : selWord i 0 q = (if q = 0 ∨ q = 4 then 1 else 0 : BitVec 64) := by
  obtain e : Comb26.combCached i 0 = ⟨1, 1, 0, 2⟩ := rfl
  rw [selWord, e]
  exact selWord_zero_fact q hq

private theorem entryReg_ne : ∀ q < 12, ∀ q' < 12, q ≠ q' → entryReg q ≠ entryReg q' := by decide

private theorem entryReg_out : ∀ q < 12, entryReg q ∉ [Reg.x0, .x1, .x2, .x3, .x8, .x9, .x10, .x19] := by decide

private theorem entryReg_mem : ∀ q < 12, entryReg q ∈ [Reg.x4, .x5, .x6, .x7, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24] := by
  decide

/-- The registers the selection writes, but `x1`. -/
abbrev selRegs : List Reg := [.x2, .x3, .x4, .x5, .x6, .x7, .x8, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24]

theorem selectPair_ok {s : State} {p : Addr} (hp : s.gpr .x1 = p) {j : Nat} (hj : j < 6) {w0 w1 : BitVec 64}
    (r0 : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (16 * j)) 8)
    (r1 : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (16 * j) + 8) 8)
    (e0 : s.mem.readW (p + BitVec.ofNat 64 (16 * j)) 64 = w0)
    (e1 : s.mem.readW (p + BitVec.ofNat 64 (16 * j) + 8) 64 = w1) :
    WP isa (.block (selectPair j)) s fun t =>
      t.gpr (entryReg (2 * j)) = (if s.zf = true then w0 else s.gpr (entryReg (2 * j))) ∧
      t.gpr (entryReg (2 * j + 1)) = (if s.zf = true then w1 else s.gpr (entryReg (2 * j + 1))) ∧
      t.zf = s.zf ∧ (∀ r, r ∉ [Reg.x2, .x3, entryReg (2 * j), entryReg (2 * j + 1)] → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  obtain a := entryReg_out (2 * j) (by omega_using [hj])
  obtain b := entryReg_out (2 * j + 1) (by omega_using [hj])
  obtain ab := entryReg_ne (2 * j) (by omega_using [hj]) (2 * j + 1) (by omega_using [hj]) (by omega_using [])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at a b
  have l : 16 * j ≤ 504 := by omega_using [hj]
  have al : 16 * j % 8 = 0 := by omega_using []
  apply WP.of_runBlock
  simp only [selectPair, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, State.load, CondCode.holds,
    RegUpd.gpr_write, RegUpd.zf_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, l, al, hp, r0, r1, and_self,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.setWidth_eq, ite_true, ite_false,
    a.2.2.1, a.2.2.2.1, Ne.symm a.2.2.2.1, b.2.2.1, b.2.2.2.1, ab, Ne.symm ab, Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, trivial, fun r hr => ?_, trivial, trivial, trivial, rfl⟩
  · rw [← e0]; rfl
  · rw [← e1]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]

/-- What a candidate's words do to the registers, after `n` pairs: those so far are the candidate's
where the condition holds. -/
structure PairInv (s₀ : State) (W : Nat → BitVec 64) (n : Nat) (s : State) : Prop where
  done : ∀ q < 2 * n, s.gpr (entryReg q) = if s₀.zf = true then W q else s₀.gpr (entryReg q)
  rest : ∀ q < 12, 2 * n ≤ q → s.gpr (entryReg q) = s₀.gpr (entryReg q)
  zf : s.zf = s₀.zf
  gpr : ∀ r, r ∉ selRegs → s.gpr r = s₀.gpr r
  x8 : s.gpr .x8 = s₀.gpr .x8
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp

theorem selectPairs_ok {s : State} {p : Addr} (hp : s.gpr .x1 = p) {W : Nat → BitVec 64}
    (hr : ∀ q < 12, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (8 * q)) 8)
    (hw : ∀ q < 12, s.mem.readW (p + BitVec.ofNat 64 (8 * q)) 64 = W q) :
    WP isa (.block ((List.range 6).flatMap selectPair)) s (PairInv s W 6) := by
  refine wp_range_flatMap (M := isa) (PairInv s W) (fun j t hj h => ?_) 6 (Nat.le_refl _) s
    ⟨fun q hq => absurd hq (by omega_using []), fun _ _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a0 : p + BitVec.ofNat 64 (16 * j) = p + BitVec.ofNat 64 (8 * (2 * j)) := by
    rw [show 16 * j = 8 * (2 * j) by omega_using []]
  have a1 : p + BitVec.ofNat 64 (16 * j) + 8 = p + BitVec.ofNat 64 (8 * (2 * j + 1)) := by
    rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl, Offset.add_add, show 16 * j + 8 = 8 * (2 * j + 1) by omega_using []]
  refine WP.mono (selectPair_ok ((h.gpr _ (by decide)).trans hp) hj (w0 := W (2 * j)) (w1 := W (2 * j + 1))
    (by rw [a0, h.rd, h.wr]; exact hr _ (by omega_using [hj])) (by rw [a1, h.rd, h.wr]; exact hr _ (by omega_using [hj]))
    (by rw [a0, h.mem]; exact hw _ (by omega_using [hj])) (by rw [a1, h.mem]; exact hw _ (by omega_using [hj])))
    fun u ⟨u0, u1, uz, ug, um, urd, uwr, usp⟩ => ?_
  obtain m0 := entryReg_mem (2 * j) (by omega_using [hj])
  obtain m1 := entryReg_mem (2 * j + 1) (by omega_using [hj])
  obtain o8 : ∀ r, r ∉ selRegs → r ∉ [Reg.x2, .x3, entryReg (2 * j), entryReg (2 * j + 1)] := fun r hr hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · subst h; exact hr (by decide)
    · subst h; exact hr (by decide)
    · exact hr ((by decide : ∀ q ∈ [Reg.x4, .x5, .x6, .x7, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24], q ∈ selRegs) r (h ▸ m0))
    · exact hr ((by decide : ∀ q ∈ [Reg.x4, .x5, .x6, .x7, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24], q ∈ selRegs) r (h ▸ m1))
  obtain other : ∀ q < 12, q ≠ 2 * j → q ≠ 2 * j + 1 → u.gpr (entryReg q) = t.gpr (entryReg q) := fun q hq h0 h1 => by
    refine ug _ fun hm => ?_
    obtain o := entryReg_out q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm o
    rcases hm with h | h | h | h
    · exact o.2.2.1 h
    · exact o.2.2.2.1 h
    · exact entryReg_ne q hq _ (by omega_using [hj]) h0 h
    · exact entryReg_ne q hq _ (by omega_using [hj]) h1 h
  refine ⟨fun q hq => ?_, fun q hq hn => ?_, uz.trans h.zf, fun r hr => (ug r (o8 r hr)).trans (h.gpr r hr), ?_,
    um.trans h.mem, urd.trans h.rd, uwr.trans h.wr, usp.trans h.sp⟩
  · rcases (by omega_using [hq] : q < 2 * j ∨ q = 2 * j ∨ q = 2 * j + 1) with hq | rfl | rfl
    · rw [other q (by omega_using [hq, hj]) (by omega_using [hq]) (by omega_using [hq])]; exact h.done q hq
    · rw [u0, h.zf, h.rest _ (by omega_using [hj]) (Nat.le_refl _)]
    · rw [u1, h.zf, h.rest _ (by omega_using [hj]) (by omega_using [])]
  · rw [other q hq (by omega_using [hn]) (by omega_using [hn])]; exact h.rest q hq (by omega_using [hn])
  · refine (ug _ fun hm => ?_).trans h.x8
    obtain o := entryReg_out (2 * j) (by omega_using [hj])
    obtain o' := entryReg_out (2 * j + 1) (by omega_using [hj])
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, reduceCtorEq, false_or] at hm o o'
    rcases hm with h | h
    · exact o.2.2.2.2.1 h.symm
    · exact o'.2.2.2.2.1 h.symm

private theorem count_fact : ∀ a ≤ 16, ∀ m < 16,
    (BitVec.ofNat 64 a - BitVec.ofNat 64 m) - BitVec.ofNat 64 1 = BitVec.ofNat 64 a - BitVec.ofNat 64 (m + 1) ∧
      decide (((BitVec.ofNat 64 a - BitVec.ofNat 64 (m + 1)) &&& (BitVec.ofNat 64 a - BitVec.ofNat 64 (m + 1)) : Word) = 0) =
        decide (a = m + 1) := by decide

theorem selectTest_ok {s : State} {a m : Nat} (ha : a ≤ 16) (hm : m < 16)
    (h8 : s.gpr .x8 = BitVec.ofNat 64 a - BitVec.ofNat 64 m) :
    WP isa (.block [.subImm .x .x8 .x8 1, .tst .x .x8 .x8]) s fun t =>
      t.gpr .x8 = BitVec.ofNat 64 a - BitVec.ofNat 64 (m + 1) ∧ t.zf = decide (a = m + 1) ∧ Keeps [.x8] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (1 : Nat) < 4096 from by decide,
    RegUpd.gpr_write, BitVec.setWidth_eq, ite_true, h8, (count_fact a ha m hm).1, (count_fact a ha m hm).2,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

theorem advance_ok (s : State) :
    WP isa (.block [.addImm .x .x1 .x1 96]) s fun t =>
      t.gpr .x1 = s.gpr .x1 + BitVec.ofNat 64 96 ∧ Keeps [.x1] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (96 : Nat) < 4096 from by decide,
    RegUpd.gpr_write_self, BitVec.setWidth_eq, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr)

/-- The selection's invariant after `m` candidates. -/
structure SelInv (s₀ : State) (base T : Addr) (i a m : Nat) (s : State) : Prop where
  x1 : s.gpr .x1 = T + BitVec.ofNat 64 (1536 * i + 96 * m)
  x8 : s.gpr .x8 = BitVec.ofNat 64 a - BitVec.ofNat 64 m
  words : ∀ q < 12, s.gpr (entryReg q) = if a ≤ m then selWord i a q else selWord i 0 q
  gpr : ∀ r, r ∉ .x1 :: selRegs → s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp

theorem selectEntry_ok {s₀ s : State} {base T : Addr} {i a m : Nat} (htb : TblAt s₀ base T) (hi : i < 26) (ha : a ≤ 16)
    (hm : m < 16) (h : SelInv s₀ base T i a m s) : WP isa (.block selectEntry) s (SelInv s₀ base T i a (m + 1)) := by
  obtain ad : ∀ q, T + BitVec.ofNat 64 (1536 * i + 96 * m) + BitVec.ofNat 64 (8 * q) =
      T + BitVec.ofNat 64 (8 * (192 * i + 12 * m + q)) := fun q => by
    rw [Offset.add_add, show 1536 * i + 96 * m + 8 * q = 8 * (192 * i + 12 * m + q) by omega_using []]
  simp only [selectEntry, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (selectTest_ok ha hm h.x8) fun t ⟨t8, tz, kt⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (selectPairs_ok (W := selWord i (m + 1)) ((kt.gpr _ (by decide)).trans h.x1) (fun q hq => by
      rw [ad, kt.rd, kt.wr, h.rd, h.wr]; exact htb.rd _ (by omega_using [hi, hm, hq])) (fun q hq => by
      rw [ad, kt.mem, h.mem, htb.val _ (by omega_using [hi, hm, hq]), selWord_succ hm hq])) fun u hu => ?_
  refine WP.mono (advance_ok u) fun v ⟨v1, kv⟩ => ?_
  refine ⟨?_, ?_, fun q hq => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · rw [v1, hu.gpr _ (by decide), kt.gpr _ (by decide), h.x1, Offset.add_add,
      show 1536 * i + 96 * m + 96 = 1536 * i + 96 * (m + 1) by omega_using []]
  · rw [kv.gpr _ (by decide), hu.x8, t8]
  · obtain o := entryReg_out q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at o
    rw [kv.gpr _ (by simpa only [List.mem_singleton] using o.2.1), hu.done q (by omega_using [hq]), tz,
      kt.gpr _ (by simpa only [List.mem_singleton] using o.2.2.2.2.1), h.words q hq]
    rcases (by omega_using [] : a ≤ m ∨ a = m + 1 ∨ m + 1 < a) with h1 | h1 | h1
    · rw [ite_eq_right (by rw [decide_eq_true_eq]; omega_using [h1]), ite_eq_left h1, ite_eq_left (by omega_using [h1])]
    · subst h1; rw [ite_eq_left (decide_eq_true rfl), ite_eq_left (Nat.le_refl _)]
    · rw [ite_eq_right (by rw [decide_eq_true_eq]; omega_using [h1]), ite_eq_right (by omega_using [h1]),
        ite_eq_right (by omega_using [h1])]
  · simp only [List.mem_cons, not_or] at hr
    obtain ⟨h1, hr⟩ := hr
    rw [kv.gpr r (by simpa only [List.mem_singleton] using h1), hu.gpr r (by simpa only [List.mem_cons, not_or] using hr),
      kt.gpr r (by simp only [List.mem_singleton]; exact hr.2.2.2.2.2.2.1), h.gpr r (by simpa only [List.mem_cons, not_or] using ⟨h1, hr⟩)]
  · rw [kv.mem, hu.mem, kt.mem, h.mem]
  · rw [kv.rd, hu.rd, kt.rd, h.rd]
  · rw [kv.wr, hu.wr, kt.wr, h.wr]
  · rw [kv.sp, hu.sp, kt.sp, h.sp]

theorem selectInit_ok (s : State) (i : Nat) :
    WP isa (.block selectInit) s fun t => (∀ q < 12, t.gpr (entryReg q) = selWord i 0 q) ∧
      Keeps [.x4, .x5, .x6, .x7, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24] s t := by
  apply WP.of_runBlock
  simp only [selectInit, List.range, List.range.loop, List.map_cons, List.map_nil, entryReg, List.getD_cons_zero,
    List.getD_cons_succ, runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.w.bits from by decide,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨fun q hq => ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [selWord_zero i q hq]
    rcases (by omega_using [hq] : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false] <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

theorem select_ok {s : State} {base T : Addr} {i a : Nat} (htb : TblAt s base T) (hi : i < 26) (ha : a ≤ 16)
    (h1 : s.gpr .x1 = T + BitVec.ofNat 64 (1536 * i)) (h8 : s.gpr .x8 = BitVec.ofNat 64 a) :
    WP isa (.block select) s fun t => (∀ q < 12, t.gpr (entryReg q) = selWord i a q) ∧
      t.gpr .x1 = T + BitVec.ofNat 64 (1536 * (i + 1)) ∧
      (∀ r, r ∉ .x1 :: selRegs → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  rw [select, WP.block_append_iff]
  refine WP.mono (selectInit_ok s i) fun u ⟨uw, ku⟩ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (SelInv s base T i a) (fun m t hm h => selectEntry_ok htb hi ha hm h) 16
    (Nat.le_refl _) u ⟨?_, ?_, fun q hq => ?_, fun r hr => ku.gpr r fun hm => hr ?_, ku.mem, ku.rd, ku.wr, ku.sp⟩)
    fun t h => ⟨fun q hq => ?_, ?_, h.gpr, h.mem, h.rd, h.wr, h.sp⟩
  · rw [ku.gpr _ (by decide), h1, Nat.mul_zero, Nat.add_zero]
  · rw [ku.gpr _ (by decide), h8, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
  · rw [uw q hq]
    split
    · rw [show a = 0 by omega_using [‹a ≤ 0›]]
    · rfl
  · exact (by decide : ∀ q ∈ [Reg.x4, .x5, .x6, .x7, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24], q ∈ Reg.x1 :: selRegs) r hm
  · rw [h.words q hq, ite_eq_left ha]
  · rw [h.x1, show 1536 * i + 96 * 16 = 1536 * (i + 1) by omega_using []]

/-- The entry's coordinates in registers. -/
theorem entry_v4 {t : State} {i a : Nat} (h : ∀ q < 12, t.gpr (entryReg q) = selWord i a q) :
    v4 t .x4 .x5 .x6 .x7 = (combCoord (Comb26.combCached i a) 0).val ∧
    v4 t .x12 .x13 .x14 .x15 = (combCoord (Comb26.combCached i a) 1).val ∧
    v4 t .x21 .x22 .x23 .x24 = (combCoord (Comb26.combCached i a) 2).val := by
  obtain hv : ∀ x : Spec.X25519.Fe, val4 (BitVec.ofNat 64 (x.val / 2 ^ (64 * 0) % 2 ^ 64)) (BitVec.ofNat 64 (x.val / 2 ^ (64 * 1) % 2 ^ 64))
      (BitVec.ofNat 64 (x.val / 2 ^ (64 * 2) % 2 ^ 64)) (BitVec.ofNat 64 (x.val / 2 ^ (64 * 3) % 2 ^ 64)) = x.val := fun x => by
    have := x.isLt
    simp only [val4, BitVec.toNat_ofNat, Spec.X25519.P, Nat.mul_zero, Nat.mul_one, Nat.pow_zero, Nat.div_one, Nat.mod_mod,
      show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl] at this ⊢
    omega_using [this]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hv]; exact congr (congr (congr (congrArg val4 (h 0 (by decide))) (h 1 (by decide))) (h 2 (by decide))) (h 3 (by decide))
  · rw [← hv]; exact congr (congr (congr (congrArg val4 (h 4 (by decide))) (h 5 (by decide))) (h 6 (by decide))) (h 7 (by decide))
  · rw [← hv]; exact congr (congr (congr (congrArg val4 (h 8 (by decide))) (h 9 (by decide))) (h 10 (by decide))) (h 11 (by decide))

/-! ## The sign -/

/-- `p` less an element, in words. -/
theorem negT_value (c0 c1 c2 c3 : Word) (hc : val4 c0 c1 c2 c3 < Spec.X25519.P) :
    let n0 : Word := 0 - BitVec.ofNat 64 19
    let n1 : Word := 0 - BitVec.ofNat 64 1
    let n3 : Word := n1 >>> 1
    let k0 := carryOut n0 (~~~c0) true
    let k1 := carryOut n1 (~~~c1) k0
    let k2 := carryOut n1 (~~~c2) k1
    toFe (val4 (addCarry n0 (~~~c0) true) (addCarry n1 (~~~c1) k0) (addCarry n1 (~~~c2) k1)
      (addCarry n3 (~~~c3) k2)) = 0 - toFe (val4 c0 c1 c2 c3) := by
  intro n0 n1 n3 k0 k1 k2
  obtain e := sub4_value n0 n1 n1 n3 c0 c1 c2 c3 true
  obtain hp : val4 n0 n1 n1 n3 = Spec.X25519.P := by decide
  obtain hl := val4_lt (addCarry n0 (~~~c0) true) (addCarry n1 (~~~c1) k0) (addCarry n1 (~~~c2) k1) (addCarry n3 (~~~c3) k2)
  obtain hk := Bool.toNat_le (carryOut n3 (~~~c3) k2)
  rw [← toFe_zero]
  apply toFe_sub
  simp only [Bool.toNat_true, Nat.sub_self, Nat.add_zero] at e
  rw [hp] at e
  change val4 (addCarry n0 (~~~c0) true) (addCarry n1 (~~~c1) k0) (addCarry n1 (~~~c2) k1) (addCarry n3 (~~~c3) k2) +
    val4 c0 c1 c2 c3 = Spec.X25519.P + 2 ^ 256 * (1 - (carryOut n3 (~~~c3) k2).toNat) at e
  generalize val4 (addCarry n0 (~~~c0) true) (addCarry n1 (~~~c1) k0) (addCarry n1 (~~~c2) k1) (addCarry n3 (~~~c3) k2) = R at *
  have h1 : (carryOut n3 (~~~c3) k2).toNat = 1 := by omega_using [e, hl, hc, hk]
  rw [h1, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at e
  rw [e, Nat.mod_self, Nat.zero_mod]

theorem negT_ok (s : State) (hz : s.gpr .x10 = 0) (hc : v4 s .x21 .x22 .x23 .x24 < Spec.X25519.P) :
    WP isa (.block negT) s fun t =>
      toFe (v4 t .x2 .x17 .x20 .x8) = 0 - toFe (v4 s .x21 .x22 .x23 .x24) ∧ Keeps [.x2, .x3, .x8, .x17, .x20] s t := by
  apply WP.of_runBlock
  simp only [v4, negT, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (19 : Nat) < 4096 from by decide,
    show (1 : Nat) < 4096 from by decide, show (1 : Nat) < Size.x.bits from by decide,
    ↓RegUpd.gpr_write, ↓RegUpd.gpr_addWithCarry, ↓RegUpd.c_addWithCarry,
    BitVec.setWidth_eq, ↓reduceIte, reduceCtorEq, hz, Option.some.injEq, exists_eq_left']
  sum_done (negT_value (s.gpr .x21) (s.gpr .x22) (s.gpr .x23) (s.gpr .x24) hc)

private theorem mask_zero : ∀ b : Bool, decide ((mask b &&& mask b : Word) = 0) = !b := by decide

theorem negateRegs_ok (s : State) {sg : Bool} (h9 : s.gpr .x9 = mask sg) :
    WP isa (.block negateRegs) s fun t =>
      v4 t .x16 .x4 .x5 .x6 = (if sg = true then v4 s .x12 .x13 .x14 .x15 else v4 s .x4 .x5 .x6 .x7) ∧
      v4 t .x12 .x13 .x14 .x15 = (if sg = true then v4 s .x4 .x5 .x6 .x7 else v4 s .x12 .x13 .x14 .x15) ∧
      v4 t .x21 .x22 .x23 .x24 = (if sg = true then v4 s .x2 .x17 .x20 .x8 else v4 s .x21 .x22 .x23 .x24) ∧
      Keeps [.x16, .x4, .x5, .x6, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24] s t := by
  apply WP.of_runBlock
  simp only [negateRegs, swapWord, List.cons_append, List.nil_append, v4, runBlock_cons, runStep_some, runBlock_nil,
    exec, read_x, CondCode.holds, RegUpd.zf_write, h9, mask_zero, Bool.not_not,
    ↓RegUpd.gpr_write, BitVec.setWidth_eq, ↓reduceIte, reduceCtorEq, Option.some.injEq, exists_eq_left', ite_val4]
  refine ⟨trivial, trivial, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-! ## The entry in memory -/

/-- `t` is `s` but for the registers of `lclob` and slots 0–13, and `x1` and `x19`. -/
structure EF (base : Addr) (s t : State) : Prop where
  gpr : ∀ r, r ∉ .x1 :: .x19 :: lclob → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  mem : Outside base 64 448 s.mem t.mem

theorem EF.trans {base : Addr} {s t u : State} (h : EF base s t) (k : EF base t u) : EF base s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp, h.mem.trans k.mem⟩

theorem EF.of_lf {base : Addr} {s t : State} (h : LF base s t) : EF base s t :=
  ⟨fun r hr => h.gpr r fun hm => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)), h.rd, h.wr, h.sp, h.mem⟩

theorem EF.of_keeps {base : Addr} {rs : List Reg} {s t : State} (k : Keeps rs s t)
    (hr : ∀ r ∈ rs, r ∈ .x1 :: .x19 :: lclob) : EF base s t :=
  ⟨fun r h => k.gpr r fun hm => h (hr r hm), k.rd, k.wr, k.sp, by rw [k.mem]; exact Outside.refl _ _ _ _⟩

theorem EF.scr {base : Addr} {s t : State} (h : EF base s t) (hs : Scr s base) : Scr t base :=
  ⟨(h.gpr _ (by decide)).trans hs.x0, h.wr ▸ hs.wr, hs.nowrap⟩

theorem EF.zero {base : Addr} {s t : State} (h : EF base s t) (hz : s.gpr .x10 = 0) : t.gpr .x10 = 0 :=
  (h.gpr _ (by decide)).trans hz

theorem entryStore_ok {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (.block entryStore) s fun t =>
      env t.mem base 4 = toFe (v4 s .x16 .x4 .x5 .x6) ∧ env t.mem base 5 = toFe (v4 s .x12 .x13 .x14 .x15) ∧
      env t.mem base 6 = toFe (v4 s .x21 .x22 .x23 .x24) ∧
      (∀ i : Slot, i ≠ 4 → i ≠ 5 → i ≠ 6 → env t.mem base i = env s.mem base i ∧
        fe t.mem base (offset i) = fe s.mem base (offset i)) ∧ t.gpr = s.gpr ∧ LF base s t := by
  simp only [entryStore, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (putPairs_ok hs 4 (by decide) _ _ _ _) fun a ⟨pa, ga, fa⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (putPairs_ok (pa.scr hs) 5 (by decide) _ _ _ _) fun b ⟨pb, gb, fb⟩ => ?_
  refine WP.mono (putPairs_ok (pb.scr (pa.scr hs)) 6 (by decide) _ _ _ _) fun t ⟨pt, gt, ft⟩ => ?_
  refine ⟨?_, ?_, ?_, fun i h4 h5 h6 => ⟨?_, ?_⟩, by rw [gt, gb, ga],
    (pa.lf (by decide)).trans ((pb.lf (by decide)).trans (pt.lf (by decide)))⟩
  · rw [env, F, pt.fe (by decide), pb.fe (by decide), fa]
  · rw [env, F, pt.fe (by decide), fb, v4, ga]
  · rw [env, F, ft, v4, gb, ga]
  · rw [env, env, F, pt.fe h6, pb.fe h5, pa.fe h4]
  · rw [pt.fe h6, pb.fe h5, pa.fe h4]

/-- The entry of the chunk `n` at bit `x19` of table `i`, `[(n - 16) 1024^i]B` cached, in slots 4–6. -/
theorem entry_ok {s : State} {base T : Addr} (hs : Scr s base) (htb : TblAt s base T) {i p n : Nat} (hi : i < 26)
    (hn : n < 32) (hp : p + 5 ≤ 256) (h19 : s.gpr .x19 = BitVec.ofNat 64 p)
    (h1 : s.gpr .x1 = T + BitVec.ofNat 64 (1536 * i)) (h10 : s.gpr .x10 = 0)
    (hm : ∀ t < 5, s.mem (off base (BIT + p + t)) = BitVec.ofNat 8 (n / 2 ^ t % 2)) :
    WP isa (.block entry) s fun t =>
      (∃ q, q.Z = 1 ∧ Rep q ((((n : ℤ) - 16) * 1024 ^ i) • baseAff) ∧ env t.mem base 4 = q.Y - q.X ∧
        env t.mem base 5 = q.Y + q.X ∧ env t.mem base 6 = q.T * 2 * Spec.Ed25519.d) ∧
      (∀ j : Slot, j.val < 4 → env t.mem base j = env s.mem base j ∧ fe t.mem base (offset j) = fe s.mem base (offset j)) ∧
      t.gpr .x1 = T + BitVec.ofNat 64 (1536 * (i + 1)) ∧ t.gpr .x19 = s.gpr .x19 ∧ EF base s t := by
  obtain hmag : Comb26.mag n ≤ 16 := by unfold Comb26.mag; split <;> omega_using [hn]
  rw [entry, WP.block_append_iff]
  refine WP.mono (digit_ok hs hp hn h19 h10 hm) fun a ⟨a8, a9, ka⟩ => ?_
  obtain hta : TblAt a base T := htb.of_far (by rw [ka.rd, ka.wr]) fun x _ => by rw [ka.mem]
  rw [WP.block_append_iff]
  refine WP.mono (select_ok hta hi hmag ((ka.gpr _ (by decide)).trans h1) a8) fun b ⟨bw, b1, bg, bm, brd, bwr, bsp⟩ => ?_
  obtain ⟨bx, by', bt⟩ := entry_v4 bw
  obtain b10 : b.gpr .x10 = 0 := by rw [bg _ (by decide), ka.gpr _ (by decide), h10]
  rw [WP.block_append_iff]
  refine WP.mono (negT_ok b b10 (by rw [bt]; exact Fin.isLt _)) fun c ⟨ct, kc⟩ => ?_
  obtain c9 : c.gpr .x9 = mask (decide (n < 16)) := by rw [kc.gpr _ (by decide), bg _ (by decide), a9]
  obtain hsc : Scr c base := ⟨by rw [kc.gpr _ (by decide), bg _ (by decide), ka.gpr _ (by decide)]; exact hs.x0,
    by rw [kc.wr, bwr, ka.wr]; exact hs.wr, hs.nowrap⟩
  rw [WP.block_append_iff]
  refine WP.mono (negateRegs_ok c c9) fun d ⟨dx, dy, dt, kd⟩ => ?_
  refine WP.mono (entryStore_ok (hsc.of_keeps kd (by decide))) fun t ⟨t4, t5, t6, tr, tg, tl⟩ => ?_
  obtain kk : ∀ r ∈ [Reg.x4, .x5, .x6, .x7, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24], c.gpr r = b.gpr r := by
    intro r hr
    exact kc.gpr r fun h => by revert r; decide
  obtain cx : v4 c .x4 .x5 .x6 .x7 = v4 b .x4 .x5 .x6 .x7 := by
    rw [v4, kk _ (by decide), kk _ (by decide), kk _ (by decide), kk _ (by decide)]
  obtain cy : v4 c .x12 .x13 .x14 .x15 = v4 b .x12 .x13 .x14 .x15 := by
    rw [v4, kk _ (by decide), kk _ (by decide), kk _ (by decide), kk _ (by decide)]
  obtain cz : v4 c .x21 .x22 .x23 .x24 = v4 b .x21 .x22 .x23 .x24 := by
    rw [v4, kk _ (by decide), kk _ (by decide), kk _ (by decide), kk _ (by decide)]
  rw [cx, cy, bx, by'] at dx dy
  rw [cz, bt] at dt
  rw [bt, toFe_self] at ct
  obtain md : d.mem = s.mem := by rw [kd.mem, kc.mem, bm, ka.mem]
  obtain tf : ∀ (z : Bool) (x y : Nat), toFe (if z = true then x else y) = if z = true then toFe x else toFe y :=
    fun z x y => by cases z <;> rfl
  rw [dx, tf, toFe_self, toFe_self] at t4
  rw [dy, tf, toFe_self, toFe_self] at t5
  rw [dt, tf, ct, toFe_self] at t6
  obtain ⟨q, hq, hqz, hrq⟩ := Comb26.combEntry_ok i n hi hn
  refine ⟨⟨q, hqz, hrq, ?_⟩, fun j hj => ?_, ?_, ?_, ?_⟩
  · obtain c0 : ∀ p, combCoord p 0 = p.X := fun _ => rfl
    obtain c1 : ∀ p, combCoord p 1 = p.Y := fun _ => rfl
    obtain c2 : ∀ p, combCoord p 2 = p.Z := fun _ => rfl
    rw [c0, c1] at t4 t5
    rw [c2] at t6
    obtain hc := congrArg (fun p => (p.X, p.Y, p.Z)) hq
    simp only [cache, Prod.mk.injEq] at hc
    rw [t4, t5, t6]
    by_cases hlt : n < 16
    · simp only [hlt, ↓reduceIte, negCached] at hc
      simp only [hlt, decide_true, ↓reduceIte]
      exact hc
    · simp only [hlt, ↓reduceIte] at hc
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hc
  · obtain h := tr j (by rintro rfl; revert hj; decide) (by rintro rfl; revert hj; decide) (by rintro rfl; revert hj; decide)
    rw [md] at h
    exact h
  · rw [tg, kd.gpr _ (by decide), kc.gpr _ (by decide), b1]
  · rw [tg, kd.gpr _ (by decide), kc.gpr _ (by decide), bg _ (by decide), ka.gpr _ (by decide)]
  · refine (EF.of_keeps ka (by decide)).trans (EF.trans (t := b) ⟨fun r hr => bg r fun h => hr ?_, brd, bwr, bsp, ?_⟩
      ((EF.of_keeps kc (by decide)).trans ((EF.of_keeps kd (by decide)).trans (EF.of_lf tl))))
    · exact (by decide : ∀ q ∈ Reg.x1 :: selRegs, q ∈ .x1 :: .x19 :: lclob) r h
    · rw [bm]; exact Outside.refl _ _ _ _

/-! ## The addition -/

theorem addA_ok {s : State} {base : Addr} (hs : Scr s base) (hz : s.gpr .x10 = 0) (hb : Sm s.mem base 0) :
    WP isa (.block addA) s fun t => Put base 8 s t ∧
      F t.mem base (offset 8) = env s.mem base 4 * (env s.mem base 1 - env s.mem base 0) ∧
      fe t.mem base (offset 8) < 2 ^ 255 + 2 ^ 135 := by
  rw [addA, WP.block_append_iff]
  refine WP.mono (diffRegs_ok hs hz 1 0 (by decide) (by decide) hb) fun u ⟨e, k⟩ => ?_
  refine WP.mono (mulInto_ok (hs.of_keeps k (by decide)) ((k.gpr _ (by decide)).trans hz) 8 4 (by decide)) fun t ⟨p, h, l⟩ => ?_
  exact ⟨Put.of_keeps k (fun _ h => h) p, by rw [h, e, k.mem], l⟩

theorem addB_ok {s : State} {base : Addr} (hs : Scr s base) (hz : s.gpr .x10 = 0) (ha : Sm s.mem base 1)
    (hb : Sm s.mem base 0) :
    WP isa (.block addB) s fun t => Put base 9 s t ∧
      F t.mem base (offset 9) = env s.mem base 5 * (env s.mem base 1 + env s.mem base 0) ∧
      fe t.mem base (offset 9) < 2 ^ 255 + 2 ^ 135 := by
  rw [addB, WP.block_append_iff]
  refine WP.mono (sumRegs_ok hs hz 1 0 (by decide) (by decide) ha hb) fun u ⟨e, k⟩ => ?_
  refine WP.mono (mulInto_ok (hs.of_keeps k (by decide)) ((k.gpr _ (by decide)).trans hz) 9 5 (by decide)) fun t ⟨p, h, l⟩ => ?_
  exact ⟨Put.of_keeps k (fun _ h => h) p, by rw [h, e, k.mem], l⟩

theorem sumIn_ok (s : State) (hz : s.gpr .x10 = 0)
    (hb : v4 s .x4 .x5 .x6 .x7 + v4 s .x21 .x22 .x23 .x24 < 2 ^ 256 + 2 ^ 191) :
    WP isa (.block (sum3 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3)) s fun t =>
      toFe (v4 t .x4 .x5 .x6 .x7) = toFe (v4 s .x4 .x5 .x6 .x7) + toFe (v4 s .x21 .x22 .x23 .x24) ∧
      Keeps [.x4, .x5, .x6, .x7, .x2, .x3] s t := by
  sum_run hz
  sum_done (sum3_value _ _ _ _ _ _ _ _ hb)

theorem sumIn4_ok (s : State) (hz : s.gpr .x10 = 0)
    (hb : v4 s .x4 .x5 .x6 .x7 + v4 s .x21 .x22 .x23 .x24 < 2 * 2 ^ 256 - 38) :
    WP isa (.block (sum4 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3)) s fun t =>
      toFe (v4 t .x4 .x5 .x6 .x7) = toFe (v4 s .x4 .x5 .x6 .x7) + toFe (v4 s .x21 .x22 .x23 .x24) ∧
      Keeps [.x4, .x5, .x6, .x7, .x2, .x3] s t := by
  sum_run hz
  sum_done (sum4_value _ _ _ _ _ _ _ _ hb)

theorem sumTwice_ok (s : State) (hz : s.gpr .x10 = 0)
    (hb : v4 s .x4 .x5 .x6 .x7 + v4 s .x4 .x5 .x6 .x7 < 2 ^ 256 + 2 ^ 191) :
    WP isa (.block (sum3 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x2 .x3)) s fun t =>
      toFe (v4 t .x4 .x5 .x6 .x7) = toFe (v4 s .x4 .x5 .x6 .x7) + toFe (v4 s .x4 .x5 .x6 .x7) ∧
      Keeps [.x4, .x5, .x6, .x7, .x2, .x3] s t := by
  sum_run hz
  sum_done (sum3_value _ _ _ _ _ _ _ _ hb)

/-- Four registers a block keeps. -/
theorem v4_keeps {rs : List Reg} {s t : State} (k : Keeps rs s t) {a b c d : Reg} (h : ∀ r ∈ [a, b, c, d], r ∉ rs) :
    v4 t a b c d = v4 s a b c d := by
  rw [v4, k.gpr a (h a (by simp)), k.gpr b (h b (by simp)), k.gpr c (h c (by simp)), k.gpr d (h d (by simp))]

theorem addEH_ok {s : State} {base : Addr} (hs : Scr s base) (hz : s.gpr .x10 = 0) (ha : Sm s.mem base 9)
    (hb : Sm s.mem base 8) :
    WP isa (.block addEH) s fun t => env t.mem base 7 = env s.mem base 9 - env s.mem base 8 ∧
      env t.mem base 11 = env s.mem base 9 + env s.mem base 8 ∧
      (∀ i : Slot, i ≠ 7 → i ≠ 11 → env t.mem base i = env s.mem base i ∧ fe t.mem base (offset i) = fe s.mem base (offset i)) ∧
      LF base s t := by
  rw [show addEH = (loadPairs (offset 9) .x4 .x5 .x6 .x7 ++ loadPairs (offset 8) .x21 .x22 .x23 .x24) ++
    (diff4 .x12 .x13 .x14 .x15 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3 ++
    (storePairs (offset 7) .x12 .x13 .x14 .x15 ++
    (sum3 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3 ++
    storePairs (offset 11) .x4 .x5 .x6 .x7))) by simp only [addEH, List.append_assoc], WP.block_append_iff]
  refine WP.mono (two_ok hs 9 8 (by decide) (by decide)) fun a ⟨a9, a8, ka⟩ => ?_
  obtain hsa := hs.of_keeps ka (by decide)
  obtain za := (ka.gpr .x10 (by decide)).trans hz
  rw [WP.block_append_iff]
  refine WP.mono (diffReg_ok a za (by rw [a8]; omega_using [hb])) fun b ⟨eb, kb⟩ => ?_
  obtain hsb := hsa.of_keeps kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (putPairs_ok hsb 7 (by decide) _ _ _ _) fun c ⟨pc, gc, fc⟩ => ?_
  obtain c4 : v4 c .x4 .x5 .x6 .x7 = fe s.mem base (offset 9) := by
    rw [← a9, v4, gc]; exact v4_keeps kb (by decide)
  obtain c21 : v4 c .x21 .x22 .x23 .x24 = fe s.mem base (offset 8) := by
    rw [← a8, v4, gc]; exact v4_keeps kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sumIn_ok c (pc.zero ((kb.gpr _ (by decide)).trans za)) (by rw [c4, c21]; omega_using [ha, hb]))
    fun d ⟨ed, kd⟩ => ?_
  refine WP.mono (putPairs_ok ((pc.scr hsb).of_keeps kd (by decide)) 11 (by decide) _ _ _ _) fun t ⟨pt, _, ft⟩ => ?_
  rw [a9, a8] at eb
  rw [c4, c21] at ed
  refine ⟨?_, ?_, fun i h7 h11 => ⟨?_, ?_⟩, ?_⟩
  · rw [env, F, pt.fe (by decide), kd.mem, fc]; exact eb
  · rw [env, F, ft]; exact ed
  · rw [env, env, F, pt.fe h11, kd.mem, pc.fe h7, kb.mem, ka.mem]
  · rw [pt.fe h11, kd.mem, pc.fe h7, kb.mem, ka.mem]
  · exact (LF.of_keeps ka (by decide)).trans ((LF.of_keeps kb (by decide)).trans ((pc.lf (by decide)).trans
      ((LF.of_keeps kd (by decide)).trans (pt.lf (by decide)))))

theorem addFG_ok {s : State} {base : Addr} (hs : Scr s base) (hz : s.gpr .x10 = 0) (ha : Sm s.mem base 2)
    (hb : Sm s.mem base 10) :
    WP isa (.block addFG) s fun t => Put base 13 s t ∧
      F t.mem base (offset 13) = (env s.mem base 2 + env s.mem base 2) + env s.mem base 10 ∧
      toFe (v4 t .x12 .x13 .x14 .x15) = (env s.mem base 2 + env s.mem base 2) - env s.mem base 10 := by
  simp only [addFG, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (getPairs_ok hs 2 (by decide) (by decide)) fun a ⟨a2, ka⟩ => ?_
  obtain hsa := hs.of_keeps ka (by decide)
  obtain za := (ka.gpr .x10 (by decide)).trans hz
  rw [WP.block_append_iff]
  refine WP.mono (sumTwice_ok a za (by rw [a2]; omega_using [ha])) fun b ⟨eb, kb⟩ => ?_
  obtain hsb := hsa.of_keeps kb (by decide)
  obtain zb := (kb.gpr .x10 (by decide)).trans za
  rw [WP.block_append_iff]
  refine WP.mono (getPairs_ok hsb 10 (by decide) (by decide)) fun c ⟨c10, kc⟩ => ?_
  obtain hsc := hsb.of_keeps kc (by decide)
  obtain zc := (kc.gpr .x10 (by decide)).trans zb
  obtain c4 : v4 c .x4 .x5 .x6 .x7 = v4 b .x4 .x5 .x6 .x7 := v4_keeps kc (by decide)
  rw [kb.mem, ka.mem] at c10
  rw [WP.block_append_iff]
  refine WP.mono (diffReg_ok c zc (by rw [c10]; omega_using [hb])) fun d ⟨ed, kd⟩ => ?_
  obtain d4 : v4 d .x4 .x5 .x6 .x7 = v4 b .x4 .x5 .x6 .x7 := (v4_keeps kd (by decide)).trans c4
  obtain d21 : v4 d .x21 .x22 .x23 .x24 = fe s.mem base (offset 10) := (v4_keeps kd (by decide)).trans c10
  obtain lt := val4_lt (b.gpr .x4) (b.gpr .x5) (b.gpr .x6) (b.gpr .x7)
  rw [WP.block_append_iff]
  refine WP.mono (sumIn4_ok d ((kd.gpr _ (by decide)).trans zc) (by
      rw [d4, d21]
      show val4 _ _ _ _ + _ < _
      omega_using [lt, hb])) fun e ⟨ee, ke⟩ => ?_
  refine WP.mono (putPairs_ok ((hsc.of_keeps kd (by decide)).of_keeps ke (by decide)) 13 (by decide) _ _ _ _)
    fun t ⟨pt, gt, ft⟩ => ?_
  obtain kk : Keeps lclob s e := (ka.mono (by decide)).trans ((kb.mono (by decide)).trans ((kc.mono (by decide)).trans
    ((kd.mono (by decide)).trans (ke.mono (by decide)))))
  rw [a2] at eb
  rw [c4, eb, c10] at ed
  rw [d4, eb, d21] at ee
  refine ⟨Put.of_keeps kk (fun _ h => h) pt, ?_, ?_⟩
  · rw [F, ft]; exact ee
  · rw [v4, gt, show val4 _ _ _ _ = v4 e .x12 .x13 .x14 .x15 from rfl, v4_keeps ke (by decide)]; exact ed

/-- What `addEntry` computes, from the point's coordinates and the cached entry's. -/
def mixed (x y z t q₀ q₁ q₂ : Spec.X25519.Fe) : Spec.Ed25519.Point :=
  let a := q₀ * (y - x)
  let b := q₁ * (y + x)
  let c := t * q₂
  let e := b - a
  let h := b + a
  let g := (z + z) + c
  let f := (z + z) - c
  ⟨e * f, g * h, g * f, e * h⟩

theorem mixed_eq (p q : Spec.Ed25519.Point) (hz : q.Z = 1) :
    mixed p.X p.Y p.Z p.T (q.Y - q.X) (q.Y + q.X) (q.T * 2 * Spec.Ed25519.d) = Spec.Ed25519.pointAdd p q := by
  simp only [mixed, Spec.Ed25519.pointAdd, hz]
  -- `-lia`: Lean 4.36's `grind` builds a proof the kernel rejects from `lia`
  -- over `Fin` of a non-literal modulus (lean4#15857, fixed in 4.37).
  congr 1 <;> grind -lia

/-- The accumulator's coordinates are below `2²⁵⁵ + 2¹³⁶`. -/
abbrev AccSm (m : Mem) (base : Addr) : Prop := ∀ i : Slot, i.val < 4 → Sm m base i

theorem addEntry_ok {s : State} {base : Addr} (hs : Scr s base) (hz : s.gpr .x10 = 0) (ha : AccSm s.mem base) :
    WP isa (.block addEntry.flatten) s fun t =>
      point (env t.mem base) 0 1 2 3 = (let e := env s.mem base; mixed (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6)) ∧
      AccSm t.mem base ∧ LF base s t := by
  simp only [addEntry, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [WP.block_append_iff]
  refine WP.mono (addA_ok hs hz (ha 0 (by decide))) fun a ⟨pa, fa, ba⟩ => ?_
  obtain hsa := pa.scr hs
  obtain za := pa.zero hz
  rw [WP.block_append_iff]
  refine WP.mono (addB_ok hsa za (by rw [Sm, pa.fe (by decide)]; exact ha 1 (by decide))
    (by rw [Sm, pa.fe (by decide)]; exact ha 0 (by decide))) fun b ⟨pb, fb, bb⟩ => ?_
  obtain hsb := pb.scr hsa
  obtain zb := pb.zero za
  rw [WP.block_append_iff]
  refine WP.mono (mulSlots_ok hsb zb 10 3 6 (by decide) (by decide)) fun c ⟨pc, fc, bc⟩ => ?_
  obtain hsc := pc.scr hsb
  obtain zc := pc.zero zb
  rw [WP.block_append_iff]
  refine WP.mono (addEH_ok hsc zc (by rw [Sm, pc.fe (by decide)]; omega_using [bb])
    (by rw [Sm, pc.fe (by decide), pb.fe (by decide)]; omega_using [ba])) fun d ⟨d7, d11, dr, dl⟩ => ?_
  obtain hsd := dl.scr hsc
  obtain zd := dl.zero zc
  rw [WP.block_append_iff]
  refine WP.mono (addFG_ok hsd zd (by
      rw [Sm, (dr 2 (by decide) (by decide)).2, pc.fe (by decide), pb.fe (by decide), pa.fe (by decide)]
      exact ha 2 (by decide)) (by rw [Sm, (dr 10 (by decide) (by decide)).2]; omega_using [bc]))
    fun e ⟨pe, fe', ef⟩ => ?_
  obtain hse := pe.scr hsd
  obtain ze := pe.zero zd
  rw [WP.block_append_iff]
  refine WP.mono (mulKeep_ok hse ze 2 13 (by decide)) fun f ⟨pf, ff, bf, kf⟩ => ?_
  obtain hsf := pf.scr hse
  obtain zf := pf.zero ze
  rw [WP.block_append_iff]
  refine WP.mono (mulKeep_ok hsf zf 0 7 (by decide)) fun g ⟨pg, fg, bg, _⟩ => ?_
  obtain hsg := pg.scr hsf
  obtain zg := pg.zero zf
  rw [WP.block_append_iff]
  refine WP.mono (mulSlotsKeep_ok hsg zg 1 13 11 (by decide) (by decide)) fun h ⟨ph, fh, bh, kh⟩ => ?_
  refine WP.mono (mulKeep_ok (ph.scr hsg) (ph.zero zg) 3 7 (by decide)) fun t ⟨pt, ft, bt, _⟩ => ?_
  -- The values.
  obtain ca : ∀ i : Slot, i.val < 7 → env c.mem base i = env s.mem base i := fun i hi => by
    rw [env, env, F, pc.fe (by rintro rfl; revert hi; decide), pb.fe (by rintro rfl; revert hi; decide),
      pa.fe (by rintro rfl; revert hi; decide)]
  obtain c8 : env c.mem base 8 = env s.mem base 4 * (env s.mem base 1 - env s.mem base 0) := by
    rw [← fa, env, F, pc.fe (by decide), pb.fe (by decide)]
  obtain ea : ∀ i : Slot, i.val < 7 → env a.mem base i = env s.mem base i := fun i hi => by
    rw [env, env, F, pa.fe (by rintro rfl; revert hi; decide)]
  obtain eb : ∀ i : Slot, i.val < 7 → env b.mem base i = env s.mem base i := fun i hi => by
    rw [env, env, F, pb.fe (by rintro rfl; revert hi; decide), pa.fe (by rintro rfl; revert hi; decide)]
  obtain c9 : env c.mem base 9 = env s.mem base 5 * (env s.mem base 1 + env s.mem base 0) := by
    rw [← ea 5 (by decide), ← ea 1 (by decide), ← ea 0 (by decide), ← fb, env, F, pc.fe (by decide)]
  obtain c10 : env c.mem base 10 = env s.mem base 3 * env s.mem base 6 := by
    rw [← eb 3 (by decide), ← eb 6 (by decide), ← fc]
    rfl
  rw [c9, c8] at d7 d11
  rw [(dr 2 (by decide) (by decide)).1, (dr 10 (by decide) (by decide)).1, c10, ca 2 (by decide)] at fe' ef
  obtain e7 : env e.mem base 7 = env d.mem base 7 := by rw [env, env, F, pe.fe (by decide)]
  obtain e11 : env e.mem base 11 = env d.mem base 11 := by rw [env, env, F, pe.fe (by decide)]
  obtain e13 : env e.mem base 13 = F e.mem base (offset 13) := rfl
  obtain g13 : env g.mem base 13 = env e.mem base 13 := by rw [env, env, F, pg.fe (by decide), pf.fe (by decide)]
  obtain g11 : env g.mem base 11 = env e.mem base 11 := by rw [env, env, F, pg.fe (by decide), pf.fe (by decide)]
  obtain f7 : env f.mem base 7 = env e.mem base 7 := by rw [env, env, F, pf.fe (by decide)]
  obtain h7 : env h.mem base 7 = env e.mem base 7 := by
    rw [env, env, F, ph.fe (by decide), pg.fe (by decide), pf.fe (by decide)]
  rw [e13, fe', ef] at ff
  rw [f7, e7, d7, kf, ef] at fg
  rw [g13, e13, fe', g11, e11, d11] at fh
  rw [h7, e7, d7, kh, show toFe (fe g.mem base (offset 11)) = env g.mem base 11 from rfl, g11, e11, d11] at ft
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · simp only [point, mixed]
    obtain t0 : env t.mem base 0 = F g.mem base (offset 0) := by rw [env, F, pt.fe (by decide), ph.fe (by decide)]
    obtain t1 : env t.mem base 1 = F h.mem base (offset 1) := by rw [env, F, pt.fe (by decide)]
    obtain t2 : env t.mem base 2 = F f.mem base (offset 2) := by
      rw [env, F, pt.fe (by decide), ph.fe (by decide), pg.fe (by decide)]
    rw [t0, t1, t2, show env t.mem base 3 = F t.mem base (offset 3) from rfl, fg, fh, ff, ft]
  · obtain hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ i : Slot, i.val < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i hi
    rcases hc with rfl | rfl | rfl | rfl
    · rw [Sm, pt.fe (by decide), ph.fe (by decide)]; omega_using [bg]
    · rw [Sm, pt.fe (by decide)]; omega_using [bh]
    · rw [Sm, pt.fe (by decide), ph.fe (by decide), pg.fe (by decide)]; omega_using [bf]
    · rw [Sm]; omega_using [bt]
  · exact (pa.lf (by decide)).trans ((pb.lf (by decide)).trans ((pc.lf (by decide)).trans (dl.trans
      ((pe.lf (by decide)).trans ((pf.lf (by decide)).trans ((pg.lf (by decide)).trans ((ph.lf (by decide)).trans
      (pt.lf (by decide)))))))))

/-! ## A step -/

/-- What the comb keeps: every register but `x1`, `x19` and the field code's, and the working space
but slots 0–21 and the nibbles. -/
abbrev CK (base : Addr) (s t : State) : Prop := PowersKeep base NIB 64 s t

theorem EF.ck {base : Addr} {s t : State} (h : EF base s t) : CK base s t :=
  ⟨fun r h19 h1 hc => h.gpr r fun hm => by
    simp only [List.mem_cons] at hm
    rcases hm with h | h | h
    · exact h1 h
    · exact h19 h
    · exact hc ((by decide : ∀ q ∈ lclob, q ∈ clob) r h), h.rd, h.wr, h.sp,
    TableFrame.workspace (h.mem.mono (by decide) (by decide))⟩

theorem far_of {base : Addr} {s t : State} (h : EF base s t) : ∀ x, 8192 ≤ ofs base x → t.mem x = s.mem x :=
  fun x hx => h.mem x (Or.inr (by omega_using [hx]))

theorem BitAt.of_ef {base : Addr} {s t : State} (h : EF base s t) {S : Nat} (hb : BitAt s.mem base S) :
    BitAt t.mem base S := fun i hi => by
  have hB : BIT = 544 := rfl
  rw [h.mem _ (Or.inr (by rw [ofs_off' base (by omega_using [hB, hi])]; omega_using [hB])), hb i hi]

/-- `vg_ed25519_comb_step`: the entry of the chunk `n` at bit `p` of table `i`, added to the
accumulator. -/
theorem stepFn_ok {s : State} {base T : Addr} (hs : Scr s base) (htb : TblAt s base T) {i p n : Nat} (hi : i < 26)
    (hn : n < 32) (hp : p + 5 ≤ 256) (h19 : s.gpr .x19 = BitVec.ofNat 64 p)
    (h1 : s.gpr .x1 = T + BitVec.ofNat 64 (1536 * i)) (h10 : s.gpr .x10 = 0)
    (hm : ∀ t < 5, s.mem (off base (BIT + p + t)) = BitVec.ofNat 8 (n / 2 ^ t % 2))
    {v : ℤ} (hacc : Rep (point (env s.mem base) 0 1 2 3) (v • baseAff)) (hsm : AccSm s.mem base) :
    WP isa stepFn s fun t => Rep (point (env t.mem base) 0 1 2 3) ((v + ((n : ℤ) - 16) * 1024 ^ i) • baseAff) ∧
      AccSm t.mem base ∧ t.gpr .x1 = T + BitVec.ofNat 64 (1536 * (i + 1)) ∧ t.gpr .x19 = s.gpr .x19 ∧
      EF base s t := by
  rw [stepFn, WP.block_append_iff]
  refine WP.mono (entry_ok hs htb hi hn hp h19 h1 h10 hm) fun a ⟨⟨q, hqz, hrq, a4, a5, a6⟩, ar, a1, a19, ka⟩ => ?_
  refine WP.mono (addEntry_ok (ka.scr hs) (ka.zero h10) fun j hj => by rw [Sm, (ar j hj).2]; exact hsm j hj)
    fun t ⟨tp, ts, lt⟩ => ⟨?_, ts, by rw [lt.gpr _ (by decide), a1], by rw [lt.gpr _ (by decide), a19],
      ka.trans (EF.of_lf lt)⟩
  rw [tp]
  simp only [(ar 0 (by decide)).1, (ar 1 (by decide)).1, (ar 2 (by decide)).1, (ar 3 (by decide)).1, a4, a5, a6]
  obtain e := mixed_eq (point (env s.mem base) 0 1 2 3) q hqz
  simp only [point] at e
  rw [e, add_smul]
  exact pointAdd_rep hacc hrq

theorem stepFn_leaf : CallLink.Leaf [] stepFn := ⟨by lit_decide, by lit_decide⟩

/-- A call of the step. -/
theorem combStepCall_ok {s : State} {base T : Addr} (hs : Scr s base) (htb : TblAt s base T) {i p n : Nat} (hi : i < 26)
    (hn : n < 32) (hp : p + 5 ≤ 256) (h19 : s.gpr .x19 = BitVec.ofNat 64 p)
    (h1 : s.gpr .x1 = T + BitVec.ofNat 64 (1536 * i)) (h10 : s.gpr .x10 = 0)
    (hm : ∀ t < 5, s.mem (off base (BIT + p + t)) = BitVec.ofNat 8 (n / 2 ^ t % 2))
    {v : ℤ} (hacc : Rep (point (env s.mem base) 0 1 2 3) (v • baseAff)) (hsm : AccSm s.mem base) :
    WP isa step s fun t => Rep (point (env t.mem base) 0 1 2 3) ((v + ((n : ℤ) - 16) * 1024 ^ i) • baseAff) ∧
      AccSm t.mem base ∧ t.gpr .x1 = T + BitVec.ofNat 64 (1536 * (i + 1)) ∧ t.gpr .x19 = s.gpr .x19 ∧
      EF base s t := by
  have hg : ∀ r, r ∉ linkRegs → (s.setV .v1 (ofVDwords (s.gpr .x30) (s.gpr .x30))).callEntry.gpr r = s.gpr r :=
    fun r hr => State.callEntry_gpr _ hr
  refine CallLink.viaVec_wp stepFn_leaf (by lit_decide)
    (stepFn_ok (s := (s.setV .v1 (ofVDwords (s.gpr .x30) (s.gpr .x30))).callEntry)
      ⟨by rw [hg _ (by decide)]; exact hs.x0, hs.wr, hs.nowrap⟩ (htb.of_far rfl fun _ _ => rfl) hi hn hp
      (by rw [hg _ (by decide)]; exact h19) (by rw [hg _ (by decide)]; exact h1) (by rw [hg _ (by decide)]; exact h10)
      (fun t ht => hm t ht) (by exact hacc) (by exact hsm)) fun u ⟨up, us, u1, u19, ku⟩ => ⟨up, us, ?_, ?_, ⟨fun r hr => ?_, ku.rd, ku.wr, ku.sp, ku.mem⟩⟩
  · rw [RegUpd.gpr_write_of_ne _ _ _ (by decide), u1]
  · rw [RegUpd.gpr_write_of_ne _ _ _ (by decide), u19, hg _ (by decide)]
  · by_cases h : r = .x30
    · subst h
      rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
    · rw [RegUpd.gpr_write_of_ne _ _ _ h, ku.gpr r hr, hg r (by
        simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun e => hr ?_, fun e => hr ?_, h⟩ <;> subst e <;> decide)]

/-! ## The odd digits -/

/-- The odd digits' loop's invariant, after `c` steps. -/
structure OddInv (s₀ : State) (base T : Addr) (S : Nat) (b : Bool) (c : Nat) (s : State) : Prop where
  scr : Scr s base
  zero : s.gpr .x10 = 0
  x19 : s.gpr .x19 = BitVec.ofNat 64 (10 * c + 5)
  x1 : s.gpr .x1 = T + BitVec.ofNat 64 (1536 * c)
  bits : BitAt s.mem base S
  acc : Rep (point (env s.mem base) 0 1 2 3) (((Comb26.combStartVal b : ℤ) + Comb26.oddSumZ S c) • baseAff)
  small : AccSm s.mem base
  keep : EF base s₀ s

theorem oddNext_ok (s : State) {c : Nat} (hc : c < 25) (h19 : s.gpr .x19 = BitVec.ofNat 64 (10 * c + 5)) :
    WP isa (.block [.addImm .x .x19 .x19 10, .subImm .x .x8 .x19 255]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (10 * (c + 1) + 5) ∧ (t.gpr .x8 != 0) = decide (c + 1 ≠ 25) ∧
      Keeps [.x8, .x19] s t := by
  have e : ∀ c < 25, BitVec.ofNat 64 (10 * c + 5) + BitVec.ofNat 64 10 = BitVec.ofNat 64 (10 * (c + 1) + 5) ∧
      (BitVec.ofNat 64 (10 * (c + 1) + 5) - BitVec.ofNat 64 255 != 0) = decide (c + 1 ≠ 25) := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (10 : Nat) < 4096 from by decide,
    show (255 : Nat) < 4096 from by decide, RegUpd.gpr_write, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq,
    h19, (e c hc).1, (e c hc).2, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

theorem oddStep_ok {s₀ s : State} {base T : Addr} {S : Nat} {b : Bool} (htb : TblAt s₀ base T) {c : Nat} (hc : c < 25)
    (h : OddInv s₀ base T S b c s) :
    WP isa (.seq step (.block [.addImm .x .x19 .x19 10, .subImm .x .x8 .x19 255])) s fun t =>
      isa.eval (.nonzero .x .x8) t = some (decide (c + 1 ≠ 25)) ∧ OddInv s₀ base T S b (c + 1) t := by
  obtain hts : TblAt s base T := htb.of_far (by rw [h.keep.rd, h.keep.wr]) (far_of h.keep)
  refine WP.seq (WP.mono (combStepCall_ok h.scr hts (i := c) (p := 5 * (2 * c + 1)) (n := Comb26.nib S (2 * c + 1))
    (by omega_using [hc]) (Nat.mod_lt _ (by decide)) (by omega_using [hc])
    (by rw [h.x19, show 5 * (2 * c + 1) = 10 * c + 5 by omega_using []]) h.x1 h.zero
    (h.bits.chunk (by omega_using [hc])) h.acc h.small) fun a ⟨ap, as, a1, a19, ka⟩ => ?_)
  refine WP.mono (oddNext_ok a hc (by rw [a19, h.x19])) fun t ⟨t19, t8, kt⟩ => ?_
  obtain kk : EF base s t := ka.trans (EF.of_keeps kt (by decide))
  refine ⟨by show some (t.read .x .x8 != 0) = _; rw [read_x, t8], kk.scr h.scr, kk.zero h.zero, t19,
    by rw [kt.gpr _ (by decide), a1], h.bits.of_ef kk, ?_, by rw [kt.mem]; exact as, h.keep.trans kk⟩
  rw [kt.mem]
  obtain e : (Comb26.combStartVal b : ℤ) + Comb26.oddSumZ S c + ((Comb26.nib S (2 * c + 1) : ℤ) - 16) * 1024 ^ c =
      (Comb26.combStartVal b : ℤ) + Comb26.oddSumZ S (c + 1) := by
    simp only [Comb26.oddSumZ, Comb26.sdig]; ring
  rw [← e]; exact ap

theorem oddSteps_ok {s : State} {base T : Addr} {S : Nat} {b : Bool} (htb : TblAt s base T)
    (h : OddInv s base T S b 0 s) : WP isa oddSteps s (OddInv s base T S b 25) := by
  apply WP.loop (fun n t => OddInv s base T S b (25 - n) t ∧ 0 < n ∧ n ≤ 25) (n := 25)
  · intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
    refine WP.mono (oddStep_ok htb (by omega_using []) ht) fun u ⟨ue, hu⟩ => ?_
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨by rw [ue]; rfl, hu⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 25 - (k + 1) + 1 ≠ 25 by omega_using [hk], ne_eq,
        not_false_eq_true, decide_true], k, by omega_using [], ?_, by omega_using [hk], by omega_using [hn]⟩
      rw [show 25 - k = 25 - (k + 1) + 1 by omega_using [hn]]; exact hu
  · exact ⟨h, by decide, by decide⟩

/-! ## The doublings -/

private theorem dbl_outs : ∀ op ∈ dblOps true, op.out.val ≤ 14 := by decide

private theorem dbl_small : ∀ i : Slot, i.val < 4 → smallAfterOps (dblOps true) (fun _ => false) i = true := by
  decide

/-- What the doublings keep: every register but `x19` and the field code's, and the working space but
slots 0–14. -/
structure DK (base : Addr) (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x19 → r ∉ clob → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  mem : Outside base 64 480 s.mem t.mem

theorem DK.trans {base : Addr} {s t u : State} (h : DK base s t) (k : DK base t u) : DK base s u :=
  ⟨fun r h19 hc => (k.gpr r h19 hc).trans (h.gpr r h19 hc), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp,
    h.mem.trans k.mem⟩

open Edwards in
/-- A doubling, with `T`. -/
theorem combDbl_ok {s : State} {base : Addr} (hs : Scr s base) {a : EPoint dZ}
    (ha : Rep (point (env s.mem base) 0 1 2 3) a) :
    WP isa (.block (fieldCode (dblOps true))) s fun u => Rep (point (env u.mem base) 0 1 2 3) (a + a) ∧
      AccSm u.mem base ∧ DK base s u ∧ u.gpr .x19 = s.gpr .x19 := by
  refine WP.mono (fieldCodeFrom_ok (dblOps true) hs (C := fun _ => false) nofun (Small.none s.mem base))
    fun u ⟨ku, eu, su, mu⟩ => ⟨?_, fun i hi => su i (dbl_small i hi),
      ⟨fun r _ hc => ku.gpr r hc, ku.rd, ku.wr, ku.sp, fun x hx => ?_⟩, ku.gpr _ (by decide)⟩
  · rw [eu, show point (evalOps (dblOps true) (env s.mem base)) 0 1 2 3 = dblPoint (point (env s.mem base) 0 1 2 3)
      from rfl]
    exact dblPoint_rep ha.proj
  · rcases hx with hx | hx
    · exact ku.mem x (Or.inl hx)
    · exact mu x fun op hop => Or.inr (by have := dbl_outs op hop; simp only [offset]; omega_using [hx, this])

theorem dblCount_ok (s : State) (n : Nat) (hn : n < 5) (hc : s.gpr .x19 = BitVec.ofNat 64 (n + 1)) :
    WP isa (.block [.subImm .x .x19 .x19 1]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 n ∧ (t.gpr .x19 != 0) = decide (n ≠ 0) ∧ Keeps [.x19] s t := by
  have e : ∀ n < 5, BitVec.ofNat 64 (n + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 n ∧
      (BitVec.ofNat 64 n != 0) = decide (n ≠ 0) := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (1 : Nat) < 4096 from by decide,
    RegUpd.gpr_write_self, BitVec.setWidth_eq, ite_true, hc, (e n hn).1, (e n hn).2, Option.some.injEq,
    exists_eq_left']
  refine ⟨trivial, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr)

/-- Five doublings. -/
theorem doublings_ok {s : State} {base : Addr} (hs : Scr s base) {v : ℤ}
    (ha : Rep (point (env s.mem base) 0 1 2 3) (v • baseAff)) :
    WP isa doublings s fun t => Rep (point (env t.mem base) 0 1 2 3) ((32 * v) • baseAff) ∧ AccSm t.mem base ∧
      DK base s t := by
  rw [doublings]
  obtain h5 : WP isa (.block [.movz .w .x19 5 0]) s fun t => t.gpr .x19 = BitVec.ofNat 64 5 ∧ Keeps [.x19] s t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.w.bits from by decide,
      ite_true, Option.some.injEq, exists_eq_left', RegUpd.gpr_write_self]
    refine ⟨by decide, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
    exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hq)
  refine WP.seq (WP.mono h5 fun s₁ ⟨c1, k1⟩ => ?_)
  have k1d : DK base s s₁ := ⟨fun r hr _ => k1.gpr r (by simpa using hr), k1.rd, k1.wr, k1.sp,
    by rw [k1.mem]; exact Outside.refl _ _ _ _⟩
  apply WP.loop (fun (n : Nat) (t : State) => 0 < n ∧ n ≤ 5 ∧ t.gpr .x19 = BitVec.ofNat 64 n ∧
    Rep (point (env t.mem base) 0 1 2 3) ((2 ^ (5 - n) : Nat) • (v • baseAff)) ∧ DK base s t) (n := 5)
  · intro n t ⟨hn0, hn5, tc, tv, tk⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega_using [hn0] : n ≠ 0)
    have ht : Scr t base := ⟨(tk.gpr _ (by decide) (by decide)).trans hs.x0, tk.wr ▸ hs.wr, hs.nowrap⟩
    rw [WP.block_append_iff]
    refine WP.mono (combDbl_ok ht tv) fun u ⟨uv, us, ku, u19⟩ => ?_
    refine WP.mono (dblCount_ok u k (by omega_using [hn5]) (u19.trans tc))
      fun w ⟨wc, w0, kw⟩ => ?_
    have wk : DK base s w := tk.trans (ku.trans ⟨fun r hr _ => kw.gpr r (by simpa using hr), kw.rd, kw.wr, kw.sp,
      by rw [kw.mem]; exact Outside.refl _ _ _ _⟩)
    have wv : Rep (point (env w.mem base) 0 1 2 3) ((2 ^ (5 - k) : Nat) • (v • baseAff)) := by
      rw [kw.mem, show 5 - k = (5 - (k + 1)) + 1 by omega_using [hn5], pow_succ, mul_nsmul, two_nsmul]
      exact uv
    by_cases hk0 : k = 0
    · subst hk0
      refine Or.inl ⟨by simp only [eval, read_x, w0, show decide ((0 : Nat) ≠ 0) = false from rfl], ?_,
        by rw [kw.mem]; exact us, wk⟩
      rw [show (32 * v) • baseAff = (2 ^ (5 - 0) : Nat) • (v • baseAff) by
        rw [← natCast_zsmul, smul_smul]; norm_num]
      exact wv
    · exact Or.inr ⟨by simp only [eval, read_x, w0, decide_eq_true hk0], k, by omega_using [],
        by omega_using [hk0], by omega_using [hn5], wc, wv, wk⟩
  · refine ⟨by decide, by decide, c1, ?_, k1d⟩
    rw [show (2 ^ (5 - 5) : Nat) = 1 from rfl, one_nsmul, k1.mem]; exact ha

/-! ## The even digits -/

/-- The even digits' loop's invariant, after `c` steps, from `w`, `32` times the odd digits' sum
with the start. -/
structure EvenInv (s₀ : State) (base T : Addr) (S : Nat) (w : ℤ) (c : Nat) (s : State) : Prop where
  scr : Scr s base
  zero : s.gpr .x10 = 0
  x19 : s.gpr .x19 = BitVec.ofNat 64 (10 * c)
  x1 : s.gpr .x1 = T + BitVec.ofNat 64 (1536 * c)
  bits : BitAt s.mem base S
  acc : Rep (point (env s.mem base) 0 1 2 3) ((w + Comb26.evenSumZ S c) • baseAff)
  small : AccSm s.mem base
  keep : EF base s₀ s

theorem evenNext_ok (s : State) {c : Nat} (hc : c < 26) (h19 : s.gpr .x19 = BitVec.ofNat 64 (10 * c)) :
    WP isa (.block [.addImm .x .x19 .x19 10, .subImm .x .x8 .x19 260]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (10 * (c + 1)) ∧ (t.gpr .x8 != 0) = decide (c + 1 ≠ 26) ∧
      Keeps [.x8, .x19] s t := by
  have e : ∀ c < 26, BitVec.ofNat 64 (10 * c) + BitVec.ofNat 64 10 = BitVec.ofNat 64 (10 * (c + 1)) ∧
      (BitVec.ofNat 64 (10 * (c + 1)) - BitVec.ofNat 64 260 != 0) = decide (c + 1 ≠ 26) := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (10 : Nat) < 4096 from by decide,
    show (260 : Nat) < 4096 from by decide, RegUpd.gpr_write, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq,
    h19, (e c hc).1, (e c hc).2, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

theorem evenStep_ok {s₀ s : State} {base T : Addr} {S : Nat} {w : ℤ} (htb : TblAt s₀ base T) {c : Nat} (hc : c < 26)
    (h : EvenInv s₀ base T S w c s) :
    WP isa (.seq step (.block [.addImm .x .x19 .x19 10, .subImm .x .x8 .x19 260])) s fun t =>
      isa.eval (.nonzero .x .x8) t = some (decide (c + 1 ≠ 26)) ∧ EvenInv s₀ base T S w (c + 1) t := by
  obtain hts : TblAt s base T := htb.of_far (by rw [h.keep.rd, h.keep.wr]) (far_of h.keep)
  refine WP.seq (WP.mono (combStepCall_ok h.scr hts (i := c) (p := 5 * (2 * c)) (n := Comb26.nib S (2 * c))
    (by omega_using [hc]) (Nat.mod_lt _ (by decide)) (by omega_using [hc])
    (by rw [h.x19, show 5 * (2 * c) = 10 * c by omega_using []]) h.x1 h.zero
    (h.bits.chunk (by omega_using [hc])) h.acc h.small) fun a ⟨ap, as, a1, a19, ka⟩ => ?_)
  refine WP.mono (evenNext_ok a hc (by rw [a19, h.x19])) fun t ⟨t19, t8, kt⟩ => ?_
  obtain kk : EF base s t := ka.trans (EF.of_keeps kt (by decide))
  refine ⟨by show some (t.read .x .x8 != 0) = _; rw [read_x, t8], kk.scr h.scr, kk.zero h.zero, t19,
    by rw [kt.gpr _ (by decide), a1], h.bits.of_ef kk, ?_, by rw [kt.mem]; exact as, h.keep.trans kk⟩
  rw [kt.mem]
  obtain e : w + Comb26.evenSumZ S c + ((Comb26.nib S (2 * c) : ℤ) - 16) * 1024 ^ c = w + Comb26.evenSumZ S (c + 1) := by
    simp only [Comb26.evenSumZ, Comb26.sdig]; ring
  rw [← e]; exact ap

theorem evenSteps_ok {s : State} {base T : Addr} {S : Nat} {w : ℤ} (htb : TblAt s base T)
    (h : EvenInv s base T S w 0 s) : WP isa evenSteps s (EvenInv s base T S w 26) := by
  apply WP.loop (fun n t => EvenInv s base T S w (26 - n) t ∧ 0 < n ∧ n ≤ 26) (n := 26)
  · intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
    refine WP.mono (evenStep_ok htb (by omega_using []) ht) fun u ⟨ue, hu⟩ => ?_
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨by rw [ue]; rfl, hu⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 26 - (k + 1) + 1 ≠ 26 by omega_using [hk], ne_eq,
        not_false_eq_true, decide_true], k, by omega_using [], ?_, by omega_using [hk], by omega_using [hn]⟩
      rw [show 26 - k = 26 - (k + 1) + 1 by omega_using [hn]]; exact hu
  · exact ⟨h, by decide, by decide⟩

/-! ## The start -/

private theorem bit_x2 : ∀ b : Bool, decide ((BitVec.ofNat 64 (if b then 1 else 0) &&& BitVec.ofNat 64 (if b then 1 else 0) : Word) = 0) = !b := by
  decide

theorem pick_ok (s : State) (b : Bool) (h2 : s.gpr .x2 = BitVec.ofNat 64 (if b then 1 else 0)) :
    WP isa (.block [.tst .x .x2 .x2, .cselc .x .x4 .x12 .x4 .ne, .cselc .x .x5 .x13 .x5 .ne, .cselc .x .x6 .x14 .x6 .ne,
      .cselc .x .x7 .x15 .x7 .ne]) s fun t =>
      v4 t .x4 .x5 .x6 .x7 = (if b = true then v4 s .x12 .x13 .x14 .x15 else v4 s .x4 .x5 .x6 .x7) ∧
        Keeps [.x4, .x5, .x6, .x7] s t := by
  apply WP.of_runBlock
  simp only [v4, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, CondCode.holds, RegUpd.zf_write, h2, bit_x2,
    Bool.not_not, ↓RegUpd.gpr_write, BitVec.setWidth_eq, ↓reduceIte, reduceCtorEq, Option.some.injEq, exists_eq_left',
    ite_val4]
  refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- Slot `i < 4` from slot `i + 4` if `b`. -/
theorem startPick_ok {s : State} {base : Addr} (hs : Scr s base) (b : Bool)
    (h2 : s.gpr .x2 = BitVec.ofNat 64 (if b then 1 else 0)) (i : Slot) (hi : i.val < 4) :
    WP isa (.block (startPick i)) s fun t => Put base i s t ∧ t.gpr .x2 = s.gpr .x2 ∧
      fe t.mem base (offset i) = (if b = true then fe s.mem base (offset (i + 4)) else fe s.mem base (offset i)) := by
  have hi4 : (i + 4).val < 14 := by
    rcases (by decide : ∀ i : Slot, i.val < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i hi with rfl | rfl | rfl | rfl <;>
      decide
  simp only [startPick, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (getPairs_ok hs i (by omega_using [hi]) (a := .x4) (b := .x5) (c := .x6) (d := .x7) (by decide))
    fun a ⟨av, ka⟩ => ?_
  obtain hsa : Scr a base := hs.of_keeps ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (getPairs_ok hsa (i + 4) hi4 (a := .x12) (b := .x13) (c := .x14) (d := .x15) (by decide))
    fun c ⟨cv, kc⟩ => ?_
  obtain hsc : Scr c base := hsa.of_keeps kc (by decide)
  obtain c2 : c.gpr .x2 = s.gpr .x2 := by rw [kc.gpr _ (by decide), ka.gpr _ (by decide)]
  rw [WP.block_append_iff]
  refine WP.mono (pick_ok c b (c2.trans h2)) fun d ⟨dv, kd⟩ => ?_
  refine WP.mono (putPairs_ok (hsc.of_keeps kd (by decide)) i (by omega_using [hi]) _ _ _ _) fun t ⟨pt, gt, ft⟩ =>
    ⟨Put.of_keeps ka (by decide) (Put.of_keeps kc (by decide) (Put.of_keeps kd (by decide) pt)),
      by rw [gt, kd.gpr _ (by decide), c2], ?_⟩
  obtain e4 : v4 c .x4 .x5 .x6 .x7 = v4 a .x4 .x5 .x6 .x7 := by
    simp only [v4, kc.gpr .x4 (by decide), kc.gpr .x5 (by decide), kc.gpr .x6 (by decide), kc.gpr .x7 (by decide)]
  rw [ft, dv, cv, e4, av, ka.mem]

/-- Bit 255 of `S`, from its nibble 63. -/
theorem topBitLoad_ok {s : State} {base : Addr} (hs : Scr s base) {S : Nat} (hS : S < 2 ^ 256)
    (hb : s.mem (off base (NIB + 63)) = BitVec.ofNat 8 (nib S 63)) :
    WP isa (.block topBitLoad) s fun t =>
      t.gpr .x2 = BitVec.ofNat 64 (if Comb26.topBit S then 1 else 0) ∧ Keeps [.x2] s t := by
  have hN : NIB = 768 := rfl
  have hr : InRegions (s.rd ++ s.wr) (off base (NIB + 63)) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base _ (by show _ ≤ 8192; omega_using [hN])
      (by omega_using [hN])⟩
  have hbit : nib S 63 / 8 = if Comb26.topBit S then 1 else 0 := by
    obtain e : nib S 63 / 8 = S / 2 ^ 255 := by
      rw [nib, show (16 : Nat) ^ 63 = 2 ^ 252 from by norm_num]
      have : S / 2 ^ 252 < 16 := by omega_arith
      rw [Nat.mod_eq_of_lt this, Nat.div_div_eq_div_mul]; norm_num
    rw [e, Comb26.topBit]
    have : S / 2 ^ 255 < 2 := by omega_arith
    by_cases h : S / 2 ^ 255 % 2 = 1
    · rw [decide_eq_true h, ite_eq_left rfl]; omega_arith
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]; omega_arith
  have hsh : (BitVec.ofNat 8 (nib S 63)).setWidth 64 >>> 3 = BitVec.ofNat 64 (nib S 63 / 8) :=
    (by decide : ∀ n < 16, (BitVec.ofNat 8 n).setWidth 64 >>> 3 = BitVec.ofNat 64 (n / 8)) _ (nib_lt S 63)
  have hb1 : ∀ (m : Mem) (a : Addr), ((m.read a 1).setWidth 32).setWidth 64 = (m a).setWidth 64 :=
    VG.Proof.X25519.AArch64.read1_toNat
  apply WP.of_runBlock
  simp only [topBitLoad, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, addr, State.load,
    RegUpd.gpr_write, Nat.mod_one,
    show NIB + 63 < 4096 * 1 from by decide, show (3 : Nat) < Size.x.bits from by decide, and_self,
    BitVec.setWidth_eq, ite_true, hs.x0, hr, hb1, hb, hsh, hbit,
    Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- The four picks: slots 0–3 from slots 4–7 if `b`. -/
theorem startPicks_ok {s : State} {base : Addr} (hs : Scr s base) (b : Bool)
    (h2 : s.gpr .x2 = BitVec.ofNat 64 (if b then 1 else 0)) :
    WP isa (.block (startPick 0 ++ (startPick 1 ++ (startPick 2 ++ startPick 3)))) s fun t =>
      (∀ j : Slot, j.val < 4 →
        fe t.mem base (offset j) = if b = true then fe s.mem base (offset (j + 4)) else fe s.mem base (offset j)) ∧
      LF base s t := by
  rw [WP.block_append_iff]
  refine WP.mono (startPick_ok hs b h2 0 (by decide)) fun e0 ⟨p0, g0, f0⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (startPick_ok (p0.scr hs) b (g0.trans h2) 1 (by decide)) fun e1 ⟨p1, g1, f1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (startPick_ok (p1.scr (p0.scr hs)) b (g1.trans (g0.trans h2)) 2 (by decide))
    fun e2 ⟨p2, g2, f2⟩ => ?_
  refine WP.mono (startPick_ok (p2.scr (p1.scr (p0.scr hs))) b (g2.trans (g1.trans (g0.trans h2))) 3 (by decide))
    fun t ⟨p3, _, f3⟩ => ⟨fun j hj => ?_, (p0.lf (by decide)).trans ((p1.lf (by decide)).trans
      ((p2.lf (by decide)).trans (p3.lf (by decide))))⟩
  rcases (by decide : ∀ i : Slot, i.val < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j hj with rfl | rfl | rfl | rfl
  · rw [p3.fe (by decide), p2.fe (by decide), p1.fe (by decide), f0]
  · rw [p3.fe (by decide), p2.fe (by decide), f1, p0.fe (by decide), p0.fe (by decide)]
  · rw [p3.fe (by decide), f2, p1.fe (by decide), p1.fe (by decide), p0.fe (by decide), p0.fe (by decide)]
  · rw [f3, p2.fe (by decide), p2.fe (by decide), p1.fe (by decide), p1.fe (by decide), p0.fe (by decide),
      p0.fe (by decide)]

/-- The constants of both starts. -/
abbrev startOps : List FieldOp :=
  constPointOps (Comb26.combStart false) ++ [.const 4 (Comb26.combStart true).X, .const 5 (Comb26.combStart true).Y,
    .const 6 (Comb26.combStart true).Z, .const 7 (Comb26.combStart true).T]

private theorem small_start : ∀ i : Slot, i.val < 8 → smallAfterOps startOps (fun _ => false) i = true := by decide

private theorem start_coords (e : Env) :
    (evalOps startOps e 0, evalOps startOps e 1, evalOps startOps e 2, evalOps startOps e 3) =
      ((Comb26.combStart false).X, (Comb26.combStart false).Y, (Comb26.combStart false).Z,
        (Comb26.combStart false).T) ∧
    (evalOps startOps e 4, evalOps startOps e 5, evalOps startOps e 6, evalOps startOps e 7) =
      ((Comb26.combStart true).X, (Comb26.combStart true).Y, (Comb26.combStart true).Z,
        (Comb26.combStart true).T) := ⟨rfl, rfl⟩

/-- The start's coordinates from the picks. -/
theorem start_point {mc mt : Mem} {base : Addr} {e : Env} (b : Bool) (hc : env mc base = evalOps startOps e)
    (hfin : ∀ j : Slot, j.val < 4 →
      fe mt base (offset j) = if b = true then fe mc base (offset (j + 4)) else fe mc base (offset j)) :
    point (env mt base) 0 1 2 3 = Comb26.combStart b := by
  obtain ev : ∀ j : Slot, toFe (fe mc base (offset j)) = evalOps startOps e j := fun j => by
    rw [← hc]; rfl
  obtain ⟨h0, h1⟩ := start_coords e
  simp only [Prod.mk.injEq] at h0 h1
  obtain e0 : ∀ j : Slot, j.val < 4 → env mt base j = if b = true then evalOps startOps e (j + 4) else evalOps startOps e j :=
    fun j hj => by
      show toFe (fe mt base (offset j)) = _
      rw [hfin j hj]
      cases b
      · exact ev j
      · exact ev (j + 4)
  rw [point, e0 0 (by decide), e0 1 (by decide), e0 2 (by decide), e0 3 (by decide)]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
  · simp only [↓reduceIte, show (0 : Slot) + 4 = 4 from rfl, show (1 : Slot) + 4 = 5 from rfl,
      show (2 : Slot) + 4 = 6 from rfl, show (3 : Slot) + 4 = 7 from rfl, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]

/-- The start for bit 255 into slots 0–3. -/
theorem startSel_ok {s : State} {base : Addr} (hs : Scr s base) {S : Nat} (hS : S < 2 ^ 256)
    (hb : NibAt s.mem base 64 S) :
    WP isa (.block startSel) s fun t =>
      Rep (point (env t.mem base) 0 1 2 3) ((Comb26.combStartVal (Comb26.topBit S) : ℤ) • baseAff) ∧
      AccSm t.mem base ∧ Keep base s t := by
  have hN : NIB = 768 := rfl
  simp only [startSel, constPoint, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (fieldCode_okS _ hs (Small.none s.mem base)) fun a ⟨ka, ea, sa⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (fieldCode_okS _ (ka.scr hs) sa) fun c ⟨kc, ec, sc⟩ => ?_
  obtain hc : env c.mem base = evalOps startOps (env s.mem base) := by
    rw [ec, ea, startOps, evalOps, evalOps, evalOps, List.foldl_append]
  obtain hsc : Small c.mem base (smallAfterOps startOps fun _ => false) := by
    rw [startOps, smallAfterOps, List.foldl_append]; exact sc
  rw [WP.block_append_iff]
  refine WP.mono (topBitLoad_ok (kc.scr (ka.scr hs)) hS (by
    rw [kc.mem _ (Or.inr (by rw [ofs_off' base (by omega_using [hN])]; omega_using [hN])),
      ka.mem _ (Or.inr (by rw [ofs_off' base (by omega_using [hN])]; omega_using [hN]))]
    exact hb 63 (by decide))) fun d ⟨d2, kd⟩ => ?_
  refine WP.mono (startPicks_ok ((kc.scr (ka.scr hs)).of_keeps kd (by decide)) (Comb26.topBit S) d2)
    fun t ⟨tf, lt⟩ => ⟨?_, fun j hj => ?_, ka.trans (kc.trans ⟨fun r hr => ?_, lt.rd.trans kd.rd, lt.wr.trans kd.wr,
      lt.sp.trans kd.sp, by rw [← kd.mem]; exact lt.mem.mono (by decide) (by decide)⟩)⟩
  · rw [start_point (Comb26.topBit S) (by rw [kd.mem]; exact hc) tf, natCast_zsmul]
    exact Comb26.combStart_ok _
  · rw [Sm, tf j hj, kd.mem]
    split
    · exact hsc _ (small_start _ (by
        rcases (by decide : ∀ i : Slot, i.val < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j hj with rfl | rfl | rfl | rfl <;>
          decide))
    · exact hsc _ (small_start _ (by omega_using [hj]))
  · rw [lt.gpr r fun h => hr ((by decide : ∀ q ∈ lclob, q ∈ clob) r h), kd.gpr r fun h => hr (by
      simp only [List.mem_singleton] at h; subst h; decide)]

/-- The zero, the tables' address and the first digit's bit. -/
theorem combRegs_ok (s : State) {b : Nat} (hb : b < 16) :
    WP isa (.block (combRegs b)) s fun t =>
      t.gpr .x10 = 0 ∧ t.gpr .x1 = s.syms combSym ∧ t.gpr .x19 = BitVec.ofNat 64 b ∧ Keeps [.x10, .x1, .x19] s t := by
  apply WP.of_runBlock
  simp only [combRegs, runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.w.bits from by decide,
    RegUpd.gpr_write, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq, Option.some.injEq, exists_eq_left']
  refine ⟨by decide, rfl, (by decide : ∀ b < 16, BitVec.setWidth 64 (BitVec.setWidth Size.w.bits (BitVec.ofNat 16 b) <<< (16 * 0)) =
    BitVec.ofNat 64 b) b hb, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-! ## The function -/

/-- `[s]B` into slots 0–3, from the scalar's nibbles. -/
theorem combFn_ok {s : State} {base T : Addr} (hs : Scr s base) (htb : TblAt s base T) (hT : s.syms combSym = T)
    {S : Nat} (hS : S < 2 ^ 256) (hb : NibAt s.mem base 64 S) :
    WP isa combFn s fun t => Rep (point (env t.mem base) 0 1 2 3) (S • baseAff) ∧ CK base s t := by
  have hN : NIB = 768 := rfl
  have hB : BIT = 544 := rfl
  rw [combFn]
  refine WP.seq (WP.mono_syms (startSel_ok hs hS hb) fun a ⟨ar, as, ka⟩ sya => ?_)
  obtain hsa : Scr a base := ka.scr hs
  refine WP.seq (WP.mono_syms (combBits_ok (S := S) hsa fun i hi => by
    rw [ka.mem _ (Or.inr (by rw [ofs_off' base (by omega_using [hN, hi])]; omega_using [hN]))]; exact hb i hi)
    fun c ⟨cb, co, cg, crd, cwr, csp⟩ syc => ?_)
  obtain hsc : Scr c base := ⟨(cg _ (by decide)).trans hsa.x0, cwr ▸ hsa.wr, hsa.nowrap⟩
  obtain e03 : ∀ j : Slot, j.val < 4 → fe c.mem base (offset j) = fe a.mem base (offset j) := fun j hj =>
    co.fe (Or.inl (by simp only [offset]; omega_using [hj, hB])) (by simp only [offset]; omega_using [hj])
  refine WP.seq (WP.mono_syms (combRegs_ok c (b := 5) (by decide)) fun d ⟨d10, d1, d19, kd⟩ syd => ?_)
  obtain hsd : Scr d base := hsc.of_keeps kd (by decide)
  obtain hT' : d.syms combSym = T := by rw [syd, syc, sya, hT]
  obtain htd : TblAt d base T := htb.of_far (by rw [kd.rd, kd.wr, crd, cwr, ka.rd, ka.wr]) fun x hx => by
    rw [kd.mem, co x (Or.inr (by omega_using [hx, hB])), ka.mem x (Or.inr (by omega_using [hx]))]
  obtain ed : point (env d.mem base) 0 1 2 3 = point (env a.mem base) 0 1 2 3 := by
    simp only [point, env, F, kd.mem, e03 0 (by decide), e03 1 (by decide), e03 2 (by decide), e03 3 (by decide)]
  refine WP.seq (WP.mono_syms (oddSteps_ok (b := Comb26.topBit S) htd ⟨hsd, d10, by rw [d19], by
      rw [d1, syc, sya, hT, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero], by rw [kd.mem]; exact cb,
      by rw [ed, Comb26.oddSumZ, add_zero]; exact ar, fun j hj => by rw [Sm, kd.mem, e03 j hj]; exact as j hj,
      EF.of_keeps (rs := []) ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩ nofun⟩) fun f hf syf => ?_)
  refine WP.seq (WP.mono_syms (doublings_ok hf.scr hf.acc) fun g ⟨gr, gs, kg⟩ syg => ?_)
  obtain hsg : Scr g base := ⟨(kg.gpr _ (by decide) (by decide)).trans hf.scr.x0, kg.wr ▸ hf.scr.wr, hs.nowrap⟩
  refine WP.seq (WP.mono_syms (combRegs_ok g (b := 0) (by decide)) fun h ⟨h10, h1, h19, kh⟩ syh => ?_)
  obtain hsh : Scr h base := hsg.of_keeps kh (by decide)
  obtain hth : TblAt h base T := (htd.of_far (by rw [hf.keep.rd, hf.keep.wr]) (far_of hf.keep)).of_far
    (by rw [kh.rd, kh.wr, kg.rd, kg.wr]) fun x hx => by rw [kh.mem, kg.mem x (Or.inr (by omega_using [hx]))]
  obtain hbh : BitAt h.mem base S := fun i hi => by
    rw [kh.mem, kg.mem _ (Or.inr (by rw [ofs_off' base (by omega_using [hB, hi])]; omega_using [hB]))]
    exact hf.bits i hi
  refine WP.mono (evenSteps_ok (w := 32 * ((Comb26.combStartVal (Comb26.topBit S) : ℤ) + Comb26.oddSumZ S 25)) hth
    ⟨hsh, h10, by rw [h19], by rw [h1, syg, syf, hT', Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero], hbh, by rw [Comb26.evenSumZ, add_zero, kh.mem]; exact gr, fun j hj => by rw [kh.mem]; exact gs j hj,
      EF.of_keeps (rs := []) ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩ nofun⟩) fun t ht => ⟨?_, ?_⟩
  · have e : 32 * ((Comb26.combStartVal (Comb26.topBit S) : ℤ) + Comb26.oddSumZ S 25) + Comb26.evenSumZ S 26 =
        Comb26.combValS S 52 := by
      simp only [Comb26.combValS, show ¬ 52 ≤ 26 by decide, ↓reduceIte, show 52 - 26 = 26 from rfl]
    have := ht.acc
    rw [e, Comb26.combValS_sum hS, natCast_zsmul] at this
    exact this
  · obtain ck : ∀ {rs : List Reg} {x y : State}, Keeps rs x y → (∀ r ∈ rs, r = .x19 ∨ r = .x1 ∨ r ∈ clob) →
        CK base x y := fun {rs x y} k hr => ⟨fun r h19 h1 hc => k.gpr r fun hm => by
          rcases hr r hm with h | h | h
          · exact h19 h
          · exact h1 h
          · exact hc h, k.rd, k.wr, k.sp, by rw [k.mem]; exact TableFrame.refl _ _ _ _⟩
    refine PowersKeep.trans (⟨fun r _ _ hc => ka.gpr r hc, ka.rd, ka.wr, ka.sp, TableFrame.workspace ka.mem⟩ :
      CK base s a) <| PowersKeep.trans (⟨fun r _ _ hc => cg r fun hm => hc (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> decide), crd, cwr, csp,
        fun x hx hn => co x (by have : NIB = 768 := rfl; omega_using [hx, hn, hB, this])⟩ : CK base a c) <|
      PowersKeep.trans (ck kd (by decide)) <| PowersKeep.trans hf.keep.ck <|
      PowersKeep.trans (⟨fun r h19 _ hc => kg.gpr r h19 hc, kg.rd, kg.wr, kg.sp,
        fun x hx _ => kg.mem x (by omega_using [hx])⟩ : CK base f g) <|
      PowersKeep.trans (ck kh (by decide)) ht.keep.ck

/-- A call of code that calls only through links it keeps (`linkSafe`). -/
theorem callLink_wp {name : String} {c : Prog isa} (hl : CallLink.linkSafe c = true) {s : State}
    {Q : State → Prop} (h : WP isa c s.callEntry Q) : WP isa (.call name c) s Q := by
  obtain ⟨t, u, e, q⟩ := h
  obtain g : u.gpr .x30 = s.callEntry.gpr .x30 := CallLink.linkSafe_keeps hl e
  obtain ret : isa.ret s.callEntry u = some u := by
    simp only [isa, VG.AArch64.ret, g, ↓reduceIte]
  exact ⟨_, u, Exec.call (call_callEntry s) e ret, q⟩

/-- `CallLink.viaVec_wp` for code that calls through links it keeps. -/
theorem viaVec_wp_link {v : VReg} {name : String} {c : Prog isa} (hl : CallLink.linkSafe c = true)
    (hv : c.allInstrs (fun i => !vclobbers i v) = true) {s : State} {Q P : State → Prop}
    (h : WP isa c (s.setV v (ofVDwords (s.gpr .x30) (s.gpr .x30))).callEntry Q)
    (hQ : ∀ u, Q u → P (u.write .x .x30 (s.gpr .x30))) : WP isa (Impl.CallLink.AArch64.viaVec v name c) s P := by
  refine WP.seq (WP.of_runBlock ⟨_, CallLink.run_dup s v .x30, ?_⟩)
  obtain h' : WP isa c (s.setV v (ofVDwords (s.gpr .x30) (s.gpr .x30))).callEntry
      fun u => Q u ∧ u.v v = ofVDwords (s.gpr .x30) (s.gpr .x30) := by
    obtain ⟨t, u, e, q⟩ := h
    rw [Code.allInstrs_eq] at hv
    refine ⟨t, u, e, q, ?_⟩
    rw [Exec.vec (fun i hi => by simpa using List.all_eq_true.mp hv i hi) e, State.callEntry_v, RegUpd.v_setV_self]
  refine WP.seq (WP.mono (callLink_wp hl h') fun u ⟨q, hu⟩ => ?_)
  refine WP.of_runBlock ⟨_, CallLink.run_umov u .x30 v, ?_⟩
  rw [hu, CallLink.ofVDwords_low]
  exact hQ u q

/-- A call of `vg_ed25519_comb`. -/
theorem combMultiply_ok {s : State} {base T : Addr} (hs : Scr s base) (htb : TblAt s base T) (hT : s.syms combSym = T)
    {S : Nat} (hS : S < 2 ^ 256) (hb : NibAt s.mem base 64 S) :
    WP isa combMultiply s fun t => Rep (point (env t.mem base) 0 1 2 3) (S • baseAff) ∧ CK base s t := by
  have hc : Scr (s.setV .v0 (ofVDwords (s.gpr .x30) (s.gpr .x30))).callEntry base :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hs.x0, hs.wr, hs.nowrap⟩
  have ht : TblAt (s.setV .v0 (ofVDwords (s.gpr .x30) (s.gpr .x30))).callEntry base T :=
    htb.of_far rfl fun _ _ => rfl
  have h := combFn_ok hc ht hT hS hb
  refine viaVec_wp_link (by lit_decide) (by lit_decide) h fun u ⟨p, k⟩ =>
    ⟨p, ⟨fun r h19 h1 hc => ?_, k.rd, k.wr, k.sp, k.mem⟩⟩
  by_cases h : r = .x30
  · subst h
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
  · rw [RegUpd.gpr_write_of_ne _ _ _ h, k.gpr r h19 h1 hc, State.callEntry_gpr _ (by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨by rintro rfl; exact hc (by decide), by rintro rfl; exact hc (by decide), h⟩)]
    rfl

end VG.Proof.Ed25519.AArch64
