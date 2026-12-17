module

-- separate module: `XK` past a block's changes and a lane's chain, which the steps' proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyXmssBase
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA (SHAKE) on AArch64, `xmssPk`: the lanes of a group of chains

The branch-free arithmetic of the code (`lt_bit`, `min_eq`): a
lane's chain `c`, the table's entry at `min(c₀ + k, len - 1)` (`cOf`), and its
digit (`chainOf_ok`), and the group's first step, the least of its digits.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.XmssPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.MlKem.AArch64 (Only Keep)
variable {p : Params}

open VG.Proof.SlhDsa.AArch64.TreeBase (Up in_scr in_scr' wp_addi wp_subi wp_subr wp_lsr wp_movz wp_and wp_eor
  wp_addr wp_ldrb)

/-! ## Arithmetic -/

theorem lt_bit {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b) >>> 63 = BitVec.ofNat 64 (if a < b then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega_using [ha]), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega_using [hb])]
  split
  · rename_i h
    rw [BitVec.toNat_ofNat]
    have e : (2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - (b - a) := by
      rw [Nat.mod_eq_of_lt (by omega_using [h, ha, hb])]; omega_using [h, ha, hb]
    rw [e]
    show _ = 1
    omega_using [h, ha, hb]
  · rename_i h
    rw [BitVec.toNat_ofNat]
    have e : (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
      rw [show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega_using [h, hb], Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega_using [ha])]
    rw [e]
    show _ = 0
    omega_using [h, ha]

theorem neg_bit (q : Prop) [Decidable q] :
    (BitVec.ofNat 64 0 - BitVec.ofNat 64 (if q then 1 else 0)) = if q then BitVec.allOnes 64 else 0 := by
  by_cases h : q <;> simp [h] <;> decide

/-- The least of two digits: `d ^ ((d ^ m) & mask)`, `mask` all ones iff `m < d`. -/
theorem min_eq {m d : Nat} (hm : m < 2 ^ 62) (hd : d < 2 ^ 62) :
    ((BitVec.ofNat 64 d ^^^ BitVec.ofNat 64 m) &&&
      (BitVec.ofNat 64 0 - (BitVec.ofNat 64 m - BitVec.ofNat 64 d) >>> 63)) ^^^ BitVec.ofNat 64 d =
      BitVec.ofNat 64 (min m d) := by
  rw [lt_bit (by omega_using [hm]) (by omega_using [hd]), neg_bit]
  by_cases h : m < d
  · simp only [h, ↓reduceIte, BitVec.and_allOnes]
    rw [Nat.min_eq_left (by omega_using [h]), BitVec.xor_assoc, BitVec.xor_comm (BitVec.ofNat 64 m),
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · simp [h]
    rw [Nat.min_eq_right (by omega_using [h])]

theorem upOnly {s s' : State} {d : Reg} {x : BitVec 64} (h : Up s s' d x) : Only [d] s s' :=
  ⟨fun r hr => h.other r (by simpa using hr), h.mem, h.rd, h.wr, h.sp, fun r _ => by rw [h.v]⟩

/-! ## A lane's chain and digit -/

/-- The place of lane `k` of group `g` in the table. -/
def iOf (p : Params) (g k : Nat) : Nat := min (4 * g + k) (p.len - 1)

/-- The chain of lane `k` of group `g`: the table's entry at its place. -/
def cOf (p : Params) (D : List Nat) (g k : Nat) : Nat := (permL p D).getD (iOf p g k) 0

/-- What `chainOf` reads: the table, and the digits below 16 it is sorted by. -/
structure TblOk (p : Params) (D : List Nat) (S : Addr) (m : Mem) : Prop where
  tbl : PermOk m S (permL p D)
  dlt : ∀ i < p.len, D.getD i 0 < 16

theorem permL_length {D : List Nat} (hd : ∀ i < p.len, D.getD i 0 < 16) : (permL p D).length = p.len :=
  sorted_length fun c hc => by have := hd c hc; omega

theorem permL_lt {D : List Nat} {i : Nat} (h : i < (permL p D).length) : (permL p D)[i] < p.len :=
  sorted_lt 16 (List.getElem_mem h)

theorem iOf_lt (hz : Sz p) (g k : Nat) : iOf p g k < p.len := by
  have := hz.len; have := hz.n32; simp only [iOf]; omega

theorem cOf_eq (hz : Sz p) {D : List Nat} (hd : ∀ i < p.len, D.getD i 0 < 16) (g k : Nat) :
    cOf p D g k = (permL p D)[iOf p g k]'(by rw [permL_length hd]; exact iOf_lt hz g k) := by
  simp only [cOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [permL_length hd]; exact iOf_lt hz g k),
    Option.getD_some]

theorem cOf_lt (hz : Sz p) {D : List Nat} (hd : ∀ i < p.len, D.getD i 0 < 16) (g k : Nat) : cOf p D g k < p.len := by
  rw [cOf_eq hz hd]; exact permL_lt _

/-- The last group reads the duplicated index in its fourth lane. -/
theorem cOf_byte (hz : Sz p) {D : List Nat} {S : Addr} {m : Mem} (hT : TblOk p D S m)
    {g k : Nat} (hi : 4 * g + k ≤ p.len) :
    (m (at' S (Impl.SlhDsa.AArch64.Verify.oPerm + (4 * g + k)))).setWidth 64 = BitVec.ofNat 64 (cOf p D g k) := by
  rw [hT.tbl _ (by rw [permL_length hT.dlt]; exact hi), permL_length hT.dlt]
  change (BitVec.ofNat 8 (cOf p D g k)).setWidth 64 = _
  have h := cOf_lt hz hT.dlt g k
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hl := hz.len
  have hn := hz.n32
  rw [Nat.mod_eq_of_lt (show cOf p D g k < 2 ^ 8 by omega)]

theorem imm16 {v : Nat} (h : v < 65536) : (BitVec.ofNat 16 v).setWidth 64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_using [h]

theorem digit_byte (m : Mem) (S : Addr) (i : Nat) :
    (m (at' S (Layout.oDigits + i))).setWidth 64 = BitVec.ofNat 64 (digitAt m S i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [digitAt, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- `chainIdx k`: the chain of lane `k` of group `g` (`x22 = 4g`) to `x10`. -/
theorem chainIdx_ok (hz : Sz p) {g k : Nat} (hg : 4 * g < p.len) (hk : k < 4) {t : State} {S : Addr} {D : List Nat}
    (h19 : t.gpr .x19 = S) (h22 : t.gpr .x22 = BitVec.ofNat 64 (4 * g)) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (hT : TblOk p D S t.mem) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Only [.x10, .x13, .x14, .x15] t t' → t'.gpr .x10 = BitVec.ofNat 64 (cOf p D g k) →
      WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.chainIdx k ++ is)) t Q := by
  have hl := hz.len
  have hn32 := hz.n32
  have hil : 4 * g + k ≤ p.len := by
    rcases hz.nv with h | h | h <;> omega_using [hk, hl, hg, h]
  unfold Impl.SlhDsa.AArch64.Verify.chainIdx
  have eP : Impl.SlhDsa.AArch64.Verify.oPerm = 1280 := rfl
  simp only [List.cons_append, List.nil_append]
  refine wp_addr fun t₁ u₁ => wp_ldrb (a := at' S (Impl.SlhDsa.AArch64.Verify.oPerm + (4 * g + k)))
    (by rw [eP]; omega_using [hk]) (by rw [u₁.gpr, h19, h22, addr_add,
      show 4 * g + (Impl.SlhDsa.AArch64.Verify.oPerm + k) = Impl.SlhDsa.AArch64.Verify.oPerm + (4 * g + k) by omega_using []])
    (by rw [u₁.rd, u₁.wr]; exact in_scr' hw (by rw [eP]; omega_using [hil, hl, hn32])) fun t₂ u₂ => K t₂ ?_ ?_
  · exact ((upOnly u₁).trans (upOnly u₂)).mono (by simp)
  · rw [u₂.gpr, u₁.mem, cOf_byte hz hT hil]

/-- `chainDig`: the digit of chain `c` (`x10`) to `x11`. -/
theorem chainDig_ok (hz : Sz p) {t : State} {S : Addr} {c : Nat} (hc : c < p.len)
    (h19 : t.gpr .x19 = S) (h10 : t.gpr .x10 = BitVec.ofNat 64 c) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Only [.x11] t t' → t'.gpr .x11 = BitVec.ofNat 64 (digitAt t.mem S c) → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.chainDig ++ is)) t Q := by
  have hl := hz.len
  have hn32 := hz.n32
  simp only [Impl.SlhDsa.AArch64.Verify.chainDig, List.cons_append, List.nil_append]
  refine wp_addr fun t₁ u₁ => wp_ldrb (a := at' S (Layout.oDigits + c)) (by decide)
    (by rw [u₁.gpr, h19, h10, addr_add, Nat.add_comm])
    (by rw [u₁.rd, u₁.wr]; exact in_scr' hw (by simp only [Layout.oDigits]; omega_using [hc, hl, hn32]))
    fun t₂ u₂ => K t₂ (((upOnly u₁).trans (upOnly u₂)).mono (by simp)) ?_
  rw [u₂.gpr, u₁.mem, digit_byte]

/-- `chainOf k`: the chain of lane `k` of group `g` (`x22 = 4g`) to `x10`,
its digit to `x11`. -/
theorem chainOf_ok (hz : Sz p) {g k : Nat} (hg : 4 * g < p.len) (hk : k < 4) {t : State} {S : Addr} {D : List Nat}
    (h19 : t.gpr .x19 = S) (h22 : t.gpr .x22 = BitVec.ofNat 64 (4 * g)) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (hT : TblOk p D S t.mem) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Only [.x10, .x13, .x14, .x15, .x11] t t' → t'.gpr .x10 = BitVec.ofNat 64 (cOf p D g k) →
      t'.gpr .x11 = BitVec.ofNat 64 (digitAt t.mem S (cOf p D g k)) → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.chainOf k ++ is)) t Q := by
  rw [Impl.SlhDsa.AArch64.Verify.chainOf, List.append_assoc]
  refine chainIdx_ok hz hg hk h19 h22 hw hT fun t₁ o₁ c₁ => ?_
  refine chainDig_ok hz (cOf_lt hz hT.dlt g k) (by rw [o₁.get .x19, h19]) c₁ (by rw [o₁.wr]; exact hw)
    fun t₂ o₂ d₂ => K t₂ ((o₁.trans o₂).mono (by simp)) (by rw [o₂.get .x10, c₁]) (by rw [d₂, o₁.mem])

/-! ## What `xmssPk` may write -/

/-- An offset range of `scratch` the code may write: `thash4`'s work, the
message at `oMsg`, or a lane's tail (from `n + 16`, past its `PK.seed` and
`a16`). -/
def Safe (p : Params) (o l : Nat) : Prop :=
  o + l ≤ workUsed ∨ (Layout.oMsg ≤ o ∧ o + l ≤ Layout.oMsg + 64) ∨
    ∃ k < 4, (Layout.laneA k + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneA k + Layout.strideA) ∨
      (Layout.laneB k + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneB k + Layout.strideB)

theorem Safe.sub (hz : Sz p) {o l : Nat} (h : Safe p o l) (S : Addr) :
    ∃ R ∈ changes p S, Region.Sub ⟨at' S o, l⟩ R := by
  have hn32 := hz.n32
  rcases h with h | ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact ⟨⟨S, workUsed⟩, by simp [changes], Offset.sub_base S h⟩
  · exact ⟨⟨at' S Layout.oMsg, 64⟩, by simp [changes], Offset.sub S h₁ h₂⟩
  · refine ⟨⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩, ?_, Offset.sub S h₁ (by
      simp only [Layout.strideA] at h₂ ⊢; omega_using [h₂, hn32])⟩
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩))
  · refine ⟨⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩, ?_, Offset.sub S h₁ (by
      simp only [Layout.strideB] at h₂ ⊢; omega_using [h₂, hn32])⟩
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_of_mem _ List.mem_cons_self⟩))

/-- A safe range is apart from the saved slots, the digits and the lanes'
`PK.seed` and `a16`. -/
theorem Safe.apart (hz : Sz p) {o l : Nat} (h : Safe p o l) {o' l' : Nat}
    (h' : (1152 ≤ o' ∧ o' + l' ≤ 1224) ∨ (Layout.oDigits ≤ o' ∧ o' + l' ≤ Layout.oDigits + 128) ∨
      ∃ k < 4, (Layout.laneA k ≤ o' ∧ o' + l' ≤ Layout.laneA k + p.n + 16) ∨
        (Layout.laneB k ≤ o' ∧ o' + l' ≤ Layout.laneB k + p.n + 16)) :
    o + l ≤ o' ∨ o' + l' ≤ o := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  simp only [Safe, workUsed, Layout.oMsg, Layout.oDigits, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB,
    Layout.strideA, Layout.strideB] at h h' ⊢
  rcases h with h | ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;>
  rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨k', hk', ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩⟩ <;>
  first
    | omega
    | (rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)
    | (rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)
    | (rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
        rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)

theorem Safe.lt (hz : Sz p) {o l : Nat} (h : Safe p o l) : o + l ≤ 65536 := by
  have hn32 := hz.n32
  simp only [Safe, workUsed, Layout.oMsg, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
    Layout.strideB] at h
  omega

/-- A range apart from every safe one, as `Region.Disjoint`. -/
theorem safe_disj (hz : Sz p) {S : Addr} {W : List Region} (hW : ∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l)
    {o' l' : Nat} (h' : (1152 ≤ o' ∧ o' + l' ≤ 1224) ∨ (Layout.oDigits ≤ o' ∧ o' + l' ≤ Layout.oDigits + 128) ∨
      ∃ k < 4, (Layout.laneA k ≤ o' ∧ o' + l' ≤ Layout.laneA k + p.n + 16) ∨
        (Layout.laneB k ≤ o' ∧ o' + l' ≤ Layout.laneB k + p.n + 16)) :
    ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r := by
  have hn32 := hz.n32
  have hb : o' + l' ≤ 65536 := by
    simp only [Layout.oDigits, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB] at h'
    omega
  intro r hr
  obtain ⟨o, l, rfl, hs⟩ := hW r hr
  have := (Safe.apart hz hs h').symm
  exact Offset.disjoint S this (by omega) (by have := Safe.lt hz hs; omega)

/-- A range of `scratch` apart from every safe one and from the stack. -/
theorem safe_disjS (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below sp t4Stack)
    {o' l' : Nat} (h' : (1152 ≤ o' ∧ o' + l' ≤ 1224) ∨ (Layout.oDigits ≤ o' ∧ o' + l' ≤ Layout.oDigits + 128) ∨
      ∃ k < 4, (Layout.laneA k ≤ o' ∧ o' + l' ≤ Layout.laneA k + p.n + 16) ∨
        (Layout.laneB k ≤ o' ∧ o' + l' ≤ Layout.laneB k + p.n + 16)) :
    ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r := by
  have hn32 := hz.n32
  intro r hr
  rcases hW r hr with hs | rfl
  · exact safe_disj hz (W := [r]) (fun r' hr' => by
      simp only [List.mem_singleton] at hr'; subst hr'; exact hs) h' r (List.mem_singleton_self _)
  · have hb : o' + l' ≤ 65536 := by
      simp only [Layout.oDigits, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA, Layout.strideB] at h'
      omega
    exact (hstk.sub_right (TreeBase.sub_scr S hb)).symm

/-- The table is apart from every safe range and from the stack. -/
theorem safe_tab (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below sp t4Stack) :
    ∀ r ∈ W, Region.Disjoint (tabR S) r := by
  have hn32 := hz.n32
  intro r hr
  rcases hW r hr with ⟨o, l, rfl, hs⟩ | rfl
  · refine Offset.disjoint S ?_ (by simp only [tabOff, tabLen]; omega) (by have := Safe.lt hz hs; omega)
    rcases hs with h | ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;>
      simp only [workUsed, Layout.oMsg, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
        Layout.strideB, tabOff, tabLen] at * <;> omega
  · exact (hstk.sub_right (TreeBase.sub_scr S (by simp only [tabOff, tabLen]; omega))).symm

/-- The table of the chains is apart from every safe range and from the stack. -/
theorem safe_perm (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below sp t4Stack) :
    ∀ r ∈ W, Region.Disjoint ⟨at' S Impl.SlhDsa.AArch64.Verify.oPerm, 128⟩ r := by
  have hn32 := hz.n32
  have eP : Impl.SlhDsa.AArch64.Verify.oPerm = 1280 := rfl
  intro r hr
  rcases hW r hr with ⟨o, l, rfl, hs⟩ | rfl
  · refine Offset.disjoint S ?_ (by rw [eP]; omega) (by have := Safe.lt hz hs; omega)
    rcases hs with h | ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;>
      simp only [workUsed, Layout.oMsg, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
        Layout.strideB, eP] at * <;> omega
  · exact (hstk.sub_right (TreeBase.sub_scr S (by rw [eP]; omega))).symm

/-- A range of the table's frame. -/
def PermR (o l : Nat) : Prop := Impl.SlhDsa.AArch64.Verify.oPerm ≤ o ∧ o + l ≤ Impl.SlhDsa.AArch64.Verify.oPerm + 128

/-- A write of a safe range, of the table's frame, or of the stack is apart
from the saved slots, the digits, the lanes' `PK.seed` and `a16`, and the
table of `thash4`. -/
theorem apartW (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ (Safe p o l ∨ PermR o l)) ∨ r = below sp t4Stack) :
    (∀ {o' l' : Nat}, ((1152 ≤ o' ∧ o' + l' ≤ 1224) ∨ (Layout.oDigits ≤ o' ∧ o' + l' ≤ Layout.oDigits + 128) ∨
      ∃ k < 4, (Layout.laneA k ≤ o' ∧ o' + l' ≤ Layout.laneA k + p.n + 16) ∨
        (Layout.laneB k ≤ o' ∧ o' + l' ≤ Layout.laneB k + p.n + 16)) →
      ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r) ∧ ∀ r ∈ W, Region.Disjoint (tabR S) r := by
  have hn32 := hz.n32
  have eP : Impl.SlhDsa.AArch64.Verify.oPerm = 1280 := rfl
  refine ⟨fun {o' l'} h' r hr => ?_, fun r hr => ?_⟩
  · rcases hW r hr with ⟨o, l, rfl, hs | hs⟩ | rfl
    · exact safe_disjS hz hstk (W := [⟨at' S o, l⟩]) (fun r' hr' => by
        simp only [List.mem_singleton] at hr'; exact .inl ⟨o, l, hr', hs⟩) h' _ (List.mem_singleton_self _)
    · simp only [PermR, eP] at hs
      have hb : o' + l' ≤ 65536 := by
        simp only [Layout.oDigits, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
          Layout.strideB] at h'
        omega
      refine Offset.disjoint S ?_ (by omega) (by omega)
      simp only [Layout.oDigits, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
        Layout.strideB] at h'
      omega
    · exact safe_disjS hz hstk (W := [below sp t4Stack]) (fun r' hr' => by
        simp only [List.mem_singleton] at hr'; exact .inr hr') h' _ (List.mem_singleton_self _)
  · rcases hW r hr with ⟨o, l, rfl, hs | hs⟩ | rfl
    · exact safe_tab hz hstk (W := [⟨at' S o, l⟩]) (fun r' hr' => by
        simp only [List.mem_singleton] at hr'; exact .inl ⟨o, l, hr', hs⟩) _ (List.mem_singleton_self _)
    · simp only [PermR, eP] at hs
      exact Offset.disjoint S (by simp only [tabOff]; omega) (by simp only [tabOff, tabLen]; omega) (by omega)
    · exact safe_tab hz hstk (W := [below sp t4Stack]) (fun r' hr' => by
        simp only [List.mem_singleton] at hr'; exact .inr hr') _ (List.mem_singleton_self _)

/-- `XK0` past a block that writes the registers `R`, safe ranges, the
table's frame and the stack only. -/
theorem XK0.stepS' (hz : Sz p) {σ t t' : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hx : XK0 p σ S sig pk a D t) {R : List Reg} (hR : ∀ r ∈ [Reg.x19, .x20, .x21, .x27, .x28], r ∉ R)
    (hk : Keep R t t') {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ (Safe p o l ∨ PermR o l)) ∨ r = below σ.sp t4Stack) :
    XK0 p σ S sig pk a D t' := by
  have hn32 := hz.n32
  have hl := hz.len
  have hA := apartW hz hx.stk hW
  have keepB : ∀ {o' l' : Nat}, _ → bytesAt t'.mem (at' S o') l' = bytesAt t.mem (at' S o') l' :=
    fun {o' l'} h' => TreeBase.bytesAt_frame hf (hA.1 (o' := o') (l' := l') h') (by
      simp only [Layout.oDigits, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB] at h'; omega)
  refine ⟨by rw [hk.gpr _ (hR _ (by simp)), hx.x19], by rw [hk.gpr _ (hR _ (by simp)), hx.x20],
    by rw [hk.gpr _ (hR _ (by simp)), hx.x21], fun r hr => by rw [hk.gpr _ (hR r (by simp at hr; rcases hr with rfl | rfl <;> simp)), hx.kept r hr],
    by rw [hk.sp, hx.sp], by rw [hk.rd, hx.rd], by rw [hk.wr, hx.wr], fun r hr => by rw [hk.vcs r hr, hx.vcs r hr],
    ⟨fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_,
      (famOf p).tab_frame hx.env.tab hf hA.2⟩,
    saved_keep hx.saved hf (hA.1 (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)), fun i hi => ?_,
    hx.frame.trans (hf.sub fun r hr => ?_), hx.sp_le, hx.stk⟩
  · rw [keepB (o' := Layout.laneA k) (l' := p.n) (.inr (.inr ⟨k, hk', .inl ⟨Nat.le_refl _, by omega⟩⟩)), hx.env.seedA k hk']
  · rw [keepB (o' := Layout.laneB k) (l' := p.n) (.inr (.inr ⟨k, hk', .inr ⟨Nat.le_refl _, by omega⟩⟩)), hx.env.seedB k hk']
  · rw [keepB (o' := Layout.laneA k + p.n) (l' := 16) (.inr (.inr ⟨k, hk', .inl ⟨by omega, by omega⟩⟩)),
      hx.env.adrsA k hk']
  · rw [keepB (o' := Layout.laneB k + p.n) (l' := 16) (.inr (.inr ⟨k, hk', .inr ⟨by omega, by omega⟩⟩)),
      hx.env.adrsB k hk']
  · have e := keepB (o' := Layout.oDigits + i) (l' := 1) (.inr (.inl ⟨by omega, by omega⟩))
    simp only [digitAt]
    have e' := congrArg (fun l => l.getD 0 0) e
    simp only [bytesAt_getD _ _ (show 0 < 1 by decide), BitVec.add_zero] at e'
    rw [e']; exact hx.dig i hi
  · rcases hW r hr with ⟨o, l, rfl, hs | hs⟩ | rfl
    · obtain ⟨R, hR', hs'⟩ := Safe.sub hz hs S
      exact ⟨R, List.mem_append_left _ hR', hs'⟩
    · simp only [PermR, Impl.SlhDsa.AArch64.Verify.oPerm, Layout.oFrame, Layout.oVars, Layout.frameLen] at hs
      exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, List.mem_append_left _ (by simp [changes]),
        Offset.sub S (by simp only [Layout.oVars]; omega) (by simp only [Layout.oVars, Layout.frameLen]; omega)⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩

/-- `XK` past a block that writes the registers `R`, safe ranges and the stack only. -/
theorem XK.stepS (hz : Sz p) {σ t t' : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hx : XK p σ S sig pk a D t) {R : List Reg} (hR : ∀ r ∈ [Reg.x19, .x20, .x21, .x27, .x28], r ∉ R)
    (hk : Keep R t t') {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack) : XK p σ S sig pk a D t' := by
  refine ⟨XK0.stepS' hz hx.toXK0 hR hk hf fun r hr => (hW r hr).imp (fun ⟨o, l, e, hs⟩ => ⟨o, l, e, .inl hs⟩) id,
    fun i hi => ?_, hx.dlt⟩
  have hil : i ≤ p.len := by rw [permL_length hx.dlt] at hi; exact hi
  rw [hf _ fun r hr hc => safe_perm hz hx.stk hW r hr _ (Offset.sub S (d := Impl.SlhDsa.AArch64.Verify.oPerm + i)
    (n := 1) (e := Impl.SlhDsa.AArch64.Verify.oPerm) (k := 128) (by omega)
    (by have := hz.len; have := hz.n32; simp only [Impl.SlhDsa.AArch64.Verify.oPerm, Layout.oFrame, Layout.oVars,
      Layout.frameLen]; omega) _ (by simp [Region.Contains])) hc]
  exact hx.tbl i hi

theorem XK.tb {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} (hx : XK p σ S sig pk a D t) :
    TblOk p D S t.mem := ⟨hx.tbl, hx.dlt⟩

/-- The table past writes of safe ranges only. -/
theorem TblOk.frame (hz : Sz p) {D : List Nat} {S : Addr} {m m' : Mem} (hT : TblOk p D S m) {W : List Region}
    (hf : Frame W m m') (hW : ∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) : TblOk p D S m' := by
  refine ⟨fun i hi => ?_, hT.dlt⟩
  have hil : i ≤ p.len := by rw [permL_length hT.dlt] at hi; exact hi
  have hd : ∀ r ∈ W, Region.Disjoint ⟨at' S Impl.SlhDsa.AArch64.Verify.oPerm, 128⟩ r := fun r hr => by
    have hn32 := hz.n32
    have eP : Impl.SlhDsa.AArch64.Verify.oPerm = 1280 := rfl
    obtain ⟨o, l, rfl, hs⟩ := hW r hr
    refine Offset.disjoint S ?_ (by rw [eP]; omega) (by have := Safe.lt hz hs; omega)
    rcases hs with h | ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;>
      simp only [workUsed, Layout.oMsg, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
        Layout.strideB, eP] at * <;> omega
  rw [hf _ fun r hr hc => hd r hr _ (Offset.sub S (d := Impl.SlhDsa.AArch64.Verify.oPerm + i)
      (n := 1) (e := Impl.SlhDsa.AArch64.Verify.oPerm) (k := 128) (by omega)
      (by have := hz.len; have := hz.n32; simp only [Impl.SlhDsa.AArch64.Verify.oPerm, Layout.oFrame, Layout.oVars,
        Layout.frameLen]; omega) _ (by simp [Region.Contains])) hc]
  exact hT.tbl i hi

/-- `XK` past a block that writes the registers `R` and safe ranges `W` only. -/
theorem XK.step (hz : Sz p) {σ t t' : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hx : XK p σ S sig pk a D t) {R : List Reg} (hR : ∀ r ∈ [Reg.x19, .x20, .x21, .x27, .x28], r ∉ R)
    (hk : Keep R t t') {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) : XK p σ S sig pk a D t' :=
  hx.stepS hz hR hk hf fun r hr => .inl (hW r hr)

end VG.Proof.SlhDsa.AArch64.XmssPk
