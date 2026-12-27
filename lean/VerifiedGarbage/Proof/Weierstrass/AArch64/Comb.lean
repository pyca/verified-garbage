module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Ladder
public import VerifiedGarbage.Proof.Weierstrass.CombLay
public import VerifiedGarbage.Proof.Weierstrass.AArch64.CombDigit
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Lit

/-!
# The fixed-base comb on AArch64: what its digits and additions share

The registers the comb changes (`combClob`), the negation of `y` for a
negative digit (`signMask_ok`; `Rep.negY` is in `Law.lean`), where the selected entry `E` is
(`combLay_E`, `entryW_sub`), and the addition `A = A + E` by the complete
formulas: what the comb from tables in memory
(`Proof/Weierstrass/AArch64/TComb.lean`) and ECDH's window method use.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass CombCfg

/-- The callee-saved registers a window of six-word numbers may change besides `clob 6`. -/
def winSaved (n : Nat) : List Reg := if n = 6 then [.x21, .x22, .x23, .x24, .x25] else []

/-- The registers the comb changes. -/
def combClob (n : Nat) : List Reg := .x19 :: .x9 :: winSaved n ++ maskRegs ++ clob n

/-! ## The digit's sign -/

theorem testBit_three (k j : Nat) : k.testBit (4 * j + 3) = decide (8 ≤ nib k j) := by
  have := nib_eq k j
  obtain h0 := Bool.toNat_le (k.testBit (4 * j))
  obtain h1 := Bool.toNat_le (k.testBit (4 * j + 1))
  obtain h2 := Bool.toNat_le (k.testBit (4 * j + 2))
  cases h3 : k.testBit (4 * j + 3) <;> simp only [h3, Bool.toNat_true, Bool.toNat_false] at this <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq, Bool.true_eq] <;> omega_arith

theorem sign_byte (b : Bool) :
    ((((if b then 1 else 0 : BitVec 8)).setWidth 32).setWidth 64) - BitVec.ofNat 64 1 =
      bmask (!b) := by
  cases b <;> decide

/-- `x3` all ones if digit `j = x19` is negative. -/
theorem signMask_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (bits : Nat)
    {k j N : Nat} (hj : 4 * j + 4 ≤ N) (hN : bits + N ≤ size) (hb4 : bits + 3 < 4096)
    (hx : s.gpr .x19 = BitVec.ofNat 64 j)
    (hbits : ∀ t < N, s.mem (off base (bits + t)) = if k.testBit t then 1 else 0) :
    WP isa (.block (signMask bits)) s fun t =>
      t.gpr .x3 = bmask (decide (nib k j < 8)) ∧ Keeps [.x3, .x16] s t := by
  have hn := hs.nowrap
  rw [signMask, show ([.lsl .x .x16 .x19 2, .add .x .x16 .x0 .x16, .ldrb .x3 .x16 (bits + 3),
      .subImm .x .x3 .x3 1] : List Instr) = ([.lsl .x .x16 .x19 2, .add .x .x16 .x0 .x16] : List Instr) ++
      [.ldrb .x3 .x16 (bits + 3), .subImm .x .x3 .x3 1] from rfl, WP.block_append_iff]
  refine WP.mono (combIndex_ok s hs (by omega_using [hj, hN, hn]) hx) fun a ⟨a16, ka⟩ => ?_
  obtain hr : InRegions (a.rd ++ a.wr) (off base (bits + (4 * j + 3))) 1 :=
    ⟨_, List.mem_append_right _ (ka.wr ▸ hs.wr), hs.contains (by omega_using [hj, hN]) (by decide)⟩
  obtain he : a.gpr .x16 + BitVec.ofNat 64 (bits + 3) = off base (bits + (4 * j + 3)) := by
    rw [a16, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact congrArg (off base) (by omega_using [])
  obtain hv : ((a.mem.read (off base (bits + (4 * j + 3))) 1).setWidth 32).setWidth 64 =
      (((if k.testBit (4 * j + 3) then 1 else 0 : BitVec 8)).setWidth 32).setWidth 64 := by
    rw [read1_zext, ka.mem, hbits _ (by omega_using [hj])]
    rfl
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    State.load, addr, Size.bits, RegUpd.gpr_write, BitVec.setWidth_eq, Nat.mod_one,
    show bits + 3 < 4096 * 1 by omega_using [hb4], show (1 : Nat) < 4096 by decide,
    and_self, he, hr, hv, ite_true, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, ka.mem, ka.rd, ka.wr, ka.sp⟩⟩
  · rw [sign_byte, testBit_three]
    by_cases h : 8 ≤ nib k j
    · simp [h, show ¬ nib k j < 8 by omega_using [h]]
    · simp [h, show nib k j < 8 by omega_using [h]]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, ite_false]
    exact ka.gpr r (by simpa using hr.2)

/-! ## The entry -/

/-- The comb's slots and modulus at offsets that loads and stores can encode. -/
structure CombA (K : CombCfg) : Prop where
  sl : ∀ x ∈ combSlots K, x % 8 = 0
  mod : ModA K.M
  call : ∀ f m', Mont.callOf K.M = some (f, m') → Mont.ModOk K.M.n m' ∧
    ∀ x ∈ combSlots K, x + 8 * K.M.n ≤ Mont.own K.M.n

theorem CombA.al {K : CombCfg} (h : CombA K) : Aligned K.M (· ∈ combSlots K) :=
  ⟨h.sl, h.mod, fun f m' h' => (h.call f m' h').1⟩

theorem CombA.low {K : CombCfg} (h : CombA K) {l : List Nat} (hl : ∀ x ∈ l, x ∈ combSlots K) : Low K.M l :=
  Low.of_call fun f m' h' x hx => (h.call f m' h').2 x (hl x hx)

/-- After the selection and negation: `E` represents the signed entry of
digit `i`, and only `E`, `-y` and the temporary area changed. -/
theorem combE_mem {K : CombCfg} : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ combWs K := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> comb_mem

theorem combLay_E {K : CombCfg} {size : Nat} (hL : CombLay K size) (hA : CombA K) :
    (∀ d ∈ [K.E.x, K.E.y, K.E.z], d + 8 * K.M.n ≤ size ∧ d % 8 = 0) ∧
    ((K.E.x + 8 * K.M.n ≤ K.E.y ∨ K.E.y + 8 * K.M.n ≤ K.E.x) ∧
      (K.E.x + 8 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x) ∧
      (K.E.y + 8 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.y)) := by
  have hnd := hL.nodup
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  refine ⟨fun d hd => ⟨hL.lay.le d (combWs_slots K d (combE_mem d hd)),
    hA.sl d (combWs_slots K d (combE_mem d hd))⟩, ?_, ?_, ?_⟩
  · exact hL.apart₂ (by comb_mem) (by comb_mem) (by nd_find hnd)
  · exact hL.apart₂ (by comb_mem) (by comb_mem) (by nd_find hnd)
  · exact hL.apart₂ (by comb_mem) (by comb_mem) (by nd_find hnd)

theorem entryW_sub {K : CombCfg} : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n),
    (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)], w ∈ combW K := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_singleton]
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, by comb_mem, rfl⟩
  · exact Or.inl ⟨_, by comb_mem, rfl⟩
  · exact Or.inl ⟨_, by comb_mem, rfl⟩
  · exact Or.inl ⟨_, by comb_mem, rfl⟩
  · exact Or.inr rfl

/-- The modulus is apart from what the comb writes. -/
theorem combW_mo {K : CombCfg} {size : Nat} (hL : CombLay K size) {m : Nat} {mem : Mem} {base : Addr}
    (hM : ModOkA K.M size m mem base) :
    ∀ w ∈ combW K, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := by
  intro w hw
  simp only [combW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨y, hy, rfl⟩ | rfl
  · have := hL.lay.mo y (combWs_slots K y hy); dsimp only; omega_using [this]
  · have := hM.sep; dsimp only; omega_using [this]

/-! ## The addition -/

theorem winSaved_combClob {n : Nat} {r : Reg} (h : r ∈ clob n ++ winSaved n) : r ∈ combClob n := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h)))

theorem not_mem_winSaved {n : Nat} {r : Reg} (h : r ∉ [Reg.x21, .x22, .x23, .x24, .x25]) : r ∉ winSaved n := by
  unfold winSaved; split
  · exact h
  · simp

theorem maskRegs_combClob {n : Nat} {r : Reg} (h : r ∈ maskRegs) : r ∈ combClob n :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h)))

theorem combClob_mem {n : Nat} {r : Reg} (h : r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x16, .x17]) :
    r ∈ combClob n := by
  simp only [combClob, clob, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]

end VG.Proof.Weierstrass.AArch64
