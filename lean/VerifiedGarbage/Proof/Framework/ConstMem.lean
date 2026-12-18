module

import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.TCB.Mem
public import VerifiedGarbage.TCB.Sig
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.GetElem

/-!
# A memory holding a table of constants

`constMem T W` holds the 64-bit words `W` at `T`, little-endian, and zeros
elsewhere (`constMem_held`): the memory of a witness that a contract with a
table of constants (`Abi.withConsts`) is satisfiable. `blocksMem bs` holds
any number of such blocks of words, each at its address, if they are apart
(`blocksMem_held_of`): tables of constants, at `constsAt i` for the `i`th,
and tables of functions.
-/

@[expose] public section

namespace VG

/-- The words `W` at `T`, and zeros elsewhere. -/
def constMem (T : Addr) (W : List (BitVec 64)) : Mem := fun a =>
  if (a - T).toNat < 8 * W.length then
    (W.getD ((a - T).toNat / 8) 0).extractLsb' (8 * ((a - T).toNat % 8)) 8
  else 0

theorem constMem_held (T : Addr) (W : List (BitVec 64)) (hW : 8 * W.length ≤ 2 ^ 64) :
    ∀ i < W.length, (constMem T W).readW (T + BitVec.ofNat 64 (8 * i)) 64 = W.getD i 0 := by
  intro i hi
  show ((constMem T W).read (T + BitVec.ofNat 64 (8 * i)) 8).setWidth 64 = _
  rw [Mem.read_eq_of_bytes (n := 8) (v := W.getD i 0) fun j hj => ?_]
  · exact BitVec.setWidth_eq _
  · have e : (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - T).toNat = 8 * i + j := by
      rw [Offset.add_add, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hW, hi, hj])]
    simp only [constMem, e, show 8 * i + j < 8 * W.length by omega_using [hi, hj], ↓reduceIte,
        show (8 * i + j) / 8 = i by omega_using [hj], show (8 * i + j) % 8 = j by omega_using [hj]]

/-- Two tables: the words `W₂` at `T₂`, and `constMem T₁ W₁` elsewhere. -/
def constMem2 (T₁ : Addr) (W₁ : List (BitVec 64)) (T₂ : Addr) (W₂ : List (BitVec 64)) : Mem := fun a =>
  if (a - T₂).toNat < 8 * W₂.length then constMem T₂ W₂ a else constMem T₁ W₁ a

theorem constMem2_held₂ (T₁ : Addr) (W₁ : List (BitVec 64)) (T₂ : Addr) (W₂ : List (BitVec 64))
    (hW : T₂.toNat + 8 * W₂.length ≤ 2 ^ 64) :
    ∀ i < W₂.length, (constMem2 T₁ W₁ T₂ W₂).readW (T₂ + BitVec.ofNat 64 (8 * i)) 64 = W₂.getD i 0 := by
  intro i hi
  rw [← constMem_held T₂ W₂ (by omega_using [hW]) i hi]
  refine Mem.readW_congr fun j hj => ?_
  have e : (T₂ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - T₂).toNat = 8 * i + j := by
    rw [Offset.add_add, Offset.add_sub_cancel_left, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hW, hi, hj])]
  simp only [constMem2, e, show 8 * i + j < 8 * W₂.length by omega_using [hi, hj], ↓reduceIte]

theorem constMem2_held₁ (T₁ : Addr) (W₁ : List (BitVec 64)) (T₂ : Addr) (W₂ : List (BitVec 64))
    (hsep : T₁.toNat + 8 * W₁.length ≤ T₂.toNat) (hW : T₂.toNat + 8 * W₂.length ≤ 2 ^ 64) :
    ∀ i < W₁.length, (constMem2 T₁ W₁ T₂ W₂).readW (T₁ + BitVec.ofNat 64 (8 * i)) 64 = W₁.getD i 0 := by
  intro i hi
  rw [← constMem_held T₁ W₁ (by omega_using [hsep, hW]) i hi]
  refine Mem.readW_congr fun j hj => ?_
  have hlt : (T₁ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = T₁.toNat + 8 * i + j := by
    rw [Offset.add_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hsep, hW, hi, hj]),
      Nat.mod_eq_of_lt (by omega_using [hsep, hW, hi, hj])]
    omega_using []
  have hn : ¬ (T₁ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - T₂).toNat < 8 * W₂.length := by
    rw [BitVec.toNat_sub, hlt]
    omega_using [hsep, hW, hi, hj, T₂.isLt]
  simp only [constMem2, hn, ↓reduceIte]

/-- The address of the `k`th table of a witness: `2⁶² + 2⁴⁸ k`. -/
def constsAt (k : Nat) : Addr := BitVec.ofNat 64 (2 ^ 62 + 2 ^ 48 * k)

/-- The region of a block of 64-bit words at its address. -/
def blockRegion (b : Addr × List (BitVec 64)) : Region := ⟨b.1, 8 * b.2.length⟩

/-- The blocks `bs` of 64-bit words, each at its address (the first that
contains an address, `constMem`), and zeros elsewhere. -/
def blocksMem (bs : List (Addr × List (BitVec 64))) : Mem := fun a =>
  match bs.find? (fun b => decide ((blockRegion b).Contains a 1)) with
  | some b => constMem b.1 b.2 a
  | none => 0

/-- A block apart from the others (`hsep`) is held in `blocksMem`. -/
theorem blocksMem_held {bs : List (Addr × List (BitVec 64))} {b : Addr × List (BitVec 64)} (hb : b ∈ bs)
    (hsep : ∀ b' ∈ bs, b' ≠ b → (blockRegion b).Disjoint (blockRegion b'))
    (hW : b.1.toNat + 8 * b.2.length ≤ 2 ^ 64) :
    ∀ i < b.2.length, (blocksMem bs).readW (b.1 + BitVec.ofNat 64 (8 * i)) 64 = b.2.getD i 0 := by
  intro i hi
  rw [← constMem_held b.1 b.2 (by omega) i hi]
  refine Mem.readW_congr fun j hj => ?_
  have hj' : j < 8 := by simpa using hj
  have e : (b.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - b.1).toNat = 8 * i + j := by
    rw [Offset.add_add, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin : (blockRegion b).Contains (b.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) 1 := by
    simp only [Region.Contains, blockRegion, e]; omega
  simp only [blocksMem]
  split
  · rename_i b' hf
    have hb' := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    by_cases hbb : b' = b
    · rw [hbb]
    · exact absurd hp (hsep b' hb' hbb _ hin)
  · rename_i hf
    have := List.find?_eq_none.mp hf b hb
    simp only [decide_eq_true_eq] at this
    exact absurd hin this

/-- The blocks are apart, each from every other, and do not wrap. -/
def blocksOk (bs : List (Addr × List (BitVec 64))) : Bool :=
  bs.all fun b => decide (b.1.toNat + 8 * b.2.length ≤ 2 ^ 64) &&
    bs.all fun b' => b == b' || Region.sep (blockRegion b) (blockRegion b')

theorem blocksMem_held_of {bs : List (Addr × List (BitVec 64))} (h : blocksOk bs = true)
    {b : Addr × List (BitVec 64)} (hb : b ∈ bs) :
    ∀ i < b.2.length, (blocksMem bs).readW (b.1 + BitVec.ofNat 64 (8 * i)) 64 = b.2.getD i 0 := by
  simp only [blocksOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at h
  refine blocksMem_held hb (fun b' hb' hne => ?_) (h b hb).1
  rcases (h b hb).2 b' hb' with e | e
  · exact absurd e.symm hne
  · exact Region.disjoint_of_sep e

end VG
