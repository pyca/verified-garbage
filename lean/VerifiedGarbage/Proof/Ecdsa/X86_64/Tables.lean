module

public import VerifiedGarbage.Impl.Ecdsa.P256.X86_64
public import VerifiedGarbage.Impl.P256.CombTable7
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Sig
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.TCombWords


/-!
# P256: the shape of the 7-bit comb's tables

`p256Comb7` has 37 tables of 64 points: what `tcombWords_length` needs to count
the words of the tables in memory, on every target. Proven once here, with no
target: the kernel walks every table (a second for P-521's), which each
target's proof would otherwise repeat.
-/

@[expose] public section

namespace VG.Proof.P256

open VG.Impl.P256 (p256Comb7)

theorem p256Comb7_length : p256Comb7.length = 37 := by decide +kernel

/-- Every table has 64 points (checked by `List.all`, which walks the tables
once, rather than by `getD` at each index). -/
theorem p256Comb7_rows : ∀ j < 37, (p256Comb7.getD j []).length = 64 := by
  have h := List.all_eq_true.mp (show p256Comb7.all (·.length == 64) = true by decide +kernel)
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (p256Comb7_length ▸ hj), Option.getD_some]
  exact beq_iff_eq.mp (h _ (List.getElem_mem _))

end VG.Proof.P256

end

/-!
# ECDSA over P-256 on x86-64: the comb's tables in a static

What the contracts of the functions that run the comb say of its tables
(`TblHeld`): held at the address of the static `VG_P256_COMB`, not wrapping
around, and apart from the writable regions and the return address; their
length (`p256W_length`, from the tables' shape alone); and a memory holding
them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64
open VG.Impl.Ecdsa.X86_64 (p256 CombData)

/-- P-256's comb. -/
abbrev p256d : CombData := ⟨7, Impl.P256.p256Comb7, Impl.P256.p256Comb7Start, "VG_P256_COMB", true, true⟩

/-- The words of P-256's tables. -/
abbrev p256W : List (BitVec 64) := p256.combWords p256d

theorem p256_combConsts : p256.combConsts = [("VG_P256_COMB", p256W)] := rfl

/-- The comb's tables at the static `VG_P256_COMB`, held, not wrapping around,
and apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < p256W.length, s.mem.readW (s.syms "VG_P256_COMB" + BitVec.ofNat 64 (8 * i)) 64 = p256W.getD i 0) ∧
  (s.syms "VG_P256_COMB").toNat + 8 * p256W.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P256_COMB", 8 * p256W.length⟩ r

theorem p256_tbl_len : Impl.P256.p256Comb7.length = 37 :=
  Proof.P256.p256Comb7_length

theorem p256_tbl_lenH : ∀ j < 37, (Impl.P256.p256Comb7.getD j []).length = 64 :=
  Proof.P256.p256Comb7_rows

/-- `p256W` has `37 · 64 · 8` words. -/
theorem p256W_length : p256W.length = 18944 :=
  (Proof.Weierstrass.tcombWords_length (n := p256.n) (R := p256.R) (p := p256.C.p)
    (H := 64) (tbl := Impl.P256.p256Comb7) p256_tbl_len p256_tbl_lenH).trans rfl

theorem constRegions_single (f : String → BitVec 64) (n : String) (w : List (BitVec 64)) :
    Abi.constRegions f [(n, w)] = [⟨f n, 8 * w.length⟩] := rfl

/-- The tables' region, `8 · 18944` bytes at the static's address. The proofs
rewrite with this rather than unfold `Abi.constRegions`: the kernel evaluates
closed arithmetic such as `8 * p256W.length` when it compares two forms of
it, which would build the tables' 18944 words. -/
theorem p256_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P256_COMB", p256W)] = [⟨f "VG_P256_COMB", 151552⟩] := by
  rw [constRegions_single, p256W_length]

/-- The memory of the contracts' witnesses: the tables at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem 0x100000 p256W

theorem satMem_held : ∀ i < p256W.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p256W.getD i 0 := by
  unfold satMem
  exact constMem_held _ _ (by rw [p256W_length]; omega_using [])

end VG.Proof.Ecdsa.X86_64
