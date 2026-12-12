module

public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Impl.Ecdsa.P384.AArch64
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64.Cfg
import VerifiedGarbage.Proof.Framework.Omega

/-! ### `Ecdsa.AArch64.P384.Tables`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-384 on AArch64: the comb's tables in a static

What the contracts of the functions that run the comb say of its tables
(`TblHeld`): held at the address of the static `p384.tsym`, not wrapping
around, and apart from the writable regions; their length
(`p384_combWords_length`, from the tables' shape alone); and a memory
holding them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P384

open VG VG.AArch64
open VG.Impl.Ecdsa.AArch64 (p384)

/-- The comb's tables at the static `p384.tsym`, held, not wrapping around, and
apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < p384.combWords.length,
    s.mem.readW (s.syms p384.tsym + BitVec.ofNat 64 (8 * i)) 64 = p384.combWords.getD i 0) ∧
  (s.syms p384.tsym).toNat + 8 * p384.combWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms p384.tsym, 8 * p384.combWords.length⟩ r

theorem p384_combConsts : p384.combConsts = [(p384.tsym, p384.combWords)] := rfl

theorem hcomb5_length : Impl.P384.hcomb5.length = 11 := rfl

/-- Every table has 64 points (checked by `List.all`, which walks the tables
once, rather than by `getD` at each index). -/
theorem hcomb5_rows : ∀ j < 11, (Impl.P384.hcomb5.getD j []).length = 64 := by
  have h := List.all_eq_true.mp (show Impl.P384.hcomb5.all (·.length == 64) = true by decide +kernel)
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcomb5_length ▸ hj), Option.getD_some]
  exact beq_iff_eq.mp (h _ (List.getElem_mem _))

theorem p384_tbl_len : p384.tbl.length = 11 :=
  (List.length_map ..).trans ((List.length_map ..).trans rfl)

theorem getD_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) {e : β} (h : f d = e) : (l.map f).getD i e = f (l.getD i d) := by
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map, List.getD_eq_getElem?_getD]

/-- The table at `j` is comb `ord[j]`'s. -/
theorem p384_tbl_row {j : Nat} (hj : j < 11) : p384.tbl.getD j [] =
    (Impl.P384.hcomb5.getD (Impl.P384.AArch64.Comb.ord.getD j 0) []).map fun P =>
    (P.1 * Impl.Ecdsa.AArch64.p384RInv % Spec.P384.curve.p, P.2 * Impl.Ecdsa.AArch64.p384RInv % Spec.P384.curve.p) := by
  refine (getD_map _ _ _ _ List.map_nil).trans (congrArg _ ?_)
  have h' : j < Impl.P384.AArch64.Comb.ord.length := hj
  rw [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_eq_getElem h', Option.map_some, Option.getD_some,
    List.getD_eq_getElem?_getD (l := Impl.P384.AArch64.Comb.ord), List.getElem?_eq_getElem h', Option.getD_some]

theorem ord_lt : ∀ j < 11, Impl.P384.AArch64.Comb.ord.getD j 0 < 11 := by decide

theorem p384_tbl_lenH (j : Nat) (hj : j < 11) : (p384.tbl.getD j []).length = 64 := by
  rw [p384_tbl_row hj, List.length_map]
  exact hcomb5_rows _ (ord_lt j hj)

/-- `p384.combWords` has `11 · 64 · 12` words. -/
theorem p384_combWords_length : p384.combWords.length = 8448 :=
  (Proof.Weierstrass.tcombWords_length (n := p384.n) (R := p384.R) (p := p384.C.p)
    (H := 64) (tbl := p384.tbl) p384_tbl_len p384_tbl_lenH).trans rfl

/-- The memory of the contracts' witnesses: the tables at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem 0x100000 p384.combWords

theorem satMem_held : ∀ i < p384.combWords.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384.combWords.getD i 0 := by
  unfold satMem
  exact constMem_held _ _ (by rw [p384_combWords_length]; omega_using [])

end VG.Proof.Ecdsa.AArch64.P384

end

end

/-!
# ECDSA over P-384 on AArch64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.P384.inst` for AArch64, under the
calling convention with the comb's tables (`Abi.withConsts p384.combConsts`),
by name: `vg_ecdsa_p384_sign(out = x0, d = x1, digest = x2, k = x3,
scratch = x4)`, the result in `w0`, and the tables at the address of the
static `p384.tsym`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P384

open VG VG.AArch64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.AArch64 (p384)

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.P384.curve (ofBytes (bytesAt m d 48)) (hashToInt Spec.P384.curve (bytesAt m digest 48))
    (ofBytes (bytesAt m k 48))

def signAArch64 : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 96⟩
    let d : Region := ⟨s.gpr .x1, 48⟩
    let digest : Region := ⟨s.gpr .x2, 48⟩
    let k : Region := ⟨s.gpr .x3, 48⟩
    let scratch : Region := ⟨s.gpr .x4, 8192⟩
    s.rd = [d, digest, k, ⟨s.syms p384.tsym, 8 * p384.combWords.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      (s.gpr .x0).toNat + 96 ≤ 2 ^ 64 ∧ (s.gpr .x4).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld s [out, scratch]
  post s s' :=
    match sig s.mem (s.gpr .x1) (s.gpr .x2) (s.gpr .x3) with
    | some rs => (s'.gpr .x0).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .x0) 96 = encode Spec.P384.curve rs
    | none => (s'.gpr .x0).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .x0) 96 = List.replicate 96 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp ∧
    s₁.syms p384.tsym = s₂.syms p384.tsym

end VG.Proof.Ecdsa.AArch64.P384
