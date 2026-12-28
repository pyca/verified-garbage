module

public import VerifiedGarbage.Spec.Ecdsa.P521
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdsa.Contract
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.Omega

/-! ### `Ecdsa.AArch64.P521.Tables`, which this module and modules that import it used -/

section

/-!
# ECDSA over P-521 on AArch64: the comb's tables in a static

What the contracts of the functions that run the comb say of its tables
(`TblHeld`): held at the address of the static `p521Compact.tsym`, not wrapping
around, and apart from the writable regions; their length
(`p521_combWords_length`, from the tables' shape alone); and a memory
holding them, for the contracts' witnesses (`satMem`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P521

open VG VG.AArch64
open VG.Impl.Ecdsa.AArch64 (p521Compact)

/-- The comb's tables at the static `p521Compact.tsym`, held, not wrapping around, and
apart from the regions `wr`. -/
def TblHeld (s : State) (wr : List Region) : Prop :=
  (∀ i < p521Compact.combWords.length,
    s.mem.readW (s.syms p521Compact.tsym + BitVec.ofNat 64 (8 * i)) 64 = p521Compact.combWords.getD i 0) ∧
  (s.syms p521Compact.tsym).toNat + 8 * p521Compact.combWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms p521Compact.tsym, 8 * p521Compact.combWords.length⟩ r

theorem p521_combConsts : p521Compact.combConsts = [(p521Compact.tsym, p521Compact.combWords)] := rfl

theorem p521_tbl_len : Impl.P521.hcomb5.length = 15 := rfl

/-- Every table has 64 points (checked by `List.all`, which walks the tables
once, rather than by `getD` at each index). -/
theorem p521_tbl_lenH : ∀ j < 15, (Impl.P521.hcomb5.getD j []).length = 64 := by
  have h := List.all_eq_true.mp (show Impl.P521.hcomb5.all (·.length == 64) = true by decide +kernel)
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (p521_tbl_len ▸ hj), Option.getD_some]
  exact beq_iff_eq.mp (h _ (List.getElem_mem _))

theorem limbs58_length (v : Nat) : (Impl.Ecdsa.AArch64.limbs58 v).length = 9 := by
  simp [Impl.Ecdsa.AArch64.limbs58]

/-- The limbs of the table: `15 · 64 · 18` words. -/
theorem p521LimbWords_length : Impl.Ecdsa.AArch64.p521LimbWords.length = 17280 := by
  unfold Impl.Ecdsa.AArch64.p521LimbWords
  rw [Proof.Weierstrass.length_flatMap_uniform _ (64 * 18) _ (fun t ht => by
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht
    have := p521_tbl_lenH j' (by rw [p521_tbl_len] at hj'; exact hj')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at this
    rw [Proof.Weierstrass.length_flatMap_uniform _ 18 _ fun xy _ => by
      rw [List.length_append, limbs58_length, limbs58_length], this]), p521_tbl_len]

/-- `p521Compact.combWords`, the table's limbs, has `15 · 64 · 18` words. -/
theorem p521_combWords_length : p521Compact.combWords.length = 17280 := p521LimbWords_length

/-- The memory of the contracts' witnesses: the tables at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
tables). -/
@[irreducible] def satMem : Mem := constMem 0x100000 p521Compact.combWords

theorem satMem_held : ∀ i < p521Compact.combWords.length,
    satMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p521Compact.combWords.getD i 0 := by
  unfold satMem
  exact constMem_held _ _ (by rw [p521_combWords_length]; omega_using [])

end VG.Proof.Ecdsa.AArch64.P521

end

end

/-!
# ECDSA over P-521 on AArch64: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.P521.inst` for AArch64, under the
calling convention with the comb's tables (`Abi.withConsts p521Compact.combConsts`),
by name: `vg_ecdsa_p521_sign(out = x0, d = x1, digest = x2, k = x3,
scratch = x4)`, the result in `w0`, and the tables at the address of the
static `p521Compact.tsym`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P521

open VG VG.AArch64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.AArch64 (p521Compact)

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.P521.curve (ofBytes (bytesAt m d 66)) (hashToInt Spec.P521.curve (bytesAt m digest 66))
    (ofBytes (bytesAt m k 66))

def signAArch64 : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 132⟩
    let d : Region := ⟨s.gpr .x1, 66⟩
    let digest : Region := ⟨s.gpr .x2, 66⟩
    let k : Region := ⟨s.gpr .x3, 66⟩
    let scratch : Region := ⟨s.gpr .x4, 5952⟩
    s.rd = [d, digest, k, ⟨s.syms p521Compact.tsym, 8 * p521Compact.combWords.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      (s.gpr .x0).toNat + 132 ≤ 2 ^ 64 ∧ (s.gpr .x4).toNat + 5952 ≤ 2 ^ 64 ∧ TblHeld s [out, scratch]
  post s s' :=
    match sig s.mem (s.gpr .x1) (s.gpr .x2) (s.gpr .x3) with
    | some rs => (s'.gpr .x0).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .x0) 132 = encode Spec.P521.curve rs
    | none => (s'.gpr .x0).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .x0) 132 = List.replicate 132 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp ∧
    s₁.syms p521Compact.tsym = s₂.syms p521Compact.tsym

end VG.Proof.Ecdsa.AArch64.P521
