module

public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.InverseTable
public import VerifiedGarbage.Proof.MlDsa.MontgomeryContract
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Lit

/-! ## From `InverseSat.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

def inverseSat : State where
  gpr r := if r=.x0 then 4096 else if r=.x1 then 8192 else 0
  sp := 131072
  syms _ := 65536
  mem := constMem 65536 expandedWords
  rd := [⟨65536,3904⟩]
  wr := [⟨4096,1024⟩,⟨8192,1024⟩]

theorem inverseSat_held : ∀ i<488,
    inverseSat.mem.readW (65536+BitVec.ofNat 64 (8*i)) 64=expandedWords.getD i 0 := by
  intro i hi
  dsimp only [inverseSat]
  exact constMem_held 65536 expandedWords (by rw [InverseTable.expandedWords_length]; decide)
    i (by rw [InverseTable.expandedWords_length]; exact hi)

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ## From `InverseSpecPre.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Inverse

theorem inverseConsts_eq : inverseConsts=[("VG_MLDSA_INV_FOLDED",expandedWords)] := rfl

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end
