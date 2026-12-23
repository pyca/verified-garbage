module

public import VerifiedGarbage.Proof.MlKem.X86_64.DcDec
public import VerifiedGarbage.Impl.MlKem.X86_64.Kpke16
public import VerifiedGarbage.Proof.MlKem.X86_64.EncBase

/-!
# ML-KEM on x86-64: the contract of `vg_mlkem*_kpke_decrypt`

`kpkeDecK`, which the code with AVX2 (`DecAvx2.lean`) and with AVX-512
(`Dec512.lean`) meets.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- `vg_mlkem*_kpke_decrypt(m = rdi, s = rsi, ct = rdx, scratch = rcx)` of the parameter set `L`,
with `z` bytes of `scratch`. -/
def kpkeDecKz (z : Nat) (L : Kem) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 384 * L.k⟩, ⟨s.gpr .rdx, L.ctLen⟩] ∧ s.wr = [⟨s.gpr .rdi, 32⟩, ⟨s.gpr .rcx, z⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 32⟩ ⟨s.gpr .rsi, 384 * L.k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 32⟩ ⟨s.gpr .rdx, L.ctLen⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 32⟩ ⟨s.gpr .rcx, z⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 384 * L.k⟩ ⟨s.gpr .rcx, z⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, L.ctLen⟩ ⟨s.gpr .rcx, z⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 32⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 384 * L.k⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, L.ctLen⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, z⟩ ∧
    (s.gpr .rdi).toNat + 32 ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + 384 * L.k ≤ 2 ^ 64 ∧
    (s.gpr .rdx).toNat + L.ctLen ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + z ≤ 2 ^ 64
  post s s' := bytesAt s'.mem (s.gpr .rdi) 32 =
    kpkeDecrypt L.p (bytesAt s.mem (s.gpr .rsi) (384 * L.k)) (bytesAt s.mem (s.gpr .rdx) L.ctLen)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `kpkeDecKz` with the working space that the parameter set's layout gives it (`Kem.zl`). -/
abbrev kpkeDecK (L : Kem) : Contract isa := kpkeDecKz L.zl L

end VG.Proof.MlKem.X86_64
