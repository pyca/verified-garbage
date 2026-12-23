module

public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEnc

/-!
# ML-KEM on x86-64: the contract of `vg_mlkem*_kpke_keygen`

`kpkeKgK`, which the code with AVX2 (`KgAvx2.lean`) and with AVX-512
(`Kg512.lean`) meets, and the facts of its precondition by name (`EPz`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- `vg_mlkem*_kpke_keygen(ek = rdi, dk = rsi, a = rdx, se = rcx, scratch = r8)` of the parameter set `L`,
with `z` bytes of `scratch`. -/
def kpkeKgKz (z : Nat) (L : Kem) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdx, 512 * (L.k * L.k)⟩] ∧
    s.wr = [⟨s.gpr .rdi, 384 * L.k⟩, ⟨s.gpr .rsi, 384 * L.k⟩, ⟨s.gpr .rcx, 1024 * L.k⟩, ⟨s.gpr .r8, z⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 384 * L.k⟩ ⟨s.gpr .rsi, 384 * L.k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 384 * L.k⟩ ⟨s.gpr .rdx, 512 * (L.k * L.k)⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 384 * L.k⟩ ⟨s.gpr .rcx, 1024 * L.k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 384 * L.k⟩ ⟨s.gpr .r8, z⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 384 * L.k⟩ ⟨s.gpr .rdx, 512 * (L.k * L.k)⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 384 * L.k⟩ ⟨s.gpr .rcx, 1024 * L.k⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 384 * L.k⟩ ⟨s.gpr .r8, z⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 512 * (L.k * L.k)⟩ ⟨s.gpr .rcx, 1024 * L.k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 512 * (L.k * L.k)⟩ ⟨s.gpr .r8, z⟩ ∧
    Region.Disjoint ⟨s.gpr .rcx, 1024 * L.k⟩ ⟨s.gpr .r8, z⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 384 * L.k⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 384 * L.k⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, 512 * (L.k * L.k)⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, 1024 * L.k⟩ ∧
    (retR s).Disjoint ⟨s.gpr .r8, z⟩ ∧
    (s.gpr .rdi).toNat + 384 * L.k ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + 384 * L.k ≤ 2 ^ 64 ∧
    (s.gpr .rdx).toNat + 512 * (L.k * L.k) ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 1024 * L.k ≤ 2 ^ 64 ∧
    (s.gpr .r8).toNat + z ≤ 2 ^ 64 ∧
    VecReducedW 16 s.mem (s.gpr .rdx) (L.k * L.k) ∧ VecReducedW 16 s.mem (s.gpr .rcx) (2 * L.k)
  post s s' :=
    let ŝ := (vecAtW 16 s.mem (s.gpr .rcx) L.k).map ntt
    let ê := (vecAtW 16 s.mem (s.gpr .rcx + BitVec.ofNat 64 (512 * L.k)) L.k).map ntt
    bytesAt s'.mem (s.gpr .rdi) (384 * L.k) = encodeVec (addVec (mulMatVec (matAtW 16 s.mem (s.gpr .rdx) L.k) ŝ) ê) ∧
      bytesAt s'.mem (s.gpr .rsi) (384 * L.k) = encodeVec ŝ
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `kpkeKgKz` with the working space that the parameter set's layout gives it (`Kem.zl`). -/
abbrev kpkeKgK (L : Kem) : Contract isa := kpkeKgKz L.zl L

namespace KpkeKg

open KpkeEnc (flatMap_congr list_eq_map_getD bytesAt_cat off_add)

/-- The facts of the precondition, by name. -/
structure EPz (z : Nat) (L : Kem) (σ : State) : Prop where
  rd : σ.rd = [⟨σ.gpr .rdx, 512 * (L.k * L.k)⟩]
  wr : σ.wr = [⟨σ.gpr .rdi, 384 * L.k⟩, ⟨σ.gpr .rsi, 384 * L.k⟩, ⟨σ.gpr .rcx, 1024 * L.k⟩, ⟨σ.gpr .r8, z⟩]
  cD : Region.Disjoint ⟨σ.gpr .rdi, 384 * L.k⟩ ⟨σ.gpr .rsi, 384 * L.k⟩
  cA : Region.Disjoint ⟨σ.gpr .rdi, 384 * L.k⟩ ⟨σ.gpr .rdx, 512 * (L.k * L.k)⟩
  cS : Region.Disjoint ⟨σ.gpr .rdi, 384 * L.k⟩ ⟨σ.gpr .rcx, 1024 * L.k⟩
  cX : Region.Disjoint ⟨σ.gpr .rdi, 384 * L.k⟩ ⟨σ.gpr .r8, z⟩
  dA : Region.Disjoint ⟨σ.gpr .rsi, 384 * L.k⟩ ⟨σ.gpr .rdx, 512 * (L.k * L.k)⟩
  dS : Region.Disjoint ⟨σ.gpr .rsi, 384 * L.k⟩ ⟨σ.gpr .rcx, 1024 * L.k⟩
  dX : Region.Disjoint ⟨σ.gpr .rsi, 384 * L.k⟩ ⟨σ.gpr .r8, z⟩
  aS : Region.Disjoint ⟨σ.gpr .rdx, 512 * (L.k * L.k)⟩ ⟨σ.gpr .rcx, 1024 * L.k⟩
  aX : Region.Disjoint ⟨σ.gpr .rdx, 512 * (L.k * L.k)⟩ ⟨σ.gpr .r8, z⟩
  sX : Region.Disjoint ⟨σ.gpr .rcx, 1024 * L.k⟩ ⟨σ.gpr .r8, z⟩
  xC : (retR σ).Disjoint ⟨σ.gpr .rdi, 384 * L.k⟩
  xD : (retR σ).Disjoint ⟨σ.gpr .rsi, 384 * L.k⟩
  xA : (retR σ).Disjoint ⟨σ.gpr .rdx, 512 * (L.k * L.k)⟩
  xS : (retR σ).Disjoint ⟨σ.gpr .rcx, 1024 * L.k⟩
  xX : (retR σ).Disjoint ⟨σ.gpr .r8, z⟩
  nC : (σ.gpr .rdi).toNat + 384 * L.k ≤ 2 ^ 64
  nD : (σ.gpr .rsi).toNat + 384 * L.k ≤ 2 ^ 64
  nA : (σ.gpr .rdx).toNat + 512 * (L.k * L.k) ≤ 2 ^ 64
  nS : (σ.gpr .rcx).toNat + 1024 * L.k ≤ 2 ^ 64
  nX : (σ.gpr .r8).toNat + z ≤ 2 ^ 64
  redA : VecReducedW 16 σ.mem (σ.gpr .rdx) (L.k * L.k)
  redS : VecReducedW 16 σ.mem (σ.gpr .rcx) (2 * L.k)

theorem ep {z : Nat} {L : Kem} {σ : State} (hp : (kpkeKgKz z L).pre σ) : EPz z L σ :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23⟩ := hp
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩

end KpkeKg

end VG.Proof.MlKem.X86_64
