module

public import VerifiedGarbage.Impl.MlKem.X86_64.KpkeKgRows
public import VerifiedGarbage.Impl.MlKem.X86_64.Kem
public import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk

/-!
# ML-KEM on x86-64: the contracts of K-PKE key generation a row at a time

The contracts of `vg_mlkem*_kpke_keygen_row` and `vg_mlkem*_kpke_keygen_ntt`
(`kgRowK`, `kgNttK`), for any way of keeping `ŝ` and `ê` between them
(`KgRep`), and the facts of the second's precondition by name (`EP`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open DecMul (in_c)
open EncMul (hiR sub_hi)

/-- How the two functions of K-PKE key generation a row at a time keep the polynomials of `ŝ` (`S`) and `ê` (`E`), 1024 bytes each. -/
structure KgRep where
  S : Mem → Addr → Poly → Prop
  E : Mem → Addr → Poly → Prop
  congS : ∀ {m m' : Mem} {p : Addr} {f : Poly}, (∀ i < 1024, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) → S m p f → S m' p f
  congE : ∀ {m m' : Mem} {p : Addr} {f : Poly}, (∀ i < 1024, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) → E m p f → E m' p f

/-- `vg_mlkem*_kpke_keygen_row(ek = rdi, a = rsi, s = rdx, e = rcx, scratch = r8)` of rank `k`. -/
def kgRowK (V : KgRep) (k : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 512 * k⟩, ⟨s.gpr .rdx, 1024 * k⟩] ∧
    s.wr = [⟨s.gpr .rdi, 384⟩, ⟨s.gpr .rcx, 1024⟩, ⟨s.gpr .r8, 4096⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 384⟩ ⟨s.gpr .rsi, 512 * k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 384⟩ ⟨s.gpr .rdx, 1024 * k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 384⟩ (⟨s.gpr .rcx, 1024⟩) ∧
    Region.Disjoint ⟨s.gpr .rdi, 384⟩ (⟨s.gpr .r8, 4096⟩) ∧
    Region.Disjoint ⟨s.gpr .rsi, 512 * k⟩ (⟨s.gpr .rcx, 1024⟩) ∧
    Region.Disjoint ⟨s.gpr .rsi, 512 * k⟩ (⟨s.gpr .r8, 4096⟩) ∧
    Region.Disjoint ⟨s.gpr .rdx, 1024 * k⟩ (⟨s.gpr .rcx, 1024⟩) ∧
    Region.Disjoint ⟨s.gpr .rdx, 1024 * k⟩ (⟨s.gpr .r8, 4096⟩) ∧
    Region.Disjoint (⟨s.gpr .rcx, 1024⟩) (⟨s.gpr .r8, 4096⟩) ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 384⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 512 * k⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, 1024 * k⟩ ∧ (retR s).Disjoint (⟨s.gpr .rcx, 1024⟩) ∧
    (retR s).Disjoint (⟨s.gpr .r8, 4096⟩) ∧
    (s.gpr .rdi).toNat + 384 ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + 512 * k ≤ 2 ^ 64 ∧
    (s.gpr .rdx).toNat + 1024 * k ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 1024 ≤ 2 ^ 64 ∧
    (s.gpr .r8).toNat + 4096 ≤ 2 ^ 64 ∧
    VecReducedW 16 s.mem (s.gpr .rsi) k ∧ (∃ f : Nat → Poly, ∀ j < k, V.S s.mem (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) (f j)) ∧
    ∃ g, V.E s.mem (s.gpr .rcx) g
  post s s' := ∀ (f : Nat → Poly) (g : Poly), (∀ j < k, V.S s.mem (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) (f j)) → V.E s.mem (s.gpr .rcx) g →
    bytesAt s'.mem (s.gpr .rdi) 384 = encode12 (add (dot (vecAtW 16 s.mem (s.gpr .rsi) k) ((List.range k).map f)) g)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `vg_mlkem*_kpke_keygen_ntt(dk = rdi, s = rsi, e = rdx, se = rcx, scratch = r8)` of rank `k`. -/
def kgNttK (V : KgRep) (k : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rcx, 1024 * k⟩] ∧
    s.wr = [⟨s.gpr .rdi, 384 * k⟩, ⟨s.gpr .rsi, 1024 * k⟩, ⟨s.gpr .rdx, 1024 * k⟩, ⟨s.gpr .r8, 4096⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 384 * k⟩ ⟨s.gpr .rsi, 1024 * k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 384 * k⟩ ⟨s.gpr .rdx, 1024 * k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 384 * k⟩ ⟨s.gpr .rcx, 1024 * k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, 384 * k⟩ ⟨s.gpr .r8, 4096⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 1024 * k⟩ ⟨s.gpr .rdx, 1024 * k⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 1024 * k⟩ ⟨s.gpr .rcx, 1024 * k⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 1024 * k⟩ ⟨s.gpr .r8, 4096⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 1024 * k⟩ ⟨s.gpr .rcx, 1024 * k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 1024 * k⟩ ⟨s.gpr .r8, 4096⟩ ∧
    Region.Disjoint ⟨s.gpr .rcx, 1024 * k⟩ ⟨s.gpr .r8, 4096⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 384 * k⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 1024 * k⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, 1024 * k⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, 1024 * k⟩ ∧
    (retR s).Disjoint ⟨s.gpr .r8, 4096⟩ ∧
    (s.gpr .rdi).toNat + 384 * k ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + 1024 * k ≤ 2 ^ 64 ∧
    (s.gpr .rdx).toNat + 1024 * k ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 1024 * k ≤ 2 ^ 64 ∧
    (s.gpr .r8).toNat + 4096 ≤ 2 ^ 64 ∧
    VecReducedW 16 s.mem (s.gpr .rcx) (2 * k)
  post s s' :=
    (∀ j < k, V.S s'.mem (s.gpr .rsi + BitVec.ofNat 64 (1024 * j)) (ntt (polyAtW 16 s.mem (s.gpr .rcx + BitVec.ofNat 64 (512 * j))))) ∧
      (∀ j < k, V.E s'.mem (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) (ntt (polyAtW 16 s.mem (s.gpr .rcx + BitVec.ofNat 64 (512 * (k + j)))))) ∧
      bytesAt s'.mem (s.gpr .rdi) (384 * k) = encodeVec ((vecAtW 16 s.mem (s.gpr .rcx) k).map ntt)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

namespace KgNtt

/-- The facts of the precondition, by name. -/
structure EP (k : Nat) (σ : State) : Prop where
  rd : σ.rd = [⟨σ.gpr .rcx, 1024 * k⟩]
  wr : σ.wr = [⟨σ.gpr .rdi, 384 * k⟩, vR (σ.gpr .rsi) k, vR (σ.gpr .rdx) k, cR (σ.gpr .r8)]
  dS : Region.Disjoint ⟨σ.gpr .rdi, 384 * k⟩ (vR (σ.gpr .rsi) k)
  dE : Region.Disjoint ⟨σ.gpr .rdi, 384 * k⟩ (vR (σ.gpr .rdx) k)
  dR : Region.Disjoint ⟨σ.gpr .rdi, 384 * k⟩ ⟨σ.gpr .rcx, 1024 * k⟩
  dC : Region.Disjoint ⟨σ.gpr .rdi, 384 * k⟩ (cR (σ.gpr .r8))
  sE : Region.Disjoint (vR (σ.gpr .rsi) k) (vR (σ.gpr .rdx) k)
  sR : Region.Disjoint (vR (σ.gpr .rsi) k) ⟨σ.gpr .rcx, 1024 * k⟩
  sC : Region.Disjoint (vR (σ.gpr .rsi) k) (cR (σ.gpr .r8))
  eR : Region.Disjoint (vR (σ.gpr .rdx) k) ⟨σ.gpr .rcx, 1024 * k⟩
  eC : Region.Disjoint (vR (σ.gpr .rdx) k) (cR (σ.gpr .r8))
  rC : Region.Disjoint ⟨σ.gpr .rcx, 1024 * k⟩ (cR (σ.gpr .r8))
  xD : (retR σ).Disjoint ⟨σ.gpr .rdi, 384 * k⟩
  xS : (retR σ).Disjoint (vR (σ.gpr .rsi) k)
  xE : (retR σ).Disjoint (vR (σ.gpr .rdx) k)
  xR : (retR σ).Disjoint ⟨σ.gpr .rcx, 1024 * k⟩
  xC : (retR σ).Disjoint (cR (σ.gpr .r8))
  nD : (σ.gpr .rdi).toNat + 384 * k ≤ 2 ^ 64
  nS : (σ.gpr .rsi).toNat + 1024 * k ≤ 2 ^ 64
  nE : (σ.gpr .rdx).toNat + 1024 * k ≤ 2 ^ 64
  nR : (σ.gpr .rcx).toNat + 1024 * k ≤ 2 ^ 64
  nC : (σ.gpr .r8).toNat + 4096 ≤ 2 ^ 64
  red : VecReducedW 16 σ.mem (σ.gpr .rcx) (2 * k)

theorem ep {V : KgRep} {k : Nat} {σ : State} (hp : (kgNttK V k).pre σ) : EP k σ :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ := hp
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩

end KgNtt

end VG.Proof.MlKem.X86_64
