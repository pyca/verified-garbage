module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kpke16
public import VerifiedGarbage.Proof.MlKem.X86_64.EncBase
public import VerifiedGarbage.Proof.MlKem.X86_64.DcDec
public import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
public import VerifiedGarbage.Proof.MlKem.X86_64.VMem
public import VerifiedGarbage.Proof.MlKem.Kpke16Contract
public import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
public import VerifiedGarbage.Impl.MlKem.X86_64.Arith
public import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2
public import VerifiedGarbage.Proof.Framework.X86_64.LaneSse

/-!
# ML-KEM on x86-64: the contract of `vg_mlkem*_kpke_encrypt`

`kpkeEncK`, which the code with AVX2 (`EncAvx2.lean`) and with AVX-512
(`Enc512.lean`) meets, the facts of its precondition by name (`EPz`), and the
ciphertext from its pieces (`ct_eq`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- The ciphertext of `K-PKE.Encrypt` of the inputs in `m`. -/
def encCt (L : Kem) (m : Mem) (a t r msg : Addr) : List Byte :=
  let tHat := decodeVec L.k (bytesAt m t (384 * L.k))
  let ŷ := (vecAtW 16 m r L.k).map ntt
  let e₁ := vecAtW 16 m (r + BitVec.ofNat 64 (512 * L.k)) L.k
  let e₂ := polyAtW 16 m (r + BitVec.ofNat 64 (1024 * L.k))
  let u := addVec ((mulMatTVec L.k (matAtW 16 m a L.k) ŷ).map nttInv) e₁
  let μ := decodeDecompress 1 (bytesAt m msg 32)
  let v := add (add (nttInv (dot tHat ŷ)) e₂) μ
  u.flatMap (compressEncode L.du) ++ compressEncode L.dv v

/-- `vg_mlkem*_kpke_encrypt(ct = rdi, a = rsi, t = rdx, r = rcx, m = r8, scratch = r9)` of the
parameter set `L`. -/
def kpkeEncKz (z : Nat) (L : Kem) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 512 * (L.k * L.k)⟩, ⟨s.gpr .rdx, 384 * L.k⟩, ⟨s.gpr .r8, 32⟩] ∧
    s.wr = [⟨s.gpr .rdi, L.ctLen⟩, ⟨s.gpr .rcx, 512 * (2 * L.k + 1)⟩, ⟨s.gpr .r9, z⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, L.ctLen⟩ ⟨s.gpr .rsi, 512 * (L.k * L.k)⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, L.ctLen⟩ ⟨s.gpr .rdx, 384 * L.k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, L.ctLen⟩ ⟨s.gpr .rcx, 512 * (2 * L.k + 1)⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, L.ctLen⟩ ⟨s.gpr .r8, 32⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, L.ctLen⟩ ⟨s.gpr .r9, z⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 512 * (L.k * L.k)⟩ ⟨s.gpr .rcx, 512 * (2 * L.k + 1)⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 512 * (L.k * L.k)⟩ ⟨s.gpr .r9, z⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 384 * L.k⟩ ⟨s.gpr .rcx, 512 * (2 * L.k + 1)⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 384 * L.k⟩ ⟨s.gpr .r9, z⟩ ∧
    Region.Disjoint ⟨s.gpr .rcx, 512 * (2 * L.k + 1)⟩ ⟨s.gpr .r8, 32⟩ ∧
    Region.Disjoint ⟨s.gpr .rcx, 512 * (2 * L.k + 1)⟩ ⟨s.gpr .r9, z⟩ ∧
    Region.Disjoint ⟨s.gpr .r8, 32⟩ ⟨s.gpr .r9, z⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, L.ctLen⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 512 * (L.k * L.k)⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, 384 * L.k⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, 512 * (2 * L.k + 1)⟩ ∧
    (retR s).Disjoint ⟨s.gpr .r8, 32⟩ ∧ (retR s).Disjoint ⟨s.gpr .r9, z⟩ ∧
    (s.gpr .rdi).toNat + L.ctLen ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + 512 * (L.k * L.k) ≤ 2 ^ 64 ∧
    (s.gpr .rdx).toNat + 384 * L.k ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + 512 * (2 * L.k + 1) ≤ 2 ^ 64 ∧
    (s.gpr .r8).toNat + 32 ≤ 2 ^ 64 ∧ (s.gpr .r9).toNat + z ≤ 2 ^ 64 ∧
    VecReducedW 16 s.mem (s.gpr .rsi) (L.k * L.k) ∧ VecReducedW 16 s.mem (s.gpr .rcx) (2 * L.k + 1)
  post s s' := bytesAt s'.mem (s.gpr .rdi) L.ctLen =
    encCt L s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) (s.gpr .r8)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `kpkeEncKz` with the working space that the parameter set's layout gives it (`Kem.zl`). -/
abbrev kpkeEncK (L : Kem) : Contract isa := kpkeEncKz L.zl L

namespace KpkeEnc

/-- The facts of the precondition, by name. -/
structure EPz (z : Nat) (L : Kem) (σ : State) : Prop where
  rd : σ.rd = [⟨σ.gpr .rsi, 512 * (L.k * L.k)⟩, ⟨σ.gpr .rdx, 384 * L.k⟩, ⟨σ.gpr .r8, 32⟩]
  wr : σ.wr = [⟨σ.gpr .rdi, L.ctLen⟩, ⟨σ.gpr .rcx, 512 * (2 * L.k + 1)⟩, ⟨σ.gpr .r9, z⟩]
  cA : Region.Disjoint ⟨σ.gpr .rdi, L.ctLen⟩ ⟨σ.gpr .rsi, 512 * (L.k * L.k)⟩
  cT : Region.Disjoint ⟨σ.gpr .rdi, L.ctLen⟩ ⟨σ.gpr .rdx, 384 * L.k⟩
  cR : Region.Disjoint ⟨σ.gpr .rdi, L.ctLen⟩ ⟨σ.gpr .rcx, 512 * (2 * L.k + 1)⟩
  cM : Region.Disjoint ⟨σ.gpr .rdi, L.ctLen⟩ ⟨σ.gpr .r8, 32⟩
  cS : Region.Disjoint ⟨σ.gpr .rdi, L.ctLen⟩ ⟨σ.gpr .r9, z⟩
  aR : Region.Disjoint ⟨σ.gpr .rsi, 512 * (L.k * L.k)⟩ ⟨σ.gpr .rcx, 512 * (2 * L.k + 1)⟩
  aS : Region.Disjoint ⟨σ.gpr .rsi, 512 * (L.k * L.k)⟩ ⟨σ.gpr .r9, z⟩
  tR : Region.Disjoint ⟨σ.gpr .rdx, 384 * L.k⟩ ⟨σ.gpr .rcx, 512 * (2 * L.k + 1)⟩
  tS : Region.Disjoint ⟨σ.gpr .rdx, 384 * L.k⟩ ⟨σ.gpr .r9, z⟩
  rM : Region.Disjoint ⟨σ.gpr .rcx, 512 * (2 * L.k + 1)⟩ ⟨σ.gpr .r8, 32⟩
  rS : Region.Disjoint ⟨σ.gpr .rcx, 512 * (2 * L.k + 1)⟩ ⟨σ.gpr .r9, z⟩
  mS : Region.Disjoint ⟨σ.gpr .r8, 32⟩ ⟨σ.gpr .r9, z⟩
  xC : (retR σ).Disjoint ⟨σ.gpr .rdi, L.ctLen⟩
  xA : (retR σ).Disjoint ⟨σ.gpr .rsi, 512 * (L.k * L.k)⟩
  xT : (retR σ).Disjoint ⟨σ.gpr .rdx, 384 * L.k⟩
  xR : (retR σ).Disjoint ⟨σ.gpr .rcx, 512 * (2 * L.k + 1)⟩
  xM : (retR σ).Disjoint ⟨σ.gpr .r8, 32⟩
  xS : (retR σ).Disjoint ⟨σ.gpr .r9, z⟩
  nC : (σ.gpr .rdi).toNat + L.ctLen ≤ 2 ^ 64
  nA : (σ.gpr .rsi).toNat + 512 * (L.k * L.k) ≤ 2 ^ 64
  nT : (σ.gpr .rdx).toNat + 384 * L.k ≤ 2 ^ 64
  nR : (σ.gpr .rcx).toNat + 512 * (2 * L.k + 1) ≤ 2 ^ 64
  nM : (σ.gpr .r8).toNat + 32 ≤ 2 ^ 64
  nS : (σ.gpr .r9).toNat + z ≤ 2 ^ 64
  redA : VecReducedW 16 σ.mem (σ.gpr .rsi) (L.k * L.k)
  redR : VecReducedW 16 σ.mem (σ.gpr .rcx) (2 * L.k + 1)

theorem ep {z : Nat} {L : Kem} {σ : State} (hp : (kpkeEncKz z L).pre σ) : EPz z L σ :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25, h26, h27⟩ := hp
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27⟩

/-! ## `t̂` and `y` -/

/-- The bytes of `t̂`. -/
abbrev tB (L : Kem) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdx) (384 * L.k)

/-- `y[j]`, `e₁[i]` (`j = k + i`) and `e₂` (`j = 2k`), as on entry. -/
abbrev rW (σ : State) (j : Nat) : Poly := polyAtW 16 σ.mem (σ.gpr .rcx + BitVec.ofNat 64 (512 * j))

/-! ## The products -/

/-- `ŷ`, from `y` on entry. -/
abbrev yHat (L : Kem) (σ : State) : List Poly := (vecAtW 16 σ.mem (σ.gpr .rcx) L.k).map ntt

/-- `NTT⁻¹(Â^⊺ ∘ ŷ)` and `NTT⁻¹(t̂^⊺ ∘ ŷ)`, from the inputs on entry. -/
abbrev prods (L : Kem) (σ : State) : List Poly :=
  ((mulMatTVec L.k (matAtW 16 σ.mem (σ.gpr .rsi) L.k) (yHat L σ)).map nttInv) ++
    [nttInv (dot (decodeVec L.k (tB L σ)) (yHat L σ))]

theorem off_add (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-! ## `u` and `v` -/

/-- `k` consecutive pieces of `c` bytes. -/
theorem bytesAt_cat (m : Mem) (p : Addr) (c : Nat) (f : Nat → List Byte) :
    ∀ k, (∀ i < k, bytesAt m (p + BitVec.ofNat 64 (c * i)) c = f i) → bytesAt m p (c * k) = (List.range k).flatMap f
  | 0, _ => rfl
  | k + 1, h => by
    rw [Nat.mul_succ, bytesAt_add, bytesAt_cat m p c f k fun i hi => h i (by omega_arith), h k (by omega_arith),
      List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem list_eq_map_getD {X : List Poly} {k : Nat} (h : X.length = k) :
    X = (List.range k).map fun i => X.getD i zero := by
  subst h
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- The ciphertext, from its pieces. -/
theorem ct_eq {L : Kem} {σ : State} {m : Mem}
    (hu : ∀ i < L.k, bytesAt m (σ.gpr .rdi + BitVec.ofNat 64 (32 * L.du * i)) (32 * L.du) =
      compressEncode L.du (add ((prods L σ).getD i zero) (rW σ (L.k + i))))
    (hv : bytesAt m (σ.gpr .rdi + BitVec.ofNat 64 (32 * L.du * L.k)) (32 * L.dv) =
      compressEncode L.dv (add (add ((prods L σ).getD L.k zero) (rW σ (2 * L.k)))
        (decodeDecompress 1 (bytesAt σ.mem (σ.gpr .r8) 32)))) :
    bytesAt m (σ.gpr .rdi) L.ctLen = encCt L σ.mem (σ.gpr .rsi) (σ.gpr .rdx) (σ.gpr .rcx) (σ.gpr .r8) := by
  obtain hX : ((mulMatTVec L.k (matAtW 16 σ.mem (σ.gpr .rsi) L.k) (yHat L σ)).map nttInv).length = L.k := by
    simp [mulMatTVec]
  obtain hP : ∀ i < L.k, (prods L σ).getD i zero =
      ((mulMatTVec L.k (matAtW 16 σ.mem (σ.gpr .rsi) L.k) (yHat L σ)).map nttInv).getD i zero := fun i hi => by
    simp only [prods, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hX]; exact hi)]
  obtain hPk : (prods L σ).getD L.k zero = nttInv (dot (decodeVec L.k (tB L σ)) (yHat L σ)) := by
    rw [prods, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hX]), hX, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  rw [show L.ctLen = 32 * L.du * L.k + 32 * L.dv by
      simp only [Kem.ctLen, Params.ctLen, Kem.du, Kem.dv, Kem.k]; rw [Nat.mul_add, Nat.mul_assoc],
    bytesAt_add, hv, hPk, bytesAt_cat m _ (32 * L.du) _ L.k hu]
  simp only [encCt]
  rw [list_eq_map_getD hX, vecAtW, KPke.addVec_map, List.flatMap_map]
  refine congr (congrArg HAppend.hAppend (flatMap_congr fun i hi => ?_)) ?_
  · rw [hP i (List.mem_range.mp hi), rW, off_add, show 512 * L.k + 32 * 16 * i = 512 * (L.k + i) by omega_arith]
  · rw [rW, show 512 * (2 * L.k) = 1024 * L.k by omega_arith]

end KpkeEnc

end VG.Proof.MlKem.X86_64
