module

public import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
public import VerifiedGarbage.Proof.MlKem.X86_64.Enc16
public import VerifiedGarbage.Proof.MlKem.MatrixRead
public import VerifiedGarbage.Impl.MlKem.X86_64.Kem16
import VerifiedGarbage.Proof.MlKem.X86_64.EncTop
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM on x86-64: decapsulation with the matrix `Â` given after the key

What `kemDecapsMatL` (`DecapsLanes.lean`), the decapsulation with 16-bit
polynomials for a `dk` followed by `Â` and its flag 1, is proven against and
with: its contract `decapsKM` (`MatrixOf`, beside `decapsK`'s precondition
for `K.L.dkX` bytes after the key), and the re-encryption with the `Â` it
reads, its entries `a i j` sampled within the bound that `MatrixOf` gives
for every entry (`ea0_of`), which then re-encrypts as
`ML-KEM.Decaps_internal(dk, c)` does within that bound (`post_ofM`).
-/

-- separate module: only the decapsulation with the matrix given imports it

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- `decapsK L`, with the bytes after the key holding `Â` of its `ρ` and the
flag 1. -/
def decapsKM (L : Kem) : Contract isa :=
  { decapsK L with
    pre := fun s => (decapsK L).pre s ∧
      MatrixOf L.p (dkRho L.p (Decaps.dcDk L s)) (Decaps.dcTail L s) }

namespace DcMat

open Decaps Decaps16
open VG.Impl.MlKem.X86_64.Decaps (pro selectAt)

variable (K : Kem16)

/-- What the decapsulation with the matrix given needs of the layout. -/
structure DmWf : Prop extends Dc16Wf K where
  rest : Enc16.RestChks K (dcB K.L) (dcW K.L) (dckChk K.L) (.r13, 384 * K.L.k) (.r13, K.L.dkLen)
  tlA : Enc16.tailChkA K (dcB K.L) (dcW K.L) (dckChk K.L) (.r13, 384 * K.L.k) (sc K.oCT16) (.r13, K.L.dkLen) = true

variable {K}

/-- The matrix of `dk`. -/
abbrev dcMat (L : Kem) (σ : State) : Prop := MatrixOf L.p (dkRho L.p (dcDk L σ)) (dcTail L σ)

/-- `a i j` is `SampleNTT(ρ ‖ j ‖ i)` of the `ρ` of `dk`, within `iters`. -/
abbrev AOf (L : Kem) (σ : State) (iters : Nat) (a : Nat → Nat → Poly) : Prop :=
  ∀ i < L.k, ∀ j < L.k, sampleNTT iters (matSeed (dkRho L.p (dcDk L σ)) i j) = some (a i j)

/-- After `G(m' ‖ h)` and `J(z ‖ c)`: the re-encryption's inputs, with the
entries of the matrix of `dk` after the key. -/
theorem ea0_of (F : DmWf K) {σ : State} (hm : dcMat K.L σ) {s : State} (h : EncI F.toDcWfB σ s) :
    ∃ iters a, AOf K.L σ iters a ∧ Enc16.EA0 K (dcX F.toDcWfB σ) (.r13, 384 * K.L.k) (.r13, K.L.dkLen) a
      (dcEk K.L σ) (dcM' K.L σ) (dcG K.L σ).2 s := by
  have hx := h.1.out.2.dc.x
  rw [dcMat, ← hx] at hm
  obtain ⟨iters, a, hs, hp⟩ := matrixOf_mem hm
  refine ⟨iters, a, hs, h.1, h.2, fun e he => ?_⟩
  rw [Enc16.pa_poly, show 32 * 16 * e = 512 * e by omega_using []]
  exact hp e he

/-- Before the choice of the key: what the re-encryption keeps, `r15 = 1`,
and `c'` of the matrix `a` at `scratch + oc`. -/
structure SelC (L : Kem) (oc : Nat) (σ : State) (a : Nat → Nat → Poly) (s : State) : Prop where
  pre : (decapsK L).pre σ
  k : DCK L σ s
  r15 : s.gpr .r15 = 1
  ct : bytesAt s.mem (pa s (sc oc)) L.ctLen = KPke.ct L.p a (dcEk L σ) (dcM' L σ) (dcG L σ).2

/-- At the end: `r15 = 1`, and the key of the re-encryption with the matrix `a`. -/
structure DEndC (L : Kem) (σ : State) (a : Nat → Nat → Poly) (s : State) : Prop where
  dc : DC L σ s
  r15 : s.gpr .r15 = 1
  key : bytesAt s.mem (pa s (.r12, 0)) 32 =
    if dcC L σ = KPke.ct L.p a (dcEk L σ) (dcM' L σ) (dcG L σ).2 then (dcG L σ).1 else dcKb L σ

/-- `SelC` and `DEndC` for a matrix sampled within some bound. -/
abbrev SelM (K : Kem16) (σ s : State) : Prop := ∃ iters a, AOf K.L σ iters a ∧ SelC K.L K.oCT16 σ a s
abbrev DEndM (L : Kem) (σ s : State) : Prop := ∃ iters a, AOf L σ iters a ∧ DEndC L σ a s

theorem select_okC {oc : Nat} (W : DcWfB K.L oc) {σ : State} {a : Nat → Nat → Poly} {s : State}
    (h : SelC K.L oc σ a s) : WP isa (selectAt oc K.L.ctLen) s (DEndC K.L σ a) := by
  have hp := h.pre
  have k := h.k
  have L₀ := k.dc.layC W hp
  have cR : ∀ {p : Ptr} {l : Nat}, inB (dcBC K.L) p l = true → InRegions (s.rd ++ s.wr) (pa s p) l := fun hi =>
    L₀.cR hi _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  obtain ⟨i1, i2, i3, i4, i5, s1, s2⟩ := W.sel
  refine WP.mono (select_ok W.ct.1 W.ct.2.1 W.ct.2.2.1 W.ct.2.2.2 (cR i1) (cR i2) (cR i3) (cR i4)
    (L₀.cW i5 _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩) (L₀.disj s1) (L₀.disj s2))
    fun s' ⟨hP, hb⟩ => ?_
  refine ⟨k.dc.step W hp hP.b W.selK, by rw [hP.cs .r15 (by decide)]; exact h.r15, ?_⟩
  rw [hP.pa KeyGen.r12_cs, hb]
  exact ite_congr (propext (by rw [k.dc.c, h.ct])) (fun _ => k.k) (fun _ => k.kb)

theorem DEndC.hin {oc : Nat} (W : DcWfB K.L oc) {σ : State} {a : Nat → Nat → Poly} {s : State}
    (hp : (decapsK K.L).pre σ) (h : DEndC K.L σ a s) :
    ∀ k < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * k))) 8 := fun k hk =>
  (h.dc.lay W hp).cR (W.sv k hk) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩

/-- The postcondition, from the key: `ML-KEM.Decaps_internal(dk, c)` within
the bound that the matrix was sampled within. -/
theorem post_ofM {oc : Nat} (W : DcWfB K.L oc) {σ s : State} {iters : Nat} {a : Nat → Nat → Poly}
    (hs : AOf K.L σ iters a) (h : DEndC K.L σ a s) {s' : State}
    (hr : (s'.gpr .rax).setWidth 32 = (s.gpr .r15).setWidth 32) (hm : s'.mem = s.mem) : (decapsK K.L).post σ s' := by
  have e12 : pa s (.r12, 0) = σ.gpr .rdx := by
    rw [pa, h.dc.top.regs (.r12, .rdx) (by decide), add_ofNat_zero]
  show Outcome _ _ _
  refine .inl ⟨by rw [hr, h.r15]; rfl, iters, ?_⟩
  show decapsInternal K.L.p iters _ _ = _
  rw [KPke.decapsInternal_eq, KPke.kpkeEncrypt_some W.eta (a := a) (by rw [KPke.ekRho_dkEk]; exact hs),
    Option.map_some, hm, ← e12, h.key]

/-! ## Constant time -/

/-- `R`, with the matrix of `dk`. -/
abbrev RM (L : Kem) (I : State → State → Prop) : State → State → Prop :=
  Rel2 (decapsK L).pre (decapsK L).pub fun σ s => I σ s ∧ dcMat L σ

theorem select_trM {oc : Nat} (W : DcWfB K.L oc) :
    RelCT isa (R K.L fun σ s => ∃ iters a, AOf K.L σ iters a ∧ SelC K.L oc σ a s) (selectAt oc K.L.ctLen)
      fun _ _ => True := by
  obtain ⟨_, selT⟩ := W.selT
  exact rel2_of (Q := LRel (dcRC K.L) (dcW K.L)) (taintRel [.rbx, .r12, .r14] (fun _ _ h =>
    fa3 (h.eq (p := sc 0) (l := 1) W.inBs.1) (h.eq (p := (.r12, 0)) (l := 1) W.inBs.2.1)
      (h.eq (p := (.r14, 0)) (l := 1) W.inBs.2.2)) selT)
    fun _ _ _ _ p₁ p₂ pub ⟨_, _, _, h₁⟩ ⟨_, _, _, h₂⟩ => dc_lrelC W p₁ p₂ pub h₁.k.dc h₂.k.dc

theorem epi_trM : RelCT isa (R K.L (DEndM K.L)) (.block topEpi) fun _ _ => True :=
  taintRel [.rbx] (fun x y ⟨σ₁, σ₂, _, _, pub, ⟨_, _, _, h₁⟩, ⟨_, _, _, h₂⟩⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [h₁.dc.top.regs (.rbx, .rcx) (by decide), h₂.dc.top.regs (.rbx, .rcx) (by decide), pub.2.2.2.1])
    (by taint_decide)

end DcMat

end VG.Proof.MlKem.X86_64
