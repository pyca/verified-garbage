module

public import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
public import VerifiedGarbage.Proof.MlKem.X86_64.Enc16
public import VerifiedGarbage.Proof.MlKem.MatrixRead
public import VerifiedGarbage.Impl.MlKem.X86_64.Kem16
import VerifiedGarbage.Proof.MlKem.X86_64.EncTop
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM on x86-64: decapsulation with the matrix `Â` given after the key

`kemDecapsMat K c` (`Kem16.lean`) is the decapsulation with 16-bit
polynomials for a `dk` followed by `Â` and its flag 1 (`MatrixOf`, the
precondition of `decapsKM`, beside `decapsK`'s for `K.L.dkX` bytes after the
key): `m'` (`Dc16Dec.lean`), `G(m' ‖ h)` and `J(z ‖ c)` with its permutation (`hashesWith_ok`), and
the re-encryption with the `Â` it reads, its entries `a i j` sampled within
the bound that `MatrixOf` gives for every entry (`ea0_of`), which then
re-encrypts as `ML-KEM.Decaps_internal(dk, c)` does within that bound
(`post_ofM`): `kemDecapsMat_correct`. It leaks only the pointers and `ρ`,
none of the matrix (`kemDecapsMat_ct`).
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
open VG.Impl.MlKem.X86_64.Decaps (pro hashesWith selectAt)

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

theorem rest_okM (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (F : DmWf K) {σ : State} (hm : dcMat K.L σ) {s : State}
    (h : EncI F.toDcWfB σ s) :
    WP isa (Top16.encRestA K v.callee (.r13, 384 * K.L.k) (sc K.oCT16) (.r13, K.L.dkLen)) s (SelM K σ) := by
  obtain ⟨iters, a, hs, h₀⟩ := ea0_of F hm h
  exact WP.mono (Enc16.rest_okA v hK (show Reg.r13 ∉ argRegs by decide) (show Reg.r13 ∉ argRegs by decide)
    (show (sc K.oCT16).1 ∈ calleeSaved from (by decide : Reg.rbx ∈ calleeSaved))
    F.k.2 F.rest F.tlA h₀) fun _ h' => ⟨iters, a, hs, h'.out.1, h'.out.2, h'.r15, h'.ct⟩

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

theorem EA0.any {oc : Nat} {W : DcWfB K.L oc} {σ : State} {E Ap : Ptr} {a : Nat → Nat → Poly} {ek m r : List Byte}
    {s : State} (h : Enc16.EA0 K (dcX W σ) E Ap a ek m r s) : Enc16.EA0 K (dcXA W) E Ap a ek m r s :=
  ⟨EIn.any h.i, h.r15, h.mat⟩

/-- `R`, with the matrix of `dk`. -/
abbrev RM (L : Kem) (I : State → State → Prop) : State → State → Prop :=
  Rel2 (decapsK L).pre (decapsK L).pub fun σ s => I σ s ∧ dcMat L σ

theorem rest_trM (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (F : DmWf K) :
    RelCT isa (RM K.L (EncI F.toDcWfB)) (Top16.encRestA K v.callee (.r13, 384 * K.L.k) (sc K.oCT16) (.r13, K.L.dkLen))
      (RM K.L (SelM K)) :=
  relInv (fun σ s _ hs => WP.mono (rest_okM v hK F hs.2 hs.1) fun _ h => ⟨h, hs.2⟩)
    (RelCT.mono (Enc16.rest_trA v hK (C := dcXA F.toDcWfB) (show Reg.r13 ∉ argRegs by decide)
      (show Reg.r13 ∉ argRegs by decide) F.k.2 F.rest F.tlA)
      (fun _ _ ⟨_, _, p₁, p₂, pub, h₁, h₂⟩ =>
        have ⟨_, a₁, _, e₁⟩ := ea0_of F h₁.2 h₁.1
        have ⟨_, a₂, _, e₂⟩ := ea0_of F h₂.2 h₂.1
        ⟨dc_lrel F.toDcWfB p₁ p₂ pub h₁.1.1.out.2.dc h₂.1.1.out.2.dc, ⟨a₁, _, _, _, EA0.any e₁⟩,
          ⟨a₂, _, _, _, EA0.any e₂⟩⟩)
      fun _ _ _ => trivial)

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

open Decaps Decaps16 DcMat in
theorem kemDecapsMat_correct {K : Kem16} (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (F : DmWf K)
    (hctl : ctlOk (kemDecapsMat K v.callee) = true) (σ : State) (hp : (decapsKM K.L).pre σ) :
    ∃ t s', Exec isa (kemDecapsMat K v.callee) σ t s' ∧ abiPreserved σ s' ∧ (decapsKM K.L).post σ s' := by
  obtain ⟨hp, hm⟩ := hp
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok F.toDcWfB hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (dec_ok hK F.toDc16Wf hp h₁ h15) fun s₂ h₂ =>
      WP.seq (WP.mono (hashesWith_ok v.keccak v.hkeccak F.toDcWfB hp h₂) fun s₃ h₃ =>
        WP.seq (WP.mono (rest_okM v hK F hm h₃) fun s₄ ⟨iters, a, hs, h₄⟩ =>
          WP.seq (WP.mono (select_okC F.toDcWfB h₄) fun s₅ h₅ =>
            WP.mono (topEpi_ok h₅.dc.top (h₅.hin F.toDcWfB hp)) fun s₆ ⟨hr, hg, hm'⟩ =>
              (⟨hg, post_ofM F.toDcWfB hs h₅ hr hm'⟩ : gprPreserved σ s₆ ∧ (decapsK K.L).post σ s₆))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open Decaps Decaps16 DcMat in
theorem kemDecapsMat_ct {K : Kem16} (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (F : DmWf K) :
    ConstantTime isa (decapsKM K.L).pre (decapsKM K.L).pub (kemDecapsMat K v.callee) := by
  refine relStart (Q := fun _ _ => True) (RelCT.mono (P := RM K.L fun σ s => s = σ) ?_
    (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁.1, p₂.1, pub, ⟨h₁, p₁.2⟩, ⟨h₂, p₂.2⟩⟩) fun _ _ h => h)
  unfold kemDecapsMat
  refine RelCT.seq (relInvC (I' := fun σ s => DC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok F.toDcWfB hp) pro_tr) ?_
  refine RelCT.seq (relInvC (I' := DM K.L) (fun σ s hp hs => dec_ok hK F.toDc16Wf hp hs.1 hs.2)
    (dec_tr hK F.toDc16Wf)) ?_
  refine RelCT.seq (relInvC (I' := EncI F.toDcWfB) (fun σ s hp hs => hashesWith_ok v.keccak v.hkeccak F.toDcWfB hp hs)
    (hashesWith_tr v.keccak v.hkeccak F.toDcWfB)) ?_
  refine RelCT.seq (rest_trM v hK F) ?_
  refine RelCT.seq (relInvC (I' := DEndM K.L)
    (fun σ s _ ⟨iters, a, hs, h⟩ => WP.mono (select_okC F.toDcWfB h) fun _ h' => ⟨iters, a, hs, h'⟩)
    (select_trM F.toDcWfB)) ?_
  exact RelCT.mono epi_trM (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, h₁.1, h₂.1⟩)
    fun _ _ _ => trivial

end VG.Proof.MlKem.X86_64
