module

public import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
public import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
public import VerifiedGarbage.Spec.MlKem.Matrix
import VerifiedGarbage.Proof.MlKem.MatrixRead
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
meta import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
meta import VerifiedGarbage.Spec.MlKem.Matrix
meta import VerifiedGarbage.Proof.MlKem.MatrixRead
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragC
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM on x86-64: key generation hashing `ek` in the rows, keeping `Â` after the key

`kemKeyGenH16M` (`Impl/MlKem/X86_64/Matrix.lean`) is `kemKeyGenH16` with
`keepMat` after the tail, where every `SampleNTT` succeeded: the entries of
`Â`, which the rows leave in `scratch` as 16-bit polynomials (`MatB16`) and
the tail does not write (`tail_okP`), are copied to the `512 k²` bytes after
the key, and the flag after them set to 1. So the bytes after the key are
`Â` as `matrixBytes` lays it out, and the flag, where every `SampleNTT`
succeeded within the bound (`kgMat`), and what they were where one did not
(`kgF`, `keyGenKM`). Two runs with the same `ρ` take the same branch, and
`keepMat` leaks only the pointers (`KgMWf.mT`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open KeyGen (rhoK kgDkX)

/-- `Â` sampled from `ρ` within the bound, as `matrixBytes` lays it out, and
the flag 1. -/
def kgMat (k : Nat) (ρ : List Byte) : List Byte := matrixBytes (matrix k (aHat ρ)) ++ matrixFlag

/-- The bytes after the key on return, of `ρ` and those there on entry `B`:
`Â` and the flag where every `SampleNTT` succeeds within the bound, `B` where
one does not. -/
def kgF (k : Nat) (ρ B : List Byte) : List Byte := if allOk k ρ (k * k) then kgMat k ρ else B

/-- `keyGenK`, with the bytes after the key on return. -/
def keyGenKM (L : Kem) : Contract isa :=
  { keyGenK L with
    post := fun σ s => (keyGenK L).post σ s ∧
      bytesAt s.mem (σ.gpr .rdx + BitVec.ofNat 64 L.dkLen) L.dkX = kgF L.k (rhoK L σ) (kgDkX L σ) }

/-- Where every `SampleNTT` succeeds, the bytes `kgF` gives hold `Â`; where
one does not, they are those on entry. -/
theorem matrixLeft_kgF (p : Params) (ρ B : List Byte) : MatrixLeft p ρ B (kgF p.k ρ B) := by
  unfold kgF
  by_cases ho : allOk p.k ρ (p.k * p.k)
  · rw [ifp ho]
    exact .inr ⟨minIterations, matrix p.k (aHat ρ), sampleMatrix_some fun i hi j hj => aHat_eq ho hi hj, rfl⟩
  · rw [ifn ho]
    exact .inl rfl

namespace KeyGenH

open KeyGen KeyGenH16

variable (K : Kem16)

/-- The checks of `keepMat`. -/
structure KgMWf : Prop where
  dx : K.L.dkX = 512 * K.L.k * K.L.k + 8
  tm : ∀ e < K.L.k * K.L.k, keepB (kgB K.L) (tailWs K.L) (sc (K.oA + 512 * e)) 512 = true
  cp : copyChk (kgB K.L) (kgW K.L) (.r13, K.L.dkLen) (sc K.oA) (512 * K.L.k * K.L.k) = true
  fl : inB (kgW K.L) (.r13, K.L.dkLen + 512 * K.L.k * K.L.k) 8 = true
  cpT : topChk (kgB K.L) [((.r13, K.L.dkLen), 512 * K.L.k * K.L.k)] = true
  flT : topChk (kgB K.L) [((.r13, K.L.dkLen + 512 * K.L.k * K.L.k), 8)] = true
  cpE : keepB (kgB K.L) [((.r13, K.L.dkLen), 512 * K.L.k * K.L.k)] (.r12, 0) K.L.ekLen = true
  cpD : keepB (kgB K.L) [((.r13, K.L.dkLen), 512 * K.L.k * K.L.k)] (.r13, 0) K.L.dkLen = true
  flE : keepB (kgB K.L) [((.r13, K.L.dkLen + 512 * K.L.k * K.L.k), 8)] (.r12, 0) K.L.ekLen = true
  flD : keepB (kgB K.L) [((.r13, K.L.dkLen + 512 * K.L.k * K.L.k), 8)] (.r13, 0) K.L.dkLen = true
  flM : keepB (kgB K.L) [((.r13, K.L.dkLen + 512 * K.L.k * K.L.k), 8)] (.r13, K.L.dkLen)
    (512 * K.L.k * K.L.k) = true
  mT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13]) (keepMat K) h).isSome = true

variable {K}

/-- At the end: the keys, where every `SampleNTT` succeeded, and the bytes
after the key. -/
structure KEndM (L : Kem) (σ s : State) : Prop where
  top : Top kgM σ s
  r15 : s.gpr .r15 = if allOk L.k (rhoK L σ) (L.k * L.k) then 1 else 0
  ek : allOk L.k (rhoK L σ) (L.k * L.k) → bytesAt s.mem (pa s (.r12, 0)) L.ekLen = ekK L σ
  dk : allOk L.k (rhoK L σ) (L.k * L.k) →
    bytesAt s.mem (pa s (.r13, 0)) L.dkLen = dkK L σ ++ ekK L σ ++ H (ekK L σ) ++ kgZ σ
  tl : bytesAt s.mem (pa s (.r13, L.dkLen)) L.dkX = kgF L.k (rhoK L σ) (kgDkX L σ)

section
variable {V : KgRep} {M : KMul} (W : KgH16Wf K) (WM : KgMWf K) {σ : State} (hp : (keyGenK K.L).pre σ)
include W WM hp

/-- `Â` from `scratch` to after the key, and the flag. -/
theorem keepMat_ok {s : State} (hf : KFin K.L σ s) (ho : allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k))
    (hm : ∀ e < K.L.k * K.L.k,
      PolyIsW 16 s.mem (pa s (sc (K.oA + 512 * e))) (aHat (rhoK K.L σ) (e / K.L.k) (e % K.L.k))) :
    WP isa (keepMat K) s (KEndM K.L σ) := by
  have Wb := W.toKgWfB
  obtain L₀ := hf.kc.lay Wb hp
  unfold keepMat
  refine WP.seq (WP.mono (copy_okL L₀ (show Reg.rbx ≠ .rdi by decide) WM.cp) fun s₁ ⟨hP₁, hb₁⟩ => ?_)
  obtain t₁ := hf.kc.top.step L₀ hP₁.b kgM_bases WM.cpT
  obtain L₁ := kgLay Wb hp t₁
  refine WP.mono (setW_okL L₁ (show Reg.r13 ≠ .rax by decide) WM.fl) fun s₂ ⟨hP₂, hb₂⟩ => ?_
  obtain t₂ := t₁.step L₁ hP₂.b kgM_bases WM.flT
  refine ⟨t₂, ?_, fun _ => ?_, fun _ => ?_, ?_⟩
  · rw [hP₂.cs .r15 (by decide), hP₁.cs .r15 (by decide), hf.r15, ifp ho]
  · rw [L₁.keepBytes hP₂.b WM.flE, L₀.keepBytes hP₁.b WM.cpE]; exact hf.ek
  · rw [L₁.keepBytes hP₂.b WM.flD, L₀.keepBytes hP₁.b WM.cpD]; exact hf.dk
  · rw [WM.dx, bytesAt_split, hP₂.pa (p := (.r13, K.L.dkLen + 512 * K.L.k * K.L.k)) r13_cs, hb₂,
      L₁.keepBytes hP₂.b WM.flM, hP₁.pa (p := (.r13, K.L.dkLen)) r13_cs, hb₁, kgF, ifp ho, kgMat,
      bytesAt_matrixBytes fun e he => by rw [pa_off]; exact hm e he]
    rfl

/-- The last row, the tail and `keepMat`, if every `SampleNTT` succeeded. -/
theorem lastM_ok (hK : KgRowsOk V K.L M) {kc : Impl.Sha3.X86_64.Stream.Callee} (P : Proof.Sha3.X86_64.Permutation)
    (hKc : P.callee = kc) {s : State} (h₅ : KH K V σ 2 9 s) :
    WP isa (ifOk (.seq (rowAt K M 2) (.seq (tail K kc) (keepMat K)))) s (KEndM K.L σ) := by
  have k3 := W.k3
  obtain hf := W.flg 2 (by decide)
  simp only [Bool.and_eq_true] at hf
  obtain ⟨hkc, hr⟩ := keepAll_spec hf.1
  obtain e9 : K.L.k * K.L.k = 9 := by rw [k3]
  refine ifOk_ok (fun s₆ hP hne => ?_) fun s₆ hP he => ?_
  · have ho := r15_ok h₅.mat.r15 hne
    obtain h₆ := h₅.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr fun _ => hf.2
    refine WP.seq (WP.mono (row_ok W hp hK (i := 2) (by decide) h₆ ho) fun s₇ h₇ => ?_)
    refine WP.seq (WP.mono (tail_okP W hp P hKc h₇ ho) fun s₈ ⟨hf₈, hP₈⟩ => ?_)
    obtain L₇ := h₇.kc.lay W.toKgWfB hp
    obtain ho' : allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k) := by rw [e9]; exact ho
    exact keepMat_ok W WM hp hf₈ ho' fun e he =>
      L₇.keepPoly16 hP₈.b (WM.tm e he)
        (h₇.mat.mat e (by rw [e9] at he; exact he) _ (aHat_eq ho' (div_lt_k he) (mod_lt_k he)))
  · have h₆ := h₅.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr fun _ => hf.2
    obtain ho := r15_no h₅.mat.r15 he
    obtain ho' : ¬ allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k) := by rw [e9]; exact ho
    exact ⟨h₆.kc.top, by rw [e9]; exact h₆.mat.r15, fun h => absurd h ho', fun h => absurd h ho',
      by rw [kgF, ifn ho']; exact h₆.kc.tl⟩

/-- The rows, and the tail and `keepMat` if every `SampleNTT` succeeded. -/
theorem rowsM_ok (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa}
    (hb : v.callee.batchHM16 = some b) {p : Prog isa} (hpb : v.callee.batchP16 = some p) {s : State}
    (h : KN K 6 σ s) : WP isa (rowsM K v.callee b p) s (KEndM K.L σ) := by
  unfold rowsM
  refine WP.seq (WP.mono (frag0_ok W hp v hpb h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (hzG_ok W hp h₁) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (cbdP_ok W hp v.arith (N := 0) (by decide) h₂) fun s₃ h₃ => ?_)
  refine WP.seq (WP.mono (cbdP_ok W hp v.arith (N := 1) (by decide) h₃) fun s₄ h₄ => ?_)
  refine WP.seq (WP.mono (nttG_ok W hp hK h₄) fun s₅ h₅ => ?_)
  refine WP.seq (WP.mono (rowIf_ok W hp hK (i := 0) (by decide) h₅) fun s₆ h₆ => ?_)
  refine WP.seq (WP.mono (frag_ok W hp v hb (i := 1) (by decide) h₆) fun s₇ h₇ => ?_)
  refine WP.seq (WP.mono (rowIf_ok W hp hK (i := 1) (by decide) h₇) fun s₈ h₈ => ?_)
  exact WP.seq (WP.mono (frag_ok W hp v hb (i := 2) (by decide) h₈) fun s₉ h₉ =>
    lastM_ok W WM hp hK v.keccak v.hkeccak h₉)

end

/-- The postcondition, from the keys and the bytes after them. -/
theorem post_ofM {L : Kem} (W : KgWfB L) {σ s : State} (h : KEndM L σ s) {s' : State}
    (hr : (s'.gpr .rax).setWidth 32 = (s.gpr .r15).setWidth 32) (hm : s'.mem = s.mem) : (keyGenKM L).post σ s' := by
  have e12 : pa s (.r12, 0) = σ.gpr .rsi := by
    rw [pa, h.top.regs (.r12, .rsi) (by decide), add_ofNat_zero]
  have e13 : pa s (.r13, 0) = σ.gpr .rdx := by
    rw [pa, h.top.regs (.r13, .rdx) (by decide), add_ofNat_zero]
  refine ⟨?_, by rw [hm, ← h.tl, pa, h.top.regs (.r13, .rdx) (by decide)]⟩
  show Outcome _ _ _
  by_cases ho : allOk L.k (rhoK L σ) (L.k * L.k)
  · refine .inl ⟨by rw [hr, h.r15, ifp ho]; rfl, minIterations, ?_⟩
    show keyGenInternal L.p minIterations _ _ = _
    rw [KPke.keyGenInternal_eq, KPke.kpkeKeyGen_some W.eta.1 (a := aHat (rhoK L σ))
      fun i hi j hj => aHat_eq ho hi hj, Option.map_some, hm, ← e12, ← e13, h.ek ho, h.dk ho]
  · refine .inr ⟨by rw [hr, h.r15, ifn ho]; rfl, ?_⟩
    obtain ⟨i, hi, j, hj, hn⟩ := not_allOk ho
    show keyGenInternal L.p minIterations _ _ = _
    rw [KPke.keyGenInternal_eq, KPke.kpkeKeyGen_none hi hj hn]
    rfl

theorem KEndM.hin {L : Kem} (W : KgWfB L) {σ s : State} (hp : (keyGenK L).pre σ) (h : KEndM L σ s) :
    ∀ k < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * k))) 8 := fun k hk =>
  (kgLay W hp h.top).cR (W.sv k hk) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩

end KeyGenH

open KeyGen KeyGenH KeyGenH16 in
theorem kemKeyGenH16M_correct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul)
    (W : KgH16Wf K) (WM : KgMWf K) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) (hctl : ctlOk (kemKeyGenH16M K v.callee b p) = true) (σ : State)
    (hp : (keyGenKM K.L).pre σ) :
    ∃ t s', Exec isa (kemKeyGenH16M K v.callee b p) σ t s' ∧ abiPreserved σ s' ∧ (keyGenKM K.L).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok W.toKgWfB hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (gRho_ok v.keccak v.hkeccak W.toKgWfB hp h₁ h15) fun s₂ ⟨h₂, h15'⟩ =>
      WP.seq (WP.mono (prfs_ok W hp v h₂ h15') fun s₃ h₃ =>
        WP.seq (WP.mono (seqR_ok (I := fun k => KN K k σ) 4 2 (fun k hk hk' s hs => se_ok W hp v.arith (by omega_using [hk']) hk hs)
            s₃ h₃) fun s₄ h₄ =>
          WP.seq (WP.mono (rowsM_ok W WM hp v hK hb hpb h₄) fun s₆ h₆ =>
            WP.mono (topEpi_ok h₆.top (h₆.hin W.toKgWfB hp)) fun s₇ ⟨hr, hg, hm⟩ =>
              (⟨hg, post_ofM W.toKgWfB h₆ hr hm⟩ : gprPreserved σ s₇ ∧ (keyGenKM K.L).post σ s₇))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

/-! ## Constant time -/

namespace KeyGenH

open KeyGen KeyGenH16

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgH16Wf K) (WM : KgMWf K)
include W WM

theorem lastIfM_tr (hK : KgRowsOk V K.L M) (T : KgH16T K) {kc : Impl.Sha3.X86_64.Stream.Callee}
    (P : Proof.Sha3.X86_64.Permutation) (hP : P.callee = kc) :
    RelCT isa (R K.L fun σ s => KH K V σ 2 9 s) (ifOk (.seq (rowAt K M 2) (.seq (tail K kc) (keepMat K))))
      fun _ _ => True := by
  obtain ⟨_, tM⟩ := WM.mT
  exact ifOk_tr (fun _ _ h => r15_eq (i := 2) h)
    (RelCT.seq (rowL_tr W hK (i := 2) (by decide)) (RelCT.seq (tail_trLR W T P hP) (trK W tM)))
    fun _ _ _ => trivial

theorem rowsM_tr (T : KgH16T K) (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa}
    (hb : v.callee.batchHM16 = some b) {p : Prog isa} (hpb : v.callee.batchP16 = some p) :
    RelCT isa (R K.L (KN K 6)) (rowsM K v.callee b p) (R K.L (KEndM K.L)) := by
  unfold rowsM
  refine RelCT.seq (relInv (I' := fun σ s => KG K σ 0 false s)
    (fun σ s hp hs => frag0_ok W hp v hpb hs) (frag0_tr W T v hpb)) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KG K σ 0 true s) (fun σ s hp hs => hzG_ok W hp hs) (hzG_tr W T)) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KG K σ (0 + 1) true s)
    (fun σ s hp hs => cbdP_ok W hp v.arith (N := 0) (by decide) hs) (cbdP_tr W v (N := 0) (by decide))) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KG K σ (1 + 1) true s)
    (fun σ s hp hs => cbdP_ok W hp v.arith (N := 1) (by decide) hs) (cbdP_tr W v (N := 1) (by decide))) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KH K V σ 0 (3 * 0 + 3) s)
    (fun σ s hp hs => nttG_ok W hp hK hs) (nttG_tr W hK)) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KH K V σ (0 + 1) (3 * 0 + 3) s)
    (fun σ s hp hs => rowIf_ok W hp hK (i := 0) (by decide) hs) (rowIf_tr W hK (i := 0) (by decide))) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KH K V σ 1 (3 * 1 + 3) s)
    (fun σ s hp hs => frag_ok W hp v hb (i := 1) (by decide) hs) (frag_tr W T v hb (i := 1) (by decide))) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KH K V σ (1 + 1) (3 * 1 + 3) s)
    (fun σ s hp hs => rowIf_ok W hp hK (i := 1) (by decide) hs) (rowIf_tr W hK (i := 1) (by decide))) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KH K V σ 2 9 s)
    (fun σ s hp hs => frag_ok W hp v hb (i := 2) (by decide) hs) (frag_tr W T v hb (i := 2) (by decide))) ?_
  exact relInv (I' := KEndM K.L) (fun σ s hp hs => lastM_ok W WM hp hK v.keccak v.hkeccak hs)
    (lastIfM_tr W WM hK T v.keccak v.hkeccak)

end

theorem epi_trM {L : Kem} : RelCT isa (R L (KEndM L)) (.block topEpi) fun _ _ => True :=
  taintRel [.rbx] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [h₁.top.regs (.rbx, .rcx) (by decide), h₂.top.regs (.rbx, .rcx) (by decide), pub.2.2.2.1])
    (by taint_decide)

end KeyGenH

open KeyGen KeyGenH KeyGenH16 in
theorem kemKeyGenH16M_ct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) (W : KgH16Wf K)
    (WM : KgMWf K) (T : KgH16T K) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) :
    ConstantTime isa (keyGenKM K.L).pre (keyGenKM K.L).pub (kemKeyGenH16M K v.callee b p) := by
  have Wb := W.toKgWfB
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemKeyGenH16M
  refine RelCT.seq (relInv (I' := fun σ s => KC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok Wb hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KA K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => gRho_ok v.keccak v.hkeccak Wb hp hs.1 hs.2) (gRho_tr Wb v.keccak v.hkeccak)) ?_
  refine RelCT.seq (prfs_tr W v) ?_
  refine RelCT.seq (se_tr W v) ?_
  refine RelCT.seq (rowsM_tr W WM T v hK hb hpb) ?_
  exact RelCT.mono epi_trM (fun _ _ h => h) fun _ _ _ => trivial

end VG.Proof.MlKem.X86_64
