module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Top
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyForm
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlDsa.RowsContract
import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr

-- separate module: the entries' contracts depend only on the verification kernel, not on
-- the message functions, so a change to either rebuilds less.

/-!
# ML-DSA verification on x86-64: the entries

`vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix` are `entry n c key p`
for the two forms of a key: `r8` is the flag of the key, then a call of the
verification function `c` (`vg_mldsa*_verify_with_cache`), which uses the key's
rows if `r8 ≠ 0`; for a matrix key without rows, which verifies nothing, they
return 0 without the call (`callFlag`). Their contract is `verifyKE`: `verifyContract` or
`matrixVerifyContract` with 40 bytes of stack, 8 more than the function's, for
the return address of the call.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64 (Keep WP.keep Rel2 relStart relInv)
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.X86_64 (flagAt callFlag)
open VG.Proof.MlDsa.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The precondition of an entry for a key of the form `k`, with 40 bytes of stack. -/
structure VPreE (p : Params) (k : KeyForm) (σ : State) : Prop where
  sp : 40 ≤ (σ.gpr .rsp).toNat
  rd : σ.rd = [⟨σ.gpr .rdi, keySize p p.pkLen k⟩, ⟨σ.gpr .rsi, 64⟩, ⟨σ.gpr .rdx, p.sigLen⟩]
  wr : σ.wr = [⟨σ.gpr .rcx, scrE p k⟩]
  d1 : Region.Disjoint ⟨σ.gpr .rdi, keySize p p.pkLen k⟩ ⟨σ.gpr .rcx, scrE p k⟩
  d2 : Region.Disjoint ⟨σ.gpr .rsi, 64⟩ ⟨σ.gpr .rcx, scrE p k⟩
  d3 : Region.Disjoint ⟨σ.gpr .rdx, p.sigLen⟩ ⟨σ.gpr .rcx, scrE p k⟩
  r1 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rdi, keySize p p.pkLen k⟩
  r2 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rsi, 64⟩
  r3 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rdx, p.sigLen⟩
  r4 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ ⟨σ.gpr .rcx, scrE p k⟩
  k1 : (below (σ.gpr .rsp) 40).Disjoint ⟨σ.gpr .rdi, keySize p p.pkLen k⟩
  k2 : (below (σ.gpr .rsp) 40).Disjoint ⟨σ.gpr .rsi, 64⟩
  k3 : (below (σ.gpr .rsp) 40).Disjoint ⟨σ.gpr .rdx, p.sigLen⟩
  k4 : (below (σ.gpr .rsp) 40).Disjoint ⟨σ.gpr .rcx, scrE p k⟩
  n1 : (σ.gpr .rdi).toNat + keySize p p.pkLen k ≤ 2 ^ 64
  n2 : (σ.gpr .rsi).toNat + 64 ≤ 2 ^ 64
  n3 : (σ.gpr .rdx).toNat + p.sigLen ≤ 2 ^ 64
  n4 : (σ.gpr .rcx).toNat + scrE p k ≤ 2 ^ 64
  key : PublicHolds p k σ.mem (σ.gpr .rdi)

/-- The contract of the entry for a key of the form `k`. -/
def verifyKE (p : Params) (k : KeyForm) : Contract isa where
  pre := VPreE p k
  post := (verifyK p).post
  pub σ₁ σ₂ := σ₁.gpr .rdi = σ₂.gpr .rdi ∧ σ₁.gpr .rsi = σ₂.gpr .rsi ∧ σ₁.gpr .rdx = σ₂.gpr .rdx ∧
    σ₁.gpr .rcx = σ₂.gpr .rcx ∧ σ₁.gpr .rsp = σ₂.gpr .rsp ∧ vPk p σ₁ = vPk p σ₂ ∧ vMu σ₁ = vMu σ₂ ∧
    vSig p σ₁ = vSig p σ₂ ∧
    keyFlag p.pkLen k σ₁.mem (σ₁.gpr .rdi) = keyFlag p.pkLen k σ₂.mem (σ₂.gpr .rdi)

theorem map_toNat_inj : ∀ {l₁ l₂ : List Byte}, l₁.map (·.toNat) = l₂.map (·.toNat) → l₁ = l₂
  | [], [], _ => rfl
  | a :: l₁, b :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]

/-- A state satisfying `verifyContract`'s precondition. -/
def verifySat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x10000 | .rsi => 0x20000 | .rdx => 0x30000 | .rcx => 0x40000 | .rsp => 0x200000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x10000, p.pkLen⟩, ⟨0x20000, 64⟩, ⟨0x30000, p.sigLen⟩]
  wr := [⟨0x40000, scrLen p⟩]

theorem verify_sat : ∀ p ∈ params, ∃ s, (verifyContract p X86_64.abi 248).pre s := by
  intro p hp
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs] [verifySat] using verifySat mlDsa44
  · sig_implies_sat [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs] [verifySat] using verifySat mlDsa65
  · sig_implies_sat [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs] [verifySat] using verifySat mlDsa87

/-- `verify_sat` with the 16 bytes more that a frame record takes. -/
theorem verify_sat400 : ∀ p ∈ params, ∃ s, (verifyContract p X86_64.abi 400).pre s := by
  intro p hp
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs] [verifySat] using verifySat mlDsa44
  · sig_implies_sat [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs] [verifySat] using verifySat mlDsa65
  · sig_implies_sat [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs] [verifySat] using verifySat mlDsa87

theorem verify_implies {p : Params} (hp : p ∈ params) : (verifyKE p .encoded).Implies (verifyContract p X86_64.abi 40) where
  pre s h := by
    sig_pre [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, trivial⟩
  post s s' _ h := by
    sig_post [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs]
    exact h
  pub s₁ s₂ _ _ h := by
    sig_pub [verifyContract, verifySig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
    have e := map_toNat_inj hb
    obtain ⟨e₁, e₃⟩ := List.append_inj' e (by simp only [Proof.MlKem.bytesAt_length])
    obtain ⟨e₁, e₂⟩ := List.append_inj' e₁ (by simp only [Proof.MlKem.bytesAt_length])
    exact ⟨hdi, hsi, hdx, hcx, hsp, e₁, e₂, e₃, rfl⟩
  sat := (verify_sat p hp).imp fun _ => Sig.contract_pre_stackR (sig := verifySig p) (by show 4 ≤ 6; decide) rfl (by decide)

/-- A state satisfying `matrixVerifyContract`'s precondition. -/
noncomputable def matrixVerifySat (p : Params) : State :=
  { verifySat p with
    gpr := fun r => match r with
      | .rdi => 0x100000 | .rsi => 0x20000 | .rdx => 0x30000 | .rcx => 0x40000 | .rsp => 0x200000 | _ => 0
    mem := publicMem p (fun _ => 0) 0x100000
    rd := [⟨0x100000, matrixPublicKeyBytes p⟩, ⟨0x20000, 64⟩, ⟨0x30000, p.sigLen⟩]
    wr := [⟨0x40000, Impl.MlDsa.verifyWords p .matrix * 8⟩] }

theorem matrixVerify_sat {p : Params} (hp : p ∈ params) : ∃ s, (matrixVerifyContract p X86_64.abi 248).pre s := by
  refine ⟨matrixVerifySat p, ?_⟩
  have hk : MatrixPublicKey p (matrixVerifySat p).mem 0x100000 := 
    publicMem_holds (by
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide)
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [matrixVerifyContract, matrixVerifySig, X86_64.abi, VG.X86_64.argRegs] <;> sig_and_intros
  all_goals first | exact hk | rfl | decide | exact Region.disjoint_of_sep (by decide)

/-- `matrixVerify_sat` with the 16 bytes more that a frame record takes. -/
theorem matrixVerify_sat400 {p : Params} (hp : p ∈ params) : ∃ s, (matrixVerifyContract p X86_64.abi 400).pre s := by
  refine ⟨matrixVerifySat p, ?_⟩
  have hk : MatrixPublicKey p (matrixVerifySat p).mem 0x100000 := 
    publicMem_holds (by
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide)
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [matrixVerifyContract, matrixVerifySig, X86_64.abi, VG.X86_64.argRegs] <;> sig_and_intros
  all_goals first | exact hk | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem matrixVerify_implies {p : Params} (hp : p ∈ params) :
    (verifyKE p .matrix).Implies (matrixVerifyContract p X86_64.abi 40) where
  pre s h := by
    sig_pre [matrixVerifyContract, matrixVerifySig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩
  post s s' _ h := by
    sig_post [matrixVerifyContract, matrixVerifySig, X86_64.abi, VG.X86_64.argRegs]
    exact h
  pub s₁ s₂ _ _ h := by
    sig_pub [matrixVerifyContract, matrixVerifySig, X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
    obtain ⟨hf, hb⟩ := matrixLeak_inj hb
    have e := map_toNat_inj hb
    obtain ⟨e₁, e₃⟩ := List.append_inj' e (by simp only [Proof.MlKem.bytesAt_length])
    obtain ⟨e₁, e₂⟩ := List.append_inj' e₁ (by simp only [Proof.MlKem.bytesAt_length])
    exact ⟨hdi, hsi, hdx, hcx, hsp, e₁, e₂, e₃, hf⟩
  sat := (matrixVerify_sat hp).imp fun _ =>
    Sig.contract_pre_stackR (sig := matrixVerifySig p) (by show 4 ≤ 6; decide) rfl (by decide)

section
variable {p : Params} {k : KeyForm} {σ s : State} (hp : VPreE p k σ)
  (hs : Moved .r8 (keyFlag p.pkLen k σ.mem (σ.gpr .rdi)) σ s) (hz : k = .matrix → s.gpr .r8 ≠ 0)

/-- The bytes of `scratch` that the function uses. -/
abbrev scU (p : Params) (s : State) : Nat := scL p (s.gpr .r8 != 0)

omit hp hs in
include hz in
theorem scU_le : scU p s ≤ scrE p k := scL_le hz

include hp hs

/-- What the call may read: of the key, what its flag says the function uses. -/
abbrev callRd (p : Params) (s : State) : List Region :=
  [⟨s.gpr .rdi, pkL p s⟩, ⟨s.gpr .rsi, 64⟩, ⟨s.gpr .rdx, p.sigLen⟩]

/-- What the call may write: of `scratch`, what the key's flag says the function uses. -/
abbrev callWr (p : Params) (s : State) : List Region := [⟨s.gpr .rcx, scU p s⟩]

omit hp in
theorem ce_gpr {r : Reg} (h1 : r ≠ .rsp) (h2 : r ≠ .r8) : s.callEntry.gpr r = σ.gpr r := by
  rw [State.callEntry_gpr _ h1, hs.gpr r h2]

omit hp in
theorem ce_rsp : s.callEntry.gpr .rsp = σ.gpr .rsp - 8 := by
  rw [State.callEntry_rsp, hs.gpr .rsp (by decide)]

omit hp in
theorem ce_bytes {a : Addr} {len : Nat} (hd : (below (σ.gpr .rsp) 40).Disjoint ⟨a, len⟩) (hl : len ≤ 2 ^ 64) :
    bytesAt s.callEntry.mem a len = bytesAt σ.mem a len := by
  have hf : Frame [below (σ.gpr .rsp) 8] σ.mem s.callEntry.mem := by
    rw [State.callEntry_mem, hs.mem, hs.gpr .rsp (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) hl
  rw [List.mem_singleton] at hr; subst hr
  exact (hd.sub_left (below_sub (by omega_using []) (by omega_using []))).symm

omit hp in
theorem ce_pkL_le : pkL p s ≤ keySize p p.pkLen k := by
  have h : pkL p s = keyUse p p.pkLen (keyFlag p.pkLen k σ.mem (σ.gpr .rdi)) := by
    simp only [pkL, hs.val, matrixPublicKeyBytes]
  rw [h]; exact keyUse_le p p.pkLen k _ _

include hz in
theorem kpre : (verifyK p).pre (s.callEntry.withRegions (callRd p s) (callWr p s)) := by
  show VPre p (s.callEntry.gpr .r8 != 0) _
  rw [State.callEntry_gpr s (show Reg.r8 ≠ .rsp by decide)]
  have hsubS : Region.Sub ⟨σ.gpr .rcx, scL p (s.gpr .r8 != 0)⟩ ⟨σ.gpr .rcx, scrE p k⟩ := Region.sub_prefix (scU_le hz)
  have hle := ce_pkL_le hs
  have hsub : Region.Sub ⟨σ.gpr .rdi, pkL p s⟩ ⟨σ.gpr .rdi, keySize p p.pkLen k⟩ := Region.sub_prefix hle
  have hL : ∀ rd wr, pkL p (s.callEntry.withRegions rd wr) = pkL p s := fun rd wr => by
    simp only [pkL, State.withRegions_gpr, State.callEntry_gpr s (show Reg.r8 ≠ .rsp by decide)]
  have h8 : s.callEntry.gpr .r8 = keyFlag p.pkLen k σ.mem (σ.gpr .rdi) := by
    rw [State.callEntry_gpr _ (by decide), hs.val]
  have e1 := ce_gpr hs (r := .rdi) (by decide) (by decide)
  have e2 := ce_gpr hs (r := .rsi) (by decide) (by decide)
  have e3 := ce_gpr hs (r := .rdx) (by decide) (by decide)
  have e4 := ce_gpr hs (r := .rcx) (by decide) (by decide)
  have g1 := hs.gpr .rdi (by decide)
  have g2 := hs.gpr .rsi (by decide)
  have g3 := hs.gpr .rdx (by decide)
  have g4 := hs.gpr .rcx (by decide)
  have er := ce_rsp hs
  have n1 := hp.n1
  have hret : Region.Sub ⟨s.callEntry.gpr .rsp, 8⟩ (below (σ.gpr .rsp) 40) := by
    rw [er]; exact below_sub (sp := σ.gpr .rsp) (a := 8) (by omega_using []) (by omega_using [])
  have hbel : Region.Sub (below (s.callEntry.gpr .rsp) 32) (below (σ.gpr .rsp) 40) := by
    rw [er]; exact below_callee _ 32
  have hsp' : 32 ≤ (s.callEntry.gpr .rsp).toNat := by
    rw [er, BitVec.toNat_sub]; have := (σ.gpr .rsp).isLt; have := hp.sp
    simp only [show (8 : BitVec 64).toNat = 8 from rfl]; omega_using [this]
  refine ⟨by simp only [State.withRegions_gpr, State.callEntry_gpr s (show Reg.r8 ≠ .rsp by decide), bne_eq_false_iff_eq],
    hsp', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [hL, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, e1, e2, e3, e4]
  · simp only [callRd, g1, g2, g3]
  · simp only [callWr, scU, g4]
  · exact (hp.d1.sub_left hsub).sub_right hsubS
  · exact hp.d2.sub_right hsubS
  · exact hp.d3.sub_right hsubS
  · exact (hp.k1.sub_left hret).sub_right hsub
  · exact hp.k2.sub_left hret
  · exact hp.k3.sub_left hret
  · exact (hp.k4.sub_left hret).sub_right hsubS
  · exact (hp.k1.sub_left hbel).sub_right hsub
  · exact hp.k2.sub_left hbel
  · exact hp.k3.sub_left hbel
  · exact (hp.k4.sub_left hbel).sub_right hsubS
  · omega_using [hle, n1]
  · exact hp.n2
  · exact hp.n3
  · have h := scU_le (p := p) hz; have h' := hp.n4; exact Nat.le_trans (Nat.add_le_add_left h _) h'
  · intro h
    have hb := ce_bytes hs hp.k1 (by omega_using [n1])
    have hk' : PublicHolds p k s.callEntry.mem (σ.gpr .rdi) := PublicHolds.congr hb hp.key
    exact KeyHolds.rows (m := s.callEntry.mem) hk' (by rw [keyFlag_congr hb, ← h8]; exact h)

theorem ce_vPk : vPk p s.callEntry = vPk p σ := by
  have hle := len_le_size p p.pkLen k
  have n1 := hp.n1
  rw [vPk, ce_gpr hs (r := .rdi) (by decide) (by decide),
    ce_bytes hs (hp.k1.sub_right (Region.sub_prefix hle)) (by omega_using [n1, hle])]

theorem ce_vMu : vMu s.callEntry = vMu σ := by
  rw [vMu, ce_gpr hs (r := .rsi) (by decide) (by decide), ce_bytes hs hp.k2 (by omega_using [])]

theorem ce_vSig : vSig p s.callEntry = vSig p σ := by
  have n3 := hp.n3
  rw [vSig, ce_gpr hs (r := .rdx) (by decide) (by decide), ce_bytes hs hp.k3 (by omega_using [n3])]

theorem kpost {s' s₂ : State} (hax : s₂.gpr .rax = s'.gpr .rax)
    (h : (verifyK p).post (s.callEntry.withRegions (callRd p s) (callWr p s)) s₂) : (verifyKE p k).post σ s' := by
  have hres : res s₂ = res s' := by simp only [res, hax]
  show _ ∨ _
  have h' : _ ∨ _ := h
  simp only [vPk, vMu, vSig, State.withRegions_gpr, State.withRegions_mem] at h'
  have h₁ := ce_vPk hp hs
  have h₂ := ce_vMu hp hs
  have h₃ := ce_vSig hp hs
  simp only [vPk, vMu, vSig] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃, hres] at h'
  exact h'

theorem kcov : Covers (callRd p s) s.rd := by
  have hle := ce_pkL_le hs
  refine Covers.of_sub fun r hr => ?_
  rw [hs.rd, hp.rd]
  simp only [callRd, hs.gpr .rdi (by decide), hs.gpr .rsi (by decide), hs.gpr .rdx (by decide), List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨⟨σ.gpr .rdi, keySize p p.pkLen k⟩, by simp, 0, by simp, by simpa using hle⟩
  · exact ⟨⟨σ.gpr .rsi, 64⟩, by simp, 0, by simp, by simp⟩
  · exact ⟨⟨σ.gpr .rdx, p.sigLen⟩, by simp, 0, by simp, by simp⟩

include hz in
theorem kcovW : Covers (callWr p s) s.wr := by
  refine Covers.of_sub fun r hr => ?_
  rw [hs.wr, hp.wr]
  simp only [callWr, hs.gpr .rcx (by decide), List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  exact ⟨⟨σ.gpr .rcx, scrE p k⟩, by simp, 0, by simp, by simpa using scU_le (p := p) hz⟩

end

/-- The flag of a matrix key is in what the function may read. -/
theorem flag_in {p : Params} {k : KeyForm} {σ : State} (hp : VPreE p k σ) (hk : k = .matrix) :
    InRegions (σ.rd ++ σ.wr) (σ.gpr .rdi + BitVec.ofNat 64 p.pkLen) 8 := by
  subst hk
  have n1 : (σ.gpr .rdi).toNat + matrixKeyBytes p p.pkLen ≤ 2 ^ 64 := hp.n1
  refine ⟨⟨σ.gpr .rdi, matrixKeyBytes p p.pkLen⟩, by rw [hp.rd]; simp [keySize], flag_contains n1⟩

/-- A verification function on `μ` with the flag in `r8`. -/
structure KernelFn (p : Params) (c : Prog isa) : Prop where
  ok : ∀ s, (verifyK p).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (verifyK p).post s s'
  ct : ConstantTime isa (verifyK p).pre (verifyK p).pub c
  nosp : NoSp c
  depth : c.depth ≤ 4

theorem entry_correct {p : Params} {k : KeyForm} {n : String} {c : Prog isa} (hK : KernelFn p c) (σ : State)
    (hpre : VPreE p k σ) :
    ∃ t s', Exec isa (entry n c k p) σ t s' ∧ abiPreserved σ s' ∧ (verifyKE p k).post σ s' := by
  have hdep := hK.depth
  have hsp := hpre.sp
  have main : WP isa (entry n c k p) σ fun s' => abiPreserved σ s' ∧ (verifyKE p k).post σ s' := by
    unfold entry
    refine WP.seq (WP.mono (flagAt_ok .r8 k σ (flag_in hpre)) fun s hs => ?_)
    refine callFlag_ok (fun s₁ hs₁ hz => ?_) fun hk h8 s' hs' => ?_
    swap
    · refine ⟨⟨fun r hr => ?_, by rw [hs'.mem, hs.mem], by rw [hs'.mx, hs.mx]⟩, .inr ⟨by rw [res, hs'.val]; rfl, ?_⟩⟩
      · have : r ≠ .rax ∧ r ≠ .r8 := by
          simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs'.gpr r this.1, hs.gpr r this.2]
      · subst hk
        exact VG.Proof.MlDsa.Verify.verifyMu_ne_flag hpre.key (hs.val.symm.trans h8)
    rw [← hs₁.val] at hz
    replace hs := hs.trans hs₁
    clear hs₁
    generalize s₁ = s at hs hz ⊢
    refine WP.call_mx hK.ok hK.nosp (by omega_using [hdep]) (rd := callRd p s) (wr := callWr p s) (kpre hpre hs hz)
      (Covers.append (kcov hpre hs) (kcovW hpre hs hz)) (kcovW hpre hs hz)
      fun s' _ _ hcs hf _ hpost hmx => ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
    · rw [hcs r hr, hs.gpr r (by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    · rw [hs.gpr .rsp (by decide), hs.mem] at hf
      refine hf.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      rcases List.mem_append.mp hr with hr | hr
      · simp only [callWr, hs.gpr .rcx (by decide), List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact hpre.r4.sub_right (Region.sub_prefix (scU_le hz))
      · rw [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint_below _ (by omega_using [hdep])
    · rw [hmx, hs.mx]
    · obtain ⟨s₂, -, hg₂, hq⟩ := hpost
      exact kpost hpre hs (hg₂ _ (by decide)) hq
  obtain ⟨t, s', he, ha, hq⟩ := main
  exact ⟨t, s', he, ha, hq⟩

theorem entry_ct {p : Params} {k : KeyForm} {n : String} {c : Prog isa} (hK : KernelFn p c) :
    ConstantTime isa (verifyKE p k).pre (verifyKE p k).pub (entry n c k p) := by
  refine relStart (Q := fun _ _ => True) ?_
  unfold entry
  refine RelCT.seq (relInv (I' := fun σ s => Moved .r8 (keyFlag p.pkLen k σ.mem (σ.gpr .rdi)) σ s)
    (fun σ s hp (hs : s = σ) => by rw [hs]; exact flagAt_ok .r8 k σ (flag_in hp))
    (flagAt_tr (by decide) fun x y ⟨σ₁, σ₂, _, _, hpub, h₁, h₂⟩ => by
      rw [show x = σ₁ from h₁, show y = σ₂ from h₂]; exact hpub.1)) ?_
  refine callFlag_tr (fun x y ⟨σ₁, σ₂, _, _, hpub, h₁, h₂⟩ => by
    rw [h₁.val, h₂.val]; exact hpub.2.2.2.2.2.2.2.2) ?_
  refine RelCT.callEx hK.ok hK.ct fun x y ⟨a, b, ⟨σ₁, σ₂, p₁, p₂, hpub, h₁, h₂⟩, x₁, y₁, hz⟩ => ?_
  have z₁ : k = .matrix → x.gpr .r8 ≠ 0 := fun hk => by rw [x₁.val]; exact (hz hk).1
  have z₂ : k = .matrix → y.gpr .r8 ≠ 0 := fun hk => by rw [y₁.val]; exact (hz hk).2
  replace h₁ := h₁.trans x₁
  replace h₂ := h₂.trans y₁
  refine ⟨callRd p x, callWr p x, callRd p y, callWr p y, kpre p₁ h₁ z₁, kpre p₂ h₂ z₂, ?_,
    Covers.append (kcov p₁ h₁) (kcovW p₁ h₁ z₁), kcovW p₁ h₁ z₁, Covers.append (kcov p₂ h₂) (kcovW p₂ h₂ z₂),
    kcovW p₂ h₂ z₂, by rw [h₁.gpr .rsp (by decide), h₂.gpr .rsp (by decide), hpub.2.2.2.2.1]⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hpub
  show _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [State.withRegions_gpr]
  · rw [ce_gpr h₁ (r := .rdi) (by decide) (by decide), ce_gpr h₂ (r := .rdi) (by decide) (by decide), e1]
  · rw [ce_gpr h₁ (r := .rsi) (by decide) (by decide), ce_gpr h₂ (r := .rsi) (by decide) (by decide), e2]
  · rw [ce_gpr h₁ (r := .rdx) (by decide) (by decide), ce_gpr h₂ (r := .rdx) (by decide) (by decide), e3]
  · rw [ce_gpr h₁ (r := .rcx) (by decide) (by decide), ce_gpr h₂ (r := .rcx) (by decide) (by decide), e4]
  · rw [ce_rsp h₁, ce_rsp h₂, e5]
  · exact (ce_vPk p₁ h₁).trans (e6.trans (ce_vPk p₂ h₂).symm)
  · exact (ce_vMu p₁ h₁).trans (e7.trans (ce_vMu p₂ h₂).symm)
  · exact (ce_vSig p₁ h₁).trans (e8.trans (ce_vSig p₂ h₂).symm)
  · rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), h₁.val, h₂.val]
    exact e9

end VG.Proof.MlDsa.X86_64.Verify
