module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyForm
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlDsa.RowsContract
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.Mem

/-!
# ML-DSA signing on x86-64: the entries

`vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix` are `entry n c key p` for
the two forms of a key: `r9` is the flag of the key, then a call of the signing
function `c` (`vg_mldsa*_sign_with_cache`), which uses the key's rows if `r9 ≠ 0`
(`callFlag`: a matrix key without rows can't sign, and there is no call).
Their contract is `signKE`, `signK` with a key of that form and without the
flag, with 8 more bytes of stack, for the return address of the call.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Impl.MlDsa (KeyForm signWords)
open VG.Impl.MlDsa.X86_64 (flagAt callFlag)
open VG.Proof.MlDsa.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep Rel2 relStart relInv)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- What an entry for a key of the form `k` with the flag `f` and `ρ` leaves
in `scratch`, which held `g`: what the signing function leaves (`keptSc`),
then `g` beyond what the function uses; all of `g` for a matrix key without
its rows, which can't sign. -/
def keptE (p : Params) (k : KeyForm) (f : BitVec 64) (ρ g : List Byte) : List Byte :=
  if k = .matrix ∧ f = 0 then g else keptSc p ρ f ++ g.drop (keptSc p ρ f).length

/-- An entry `(sk = rdi, mu = rsi, rnd = rdx, sig = rcx, scratch = r8) -> eax` for a key of the form
`k`, with `D` bytes of stack, and the leakage `signLeak` and the flag. -/
def signKE (p : Params) (k : KeyForm) (D : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, keySize p p.skLen k⟩, ⟨s.gpr .rsi, 64⟩, ⟨s.gpr .rdx, 32⟩] ∧
    s.wr = [⟨s.gpr .rcx, p.sigLen⟩, ⟨s.gpr .r8, 8 * signWords p k⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, keySize p p.skLen k⟩ ⟨s.gpr .rcx, p.sigLen⟩ ∧
    Region.Disjoint ⟨s.gpr .rdi, keySize p p.skLen k⟩ ⟨s.gpr .r8, 8 * signWords p k⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 64⟩ ⟨s.gpr .rcx, p.sigLen⟩ ∧ Region.Disjoint ⟨s.gpr .rsi, 64⟩ ⟨s.gpr .r8, 8 * signWords p k⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 32⟩ ⟨s.gpr .rcx, p.sigLen⟩ ∧ Region.Disjoint ⟨s.gpr .rdx, 32⟩ ⟨s.gpr .r8, 8 * signWords p k⟩ ∧
    Region.Disjoint ⟨s.gpr .rcx, p.sigLen⟩ ⟨s.gpr .r8, 8 * signWords p k⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, keySize p p.skLen k⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 64⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdx, 32⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, p.sigLen⟩ ∧
    (retR s).Disjoint ⟨s.gpr .r8, 8 * signWords p k⟩ ∧
    (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .rdi, keySize p p.skLen k⟩ ∧ (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .rsi, 64⟩ ∧
    (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .rdx, 32⟩ ∧ (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .rcx, p.sigLen⟩ ∧
    (below (s.gpr .rsp) D).Disjoint ⟨s.gpr .r8, 8 * signWords p k⟩ ∧
    (s.gpr .rdi).toNat + keySize p p.skLen k ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + 64 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 32 ≤ 2 ^ 64 ∧
    (s.gpr .rcx).toNat + p.sigLen ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8 * signWords p k ≤ 2 ^ 64 ∧
    D ≤ (s.gpr .rsp).toNat ∧ SecretHolds p k s.mem (s.gpr .rdi)
  post s s' :=
    Outcome (fun b => signMu p b (bytesAt s.mem (s.gpr .rdi) p.skLen) (bytesAt s.mem (s.gpr .rsi) 64)
      (bytesAt s.mem (s.gpr .rdx) 32)) ((s'.gpr .rax).setWidth 32) (bytesAt s'.mem (s.gpr .rcx) p.sigLen) ∧
    bytesAt s'.mem (s.gpr .r8) (8 * signWords p k) = keptE p k (keyFlag p.skLen k s.mem (s.gpr .rdi))
      ((bytesAt s.mem (s.gpr .rdi) p.skLen).take 32) (bytesAt s.mem (s.gpr .r8) (8 * signWords p k))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    signLeak p (bytesAt s₁.mem (s₁.gpr .rdi) p.skLen) (bytesAt s₁.mem (s₁.gpr .rsi) 64)
        (bytesAt s₁.mem (s₁.gpr .rdx) 32) =
      signLeak p (bytesAt s₂.mem (s₂.gpr .rdi) p.skLen) (bytesAt s₂.mem (s₂.gpr .rsi) 64)
        (bytesAt s₂.mem (s₂.gpr .rdx) 32) ∧
    keyFlag p.skLen k s₁.mem (s₁.gpr .rdi) = keyFlag p.skLen k s₂.mem (s₂.gpr .rdi)

/-- `signKE`, with the addresses of the functions `N` public too (`Abi.withFns`). -/
def signKEN (p : Params) (k : KeyForm) (D : Nat) (N : List String) : Contract isa :=
  { signKE p k D with pub := fun s₁ s₂ => (signKE p k D).pub s₁ s₂ ∧ ∀ f ∈ N, s₁.syms f = s₂.syms f }

/-- A state satisfying `signContract`'s precondition. -/
def signSat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x3000 | .rdx => 0x3100 | .rcx => 0x4000 | .r8 => 0x10000 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x3000, 64⟩, ⟨0x3100, 32⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, 8 * scratchWords p⟩]

theorem signKE_implies_of {p : Params} (hsat : ∃ s, (signContract p X86_64.abi 200).pre s) :
    (signKE p .encoded 200).Implies (signContract p X86_64.abi 200) where
  pre s h := by
    sig_pre [signContract, signSig, X86_64.abi, X86_64.argRegs] at h
    simp only [Nat.mul_comm (scratchWords p) 8] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23,
      a24, a25⟩ := h
    exact ⟨a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
      a25, a1, trivial⟩
  post := by
    intro s s' hp h
    replace h := h.1
    revert h hp s' s
    sig_implies_post [signContract, signSig, signKE, X86_64.abi, X86_64.argRegs]
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [signContract, signSig, signKE, X86_64.abi, X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8⟩ := h
    exact ⟨hdi, hsi, hdx, hcx, h8, hsp, hb, rfl⟩
  sat := hsat

/-- What `vg_mldsa*_sign` leaves in `scratch`, as numbers, of `ρ` and what it held. -/
def keepNX (p : Params) (ρ : List Byte) (g : List Nat) : List Nat :=
  (keptSc p ρ 0).map (·.toNat) ++ g.drop (keptSc p ρ 0).length

theorem signKE_implies {p : Params} (h3 : Ok3 p) :
    (signKE p .encoded 200).Implies (signContract p X86_64.abi 200) := by
  refine signKE_implies_of ?_
  rcases h3 with rfl | rfl | rfl
  · sig_implies_sat [signContract, signSig, X86_64.abi, X86_64.argRegs] [signSat] using signSat mlDsa44
  · sig_implies_sat [signContract, signSig, X86_64.abi, X86_64.argRegs] [signSat] using signSat mlDsa65
  · sig_implies_sat [signContract, signSig, X86_64.abi, X86_64.argRegs] [signSat] using signSat mlDsa87

theorem signKE_impliesK {p : Params} (h3 : Ok3 p) :
    (signKE p .encoded 200).Implies (signContractK p (keepNX p) X86_64.abi 200) where
  pre s h := (signKE_implies h3).pre s h
  post := by
    intro s s' hp h
    obtain ⟨h1, h2⟩ := h
    have h3 : Spec.Zeroize.left s'.mem (s.gpr .r8) (8 * scratchWords p) =
        keepNX p ((bytesAt s.mem (s.gpr .rdi) p.skLen).take 32) (Spec.Zeroize.left s.mem (s.gpr .r8) (8 * scratchWords p)) := by
      have e : 8 * signWords p .encoded = 8 * scratchWords p := rfl
      rw [e] at h2
      simp only [Spec.Zeroize.left, keepNX]
      rw [zb_eq, h2, keptE, ite_eq_right (fun h => nomatch h.1), List.map_append, List.map_drop, zb_eq,
        show keyFlag p.skLen .encoded s.mem (s.gpr .rdi) = 0 from rfl]
    have h := And.intro h1 h3
    clear h1 h2 h3
    revert h hp s' s
    sig_implies_post [signContractK, signPostK, signSig, signKE, X86_64.abi, X86_64.argRegs]
  pub := (signKE_implies h3).pub
  sat := (signKE_implies h3).sat

/-- A state satisfying `matrixSignContract`'s precondition. -/
noncomputable def matrixSignSat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x100000 | .rsi => 0x3000 | .rdx => 0x3100 | .rcx => 0x4000 | .r8 => 0x10000 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := secretMem p (fun _ => 0) 0x100000
  rd := [⟨0x100000, matrixSecretKeyBytes p⟩, ⟨0x3000, 64⟩, ⟨0x3100, 32⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, 8 * matrixScratchWords p⟩]

theorem matrixSign_sat {p : Params} (h3 : Ok3 p) : ∃ s, (matrixSignContract p X86_64.abi 200).pre s := by
  refine ⟨matrixSignSat p, ?_⟩
  have hk : MatrixSecretKey p (matrixSignSat p).mem 0x100000 := 
    secretMem_holds (by rcases h3 with rfl | rfl | rfl <;> decide)
  rcases h3 with rfl | rfl | rfl <;>
    sig_pre [matrixSignContract, matrixSignSig, X86_64.abi, X86_64.argRegs] <;> sig_and_intros
  all_goals first | exact hk | rfl | decide | exact Region.disjoint_of_sep (by decide)

/-- `matrixSign_sat` with the 232 bytes of stack of the function as emitted. -/
theorem matrixSign_sat232 {p : Params} (h3 : Ok3 p) : ∃ s, (matrixSignContract p X86_64.abi 232).pre s := by
  refine ⟨matrixSignSat p, ?_⟩
  have hk : MatrixSecretKey p (matrixSignSat p).mem 0x100000 := 
    secretMem_holds (by rcases h3 with rfl | rfl | rfl <;> decide)
  rcases h3 with rfl | rfl | rfl <;>
    sig_pre [matrixSignContract, matrixSignSig, X86_64.abi, X86_64.argRegs] <;> sig_and_intros
  all_goals first | exact hk | rfl | decide | exact Region.disjoint_of_sep (by decide)

/-- A state that meets `signContract`'s precondition with the 232 bytes of
stack of the function as emitted. -/
theorem sign_sat232 {p : Params} (h3 : Ok3 p) : ∃ s, (signContract p X86_64.abi 232).pre s := by
  rcases h3 with rfl | rfl | rfl
  · sig_implies_sat [signContract, signSig, X86_64.abi, X86_64.argRegs] [signSat] using signSat mlDsa44
  · sig_implies_sat [signContract, signSig, X86_64.abi, X86_64.argRegs] [signSat] using signSat mlDsa65
  · sig_implies_sat [signContract, signSig, X86_64.abi, X86_64.argRegs] [signSat] using signSat mlDsa87

theorem matrixSignKE_implies {p : Params} (h3 : Ok3 p) :
    (signKE p .matrix 200).Implies (matrixSignContract p X86_64.abi 200) where
  pre s h := by
    sig_pre [matrixSignContract, matrixSignSig, X86_64.abi, X86_64.argRegs] at h
    simp only [Nat.mul_comm (matrixScratchWords p) 8] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23,
      a24, a25, a26⟩ := h
    exact ⟨a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
      a25, a1, a26⟩
  post := by
    intro s s' hp h
    replace h := h.1
    revert h hp s' s
    sig_implies_post [matrixSignContract, matrixSignSig, signKE, X86_64.abi, X86_64.argRegs]
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [matrixSignContract, matrixSignSig, signKE, X86_64.abi, X86_64.argRegs] at h
    obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8⟩ := h
    obtain ⟨hf, hb⟩ := matrixLeak_inj hb
    exact ⟨hdi, hsi, hdx, hcx, h8, hsp, hb, hf⟩
  sat := matrixSign_sat h3

/-- What `vg_mldsa*_sign_prepared_matrix` leaves in `scratch`, as numbers, of
the key's flag `f`, `ρ` and what it held. -/
def keepNXM (p : Params) (f : BitVec 64) (ρ : List Byte) (g : List Nat) : List Nat :=
  if f = 0 then g else (keptSc p ρ f).map (·.toNat) ++ g.drop (keptSc p ρ f).length

theorem matrixSignKE_impliesK {p : Params} (h3 : Ok3 p) :
    (signKE p .matrix 200).Implies (matrixSignContractK p (keepNXM p) X86_64.abi 200) where
  pre s h := (matrixSignKE_implies h3).pre s h
  post := by
    intro s s' hp h
    obtain ⟨h1, h2⟩ := h
    have h3 : Spec.Zeroize.left s'.mem (s.gpr .r8) (8 * matrixScratchWords p) =
        keepNXM p (matrixKeyFlag p.skLen s.mem (s.gpr .rdi)) ((bytesAt s.mem (s.gpr .rdi) p.skLen).take 32)
          (Spec.Zeroize.left s.mem (s.gpr .r8) (8 * matrixScratchWords p)) := by
      have e : 8 * signWords p .matrix = 8 * matrixScratchWords p := rfl
      rw [e] at h2
      simp only [Spec.Zeroize.left, keepNXM]
      rw [zb_eq, h2, keptE, zb_eq, show keyFlag p.skLen .matrix s.mem (s.gpr .rdi) = matrixKeyFlag p.skLen s.mem (s.gpr .rdi)
        from rfl]
      by_cases hf : matrixKeyFlag p.skLen s.mem (s.gpr .rdi) = 0
      · rw [ite_eq_left ⟨rfl, hf⟩, ite_eq_left hf]
      · rw [ite_eq_right (fun h => hf h.2), ite_eq_right hf, List.map_append, List.map_drop]
    have h := And.intro h1 h3
    clear h1 h2 h3
    revert h hp s' s
    sig_implies_post [matrixSignContractK, matrixSignPostK, matrixSignSig, signKE, X86_64.abi, X86_64.argRegs]
  pub := (matrixSignKE_implies h3).pub
  sat := (matrixSignKE_implies h3).sat

section
variable {p : Params} {k : KeyForm} {S : Nat} {σ s : State} (hp : (signKE p k (S + 8)).pre σ)
  (hs : Moved .r9 (keyFlag p.skLen k σ.mem (σ.gpr .rdi)) σ s) (hz : k = .matrix → s.gpr .r9 ≠ 0)

omit hp hs in
include hz in
/-- What the function uses of `scratch` is what its caller gives. -/
theorem scL_le_words : scL p s ≤ 8 * signWords p k := by
  cases k
  · exact scL_le p s
  · rw [scL, ite_eq_right (hz rfl)]
    simp only [wsLen, signWords, matrixScratchWords]; omega_using []

include hp hs

/-- What the call may read: of the key, what its flag says the function uses. -/
abbrev callRd (p : Params) (s : State) : List Region := [⟨s.gpr .rdi, skL p s⟩, ⟨s.gpr .rsi, 64⟩, ⟨s.gpr .rdx, 32⟩]

/-- What the call may write: of `scratch`, what the key's flag says the function uses. -/
abbrev callWr (p : Params) (s : State) : List Region := [⟨s.gpr .rcx, p.sigLen⟩, ⟨s.gpr .r8, scL p s⟩]

omit hp in
theorem ce_gpr {r : Reg} (h1 : r ≠ .rsp) (h2 : r ≠ .r9) : s.callEntry.gpr r = σ.gpr r := by
  rw [State.callEntry_gpr _ h1, hs.gpr r h2]

omit hp in
theorem ce_rsp : s.callEntry.gpr .rsp = σ.gpr .rsp - 8 := by
  rw [State.callEntry_rsp, hs.gpr .rsp (by decide)]

omit hp in
/-- The return address of the call is below `rsp`, apart from the buffers. -/
theorem ce_bytes (hS : S < 2 ^ 32) {a : Addr} {len : Nat} (hd : (below (σ.gpr .rsp) (S + 8)).Disjoint ⟨a, len⟩)
    (hl : len ≤ 2 ^ 64) :
    bytesAt s.callEntry.mem a len = bytesAt σ.mem a len := by
  have hf : Frame [below (σ.gpr .rsp) 8] σ.mem s.callEntry.mem := by
    rw [State.callEntry_mem, hs.mem, hs.gpr .rsp (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine VG.Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) hl
  rw [List.mem_singleton] at hr; subst hr
  exact (hd.sub_left (below_sub (by omega_using []) (by omega_using [hS]))).symm

omit hp in
theorem ce_skL : skL p s = keyUse p p.skLen (keyFlag p.skLen k σ.mem (σ.gpr .rdi)) := by
  simp only [skL, hs.val, matrixSecretKeyBytes]

omit hp in
theorem ce_skL_le : skL p s ≤ keySize p p.skLen k := by
  rw [ce_skL hs]; exact keyUse_le p p.skLen k _ _

include hz in
theorem kpre (hS : S < 2 ^ 32) : (signK p S).pre (s.callEntry.withRegions (callRd p s) (callWr p s)) := by
  have hp' := hp
  obtain ⟨-, hwr, d1, d2, d3, d4, d5, d6, d7, r1, r2, r3, r4, r5, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hk⟩ := hp'
  have hle := ce_skL_le hs
  have hsub : Region.Sub ⟨σ.gpr .rdi, skL p s⟩ ⟨σ.gpr .rdi, keySize p p.skLen k⟩ := Region.sub_prefix hle
  have hL : ∀ rd wr, skL p (s.callEntry.withRegions rd wr) = skL p s := fun rd wr => by
    simp only [skL, State.withRegions_gpr, State.callEntry_gpr s (show Reg.r9 ≠ .rsp by decide)]
  have hN : ∀ rd wr, scL p (s.callEntry.withRegions rd wr) = scL p s := fun rd wr => by
    simp only [scL, State.withRegions_gpr, State.callEntry_gpr s (show Reg.r9 ≠ .rsp by decide)]
  have hsubN : Region.Sub ⟨σ.gpr .r8, scL p s⟩ ⟨σ.gpr .r8, 8 * signWords p k⟩ := Region.sub_prefix (scL_le_words hz)
  have h9 : s.callEntry.gpr .r9 = keyFlag p.skLen k σ.mem (σ.gpr .rdi) := by
    rw [State.callEntry_gpr _ (by decide), hs.val]
  have e1 := ce_gpr hs (r := .rdi) (by decide) (by decide)
  have e2 := ce_gpr hs (r := .rsi) (by decide) (by decide)
  have e3 := ce_gpr hs (r := .rdx) (by decide) (by decide)
  have e4 := ce_gpr hs (r := .rcx) (by decide) (by decide)
  have e5 := ce_gpr hs (r := .r8) (by decide) (by decide)
  have g1 := hs.gpr .rdi (by decide)
  have g2 := hs.gpr .rsi (by decide)
  have g3 := hs.gpr .rdx (by decide)
  have g4 := hs.gpr .rcx (by decide)
  have g5 := hs.gpr .r8 (by decide)
  have er := ce_rsp hs
  have hret : Region.Sub (retR s.callEntry) (below (σ.gpr .rsp) (S + 8)) := by
    rw [retR, er]; exact below_sub (sp := σ.gpr .rsp) (a := 8) (by omega_using []) (by omega_using [hS])
  have hbel : Region.Sub (below (s.callEntry.gpr .rsp) S) (below (σ.gpr .rsp) (S + 8)) := by
    rw [er]; exact below_callee _ S
  have hsp' : S ≤ (s.callEntry.gpr .rsp).toNat := by
    rw [er, BitVec.toNat_sub]; have := (σ.gpr .rsp).isLt
    simp only [show (8 : BitVec 64).toNat = 8 from rfl]; omega_using [hsp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsp', ?_⟩
  all_goals simp only [hL, hN, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, e1, e2, e3, e4, e5]
  · simp only [callRd, g1, g2, g3]
  · simp only [callWr, g4, g5]
  · exact d1.sub_left hsub
  · exact (d2.sub_left hsub).sub_right hsubN
  · exact d3
  · exact d4.sub_right hsubN
  · exact d5
  · exact d6.sub_right hsubN
  · exact d7.sub_right hsubN
  · exact (k1.sub_left hret).sub_right hsub
  · exact k2.sub_left hret
  · exact k3.sub_left hret
  · exact k4.sub_left hret
  · exact (k5.sub_left hret).sub_right hsubN
  · exact (k1.sub_left hbel).sub_right hsub
  · exact k2.sub_left hbel
  · exact k3.sub_left hbel
  · exact k4.sub_left hbel
  · exact (k5.sub_left hbel).sub_right hsubN
  · omega_using [hle, n1]
  · exact n2
  · exact n3
  · exact n4
  · have := scL_le_words (p := p) hz; omega_using [this, n5]
  · intro h
    have hb := ce_bytes hs hS k1 (by omega_using [n1])
    have hk' : SecretHolds p k s.callEntry.mem (σ.gpr .rdi) := SecretHolds.congr hb hk
    show KeyRows p _
    simp only [KeyRows, State.withRegions_gpr, State.withRegions_mem, e1]
    exact KeyHolds.rows hk' (by rw [keyFlag_congr hb, ← h9]; exact h)

omit hp hs in
/-- What the entry leaves in `scratch`, from what the function leaves in the part it uses. -/
theorem keptE_call {f : BitVec 64} {ρ : List Byte} {m m' : Mem} {a : Addr} {L : Nat} (hz : ¬ (k = .matrix ∧ f = 0))
    (hl : (keptSc p ρ f).length ≤ L)
    (h₁ : bytesAt m' a (keptSc p ρ f).length = keptSc p ρ f)
    (h₂ : bytesAt m' (a + BitVec.ofNat 64 (keptSc p ρ f).length) (L - (keptSc p ρ f).length) =
      bytesAt m (a + BitVec.ofNat 64 (keptSc p ρ f).length) (L - (keptSc p ρ f).length)) :
    bytesAt m' a L = keptE p k f ρ (bytesAt m a L) := by
  obtain e : L = (keptSc p ρ f).length + (L - (keptSc p ρ f).length) := by omega_using [hl]
  rw [keptE, ite_eq_right hz, e, VG.Proof.MlKem.bytesAt_add, VG.Proof.MlKem.bytesAt_add, h₁, h₂,
    List.drop_left' (by simp only [bytesAt, List.length_map, List.length_range])]

include hz in
theorem kpost (hS : S < 2 ^ 32) {s' s₂ : State} (hm : s₂.mem = s'.mem) (hax : s₂.gpr .rax = s'.gpr .rax)
    (h : (signK p S).post (s.callEntry.withRegions (callRd p s) (callWr p s)) s₂)
    (hfr : bytesAt s'.mem (σ.gpr .r8 + BitVec.ofNat 64 (scL p s)) (8 * signWords p k - scL p s) =
      bytesAt σ.mem (σ.gpr .r8 + BitVec.ofNat 64 (scL p s)) (8 * signWords p k - scL p s)) :
    (signKE p k (S + 8)).post σ s' := by
  have hp' := hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, k1, k2, k3, _, _, n1, n2, n3, _, _, _⟩ := hp'
  have hle := len_le_size p p.skLen k
  obtain ⟨h', hk⟩ := h
  simp only [State.withRegions_gpr, State.withRegions_mem] at h' hk
  have e9 : s.callEntry.gpr .r9 = keyFlag p.skLen k σ.mem (σ.gpr .rdi) := by
    rw [State.callEntry_gpr _ (by decide), hs.val]
  have hL : scL p (s.callEntry.withRegions (callRd p s) (callWr p s)) = scL p s := by
    simp only [scL, State.withRegions_gpr, State.callEntry_gpr s (show Reg.r9 ≠ .rsp by decide)]
  rw [ce_gpr hs (r := .rdi) (by decide) (by decide), ce_gpr hs (r := .rsi) (by decide) (by decide),
    ce_gpr hs (r := .rdx) (by decide) (by decide), ce_gpr hs (r := .rcx) (by decide) (by decide),
    ce_bytes hs hS (k1.sub_right (Region.sub_prefix hle)) (by omega_using [n1, hle]),
    ce_bytes hs hS k2 (by omega_using []), ce_bytes hs hS k3 (by omega_using []), hm, hax] at h'
  rw [hL, ce_gpr hs (r := .rdi) (by decide) (by decide), ce_gpr hs (r := .r8) (by decide) (by decide),
    ce_bytes hs hS (k1.sub_right (Region.sub_prefix hle)) (by omega_using [n1, hle]), hm, e9] at hk
  have hlen : (keptSc p ((bytesAt σ.mem (σ.gpr .rdi) p.skLen).take 32) (keyFlag p.skLen k σ.mem (σ.gpr .rdi))).length =
      scL p s := by
    rw [length_keptSc, scL, hs.val]
  refine ⟨h', keptE_call (fun ⟨hk', hf⟩ => hz hk' (by rw [hs.val]; exact hf)) (by rw [hlen]; exact scL_le_words hz)
    (by rw [hlen]; exact hk) (by rw [hlen]; exact hfr)⟩

include hz in
theorem kcovW : Covers (callWr p s) s.wr := by
  refine Covers.of_sub fun r hr => ?_
  rw [hs.wr, hp.2.1]
  simp only [callWr, hs.gpr .rcx (by decide), hs.gpr .r8 (by decide), List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨σ.gpr .rcx, p.sigLen⟩, by simp, 0, by simp, by simp⟩
  · exact ⟨⟨σ.gpr .r8, 8 * signWords p k⟩, by simp, 0, by simp, by simpa using scL_le_words (p := p) hz⟩

include hz in
theorem kcov : Covers (callRd p s ++ callWr p s) (s.rd ++ s.wr) := by
  have hle := ce_skL_le hs
  refine Covers.append (Covers.of_sub fun r hr => ?_) (kcovW hp hs hz)
  rw [hs.rd, hp.1]
  simp only [callRd, hs.gpr .rdi (by decide), hs.gpr .rsi (by decide), hs.gpr .rdx (by decide), List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨⟨σ.gpr .rdi, keySize p p.skLen k⟩, by simp, 0, by simp, by simpa using hle⟩
  · exact ⟨⟨σ.gpr .rsi, 64⟩, by simp, 0, by simp, by simp⟩
  · exact ⟨⟨σ.gpr .rdx, 32⟩, by simp, 0, by simp, by simp⟩

end

/-- The flag of a matrix key is in what the function may read. -/
theorem flag_in {p : Params} {k : KeyForm} {D : Nat} {σ : State} (hp : (signKE p k D).pre σ) (hk : k = .matrix) :
    InRegions (σ.rd ++ σ.wr) (σ.gpr .rdi + BitVec.ofNat 64 p.skLen) 8 := by
  subst hk
  have n1 : (σ.gpr .rdi).toNat + matrixKeyBytes p p.skLen ≤ 2 ^ 64 :=
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨σ.gpr .rdi, matrixKeyBytes p p.skLen⟩, by rw [hp.1]; simp [keySize], flag_contains n1⟩

/-- A signing function on `μ` with the flag in `r9`, with `S` bytes of stack,
that calls the functions `N` by their addresses. -/
structure KernelFn (p : Params) (S : Nat) (N : List String) (c : Prog isa) : Prop where
  ok : ∀ s, (signK p S).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (signK p S).post s s'
  ct : ConstantTime isa (signK p S).pre (signKN p S N).pub c
  sp : SpSafe c
  depth : c.x86_64Depth ≤ S
  hS : S < 2 ^ 32

theorem entry_correct {p : Params} {k : KeyForm} {S : Nat} {N : List String} {n : String} {c : Prog isa}
    (hK : KernelFn p S N c) (σ : State) (hpre : (signKEN p k (S + 8) N).pre σ) :
    ∃ t s', Exec isa (entry n c k p) σ t s' ∧ abiPreserved σ s' ∧ (signKEN p k (S + 8) N).post σ s' := by
  have hp' := hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, r4, r5, _, _, _, _, _, _, _, _, _, _, hsp, hkey⟩ := hp'
  have hdep := hK.depth
  have hS := hK.hS
  have main : WP isa (entry n c k p) σ fun s' => abiPreserved σ s' ∧ (signKE p k (S + 8)).post σ s' := by
    unfold entry
    refine WP.seq (WP.mono (flagAt_ok .r9 k σ (flag_in hpre)) fun s hs => ?_)
    refine callFlag_ok (fun s₁ hs₁ hz => ?_) fun hk h9 s' hs' => ?_
    swap
    · refine ⟨⟨fun r hr => ?_, by rw [hs'.mem, hs.mem], by rw [hs'.mx, hs.mx]⟩, .inr ⟨by rw [hs'.val]; rfl, ?_⟩, ?_⟩
      · have : r ≠ .rax ∧ r ≠ .r9 := by
          simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs'.gpr r this.1, hs.gpr r this.2]
      · subst hk
        exact signMu_none_flag hkey (hs.val.symm.trans h9)
      · rw [hs'.mem, hs.mem, keptE, ite_eq_left ⟨hk, hs.val.symm.trans h9⟩]
    rw [← hs₁.val] at hz
    replace hs := hs.trans hs₁
    clear hs₁
    generalize s₁ = s at hs hz ⊢
    refine WP.callF hK.ok hK.sp (by omega_using [hdep, hS]) (kpre hpre hs hz hS)
      (kcov hpre hs hz) (kcovW hpre hs hz) fun s' _ _ hcs hf hpost hmx => ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
    · rw [hcs r hr, hs.gpr r (by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    · rw [hs.gpr .rsp (by decide), hs.mem] at hf
      refine hf.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      rcases List.mem_append.mp hr with hr | hr
      · simp only [callWr, hs.gpr .rcx (by decide), hs.gpr .r8 (by decide), List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [r4, r5.sub_right (Region.sub_prefix (scL_le_words hz))]
      · rw [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint_below _ (by omega_using [hdep, hS])
    · rw [hmx, hs.mx]
    · obtain ⟨s₂, hm₂, hg₂, hq⟩ := hpost
      rw [hs.gpr .rsp (by decide), hs.mem] at hf
      have q := hpre
      obtain ⟨_, _, _, _, _, _, _, _, d7, _, _, _, _, _, _, _, _, _, k5, _, _, _, _, n5, _, _⟩ := q
      have hsc := scL_le_words (p := p) hz
      have hT : Region.Sub ⟨σ.gpr .r8 + BitVec.ofNat 64 (scL p s), 8 * signWords p k - scL p s⟩
          ⟨σ.gpr .r8, 8 * signWords p k⟩ := Offset.sub_base _ (by omega_using [hsc])
      refine kpost hpre hs hz hS hm₂ (hg₂ _ (by decide)) hq (VG.Proof.MlKem.bytesAt_frame hf (fun r hr => ?_)
        (by omega_using [hsc, n5]))
      simp only [callWr, hs.gpr .rcx (by decide), hs.gpr .r8 (by decide), List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (d7.sub_right hT).symm
      · exact Offset.disjoint_base _ (Nat.le_refl _) (by omega_using [hsc, n5])
      · exact ((k5.sub_left fun x hx => VG.Offset.below_mono (σ.gpr .rsp) (show Code.x86_64Depth c + 8 ≤ S + 8 by
          omega_using [hdep]) (by omega_using [hS]) x hx).sub_right hT).symm
  obtain ⟨t, s', he, ha, hq⟩ := main
  exact ⟨t, s', he, ha, hq⟩

theorem entry_ct {p : Params} {k : KeyForm} {S : Nat} {N : List String} {n : String} {c : Prog isa}
    (hK : KernelFn p S N c) :
    ConstantTime isa (signKEN p k (S + 8) N).pre (signKEN p k (S + 8) N).pub (entry n c k p) := by
  have hS := hK.hS
  refine relStart (Q := fun _ _ => True) ?_
  unfold entry
  refine RelCT.seq (relInv (I' := fun σ s => Moved .r9 (keyFlag p.skLen k σ.mem (σ.gpr .rdi)) σ s)
    (fun σ s hp (hs : s = σ) => by rw [hs]; exact flagAt_ok .r9 k σ (flag_in hp))
    (flagAt_tr (by decide) fun x y ⟨σ₁, σ₂, _, _, hpub, h₁, h₂⟩ => by
      rw [show x = σ₁ from h₁, show y = σ₂ from h₂]; exact hpub.1.1)) ?_
  refine callFlag_tr (fun x y ⟨σ₁, σ₂, _, _, hpub, h₁, h₂⟩ => by
    rw [h₁.val, h₂.val]; exact hpub.1.2.2.2.2.2.2.2) ?_
  refine RelCT.callEx (k := signKN p S N) hK.ok hK.ct fun x y ⟨a, b, ⟨σ₁, σ₂, p₁, p₂, ⟨hpub, hN⟩, h₁, h₂⟩, x₁, y₁, hz⟩ => ?_
  have z₁ : k = .matrix → x.gpr .r9 ≠ 0 := fun hk => by rw [x₁.val]; exact (hz hk).1
  have z₂ : k = .matrix → y.gpr .r9 ≠ 0 := fun hk => by rw [y₁.val]; exact (hz hk).2
  replace h₁ := h₁.trans x₁
  replace h₂ := h₂.trans y₁
  refine ⟨callRd p x, callWr p x, callRd p y, callWr p y, kpre p₁ h₁ z₁ hS, kpre p₂ h₂ z₂ hS, ⟨?_, fun f hf => ?_⟩,
    kcov p₁ h₁ z₁, kcovW p₁ h₁ z₁, kcov p₂ h₂ z₂, kcovW p₂ h₂ z₂, by rw [h₁.gpr .rsp (by decide), h₂.gpr .rsp (by decide),
      hpub.2.2.2.2.2.1]⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hpub
    have q₁ := p₁; have q₂ := p₂
    have hle := len_le_size p p.skLen k
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, k1, k2, k3, _, _, n1, n2, n3, _, _, _⟩ := q₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, l1, l2, l3, _, _, m1, m2, m3, _, _, _⟩ := q₂
    show _ = _ ∧ _
    simp only [State.withRegions_gpr, State.withRegions_mem]
    rw [ce_gpr h₁ (r := .rdi) (by decide) (by decide), ce_gpr h₁ (r := .rsi) (by decide) (by decide),
      ce_gpr h₁ (r := .rdx) (by decide) (by decide), ce_gpr h₁ (r := .rcx) (by decide) (by decide),
      ce_gpr h₁ (r := .r8) (by decide) (by decide), ce_rsp h₁,
      ce_gpr h₂ (r := .rdi) (by decide) (by decide), ce_gpr h₂ (r := .rsi) (by decide) (by decide),
      ce_gpr h₂ (r := .rdx) (by decide) (by decide), ce_gpr h₂ (r := .rcx) (by decide) (by decide),
      ce_gpr h₂ (r := .r8) (by decide) (by decide), ce_rsp h₂,
      ce_bytes h₁ hS (k1.sub_right (Region.sub_prefix hle)) (by omega_using [n1, hle]),
      ce_bytes h₁ hS k2 (by omega_using []), ce_bytes h₁ hS k3 (by omega_using []),
      ce_bytes h₂ hS (l1.sub_right (Region.sub_prefix hle)) (by omega_using [m1, hle]),
      ce_bytes h₂ hS l2 (by omega_using []), ce_bytes h₂ hS l3 (by omega_using []),
      State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), h₁.val, h₂.val]
    exact ⟨e1, e2, e3, e4, e5, by rw [e6], e7, e8⟩
  · show x.syms f = y.syms f
    rw [h₁.sy, h₂.sy]; exact hN f hf

end VG.Proof.MlDsa.X86_64.Sign
