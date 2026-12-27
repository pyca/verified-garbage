module

public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# ML-DSA key generation on x86 (32-bit): the samplers

Each entry of `s₁ ‖ s₂` (`expS_piece`): its seed set, the sampler called, its
result ANDed into `oACC` and the polynomial masked with it (`maskA`), which
keeps `KSamp` for one more entry. The entries of `Â` are sampled in the rows
(`Inst.lean`'s `expA_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.KeyGen

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top
open VG.Impl.MlDsa.X86.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly rejBoundedPoly toRq)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (seedA seedS Small Good)
open VG.Spec.Sha3 (bytesAt)

/-- The taint check of the mask is the same for every polynomial. -/
theorem maskA_tt (po : Nat) : (VG.X86.taint.check (τr [.esi]) (maskA oACC po)
    (VG.Taint.hintOf VG.X86.taint (τr [.esi]) (maskA oACC 0))).isSome = true := by
  kernel_rfl

theorem ifp {α : Sort _} {p : Prop} [Decidable p] (h : p) (a b : α) : (if p then a else b) = a := ite_eq_left_iff.mpr fun h' => absurd h h'
theorem ifn {α : Sort _} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) : (if p then a else b) = b := ite_eq_right_iff.mpr fun h' => absurd h' h

/-! ## The seeds, as bytes -/

theorem seedA_eq (ρ : List Byte) (r s : Nat) :
    seedA ρ r s = ρ ++ ([BitVec.ofNat 8 s] ++ [BitVec.ofNat 8 r]) := by
  simp only [seedA, Proof.MlDsa.KeyGen.integerToBytes_one, List.append_assoc]

theorem seedS_eq (ρ' : List Byte) {r : Nat} (hr : r < 256) :
    seedS ρ' r = ρ' ++ ([BitVec.ofNat 8 r] ++ [0]) := by
  simp only [seedS, Proof.MlDsa.KeyGen.integerToBytes_two hr]; rfl

theorem eta_of {p : Params} (hF : PFacts p) : p.η = 2 ∨ p.η = 4 := by
  rcases hF.eta with ⟨h, _⟩ | ⟨h, _⟩
  exacts [.inl h, .inr h]

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p)
include hP hF

/-! ## An entry of `s₁ ‖ s₂` -/

/-- Before the call of `RejBoundedPoly` for entry `r`. -/
structure SS2 (p : Params) (r : Nat) (s₀ s : State) : Prop extends KSamp p r s₀ s where
  seed : bytesAt s.mem (Buf.addr s₀ (sb oSB 66)) 66 = seedS (rho'Of p s₀) r

/-- After it. -/
structure SS3 (p : Params) (r : Nat) (s₀ s : State) : Prop where
  kb : KB p s₀ s
  ex : ∃ (A : Nat → Poly) (S : Nat → IPoly), (∀ r' < r, PolyIs s.mem (Buf.addr s₀ (sB r')) (toRq (S r')) ∧ Small p.η (S r')) ∧
    Good p (xiOf s₀) 0 r A S (accV s₀ s)
  red : s.gpr .eax = 1 → Reduced s.mem (Buf.addr s₀ (sB r))
  out : Spec.MlDsa.Outcome (fun b => (rejBoundedPoly p.η b.rejBounded (seedS (rho'Of p s₀) r)).map toRq)
    (s.gpr .eax) (polyAt s.mem (Buf.addr s₀ (sB r)))

theorem expS_piece {r : Nat} (hr : r < p.ℓ + p.k) :
    KP p (KSamp p r) (KSamp p (r + 1)) (expS P p r) := by
  have hk := hF.k; have hl := hF.l
  have hr256 : r < 256 := by omega_arith
  unfold expS
  refine Piece.seq (B := SS2 p r)
    (st8_piece (Y := YK p) (oSB + 64) r (by layd) (ht := .block []) (by kernel_rfl)
      (fun _ _ _ h => h.kb.ctx) fun s₀ s s' hp h h' m' =>
        ⟨h.keep hp (N := 0) (by omega_arith) ⟨by layd, by layd, fun _ _ => by layd⟩ (m' ▸ frW8) h', ?_⟩) ?_
  · have k64 := keepBytes hp (N := 0) (stkN (by omega_arith)) (b := sb oSB 64) (by layd) (m' ▸ frW8)
    have k65 := keepBytes hp (N := 0) (stkN (by omega_arith)) (b := sb (oSB + 65) 1) (by layd) (m' ▸ frW8)
    rw [show (66 : Nat) = 64 + (1 + 1) from rfl, bytes_cat hp _ (l₁ := 64) (by layd) (by layd),
      bytes_cat hp _ (l₁ := 1) (l₂ := 1) (by layd) (by layd), k64, show oSB + 64 + 1 = oSB + 65 from rfl, k65,
      h.kb.sbb, h.kb.z, seedS_eq _ hr256, m', YK_sc, st8_bytes]
  refine Piece.seq (B := SS3 p r) (rejBounded_piece (Y := YK p) hP.rejBounded kS oSB p.η kS (oP r)
    kS oSS (eta_of hF) (by layd) (Nat.le_of_eq (YK_stk p).symm) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ h => h.kb.ctx) (fun s₀ s₀' s s' _ _ hq h h' => by rw [h.seed, h'.seed, (TPub.leak hq).2 r hr])
    fun s₀ s s' hp h h' fr red out => ?_) ?_
  · obtain ⟨A, S, hS, hG⟩ := h.ex
    have sf : SafeS p r [sB r, ssB 2048] := ⟨by layd, by layd, fun _ _ => by layd⟩
    refine ⟨h.kb.keep hp (N := 80) (by omega_arith) sf.kb fr h', ⟨A, S, fun r' hr' => ⟨keepPolyD hp (stkN (by omega_arith)) (sf.s r' hr') fr (hS r' hr').1,
        (hS r' hr').2⟩, ?_⟩, red, ?_⟩
    · rw [acc_keep hp (N := 80) (by omega_arith) sf.acc fr]; exact hG
    · rw [← h.seed]; exact out
  refine maskA_piece (Y := YK p) oACC (oP r) (by layd) (maskA_tt _) (fun _ _ _ h => h.kb.ctx)
    fun s₀ s s' hp h h' fr ha hc => ?_
  simp only [YK_sc] at fr ha hc
  obtain ⟨A, S, hS, hG⟩ := h.ex
  have r01 : s.gpr .eax = 0 ∨ s.gpr .eax = 1 := Proof.MlDsa.KeyGen.outcome_01 h.out
  obtain ⟨m1, m0⟩ := Proof.MlDsa.KeyGen.masked r01 hc
  have fr' := fr2 fr
  have sk : safeKB p [sb oACC 4, sB r] = true := by layd
  have ss : ∀ r' < r, (YK p).apart (sB r') [sb oACC 4, sB r] = true := fun _ _ => by layd
  have ea : accV s₀ s' = accV s₀ s &&& s.gpr .eax := ha
  obtain ⟨z, hz, hz1, hz0, hG'⟩ := Proof.MlDsa.KeyGen.good_S hr hG h.out
  refine ⟨h.kb.keep hp (N := 0) (by omega_arith) sk fr' h', A, fun r' => if r' = r then z else S r',
    fun r' hr' => ?_, by rw [ea]; exact hG'⟩
  dsimp only
  rcases (by omega_arith : r' < r ∨ r' = r) with hr' | rfl
  · rw [ifn (by omega_arith)]
    exact ⟨keepPolyD hp (stkN (by omega_arith)) (ss r' hr') fr' (hS r' hr').1, (hS r' hr').2⟩
  · rw [ifp rfl]
    refine ⟨?_, hz⟩
    rcases r01 with e0 | e1
    · rw [hz0 (by rw [e0]; decide)]; exact m0 e0
    · rw [hz1 e1, ← (m1 e1).2.1]; exact ⟨(m1 e1).2.2 (h.red e1), rfl⟩

end

/-! ## The samplers, in sequence -/

theorem seqR_piece {Pre : State → Prop} {Pub : State → State → Prop} {f : Nat → Prog isa}
    {I : Nat → State → State → Prop} :
    ∀ (n a : Nat), (∀ k, a ≤ k → k < a + n → Piece Pre Pub (I k) (I (k + 1)) (f k)) →
      Piece Pre Pub (I a) (I (a + n)) (seqR f a n)
  | 0, a, _ => ⟨fun _ _ _ h => WP.block_nil_iff.mpr h, fun _ _ _ _ _ => RelCT.nil fun _ _ _ => trivial⟩
  | n + 1, a, h => by
    refine Piece.seq (h a (Nat.le_refl _) (by omega_arith)) ?_
    rw [show a + (n + 1) = a + 1 + n by omega_arith]
    exact seqR_piece n (a + 1) fun k h₁ h₂ => h k (by omega_arith) (by omega_arith)

end VG.Proof.MlDsa.X86.KeyGen
