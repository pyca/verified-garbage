module

import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Call3
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MatrixMask
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import all Init.Data.Nat.Bitwise.Basic

/-! ### `MlDsa.AArch64.KeyGen.Seed4`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Proof.MlKem.AArch64 (Keep Only)
open VG.Spec.MlDsa (Params Poly IPoly)
open VG.Proof.MlDsa (Reduced PolyIs polyAt poly4 seed4)
open VG.Proof.MlDsa.KeyGen (seedA)
open VG.Spec.Sha3 (bytesAt)

theorem copySeed_generic {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s)
    {j : Nat} (hsrc : inB (rbs++wbs) (sc oSA) 32 = true)
    (hdst : inB wbs (sc (oSA4+34*j)) 32 = true)
    (hsep : sepB rbs wbs (sc oSA) 32 (sc (oSA4+34*j)) 32 = true) :
    WP isa (.block (copySeed j)) s fun t =>
      PPostB S s t [(sc (oSA4+34*j),32)] ∧ Keep [.x9,.x10] s t ∧
        bytesAt t.mem (pa s (sc (oSA4+34*j))) 32 = bytesAt s.mem (pa s (sc oSA)) 32 := by
  unfold copySeed
  refine lea_ok (by decide) _ fun s1 h1 e1 => ?_
  have eD : s1.gpr .x10 = pa s (sc (oSA4+34*j)) := e1
  have hin : Covers [⟨s.gpr .x28+BitVec.ofNat 64 oSA,32⟩] (s1.rd++s1.wr) := by
    rw [h1.rd,h1.wr]
    change Covers [⟨pa s (sc oSA),32⟩] (s.rd++s.wr)
    exact L.cR hsrc
  have hout : Covers [⟨pa s (sc (oSA4+34*j))+BitVec.ofNat 64 0,32⟩] s1.wr := by
    rw [h1.wr,VG.Proof.MlKem.AArch64.ptr_zero]
    exact L.cW hdst
  refine WP.mono (Proof.MlKem.AArch64.KeyGen.copy_ok (S := s.gpr .x28)
    (D := pa s (sc (oSA4+34*j))) (sb := .x28) (db := .x10) (so := oSA) (dO := 0) (by decide) (by decide) (by decide) (by decide)
    (by
      rw [VG.Proof.MlKem.AArch64.ptr_zero]
      change (⟨pa s (sc oSA),32⟩ : Region).Disjoint ⟨pa s (sc (oSA4+34*j)),32⟩
      exact L.disj hsep)
    (h1.get .x28) eD hin hout) fun t ⟨h2,hf,hb⟩ => ?_
  rw [VG.Proof.MlKem.AArch64.ptr_zero] at hf hb
  have ht : Keep [.x9,.x10] s t := (h1.keep.trans h2).mono (by simp)
  refine ⟨postB_of_keep ht (by decide) ?_,ht,?_⟩
  · rw [← h1.mem]; exact hf
  · rw [hb,h1.mem]

theorem copySeed_ok {S : Nat} {p : Params} (hF : PFacts p) {s : State} (L : Lay S kgR (kgW p) s)
    {j : Nat} (hj : j < 3) : WP isa (.block (copySeed j)) s fun t =>
      PPostB S s t [(sc (oSA4+34*j),32)] ∧ Keep [.x9,.x10] s t ∧
        bytesAt t.mem (pa s (sc (oSA4+34*j))) 32 = bytesAt s.mem (pa s (sc oSA)) 32 := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k; have hsc := kg_eq p
  exact copySeed_generic L (by layd) (by layd) (by layd)

structure GS (p : Params) (σ : State) (e j : Nat) (s : State) : Prop where
  ks : KSamp p σ e 0 s
  done : ∀ k < j,bytesAt s.mem (pa s (sc (oSA4+34*k))) 34 =
    seedA (rhoOf p σ) ((e+k)/p.ℓ) ((e+k)%p.ℓ)

end VG.Proof.MlDsa.AArch64.KeyGen

namespace VG.Proof.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params)

theorem slots_taint (l e : Nat) :
    (taint.check (Taint.ofRegs [.x28]) (setIdx3 l e)
      (.seq (Taint.ofRegs [.x28]) (.block []) (.call (.block [])))).isSome = true := by
  with_unfolding_all rfl

end VG.Proof.MlDsa.AArch64.KeyGen

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.KeyGen
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.KeyGen
open VG.Spec.MlDsa (Params Poly rejNTTPoly minBounds)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs poly4 seed4)
open VG.Proof.MlDsa.KeyGen (seedA ifp ifn masked_one masked_zero)
open VG.Spec.Sha3 (bytesAt)

theorem seed3_eq {p : Params} {σ : State} {e : Nat} {s : State} (h : GS p σ e 3 s) {k : Nat} (hk : k < 3) :
    seed4 s.mem (pa s (sc oSA4)) k = seedA (rhoOf p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := by
  unfold seed4
  rw [show pa s (sc oSA4) + BitVec.ofNat 64 (34 * k) = pa s (sc (oSA4 + 34 * k)) from sc_add _ _ _]
  exact h.done k hk

theorem bytes102 (m : Mem) (P : Addr) : bytesAt m P 102 = bytesAt m P 34 ++ bytesAt m (P + BitVec.ofNat 64 34) 34 ++
    bytesAt m (P + BitVec.ofNat 64 68) 34 := by
  rw [show 102 = 34 + 68 from rfl, Proof.MlKem.bytesAt_add,
    show 68 = 34 + 34 from rfl, Proof.MlKem.bytesAt_add]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, List.append_assoc, Nat.reduceAdd]

/-- The three seeds are those of the entries, from `ρ`. -/
theorem GS.seeds {p : Params} {σ : State} {e : Nat} {s : State} (h : GS p σ e 3 s) :
    bytesAt s.mem (pa s (sc oSA4)) 102 = seedA (rhoOf p σ) ((e + 0) / p.ℓ) ((e + 0) % p.ℓ) ++
      seedA (rhoOf p σ) ((e + 1) / p.ℓ) ((e + 1) % p.ℓ) ++ seedA (rhoOf p σ) ((e + 2) / p.ℓ) ((e + 2) % p.ℓ) := by
  have b : ∀ k < 3, bytesAt s.mem (pa s (sc oSA4) + BitVec.ofNat 64 (34 * k)) 34 =
      seedA (rhoOf p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := fun k hk => seed3_eq h hk
  have b0 := b 0 (by decide)
  rw [show 34 * 0 = 0 from rfl, VG.Proof.MlKem.AArch64.ptr_zero] at b0
  rw [bytes102, b0, b 1 (by decide), b 2 (by decide)]

/-! ## The three polynomials -/

theorem coeffAt_poly4 (m : Mem) (a : Addr) (k j : Nat) : coeffAt m (poly4 a k) j = coeffAt m a (256 * k + j) := by
  unfold coeffAt poly4
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * k + 4 * j = 4 * (256 * k + j) by omega_using []]

theorem pa_poly4 (s : State) (e k : Nat) : poly4 (pa s (aP e)) k = pa s (aP (e + k)) := by
  unfold poly4
  rw [show pa s (aP e) + BitVec.ofNat 64 (1024 * k) = pa s (sc (oP e + 1024 * k)) from sc_add _ _ _,
    show oP e + 1024 * k = oP (e + k) by simp only [oP]; omega_using []]

/-- One bound for the three polynomials. -/
theorem bound3 {ρ : Nat → List Byte} {x : Nat → Poly} (h : ∀ k < 3, ∃ b : Spec.MlDsa.Bounds,
    rejNTTPoly b.rejNTT (ρ k) = some (x k)) : ∃ n : Nat, ∀ k < 3, rejNTTPoly n (ρ k) = some (x k) := by
  obtain ⟨b0, h0⟩ := h 0 (by decide)
  obtain ⟨b1, h1⟩ := h 1 (by decide)
  obtain ⟨b2, h2⟩ := h 2 (by decide)
  refine ⟨max (max b0.rejNTT b1.rejNTT) b2.rejNTT, fun k hk => ?_⟩
  rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (by omega_using []) h0
  · exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (by omega_using []) h1
  · exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (by omega_using []) h2

theorem code3_taint : ∀ j < 80,(taint.check (Taint.ofRegs [.x28]) (VG.Impl.MlDsa.AArch64.Optimized.MatrixMask.code (sc (oP j)) 768)
    (VG.Taint.hintOf taint (Taint.ofRegs [.x28]) (VG.Impl.MlDsa.AArch64.Optimized.MatrixMask.code (sc 0) 768))).isSome = true := by decide +kernel

/-- What `mask3` leaks, after a sampler whose result is public. -/
abbrev MaskPub (x y : State) : Prop :=
  (x.sp = y.sp ∧ ∀ r ∈ [Reg.x28],x.gpr r = y.gpr r) ∧ (x.gpr .x0).setWidth 32 = (y.gpr .x0).setWidth 32

theorem mask3_tr {j : Nat} (hj : j < 80) :
    RelCT isa MaskPub (.seq (.block and24) (mask3 (aP j))) fun _ _ => True := by
  refine RelCT.seq (R := MaskPub)
    (RelCT.postDep (F := VG.Proof.MlKem.AArch64.Only [.x24]) (block_nomem_tr fun i hi _ => by
      simp only [and24,List.mem_singleton] at hi; subst hi; rfl)
      (fun x y _ => ⟨WP.mono (and24_ok x) fun _ h => h.1,WP.mono (and24_ok y) fun _ h => h.1⟩)
      fun x y x' y' h hx hy => ⟨⟨by rw [hx.sp,hy.sp]; exact h.1.1,fun r hr => ?_⟩,
        by rw [hx.get .x0,hy.get .x0]; exact h.2⟩)
    (RelCT.ite (fun x y h => congrArg (fun w : BitVec 32 => some (w != 0)) h.2)
      (RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial)
      (RelCT.mono (taintRel [.x28] (fun _ _ h => h) (code3_taint j hj)) (fun _ _ h => h.1.1) fun _ _ h => h))
  have e := h.1.2 r hr
  simp only [List.mem_singleton] at hr
  subst hr
  rw [hx.get .x28,hy.get .x28]; exact e

theorem mask3_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {a : Ptr}
    (hw : inB wbs a 3072 = true) (hin : inB (rbs ++ wbs) a 3072 = true)
    (hr : (s.gpr .x0).setWidth 32 = 0 ∨ (s.gpr .x0).setWidth 32 = 1) :
    WP isa (mask3 a) s fun t => PPostB S s t [(a,3072)] ∧
      VG.Proof.MlKem.AArch64.Keep [.x1,.x2,.x8,.x9,.x16,.x17,.x30] s t ∧ ∀ i < 768,coeffAt t.mem (pa s a) i =
        if (s.gpr .x0).setWidth 32 = 1 then coeffAt s.mem (pa s a) i else 0 := by
  refine WP.ite _ rfl (fun h => WP.block_nil ?_) fun _ =>
    Optimized.MatrixMask.mask_ok L (N := 48) (by decide) (by decide) hw hin hr
  have h1 : (s.gpr .x0).setWidth 32 = 1 := hr.resolve_left fun h0 => by
    rw [show s.read .w .x0 = (s.gpr .x0).setWidth 32 from rfl,h0] at h; exact absurd h (by decide)
  exact ⟨postB_of_keep (VG.Proof.MlKem.AArch64.Keep.refl [] s) (by decide) (Frame.refl _ _),(VG.Proof.MlKem.AArch64.Keep.refl [] s).mono (by decide),
    fun i _ => by rw [h1,ite_eq_left rfl]⟩

end VG.Proof.MlDsa.AArch64.KeyGen
