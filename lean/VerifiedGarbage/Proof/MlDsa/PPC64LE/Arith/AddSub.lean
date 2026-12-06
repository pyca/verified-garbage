module

public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Arith.Common
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
public import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
import VerifiedGarbage.Proof.MlDsa.PPC64LE.VNtt.Table
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Arith.Common
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.VNtt.Table
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# ML-DSA on PPC64LE: `vg_mldsa_add` and `vg_mldsa_sub`

ML-KEM's loops over rows of four coefficients (`Proof/MlKem/PPC64LE/Add.lean`,
`vaddBody_ok`, `vsubBody_ok`, `loop_ok`), which only need `q` in every word of
`v0` (`qv_ok`); the arithmetic of a word is ML-KEM's `addW_eq` and `subW_eq`,
for any `Q ≤ 2³¹`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Arith.AddSub

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.Arith
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.PPC64LE.Arith
open VG.Proof.MlKem.PPC64LE.Add (addW subW addW_eq subW_eq vaddBody_ok vsubBody_ok loop_ok Lay)

section
variable (s₀ : State)

abbrev F : Addr := s₀.gpr .r3
abbrev G : Addr := s₀.gpr .r4

end

/-- The precondition of both functions. -/
structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [polyRegion (G s₀)]
  wr : s₀.wr = [polyRegion (F s₀)]
  disj : (polyRegion (F s₀)).Disjoint (polyRegion (G s₀))
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64
  fitG : (G s₀).toNat + 1024 ≤ 2 ^ 64
  redF : Reduced s₀.mem (F s₀)
  redG : Reduced s₀.mem (G s₀)

theorem Pre.lay {s₀ : State} (hp : Pre s₀) : Lay s₀ := ⟨hp.rd, hp.wr, hp.disj, hp.fitF, hp.fitG⟩

theorem e32 (x : BitVec 64) : x.extractLsb' 0 32 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- `q` in every word of `v0`, through `r12`. -/
theorem qv_ok (u : State) :
    WP isa (.block (splatC .v0 VG.Impl.MlDsa.PPC64LE.VNtt.q)) u fun t => (∀ i < 4, vword (t.vpr .v0) i = 8380417) ∧
      (∀ r, r ≠ .r12 → t.gpr r = u.gpr r) ∧ t.mem = u.mem ∧ t.rd = u.rd ∧ t.wr = u.wr ∧ t.sp = u.sp ∧
      t.lr = u.lr := by
  unfold splatC Impl.MlDsa.PPC64LE.VNtt.loadImm
  refine WP.cons exec_lis (WP.cons exec_ori (WP.cons rfl (WP.cons rfl (wp_nil ?_))))
  refine ⟨fun i hi => ?_, fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [State.writeV, State.write, ite_true]
    rw [vword_ofVWords _ hi, (VNtt.vword_append _ _).2.1, e32, VNtt.loadImm_lo (by decide)]
    rfl
  · simp only [State.writeV, State.write, hr, ite_false]

/-! ## Correctness -/

/-- ML-KEM's coefficients are read as ML-DSA's. -/
theorem kem_coeffAt (m : Mem) (p : Addr) (i : Nat) : VG.Proof.MlKem.coeffAt m p i = coeffAt m p i :=
  (VG.Proof.MlKem.coeffAt_eq m p i).trans (coeffAt_eq m p i).symm

/-- What either loop leaves, from `w` of the coefficients. -/
theorem polyIs_of_inv {w : BitVec 32 → BitVec 32 → BitVec 32} {s₀ s : State} {g : Poly}
    (h : VG.Proof.MlKem.PPC64LE.Add.Inv 8380417 w s₀ 64 s)
    (hg : ∀ j < 256, w (coeffAt s₀.mem (F s₀) j) (coeffAt s₀.mem (G s₀) j) = BitVec.ofNat 32 (g[j]!).val) :
    PolyIs s.mem (F s₀) g :=
  polyIs_of_toNat fun j hj => by
    rw [← kem_coeffAt, h.coeff j hj, ite_eq_left (by omega), kem_coeffAt, kem_coeffAt, hg j hj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := val_lt g[j]!; omega_using [this])]

theorem add_out {s₀ : State} (hp : Pre s₀) : ∀ j < 256,
    addW 8380417 (coeffAt s₀.mem (F s₀) j) (coeffAt s₀.mem (G s₀) j) =
      BitVec.ofNat 32 ((add (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀)))[j]!).val := fun j hj => by
  rw [addW_eq (by decide) (hp.redF j hj) (hp.redG j hj), add_get _ _ hj, val_add', polyAt_val hp.redF hj,
    polyAt_val hp.redG hj]
  rfl

theorem sub_out {s₀ : State} (hp : Pre s₀) : ∀ j < 256,
    subW 8380417 (coeffAt s₀.mem (F s₀) j) (coeffAt s₀.mem (G s₀) j) =
      BitVec.ofNat 32 ((sub (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀)))[j]!).val := fun j hj => by
  have hb := hp.redG j hj
  rw [subW_eq (by decide) (hp.redF j hj) hb, sub_get _ _ hj, val_sub', polyAt_val hp.redF hj,
    polyAt_val hp.redG hj]
  rfl

/-- `vg_mldsa_add` or `vg_mldsa_sub`: the constant, then the loop. -/
theorem run {s₀ : State} (hp : Pre s₀) {body : List Instr} {w : BitVec 32 → BitVec 32 → BitVec 32}
    (hb : ∀ s, (∀ i < 4, vword (s.vpr .v0) i = 8380417) →
      InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r5) 16 →
      InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r5) 16 → InRegions s.wr (s.gpr .r3 + s.gpr .r5) 16 →
      WP isa (.block body) s fun s' => VG.Proof.MlKem.PPC64LE.Add.Step s s' ∧
        ∀ e < 4, vword (s'.vpr .v6) e =
          w (vword (VG.Proof.MlKem.PPC64LE.Add.rowF s) e) (vword (VG.Proof.MlKem.PPC64LE.Add.rowG s) e)) :
    WP isa (.seq (.block (splatC .v0 VG.Impl.MlDsa.PPC64LE.VNtt.q)) (Impl.MlKem.PPC64LE.vloop body)) s₀
      (VG.Proof.MlKem.PPC64LE.Add.Inv 8380417 w s₀ 64) := by
  refine WP.seq (WP.mono (qv_ok s₀) fun s ⟨hv, hg, hm, hrd, hwr, hsp, hlr⟩ => ?_)
  exact loop_ok hp.lay (hg .r3 (by decide)) (hg .r4 (by decide)) hv hrd hwr hsp hlr
    (fun r hr => hg r (by revert r hr; decide)) hm fun _ _ s h => hb s h.v0

/-! ## Verified -/

theorem pre_of {s : State} (h : (Proof.MlDsa.addContract PPC64LE.abi).pre s) : Pre s := by
  sig_pre [Proof.MlDsa.addContract, Proof.MlDsa.accSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem pre_of_sub {s : State} (h : (Proof.MlDsa.subContract PPC64LE.abi).pre s) : Pre s := by
  sig_pre [Proof.MlDsa.subContract, Proof.MlDsa.accSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | _ => 0
  lr := 0
  sp := 0x4000
  mem _ := 0
  rd := [⟨0x2000, 1024⟩]
  wr := [⟨0x1000, 1024⟩]

theorem reduced_zero (p : Addr) : Reduced (fun _ => 0) p := fun i _ => by
  rw [coeffAt_eq]
  have : Mem.readW (fun _ => (0 : Byte)) (coeffAddr p i) 32 = 0 := by
    simp [Mem.readW, Mem.read]
  rw [this]; decide

theorem add_verified : Verified PPC64LE.target add (Proof.MlDsa.addContract PPC64LE.abi) := by
  refine ⟨fun s hs => ?_, VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun s₁ s₂ _ _ h => ?_) (by taint_decide), ?_⟩
  · have hp := pre_of hs
    obtain ⟨t, s', he, h⟩ := run hp fun s hv ia ib oa => vaddBody_ok hv ia ib oa
    refine ⟨t, s', he, ⟨h.pres, h.sp, h.lr⟩, ?_⟩
    sig_post [Proof.MlDsa.addContract, Proof.MlDsa.accSig, PPC64LE.abi, PPC64LE.argRegs]
    exact polyIs_of_inv h fun j hj => add_out hp j hj
  · sig_pub [Proof.MlDsa.addContract, Proof.MlDsa.accSig, PPC64LE.abi, PPC64LE.argRegs] at h
    refine ⟨h.1, fun r hr => ?_⟩
    simp only [VG.PPC64LE.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.addContract, Proof.MlDsa.accSig, PPC64LE.abi, PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact reduced_zero _
        | decide +kernel

theorem sub_verified : Verified PPC64LE.target sub (Proof.MlDsa.subContract PPC64LE.abi) := by
  refine ⟨fun s hs => ?_, VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun s₁ s₂ _ _ h => ?_) (by taint_decide), ?_⟩
  · have hp := pre_of_sub hs
    obtain ⟨t, s', he, h⟩ := run hp fun s hv ia ib oa => vsubBody_ok hv ia ib oa
    refine ⟨t, s', he, ⟨h.pres, h.sp, h.lr⟩, ?_⟩
    sig_post [Proof.MlDsa.subContract, Proof.MlDsa.accSig, PPC64LE.abi, PPC64LE.argRegs]
    exact polyIs_of_inv h fun j hj => sub_out hp j hj
  · sig_pub [Proof.MlDsa.subContract, Proof.MlDsa.accSig, PPC64LE.abi, PPC64LE.argRegs] at h
    refine ⟨h.1, fun r hr => ?_⟩
    simp only [VG.PPC64LE.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.subContract, Proof.MlDsa.accSig, PPC64LE.abi, PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact reduced_zero _
        | decide +kernel

end VG.Proof.MlDsa.PPC64LE.Arith.AddSub
