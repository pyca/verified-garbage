module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.TaintSumGeneric
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA3
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.TaintSumGeneric
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Rel
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Rel

/-! ### `MlDsa.AArch64.Sign.PhaseACT`, which this module and modules that import it used -/

section

/-!
# ML-DSA signing on AArch64: `ExpandA` leaks only `ρ`

Two runs of `ExpandA` with the same `ρ` compute the same results of
`vg_mldsa_rej_ntt_poly`, so they agree on `x24` (`RA`), and leak the same
(`expandA_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- Two runs of `ExpandA` after `e` entries, with the same `x24`. -/
abbrev RA (p : Params) (D e : Nat) : State → State → Prop :=
  RR p D (fun σ s => IA p D σ e s) fun x y => x.gpr .x24 = y.gpr .x24

theorem callE_ok' {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} {σ : State} {e : Nat}
    (he : eChk p e = true) {s : State} (h : IA p D σ e s) (hs : bytesAt s.mem (pa s (sc oRS)) 34 = seedE p σ e) :
    WP isa (rejCallAt P (pS (aBase p + e))) s fun s' => JE p D e σ s' ∧ s'.gpr .x24 = s.gpr .x24 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, _, _⟩ := eChk_spec he
  refine WP.mono (rejCall_ok hP h.st.lay hc) fun s' ⟨hP3, hcs3, hred, hout, hmax⟩ =>
    ⟨⟨s, h, hP3, hcs3, hred, ?_, ?_⟩, hcs3⟩
  · rw [← hs]; exact hout
  · rw [← hs]; exact hmax

theorem blkE_taint (p : Params) (e : Nat) :
    (taint.check (AArch64.Taint.ofRegs bases) (.block (blkE p e)) (.block [])).isSome = true := by
  dsimp only [blkE, setB]; rfl

theorem sampleE_tr {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} {e : Nat} (he : eChk p e = true) :
    RelCT isa (RA p D e) (sampleE P p e) (RA p D (e + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, _, _⟩ := eChk_spec he
  rw [sampleE_eq]
  refine RelCT.seq (R := RR p D (fun σ s => IA p D σ e s ∧ bytesAt s.mem (pa s (sc oRS)) 34 = seedE p σ e)
    fun x y => x.gpr .x24 = y.gpr .x24) ?_ (RelCT.seq (R := RR p D (JE p D e)
      fun x y => x.gpr .x24 = y.gpr .x24 ∧ (x.gpr .x0).setWidth 32 = (y.gpr .x0).setWidth 32) ?_ ?_)
  · exact stepRR (F := fun s s' => s'.gpr .x24 = s.gpr .x24) (fun σ s _ h => blkE_ok he h)
      (lrel_tr (fun x y h => h.lrelF fun _ _ h => h.st) (blkE_taint p e)) fun x y x' y' h fx fy _ => by rw [fx, fy, h.2]
  · refine stepRR (F := fun s s' => s'.gpr .x24 = s.gpr .x24) (fun σ s _ h => callE_ok' hP he h.1 h.2)
      ((rejCall_tr hP hc).mono (fun x y h => ⟨h.lrelF fun _ _ h => h.1.st, ?_⟩) fun _ _ h => h)
      fun x y x' y' h fx fy q => ⟨by rw [fx, fy, h.2], q⟩
    obtain ⟨⟨σ₁, σ₂, _, _, hpub, ⟨_, s₁⟩, ⟨_, s₂⟩⟩, _⟩ := h
    rw [s₁, s₂, seedE, seedE, pub_rho hpub]
  · refine stepRR (F := fun s s' => s'.gpr .x24 =
        BitVec.setWidth 64 ((s.gpr .x24).setWidth 32 &&& (s.gpr .x0).setWidth 32))
      (fun σ s _ h => WP.conj (andE_ok he h) (WP.mono (and24_ok s) fun _ h => h.2))
      (lrel_tr (fun x y h => h.lrelF fun _ σ h => ?_) (by taint_decide)) fun x y x' y' h fx fy _ => by rw [fx, fy, h.2.1, h.2.2]
    obtain ⟨s₀, h₀, hP₀, -⟩ := h
    exact h₀.st.step hP₀ (eChk_spec he).2.2.1



end VG.Proof.MlDsa.AArch64.Sign

end

end

/-! Three-way matrix expansion leaks only the public matrix seed. The batch return is public before signing branches on it. -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Sign

/-- Two runs of `ExpandA` after `e` entries, with `ρ` in the seed slots and the same `x24`. -/
abbrev RI (p : Params) (D e b : Nat) : State → State → Prop :=
  RR p D (fun σ s => IR p D σ e b s) fun x y => x.gpr .x24 = y.gpr .x24

theorem rhoSlots_tr {p : Params} (hp : p ∈ [mlDsa44,mlDsa65,mlDsa87]) {D : Nat} :
    RelCT isa (RA p D 0) rhoSlots (RI p D 0 0) :=
  stepRR (F := fun s t => t.gpr .x24 = s.gpr .x24) (fun _ _ _ h => rhoSlots_ok hp h)
    (lrel_tr (fun _ _ h => h.lrelF fun _ _ h => h.st) (by taint_decide))
    fun _ _ _ _ h hx hy _ => by rw [hx,hy,h.2]

theorem slots3_taint (l e : Nat) :
    (taint.check (Taint.ofRegs bases) (setIdx3 l e)
      (.seq (Taint.ofRegs bases) (.block []) (.call (.block [])))).isSome = true := by
  with_unfolding_all rfl

theorem slots3_tr {p : Params} {D e b : Nat} (hc : slots3Chk p e = true) :
    RelCT isa (RI p D e b) (setIdx3 p.ℓ e) (RR p D (AS p D · e b) fun x y => x.gpr .x24 = y.gpr .x24) :=
  stepRR (F := fun s t => t.gpr .x24 = s.gpr .x24) (fun _ _ _ h => slots3_ok hc h)
    (lrel_tr (fun _ _ h => h.lrelF fun _ _ h => h.ia.st) (slots3_taint p.ℓ e))
    fun _ _ _ _ h hx hy _ => by rw [hx,hy,h.2]

theorem bytes102 (m : Mem) (P : Addr) : bytesAt m P 102 = bytesAt m P 34 ++ bytesAt m (P+BitVec.ofNat 64 34) 34 ++
    bytesAt m (P+BitVec.ofNat 64 68) 34 := by
  rw [show 102=34+68 from rfl,VG.Proof.MlKem.bytesAt_add,
    show 68=34+34 from rfl,VG.Proof.MlKem.bytesAt_add]
  simp only [BitVec.add_assoc,← BitVec.ofNat_add,List.append_assoc,Nat.reduceAdd]

theorem AS.seeds {p : Params} {D : Nat} {σ s : State} {e b : Nat} (h : AS p D σ e b s) :
    bytesAt s.mem (pa s (sc oRS4)) 102 = seedE p σ (e+0) ++ seedE p σ (e+1) ++ seedE p σ (e+2) := by
  have b : ∀ k < 3,bytesAt s.mem (pa s (sc oRS4)+BitVec.ofNat 64 (34*k)) 34 = seedE p σ (e+k) :=
    fun k hk => aseeds_eq h hk
  have b0 := b 0 (by decide)
  rw [show 34*0=0 from rfl,VG.Proof.MlKem.AArch64.ptr_zero] at b0
  rw [bytes102,b0,b 1 (by decide),b 2 (by decide)]

theorem batch_tr {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} {e b : Nat} (hc : batchChk p e = true) (hb : b ≤ e+3) :
    RelCT isa (RR p D (AS p D · e b) fun x y => x.gpr .x24 = y.gpr .x24)
      (.seq (callAt ("vg_mldsa_rej_ntt_poly3"++P.pairSuffix) P.rej3 (rej3Args (sc oRS4) (pS (aBase p+e)) (sc (oR4 p)))) (.block and24))
      (RI p D (e+3) (e+3)) := by
  have hc' := hc
  simp only [batchChk,Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨cr,_⟩,_⟩,_⟩,_⟩,_⟩ := hc'
  refine stepRR (F := fun _ _ => True) (fun _ _ _ h => WP.mono (batch_ok hP hc hb h) fun _ ht => ⟨ht,trivial⟩) ?_
    (fun _ _ _ _ _ _ _ h => h)
  have calltr : RelCT isa (RR p D (AS p D · e b) fun x y => x.gpr .x24 = y.gpr .x24)
      (callAt ("vg_mldsa_rej_ntt_poly3"++P.pairSuffix) P.rej3 (rej3Args (sc oRS4) (pS (aBase p+e)) (sc (oR4 p))))
      (fun x y => LRel D (sgR p) (sgF p) x y ∧ x.gpr .x24 = y.gpr .x24 ∧ (x.gpr .x0).setWidth 32 = (y.gpr .x0).setWidth 32) := by
    refine postDepQ (fun x y t1 t2 x' y' h e1 e2 =>
      rej3AtK_trRet hP.rej3 hP.rej3Ret (h.lrelF fun _ _ h => h.ia.st).ok cr ?_ x y t1 t2 x' y' h e1 e2)
      (F := fun s t => PPostB D s t [(pS (aBase p+e),3072),(sc (oR4 p),8192)] ∧ t.gpr .x24 = s.gpr .x24)
      ?_ ?_
    · intro x y h
      have L := h.lrelF fun _ _ h => h.ia.st
      refine ⟨L.lx,L.ly,?_,L.same⟩
      obtain ⟨⟨σ1,σ2,_,_,pub,h1,h2⟩,_⟩ := h
      rw [h1.seeds,h2.seeds]
      simp only [seedE,pub_rho pub]
    · intro x y h
      obtain ⟨⟨σ1,σ2,_,_,_,h1,h2⟩,_⟩ := h
      exact ⟨WP.mono (rej3Call_ok hP h1.ia.st.lay cr) (fun _ ht => ⟨ht.1,ht.2.1⟩),
        WP.mono (rej3Call_ok hP h2.ia.st.lay cr) (fun _ ht => ⟨ht.1,ht.2.1⟩)⟩
    · intro x y x' y' h hx hy hr
      have L := h.lrelF fun _ _ h => h.ia.st
      refine ⟨⟨L.lx.post hx.1,L.ly.post hy.1,fun r hr => ?_,?_,L.ok⟩,by rw [hx.2,hy.2,h.2],hr⟩
      · rw [hx.1.bs r (bases_kept r hr),hy.1.bs r (bases_kept r hr)]; exact L.regs r hr
      · rw [hx.1.sp,hy.1.sp]; exact L.sp
  refine RelCT.seq calltr (RelCT.postDep (lrel_tr (fun _ _ h => h.1) (by taint_decide))
    (F := fun s t => t.gpr .x24 = BitVec.setWidth 64 ((s.gpr .x24).setWidth 32 &&& (s.gpr .x0).setWidth 32))
    (fun x y _ => ⟨WP.mono (and24_ok x) (fun _ h => h.2),WP.mono (and24_ok y) (fun _ h => h.2)⟩)
    fun x y x' y' h hx hy => by rw [hx,hy,h.2.1,h.2.2])

theorem sample3_tr {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} {e b : Nat}
    (hc : batchChk p e = true) (hs : slots3Chk p e = true) (hb : b ≤ e+3) :
    RelCT isa (RI p D e b) (sample3 P p e) (RI p D (e+3) (e+3)) := by
  unfold sample3
  exact RelCT.seq (slots3_tr hs) (batch_tr hP hc hb)

theorem expandA_tr {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} (h3 : Ok3 p) (hc : aChk p = true) :
    RelCT isa (RR p D (fun σ s => StF p D σ s ∧ s.gpr .x24 = 1) fun _ _ => True)
      (Impl.MlDsa.AArch64.Sign.expandA P p) (RA p D (p.k * p.ℓ)) := by
  have hp : p ∈ [mlDsa44,mlDsa65,mlDsa87] := by rcases h3 with rfl | rfl | rfl <;> simp
  simp only [aChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he, hcp⟩, hst⟩, hsk⟩ := hc
  unfold Impl.MlDsa.AArch64.Sign.expandA
  refine RelCT.seq (R := RA p D 0) (stepRR (F := fun s s' => s'.gpr .x24 = s.gpr .x24) (J := fun σ s => IA p D σ 0 s)
    (E' := fun x y => x.gpr .x24 = y.gpr .x24)
    (fun σ s _ h => ?_) (lrel_tr (fun x y h => h.lrelF fun _ _ h => h.1) (by taint_decide))
    fun x y x' y' h fx fy _ => ?_) ?_
  · refine WP.mono (copyP_ok h.1.lay hcp) fun s1 ⟨hP1, hcs1, hb⟩ => ⟨?_, hcs1.get .x24⟩
    have S1 := h.1.step hP1 hst
    have e15 : s1.gpr .x24 = 1 := by rw [hcs1.get .x24, h.2]
    exact ⟨S1, by rw [hP1.pa (by decide), hb, rhoOf, ← h.1.st.sk, VG.Proof.MlKem.bytesAt_take _ _ hsk],
      .inr e15, fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      fun h0 => absurd (h0.symm.trans e15) (by decide)⟩
  · obtain ⟨⟨σ₁, σ₂, _, _, _, ⟨_, h₁⟩, ⟨_, h₂⟩⟩, _⟩ := h
    rw [fx, fy, h₁, h₂]
  · refine RelCT.seq (rhoSlots_tr hp) ?_
    unfold sampleAll
    have hB : RelCT isa (RI p D 0 0) (seqR (fun g => sample3 P p (3*g)) 0 (p.k*p.ℓ/3)) (RI p D (3*(p.k*p.ℓ/3)) (3*(p.k*p.ℓ/3))) := by
      simpa only [Nat.zero_add,Nat.mul_zero] using
        (seqR_tr (Q := fun g => RI p D (3*g) (3*g)) (p.k*p.ℓ/3) 0 (fun g _ hg =>
          sample3_tr hP (batchChk_ok p hp (3*g) (by omega_using [hg])) (slots3Chk_ok p hp (3*g) (by omega_using [hg]))
            (Nat.le_add_right _ _)))
    have htail := seqR_tr (Q := fun e => RA p D e) (p.k*p.ℓ%3) (3*(p.k*p.ℓ/3))
      (fun e _ he' => sampleE_tr hP (he e (by omega_using [he'])))
    have eqn : 3*(p.k*p.ℓ/3)+p.k*p.ℓ%3 = p.k*p.ℓ := by omega_using []
    unfold sampleRest
    split
    · rename_i h2
      have h3' : 3 ≤ p.k*p.ℓ := by rcases h3 with rfl | rfl | rfl <;> decide
      have hT := sample3_tr (b := 3*(p.k*p.ℓ/3)) hP (batchChk_ok p hp (p.k*p.ℓ-3) (by omega_using [h3']))
        (slots3Chk_ok p hp (p.k*p.ℓ-3) (by omega_using [h3'])) (by omega_using [h2, h3'])
      rw [Nat.sub_add_cancel h3'] at hT
      exact RelCT.seq (RelCT.mono hB (fun _ _ h => h) fun x y h =>
        h.mono (fun _ _ h => h.back (by omega_using [h2])) fun h => h)
        (RelCT.mono hT (fun _ _ h => h) fun x y h => h.mono (fun _ _ h => h.ia) fun h => h)
    simpa only [eqn] using RelCT.seq (RelCT.mono hB (fun _ _ h => h) fun x y h => h.mono (fun _ _ h => h.ia) fun h => h) htail

end VG.Proof.MlDsa.AArch64.Sign
