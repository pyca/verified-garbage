module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Prims
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Blocks
import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.Framework.Block

/-! ### `MlDsa.AArch64.Sign.Seed4`, which this module and modules that import it used -/

section

/-! Signing matrix expansion: three seeds, with the earlier matrix and caller state preserved. -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Keep Only)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

theorem copySeed_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s)
    {j : Nat} (hsrc : inB (rbs++wbs) (sc oRS) 32 = true)
    (hdst : inB wbs (sc (oRS4+34*j)) 32 = true)
    (hsep : sepB rbs wbs (sc oRS) 32 (sc (oRS4+34*j)) 32 = true) :
    WP isa (.block (seedRho j)) s fun t =>
      PPostB S s t [(sc (oRS4+34*j),32)] ∧ Keep [.x9,.x10] s t ∧
        bytesAt t.mem (pa s (sc (oRS4+34*j))) 32 = bytesAt s.mem (pa s (sc oRS)) 32 := by
  unfold seedRho
  refine lea_ok (by decide) _ fun s1 h1 e1 => ?_
  have eD : s1.gpr .x10 = pa s (sc (oRS4+34*j)) := e1
  have hin : Covers [⟨s.gpr .x26+BitVec.ofNat 64 oRS,32⟩] (s1.rd++s1.wr) := by
    rw [h1.rd,h1.wr]
    change Covers [⟨pa s (sc oRS),32⟩] (s.rd++s.wr)
    exact L.cR hsrc
  have hout : Covers [⟨pa s (sc (oRS4+34*j))+BitVec.ofNat 64 0,32⟩] s1.wr := by
    rw [h1.wr,VG.Proof.MlKem.AArch64.ptr_zero]
    exact L.cW hdst
  refine WP.mono (Proof.MlKem.AArch64.KeyGen.copy_ok (S := s.gpr .x26)
    (D := pa s (sc (oRS4+34*j))) (sb := .x26) (db := .x10) (so := oRS) (dO := 0) (by decide) (by decide) (by decide) (by decide)
    (by
      rw [VG.Proof.MlKem.AArch64.ptr_zero]
      change (⟨pa s (sc oRS),32⟩ : Region).Disjoint ⟨pa s (sc (oRS4+34*j)),32⟩
      exact L.disj hsep)
    (h1.get .x26) eD hin hout) fun t ⟨h2,hf,hb⟩ => ?_
  rw [VG.Proof.MlKem.AArch64.ptr_zero] at hf hb
  have ht : Keep [.x9,.x10] s t := (h1.keep.trans h2).mono (by simp)
  refine ⟨postB_of_keep ht (by decide) ?_,ht,?_⟩
  · rw [← h1.mem]; exact hf
  · rw [hb,h1.mem]


end VG.Proof.MlDsa.AArch64.Sign

namespace VG.Proof.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Keep Only)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- `IX`, and `ρ` in the three seed slots. -/
structure IR (p : Params) (D : Nat) (σ : State) (e b : Nat) (s : State) : Prop where
  ia : IX p D σ e b s
  rho : ∀ k < 3,bytesAt s.mem (pa s (sc (oRS4+34*k))) 32 = rhoOf p σ

/-- The same entries wanted again from `k` on. -/
theorem IR.back {p : Params} {D : Nat} {σ : State} {e b k : Nat} {s : State} (h : IR p D σ e b s) (hk : k ≤ e) :
    IR p D σ k b s :=
  ⟨⟨h.ia.st,h.ia.rs,h.ia.r01,fun h1 => let ⟨ok,fam⟩ := h.ia.ok h1
    ⟨fun e' he => ok e' (Nat.lt_of_lt_of_le he hk),fun e' he => fam e' (Nat.lt_of_lt_of_le he hk)⟩,h.ia.bad⟩,h.rho⟩

/-- `IR`, and the seeds of the three entries from `e` in the slots. -/
structure AS (p : Params) (D : Nat) (σ : State) (e b : Nat) (s : State) : Prop where
  ir : IR p D σ e b s
  done : ∀ k < 3,bytesAt s.mem (pa s (sc (oRS4+34*k))) 34 = seedE p σ (e+k)

theorem AS.ia {p : Params} {D : Nat} {σ : State} {e b : Nat} {s : State} (h : AS p D σ e b s) : IX p D σ e b s := h.ir.ia

def rhoChk (p : Params) (j : Nat) : Bool :=
  let ws : List (Ptr × Nat) := [(sc (oRS4+34*j),32)]
  inB (sgR p++sgF p) (sc oRS) 32 && inB (sgF p) (sc (oRS4+34*j)) 32 &&
    sepB (sgR p) (sgF p) (sc oRS) 32 (sc (oRS4+34*j)) 32 && stChkF p ws &&
    keepB (sgR p) (sgF p) ws (sc oRS) 32 && famChk (sgR p) (sgF p) ws (aBase p) 0 &&
    (List.range j).all (fun k => keepB (sgR p) (sgF p) ws (sc (oRS4+34*k)) 32)

theorem rhoChk_ok : ∀ p ∈ [mlDsa44,mlDsa65,mlDsa87],∀ j < 3,rhoChk p j = true := by
  decide +kernel

theorem IX.keep {p : Params} {D : Nat} {σ s t : State} {e b : Nat} (h : IX p D σ e b s)
    {ws : List (Ptr × Nat)} (hp : PPostB D s t ws) (hc : stChkF p ws = true)
    (hr : keepB (sgR p) (sgF p) ws (sc oRS) 32 = true) (hf : famChk (sgR p) (sgF p) ws (aBase p) e = true)
    (h24 : t.gpr .x24 = s.gpr .x24) : IX p D σ e b t :=
  ⟨h.st.step hp hc,(h.st.lay.keepBytes hp hr).trans h.rs,h24 ▸ h.r01,
    fun ht => let ⟨ok,fam⟩ := h.ok (h24 ▸ ht); ⟨ok,Fam.keep h.st.lay hp hf fam⟩,
    fun ht => h.bad (h24 ▸ ht)⟩

/-- `ρ` in the seed slots below `j`. -/
structure RhoS (p : Params) (D : Nat) (σ : State) (j : Nat) (s : State) : Prop where
  ia : IA p D σ 0 s
  done : ∀ k < j,bytesAt s.mem (pa s (sc (oRS4+34*k))) 32 = rhoOf p σ

theorem rho_ok {p : Params} {D : Nat} {σ : State} {j : Nat}
    (hc : rhoChk p j = true) {s : State} (h : RhoS p D σ j s) :
    WP isa (.block (seedRho j)) s fun t => RhoS p D σ (j+1) t ∧ t.gpr .x24 = s.gpr .x24 := by
  simp only [rhoChk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨csrc,cdst⟩,csep⟩,cst⟩,crs⟩,cfam⟩,ckprev⟩ := hc
  have L := h.ia.st.lay
  refine WP.mono (copySeed_ok L csrc cdst csep) fun t ⟨hP,k,b⟩ => ?_
  have h24 : t.gpr .x24 = s.gpr .x24 := k.get .x24
  refine ⟨⟨h.ia.keep hP cst crs cfam h24,fun k hk => ?_⟩,h24⟩
  by_cases heq : k = j
  · subst k
    rw [hP.pa (by change Reg.x26 ∈ keptRegs; decide),b,h.ia.rs]
  · rw [L.keepBytes hP (ckprev k (by omega_using [hk, heq]))]
    exact h.done k (by omega_using [hk, heq])

theorem rhoSlots_ok {p : Params} (hp : p ∈ [mlDsa44,mlDsa65,mlDsa87]) {D : Nat} {σ s : State} (h : IA p D σ 0 s) :
    WP isa rhoSlots s fun t => IR p D σ 0 0 t ∧ t.gpr .x24 = s.gpr .x24 :=
  WP.mono (wp_range_flatMap (M := isa) (N := 3) (fun j t => RhoS p D σ j t ∧ t.gpr .x24 = s.gpr .x24)
    (fun j t hj ht => WP.mono (rho_ok (rhoChk_ok p hp j hj) ht.1) fun _ hu => ⟨hu.1,hu.2.trans ht.2⟩)
    3 (by omega_using []) s ⟨⟨h,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩,rfl⟩)
    fun t ht => ⟨⟨ht.1.ia,ht.1.done⟩,ht.2⟩

/-- What the indices of the three entries from `e` need of the layout. -/
def slots3Chk (p : Params) (e : Nat) : Bool :=
  stChkF p idxWs && keepB (sgR p) (sgF p) idxWs (sc oRS) 32 && famChk (sgR p) (sgF p) idxWs (aBase p) e &&
    idxChk (sgR p) (sgF p) &&
    (List.range 3).all (fun k => keepB (sgR p) (sgF p) idxWs (sc (oRS4+34*k)) 32) &&
    decide (p.ℓ ∈ [4,5,7] ∧ e < 56)

theorem slots3Chk_ok : ∀ p ∈ [mlDsa44,mlDsa65,mlDsa87],∀ e < p.k*p.ℓ,slots3Chk p e = true := by
  decide +kernel

theorem slots3_ok {p : Params} {D : Nat} {σ : State} {e b : Nat} (hc : slots3Chk p e = true)
    {s : State} (h : IR p D σ e b s) :
    WP isa (setIdx3 p.ℓ e) s fun t => AS p D σ e b t ∧ t.gpr .x24 = s.gpr .x24 := by
  simp only [slots3Chk,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨cst,crs⟩,cfam⟩,cidx⟩,ckrho⟩,hl,he⟩ := hc
  have L := h.ia.st.lay
  refine WP.mono (setIdx3_ok L cidx p.ℓ e) fun t ⟨hp,k,hb⟩ => ?_
  have h24 : t.gpr .x24 = s.gpr .x24 := k.get .x24
  have hrho : ∀ k < 3,bytesAt t.mem (pa t (sc (oRS4+34*k))) 32 = rhoOf p σ := fun k hk => by
    rw [L.keepBytes hp (ckrho k hk)]; exact h.rho k hk
  refine ⟨⟨⟨h.ia.keep hp cst crs cfam h24,hrho⟩,fun k hk => ?_⟩,h24⟩
  have b := hb k hk
  rw [idxBytes_ok p.ℓ hl e he k hk,← hp.pa (by change Reg.x26 ∈ keptRegs; decide)] at b
  rw [VG.Proof.MlKem.bytesAt_add _ _ 32 2,hrho k hk,pa_sc_add]
  refine (congrArg (_ ++ ·) b).trans ?_
  rw [seedE,Sign.aSeed,integerToBytes_one,integerToBytes_one,List.append_assoc]
  rfl

end VG.Proof.MlDsa.AArch64.Sign

end

end

/-! ### `MlDsa.AArch64.Sign.Call4`, which only this module used -/

section

/-!
# ML-DSA signing on AArch64: calls of the samplers

For each call of `vg_mldsa_rej_ntt_poly3` and `vg_mldsa_sample_in_ball`: what it
needs of the layout (`…Chk`), what it does (`…_ok`), and that two runs whose
layout registers agree, and whose sampler leaks the same, leak the same
(`…_tr`).
-/

@[expose] public section

/-! Calls of the three-way sampler through the shared contract, including public return values. -/

namespace VG.Proof.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## `RejNTTPoly` -/

def rej3Chk (rbs wbs : List (Reg × Nat)) (seed a ss : Ptr) : Bool :=
  sepB rbs wbs seed 102 a 3072 && sepB rbs wbs seed 102 ss 8192 && sepB rbs wbs a 3072 ss 8192 &&
    inB (rbs ++ wbs) seed 102 && inB (rbs ++ wbs) a 3072 && inB (rbs ++ wbs) ss 8192 && inB wbs a 3072 &&
    inB wbs ss 8192

abbrev rej3Args (seed a ss : Ptr) : List (Reg × Arg) := [(.x0, .ptr seed), (.x1, .ptr a), (.x2, .ptr ss)]

section
variable {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {seed a ss : Ptr}
  (hc : rej3Chk rbs wbs seed a ss = true)
include L hc

theorem rej3_cov : Covers ([⟨pa s seed, 102⟩] ++ [⟨pa s a, 3072⟩, ⟨pa s ss, 8192⟩]) (s.rd ++ s.wr) ∧
    Covers [⟨pa s a, 3072⟩, ⟨pa s ss, 8192⟩] s.wr := by
  simp only [rej3Chk, Bool.and_eq_true, and_assoc] at hc
  obtain ⟨_, _, _, c4, _, _, c7, c8⟩ := hc
  exact ⟨Covers.append_left (L.cR c4) (Covers.right (Covers.cons (L.cW c7) (L.cW c8))), Covers.cons (L.cW c7) (L.cW c8)⟩

theorem rej3_pre {s1 : State} (h1 : Args (rej3Args seed a ss) s s1) :
    (rejNTT3Contract AArch64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s seed, 102⟩] [⟨pa s a, 3072⟩, ⟨pa s ss, 8192⟩]) := by
  simp only [rej3Chk, Bool.and_eq_true, and_assoc] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, _, _⟩ := hc
  sig_pre [rejNTT3Contract, rejNTT3Sig, AArch64.abi, VG.AArch64.argRegs]
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.sp h1]
  simp only [Arg.val]
  cpre L

end

theorem rej3_args {B : List Reg} {bs : List (Reg × Nat)} (L : LayIn B bs) {seed a ss : Ptr} (c4 : inB bs seed 102 = true)
    (c5 : inB bs a 3072 = true) (c6 : inB bs ss 8192 = true) :
    ∀ x ∈ rej3Args seed a ss, x.2.Ok ∧ x.1 ∈ argRegs := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨ptr_ok (ptr_kept L c4), by decide⟩, ⟨ptr_ok (ptr_kept L c5), by decide⟩, ⟨ptr_ok (ptr_kept L c6), by decide⟩⟩


theorem rej3AtK_trRet {S : Nat} {P : Prims} (C : CalleeOk S P.rej3 (rejNTT3Contract AArch64.abi S))
    (hr : RetPub (rejNTT3Contract AArch64.abi S) P.rej3)
    {rbs wbs : List (Reg × Nat)} (hB : LayOk (rbs ++ wbs)) {seed a ss : Ptr} (hc : rej3Chk rbs wbs seed a ss = true)
    {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → Lay S rbs wbs x ∧ Lay S rbs wbs y ∧
      bytesAt x.mem (pa x seed) 102 = bytesAt y.mem (pa y seed) 102 ∧ SameB x y) :
    RelCT isa Q (callAt ("vg_mldsa_rej_ntt_poly3" ++ P.pairSuffix) P.rej3 (rej3Args seed a ss))
      fun s₁ s₂ => (s₁.gpr .x0).setWidth 32 = (s₂.gpr .x0).setWidth 32 := by
  have hc' := hc
  simp only [rej3Chk, Bool.and_eq_true, and_assoc] at hc'
  obtain ⟨_, _, _, c4, c5, c6, _, _⟩ := hc'
  have hb : seed.1 ∈ bases ∧ a.1 ∈ bases ∧ ss.1 ∈ bases := ⟨ptr_bs hB c4, ptr_bs hB c5, ptr_bs hB c6⟩
  refine callAt_trRet C hr (rej3_args hB c4 c5 c6) (by simp only [List.map_cons, List.map_nil]; decide)
    fun x y x1 y1 hp h1 h2 => ?_
  obtain ⟨Lx, Ly, hsd, e⟩ := hQ x y hp
  refine ⟨_, _, rej3_pre Lx hc h1, ?_, ?_, (rej3_cov Lx hc).1, (rej3_cov Lx hc).2, ?_, ?_⟩
  · rw [e.pa hb.1, e.pa hb.2.1, e.pa hb.2.2]; exact rej3_pre Ly hc h2
  · sig_pub [rejNTT3Contract, rejNTT3Sig, AArch64.abi, VG.AArch64.argRegs]
    rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r0 h2, Args.r1 h2, Args.r2 h2, Args.sp h1, Args.sp h2,
      Args.mem h1, Args.mem h2]
    simp only [Arg.val]
    exact ⟨e.2, by rw [hsd], e.pa hb.1, e.pa hb.2.1, e.pa hb.2.2⟩
  · rw [e.pa hb.1, e.pa hb.2.1, e.pa hb.2.2]; exact (rej3_cov Ly hc).1
  · rw [e.pa hb.2.1, e.pa hb.2.2]; exact (rej3_cov Ly hc).2

end VG.Proof.MlDsa.AArch64.Sign

end

end


/-! Signing matrix expansion in batches of three: sampler outcomes, bounded failure, and the single-stream remainder. -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Sign

theorem aseeds_eq {p : Params} {D : Nat} {σ s : State} {e b : Nat} (h : AS p D σ e b s) {k : Nat} (hk : k < 3) :
    seed4 s.mem (pa s (sc oRS4)) k = seedE p σ (e+k) := by
  unfold seed4
  rw [pa_sc_add]
  exact h.done k hk

theorem rej3Call_ok {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} {s : State} (L : Lay D (sgR p) (sgF p) s)
    {seed a ss : Ptr} (hc : rej3Chk (sgR p) (sgF p) seed a ss = true) :
    WP isa (callAt ("vg_mldsa_rej_ntt_poly3"++P.pairSuffix) P.rej3 (rej3Args seed a ss)) s fun t =>
      PPostB D s t [(a,3072),(ss,8192)] ∧ t.gpr .x24 = s.gpr .x24 ∧
      ((t.gpr .x0).setWidth 32 = 1 → ∀ k < 3,Reduced t.mem (poly4 (pa s a) k)) ∧
      (((t.gpr .x0).setWidth 32 = 1 ∧ ∀ k < 3,∃ b : Bounds,rejNTTPoly b.rejNTT
          (seed4 s.mem (pa s seed) k) = some (polyAt t.mem (poly4 (pa s a) k))) ∨
        ((t.gpr .x0).setWidth 32 = 0 ∧ ∃ k < 3,rejNTTPoly minBounds.rejNTT
          (seed4 s.mem (pa s seed) k) = none)) ∧
      ((t.gpr .x0).setWidth 32 = 1 → ∀ k < 3,(rejNTTPoly maxBounds.rejNTT (seed4 s.mem (pa s seed) k)).isSome) := by
  have hc' := hc
  simp only [rej3Chk,Bool.and_eq_true,and_assoc] at hc'
  obtain ⟨_,_,_,c4,c5,c6,_,_⟩ := hc'
  refine WP.mono (callAt_ok L.s64 (hP.rej3.withPost hP.rej3Max) (rej3_args L.ok c4 c5 c6)
    (by simp only [List.map_cons,List.map_nil]; decide) (fun s1 h1 => rej3_pre L hc h1) (rej3_cov L hc).1
    (rej3_cov L hc).2) fun t ⟨hp,s1,h1,hq,hx⟩ => ⟨hp.b,hp.cs .x24 (by decide) (by decide),?_⟩
  sig_post [rejNTT3Contract,rejNTT3Sig,AArch64.abi,AArch64.argRegs] at hq
  rw [Args.r0 h1,Args.r1 h1,Args.mem h1] at hq
  simp only [State.withRegions_gpr,State.withRegions_mem,State.callEntry_mem,
    State.callEntry_gpr _ (by decide : Reg.x0 ∉ linkRegs),Args.r0 h1,Args.mem h1,Arg.val] at hx
  exact ⟨hq.1,hq.2,hx⟩

def batchChk (p : Params) (e : Nat) : Bool :=
  let a := pS (aBase p+e)
  let ws : List (Ptr × Nat) := [(a,3072),(sc (oR4 p),8192)]
  rej3Chk (sgR p) (sgF p) (sc oRS4) a (sc (oR4 p)) && stChkF p ws && stChkF p [] &&
    keepB (sgR p) (sgF p) ws (sc oRS) 32 && famChk (sgR p) (sgF p) ws (aBase p) (e) &&
    (List.range 3).all (fun k => keepB (sgR p) (sgF p) ws (sc (oRS4+34*k)) 32)

theorem batchChk_ok : ∀ p ∈ [mlDsa44,mlDsa65,mlDsa87],∀ e < p.k*p.ℓ-2,batchChk p e = true := by decide +kernel

theorem pa_poly4 (s : State) (e k : Nat) : poly4 (pa s (pS e)) k = pa s (pS (e+k)) := by
  unfold poly4
  rw [pa_sc_add]
  rw [show oP e+1024*k = oP (e+k) by simp only [oP]; omega_using []]

theorem batch_ok {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} {σ : State} {e b : Nat}
    (hc : batchChk p e = true) (hb : b ≤ e+3) {s : State} (h : AS p D σ e b s) :
    WP isa (.seq (callAt ("vg_mldsa_rej_ntt_poly3"++P.pairSuffix) P.rej3
      (rej3Args (sc oRS4) (pS (aBase p+e)) (sc (oR4 p)))) (.block and24)) s
      (IR p D σ (e+3) (e+3)) := by
  simp only [batchChk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨cr,cst⟩,c0⟩,crs⟩,cfam⟩,crho⟩ := hc
  refine WP.seq (WP.mono (rej3Call_ok hP h.ia.st.lay cr) fun s1 ⟨hp,h24,hred,hout,hmax⟩ => ?_)
  have S1 := h.ia.st.step hp cst
  refine WP.mono (and24_ok s1) fun t ⟨kt,et⟩ => ?_
  have hpt : PPostB D s1 t [] := postB24 kt _
  have hr : (s1.gpr .x0).setWidth 32 = 1 ∨ (s1.gpr .x0).setWidth 32 = 0 := by
    rcases hout with ⟨h1,_⟩ | ⟨h0,_⟩; exacts [.inl h1,.inr h0]
  have et' : t.gpr .x24 = BitVec.setWidth 64 ((s.gpr .x24).setWidth 32 &&& (s1.gpr .x0).setWidth 32) := by rw [et,h24]
  refine ⟨⟨S1.step hpt c0,by rw [kt.mem,hpt.pa (by decide),h.ia.st.lay.keepBytes hp crs]; exact h.ia.rs,
    ?_,fun ht => ?_,fun ht => ?_⟩,fun k hk => by
      rw [kt.mem,hpt.pa (by change Reg.x26 ∈ keptRegs; decide),h.ia.st.lay.keepBytes hp (crho k hk)]; exact h.ir.rho k hk⟩
  · rw [et']
    rcases h.ia.r01 with e0 | e0 <;> rcases hr with e1 | e1 <;> rw [e0,e1] <;> decide
  · have hs : s.gpr .x24 = 1 ∧ (s1.gpr .x0).setWidth 32 = 1 := by
      rw [et'] at ht
      rcases h.ia.r01 with e0 | e0 <;> rcases hr with e1 | e1 <;> rw [e0,e1] at ht <;>
        first | exact ⟨e0,e1⟩ | exact absurd ht (by decide)
    obtain ⟨ok,fam⟩ := h.ia.ok hs.1
    have fm := Fam.of_eq kt.mem (hpt.bs _ (by decide)) (Fam.keep h.ia.st.lay hp cfam fam)
    refine ⟨fun e' he' => ?_,fun e' he' => ?_⟩
    · by_cases hlt : e' < e
      · exact ok e' hlt
      · obtain ⟨k,rfl⟩ : ∃ k,e'=e+k := ⟨e'-e,by omega_using [hlt]⟩
        rw [← aseeds_eq h (by omega_using [he'])]; exact hmax hs.2 k (by omega_using [he'])
    · by_cases hlt : e' < e
      · exact fm e' hlt
      · obtain ⟨k,rfl⟩ : ∃ k,e'=e+k := ⟨e'-e,by omega_using [hlt]⟩
        have hk : k < 3 := by omega_using [he']
        have hm := hmax hs.2 k hk
        have hv : polyAt s1.mem (poly4 (pa s (pS (aBase p+e))) k) = aVal p σ (e+k) := by
          obtain ⟨_,hb⟩ | ⟨h0,_⟩ := hout
          · have hv := rej_val (.inl ⟨hs.2,hb k hk⟩) hs.2 hm
            rw [aseeds_eq h hk] at hv
            exact hv
          · rw [hs.2] at h0; cases h0
        show PolyIs t.mem (pa t (pS (aBase p+(e+k)))) (aVal p σ (e+k))
        rw [kt.mem,hpt.pa (by change Reg.x26 ∈ keptRegs; decide),hp.pa (by change Reg.x26 ∈ keptRegs; decide),← Nat.add_assoc,← pa_poly4]
        exact ⟨hred hs.2 k hk,hv⟩
  · rw [et'] at ht
    rcases h.ia.r01 with e0 | e0
    · obtain ⟨e',he',hn⟩ := h.ia.bad e0; exact ⟨e',by omega_using [he', hb],hn⟩
    · rcases hr with e1 | e1
      · rw [e0,e1] at ht; exact absurd ht (by decide)
      · rcases hout with ⟨h1,_⟩ | ⟨_,k,hk,hn⟩
        · exact absurd (e1.symm.trans h1) (by decide)
        · exact ⟨e+k,by omega_using [hk],by rw [← aseeds_eq h hk]; exact hn⟩

end VG.Proof.MlDsa.AArch64.Sign

namespace VG.Proof.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Sign

theorem sample3_ok {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} {σ : State} {e b : Nat}
    (hc : batchChk p e = true) (hs : slots3Chk p e = true) (hb : b ≤ e+3) {s : State} (h : IR p D σ e b s) :
    WP isa (sample3 P p e) s (IR p D σ (e+3) (e+3)) := by
  unfold sample3
  exact WP.seq (WP.mono (slots3_ok hs h) fun t ht => batch_ok hP hc hb ht.1)

theorem sampleAll_ok {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} (h3 : Ok3 p)
    (hc : aChk p = true) {σ s : State} (h : IR p D σ 0 0 s) :
    WP isa (sampleAll P p) s (IA p D σ (p.k*p.ℓ)) := by
  have hp : p ∈ [mlDsa44,mlDsa65,mlDsa87] := by rcases h3 with rfl | rfl | rfl <;> simp
  have he : ∀ e < p.k*p.ℓ,eChk p e = true := by
    simp only [aChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
    exact hc.1.1.1
  unfold sampleAll
  refine WP.seq (WP.mono (seqR_ok (I := fun g => IR p D σ (3*g) (3*g)) (p.k*p.ℓ/3) 0
    (fun g _ hg s h => sample3_ok hP (batchChk_ok p hp (3*g) (by omega_using [hg]))
      (slots3Chk_ok p hp (3*g) (by omega_using [hg])) (Nat.le_add_right _ _) h) s h) fun t ht => ?_)
  rw [Nat.zero_add] at ht
  have htail : p.k*p.ℓ%3 ≠ 2 → _ := fun _ => seqR_ok (I := IA p D σ) (p.k*p.ℓ%3) (3*(p.k*p.ℓ/3))
    (fun e _ he' s h => sampleE_ok hP (he e (by omega_using [he'])) h) t ht.ia
  have eqn : 3*(p.k*p.ℓ/3)+p.k*p.ℓ%3 = p.k*p.ℓ := by omega_using []
  unfold sampleRest
  split
  · rename_i h2
    have h3' : 3 ≤ p.k*p.ℓ := by rcases h3 with rfl | rfl | rfl <;> decide
    have := sample3_ok hP (batchChk_ok p hp (p.k*p.ℓ-3) (by omega_using [h3'])) (slots3Chk_ok p hp (p.k*p.ℓ-3) (by omega_using [h3']))
      (by omega_using [h2, h3']) (ht.back (k := p.k*p.ℓ-3) (by omega_using [h2]))
    rw [Nat.sub_add_cancel h3'] at this
    exact WP.mono this fun _ h => h.ia
  · rename_i h2
    simpa only [eqn] using htail h2

theorem expandA_ok {P : Prims} {D : Nat} (hP : PrimsOk P D) {p : Params} (h3 : Ok3 p) (hc : aChk p = true) {σ s : State}
    (hs : StF p D σ s) (h15 : s.gpr .x24 = 1) : WP isa (Impl.MlDsa.AArch64.Sign.expandA P p) s (IA p D σ (p.k*p.ℓ)) := by
  have hc' := hc
  simp only [aChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨_,hcp⟩,hst⟩,hsk⟩ := hc'
  unfold Impl.MlDsa.AArch64.Sign.expandA
  refine WP.seq (WP.mono (copyP_ok hs.lay hcp) fun s1 ⟨hP1,hcs1,hb⟩ => ?_)
  have S1 := hs.step hP1 hst
  have e15 : s1.gpr .x24 = 1 := by rw [hcs1.get .x24,h15]
  refine WP.seq (WP.mono (rhoSlots_ok (by rcases h3 with rfl | rfl | rfl <;> simp) ⟨S1,by rw [hP1.pa (by decide),hb,rhoOf,← hs.st.sk,VG.Proof.MlKem.bytesAt_take _ _ hsk],
    .inr e15,fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _),fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    fun h0 => absurd (h0.symm.trans e15) (by decide)⟩) fun t ht => sampleAll_ok hP h3 hc ht.1)

end VG.Proof.MlDsa.AArch64.Sign
