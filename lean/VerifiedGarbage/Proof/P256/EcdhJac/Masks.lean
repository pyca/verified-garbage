module

public import VerifiedGarbage.Impl.P256.VerifySparse
public import VerifiedGarbage.Proof.P256.EcdhJac.Dblu
public import VerifiedGarbage.Proof.P256.EcdhJac.DbluCertificate
public import VerifiedGarbage.Proof.P256.EcdhJac.State
public import VerifiedGarbage.Proof.P256.EcdhTable.Dblu
public import VerifiedGarbage.Proof.P256.EcdhTable.Zaddu
public import VerifiedGarbage.Proof.Weierstrass.CheckPointContract
public import VerifiedGarbage.Proof.Weierstrass.InverseContract
public import VerifiedGarbage.Proof.Weierstrass.PointOpsContract
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedCall
import VerifiedGarbage.Proof.Ed25519.AArch64.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.P256.EcdhJac.Frame
import VerifiedGarbage.Proof.P256.EcdhJac.StoreWords
import VerifiedGarbage.Proof.P256.EcdhJac.ZadduCertificate
import VerifiedGarbage.Proof.P256.VerifySparse.Fprog
import VerifiedGarbage.Proof.Weierstrass.AArch64.CopyKeep
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAdd
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJDigit
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.WinJacMath


/-! ### `P256.EcdhTable.RawField`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

 theorem table_raw_field {N : List FOp}
    (hout : ∀op∈N,op.out<13)
    {Rd : List Nat} (hreads : readsOk N Rd=true)
    {base : Addr} {V : List Nat} {E : Nat → Fe C} {s : State}
    (hi : Inv M base 8192 C.p Sl V E s) (hv : ∀i∈Rd,tblσ i∈V) :
    WP isa (.block ((N.map (FOp.rename tblσ)).flatMap Impl.P256.VerifySparse.op)) s fun t =>
      ProgKeep M base tblW s t ∧
      Inv M base 8192 C.p Sl (validAfter (N.map (FOp.rename tblσ)) V)
        (runOps (N.map (FOp.rename tblσ)) E) t ∧
      ∀i,runOps (N.map (FOp.rename tblσ)) E (tblσ i)=runOps N (fun j => E (tblσ j)) i := by
  have nd : tblW.Nodup := by decide
  have hp : ∀x∈[K.P.x,K.P.y,K.P.z],x∉tblW := by decide
  have inj : ∀op∈N,∀y,tblσ y=tblσ op.out→y=op.out := fun op hop y =>
    getD_append_inj nd hp (hp _ (by simp)) (by simpa [tblW] using hout op hop) y
  have hs : ∀i,Sl (tblσ i) := fun i =>
    (show ∀x∈tblW++[K.P.x,K.P.y,K.P.z],Sl x from by decide +kernel) _
      (getD_append_mem (by simp) i)
  have hsops : ∀op∈N.map (FOp.rename tblσ),∀x∈op.out::op.ins,Sl x := by
    intro op hop
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp hop
    cases op <;> simp only [FOp.rename,FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,or_false] <;>
      rintro x (rfl|rfl|rfl) <;> exact hs _
  refine WP.mono (VerifySparse.fprog_ok (M:=M) (m:=C.p) rfl rfl layout aligned (unitMod_pow_two (by decide) _)
    (N.map (FOp.rename tblσ)) hi hsops
    (readsOk_mono (readsOk_rename tblσ hreads) (by
      intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; exact hv i hi))) fun t ⟨kt,it⟩ =>
      ⟨kt.mono ?_,it,fun i => congrFun (runOps_rename tblσ N E inj) i⟩
  intro x hx
  obtain ⟨op,hop,rfl⟩ := List.mem_map.mp hx
  obtain ⟨op,hopN,rfl⟩ := List.mem_map.mp hop
  rw [FOp.out_rename]
  unfold tblσ
  rw [getD_append_left (by simpa [tblW] using hout op hopN)]
  exact List.getElem_mem _

end VG.Proof.P256.EcdhJac

end

end

@[expose] public section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

 theorem dblu_raw_ok (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {base : Addr} {P : Point C} {k : Nat} {s : State} (hP : onCurve C P=true)
    (hf : Fixed base P k s) :
    WP isa (.block (Impl.P256.EcdhJac.dbluOps.flatMap Impl.P256.VerifySparse.op)) s fun t =>
      Frame base work s t ∧ Fixed base P k t ∧
      JPt base t selectedSlot (mul 2 P) ∧
      InvJ C (tmv C 4 base t K.S.t3) (tmv C 4 base t K.S.t2) (tmv C 4 base t K.E.z) P ∧
      wordsVal t.mem base K.S.t3 4<C.p ∧ wordsVal t.mem base K.S.t2 4<C.p := by
  rw [dblu_eq]
  refine WP.mono (table_raw_field (N:=dbluN) (by decide) (by decide : readsOk dbluN [13,14,15]=true)
    hf.field (by decide)) fun t ⟨kt,it,eqs⟩ => ?_
  have fr := tblFrame kt
  have vals := fun {i : Nat} (h : i∈dbluN.map FOp.out) => tbl_val it eqs h
  have h15 : tmv C 4 base s (tblσ 15)=1 := hf.one
  obtain ⟨hT,h11,h12,h5,h4⟩ := dbluN_run (fun j => tmv C 4 base s (tblσ j)) h15
  generalize runOps dbluN (fun j => tmv C 4 base s (tblσ j))=r at vals hT h11 h12 h5 h4
  have jp : InvJ C (tmv C 4 base s (tblσ 13)) (tmv C 4 base s (tblσ 14)) 1 P := by
    have h := InvJ.of_rep01 hf.peer (Or.inl hf.one)
    rw [hf.one] at h
    exact h
  have j2 := InvJ.dbl' hC ha hP jp hT
  have pp : add P P=mul 2 P := by
    rw [show add P P=add (mul 1 P) (mul 1 P) by rw [mul_one_pt],hC.add_mul_mul hP]
  rw [pp] at j2
  have p0 : P≠.infinity := fun hh => hC.one_ne_zero ((jp.z_zero_iff hC).mpr hh)
  have hz : r 10≠0 := fun h => Window5.mul_ne_infinity hO hP p0 (by decide) (by decide)
    ((j2.z_zero_iff hC).mp h)
  have jd : InvJ C (r 5) (r 4) (r 10) P :=
    -- `-lia`: Lean 4.36's `grind` builds a proof the kernel rejects from `lia`
    -- over `Fin` of a non-literal modulus (lean4#15857, fixed in 4.37).
    jp.rescale hC hz hC.one_ne_zero h5 h4 (by grind -lia only)
  have v4 := vals (i:=4) (by decide)
  have v5 := vals (i:=5) (by decide)
  have v8 := vals (i:=8) (by decide)
  have v9 := vals (i:=9) (by decide)
  have v10 := vals (i:=10) (by decide)
  have v11 := vals (i:=11) (by decide)
  have v12 := vals (i:=12) (by decide)
  have hv : ∀i<5,tmv C 4 base t (selectedSlot i)=r (8+i) ∧
      wordsVal t.mem base (selectedSlot i) 4<C.p := by
    intro i hi
    have : i=0∨i=1∨i=2∨i=3∨i=4 := by omega_using [hi]
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact v8
    · exact v9
    · exact v10
    · exact v11
    · exact v12
  refine ⟨fr,hf.keep (frame_build fr),⟨fun i hi => (hv i hi).2,?_,?_,?_,?_⟩,?_,v5.2,v4.2⟩
  · rw [(hv 0 (by decide)).1,(hv 1 (by decide)).1,(hv 2 (by decide)).1]; exact j2
  · rw [(hv 2 (by decide)).1]; exact hz
  · rw [(hv 3 (by decide)).1,(hv 2 (by decide)).1]; exact h11
  · rw [(hv 4 (by decide)).1,(hv 3 (by decide)).1,(hv 2 (by decide)).1]; exact h12
  · change InvJ C (tmv C 4 base t (tblσ 5)) (tmv C 4 base t (tblσ 4)) (tmv C 4 base t (tblσ 10)) P
    rw [v5.1,v4.1,v10.1]
    exact jd

end VG.Proof.P256.EcdhJac

end

/-! ### `P256.EcdhJac.Zaddu`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

theorem zaddu_x (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn17 : 17 ≤ C.n) {m : Nat} (h2 : 2 ≤ m) (h15 : m ≤ 15) {X1 Y1 X2 Y2 Z : Fe C}
    (h1 : InvJ C X1 Y1 Z P) (hm : InvJ C X2 Y2 Z (mul m P)) (hz : Z ≠ 0) : X1 - X2 ≠ 0 := by
  intro hx
  obtain ⟨ne1, ne2⟩ := Window5.tbl_noexc hC hO hP hP0 hn17 h2 h15
  have hx' : X1 * (Z * Z) - X2 * (Z * Z) = 0 := by
    -- `-lia`: Lean 4.36's `grind` builds a proof the kernel rejects from `lia`
    -- over `Fin` of a non-literal modulus (lean4#15857, fixed in 4.37).
    have e : X1 * (Z * Z) - X2 * (Z * Z) = (X1 - X2) * (Z * Z) := by grind -lia
    rw [e, hx]; grind -lia
  by_cases hy : Y1 * Z * (Z * Z) - Y2 * Z * (Z * Z) = 0
  · exact ne1 (hm.same hC h1 hz hz hx' hy)
  · exact ne2 (hm.opposite hC (hC.onCurve_mul hP m) hP h1 hz hz hx' hy)

end VG.Proof.P256.EcdhJac

end

end

/-! ### `P256.EcdhTable.ZadduRaw`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

theorem zaddu_raw_ok (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {base : Addr} {P : Point C} {k m : Nat} {s : State} (hP : onCurve C P=true)
    (hm2 : 2≤m) (hm15 : m≤15) (hf : Fixed base P k s)
    (hp : JPt base s selectedSlot (mul m P))
    (hl : ∀x∈[K.D.x,K.D.y],wordsVal s.mem base x 4<C.p)
    (hd : InvJ C (tmv C 4 base s K.D.x) (tmv C 4 base s K.D.y) (tmv C 4 base s K.E.z) P) :
    WP isa (.block (Impl.P256.EcdhJac.zadduOps.flatMap Impl.P256.VerifySparse.op)) s fun t =>
      Frame base work s t ∧ Fixed base P k t ∧ JPt base t selectedSlot (mul (m+1) P) ∧
      (∀x∈[K.D.x,K.D.y],wordsVal t.mem base x 4<C.p) ∧
      InvJ C (tmv C 4 base t K.D.x) (tmv C 4 base t K.D.y) (tmv C 4 base t K.E.z) P ∧ t.gpr .x19=s.gpr .x19 := by
  have hi : Inv M base 8192 C.p Sl [K.D.x,K.D.y,K.E.x,K.E.y,K.E.z,5400] (tmv C 4 base s) s := by
    refine ⟨hf.field.scr,hf.field.mod,by decide,?_,fun _ _ => rfl⟩
    intro x hx
    have hh : x=K.D.x∨x=K.D.y∨x=K.E.x∨x=K.E.y∨x=K.E.z∨x=5400 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hl _ (by decide)
    · exact hl _ (by decide)
    · exact hp.lt 0 (by decide)
    · exact hp.lt 1 (by decide)
    · exact hp.lt 2 (by decide)
    · exact hp.lt 3 (by decide)
  rw [zaddu_eq]
  refine WP.mono (table_raw_field (N:=zadduN) (by decide)
    (by decide : readsOk zadduN [0,1,8,9,10,11]=true) hi (by decide)) fun t ⟨kt,it,eqs⟩ => ?_
  have fr := tblFrame kt
  have vals := fun {i : Nat} (h : i∈zadduN.map FOp.out) => tbl_val it eqs h
  obtain ⟨ht,h11,h12⟩ := zadduN_run (fun j => tmv C 4 base s (tblσ j))
  generalize runOps zadduN (fun j => tmv C 4 base s (tblσ j))=r at vals ht h11 h12
  have h2 : tmv C 4 base s (tblσ 11)=tmv C 4 base s (tblσ 10)*tmv C 4 base s (tblσ 10) := hp.z2
  have jp : InvJ C (tmv C 4 base s K.P.x) (tmv C 4 base s K.P.y) 1 P := by
    have h := InvJ.of_rep01 hf.peer (Or.inl hf.one); rw [hf.one] at h; exact h
  have p0 : P≠.infinity := fun hh => hC.one_ne_zero ((jp.z_zero_iff hC).mpr hh)
  have hx := zaddu_x hC hO hP p0 (by decide) hm2 hm15 hd hp.jac hp.z
  obtain ⟨js,jd⟩ := InvJ.zaddu hC ha hP (hC.onCurve_mul hP m) hd hp.jac hp.z hx
  have hm : add (mul m P) P=mul (m+1) P := by
    calc
      add (mul m P) P=add (mul m P) (mul 1 P) := by rw [mul_one_pt]
      _=mul (m+1) P := hC.add_mul_mul hP m 1
  rw [hm] at js
  change ((r 8,r 9,r 10),(r 0,r 1))=zadduF _ _ _ _ _ at ht
  change InvJ C (zadduF (tmv C 4 base s (tblσ 0)) (tmv C 4 base s (tblσ 1))
    (tmv C 4 base s (tblσ 8)) (tmv C 4 base s (tblσ 9)) (tmv C 4 base s (tblσ 10))).1.1
    (zadduF (tmv C 4 base s (tblσ 0)) (tmv C 4 base s (tblσ 1))
    (tmv C 4 base s (tblσ 8)) (tmv C 4 base s (tblσ 9)) (tmv C 4 base s (tblσ 10))).1.2.1
    (zadduF (tmv C 4 base s (tblσ 0)) (tmv C 4 base s (tblσ 1))
    (tmv C 4 base s (tblσ 8)) (tmv C 4 base s (tblσ 9)) (tmv C 4 base s (tblσ 10))).1.2.2 _ at js
  have js' : InvJ C (r 8) (r 9) (r 10) (mul (m+1) P) := by
    have hh := congrArg (fun q : (Fe C × Fe C × Fe C) × (Fe C × Fe C) =>
      InvJ C q.1.1 q.1.2.1 q.1.2.2 (mul (m+1) P)) ht
    exact hh.mpr js
  have jd' : InvJ C (r 0) (r 1) (r 10) P := by
    have hh := congrArg (fun q : (Fe C × Fe C × Fe C) × (Fe C × Fe C) =>
      InvJ C q.2.1 q.2.2 q.1.2.2 P) ht
    exact hh.mpr jd
  have hz : r 10≠0 := fun hh => Window5.mul_ne_infinity hO hP p0 (by omega_using [])
    (by
      have hn : 17≤C.n := by decide
      omega_using [hm15, hn]) ((js'.z_zero_iff hC).mp hh)
  have v0 := vals (i:=0) (by decide)
  have v1 := vals (i:=1) (by decide)
  have hv : ∀i<5,tmv C 4 base t (selectedSlot i)=r (8+i) ∧ wordsVal t.mem base (selectedSlot i) 4<C.p := by
    intro i hi
    have : i=0∨i=1∨i=2∨i=3∨i=4 := by omega_using [hi]
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact vals (i:=8) (by decide)
    · exact vals (i:=9) (by decide)
    · exact vals (i:=10) (by decide)
    · exact vals (i:=11) (by decide)
    · exact vals (i:=12) (by decide)
  refine ⟨fr,hf.keep (frame_build fr),⟨fun i hi => (hv i hi).2,?_,?_,?_,?_⟩,?_,?_,kt.gpr _ (by decide)⟩
  · rw [(hv 0 (by decide)).1,(hv 1 (by decide)).1,(hv 2 (by decide)).1]; exact js'
  · rw [(hv 2 (by decide)).1]; exact hz
  · rw [(hv 3 (by decide)).1,(hv 2 (by decide)).1]; exact h11 h2
  · rw [(hv 4 (by decide)).1,(hv 3 (by decide)).1,(hv 2 (by decide)).1]; exact h12
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact v0.2
    · rw [List.mem_singleton.mp hx]; exact v1.2
  · change InvJ C (tmv C 4 base t (tblσ 0)) (tmv C 4 base t (tblσ 1)) (tmv C 4 base t (tblσ 10)) P
    rw [v0.1,v1.1,(vals (i:=10) (by decide)).1]
    exact jd'

end VG.Proof.P256.EcdhJac

end

end

@[expose] public section

namespace VG.Proof.P256.EcdhTable
open VG VG.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open EcdhJac Spec.Weierstrass

theorem observed_words {base : Addr} {s t : State} {observe : Nat → Prop}
    (hw : ∀ off,observe off → off%8=0 → off+8≤8192 → word t.mem base off=word s.mem base off)
    {d : Nat} (hd : d%8=0) (hb : d+32≤8192) (ho : ∀i<4,observe (d+8*i)) :
    wordsVal t.mem base d 4=wordsVal s.mem base d 4 := by
  have h0 := hw d (by simpa using ho 0 (by decide)) hd (by omega_using [hb])
  have h1 := hw (d+8) (by simpa using ho 1 (by decide)) (by omega_using [hd]) (by omega_using [hb])
  have h2 := hw (d+16) (by simpa using ho 2 (by decide)) (by omega_using [hd]) (by omega_using [hb])
  have h3 := hw (d+24) (by simpa using ho 3 (by decide)) (by omega_using [hd]) (by omega_using [hb])
  simp only [wordsVal,show d+8+8=d+16 by omega_using [],show d+8+8+8=d+24 by omega_using [],h0,h1,h2,h3]

theorem fixed_keeps {base : Addr} {P : Point C} {k : Nat} {s t : State} (hf : Fixed base P k s)
    (hk : VG.Proof.Ed25519.AArch64.Keeps allocatedRegs s t) : Fixed base P k t :=
  hf.keep (frame_build ((VG.Proof.Ecdsa.Verify.AArch64.AllocatedCall.frame_of_keeps hk).widenRegs allocated_regs))

theorem tmv_keeps {base : Addr} {s t : State} (hk : VG.Proof.Ed25519.AArch64.Keeps allocatedRegs s t) :
    tmv C 4 base t=tmv C 4 base s := by
  funext x; unfold tmv; rw [hk.mem]

theorem dblu_ok (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {base : Addr} {P : Point C} {k : Nat} {s : State} (hP : onCurve C P=true)
    (hf : Fixed base P k s) :
    WP isa (Impl.P256.EcdhTable.program true) s fun t =>
      EcdhJac.Frame base work s t ∧ Fixed base P k t ∧ JPt base t selectedSlot (mul 2 P) ∧
      InvJ C (tmv C 4 base t K.S.t3) (tmv C 4 base t K.S.t2) (tmv C 4 base t K.E.z) P ∧
      wordsVal t.mem base K.S.t3 4<C.p ∧ wordsVal t.mem base K.S.t2 4<C.p := by
  refine WP.mono (Dblu.refine hf.field.scr fun a hk => WP.mono
    (dblu_raw_ok hC ha hO hP (fixed_keeps hf hk)) fun _ h => h.2.2) fun t ⟨u,hu,hw,hk⟩ => ?_
  have fr : EcdhJac.Frame base work s t := hk.widenRegs allocated_regs
  have he : ∀d∈[704,736,768,864,896,5400,5432],wordsVal t.mem base d 4=wordsVal u.mem base d 4 := by
    intro d hd
    apply observed_words hw
    · exact (show ∀d∈[704,736,768,864,896,5400,5432],d%8=0 from by decide) d hd
    · exact (show ∀d∈[704,736,768,864,896,5400,5432],d+32≤8192 from by decide) d hd
    · exact (show ∀d∈[704,736,768,864,896,5400,5432],∀i<4,Dblu.observe (d+8*i) from by decide +kernel) d hd
  have ht : ∀d∈[704,736,768,864,896,5400,5432],tmv C 4 base t d=tmv C 4 base u d := by
    intro d hd; unfold tmv; rw [he d hd]
  refine ⟨fr,hf.keep (frame_build fr),hu.1.congr ?_,?_,?_,?_⟩
  · intro i hi
    exact he _ ((show ∀i<5,selectedSlot i∈[704,736,768,864,896,5400,5432] from by decide) i hi)
  · rw [ht _ (by decide),ht _ (by decide),ht _ (by decide)]
    exact hu.2.1
  · rw [he _ (by decide)]; exact hu.2.2.1
  · rw [he _ (by decide)]; exact hu.2.2.2

theorem zaddu_ok (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {base : Addr} {P : Point C} {k m : Nat} {s : State} (hP : onCurve C P=true)
    (hm2 : 2≤m) (hm15 : m≤15) (hf : Fixed base P k s)
    (hp : JPt base s selectedSlot (mul m P))
    (hl : ∀x∈[K.D.x,K.D.y],wordsVal s.mem base x 4<C.p)
    (hd : InvJ C (tmv C 4 base s K.D.x) (tmv C 4 base s K.D.y) (tmv C 4 base s K.E.z) P) :
    WP isa (Impl.P256.EcdhTable.program false) s fun t =>
      EcdhJac.Frame base work s t ∧ Fixed base P k t ∧ JPt base t selectedSlot (mul (m+1) P) ∧
      (∀x∈[K.D.x,K.D.y],wordsVal t.mem base x 4<C.p) ∧
      InvJ C (tmv C 4 base t K.D.x) (tmv C 4 base t K.D.y) (tmv C 4 base t K.E.z) P ∧ t.gpr .x19=s.gpr .x19 := by
  refine WP.mono (Zaddu.refine hf.field.scr fun a hk => WP.mono (zaddu_raw_ok hC ha hO hP hm2 hm15 (fixed_keeps hf hk)
    (hp.congr fun i hi => by rw [hk.mem]) (fun x hx => by rw [hk.mem]; exact hl x hx)
    (by rw [tmv_keeps hk]; exact hd)) fun _ h => (⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩ : _ ∧ _ ∧ _))
    fun t ⟨u,hu,hw,hk⟩ => ?_
  have fr : EcdhJac.Frame base work s t := hk.widenRegs allocated_regs
  have he : ∀d∈[608,640,704,736,768,5400,5432],wordsVal t.mem base d 4=wordsVal u.mem base d 4 := by
    intro d hd
    apply observed_words hw
    · exact (show ∀d∈[608,640,704,736,768,5400,5432],d%8=0 from by decide) d hd
    · exact (show ∀d∈[608,640,704,736,768,5400,5432],d+32≤8192 from by decide) d hd
    · exact (show ∀d∈[608,640,704,736,768,5400,5432],∀i<4,Zaddu.observe (d+8*i) from by decide +kernel) d hd
  have ht : ∀d∈[608,640,704,736,768,5400,5432],tmv C 4 base t d=tmv C 4 base u d := by
    intro d hd; unfold tmv; rw [he d hd]
  refine ⟨fr,hf.keep (frame_build fr),hu.1.congr ?_,?_,?_,hk.regs.gpr _ allocatedRegs_x19⟩
  · intro i hi
    exact he _ ((show ∀i<5,selectedSlot i∈[608,640,704,736,768,5400,5432] from by decide) i hi)
  · intro d hd
    rw [he d (by exact (show ∀d∈[K.D.x,K.D.y],d∈[608,640,704,736,768,5400,5432] from by decide) d hd)]
    exact hu.2.1 d hd
  · rw [ht _ (by decide),ht _ (by decide),ht _ (by decide)]
    exact hu.2.2

end VG.Proof.P256.EcdhTable

end

/-! ### `P256.EcdhJac.BuildState`, which this module and modules that import it used -/

section

/-! ## `Store` -/

@[expose] public section

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open VG.Impl.P256.EcdhJac (entryAddr storeEntry selectedWord)

theorem entryAddr_ok {base : Addr} {s : State} {m : Nat}
    (hs : s.gpr .x0=base) (hm : 1≤m) (h19 : s.gpr .x19=BitVec.ofNat 64 m) :
    WP isa (.block entryAddr) s fun t =>
      t.gpr .x16=off base (2816+160*(m-1)) ∧ Keeps [.x1,.x2,.x16] s t := by
  apply WP.of_runBlock
  simp only [entryAddr,runBlock_cons,runStep_some,runBlock_nil,exec,read_x,
    show (1:Nat)<4096 by decide,show VG.Impl.P256.EcdhJac.K.tbl=2816 from rfl,
    show (2816:Nat)<4096 by decide,show 16*0<64 by decide,ite_true,
    RegUpd.gpr_write,BitVec.setWidth_eq,Size.bits,reduceCtorEq,ite_false,h19,hs,
    Option.some.injEq,exists_eq_left']
  refine ⟨?_,⟨fun r hr => ?_,rfl,rfl,rfl,rfl⟩⟩
  · rw [BitVec.ofNat_sub_ofNat_of_le m 1 (by decide) hm]
    change base+BitVec.ofNat 64 2816+BitVec.ofNat 64 (m-1)*BitVec.ofNat 64 160=off base (2816+160*(m-1))
    rw [←BitVec.ofNat_mul]
    simp only [off,BitVec.ofNat_add,BitVec.add_assoc,Nat.mul_comm]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [RegUpd.gpr_write,hr.1,hr.2.1,hr.2.2,ite_false]

/-- Store all five selected coordinates to the public construction index. -/
theorem storeEntry_ok {base : Addr} {s : State} {m : Nat}
    (hs : Scr s base 8192) (hm : 1≤m) (hm16 : m≤16)
    (h19 : s.gpr .x19=BitVec.ofNat 64 m) :
    WP isa (.block storeEntry) s fun t =>
      (∀i<20,word t.mem base (2816+160*(m-1)+8*i)=word s.mem base (selectedWord i)) ∧
      KeepRegs [.x1,.x2,.x16] s t ∧ Outside base (2816+160*(m-1)) 160 s.mem t.mem := by
  rw [storeEntry,WP.block_append_iff]
  refine WP.mono (entryAddr_ok hs.x0 hm h19) fun a ⟨pa,ka⟩ => ?_
  have ha := hs.of_keeps ka (by decide)
  refine WP.mono (tableStoreWords_ok (n:=20) ha pa (by omega_arith)
    (by intro i hi; change (if i<12 then 704+8*i else 5400+8*(i-12))+8≤8192; split <;> omega_arith)
    (by intro i hi; change (if i<12 then 704+8*i else 5400+8*(i-12))%8=0; split <;> omega_arith)
    (by intro i hi; change 2816+160*(m-1)+8*20≤(if i<12 then 704+8*i else 5400+8*(i-12)) ∨ (if i<12 then 704+8*i else 5400+8*(i-12))+8≤2816+160*(m-1); split <;> omega_arith) 20 (by omega_arith)) fun t ⟨vals,kt,ot⟩ => ?_
  refine ⟨?_,(Keeps.regs ka).trans (kt.mono (by regions_sub)),?_⟩
  · simpa only [ka.mem] using vals
  · simpa only [ka.mem] using ot

theorem storePoint_ok {base : Addr} {s : State} {m : Nat} {Q : Spec.Weierstrass.Point C}
    (hs : Scr s base 8192) (hm : 1≤m) (hm16 : m≤16)
    (h19 : s.gpr .x19=BitVec.ofNat 64 m) (hq : JPt base s selectedSlot Q) :
    WP isa (.block storeEntry) s fun t =>
      Frame base buildWork s t ∧ Outside base (2816+160*(m-1)) 160 s.mem t.mem ∧
      JPt base t (entrySlot m) Q ∧ t.gpr .x19=s.gpr .x19 := by
  refine WP.mono (storeEntry_ok hs hm hm16 h19) fun t ⟨hv,hk,ho⟩ => ⟨?_,ho,?_,hk.gpr _ (by decide)⟩
  · exact ⟨hk.mono (by decide),ho.unch.cover (by
      intro w hw; rw [List.mem_singleton.mp hw]
      exact ⟨(2816,2560),by simp [buildWork],by omega_arith,by omega_arith⟩)⟩
  · apply hq.congr
    intro c hc
    apply wordsVal_of_words₂
    intro i hi
    have h := hv (4*c+i) (by omega_arith)
    have dst : 2816+160*(m-1)+8*(4*c+i)=entrySlot m c+8*i := by unfold entrySlot; omega_arith
    have src : selectedWord (4*c+i)=selectedSlot c+8*i := by
      change (if 4*c+i<12 then 704+8*(4*c+i) else 5400+8*(4*c+i-12))=
        (if c<3 then 704+32*c else 5400+32*(c-3))+8*i
      split <;> split <;> omega_arith
    simpa only [dst,src] using h

end VG.Proof.P256.EcdhJac

end

/-! ## `BuildInit` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open Spec.Weierstrass

 theorem opFrame {base : Addr} {s t : State} {o : Nat} (ho : o∈[608,640,704,736,768,5400,5432])
    (hk : OpKeep M base o s t) : Frame base work s t := by
  refine ⟨(⟨hk.gpr,hk.rd,hk.wr,hk.sp⟩ : KeepRegs (clob M.n) s t).mono clob_regs,?_⟩
  have h : Unch base [(o,32),(128,32)] s.mem t.mem := fun x hx => hk.mem x (hx (o,32) (by simp)) (hx (128,32) (by simp))
  exact h.cover ((show ∀o∈[608,640,704,736,768,5400,5432],∀w∈[(o,32),(128,32)],
    ∃w'∈work,w'.1≤w.1 ∧ w.1+w.2≤w'.1+w'.2 from by decide +kernel) o ho)

 theorem initialPoint_ok {base : Addr} {P : Point C} {k : Nat} {s : State}
    (hf : Fixed base P k s) :
    WP isa (.block (copyPt 4 K.E K.P++copy 4 5400 K.P.z++copy 4 5432 K.P.z)) s fun t =>
      Frame base work s t ∧ Fixed base P k t ∧ JPt base t selectedSlot P := by
  simp only [copyPt,List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (copyField_ok layout aligned hf.field (o:=704) (a:=K.P.x) (by decide) (by decide))
    fun a ⟨ka,ia⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (copyField_ok layout aligned ia (o:=736) (a:=K.P.y) (by decide) (by decide))
    fun b ⟨kb,ib⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (copyField_ok layout aligned ib (o:=768) (a:=K.P.z) (by decide) (by decide))
    fun d ⟨kd,id⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (copyField_ok layout aligned id (o:=5400) (a:=K.P.z) (by decide) (by decide))
    fun e ⟨ke,ie⟩ => ?_
  refine WP.mono (copyField_ok layout aligned ie (o:=5432) (a:=K.P.z) (by decide) (by decide))
    fun t ⟨kt,it⟩ => ?_
  have fr := ((((opFrame (by decide) ka).trans (opFrame (by decide) kb)).trans
    (opFrame (by decide) kd)).trans (opFrame (by decide) ke)).trans (opFrame (by decide) kt)
  have one : tmv C 4 base s 224=1 := hf.one
  have hv : ∀i<5,tmv C 4 base t (selectedSlot i)=
      if i=0 then tmv C 4 base s K.P.x else if i=1 then tmv C 4 base s K.P.y else 1 := by
    intro i hi
    have he := it.val (selectedSlot i) (by
      have : i=0∨i=1∨i=2∨i=3∨i=4 := by omega_arith
      rcases this with rfl|rfl|rfl|rfl|rfl <;> decide)
    change tmv C 4 base t (selectedSlot i)=_ at he
    have : i=0∨i=1∨i=2∨i=3∨i=4 := by omega_arith
    rcases this with rfl|rfl|rfl|rfl|rfl <;>
      simpa only [selectedSlot,show K.P.x=1280 from rfl,show K.P.y=1440 from rfl,
        show K.P.z=224 from rfl,Fun.update_apply,Nat.reduceLT,Nat.reduceAdd,Nat.reduceMul,
        Nat.reduceSub,Nat.reduceEqDiff,ite_true,ite_false,one] using he
  refine ⟨fr,hf.keep (frame_build fr),?_,?_,?_,?_,?_⟩
  · intro i hi
    apply it.lt
    have : i=0∨i=1∨i=2∨i=3∨i=4 := by omega_arith
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [hv 0 (by decide),hv 1 (by decide),hv 2 (by decide)]
    simp only [Nat.reduceEqDiff,ite_true,ite_false]
    have hj := InvJ.of_rep01 hf.peer (Or.inl hf.one)
    rw [hf.one] at hj
    exact hj
  · rw [hv 2 (by decide)]
    exact (by decide : (1 : Fin C.p) ≠ 0)
  · simp only [hv 3 (by decide),hv 2 (by decide),Nat.reduceEqDiff,ite_false]
    -- `-lia`: Lean 4.36's `grind` builds a proof the kernel rejects from `lia`
    -- over `Fin` of a non-literal modulus (lean4#15857, fixed in 4.37).
    grind -lia
  · simp only [hv 4 (by decide),hv 3 (by decide),hv 2 (by decide),Nat.reduceEqDiff,ite_false]
    grind

end VG.Proof.P256.EcdhJac

end

/-! ## `BuildState` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

structure BuildInv (base : Addr) (P : Point C) (k m : Nat) (s : State) : Prop where
  fixed : Fixed base P k s
  table : TblOk base P m s
  selected : JPt base s selectedSlot (mul m P)
  counter : s.gpr .x19=BitVec.ofNat 64 m

structure CoZInv (base : Addr) (P : Point C) (k m : Nat) (s : State) : Prop where
  inv : BuildInv base P k m s
  lt : ∀x∈[K.D.x,K.D.y],wordsVal s.mem base x 4<C.p
  d : InvJ C (tmv C 4 base s K.D.x) (tmv C 4 base s K.D.y) (tmv C 4 base s K.E.z) P

theorem table_keep {base : Addr} {P : Point C} {n : Nat} {s t : State}
    (h : TblOk base P n s) (hn : n≤16) (hk : Frame base work s t) : TblOk base P n t := by
  intro a ha han
  apply (h a ha han).congr
  intro i hi
  exact hk.unch.wordsVal (by
    have hh : ∀a∈List.range 17,1≤a→∀i<5,∀w∈work,entrySlot a i+32≤w.1 ∨ w.1+w.2≤entrySlot a i := by decide +kernel
    exact hh a (List.mem_range.mpr (by omega_arith)) ha i hi) (by unfold entrySlot; omega_arith)

theorem table_store {base : Addr} {P : Point C} {m : Nat} {s t : State}
    (h : TblOk base P m s) (hm : m<16)
    (ho : Outside base (2816+160*m) 160 s.mem t.mem) : TblOk base P m t := by
  intro a ha ham
  apply (h a ha ham).congr
  intro i hi
  exact ho.wordsVal (by unfold entrySlot; omega_arith) (by unfold entrySlot; omega_arith)

theorem selected_store {base : Addr} {Q : Point C} {m : Nat} {s t : State}
    (h : JPt base s selectedSlot Q) (hm : 1≤m) (hm16 : m≤16)
    (ho : Outside base (2816+160*(m-1)) 160 s.mem t.mem) : JPt base t selectedSlot Q := by
  apply h.congr
  intro i hi
  apply ho.wordsVal
  · unfold selectedSlot; split <;> omega_arith
  · unfold selectedSlot; split <;> omega_arith

 theorem selected_keeps {base : Addr} {Q : Point C} {s t : State} {rs : List Reg}
    (h : JPt base s selectedSlot Q) (hk : VG.Proof.Ed25519.AArch64.Keeps rs s t) :
    JPt base t selectedSlot Q := h.congr (fun _ _ => by rw [hk.mem])

end VG.Proof.P256.EcdhJac

end

end

end

/-! ## `BuildStart` -/

@[expose] public section

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open Spec.Weierstrass

 theorem movCounter_ok (s : State) (n : BitVec 16) :
    WP isa (.block [.movz .x .x19 n 0]) s fun t => t.gpr .x19=n.setWidth 64 ∧ Keeps [.x19] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,Size.bits,
    show 16*0<64 by decide,ite_true,RegUpd.gpr_write,BitVec.setWidth_eq,
    Option.some.injEq,exists_eq_left']
  refine ⟨?_,fun r hr => ?_,rfl,rfl,rfl,rfl⟩
  · simp
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write,hr,ite_false]

 theorem buildStart_ok {base : Addr} {P : Point C} {k : Nat} {s : State} (hf : Fixed base P k s) :
    WP isa (.block (copyPt 4 K.E K.P++copy 4 5400 K.P.z++copy 4 5432 K.P.z++
      [.movz .x .x19 1 0]++Impl.P256.EcdhJac.storeEntry)) s fun t =>
      Frame base buildWork s t ∧ BuildInv base P k 1 t := by
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.mono (initialPoint_ok hf) fun a ⟨ka,fa,pa⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movCounter_ok a 1) fun b ⟨cb,kb⟩ => ?_
  have fb := fa.keep (frame_build ((AllocatedFrame.of_keeps kb).widenRegs (by decide)))
  have pb := selected_keeps pa kb
  refine WP.mono (storePoint_ok (m:=1) fb.field.scr (by decide) (by decide) cb pb) fun t ⟨kt,ot,pt,ct⟩ => ?_
  have pb' := selected_store (m:=1) pb (by decide) (by decide) ot
  have fr := (frame_build ka).trans
    (((AllocatedFrame.of_keeps kb).widenRegs (by decide)).trans kt)
  refine ⟨fr,⟨fb.keep kt,?_,?_,ct.trans cb⟩⟩
  · intro m hm hm1
    have : m=1 := by omega_using [hm, hm1]
    subst m
    simpa only [mul_one_pt] using pt
  · simpa only [mul_one_pt] using pb'

end VG.Proof.P256.EcdhJac

end

/-! ## `CopyD` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

theorem copyD_ok {base : Addr} {P Q : Point C} {k : Nat} {s : State}
    (hf : Fixed base P k s) (hp : JPt base s selectedSlot Q)
    (hd : InvJ C (tmv C 4 base s K.S.t3) (tmv C 4 base s K.S.t2) (tmv C 4 base s K.E.z) P)
    (hx : wordsVal s.mem base K.S.t3 4<C.p) (hy : wordsVal s.mem base K.S.t2 4<C.p) :
    WP isa (.block (copy 4 K.D.x K.S.t3++copy 4 K.D.y K.S.t2)) s fun t =>
      Frame base work s t ∧ JPt base t selectedSlot Q ∧
      (∀x∈[K.D.x,K.D.y],wordsVal t.mem base x 4<C.p) ∧
      InvJ C (tmv C 4 base t K.D.x) (tmv C 4 base t K.D.y) (tmv C 4 base t K.E.z) P := by
  have hi : Inv M base 8192 C.p Sl [K.S.t3,K.S.t2] (tmv C 4 base s) s :=
    ⟨hf.field.scr,hf.field.mod,by decide,fun x hh => by
      rcases List.mem_cons.mp hh with rfl|hh
      · exact hx
      · rw [List.mem_singleton.mp hh]; exact hy,fun _ _ => rfl⟩
  rw [WP.block_append_iff]
  refine WP.mono (copyField_ok layout aligned hi (o:=K.D.x) (a:=K.S.t3) (by decide) (by decide))
    fun a ⟨ka,ia⟩ => ?_
  refine WP.mono (copyField_ok layout aligned ia (o:=K.D.y) (a:=K.S.t2) (by decide) (by decide))
    fun t ⟨kt,it⟩ => ?_
  have fr := (opFrame (by decide) ka).trans (opFrame (by decide) kt)
  have un : Unch base [(608,32),(640,32),(128,32)] s.mem t.mem := by
    intro x hh
    exact (kt.mem x (hh (640,32) (by simp)) (hh (128,32) (by simp))).trans
      (ka.mem x (hh (608,32) (by simp)) (hh (128,32) (by simp)))
  have sel : ∀i<5,wordsVal t.mem base (selectedSlot i) 4=wordsVal s.mem base (selectedSlot i) 4 := by
    intro i hi
    exact un.wordsVal ((show ∀i<5,∀w∈[(608,32),(640,32),(128,32)],selectedSlot i+32≤w.1 ∨ w.1+w.2≤selectedSlot i from by decide +kernel) i hi)
      (by unfold selectedSlot; split <;> omega_using [hi])
  have vx := it.val K.D.x (by decide)
  have vy := it.val K.D.y (by decide)
  change tmv C 4 base t 608=_ at vx
  change tmv C 4 base t 640=_ at vy
  simp only [show K.D.x=608 from rfl,show K.D.y=640 from rfl,
    show K.S.t3=896 from rfl,show K.S.t2=864 from rfl,
    Fun.update_apply,Nat.reduceEqDiff,ite_true,ite_false] at vx vy
  refine ⟨fr,hp.congr sel,fun x hh => it.lt x ?_,?_⟩
  · rcases List.mem_cons.mp hh with rfl|hh
    · decide
    · rw [List.mem_singleton.mp hh]; decide
  · change InvJ C (tmv C 4 base t 608) (tmv C 4 base t 640) (tmv C 4 base t 768) P
    have vz : tmv C 4 base t 768=tmv C 4 base s 768 := by
      simpa only [selectedSlot,show 2<3 from by decide,ite_true,Nat.reduceMul,Nat.reduceAdd]
        using congrArg (fun x => toM C.p (2^(64*4)) x) (sel 2 (by decide))
    rw [vx,vy,vz]
    exact hd

end VG.Proof.P256.EcdhJac

end

/-! ## `BuildStore` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

 theorem storeCoZ_ok {base : Addr} {P : Point C} {k m : Nat} {s : State}
    (hm : 1≤m) (hm16 : m≤16) (hf : Fixed base P k s)
    (ht : TblOk base P (m-1) s) (hp : JPt base s selectedSlot (mul m P))
    (hl : ∀x∈[K.D.x,K.D.y],wordsVal s.mem base x 4<C.p)
    (hd : InvJ C (tmv C 4 base s K.D.x) (tmv C 4 base s K.D.y) (tmv C 4 base s K.E.z) P)
    (h19 : s.gpr .x19=BitVec.ofNat 64 m) :
    WP isa (.block Impl.P256.EcdhJac.storeEntry) s fun t =>
      Frame base buildWork s t ∧ CoZInv base P k m t := by
  refine WP.mono (storePoint_ok hf.field.scr hm hm16 h19 hp) fun t ⟨kt,ot,pt,ct⟩ => ?_
  have old := table_store ht (by omega_using [hm16]) ot
  have selected := selected_store hp hm hm16 ot
  have hv : ∀x∈[K.D.x,K.D.y,K.E.z],wordsVal t.mem base x 4=wordsVal s.mem base x 4 := by
    intro x hx
    exact ot.wordsVal (by
      have h : x=608∨x=640∨x=768 := by
        simpa only [show K.D.x=608 from rfl,show K.D.y=640 from rfl,show K.E.z=768 from rfl,List.mem_cons,List.not_mem_nil,or_false] using hx
      rcases h with rfl|rfl|rfl <;> omega_using []) (by
      have h : x=608∨x=640∨x=768 := by
        simpa only [show K.D.x=608 from rfl,show K.D.y=640 from rfl,show K.E.z=768 from rfl,List.mem_cons,List.not_mem_nil,or_false] using hx
      rcases h with rfl|rfl|rfl <;> omega_using [])
  refine ⟨kt,⟨⟨hf.keep kt,?_,selected,ct.trans h19⟩,?_,?_⟩⟩
  · intro a ha ham
    by_cases h : a=m
    · subst a; exact pt
    · exact old a ha (by omega_using [ham, h])
  · intro x hx
    rw [hv x (by
      rcases List.mem_cons.mp hx with rfl|hx
      · decide
      · rw [List.mem_singleton.mp hx]; decide)]
    exact hl x hx
  · have vx := congrArg (fun x => toM C.p (2^256) x) (hv K.D.x (by decide))
    have vy := congrArg (fun x => toM C.p (2^256) x) (hv K.D.y (by decide))
    have vz := congrArg (fun x => toM C.p (2^256) x) (hv K.E.z (by decide))
    change tmv C 4 base t K.D.x=tmv C 4 base s K.D.x at vx
    change tmv C 4 base t K.D.y=tmv C 4 base s K.D.y at vy
    change tmv C 4 base t K.E.z=tmv C 4 base s K.E.z at vz
    rw [vx,vy,vz]
    exact hd

end VG.Proof.P256.EcdhJac

end

/-! ## `BuildDblu` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open Spec.Weierstrass

theorem buildDblu_ok (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {base : Addr} {P : Point C} {k : Nat} {s : State} (hP : onCurve C P=true)
    (hi : BuildInv base P k 1 s) :
    WP isa (.seq (Impl.P256.EcdhTable.program true)
      (.block (copy 4 K.D.x K.S.t3++copy 4 K.D.y K.S.t2++
        ([.movz .x .x19 2 0] : List Instr)++Impl.P256.EcdhJac.storeEntry))) s fun t =>
      Frame base buildWork s t ∧ CoZInv base P k 2 t := by
  refine WP.seq (WP.mono (EcdhTable.dblu_ok hC ha hO hP hi.fixed) fun a ⟨ka,fa,pa,da,xa,ya⟩ => ?_)
  have ta := table_keep hi.table (by decide) ka
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.mono (copyD_ok fa pa da xa ya) fun b ⟨kb,pb,lb,db⟩ => ?_
  have fb := fa.keep (frame_build kb)
  have tb := table_keep ta (by decide) kb
  rw [WP.block_append_iff]
  refine WP.mono (movCounter_ok b 2) fun d ⟨cd,kd⟩ => ?_
  have fd := fb.keep (frame_build ((AllocatedFrame.of_keeps kd).widenRegs (by decide)))
  have td : TblOk base P 1 d := by
    intro m hm hm1
    apply (tb m hm hm1).congr
    intro i hi
    rw [kd.mem]
  have pd := selected_keeps pb kd
  have ld : ∀x∈[K.D.x,K.D.y],wordsVal d.mem base x 4<C.p := by simpa only [kd.mem] using lb
  have dd : InvJ C (tmv C 4 base d K.D.x) (tmv C 4 base d K.D.y) (tmv C 4 base d K.E.z) P := by
    simpa only [tmv,kd.mem] using db
  refine WP.mono (storeCoZ_ok (m:=2) (by decide) (by decide) fd td pd ld dd cd) fun t ⟨kt,it⟩ =>
    ⟨(frame_build (ka.trans kb)).trans (((AllocatedFrame.of_keeps kd).widenRegs (by decide)).trans kt),it⟩

end VG.Proof.P256.EcdhJac

end

end

/-! ## `Counter` -/

@[expose] public section

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x)

/-- The high counter counts doublings, independently of the low window index. -/
theorem doubleCounter_ok (s : State) {q j : Nat} (hq : 1≤q) (hq5 : q≤5) (hj : j<52)
    (h19 : s.gpr .x19=BitVec.ofNat 64 (2048*q+j)) :
    WP isa (.block [.subImm .x .x19 .x19 2048,.lsr .x .x4 .x19 11]) s fun t =>
      t.gpr .x19=BitVec.ofNat 64 (2048*(q-1)+j) ∧ t.gpr .x4=BitVec.ofNat 64 (q-1) ∧
      Keeps [.x4,.x19] s t := by
  have he : BitVec.ofNat 64 (2048*q+j)-2048=BitVec.ofNat 64 (2048*(q-1)+j) := by
    have hn : 2048*q+j=2048*(q-1)+j+2048 := by omega_arith
    change BitVec.ofNat 64 (2048*q+j)-BitVec.ofNat 64 2048=_
    rw [hn,←BitVec.ofNat_add_ofNat]
    exact BitVec.add_sub_cancel _ _
  have hs : (BitVec.ofNat 64 (2048*(q-1)+j) >>> 11)=BitVec.ofNat 64 (q-1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    omega_arith
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,read_x,Size.bits,
    show 2048<4096 by decide,show 11<64 by decide,ite_true,RegUpd.gpr_write,BitVec.setWidth_eq,
    reduceCtorEq,ite_false,h19,Option.some.injEq,exists_eq_left']
  refine ⟨he,?_,fun r hr => ?_,rfl,rfl,rfl,rfl⟩
  · exact (congrArg (fun x : BitVec 64 => x >>> 11) he).trans hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [RegUpd.gpr_write,hr.1,hr.2,ite_false]

theorem doubleCounter_start (s : State) {j : Nat} (h19 : s.gpr .x19=BitVec.ofNat 64 j) :
    WP isa (.block [.movz .x .x4 8192 0,.add .x .x19 .x19 .x4]) s fun t =>
      t.gpr .x19=BitVec.ofNat 64 (2048*4+j) ∧ Keeps [.x4,.x19] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,read_x,Size.bits,
    show 16*0<64 by decide,ite_true,RegUpd.gpr_write,BitVec.setWidth_eq,
    reduceCtorEq,ite_false,h19,Option.some.injEq,exists_eq_left']
  refine ⟨?_,fun r hr => ?_,rfl,rfl,rfl,rfl⟩
  · change BitVec.ofNat 64 j+BitVec.ofNat 64 8192=BitVec.ofNat 64 (2048*4+j)
    rw [BitVec.ofNat_add_ofNat,Nat.add_comm]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [RegUpd.gpr_write,hr.1,hr.2,ite_false]

theorem countRegLoop_ok (r : Reg) {body : Prog isa} {Inv : Nat → State → Prop} {Q : State → Prop} {n : Nat}
    (hn64 : n < 2 ^ 64)
    (hstep : ∀ j s, 1 ≤ j → j ≤ n → Inv j s →
      WP isa body s fun s' => Inv (j - 1) s' ∧ s'.gpr r = BitVec.ofNat 64 (j - 1))
    (hQ : ∀ s, Inv 0 s → Q s) (hn : 1 ≤ n) {s : State} (hs : Inv n s) :
    WP isa (.loop body (.nonzero .x r)) s Q := by
  refine WP.loop (M := isa) (fun j s => 1 ≤ j ∧ j ≤ n ∧ Inv j s) (fun j s ⟨h1, h2, hi⟩ => ?_) n s
    ⟨hn, Nat.le_refl _, hs⟩
  refine WP.mono (hstep j s h1 h2 hi) fun s' ⟨hi', hz⟩ => ?_
  have hx : (s'.read .x r != 0) = decide (j - 1 ≠ 0) := by
    rw [read_x, hz]
    by_cases hj : j - 1 = 0
    · rw [hj]; rfl
    · rw [decide_eq_true hj, bne_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)] at this
      exact hj this
  by_cases hj : j - 1 = 0
  · refine Or.inl ⟨?_, hQ s' (by rw [hj] at hi'; exact hi')⟩
    show some (s'.read .x r != 0) = some false
    rw [hx, hj]; rfl
  · refine Or.inr ⟨?_, j - 1, by omega_arith, by omega_arith, by omega_arith, hi'⟩
    show some (s'.read .x r != 0) = some true
    rw [hx, decide_eq_true hj]

theorem RState.of_keeps {base : Addr} {P Q : Spec.Weierstrass.Point C} {k : Nat} {s t : State}
    {rs : List Reg} (h : RState base P Q k s) (hk : Keeps rs s t) (h0 : Reg.x0∉rs) :
    RState base P Q k t := by
  have hm : t.mem=s.mem := hk.mem
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · exact ⟨h.fixed.field.scr.of_keeps hk h0,hm ▸ h.fixed.field.mod,h.fixed.field.sl,
        by simpa only [hm] using h.fixed.field.lt,fun _ _ => rfl⟩
    · simpa only [hm] using h.fixed.zero
    · simpa only [tmv,hm] using h.fixed.peer
    · simpa only [tmv,hm] using h.fixed.one
    · simpa only [hm] using h.fixed.bits
  · intro a ha hb
    apply (h.table a ha hb).congr
    intro i hi
    rw [hm]
  · exact ⟨h.field.scr.of_keeps hk h0,hm ▸ h.field.mod,h.field.sl,
      by simpa only [hm] using h.field.lt,fun _ _ => rfl⟩
  · simpa only [tmv,hm] using h.point

end VG.Proof.P256.EcdhJac

end

/-! ## `BuildStep` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps read_x)

theorem CoZInv.keeps {base : Addr} {P : Point C} {k m : Nat} {s t : State}
    {rs : List Reg} (hi : CoZInv base P k m s) (hk : Keeps rs s t)
    (hr : rs⊆regs) (hc : t.gpr .x19=BitVec.ofNat 64 m) : CoZInv base P k m t := by
  refine ⟨⟨hi.inv.fixed.keep (frame_build ((AllocatedFrame.of_keeps hk).widenRegs hr)),?_,
    selected_keeps hi.inv.selected hk,hc⟩,?_,?_⟩
  · intro a ha ham; apply (hi.inv.table a ha ham).congr; intro i hi; rw [hk.mem]
  · simpa only [hk.mem] using hi.lt
  · simpa only [tmv,hk.mem] using hi.d

theorem buildIncrement_ok (s : State) {m : Nat} (hc : s.gpr .x19=BitVec.ofNat 64 m) :
    WP isa (.block [.addImm .x .x19 .x19 1]) s fun t =>
      t.gpr .x19=BitVec.ofNat 64 (m+1) ∧ Keeps [.x19] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,read_x,Size.bits,
    show 1<4096 by decide,ite_true,RegUpd.gpr_write,BitVec.setWidth_eq,
    hc,Option.some.injEq,exists_eq_left']
  refine ⟨?_,fun r hr => ?_,rfl,rfl,rfl,rfl⟩
  · exact BitVec.ofNat_add_ofNat _ _
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write,hr,ite_false]

theorem buildTest_ok (s : State) :
    WP isa (.block [.subImm .x .x4 .x19 16]) s fun t =>
      t.gpr .x4=s.gpr .x19-16 ∧ Keeps [.x4] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,read_x,Size.bits,
    show 16<4096 by decide,ite_true,RegUpd.gpr_write,BitVec.setWidth_eq,
    Option.some.injEq,exists_eq_left']
  refine ⟨rfl,fun r hr => ?_,rfl,rfl,rfl,rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write,hr,ite_false]

theorem buildStep_ok (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {base : Addr} {P : Point C} {k m : Nat} {s : State} (hP : onCurve C P=true)
    (hm2 : 2≤m) (hm15 : m≤15) (hi : CoZInv base P k m s) :
    WP isa Impl.P256.EcdhJac.buildStep s fun t =>
      Frame base buildWork s t ∧ CoZInv base P k (m+1) t ∧
      t.gpr .x4=BitVec.ofNat 64 (m+1)-16 := by
  unfold Impl.P256.EcdhJac.buildStep
  refine WP.seq (WP.mono (buildIncrement_ok s hi.inv.counter) fun a ⟨ca,ka⟩ => ?_)
  have fa := hi.inv.fixed.keep (frame_build ((AllocatedFrame.of_keeps ka).widenRegs (by decide)))
  have pa := selected_keeps hi.inv.selected ka
  have la : ∀x∈[K.D.x,K.D.y],wordsVal a.mem base x 4<C.p := by simpa only [ka.mem] using hi.lt
  have da : InvJ C (tmv C 4 base a K.D.x) (tmv C 4 base a K.D.y) (tmv C 4 base a K.E.z) P := by
    simpa only [tmv,ka.mem] using hi.d
  refine WP.seq (WP.mono (EcdhTable.zaddu_ok hC ha hO hP hm2 hm15 fa pa la da) fun b ⟨kb,fb,pb,lb,db,cb⟩ => ?_)
  have ta : TblOk base P m a := by
    intro j hj hjm; apply (hi.inv.table j hj hjm).congr; intro i hi; rw [ka.mem]
  have tb := table_keep ta (by omega_arith) kb
  rw [WP.block_append_iff]
  refine WP.mono (storeCoZ_ok (m:=m+1) (by omega_arith) (by omega_arith) fb (by simpa using tb) pb lb db (cb.trans ca)) fun d ⟨kd,id⟩ => ?_
  refine WP.mono (buildTest_ok d) fun t ⟨ct,kt⟩ => ?_
  refine ⟨(frame_build ((AllocatedFrame.of_keeps ka).widenRegs (by decide))).trans
    ((frame_build kb).trans (kd.trans ((AllocatedFrame.of_keeps kt).widenRegs (by decide)))),
    id.keeps kt (by decide) ?_,ct.trans ?_⟩
  · rw [kt.gpr .x19 (by decide),id.inv.counter]
  · rw [id.inv.counter]
end VG.Proof.P256.EcdhJac

end

/-! ## `Build` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (read_x)

theorem buildLoop_ok (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {base : Addr} {P : Point C} {k : Nat} {s : State} (hP : onCurve C P=true)
    (hi : CoZInv base P k 2 s) :
    WP isa (.loop Impl.P256.EcdhJac.buildStep (.nonzero .x .x4)) s fun t =>
      Frame base buildWork s t ∧ CoZInv base P k 16 t := by
  refine WP.loop (M:=isa)
    (fun j t => 1≤j ∧ j≤14 ∧ Frame base buildWork s t ∧ CoZInv base P k (16-j) t)
    (fun j a ⟨hj,hj14,hf,hi⟩ => ?_) 14 s ⟨by decide,by decide,AllocatedFrame.refl _ _ _ _,hi⟩
  refine WP.mono (buildStep_ok hC ha hO hP (by omega_arith) (by omega_arith) hi) fun t ⟨kt,it,ct⟩ => ?_
  have hn : 16-j+1=16-(j-1) := by omega_arith
  rw [hn] at it ct
  have hz : (t.read .x .x4 != 0)=decide (j-1≠0) := by
    rw [read_x,ct]
    by_cases h : j-1=0
    · rw [h]; rfl
    · rw [decide_eq_true h,bne_iff_ne,ne_eq]
      intro he
      have hh : BitVec.ofNat 64 (16-(j-1)) = (16 : BitVec 64) := by bv_omega_arith
      have he' := congrArg BitVec.toNat hh
      simp only [BitVec.toNat_ofNat,show (16 : BitVec 64).toNat=16 from rfl,
        Nat.mod_eq_of_lt (show 16-(j-1)<2^64 by omega_arith)] at he'
      omega_arith
  by_cases h : j-1=0
  · refine Or.inl ⟨?_,hf.trans kt,?_⟩
    · show some (t.read .x .x4 != 0)=some false
      rw [hz,h]; rfl
    · simpa only [h,Nat.sub_zero] using it
  · refine Or.inr ⟨?_,j-1,by omega_arith,by omega_arith,by omega_arith,hf.trans kt,it⟩
    show some (t.read .x .x4 != 0)=some true
    rw [hz,decide_eq_true h]

/-- The fixed sixteen-entry co-Z table supports every scalar, including invalid inputs. -/
theorem build_ok (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C)
    {base : Addr} {P : Point C} {k : Nat} {s : State} (hP : onCurve C P=true)
    (hf : Fixed base P k s) :
    WP isa Impl.P256.EcdhJac.build s fun t =>
      Frame base buildWork s t ∧ Fixed base P k t ∧ TblOk base P 16 t := by
  unfold Impl.P256.EcdhJac.build
  refine WP.seq (WP.mono (buildStart_ok hf) fun a ⟨ka,ia⟩ => ?_)
  obtain ⟨tr,b,he,kb,ib⟩ := buildDblu_ok hC ha hO hP ia
  cases he with
  | seq h1 h2 =>
    obtain ⟨tr,t,ht,kt,it⟩ := buildLoop_ok hC ha hO hP ib
    exact ⟨_,t,.seq h1 (.seq h2 ht),ka.trans (kb.trans kt),it.inv.fixed,it.inv.table⟩
end VG.Proof.P256.EcdhJac

end

/-! ## `Masks` -/

section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps)
open Spec.Weierstrass

def digitMagnitude (k j : Nat) := magH 16 (Window5.nib (k+offset) j)
def maskCode : List Instr := nzMask 4 K.R.z++selPt 4 K.D K.E K.D++tc.digit++
  [zero7,.movz .x .x5 1 0,.subs .x .x16 .x2 .x5,.sbc .x .x3 .x7 .x7]++selPt 4 K.R K.D K.R

private theorem infinityMask_ok {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block (nzMask 4 K.R.z++selPt 4 K.D K.E K.D)) s fun b =>
      AllocatedFrame allocatedRegs base work s b ∧
      (∀ i<3,wordsVal b.mem base (512+32*i) 4=wordsVal s.mem base (512+32*i) 4) ∧
      (∀ i<3,wordsVal b.mem base (608+32*i) 4=
        if wordsVal s.mem base 576 4=0 then wordsVal s.mem base (704+32*i) 4
        else wordsVal s.mem base (608+32*i) 4) := by
  rw [WP.block_append_iff]
  refine WP.mono (nzMask_ok hs (by decide) (by decide : 576+8*4≤8192) (by decide))
    fun a ⟨a3,ka⟩ => ?_
  change a.gpr .x3=mask (wordsVal s.mem base 576 4≠0) at a3
  refine WP.mono (selPtKeep_ok (hs.of_keeps ka (by decide))
    (decide (wordsVal s.mem base 576 4≠0)) (by simpa only [mask,decide_eq_true_eq] using a3)
    (n:=4) (o:=K.D) (a:=K.E) (by decide) (by decide) (by decide)) fun b ⟨bx,by',bz,kb,ub⟩ => ?_
  have ud : Unch base [(608,32),(640,32),(672,32)] a.mem b.mem := fun x hx =>
    ub x (hx (608,32) (by decide)) (hx (640,32) (by decide)) (hx (672,32) (by decide))
  have fb : AllocatedFrame allocatedRegs base work s b := ⟨
    (Keeps.regs ka).mono (by decide) |>.trans (kb.mono (by decide)),by
      simpa only [ka.mem] using ud.cover (by decide : ∀ w∈[(608,32),(640,32),(672,32)],
        ∃ r∈work,r.1≤w.1 ∧ w.1+w.2≤r.1+r.2)⟩
  have sameR : ∀ i<3,wordsVal b.mem base (512+32*i) 4=wordsVal s.mem base (512+32*i) 4 := by
    intro i hi
    rw [ud.wordsVal (by
      have hh : ∀ i<3,∀ w∈[(608,32),(640,32),(672,32)],512+32*i+32≤w.1 ∨ w.1+w.2≤512+32*i := by decide
      exact hh i hi) (by omega_arith),ka.mem]
  have sameD : ∀ i<3,wordsVal b.mem base (608+32*i) 4=
      if wordsVal s.mem base 576 4=0 then wordsVal s.mem base (704+32*i) 4
      else wordsVal s.mem base (608+32*i) 4 := by
    simp only [ka.mem,decide_eq_true_eq] at bx by' bz
    intro i hi
    rcases (by omega_arith : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    all_goals simp only [Nat.mul_zero,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd]
    · change wordsVal b.mem base 608 4=(if _ then wordsVal s.mem base 608 4 else wordsVal s.mem base 704 4) at bx
      simpa only [ne_eq,ite_not] using bx
    · change wordsVal b.mem base 640 4=(if _ then wordsVal s.mem base 640 4 else wordsVal s.mem base 736 4) at by'
      simpa only [ne_eq,ite_not] using by'
    · change wordsVal b.mem base 672 4=(if _ then wordsVal s.mem base 672 4 else wordsVal s.mem base 768 4) at bz
      simpa only [ne_eq,ite_not] using bz
  exact ⟨fb,sameR,sameD⟩

def digitMaskCode : List Instr := tc.digit++
  [zero7,.movz .x .x5 1 0,.subs .x .x16 .x2 .x5,.sbc .x .x3 .x7 .x7]++selPt 4 K.R K.D K.R

private theorem magnitude_zero (a : Nat) (ha : a≤16) :
    BitVec.ofNat 64 a=0 ↔ a=0 := by
  constructor
  · intro h
    have hh := congrArg BitVec.toNat h
    change a%2^64=0 at hh
    omega_arith
  · intro h; rw [h]; rfl

private theorem zeroSelect_ok {base : Addr} {c : State} {a : Nat}
    (hs : Scr c base 8192) (ha : a≤16) (h2 : c.gpr .x2=BitVec.ofNat 64 a) :
    WP isa (.block (([zero7,.movz .x .x5 1 0,.subs .x .x16 .x2 .x5,.sbc .x .x3 .x7 .x7] : List Instr)++selPt 4 K.R K.D K.R)) c
      fun t => AllocatedFrame allocatedRegs base work c t ∧
        ∀ i<3,wordsVal t.mem base (512+32*i) 4=
          if a=0 then wordsVal c.mem base (512+32*i) 4 else wordsVal c.mem base (608+32*i) 4 := by
  rw [WP.block_append_iff]
  have ce : c.gpr .x2=0 ↔ a=0 := h2 ▸ magnitude_zero a ha
  refine WP.mono (booth_eqMask_ok c) fun d ⟨d3,kd⟩ => ?_
  refine WP.mono (selPtKeep_ok (hs.of_keeps kd (by decide))
    (decide (a=0)) (by simpa only [mask,decide_eq_true_eq,ce] using d3)
    (n:=4) (o:=K.R) (a:=K.D) (by decide) (by decide) (by decide)) fun t ⟨tx,ty,tz,kt,ut⟩ => ?_
  have ur : Unch base [(512,32),(544,32),(576,32)] d.mem t.mem := fun x hx =>
    ut x (hx (512,32) (by decide)) (hx (544,32) (by decide)) (hx (576,32) (by decide))
  have fd : AllocatedFrame allocatedRegs base work c d := (AllocatedFrame.of_keeps kd).widenRegs (by decide)
  have ft : AllocatedFrame allocatedRegs base work d t := ⟨kt.mono (by decide),ur.cover (by decide)⟩
  refine ⟨fd.trans ft,?_⟩
  simp only [kd.mem,decide_eq_true_eq] at tx ty tz
  intro i hi
  have e : wordsVal t.mem base (512+32*i) 4=
      if a=0 then wordsVal c.mem base (512+32*i) 4 else wordsVal c.mem base (608+32*i) 4 := by
    rcases (by omega_arith : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact tx
    · exact ty
    · exact tz
  exact e

private theorem digitMask_ok {base : Addr} {P : Point C} {k j : Nat} {b : State}
    (fxb : Fixed base P k b) (hj : j<52) (h19 : b.gpr .x19=BitVec.ofNat 64 j) :
    WP isa (.block digitMaskCode) b fun t => AllocatedFrame allocatedRegs base work b t ∧
      ∀ i<3,wordsVal t.mem base (512+32*i) 4=
        if digitMagnitude k j=0 then wordsVal b.mem base (512+32*i) 4
        else wordsVal b.mem base (608+32*i) 4 := by
  rw [digitMaskCode,List.append_assoc,WP.block_append_iff]
  refine WP.mono (digitW_ok tc fxb.field.scr (k:=k+offset) (j:=j) (N:=260)
    (by decide) (by decide) (by change 5*j+5≤260; omega_arith) (by decide) (by decide) h19 fxb.bits)
    fun c ⟨c2,kc⟩ => ?_
  have c2' : c.gpr .x2=BitVec.ofNat 64 (digitMagnitude k j) := by
    change c.gpr .x2=BitVec.ofNat 64 (magH 16 (combWin 5 (k+offset) j)) at c2
    simpa only [Window5.combWin_five,digitMagnitude] using c2
  refine WP.mono (zeroSelect_ok (fxb.field.scr.of_keeps kc (by decide))
    (magH_le (Window5.nib_lt (k+offset) j)) c2') fun t ⟨ft,hv⟩ => ?_
  refine ⟨((AllocatedFrame.of_keeps kc).widenRegs (by decide)).trans ft,?_⟩
  intro i hi
  have hh := hv i hi
  rw [kc.mem] at hh
  exact hh

theorem masks_ok {base : Addr} {P : Point C} {k j : Nat} {s : State}
    (hf : Fixed base P k s) (hj : j<52) (h19 : s.gpr .x19=BitVec.ofNat 64 j) :
    WP isa (.block maskCode) s fun t => AllocatedFrame allocatedRegs base work s t ∧
      ∀ i<3,wordsVal t.mem base (512+32*i) 4=
        if digitMagnitude k j=0 then wordsVal s.mem base (512+32*i) 4
        else if wordsVal s.mem base 576 4=0 then wordsVal s.mem base (704+32*i) 4
        else wordsVal s.mem base (608+32*i) 4 := by
  rw [show maskCode=(nzMask 4 K.R.z++selPt 4 K.D K.E K.D)++digitMaskCode by
    simp only [maskCode,digitMaskCode,List.append_assoc],WP.block_append_iff]
  refine WP.mono (infinityMask_ok hf.field.scr) fun b ⟨fb,sameR,sameD⟩ => ?_
  refine WP.mono (digitMask_ok (hf.keep (frame_build (fb.widenRegs allocated_regs))) hj
    ((fb.regs.gpr _ allocatedRegs_x19).trans h19)) fun t ⟨ft,hv⟩ => ?_
  refine ⟨fb.trans ft,?_⟩
  intro i hi
  rw [hv i hi,sameR i hi,sameD i hi]

end VG.Proof.P256.EcdhJac

end
