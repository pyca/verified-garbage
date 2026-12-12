module

public import VerifiedGarbage.Impl.P256.VerifySparse
public import VerifiedGarbage.Proof.P256.EcdhJac.Dblu
public import VerifiedGarbage.Proof.P256.EcdhJac.DbluCertificate
public import VerifiedGarbage.Proof.P256.EcdhJac.State
public import VerifiedGarbage.Proof.P256.EcdhTable.Dblu
public import VerifiedGarbage.Proof.P256.EcdhTable.Zaddu
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedCall
import VerifiedGarbage.Proof.P256.EcdhJac.Frame
import VerifiedGarbage.Proof.P256.EcdhJac.ZadduCertificate
import VerifiedGarbage.Proof.P256.VerifySparse.Fprog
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
