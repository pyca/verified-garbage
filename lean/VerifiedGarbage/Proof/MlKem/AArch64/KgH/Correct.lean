module

public import VerifiedGarbage.Proof.MlKem.AArch64.KgA
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
public import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Pair
public import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Odd
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Correct
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Permute
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.KeyGenPrefix
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Interface
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TransformTables
public import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Layout
public import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cbd16Call
public import VerifiedGarbage.Impl.MlKem.AArch64.NoiseWith
public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16.ReadonlyCalls
public import VerifiedGarbage.Proof.MlKem.AArch64.KeccakCall
public import VerifiedGarbage.Proof.MlKem.Mem16
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Output
import VerifiedGarbage.Proof.MlKem.CoeffW
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Pair

/-! ### `MlKem.AArch64.KgH.NoiseK`, which only this module used -/

section

/-! ### `MlKem.AArch64.Noise.Writes`, which only this module used -/

section

/-! # Exact paired-noise footprints and separated retained outputs -/
@[expose] public section
namespace VG.Proof.MlKem.AArch64.Noise
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon

def writes (L : KemLay) (kg : Bool) (B : Addr) (n : Nat) (sp : Addr) : List Region :=
 pairWrites (B+BitVec.ofNat 64 (scratchOff kg))
   (B+BitVec.ofNat 64 (outOff L kg n)) (B+BitVec.ofNat 64 (outOff L kg (n+1)))
   (B+BitVec.ofNat 64 (nttOff kg)) sp

theorem writes_apart {L : KemLay} (wf : L.Wf) (room : Room L) (kg : Bool) (B : Addr)
    {n off len : Nat} (hn : n+1<2*L.k) (hfit : off+len≤L.scl)
    (hss : off+len≤scratchOff kg ∨ scratchOff kg+2048≤off)
    (hns : off+len≤nttOff kg ∨ nttOff kg+544≤off)
    (hf : off+len≤outOff L kg n ∨ outOff L kg n+544≤off)
    (hg : off+len≤outOff L kg (n+1) ∨ outOff L kg (n+1)+544≤off) {sp : Addr}
    (hk : (Region.mk (B+BitVec.ofNat 64 off) len).Disjoint ⟨sp - 48, 48⟩) :
    ∀r∈writes L kg B n sp, (Region.mk (B+BitVec.ofNat 64 off) len).Disjoint r := by
  obtain lim := layout_limits wf kg
  obtain f0 := outOff_fits wf room kg (by omega_using [hn] : n<2*L.k)
  obtain f1 := outOff_fits wf room kg hn
  have sep {o k : Nat} (h : off+len≤o ∨ o+k≤off) (fit : o+k≤L.scl) :=
    Offset.disjoint B h (by omega_using [hfit, lim] : off+len≤2^64) (by omega_using [lim, fit] : o+k≤2^64)
  intro r hr
  simp only [writes,pairWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (Region.mk (B+BitVec.ofNat 64 off) len).Disjoint
      ⟨B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 1800,48⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact sep (by omega_using [hss]) (by omega_using [lim])
  · exact sep (by omega_using [hss]) (by omega_using [lim])
  · change (Region.mk (B+BitVec.ofNat 64 off) len).Disjoint
      ⟨B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 400,128⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact sep (by omega_using [hss]) (by omega_using [lim])
  · change (Region.mk (B+BitVec.ofNat 64 off) len).Disjoint
      ⟨B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 528,128⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact sep (by omega_using [hss]) (by omega_using [lim])
  · change (Region.mk (B+BitVec.ofNat 64 off) len).Disjoint
      ⟨B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 1536,136⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact sep (by omega_using [hss]) (by omega_using [lim])
  · exact sep hf f0
  · exact sep hg f1
  · exact sep hns lim.2.2.1
  · exact hk

theorem writes_old_far {L : KemLay} (wf : L.Wf) (room : Room L) (kg : Bool) (B : Addr)
    {n j : Nat} (hn : n+1<2*L.k) (hj : j<n) {sp : Addr}
    (hk : (slotRegion (B+BitVec.ofNat 64 (outOff L kg j))).Disjoint ⟨sp - 48, 48⟩) :
    ∀r∈writes L kg B n sp, (slotRegion (B+BitVec.ofNat 64 (outOff L kg j))).Disjoint r := by
  obtain lim := layout_limits wf kg
  obtain lo := outOff_low wf room kg j
  change nttOff kg+544≤_ at lo
  obtain f := outOff_fits wf room kg (by omega_using [hn, hj] : j<2*L.k)
  exact writes_apart wf room kg B hn f (Or.inr (by omega_using [lim, lo])) (Or.inr lo)
    (Or.inl (outOff_order wf room kg hj)) (Or.inl (outOff_order wf room kg (by omega_using [hj]))) hk

end VG.Proof.MlKem.AArch64.Noise

end

end

/-! ### `MlKem.AArch64.Noise.ReadonlyLayoutPair`, which only this module used -/

section

/-! ### `MlKem.AArch64.Noise.ReadonlyPairTail`, which only this module used -/

section

/-! ### `MlKem.AArch64.Noise.OutWith`, which only this module used -/

section

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Noise
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- A noise output: `f` as the transform leaves it, or as it is sampled. -/
def SampledIs : Bool → Mem → Addr → Poly → Prop
  | true => PolyIsNtt
  | false => PolyIsW (cw true)

theorem SampledIs.frame {tr : Bool} {rs : List Region} {m m' : Mem} {p : Addr} {f : Poly} (h : SampledIs tr m p f)
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, (slotRegion p).Disjoint r) : SampledIs tr m' p f := by
  cases tr
  · exact polyIsW_frame_poly hf hd h
  · exact polyIsS_frame_poly hf hd h

def outCodeWith (nttAt : Nat→Nat→Prog isa) (off ns buf : Nat) (tr : Bool) :
    Prog isa :=
 seqs [.block (([.addImm .x .x0 .x19 buf] : List Instr)++ptrTo .x1 .x27 off),
   Impl.MlKem.AArch64.Noise.cbdCall,if tr then nttAt off ns else .block []]

theorem out_okWith {s : State} {off ns buf : Nat} {b f w : Addr} (transform : Bool)
 (nttAt : Nat→Nat→Prog isa) (hoff : off<65536) (hbuf : buf<4096)
 (hb : s.gpr .x19+BitVec.ofNat 64 buf=b) (hf : s.gpr .x27+BitVec.ofNat 64 off=f)
 (hbf : (Region.mk b 128).Disjoint ⟨f,544⟩)
 (hc : Covers [⟨b,128⟩,⟨f,544⟩] (s.rd++s.wr))
 (hcw : Covers [⟨f,544⟩,⟨w,544⟩] s.wr)
 (hn : ∀v, Kept [⟨f,544⟩,⟨w,544⟩] s v → v.syms=s.syms →
   PolyIsW (cw true) v.mem f (samplePolyCBD 2 (bytesAt s.mem b 128)) →
   WP isa (nttAt off ns) v fun t=> Kept [⟨f,544⟩,⟨w,544⟩] v t ∧
     PolyIsNtt t.mem f (ntt (samplePolyCBD 2 (bytesAt s.mem b 128)))) :
 WP isa (outCodeWith nttAt off ns buf transform) s fun t=>
   Kept [⟨f,544⟩,⟨w,544⟩] s t ∧
   SampledIs transform t.mem f (if transform then ntt (samplePolyCBD 2 (bytesAt s.mem b 128))
     else samplePolyCBD 2 (bytesAt s.mem b 128)) := by
 obtain sample : WP isa (.seq (.block (([.addImm .x .x0 .x19 buf] : List Instr)++ptrTo .x1 .x27 off))
     (Impl.MlKem.AArch64.Noise.cbdCall)) s fun v=>Kept [⟨f,544⟩,⟨w,544⟩] s v ∧
       PolyIsW (cw true) v.mem f (samplePolyCBD 2 (bytesAt s.mem b 128)) := by
  refine WP.seq (wp_addImm hbuf fun a ha ea=>wp_ptrTo' (by decide) hoff fun u hu eu=>?_)
  obtain ou : Only [.x0,.x1] s u := (ha.trans hu).mono (by simp)
  obtain ku : Kept [⟨f,544⟩,⟨w,544⟩] s u := Kept.of_keep ou.keep ou.mem (by decide)
  exact cbdW_call (by rw [hu.get .x0 (by decide),ea]; exact hb)
    (by rw [eu,ha.get .x27 (by decide)]; exact hf) hbf
    (by rw [ou.rd,ou.wr]; exact hc)
    (by rw [ou.wr]; intro a n ⟨r,hr,ha⟩; exact hcw a n ⟨r,by simp at hr; simp [hr],ha⟩)
    (fun v kv pv=>⟨ku.trans (kv.mono (by simp)),by simpa only [ou.mem] using pv⟩)
 apply WP.assoc
 refine WP.seq (WP.mono_syms sample fun v ⟨kv,pv⟩ sv=>?_)
 cases transform
 · exact wp_nil ⟨kv,pv⟩
 · exact WP.mono (hn v kv sv pv) fun t ⟨kt,pt⟩=>⟨kv.trans kt,pt⟩
end VG.Proof.MlKem.AArch64.Noise

end

end

/-! # Paired PRF call, both polynomial outputs and register restoration -/

-- Formerly `VerifiedGarbage/Proof/MlKem/AArch64/Noise/ReadonlyOut.lean`, which only this module imported.
section

section
namespace VG.Proof.MlKem.AArch64.Noise
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- One noise output with 16-bit coefficients, transformed (`nttAtWithW`) if `transform`. -/
theorem readonly_out_okW {s : State} {off ns buf : Nat} {b f w : Addr} (transform : Bool)
 (hoff : off<65536) (hbuf : buf<4096)
 (hb : s.gpr .x19+BitVec.ofNat 64 buf=b) (hf : s.gpr .x27+BitVec.ofNat 64 off=f)
 (hbf : (Region.mk b 128).Disjoint ⟨f,544⟩)
 (hc : Covers [⟨b,128⟩,⟨f,544⟩] (s.rd++s.wr))
 (hcw : Covers [⟨f,544⟩,⟨w,544⟩] s.wr)
 (ht : Ntt16.FwdReady s f w) :
 WP isa (outCodeWith Ntt16.Readonly.nttAtWithW off ns buf transform) s fun t=>
   Kept [⟨f,544⟩,⟨w,544⟩] s t ∧
   SampledIs transform t.mem f (if transform then ntt (samplePolyCBD 2 (bytesAt s.mem b 128))
     else samplePolyCBD 2 (bytesAt s.mem b 128)) := by
 refine out_okWith transform _ hoff hbuf hb hf hbf hc hcw fun v kv sv pv=>?_
 obtain table := ht.frame sv kv.rd kv.wr kv.frame (by
   intro r hr
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl|rfl
   · exact ht.output
   · exact ht.scratch)
 obtain sub : ∀ x ∈ [Region.mk f 512], ∃ r ∈ [Region.mk f 544, ⟨w,544⟩], Region.Sub x r := by
   intro x hx
   rw [List.mem_singleton.1 hx]
   exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by decide : 512 ≤ 544)⟩
 refine WP.mono (Ntt16.nttAtWithW_ok hoff
   (by rw [kv.cs .x27 (by decide) (by decide)]; exact hf)
   pv (by
     rw [kv.wr]
     exact covers_prefix (by decide : 512 ≤ 544) (Covers.head hcw))
   table) fun t ⟨kt,pt⟩ => ⟨Kept.sub kt sub, pt⟩
end VG.Proof.MlKem.AArch64.Noise
end

end

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Noise
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

theorem readonly_pair_tail_ok {initial s : State} {p a f g w : Addr} {off0 off1 ns n : Nat}
    (tr0 tr1 : Bool) (hn : n+1<256) (h0 : off0<65536) (h1 : off1<65536)
    (hk : Partial (pairWrites p f g w initial.sp) initial s) (sv : Saved p initial s.mem)
    (hp : s.gpr .x19=p) (ha : s.gpr .x20=p+400) (hb : s.gpr .x21=p+528)
    (hf : s.gpr .x27+BitVec.ofNat 64 off0=f)
    (hg : s.gpr .x27+BitVec.ofNat 64 off1=g)
    (hs : TailSetup s p f g w)
    (hpair : PairAt s.mem p (seedState initial.mem a n) (seedState initial.mem a (n+1)))
    (ht0 : Ntt16.FwdReady s f w)
    (ht1 : Ntt16.FwdReady s g w)
    (hfar : ∀r∈pairWrites p f g w initial.sp,(Ntt16.fwdRegion s).Disjoint r) :
    WP isa (seqs [Impl.MlKem.AArch64.Noise.squeezePair sha3,outCodeWith Ntt16.Readonly.nttAtWithW off0 ns 400 tr0,outCodeWith Ntt16.Readonly.nttAtWithW off1 ns 528 tr1,
      .block (Paired.saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i))]) s fun t =>
      Kept (pairWrites p f g w initial.sp) initial t ∧
      SampledIs tr0 t.mem f (sampled initial.mem a n tr0) ∧
      SampledIs tr1 t.mem g (sampled initial.mem a (n+1) tr1) := by
  simp only [seqs]
  refine WP.seq (WP.mono_syms (squeezePair_ok (sha3 := sha3) hp ha hb (by rw [hp])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hpair hs.pair hs.rateA hs.rateB
    (Offset.disjoint p (by decide) (by decide) (by decide))
    (Offset.base_disjoint p (by decide) (by decide))
    (Offset.base_disjoint p (by decide) (by decide))
    (Offset.base_disjoint p (by decide) (by decide)) hs.call hs.sp48 hs.stkP hs.stkC)
    fun u ⟨ku,_,ra,rb,fu,vu⟩ su => ?_)
  obtain svu : Saved p initial u.mem := sv.frame fu (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact Offset.disjoint_base p (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact Offset.disjoint p (by decide) (by decide) (by decide)
    · exact hs.stkS)
  rw [hk.sp] at fu
  have pu : Partial (pairWrites p f g w initial.sp) initial u := hk.trans
    ⟨fun r hr hn => ku.gpr r (by revert r hr hn; decide),ku.rd,ku.wr,ku.sp,vu,fu.mono (by simp [pairWrites])⟩
  obtain tab0 := ht0.frame su ku.rd ku.wr fu (by
    intro r hr; exact hfar r (by simp only [pairWrites,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢; grind))
  obtain tab1 := ht1.frame su ku.rd ku.wr fu (by
    intro r hr; exact hfar r (by simp only [pairWrites,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢; grind))
  obtain r0 := output_prf (by omega_using [hn] : n<256) ra
  obtain r1 := output_prf hn rb
  refine WP.seq (WP.mono_syms (readonly_out_okW tr0 h0 (by decide)
    (by rw [ku.gpr .x19 (by decide),hp]; rfl)
    (by rw [ku.gpr .x27 (by decide)]; exact hf)
    hs.bufA (by rw [ku.rd,ku.wr]; exact hs.cbdA)
    (by rw [ku.wr]; exact hs.nttA) tab0) fun v ⟨kv,pv⟩ vuSym => ?_)
  obtain pvv : SampledIs tr0 v.mem f (sampled initial.mem a n tr0) := by simpa only [r0,sampled] using pv
  obtain pkeep : Partial (pairWrites p f g w initial.sp) initial v := pu.trans ((Partial.of_kept kv).mono (by simp [pairWrites]))
  obtain svv : Saved p initial v.mem := svu.frame kv.frame (by
    intro r hr; apply hs.savedFar r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    rcases hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h))
  obtain r1v : bytesAt v.mem (p+528) 128 = prf 2 (bytesAt initial.mem a 32) (BitVec.ofNat 8 (n+1)) :=
    (Proof.MlKem.bytesAt_frame kv.frame hs.next (by decide)).trans r1
  obtain tab1v := tab1.frame vuSym kv.rd kv.wr kv.frame (by
    intro r hr
    rw [su]
    exact hfar r (by simp only [pairWrites,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢; grind))
  refine WP.seq (WP.mono (readonly_out_okW tr1 h1 (by decide)
    (by rw [kv.cs .x19 (by decide) (by decide),ku.gpr .x19 (by decide),hp]; rfl)
    (by rw [kv.cs .x27 (by decide) (by decide),ku.gpr .x27 (by decide)]; exact hg)
    hs.bufB (by rw [kv.rd,kv.wr,ku.rd,ku.wr]; exact hs.cbdB)
    (by rw [kv.wr,ku.wr]; exact hs.nttB) tab1v) fun z ⟨kz,pz⟩ => ?_)
  obtain pzz : SampledIs tr1 z.mem g (sampled initial.mem a (n+1) tr1) := by simpa only [r1v,sampled] using pz
  obtain pfz : SampledIs tr0 z.mem f (sampled initial.mem a n tr0) :=
    pvv.frame kz.frame (by simpa using And.intro hs.fg hs.fw)
  obtain pkeepz := pkeep.trans ((Partial.of_kept kz).mono (by simp [pairWrites]))
  obtain svz : Saved p initial z.mem := svv.frame kz.frame (by
    intro r hr; apply hs.savedFar r; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢; exact Or.inr hr)
  refine WP.mono (restores_ok (by
    rw [kz.cs .x19 (by decide) (by decide),kv.cs .x19 (by decide) (by decide),ku.gpr .x19 (by decide),hp]) svz
    (fun i hi => by rw [kz.rd,kz.wr,kv.rd,kv.wr,ku.rd,ku.wr]; exact hs.saved i hi)) fun t ⟨ot,rt⟩ => ?_
  exact ⟨pkeepz.restore ot rt,by rw [ot.mem]; exact pfz,by rw [ot.mem]; exact pzz⟩

end VG.Proof.MlKem.AArch64.Noise

end

end

/-! # Execute a pair using only the public scratch allocation -/

-- Formerly `VerifiedGarbage/Proof/MlKem/AArch64/Noise/ReadonlyPair.lean`, which only this module imported.
section

/-! # Complete paired-noise operation -/
section
namespace VG.Proof.MlKem.AArch64.Noise
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.MlKem (cw)

theorem readonly_noisePair_ok {s : State} {L : KemLay} (kg : Bool) {n : Nat} {p a f g w : Addr}
    (hn : n+1<256)
    (h0 : outOff L kg n <65536) (h1 : outOff L kg (n+1)<65536)
    (hp : s.gpr .x27+BitVec.ofNat 64 (if kg then KG.SS else KEM.SS)=p)
    (ha : s.gpr .x27+BitVec.ofNat 64 (if kg then KG.SG else KEM.RB)=a)
    (hf : s.gpr .x27+BitVec.ofNat 64 (outOff L kg n)=f)
    (hg : s.gpr .x27+BitVec.ofNat 64 (outOff L kg (n+1))=g)
    (hw : s.gpr .x27+BitVec.ofNat 64 (if kg then KG.NS else KEM.NS)=w)
    (hin : ∀j<4, InRegions (s.rd++s.wr) (a+BitVec.ofNat 64 (8*j)) 8)
    (hwr : ∀j<25, InRegions s.wr (wordAddr p j) 16)
    (hsv : ∀j<6, InRegions s.wr (p+BitVec.ofNat 64 (1800+8*j)) 8)
    (has : (Region.mk a 32).Disjoint (savedR p))
    (hap : (Region.mk a 32).Disjoint (pairR p))
    (hs : TailSetup s p f g w)
    (ht0 : Ntt16.FwdReady s f w)
    (ht1 : Ntt16.FwdReady s g w)
    (hfar : ∀r∈pairWrites p f g w s.sp,(Ntt16.fwdRegion s).Disjoint r) :
    WP isa (Impl.MlKem.AArch64.Noise.noisePairWith sha3 Ntt16.Readonly.nttAtWithW L kg n) s fun t =>
      Kept (pairWrites p f g w s.sp) s t ∧
      SampledIs (transformed L kg n) t.mem f (sampled s.mem a n (transformed L kg n)) ∧
      SampledIs (transformed L kg (n+1)) t.mem g (sampled s.mem a (n+1) (transformed L kg (n+1))) := by
  change WP isa (.seq (.block (Impl.MlKem.AArch64.Noise.noiseInit L kg n))
    (seqs [Impl.MlKem.AArch64.Noise.squeezePair sha3,
      outCodeWith Ntt16.Readonly.nttAtWithW (outOff L kg n) (if kg then KG.NS else KEM.NS) 400 (transformed L kg n),
      outCodeWith Ntt16.Readonly.nttAtWithW (outOff L kg (n+1)) (if kg then KG.NS else KEM.NS) 528 (transformed L kg (n+1)),
      .block (Paired.saved.zipIdx.reverse.map fun (r,i) => .ldr .x r .x19 (1800+8*i))])) s _
  refine WP.seq (WP.mono_syms (init_ok (by cases kg <;> decide) hn
    (by cases kg <;> decide) (by cases kg <;> decide) hp ha hin hwr hsv has hap
    (Offset.disjoint_base p (by decide) (by decide))) fun u ⟨ku,fu,sv,h19,h20,h21,pair⟩ us => ?_)
  obtain pu : Partial (pairWrites p f g w s.sp) s u :=
    ⟨fun r hr hn => ku.gpr r (by revert r hr hn; decide),ku.rd,ku.wr,ku.sp,ku.vcs,
      fu.mono (by simp [pairWrites])⟩
  obtain t0 := ht0.frame us ku.rd ku.wr fu (by
    intro r hr; exact hfar r (by simp only [pairWrites,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢; grind))
  obtain t1 := ht1.frame us ku.rd ku.wr fu (by
    intro r hr; exact hfar r (by simp only [pairWrites,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢; grind))
  exact readonly_pair_tail_ok (transformed L kg n) (transformed L kg (n+1)) hn h0 h1
    pu sv h19 h20 h21
    (by rw [ku.gpr .x27 (by decide)]; exact hf)
    (by rw [ku.gpr .x27 (by decide)]; exact hg)
    (hs.regions ku.rd ku.wr ku.sp) pair t0 t1 (by simpa only [Ntt16.fwdRegion, us] using hfar)

end VG.Proof.MlKem.AArch64.Noise
end

end

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Noise
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Proof.MlKem (cw)
open VG.Proof.Sha3.AArch64.Neon


theorem readonly_noisePair_layout {s : State} {L : KemLay} (wf : L.Wf) (room : Room L) (kg : Bool)
    {B : Addr} {n : Nat} (hn : n+1<2*L.k) (hB : s.gpr .x27=B)
    (hc : Covers [⟨B,L.scl⟩] s.wr)
    (ht0 : Ntt16.FwdReady s
      (B+BitVec.ofNat 64 (outOff L kg n)) (B+BitVec.ofNat 64 (nttOff kg)))
    (ht1 : Ntt16.FwdReady s
      (B+BitVec.ofNat 64 (outOff L kg (n+1))) (B+BitVec.ofNat 64 (nttOff kg)))
    (hsp : 48 ≤ s.sp.toNat)
    (hk : (Region.mk (B+BitVec.ofNat 64 (scratchOff kg)) 2048).Disjoint ⟨s.sp - 48, 48⟩)
    (hfar : ∀r∈pairWrites (B+BitVec.ofNat 64 (scratchOff kg))
      (B+BitVec.ofNat 64 (outOff L kg n)) (B+BitVec.ofNat 64 (outOff L kg (n+1)))
      (B+BitVec.ofNat 64 (nttOff kg)) s.sp, (Ntt16.fwdRegion s).Disjoint r) :
    WP isa (Impl.MlKem.AArch64.Noise.noisePairWith sha3 Ntt16.Readonly.nttAtWithW L kg n) s fun t =>
      Kept (pairWrites (B+BitVec.ofNat 64 (scratchOff kg))
        (B+BitVec.ofNat 64 (outOff L kg n)) (B+BitVec.ofNat 64 (outOff L kg (n+1)))
        (B+BitVec.ofNat 64 (nttOff kg)) s.sp) s t ∧
      SampledIs (transformed L kg n) t.mem (B+BitVec.ofNat 64 (outOff L kg n))
        (sampled s.mem (B+BitVec.ofNat 64 (seedOff kg)) n (transformed L kg n)) ∧
      SampledIs (transformed L kg (n+1)) t.mem (B+BitVec.ofNat 64 (outOff L kg (n+1)))
        (sampled s.mem (B+BitVec.ofNat 64 (seedOff kg)) (n+1) (transformed L kg (n+1))) := by
  obtain lim := layout_limits wf kg
  obtain fit0 := outOff_fits wf room kg (by omega_using [hn] : n<2*L.k)
  obtain fit1 := outOff_fits wf room kg hn
  obtain low0 := outOff_low wf room kg n
  obtain low1 := outOff_low wf room kg (n+1)
  change nttOff kg+544≤outOff L kg n at low0
  change nttOff kg+544≤outOff L kg (n+1) at low1
  obtain order := outOff_order wf room kg (Nat.lt_succ_self n)
  obtain size : L.scl<2^64 := by omega_using [lim]
  have iw {o l : Nat} (h : o+l≤L.scl) := inScratch hc h size
  have ir {o l : Nat} (h : o+l≤L.scl) : InRegions (s.rd++s.wr) (B+BitVec.ofNat 64 o) l :=
    by obtain ⟨r,hr,hc⟩ := iw h; exact ⟨r,List.mem_append_right _ hr,hc⟩
  have cw {o l : Nat} (h : o+l≤L.scl) := coversScratch hc h
  have sep {o l d k : Nat} (h : o+l≤d ∨ d+k≤o) (ho : o+l≤L.scl) (hd : d+k≤L.scl) :=
    Offset.disjoint B h (by omega_using [lim, ho] : o+l≤2^64) (by omega_using [lim, hd] : d+k≤2^64)
  have snorm (k : Nat) : B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 k =
      B+BitVec.ofNat 64 (scratchOff kg+k) := by rw [BitVec.add_assoc,← BitVec.ofNat_add]
  refine readonly_noisePair_ok (sha3 := sha3) kg (by have := wf.facts; omega_using [hn, this]) (by omega_using [lim, fit0]) (by omega_using [lim, fit1])
    (by rw [hB]; rfl) (by rw [hB]; rfl) (by rw [hB]) (by rw [hB]) (by rw [hB]; rfl)
    (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_ ?_ ?_ ht0 ht1 hfar
  · rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact ir (by omega_using [lim, hj])
  · change InRegions s.wr (B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 (16*j)) 16
    rw [snorm]; exact iw (by omega_using [lim, hj])
  · rw [snorm]; exact iw (by omega_using [lim, hj])
  · change (Region.mk (B+BitVec.ofNat 64 (seedOff kg)) 32).Disjoint
      ⟨B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 1800,48⟩
    rw [snorm]; exact sep (Or.inl (by omega_using [lim])) (by omega_using [lim]) (by omega_using [lim])
  · exact sep (Or.inl lim.2.1) (by omega_using [lim]) (by omega_using [lim])
  · constructor
    · intro i hi
      change InRegions (s.rd++s.wr) (B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 (16*i)) 16
      rw [snorm]; exact ir (by omega_using [lim, hi])
    · intro i hi
      change InRegions s.wr ((B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 400)+BitVec.ofNat 64 (8*i)) 8
      rw [snorm,BitVec.add_assoc,← BitVec.ofNat_add]; exact iw (by omega_using [lim, hi])
    · intro i hi
      change InRegions s.wr ((B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 528)+BitVec.ofNat 64 (8*i)) 8
      rw [snorm,BitVec.add_assoc,← BitVec.ofNat_add]; exact iw (by omega_using [lim, hi])
    · change Covers [⟨B+BitVec.ofNat 64 (scratchOff kg),400⟩,
        ⟨B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 1536,136⟩] s.wr
      rw [snorm]; exact coversTwo (cw (by omega_using [lim])) (cw (by omega_using [lim]))
    · intro i hi; rw [snorm]; exact ir (by omega_using [lim, hi])
    · change Covers [⟨B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 400,128⟩,
        ⟨B+BitVec.ofNat 64 (outOff L kg n),544⟩] (s.rd++s.wr)
      rw [snorm]; exact covers_rw' (coversTwo (cw (by omega_using [lim])) (cw fit0))
    · change Covers [⟨B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 528,128⟩,
        ⟨B+BitVec.ofNat 64 (outOff L kg (n+1)),544⟩] (s.rd++s.wr)
      rw [snorm]; exact covers_rw' (coversTwo (cw (by omega_using [lim])) (cw fit1))
    · exact coversTwo (cw fit0) (cw lim.2.2.1)
    · exact coversTwo (cw fit1) (cw lim.2.2.1)
    · change (Region.mk (B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 400) 128).Disjoint _
      rw [snorm]; exact sep (Or.inl (by omega_using [lim, low0])) (by omega_using [lim]) fit0
    · change (Region.mk (B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 528) 128).Disjoint _
      rw [snorm]; exact sep (Or.inl (by omega_using [lim, low1])) (by omega_using [lim]) fit1
    · intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      change (Region.mk (B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 528) 128).Disjoint r
      rw [snorm]
      rcases hr with rfl | rfl
      · exact sep (Or.inl (by omega_using [lim, low0])) (by omega_using [lim]) fit0
      · exact sep (Or.inl (by omega_using [lim])) (by omega_using [lim]) lim.2.2.1
    · exact sep (Or.inl order) fit0 fit1
    · exact sep (Or.inr low0) fit0 lim.2.2.1
    · exact sep (Or.inr low1) fit1 lim.2.2.1
    · intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      change (Region.mk (B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 1800) 48).Disjoint r
      rw [snorm]
      rcases hr with rfl | rfl | rfl
      · exact sep (Or.inl (by omega_using [lim, low0])) (by omega_using [lim]) fit0
      · exact sep (Or.inl (by omega_using [lim, low1])) (by omega_using [lim]) fit1
      · exact sep (Or.inl (by omega_using [lim])) (by omega_using [lim]) lim.2.2.1
    · exact hsp
    · exact hk.sub_left (Region.sub_prefix (by decide : 400 ≤ 2048))
    · change (Region.mk (B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 1536) 136).Disjoint _
      exact hk.sub_left (Offset.sub_base _ (d := 1536) (n := 136) (k := 2048) (by decide))
    · change (Region.mk (B+BitVec.ofNat 64 (scratchOff kg)+BitVec.ofNat 64 1800) 48).Disjoint _
      exact hk.sub_left (Offset.sub_base _ (d := 1800) (n := 48) (k := 2048) (by decide))

end VG.Proof.MlKem.AArch64.Noise

end

end


/-! # Key generation's noise from the first pairs' PRF outputs

`kgOut_ok`: `SamplePolyCBD₂` of buffer `N` into `ŝ[N]` or `ê[N - k]`,
transformed (`Kem16P.kgOut`). `noiseK_ok`: the six buffers the first two
pairs filled, then paired `PRF₂` for the rest of the noise, leave `ŝ` and `ê`
(`NK`) with `Â` as the pairs left it. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem (cw)
open VG.Impl.MlKem.AArch64.Noise (noiseOff)

variable {P : KemLay}

theorem kgTarget_eq (P : KemLay) (N : Nat) :
    Impl.MlKem.AArch64.Kem16P.kgTarget P N = Noise.outOff P true N := rfl

/-- `ŝ[N]` for `N < k`, `ê[N - k]` after. -/
abbrev kgPoly (P : KemLay) (s₀ : State) (N : Nat) : Poly :=
  if N < P.k then KPke.kgS P.params (dB s₀) N else KPke.kgE P.params (dB s₀) (N - P.k)

theorem kgPoly_eq (s₀ : State) (N : Nat) :
    kgPoly P s₀ N = ntt (samplePolyCBD 2 (prf 2 (KPke.kgSigma P.params (dB s₀)) (BitVec.ofNat 8 N))) := by
  unfold kgPoly
  split
  · rfl
  · rename_i h
    simp only [KPke.kgE, VG.Proof.MlKem.cbd, KemLay.params]
    rw [Nat.add_sub_cancel' (by omega_arith)]

/-- The polynomials of the noise lie between `NS + 544` and the end of `scratch`, apart from
`TP`'s buffers. -/
theorem out_far (hw : P.Wf) (hr : Noise.Room P) {N : Nat} (hN : N < 2 * P.k) :
    NS + 544 ≤ Noise.outOff P true N ∧ Noise.outOff P true N + 544 ≤ P.scl ∧
      (Noise.outOff P true N + 544 ≤ TP P ∨ SV P + 48 ≤ Noise.outOff P true N) ∧
      SH P ≤ Noise.outOff P true N := by
  obtain lo := Noise.outOff_low hw hr true N
  change KG.NS + 544 ≤ _ at lo
  refine ⟨lo, Noise.outOff_fits hw hr true hN, ?_⟩
  have tp : TP P = SH P + 544 * P.k + 544 := rfl
  have sv : SV P = TP P + 1088 := rfl
  unfold Noise.outOff
  split
  · rename_i h
    simp only [ite_true]
    have so : KG.sOff P N = SH P + 544 * N := rfl
    rw [so]
    have := Nat.mul_le_mul_left 544 (show N + 1 ≤ P.k by omega_arith)
    omega_arith
  · have := Noise.noise_past_kg hr (N - P.k)
    omega_arith

/-- **`kgOut`**: `SamplePolyCBD₂` of buffer `N` into its polynomial, transformed. -/
theorem kgOut_ok {s₀ s : State} (hp : Pre P s₀) (hr : Noise.Room P) (h : KB P s₀ s)
    (htr : Optimized.TransformTables s) {N : Nat} (hN6 : N < 6) (hN : N < 2 * P.k) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgOut P N) s fun t => KB P s₀ t ∧
      Frame [R (kA s₀) 3 (Noise.outOff P true N) 544, R (kA s₀) 3 NS 544] s.mem t.mem ∧
      t.gpr .x24 = s.gpr .x24 ∧ t.syms = s.syms ∧
      PolyIsNtt t.mem (kA s₀ 3 + BitVec.ofNat 64 (Noise.outOff P true N))
        (ntt (samplePolyCBD 2 (bytesAt s.mem (kA s₀ 3 + BitVec.ofNat 64 (TP P + 168 * N)) 128))) := by
  have hw := hp.wf
  obtain ⟨tN, tS, tB, -⟩ := out_far hw hr hN
  generalize ht : Noise.outOff P true N = T at tN tS tB
  obtain h3 := kL_le hw 3
  have hsv := hp.sv
  have sv : SV P = TP P + 1088 := rfl
  have kl3 : kL P 3 = P.scl := rfl
  obtain cst : SV P + 48 ≤ P.scl ∧ KG.NS + 544 ≤ TP P := ⟨by omega_using [hsv, kl3], by lom⟩
  obtain t64 : T < 65536 := by omega_using [tS, h3, kl3]
  obtain hbo : TP P + 168 * N < 65536 := by omega_using [hsv, sv, h3, hN6]
  obtain fT : T + 544 ≤ kL P 3 := by omega_using [tS, kl3]
  obtain fN : KG.NS + 544 ≤ kL P 3 := by omega_using [cst, hsv, sv]
  obtain fB : TP P + 168 * N + 128 ≤ kL P 3 := by omega_using [hsv, sv, hN6]
  obtain dBT : (R (kA s₀) 3 (TP P + 168 * N) 128).Disjoint (R (kA s₀) 3 T 544) :=
    sdisjK hp fB fT (by rcases tB with h | h <;> omega_arith)
  obtain dTN : (R (kA s₀) 3 T 544).Disjoint (R (kA s₀) 3 KG.NS 544) := sdisjK hp fT fN (.inr tN)
  obtain cT : Covers [R (kA s₀) 3 T 544] s.wr := cov_w hp h (b := 3) (by decide) fT
  obtain cN : Covers [R (kA s₀) 3 KG.NS 544] s.wr := cov_w hp h (b := 3) (by decide) fN
  obtain cB : Covers [R (kA s₀) 3 (TP P + 168 * N) 128] (s.rd ++ s.wr) := cov_r hp h (b := 3) (by decide) fB
  obtain sT := kb_disj hp (b := 3) (o := T) (l := 544) (by decide) fT
    (.inr (by rcases tB with h | h <;> omega_arith)) (by decide)
  obtain sN := kb_disj hp (b := 3) (o := KG.NS) (l := 544) (by decide) fN (.inr (.inr (by omega_arith))) (by decide)
  unfold Impl.MlKem.AArch64.Kem16P.kgOut
  rw [kgTarget_eq, ht]
  simp only [seqs, Impl.MlKem.AArch64.Kem16P.bufOff]
  obtain sample : WP isa (.seq (.block (Impl.MlKem.AArch64.ptrTo .x0 .x27 (TP P + 168 * N) ++
      Impl.MlKem.AArch64.ptrTo .x1 .x27 T)) Impl.MlKem.AArch64.Noise.cbdCall) s fun v =>
      Kept [R (kA s₀) 3 T 544] s v ∧
      PolyIsW (cw true) v.mem (kA s₀ 3 + BitVec.ofNat 64 T)
        (samplePolyCBD 2 (bytesAt s.mem (kA s₀ 3 + BitVec.ofNat 64 (TP P + 168 * N)) 128)) := by
    refine WP.seq (wp_ptrTo (by decide) hbo fun a ha ea => wp_ptrTo' (by decide) t64 fun u hu eu => ?_)
    obtain ou : Only [.x0, .x1] s u := (ha.trans hu).mono (by simp)
    obtain ku : Kept [R (kA s₀) 3 T 544] s u := Kept.of_keep ou.keep ou.mem (by decide)
    exact cbdW_call (by rw [hu.get .x0 (by decide), ea, h.x27])
      (by rw [eu, ha.get .x27 (by decide), h.x27]) dBT
      (by rw [ou.rd, ou.wr]; exact Covers.cons (Covers.head cB) (Covers.right cT))
      (by rw [ou.wr]; exact cT)
      (fun v kv pv => ⟨ku.trans kv, by simpa only [ou.mem] using pv⟩)
  apply WP.assoc
  refine WP.seq (WP.mono_syms sample fun v ⟨kv, pv⟩ sv' => ?_)
  obtain kbv := h.call kv (fun r hr => by rw [List.mem_singleton.mp hr]; exact sT)
  obtain tv := htr.frame sv' kv.rd kv.wr kv.sp kv.frame cT
  obtain cv : Covers [slotRegion (kA s₀ 3 + BitVec.ofNat 64 T), slotRegion (kA s₀ 3 + BitVec.ofNat 64 KG.NS)] v.wr := by
    rw [kv.wr]; exact Covers.cons (Covers.head cT) (Covers.cons (Covers.head cN) Covers.nil)
  refine WP.mono_syms (Ntt16.nttAtWithW_ok t64 (by rw [kbv.x27]) pv (covers_prefix (by decide : 512 ≤ 544) (Covers.head cv))
    (tv.forward.ready cv)) fun t ⟨kt, pt⟩ st => ?_
  obtain kt' : Kept [R (kA s₀) 3 T 544, R (kA s₀) 3 KG.NS 544] v t := kt.sub fun x hx => by
    rw [List.mem_singleton.1 hx]
    exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by decide : 512 ≤ 544)⟩
  refine ⟨kbv.call kt' fun r hr => ?_, (kv.frame.mono (by simp)).trans kt'.frame,
    (kt'.cs .x24 (by decide) (by decide)).trans (kv.cs .x24 (by decide) (by decide)), st.trans sv', pt⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact sT
  · exact sN

/-- After `G`, the first two pairs and the first `j` polynomials of the noise. -/
structure NK (P : KemLay) (s₀ s : State) (j : Nat) (t : State) : Prop where
  c : CInvW P s₀ s.mem (s.gpr .x24) 4 t
  syms : t.syms = s.syms
  tt : Optimized.TransformTables t
  buf : ∀ N < 6, bytesAt t.mem (kA s₀ 3 + BitVec.ofNat 64 (TP P + 168 * N)) 128 =
    bytesAt s.mem (kA s₀ 3 + BitVec.ofNat 64 (TP P + 168 * N)) 128
  done : ∀ N < j, PolyIsNtt t.mem (kA s₀ 3 + BitVec.ofNat 64 (Noise.outOff P true N)) (kgPoly P s₀ N)
  xof : XofK P s₀ s.mem → XofK P s₀ t.mem

/-- A region of `scratch` past `NS` and apart from `TP`'s buffers misses `σ`, `ρ`, `Â`, the
saved registers, the seed and the buffers. -/
theorem noise_regionK {s₀ : State} (hp : Pre P s₀) {o l : Nat} (hf : o + l ≤ kL P 3) (hNS : KG.NS ≤ o)
    (hm : o + l ≤ AH ∨ SH P ≤ o) (hb : o + l ≤ TP P ∨ SV P + 48 ≤ o) :
    ((R (kA s₀) 3 SB 32).Disjoint (R (kA s₀) 3 o l) ∧ (R (kA s₀) 3 SG 32).Disjoint (R (kA s₀) 3 o l) ∧
      (R (kA s₀) 3 AH (544 * (P.k * P.k))).Disjoint (R (kA s₀) 3 o l)) ∧
    ((svR P s₀).Disjoint (R (kA s₀) 3 o l) ∧ (R (kA s₀) 0 0 64).Disjoint (R (kA s₀) 3 o l)) ∧
    ∀ N < 6, (R (kA s₀) 3 (TP P + 168 * N) 128).Disjoint (R (kA s₀) 3 o l) := by
  have hw := hp.wf
  have hsv := hp.sv
  have sv : SV P = TP P + 1088 := rfl
  have sh : SH P = AH + 544 * (P.k * P.k) := rfl
  have tp : TP P = SH P + 544 * P.k + 544 := rfl
  obtain cst : SB + 32 ≤ SG ∧ SG + 32 ≤ KG.NS := by decide
  refine ⟨⟨sdisjK hp (by kl) hf (.inl (by omega_using [cst, hNS])),
    sdisjK hp (by kl) hf (.inl (by omega_using [cst, hNS])), sdisjK hp (by kl) hf (by omega_using [hm, sh])⟩,
    kb_disj hp (by decide) hf (.inr (by omega_using [hb, sv])) (by decide), fun N hN => ?_⟩
  exact sdisjK hp (by omega_using [hsv, sv, hN]) hf (by omega_using [hb, sv, hN, hm, tp, sh])

/-- Writes apart from the matrix keep the final entry's stream. -/
theorem XofK.frame {s₀ : State} {m m' : Mem} {W : List Region} (hk1 : 0 < P.k * P.k) (h : XofK P s₀ m)
    (hf : Frame W m m') (hd : ∀ r ∈ W, (R (kA s₀) 3 AH (544 * (P.k * P.k))).Disjoint r) : XofK P s₀ m' := by
  intro i hi
  refine (hf.bytes (R := R (kA s₀) 3 (AH + 544 * (P.k * P.k - 1)) 544) (fun r hr => (hd r hr).sub_left ?_)
    (by change 544 ≤ 2 ^ 64; decide) (by change i < 544; omega_using [hi])).trans (h i hi)
  simp only [R, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact Offset.sub_base _ (by omega_using [hk1])

theorem NK.zero {s₀ s : State} {c : Nat} (hk3 : 3 ≤ P.k) (H : FInv P s₀ 4 c s) : NK P s₀ s 0 s :=
  ⟨⟨H.b.kb, H.b.rho, H.b.sig, rfl, by have := Nat.mul_le_mul hk3 hk3; omega_arith,
    fun e he => ⟨H.b.red e he, rfl⟩⟩, rfl, H.tables.transforms, fun _ _ => rfl,
    fun N hN => absurd hN (Nat.not_lt_zero N), id⟩

/-- `kgOut` keeps `NK`. -/
theorem kgOut_step {s₀ s t : State} (hp : Pre P s₀) (hr : Noise.Room P) {j : Nat} (hj6 : j < 6)
    (hj : j < 2 * P.k) (hprf : PrfK P s₀ s.mem j) (H : NK P s₀ s j t) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgOut P j) t (NK P s₀ s (j + 1)) := by
  have hw := hp.wf
  refine WP.mono (kgOut_ok hp hr H.c.kb H.tt hj6 hj) fun u ⟨ku, fu, xu, su, pu⟩ => ?_
  obtain ⟨tN, tS, tB, tH⟩ := out_far hw hr hj
  have kl3 : kL P 3 = P.scl := rfl
  have sh : SH P = AH + 544 * (P.k * P.k) := rfl
  have tp : TP P = SH P + 544 * P.k + 544 := rfl
  obtain fT : Noise.outOff P true j + 544 ≤ kL P 3 := by omega_using [tS, kl3]
  obtain fN : KG.NS + 544 ≤ kL P 3 := by kl
  obtain rT := noise_regionK hp fT (by omega_using [tN]) (.inr tH) tB
  obtain c0 : KG.NS + 544 ≤ AH := by decide
  obtain rN := noise_regionK hp fN (Nat.le_refl _) (.inl (by decide)) (.inl (by omega_using [tp, sh, c0]))
  obtain far : ∀ r ∈ [R (kA s₀) 3 (Noise.outOff P true j) 544, R (kA s₀) 3 KG.NS 544],
      (((R (kA s₀) 3 SB 32).Disjoint r ∧ (R (kA s₀) 3 SG 32).Disjoint r ∧
        (R (kA s₀) 3 AH (544 * (P.k * P.k))).Disjoint r) ∧
      ((svR P s₀).Disjoint r ∧ (R (kA s₀) 0 0 64).Disjoint r) ∧
      ∀ N < 6, (R (kA s₀) 3 (TP P + 168 * N) 128).Disjoint r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact rT
    · exact rN
  have rdt : t.rd = s₀.rd := H.c.kb.rd
  have wrt : t.wr = s₀.wr := H.c.kb.wr
  refine ⟨H.c.frame ku xu fu fun r hr' => (far r hr').1, su.trans H.syms,
    H.tt.frame su (ku.rd.trans rdt.symm) (ku.wr.trans wrt.symm) (ku.sp.trans H.c.kb.sp.symm) fu
      (Covers.cons (Covers.head (cov_w hp H.c.kb (b := 3) (by decide) fT))
        (Covers.cons (Covers.head (cov_w hp H.c.kb (b := 3) (by decide) fN)) Covers.nil)),
    fun N hN => ?_, fun N hN => ?_,
    fun h => (H.xof h).frame (Nat.mul_pos (by omega_using [hj]) (by omega_using [hj])) fu fun r hr' => (far r hr').1.2.2⟩
  · rw [bytesAt_frame fu (fun r hr' => (far r hr').2.2 N hN) (by decide)]
    exact H.buf N hN
  · rcases (by omega_arith : N < j ∨ N = j) with hN | rfl
    · obtain ⟨tN', tS', -, -⟩ := out_far hw hr (N := N) (by omega_arith)
      obtain fT' : Noise.outOff P true N + 544 ≤ kL P 3 := by omega_using [tS', kl3]
      obtain ord := Noise.outOff_order hw hr true hN
      refine polyIsS_frame_poly fu (fun r hr' => ?_) (H.done N hN)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact sdisjK hp fT' fT (.inl ord)
      · exact sdisjK hp fT' fN (.inr tN')
    · rw [H.buf N hj6, hprf, ← kgPoly_eq] at pu
      exact pu

/-- The writes of a noise pair miss a region apart from its working space and outputs. -/
theorem writes_apartK {B : Addr} {n : Nat} {r : Region}
    (hs : r.Disjoint ⟨B + BitVec.ofNat 64 (Noise.scratchOff true), 2048⟩)
    (hn : r.Disjoint ⟨B + BitVec.ofNat 64 (Noise.nttOff true), 544⟩)
    (ho : r.Disjoint ⟨B + BitVec.ofNat 64 (Noise.outOff P true n), 544⟩)
    (ho' : r.Disjoint ⟨B + BitVec.ofNat 64 (Noise.outOff P true (n + 1)), 544⟩) {sp : Addr}
    (hk : r.Disjoint ⟨sp - 48, 48⟩) :
    ∀ q ∈ Noise.writes P true B n sp, r.Disjoint q := by
  intro q hq
  simp only [Noise.writes, Noise.pairWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs.sub_right (Offset.sub_base _ (d := 1800) (n := 48) (k := 2048) (by decide))
  · exact hs.sub_right (Region.sub_prefix (by decide : 400 ≤ 2048))
  · exact hs.sub_right (Offset.sub_base _ (d := 400) (n := 128) (k := 2048) (by decide))
  · exact hs.sub_right (Offset.sub_base _ (d := 528) (n := 128) (k := 2048) (by decide))
  · exact hs.sub_right (Offset.sub_base _ (d := 1536) (n := 136) (k := 2048) (by decide))
  · exact ho
  · exact ho'
  · exact hn
  · exact hk

/-- A noise pair (`Noise.noisePairWith`) for outputs `n` and `n + 1` keeps `NK`. -/
theorem pairK_step {s₀ s t : State} (hp : Pre P s₀) (hr : Noise.Room P) {n : Nat} (hn : n + 1 < 2 * P.k)
    (H : NK P s₀ s n t) :
    WP isa (Impl.MlKem.AArch64.Noise.noisePairWith sha3 Ntt16.Readonly.nttAtWithW P true n) t (NK P s₀ s (n + 2)) := by
  have hw := hp.wf
  have kb := H.c.kb
  have kl3 : kL P 3 = P.scl := rfl
  obtain hc : Covers [⟨kA s₀ 3, P.scl⟩] t.wr := by
    simpa only [R, ptr_zero] using cov_w hp kb (b := 3) (o := 0) (l := P.scl) (by decide) (by kl)
  obtain lim := Noise.layout_limits hw true
  simp only [Noise.scratchOff, Noise.nttOff, Noise.seedOff, ite_true] at lim
  obtain ⟨oN, oS, oB, oH⟩ := out_far hw hr (N := n) (by omega_arith)
  obtain ⟨oN', oS', oB', oH'⟩ := out_far hw hr (N := n + 1) hn
  obtain fO : Noise.outOff P true n + 544 ≤ kL P 3 := by omega_using [oS, kl3]
  obtain fO' : Noise.outOff P true (n + 1) + 544 ≤ kL P 3 := by omega_using [oS', kl3]
  obtain fS : KG.SS + 2048 ≤ kL P 3 := by kl
  obtain fN : KG.NS + 544 ≤ kL P 3 := by kl
  have cvs {o l : Nat} (h : o + l ≤ P.scl) := Noise.coversScratch hc h
  have rdy (m : Nat) (hm : m < 2 * P.k) :=
    H.tt.forward.ready (Noise.coversTwo (cvs (Noise.outOff_fits hw hr true hm)) (cvs (o := KG.NS) (l := 544) (by omega_using [fN, kl3])))
  -- Every region apart from the pair's working space, `NS` and both outputs misses its writes.
  have away {r : Region} (h1 : r.Disjoint (R (kA s₀) 3 KG.SS 2048)) (h2 : r.Disjoint (R (kA s₀) 3 KG.NS 544))
      (h3 : r.Disjoint (R (kA s₀) 3 (Noise.outOff P true n) 544))
      (h4 : r.Disjoint (R (kA s₀) 3 (Noise.outOff P true (n + 1)) 544)) (h5 : r.Disjoint ⟨t.sp - 48, 48⟩) :
      ∀ q ∈ Noise.writes P true (kA s₀ 3) n t.sp, r.Disjoint q :=
    writes_apartK (P := P) h1 h2 h3 h4 h5
  have stk {b o l : Nat} (hb : b < 4) (f : o + l ≤ kL P b) : (R (kA s₀) b o l).Disjoint ⟨t.sp - 48, 48⟩ := by
    rw [kb.sp]; exact (below_R hp hb f).sub_right (stk_sub s₀)
  have tstk : Region.Sub ⟨t.sp - 48, 48⟩ (below t.sp 64) := below_sub (sp := t.sp) (a := 48) (b := 64) (by decide) (by decide)
  obtain ffar : ∀ q ∈ Noise.writes P true (kA s₀ 3) n t.sp, (Ntt16.fwdRegion t).Disjoint q :=
    away (H.tt.forward.apart (cov_w hp kb (b := 3) (by decide) fS)) (H.tt.forward.apart (cov_w hp kb (b := 3) (by decide) fN))
      (H.tt.forward.apart (cov_w hp kb (b := 3) (by decide) fO)) (H.tt.forward.apart (cov_w hp kb (b := 3) (by decide) fO'))
      (H.tt.forwardStack.sub_right tstk)
  obtain ifar : ∀ q ∈ Noise.writes P true (kA s₀ 3) n t.sp, (Ntt16.invRegion t).Disjoint q :=
    away (H.tt.inverse.apart (cov_w hp kb (b := 3) (by decide) fS)) (H.tt.inverse.apart (cov_w hp kb (b := 3) (by decide) fN))
      (H.tt.inverse.apart (cov_w hp kb (b := 3) (by decide) fO)) (H.tt.inverse.apart (cov_w hp kb (b := 3) (by decide) fO'))
      (H.tt.inverseStack.sub_right tstk)
  have sc (o l : Nat) (hf : o + l ≤ kL P 3) (hs : o + l ≤ KG.SS) :
      ∀ q ∈ Noise.writes P true (kA s₀ 3) n t.sp, (R (kA s₀) 3 o l).Disjoint q :=
    away (sdisjK hp hf fS (.inl hs)) (sdisjK hp hf fN (.inl (by omega_using [hs, lim])))
      (sdisjK hp hf fO (.inl (by omega_using [hs, lim, oN]))) (sdisjK hp hf fO' (.inl (by omega_using [hs, lim, oN'])))
      (stk (by decide) hf)
  have hi (o l : Nat) (hf : o + l ≤ kL P 3) (h1 : KG.NS + 544 ≤ o)
      (h2 : o + l ≤ Noise.outOff P true n ∨ Noise.outOff P true n + 544 ≤ o)
      (h3 : o + l ≤ Noise.outOff P true (n + 1) ∨ Noise.outOff P true (n + 1) + 544 ≤ o) :
      ∀ q ∈ Noise.writes P true (kA s₀ 3) n t.sp, (R (kA s₀) 3 o l).Disjoint q :=
    away (sdisjK hp hf fS (.inr (by omega_using [h1, lim]))) (sdisjK hp hf fN (.inr h1))
      (sdisjK hp hf fO h2) (sdisjK hp hf fO' h3) (stk (by decide) hf)
  refine WP.mono_syms (Noise.readonly_noisePair_layout (sha3 := sha3) (B := kA s₀ 3) hw hr true hn kb.x27 hc
    (rdy n (by omega_arith)) (rdy (n + 1) hn) (by rw [kb.sp]; exact Nat.le_trans (by decide) hp.sp64)
    (stk (b := 3) (o := KG.SS) (l := 2048) (by decide) fS) ffar) fun u ⟨ku, pu, qu⟩ sy => ?_
  have sv : SV P = TP P + 1088 := rfl
  have tp : TP P = SH P + 544 * P.k + 544 := rfl
  have sh : SH P = AH + 544 * (P.k * P.k) := rfl
  have hsv := hp.sv
  obtain cst : KG.SB + 32 ≤ KG.SG ∧ KG.SG + 32 ≤ KG.SS ∧ KG.NS + 544 ≤ AH := by decide
  obtain seed0 : ∀ q ∈ Noise.writes P true (kA s₀ 3) n t.sp, (R (kA s₀) 0 0 64).Disjoint q :=
    away (seed_disj hp (b := 3) (by decide) fS (by decide)) (seed_disj hp (b := 3) (by decide) fN (by decide))
      (seed_disj hp (b := 3) (by decide) fO (by decide)) (seed_disj hp (b := 3) (by decide) fO' (by decide))
      (stk (by decide) (by kl))
  obtain kbu : KB P s₀ u := kb.call ku fun r hr' =>
    ⟨hi (SV P) 48 hsv (by omega_using [sv, tp, sh, cst]) (by omega_using [oB, oH, sv, tp])
        (by omega_using [oB', oH', sv, tp]) r hr', seed0 r hr'⟩
  have hsig : bytesAt t.mem (kA s₀ 3 + BitVec.ofNat 64 KG.SG) 32 = KPke.kgSigma P.params (dB s₀) := H.c.sig
  have samp {m : Nat} (hm : m < 2 * P.k) (h' : Noise.SampledIs (Noise.transformed P true m) u.mem (kA s₀ 3 + BitVec.ofNat 64 (Noise.outOff P true m))
      (Noise.sampled t.mem (kA s₀ 3 + BitVec.ofNat 64 (Noise.seedOff true)) m (Noise.transformed P true m))) :
      PolyIsNtt u.mem (kA s₀ 3 + BitVec.ofNat 64 (Noise.outOff P true m)) (kgPoly P s₀ m) := by
    rw [kgPoly_eq]
    simpa only [Noise.SampledIs, Noise.sampled, Noise.seedOff, Noise.transformed, Bool.true_or, ite_true, hsig] using h'
  refine ⟨H.c.frame kbu (ku.cs .x24 (by decide) (by decide)) ku.frame fun r hr' =>
      ⟨sc KG.SB 32 (by kl) (by omega_using [cst]) r hr', sc KG.SG 32 (by kl) (by omega_using [cst]) r hr',
        hi AH (544 * (P.k * P.k)) (by kl) (by omega_using [cst]) (by omega_using [oH, sh]) (by omega_using [oH', sh]) r hr'⟩,
    ?_, ?_, fun N hN => ?_, fun N hN => ?_,
    fun h => (H.xof h).frame (Nat.mul_pos (by omega_using [hn]) (by omega_using [hn])) ku.frame fun r hr' =>
      hi AH (544 * (P.k * P.k)) (by kl) (by omega_using [cst]) (by omega_using [oH, sh]) (by omega_using [oH', sh]) r hr'⟩
  · rw [sy]; exact H.syms
  · exact H.tt.frameFar sy ku.rd ku.wr ku.sp ku.frame fun r hr' =>
      ⟨ffar r hr', ifar r hr'⟩
  · rw [bytesAt_frame ku.frame (hi (TP P + 168 * N) 128 (by omega_using [hsv, sv, hN]) (by omega_using [tp, sh, cst])
      (by omega_using [oB, oH, sv, tp, hN]) (by omega_using [oB', oH', sv, tp, hN])) (by decide)]
    exact H.buf N hN
  · rcases (by omega_arith : N < n ∨ N = n ∨ N = n + 1) with hN' | rfl | rfl
    · obtain ⟨-, tS', -, -⟩ := out_far hw hr (N := N) (by omega_arith)
      exact polyIsS_frame_poly ku.frame (Noise.writes_old_far hw hr true (kA s₀ 3) hn hN'
        (stk (b := 3) (o := Noise.outOff P true N) (l := 544) (by decide) (by omega_using [tS', kl3]))) (H.done N hN')
    · exact samp (by omega_arith) pu
    · exact samp hn qu

/-- **The noise** from the first pairs' buffers, then paired `PRF₂` for the rest. -/
theorem noiseK_ok {s₀ s : State} (hp : Pre P s₀) (hr : Noise.Room P) (hk3 : 3 ≤ P.k)
    (hs : Impl.MlKem.AArch64.Kem16P.single P = false) (H : FInv P s₀ 4 6 s) :
    WPs (Impl.MlKem.AArch64.Kem16P.kgNoise sha3 P) s (NK P s₀ s (P.k + P.k)) := by
  unfold Impl.MlKem.AArch64.Kem16P.kgNoise
  rw [hs, ite_eq_right Bool.false_ne_true]
  refine WPs.append (WPs.mono (WPs.range (I := NK P s₀ s) (fun j hj t ht =>
    kgOut_step hp hr hj (by omega_arith) (H.prf j hj) ht) (NK.zero hk3 H)) fun t ht => ?_)
  obtain r := WPs.range (f := fun i => Impl.MlKem.AArch64.Noise.noisePairWith sha3 Ntt16.Readonly.nttAtWithW P true (6 + 2 * i))
    (I := fun i => NK P s₀ s (6 + 2 * i)) (n := P.k - 3) (fun i hi u hu => by
      obtain st := pairK_step (sha3 := sha3) hp hr (n := 6 + 2 * i) (by omega_arith) hu
      rwa [show 6 + 2 * i + 2 = 6 + 2 * (i + 1) by omega_arith] at st) ht
  rwa [show 6 + 2 * (P.k - 3) = P.k + P.k by omega_arith] at r

/-- **The noise of an odd matrix** but `e[2]`: `ŝ` from the first pair's buffers, then paired `PRF₂`. -/
theorem noiseK_odd {s₀ s : State} (hp : Pre P s₀) (hr : Noise.Room P) (h3 : P.k = 3)
    (hs : Impl.MlKem.AArch64.Kem16P.single P = true) (H : FInv P s₀ 4 3 s) :
    WPs (Impl.MlKem.AArch64.Kem16P.kgNoise sha3 P) s (NK P s₀ s (P.k + 2)) := by
  unfold Impl.MlKem.AArch64.Kem16P.kgNoise
  rw [hs, ite_eq_left rfl]
  refine WPs.append (WPs.mono (WPs.range (I := NK P s₀ s) (fun j hj t ht =>
    kgOut_step hp hr (by omega_using [hj]) (by omega_using [hj, h3]) (H.prf j hj) ht)
      (NK.zero (by omega_using [h3]) H)) fun t ht => WPs.single ?_)
  rw [h3]
  exact pairK_step (sha3 := sha3) hp hr (n := 3) (by omega_using [h3]) ht

/-- The noise as `KgRows` encodes `ŝ` from it. -/
theorem NK.encode {s₀ s t : State} {c : Nat} (H : NK P s₀ s (P.k + c) t) :
    EncodeInvW P s₀ c s.mem t.mem (s.gpr .x24) 4 0 t := by
  refine ⟨H.c, fun j hj => ?_, fun j hj => ?_, fun _ hj => absurd hj (Nat.not_lt_zero _), Frame.refl _ _⟩
  · have d := H.done j (by omega_arith)
    simp only [kgPoly, ite_true, hj, Noise.outOff] at d
    exact d
  · have d := H.done (P.k + j) (by omega_arith)
    simp only [kgPoly, Noise.outOff, show ¬ P.k + j < P.k by omega_arith, ite_false, Nat.add_sub_cancel_left] at d
    exact d

end VG.Proof.MlKem.AArch64.KeyGen

end

end


/-! # After the first two pairs: the noise, `ŝ` into `dk`, the all-zero third state

`pre_ok`: after `G` and the first two pairs of the matrix (`FInv`),
`Kem16P.kgPre` establishes the interleaved invariant with the first four entries
of the matrix and nothing of the rows or the hash done. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt)
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem.AArch64.Hybrid (TStk)

variable {P : KemLay}

/-- The third state, `scratch`'s first 200 bytes, is apart from the other values. -/
theorem st_far {s₀ : State} (hp : Pre P s₀) {b o l : Nat} (hb : b < 4) (f : o + l ≤ kL P b)
    (hs : b ≠ 3 ∨ 200 ≤ o) : (R (kA s₀) b o l).Disjoint (R (kA s₀) 3 0 200) := by
  have hw := hp.wf
  exact hp.args.rdisj hb (by decide) f (by kl) (by rcases hs with hs | hs <;> omega_using [hs])

/-- The all-zero third state. -/
theorem zero_ok {s₀ s : State} (hp : Pre P s₀) (hr : Noise.Room P) {mB mN : Mem} {v : BitVec 64} {n : Nat}
    (h : EncodeInvW P s₀ P.k mB mN v n P.k s) :
    WP isa (.block (zeroState .x27 KG.ST)) s fun t =>
      EncodeInvW P s₀ P.k mB t.mem v n P.k t ∧ stateAt t.mem (kA s₀ 3) = Spec.Sha3.zero := by
  have hw := hp.wf
  have kb := h.c.kb
  refine WP.mono (zeroState_ok (hsetup hp kb (rate := 136) (by decide)) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩)
    fun t ⟨kt, zt⟩ => ?_
  obtain e : STr .x27 KG.ST s = R (kA s₀) 3 0 200 := by simp only [STr, R, kb.x27, KG.ST]
  rw [e] at kt
  rw [kb.x27, show KG.ST = 0 from rfl, ptr_zero] at zt
  obtain kbt := kb.call kt fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨(st_far hp (b := 3) (o := SV P) (l := 48) (by decide) hp.sv (.inr (by lom))),
      st_far hp (by decide) (by kl) (.inl (by decide))⟩
  obtain far : ∀ {b o l : Nat}, b < 4 → o + l ≤ kL P b → (b ≠ 3 ∨ 200 ≤ o) →
      ∀ r ∈ [R (kA s₀) 3 0 200], (R (kA s₀) b o l).Disjoint r := fun hb f hs r hr => by
    rw [List.mem_singleton.mp hr]; exact st_far hp hb f hs
  refine ⟨⟨h.c.frame kbt (kt.cs .x24 (by decide) (by decide)) kt.frame fun r hr => ⟨far (by decide) (by kl) (.inr (by decide)) r hr,
      far (by decide) (by kl) (.inr (by decide)) r hr, far (by decide) (by kl) (.inr (by lom)) r hr⟩,
    fun j hj => polyIsS_frame_poly kt.frame (far (by decide) (by kl) (.inr (by lom))) (h.sp j hj),
    fun j hj => ?_, fun j hj => ?_, Frame.refl _ _⟩, zt⟩
  · exact polyIsS_frame_poly kt.frame (far (by decide) (Noise.noise_fits hr hj)
      (.inr (by have := Noise.noise_past_kg hr j; lom))) (h.errors j hj)
  · rw [bytesAt_frame kt.frame (far (by decide) (by kl) (.inl (by decide))) (by decide)]
    exact h.dk j hj

/-- The matrix's invariant from the noise's. -/
theorem BInvW.of_c {s₀ s t : State} {n : Nat} (h : BInvW P s₀ n s) (c : CInvW P s₀ s.mem (s.gpr .x24) n t) :
    BInvW P s₀ n t := by
  refine ⟨c.kb, c.rho, c.sig, by rw [c.x24, h.acc], fun e he => (c.ahat e he).1, fun e he => ?_⟩
  rcases h.res e he with r | r
  · exact .inl r
  · refine .inr (r.trans ?_)
    exact congrArg some ((c.ahat e he).2).symm

/-- After the encodings of `ŝ`, no row of `t̂` is done. -/
theorem IC.of_encode {s₀ s v : State} {L : Prop} {c cp : Nat} {mN : Mem} (H : FInv P s₀ 4 cp s) (hck : c ≤ P.k)
    (ev : EncodeInvW P s₀ c s.mem mN (s.gpr .x24) 4 P.k v) (tv : Tables v) (hs : v.syms = s.syms)
    (hl : L → 4 < P.k * P.k ∧ XofK P s₀ v.mem) : IC P s₀ L c 4 0 v :=
  ⟨H.b.of_c ev.c, ev.sp, ev.errors, hck, ev.dk, fun _ hi => absurd hi (Nat.not_lt_zero _), by simp, ev.c.le,
    Nat.zero_le _, tv, H.tstk.of hs (by rw [ev.c.kb.sp, H.b.kb.sp]), hl⟩

/-- **The noise, `ŝ` into `dk` and the all-zero third state**, after `G` and the first two
pairs of the matrix (`Kem16P.kgPre`). -/
theorem pre_ok {s₀ s : State} (hp : Pre P s₀) (hr : Noise.Room P) (hk3 : 3 ≤ P.k)
    (hs : Impl.MlKem.AArch64.Kem16P.single P = false) (H : FInv P s₀ 4 6 s)
    (depth : (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P).aarch64Depth ≤ 4) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P) s (IL P s₀ 4 0 0) := by
  have hw := hp.wf
  obtain body : WP isa (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P) s fun v => ∃ mN,
      EncodeInvW P s₀ P.k s.mem mN (s.gpr .x24) 4 P.k v ∧ stateAt v.mem (kA s₀ 3) = Spec.Sha3.zero := by
    unfold Impl.MlKem.AArch64.Kem16P.kgPre
    rw [hs, ite_eq_right Bool.false_ne_true]
    refine WPs.seqs (by simp) (WPs.append (WPs.append (WPs.mono (noiseK_ok (sha3 := sha3) hp hr hk3 hs H)
      fun t ht => ?_)))
    exact WPs.mono (encode_okW hp hr (Nat.le_refl _) ht.encode) fun u eu =>
      WPs.single (WP.mono (zero_ok hp hr eu) fun v ⟨ev, zv⟩ => ⟨_, ev, zv⟩)
  refine WP.mono_syms (WP.tablesDepth body H.tables depth) fun v ⟨⟨mN, ev, zv⟩, tv⟩ hs => ?_
  exact ⟨IC.of_encode H (Nat.le_refl _) ev tv hs False.elim, by rw [zv, Hybrid.hstate_zero], by simp⟩

/-- **The noise but `e[2]` and `ŝ` into `dk`**, after `G` and the first two pairs of an odd matrix. -/
theorem pre_odd {s₀ s : State} (hp : Pre P s₀) (hr : Noise.Room P) (h3 : P.k = 3)
    (hs : Impl.MlKem.AArch64.Kem16P.single P = true) (H : FInv P s₀ 4 3 s) (hx : XofK P s₀ s.mem)
    (depth : (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P).aarch64Depth ≤ 4) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P) s (IC P s₀ True 2 4 0) := by
  have hw := hp.wf
  obtain ⟨-, h9⟩ := lastIdx_facts h3
  obtain h2 : 2 ≤ P.k := by omega_using [h3]
  obtain body : WP isa (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P) s fun v => ∃ mN,
      EncodeInvW P s₀ 2 s.mem mN (s.gpr .x24) 4 P.k v ∧ XofK P s₀ mN := by
    unfold Impl.MlKem.AArch64.Kem16P.kgPre
    rw [hs, ite_eq_left rfl, List.append_nil]
    refine WPs.seqs (by simp [Impl.MlKem.AArch64.Kem16P.kgNoise, hs]) (WPs.append (WPs.mono
      (noiseK_odd (sha3 := sha3) hp hr h3 hs H) fun t ht => ?_))
    exact WPs.mono (encode_okW hp hr h2 ht.encode) fun u eu => ⟨_, eu, ht.xof hx⟩
  refine WP.mono_syms (WP.tablesDepth body H.tables depth) fun v ⟨⟨mN, ev, xv⟩, tv⟩ hs => ?_
  refine IC.of_encode H h2 ev tv hs fun _ => ⟨by omega_using [h9], xv.frame (by omega_using [h9]) ev.frame fun r hr' => ?_⟩
  rw [List.mem_singleton.mp hr']
  exact hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (.inl (by decide))

end VG.Proof.MlKem.AArch64.KeyGen

end

/-! ### `MlKem.AArch64.KgH.Matrix`, which this module and modules that import it used -/

section

/-! # The matrix with the rows of `t̂` between its pairs

`matrixRows_ok`: `Kem16P.kgMatrixRows`, from the interleaved invariant with
the first two pairs done (`Kem16P.kgPairP`, which absorb nothing,
`rowsBy_two`) to the whole matrix, every row and the blocks `hashedBy (k² / 2)`
of `ek`. Pair `p` starts after `2 p` entries, `rowsBy p` rows and
`hashedBy p` blocks; it absorbs only blocks the rows before it encoded
(`hashed_le`), and the rows after it use only entries it or its predecessors
sampled. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Impl.MlKem.AArch64.Kem16 (rowsBy hashedBy kgRows kgPair)

variable {P : KemLay}

theorem rowsBy_mono (P : KemLay) (p : Nat) : rowsBy P p ≤ rowsBy P (p + 1) := by
  simp only [rowsBy]
  have := Nat.div_le_div_right (c := P.k) (show 2 * p ≤ 2 * (p + 1) by omega_using [])
  omega_using [this]

/-- The first `rowsBy p` rows use only the first `2 p` entries. -/
theorem rowsBy_mul (P : KemLay) (p : Nat) : P.k * rowsBy P p ≤ 2 * p := by
  simp only [rowsBy]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) (Nat.mul_div_le _ _)

theorem rowsBy_le (P : KemLay) (p : Nat) : rowsBy P p ≤ P.k := Nat.min_le_left _ _

/-- The blocks absorbed before pair `p` are among those the rows before it encoded. -/
theorem hashed_le (P : KemLay) : ∀ p, 136 * hashedBy P p ≤ 384 * rowsBy P p
  | 0 => by simp [hashedBy]
  | p + 1 => by
    have ih := hashed_le P p
    have hm := rowsBy_mono P p
    have hA : hashedBy P p ≤ 384 * rowsBy P p / 136 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega_using [ih])
    have hB : 136 * (384 * rowsBy P p / 136) ≤ 384 * rowsBy P p := Nat.mul_div_le _ _
    simp only [hashedBy]
    have := Nat.min_le_right 3 (384 * rowsBy P p / 136 - hashedBy P p)
    omega_using [ih, hm]

theorem hashed_succ (P : KemLay) (p : Nat) :
    hashedBy P (p + 1) = hashedBy P p + (hashedBy P (p + 1) - hashedBy P p) := by
  simp only [hashedBy]; omega_using []

/-- `n` steps, each a list of programs, by an invariant `I i` before step `i`. -/
theorem wps_flatMap_range {f : Nat → List (Prog isa)} {I : Nat → State → Prop} :
    ∀ {n : Nat}, (∀ i < n, ∀ s, I i s → WPs (f i) s (I (i + 1))) →
      ∀ {s : State}, I 0 s → WPs ((List.range n).flatMap f) s (I n)
  | 0, _, _, h => h
  | n + 1, hf, _, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact WPs.append (WPs.mono (wps_flatMap_range (fun i hi => hf i (by omega_using [hi])) h)
      fun s' h' => hf n (by omega_using []) s' h')

/-- Rows `a` to `a + d - 1` of `t̂`, once the matrix holds their entries. -/
theorem rows_ok {s₀ : State} (hp : Pre P s₀) (hr : Noise.Room P) {n h : Nat} :
    ∀ (d a : Nat), a + d ≤ P.k → P.k * (a + d) ≤ n → ∀ {s : State}, IL P s₀ n a h s →
      WPs (kgRows P a (a + d)) s (IL P s₀ n (a + d) h)
  | 0, a, _, _, _, H => by
    simp only [kgRows, Nat.add_zero, Nat.sub_self, List.range'_zero, List.map_nil, WPs]
    exact H
  | d + 1, a, hd, hn, s, H => by
    have e : kgRows P a (a + (d + 1)) = Kem16.kgRow P a :: kgRows P (a + 1) (a + 1 + d) := by
      simp only [kgRows, show a + (d + 1) - a = d + 1 by omega_using [], show a + 1 + d - (a + 1) = d by omega_using [],
        List.range'_succ, List.map_cons]
    rw [e]
    refine WPs.cons (WP.mono (row_step hp hr (by omega_using [hd])
      (Nat.le_trans (Nat.mul_le_mul_left _ (by omega_using [])) hn) H) fun t ht => ?_)
    have e2 : a + 1 + d = a + (d + 1) := by omega_using []
    have r := rows_ok hp hr d (a + 1) (by omega_using [hd]) (by rw [e2]; exact hn) ht
    exact WPs.mono r fun u hu => by rwa [e2] at hu

/-- Pair `p` of the matrix and the rows of `t̂` it completes. -/
theorem pairRows_ok {s₀ : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (hr : Noise.Room P) {p : Nat}
    (hp' : p < P.k * P.k / 2) {s : State} (Hs : IL P s₀ (2 * p) (rowsBy P p) (hashedBy P p) s) :
    WPs (kgPair sha3 P p :: kgRows P (rowsBy P p) (rowsBy P (p + 1))) s
      (IL P s₀ (2 * (p + 1)) (rowsBy P (p + 1)) (hashedBy P (p + 1))) := by
  have hw := hp.wf
  have hf := hw.facts
  have hek : 384 * P.k < P.ekLen := by simp only [KemLay.ekLen]; omega_using []
  have hmono := rowsBy_mono P p
  have hle := rowsBy_le P (p + 1)
  have h2 := hashed_le P (p + 1)
  have hrk := rowsBy_le P p
  refine WPs.cons (WP.mono (pair_step (sha3 := sha3) hp hk hr (p := p) (r := rowsBy P p) (h := hashedBy P p)
    (m := hashedBy P (p + 1) - hashedBy P p) False.elim (by omega_using [hp'])
    (by simp only [hashedBy]; omega_using []) (fun k hk' => ?_) ?_ Hs) fun t ht => ?_)
  · have := Nat.mul_le_mul_left 384 hrk
    have h3 := hashed_le P (p + 1)
    simp only [hashedBy] at h3 hk' ⊢
    have : 136 * (384 * rowsBy P p / 136) ≤ 384 * rowsBy P p := Nat.mul_div_le _ _
    omega_using [hek, hmono, hle, hk']
  · rw [← hashed_succ]
    have hA : hashedBy P p ≤ 384 * rowsBy P p / 136 :=
      (Nat.le_div_iff_mul_le (by decide)).2 (by have := hashed_le P p; omega_using [this])
    have hB : 136 * (384 * rowsBy P p / 136) ≤ 384 * rowsBy P p := Nat.mul_div_le _ _
    simp only [hashedBy]
    have := Nat.min_le_right 3 (384 * rowsBy P p / 136 - hashedBy P p)
    omega_using [hA]
  · rw [← hashed_succ] at ht
    have r := rows_ok hp hr (n := 2 * p + 2) (rowsBy P (p + 1) - rowsBy P p) (rowsBy P p) (by omega_using [hmono, hle])
      (by rw [Nat.add_sub_cancel' hmono]; exact Nat.le_trans (rowsBy_mul P (p + 1)) (by omega_using [])) ht
    rw [Nat.add_sub_cancel' hmono] at r
    exact r

/-- No row is complete, and no block of `ek` absorbed, before the third pair. -/
theorem rowsBy_two (hk3 : 3 ≤ P.k) : rowsBy P 1 = 0 ∧ hashedBy P 2 = 0 := by
  have r1 : rowsBy P 1 = 0 := by
    simp only [rowsBy, Nat.mul_one, Nat.div_eq_of_lt (show 2 < P.k by omega_using [hk3]), Nat.min_zero]
  refine ⟨r1, ?_⟩
  simp only [hashedBy, r1, show rowsBy P 0 = 0 by simp [rowsBy]]
  rfl

/-- **The matrix after its first two pairs, and the rows of `t̂`.** -/
theorem matrixRows_ok {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (hr : Noise.Room P)
    (hk3 : 3 ≤ P.k) (hs : Impl.MlKem.AArch64.Kem16P.single P = false) (H : IL P s₀ 4 0 0 s) :
    WPs (Impl.MlKem.AArch64.Kem16P.kgMatrixRows sha3 P) s
      (IL P s₀ (P.k * P.k) P.k (hashedBy P (P.k * P.k / 2))) := by
  have hw := hp.wf
  have hf := hw.facts
  have hkk := Nat.mul_le_mul hk3 hk3
  have h2 := (rowsBy_two (P := P) hk3).2
  obtain he : P.k * P.k % 2 ≠ 1 := of_decide_eq_false hs
  have first := rows_ok hp hr (n := 4) (h := 0) (rowsBy P 2) 0 (by have := rowsBy_le P 2; omega_using [this])
    (by rw [Nat.zero_add]; exact rowsBy_mul P 2) H
  rw [Nat.zero_add] at first
  unfold Impl.MlKem.AArch64.Kem16P.kgMatrixRows Impl.MlKem.AArch64.Kem16P.pairs
  rw [hs, ite_eq_right Bool.false_ne_true]
  refine WPs.append (WPs.mono first fun t ht => WPs.mono (wps_flatMap_range (n := P.k * P.k / 2 - 2)
    (I := fun q s => IL P s₀ (2 * (q + 2)) (rowsBy P (q + 2)) (hashedBy P (q + 2)) s)
    (f := fun q => kgPair sha3 P (q + 2) :: kgRows P (rowsBy P (q + 2)) (rowsBy P (q + 3)))
    (fun q hq s Hs => pairRows_ok hp hk hr (p := q + 2) (by omega_using [hq]) Hs)
    (show IL P s₀ 4 (rowsBy P 2) (hashedBy P 2) t by rw [h2]; exact ht)) fun u hu => ?_)
  have e2 : P.k * P.k / 2 - 2 + 2 = P.k * P.k / 2 := by omega_using [hkk]
  have e : 2 * (P.k * P.k / 2) = P.k * P.k := by omega_using [he]
  have er : rowsBy P (P.k * P.k / 2) = P.k := by
    simp only [rowsBy, e, Nat.mul_div_cancel_left _ (show 0 < P.k by omega_using [hk3]), Nat.min_self]
  rw [e2, e, er] at hu
  exact hu

/-- `e[2]` from its PRF output, after the third pair of an odd matrix. -/
theorem out5_step {s₀ s : State} (hp : Pre P s₀) (hr : Noise.Room P) (h3 : P.k = 3)
    (H : IC P s₀ True 2 6 1 s) (hprf : PrfK P s₀ s.mem 5)
    (hh : Spec.Sha3.stateAt s.mem (kA s₀ 3) = Hybrid.hstate (Spec.Sha3.bytesAt s.mem (kA s₀ 1) P.ekLen) 2 (Hybrid.dB (Kem16.kgSrc P))) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgOut P 5) s (ILG P s₀ True 6 1 2) := by
  have hw := hp.wf
  have kb := H.b.kb
  obtain ⟨-, h9⟩ := lastIdx_facts h3
  obtain h5 : 5 < 2 * P.k := by omega_using [h3]
  refine WP.mono (kgOut_ok hp hr kb H.tables.transforms (by decide) h5) fun t ⟨kt, fr, xt, sy, pt⟩ => ?_
  obtain ⟨tN, tS, tB, tH⟩ := out_far hw hr h5
  obtain eo : Noise.outOff P true 5 = Impl.MlKem.AArch64.Noise.noiseOff P 2 := by
    simp only [Noise.outOff, h3]; rfl
  have kl3 : kL P 3 = P.scl := rfl
  have sh : SH P = AH + 544 * (P.k * P.k) := rfl
  have tp : TP P = SH P + 544 * P.k + 544 := rfl
  obtain fT : Noise.outOff P true 5 + 544 ≤ kL P 3 := by omega_using [tS, kl3]
  obtain fN : KG.NS + 544 ≤ kL P 3 := by kl
  obtain c0 : 200 ≤ KG.NS ∧ KG.NS + 544 ≤ AH := by decide
  obtain rT := noise_regionK hp fT (by omega_using [tN]) (.inr tH) tB
  obtain rN := noise_regionK hp fN (Nat.le_refl _) (.inl (by decide)) (.inl (by omega_using [tp, sh, c0]))
  have two {p : Region → Prop} (h1 : p (R (kA s₀) 3 (Noise.outOff P true 5) 544)) (h2 : p (R (kA s₀) 3 KG.NS 544)) :
      ∀ r ∈ [R (kA s₀) 3 (Noise.outOff P true 5) 544, R (kA s₀) 3 KG.NS 544], p r := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact h1
    · exact h2
  have poly {o : Nat} (hf : o + 544 ≤ kL P 3) (hNo : KG.NS + 544 ≤ o)
      (ho : o + 544 ≤ Noise.outOff P true 5 ∨ Noise.outOff P true 5 + 544 ≤ o) :
      ∀ r ∈ [R (kA s₀) 3 (Noise.outOff P true 5) 544, R (kA s₀) 3 KG.NS 544], (R (kA s₀) 3 o 544).Disjoint r :=
    two (p := fun r => (R (kA s₀) 3 o 544).Disjoint r) (sdisjK hp hf fT ho) (sdisjK hp hf fN (.inr hNo))
  have farK {b' o l : Nat} (hb : b' < 3) (hf : o + l ≤ kL P b') :
      ∀ r ∈ [R (kA s₀) 3 (Noise.outOff P true 5) 544, R (kA s₀) 3 KG.NS 544], (R (kA s₀) b' o l).Disjoint r :=
    two (p := fun r => (R (kA s₀) b' o l).Disjoint r)
      (hp.args.rdisj (by omega_using [hb]) (by decide) hf fT (.inl (by omega_using [hb])))
      (hp.args.rdisj (by omega_using [hb]) (by decide) hf fN (.inl (by omega_using [hb])))
  obtain bt : BInvW P s₀ 6 t := H.b.of_c (CInvW.frame
    ⟨kb, H.b.rho, H.b.sig, rfl, H.le, fun e he => ⟨H.b.red e he, rfl⟩⟩ kt xt fr
      (two (p := fun r => (R (kA s₀) 3 SB 32).Disjoint r ∧ (R (kA s₀) 3 SG 32).Disjoint r ∧
        (R (kA s₀) 3 AH (544 * (P.k * P.k))).Disjoint r) rT.1 rN.1))
  obtain mat : ∀ r ∈ [R (kA s₀) 3 (Noise.outOff P true 5) 544, R (kA s₀) 3 KG.NS 544],
      (R (kA s₀) 3 AH (544 * (P.k * P.k))).Disjoint r :=
    two (p := fun r => (R (kA s₀) 3 AH (544 * (P.k * P.k))).Disjoint r) rT.1.2.2 rN.1.2.2
  have fs {j : Nat} (hj : j < P.k) : PolyIsNtt t.mem (kA s₀ 3 + BitVec.ofNat 64 (sOff P j)) (KPke.kgS P.params (dB s₀) j) := by
    obtain o := out_far hw hr (N := j) (by omega_using [hj])
    obtain l := Noise.outOff_order hw hr true (i := j) (j := 5) (by omega_using [hj, h3])
    simp only [Noise.outOff, hj, ite_true] at o l
    exact polyIsS_frame_poly fr (poly (by omega_using [o.2.1, kl3]) o.1 (.inl (by simpa only [Noise.outOff, ite_true] using l))) (H.sp j hj)
  refine ⟨⟨bt, fun j hj => fs hj, fun j hj => ?_, Nat.le_refl _, fun j hj => ?_, ?_, H.rn, H.le, H.rk, ?_,
    H.tstk.of sy (by rw [kt.sp, kb.sp]), fun _ => ⟨by omega_using [h9], (H.last trivial).2.frame (by omega_using [h9]) fr mat⟩⟩,
    ?_, by decide⟩
  · rcases (by omega_using [hj, h3] : j < 2 ∨ j = 2) with hj2 | rfl
    · obtain o := out_far hw hr (N := P.k + j) (by omega_using [hj])
      obtain l := Noise.outOff_order hw hr true (i := P.k + j) (j := 5) (by omega_using [hj2, h3])
      obtain eq : Noise.outOff P true (P.k + j) = Impl.MlKem.AArch64.Noise.noiseOff P j := by
        simp only [Noise.outOff, show ¬ P.k + j < P.k by omega_using [], ite_false, ite_true, Nat.add_sub_cancel_left]
      rw [eq] at o l
      exact polyIsS_frame_poly fr (poly (by omega_using [o.2.1, kl3]) o.1 (.inl l)) (H.errors j hj2)
    · rw [hprf, ← kgPoly_eq, eo] at pt
      simpa only [kgPoly, h3, Nat.reduceLT, ite_false, Nat.reduceSub] using pt
  · rw [bytesAt_frame fr (farK (by decide) (by kl)) (by decide)]
    exact H.dk j hj
  · refine IL.rowsDone_frame H.rn H.rows fr (fun e he r hr' => (mat r hr').sub_left ?_)
      fun i' hi' r hr' => ⟨farK (by decide) (by kl) r hr', farK (by decide) (by kl) r hr'⟩
    rw [show AR s₀ e = kA s₀ 3 + BitVec.ofNat 64 AH + BitVec.ofNat 64 (544 * e) by rw [ptr_add]]
    exact Offset.sub_base _ (by omega_using [he, h9])
  · exact H.tables.frame sy (by rw [kt.rd, kb.rd]) (by rw [kt.wr, kb.wr]) (by rw [kt.sp, kb.sp])
      (fr.sub (two (p := fun r => ∃ r' ∈ s.wr, Region.Sub r r')
        ⟨⟨kA s₀ 3, kL P 3⟩, by rw [kb.wr, hp.wr]; simp, R.sub fT⟩
        ⟨⟨kA s₀ 3, kL P 3⟩, by rw [kb.wr, hp.wr]; simp, R.sub fN⟩))
  · rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fr (by
      rw [stR_scratch]
      exact two (p := fun r => (R (kA s₀) 3 0 200).Disjoint r)
        (st_far hp (by decide) fT (.inr (by omega_using [tN, c0]))).symm
        (st_far hp (by decide) fN (.inr c0.1)).symm), hh]
    rw [show kA s₀ 1 = kA s₀ 1 + BitVec.ofNat 64 0 from (ptr_zero _).symm,
      bytesAt_frame (p := kA s₀ 1 + BitVec.ofNat 64 0) (len := P.ekLen) fr
        (farK (b' := 1) (o := 0) (l := kL P 1) (by decide) (by omega_using []))
        (by have := kL_le hw 1; simp only [kL] at this; omega_using [this])]

/-- The blocks absorbed before the last pairs of an odd matrix. -/
theorem hashed_odd (h3 : P.k = 3) : hashedBy P 3 = 2 ∧ hashedBy P 4 = 5 := by
  simp only [hashedBy, rowsBy, h3]; decide

/-- **An odd matrix after its first two pairs, and the rows of `t̂`.** -/
theorem matrixRows_odd {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (hr : Noise.Room P)
    (h3 : P.k = 3) (hs : Impl.MlKem.AArch64.Kem16P.single P = true) (H : IC P s₀ True 2 4 0 s) :
    WPs (Impl.MlKem.AArch64.Kem16P.kgMatrixRows sha3 P) s
      (IL P s₀ (P.k * P.k) P.k (hashedBy P (P.k * P.k / 2))) := by
  obtain ⟨-, h9⟩ := lastIdx_facts h3
  obtain ⟨b3, b4⟩ := hashed_odd h3
  obtain row0 := fun t ht => row_stepC hp hr (s := t) (L := True) (c := 2) (n := 4) (r := 0) (by decide) (by omega_using [h3]) ht
  obtain row1 := fun t ht => row_step hp hr (s := t) (L := True) (n := 6) (r := 1) (h := 2) (by omega_using [h3])
    (by omega_using [h3]) ht
  obtain pair := fun t ht => pair_step (sha3 := sha3) hp hk hr (s := t) (L := True) (p := 3) (r := 2) (h := 2) (m := 3)
    (fun _ => by omega_using [h9]) (by omega_using [h9]) (by decide)
    (fun k hk' => by simp only [KemLay.ekLen, h3]; omega_using [hk']) (by decide) ht
  obtain last := fun t ht => lastX_step (sha3 := sha3) (s := t) (r := 2) (h := 5) hp hr ht
  obtain row2 := fun t ht => row_step hp hr (s := t) (L := False) (n := P.k * P.k) (r := 2) (h := 5) (by omega_using [h3])
    (by rw [h3]) ht
  unfold Impl.MlKem.AArch64.Kem16P.kgMatrixRows kgPair
  rw [hs, ite_eq_left rfl, b3, b4, show P.k * P.k / 2 = 4 by rw [h9], b4]
  refine WPs.cons (WP.mono (row0 _ H) fun t₁ h₁ => ?_)
  refine WPs.cons (WP.mono (mix_step (sha3 := sha3) hp hk hr h3 h₁) fun t₂ h₂ => ?_)
  refine WPs.cons (WP.mono (out5_step hp hr h3 h₂.1 h₂.2.1 h₂.2.2) fun t₃ h₃ => ?_)
  refine WPs.cons (WP.mono (row1 _ h₃) fun t₄ h₄ => ?_)
  refine WPs.cons (WP.mono (pair _ h₄) fun t₅ h₅ => ?_)
  refine WPs.cons (WP.mono (last _ (by rw [h9]; exact h₅)) fun t₆ h₆ => ?_)
  refine WPs.single (WP.mono (row2 _ h₆) fun t₇ h₇ => ?_)
  rwa [show 2 + 1 = P.k by rw [h3]] at h₇

end VG.Proof.MlKem.AArch64.KeyGen

end

end

/-! ### `MlKem.AArch64.KgH.Tail`, which only this module used -/

section

/-! # The tail of the key generation hashing `ek` during the matrix

`tail_ok`: once every row of `t̂` is encoded and the third state has absorbed
the first `h` blocks of `ek`, `Kem16.kgTail`: `ρ` into both keys, each further
block of `ek` absorbed and permuted by `v`'s single-state permutation
(`block_step`), `H(ek)`, the first 32 bytes of the third state, and `z` into
`dk`, and the epilogue. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt keccakF)
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Hybrid (hstate)

variable {P : KemLay}

/-- `ek`, encoded. -/
abbrev ekK (P : KemLay) (s₀ : State) (mB : Mem) : List Byte := KPke.ekPKE P.params (aMW P s₀ mB) (dB s₀)

/-- After `ρ` and `b` blocks of `ek` in the third state. -/
structure TT (P : KemLay) (s₀ : State) (mB : Mem) (v : BitVec 64) (b : Nat) (s : State) : Prop where
  kb : KB P s₀ s
  e : EndInvW P s₀ mB v (P.k * P.k) s
  hash : stateAt s.mem (kA s₀ 3) = hstate (ekK P s₀ mB) b (Hybrid.dB (Kem16.kgSrc P))

/-- A step that writes only registers but `x24` keeps it. -/
theorem TT.reg {s₀ s s' : State} {mB : Mem} {v : BitVec 64} {b : Nat} (hp : Pre P s₀) (h : TT P s₀ mB v b s)
    (hk : KB P s₀ s') (hm : s'.mem = s.mem) (hx : s'.gpr .x24 = s.gpr .x24) : TT P s₀ mB v b s' :=
  ⟨hk, h.e.frame hp hk hx (W := []) (by rw [hm]; exact Frame.refl _ _) (fun _ h => by cases h), by rw [hm]; exact h.hash⟩

theorem TT.ek {s₀ s : State} {mB : Mem} {v : BitVec 64} {b : Nat} (h : TT P s₀ mB v b s) :
    bytesAt s.mem (kA s₀ 1) P.ekLen = ekK P s₀ mB :=
  ek_at (T := tVW P s₀ mB) (ρ := rhoK P s₀) (fun i hi => (h.e.tl.ek i hi).1) h.e.rek

/-- The third state and the permutation's working space. -/
theorem st_wk_far {s₀ : State} (hp : Pre P s₀) {o l : Nat} (f : o + l ≤ 840) :
    Far P s₀ (R (kA s₀) 3 o l) := by
  have hw := hp.wf
  exact far_R hp (by decide) (by simp only [kL]; lom) (fun _ => .inl f) (by decide) (fun h => absurd h (by decide))

/-- The stack below `sp` the permutation uses is `Far`. -/
theorem far_stk {s₀ : State} (hp : Pre P s₀) : Far P s₀ (below s₀.sp 64) := by
  have hw := hp.wf
  exact ⟨⟨below_R hp (by decide) (by kl), below_R hp (by decide) (by kl), below_R hp (by decide) (by kl),
    below_R hp (by decide) (by kl), below_R hp (by decide) (by kl)⟩,
    below_R hp (by decide) (by kl), below_R hp (by decide) (by kl)⟩

/-- **One more block of `ek`**, absorbed and permuted. -/
theorem block_step (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P s₀)
    {mB : Mem} {vv : BitVec 64} {b : Nat} (hb : 136 * b < P.ekLen) (H : TT P s₀ mB vv b s)
    (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (.seq (.block (Hybrid.absorbBlock (Kem16.kgSrc P) b)) (Kem16.kgPerm v.callee)) s
      fun w => TT P s₀ mB vv (b + 1) w ∧ Proof.Sha3.AArch64.D8 v.callee.name w := by
  have hw := hp.wf
  obtain hsv : 200 ≤ SV P := by lom
  have kb := H.kb
  obtain ek : (⟨kA s₀ 1, (Kem16.kgSrc P).len⟩ : Region) = R (kA s₀) 1 0 (kL P 1) := ekR s₀
  obtain fS : 0 + 200 ≤ kL P 3 := by
    show 0 + 200 ≤ P.scl; omega_using [hw.facts.2.2.2.2.2.2.2.2.1]
  obtain fE : 0 + kL P 1 ≤ kL P 1 := by omega_using []
  refine WP.seq (WP.mono_syms (Hybrid.absorbBlock_ok (Kem16.kgSrc P) (srcOkK hw)
    (by show s.gpr .x26 + BitVec.ofNat 64 0 = kA s₀ 1; rw [kb.x26, ptr_zero]) kb.x27 hb H.ek H.hash
    (by rw [ek]; exact cov_r hp kb (b := 1) (o := 0) (l := kL P 1) (by decide) fE)
    (by rw [stR_scratch]; exact cov_w hp kb (b := 3) (o := 0) (l := 200) (by decide) fS)
    (by rw [stR_scratch, ek]
        exact hp.args.rdisj (b₁ := 3) (o₁ := 0) (l₁ := 200) (b₂ := 1) (o₂ := 0) (l₂ := kL P 1)
          (by decide) (by decide) fS fE (.inl (by decide)))) fun t ⟨kt, ft, st⟩ ty => ?_)
  have dt : Proof.Sha3.AArch64.D8 v.callee.name t := hd.of kt.vcs ty
  rw [stR_scratch] at ft
  obtain kbt := kb.frame kt ft (by decide) fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨(st_far hp (b := 3) (o := SV P) (l := 48) (by decide) hp.sv (.inr hsv)),
      (st_far hp (by decide) (by kl) (.inl (by decide)))⟩
  obtain et := H.e.frame hp kbt (kt.get .x24) ft fun r hr => by
    rw [List.mem_singleton.mp hr]; exact st_wk_far hp (by decide)
  refine WP.mono_syms (FixedHash.permute_ok v (hsetup hp kbt (rate := 136) (by decide))
    ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩ dt) fun w ⟨kw, sw⟩ wy => ?_
  obtain e3 : STr .x27 KG.ST t = R (kA s₀) 3 0 200 := by simp only [STr, R, kbt.x27, KG.ST]
  obtain e4 : (⟨t.gpr .x27 + BitVec.ofNat 64 KG.WK, 512⟩ : Region) = R (kA s₀) 3 KG.WK 512 := by
    simp only [R, kbt.x27]
  rw [e3, e4] at kw
  obtain far : ∀ r ∈ [R (kA s₀) 3 0 200, R (kA s₀) 3 KG.WK 512, below t.sp 64], Far P s₀ r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact st_wk_far hp (by decide)
    · exact st_wk_far hp (by decide)
    · rw [kbt.sp]; exact far_stk hp
  obtain kbw := kbt.call kw fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(st_far hp (b := 3) (o := SV P) (l := 48) (by decide) hp.sv (.inr hsv)),
        (st_far hp (by decide) (by kl) (.inl (by decide)))⟩
    · exact ⟨hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (.inr (.inr (by lom))),
        hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (.inl (by decide))⟩
    · rw [kbt.sp]; exact kb_below hp
  refine ⟨⟨kbw, et.frame hp kbw (kw.cs .x24 (by decide) (by decide)) kw.frame far, ?_⟩, dt.of kw.vcs wy⟩
  rw [kbt.x27, show KG.ST = 0 from rfl, ptr_zero] at sw
  rw [sw, ← st]

/-- Blocks `b` to `b + d - 1` of `ek`. -/
theorem blocks_ok (v : Proof.Sha3.AArch64.Permutation) {s₀ : State} (hp : Pre P s₀) {mB : Mem}
    {vv : BitVec 64} : ∀ (d b : Nat), b + d ≤ Hybrid.blocks (Kem16.kgSrc P) → ∀ {s : State},
      TT P s₀ mB vv b s → Proof.Sha3.AArch64.D8 v.callee.name s →
      WPs ((List.range' b d).map fun b => .seq (.block (Hybrid.absorbBlock (Kem16.kgSrc P) b))
        (Kem16.kgPerm v.callee)) s fun t => TT P s₀ mB vv (b + d) t ∧ Proof.Sha3.AArch64.D8 v.callee.name t
  | 0, b, _, s, H, d8 => by simpa only [List.range'_zero, List.map_nil, WPs, Nat.add_zero] using And.intro H d8
  | d + 1, b, hd, s, H, d8 => by
    have hw := hp.wf
    have hf := hw.facts
    obtain hb : 136 * b < P.ekLen := by
      simp only [Hybrid.blocks, Kem16.kgSrc, KemLay.ekLen] at hd ⊢
      have := Nat.lt_succ_iff.mp (show b < (384 * P.k + 32) / 136 + 1 by omega_using [hd])
      have := (Nat.le_div_iff_mul_le (by decide)).1 this
      omega_using [hd, hf]
    rw [List.range'_succ, List.map_cons]
    refine WPs.cons (WP.mono (block_step v hp hb H d8) fun t ht => ?_)
    obtain r := blocks_ok v hp d (b + 1) (by omega_using [hd]) ht.1 ht.2
    rwa [show b + 1 + d = b + (d + 1) by omega_using []] at r

/-- After `H(ek)` and `z` into `dk`, before the epilogue: both keys written,
and `Â` in `scratch` as it was at `mB`. -/
structure Copied (P : KemLay) (s₀ : State) (mB : Mem) (v : BitVec 64) (s : State) : Prop where
  kb : KB P s₀ s
  tl : TLW P s₀ mB v (P.k * P.k) P.k s
  ek : bytesAt s.mem (kA s₀ 1) P.ekLen = ekK P s₀ mB
  dk : bytesAt s.mem (kA s₀ 2) P.dkLen = KPke.dkPKE P.params (dB s₀) ++
      ekK P s₀ mB ++ H (ekK P s₀ mB) ++ zB s₀

/-- `H(ek)` and `z` into `dk`. -/
theorem fin_ok {s₀ s : State} (hp : Pre P s₀) {mB : Mem} {vv : BitVec 64}
    (HT : TT P s₀ mB vv (Hybrid.blocks (Kem16.kgSrc P)) s) (h10 : s.gpr .x10 = kA s₀ 2) :
    WP isa (.block (Kem16.kgFin P)) s (Copied P s₀ mB vv) := by
  have hw := hp.wf
  have kb := HT.kb
  obtain hfull : stateAt s.mem (kA s₀ 3) = Spec.Sha3.absorb 136 (Spec.Sha3.pad 136 (BitVec.ofNat 8 6) (ekK P s₀ mB)) := by
    rw [HT.hash]
    apply Hybrid.hstate_done
    rw [← HT.ek, VG.Proof.MlKem.bytesAt_length]
    simp only [Hybrid.blocks, Kem16.kgSrc]
    omega_using []
  unfold Kem16.kgFin
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok (S := kA s₀ 3) (D := kA s₀ 2) (so := KG.ST) (dO := 768 * P.k + 32) (by decide) (by decide)
    (by decide) (by lom) (hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (by kl))
    kb.x27 h10 (cov_r hp kb (b := 3) (by decide) (by kl))
    (cov_w hp kb (b := 2) (by decide) (by kl))) fun s₂ ⟨k₂, f₂, b₂⟩ => ?_
  obtain kb₂ := kb.frame k₂ f₂ (by decide) fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact kb_disj hp (b := 2) (o := 768 * P.k + 32) (l := 32) (by decide) (by kl) (.inl (by decide)) (by decide)
  obtain h₂ := HT.e.frame hp kb₂ (k₂.get .x24) f₂ fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact far_R hp (by decide) (by kl) (by kl) (by decide) (by kl)
  obtain hh₂ : bytesAt s₂.mem (kA s₀ 2 + BitVec.ofNat 64 (768 * P.k + 32)) 32 = H (ekK P s₀ mB) := by
    rw [b₂, show KG.ST = 0 from rfl, ptr_zero, H_eq, Hybrid.bytesAt_squeeze, hfull]; rfl
  refine WP.mono (copy_ok (S := kA s₀ 0) (D := kA s₀ 2) (so := 32) (dO := 768 * P.k + 64) (by decide) (by decide)
    (by decide) (by lom) (hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (by kl))
    kb₂.x25 (by rw [k₂.get .x10 (by decide), h10]) (cov_r hp kb₂ (b := 0) (by decide) (by kl))
    (cov_w hp kb₂ (b := 2) (by decide) (by kl))) fun s₃ ⟨k₃, f₃, b₃⟩ => ?_
  obtain kb₃ := kb₂.frame k₃ f₃ (by decide) fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact kb_disj hp (b := 2) (o := 768 * P.k + 64) (l := 32) (by decide) (by kl) (.inl (by decide)) (by decide)
  obtain far₃ : ∀ r ∈ [R (kA s₀) 2 (768 * P.k + 64) 32], Far P s₀ r := fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact far_R hp (by decide) (by kl) (by kl) (by decide) (by kl)
  obtain h₃ := h₂.frame hp kb₃ (k₃.get .x24) f₃ far₃
  obtain hh₃ : bytesAt s₃.mem (kA s₀ 2 + BitVec.ofNat 64 (768 * P.k + 32)) 32 = H (ekK P s₀ mB) := by
    rw [bytesAt_frame f₃ (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (by kl)) (by decide)]
    exact hh₂
  obtain z₃ : bytesAt s₃.mem (kA s₀ 2 + BitVec.ofNat 64 (768 * P.k + 64)) 32 = zB s₀ := by rw [b₃]; exact kb₂.z
  obtain ek₃ : bytesAt s₃.mem (kA s₀ 1) P.ekLen = ekK P s₀ mB :=
    ek_at (T := tVW P s₀ mB) (ρ := rhoK P s₀) (fun i hi => (h₃.tl.ek i hi).1) h₃.rek
  obtain dk₃ : bytesAt s₃.mem (kA s₀ 2) P.dkLen = KPke.dkPKE P.params (dB s₀) ++
      ekK P s₀ mB ++ H (ekK P s₀ mB) ++ zB s₀ :=
    dk_at (cat_at (T := KPke.kgS P.params (dB s₀)) fun j hj => h₃.tl.dk j hj)
      (ek_at (T := tVW P s₀ mB) (ρ := rhoK P s₀) (fun i hi => by rw [ptr_add]; exact (h₃.tl.ek i hi).2)
        (by rw [ptr_add, show 384 * P.k + 384 * P.k = 768 * P.k by omega_using []]; exact h₃.rdk)) hh₃ z₃
  exact ⟨kb₃, h₃.tl, ek₃, dk₃⟩

/-- The epilogue, after `fin_ok`. -/
theorem epi_ok {s₀ s : State} (hp : Pre P s₀) {mB : Mem} {vv : BitVec 64} (H : Copied P s₀ mB vv s) :
    WP isa (.block (Kem16.kgEpi P)) s (DoneW P s₀ mB vv) :=
  WP.mono (restore_ok hp H.kb) fun s' ⟨abi, x0, hm⟩ =>
    ⟨abi, by rw [x0, H.tl.c.x24], by rw [hm]; exact H.ek, by rw [hm]; exact H.dk⟩

/-- `dk` into `x10`, `H(ek)` and `z` into `dk`, and the epilogue. -/
theorem final_ok {s₀ s : State} (hp : Pre P s₀) {mB : Mem} {vv : BitVec 64}
    (HT : TT P s₀ mB vv (Hybrid.blocks (Kem16.kgSrc P)) s) :
    WPs [Kem16.dkTo10 P, .block (Kem16.kgFin P ++ Kem16.kgEpi P)] s (DoneW P s₀ mB vv) := by
  simp only [WPs]
  unfold Kem16.dkTo10
  refine ldDK_ok hp HT.kb (t := .x10) (by decide) (is := []) fun s' kb' o' e' => wp_nil ?_
  rw [WP.block_append_iff]
  exact WP.mono (fin_ok hp (HT.reg hp kb' o'.mem (o'.get .x24 (by decide))) e') fun _ h => epi_ok hp h

/-- **The tail** up to `fin`, once every row is encoded and the matrix has
absorbed its blocks of `ek`: `fin` runs once `ek` is hashed. -/
theorem tail_okWith (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P s₀)
    (H : IL P s₀ (P.k * P.k) P.k (Kem16.hashedBy P (P.k * P.k / 2)) s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s)
    {fin : List (Prog isa)} {Q : State → Prop}
    (hfin : ∀ u, TT P s₀ s.mem (s.gpr .x24) (Hybrid.blocks (Kem16.kgSrc P)) u → WPs fin u Q) :
    WP isa (Kem16.kgTailWith v.callee P fin) s Q := by
  have hw := hp.wf
  have hf := hw.facts
  have kb := H.b.kb
  have hh := H.hr
  obtain hle : 136 * Kem16.hashedBy P (P.k * P.k / 2) ≤ P.ekLen := by
    simp only [KemLay.ekLen]; omega_using [hh]
  obtain tl : TLW P s₀ s.mem (s.gpr .x24) (P.k * P.k) P.k s :=
    ⟨⟨kb, H.b.rho, H.b.sig, rfl, Nat.le_refl _, fun e he => ⟨H.b.red e he, rfl⟩⟩, H.sp, H.dk, H.rows⟩
  unfold Kem16.kgTailWith
  refine WPs.seqs (by simp) (WPs.append (WPs.append ?_))
  refine WP.mono_syms (rho_okW hp tl) fun _ ha ya => WP.mono_syms ha fun s₁ hc yc => ?_
  obtain ⟨kb₁, e₁, f₁⟩ := hc
  obtain y₁ := yc.trans ya
  simp only [WPs]
  obtain ek₁ : bytesAt s₁.mem (kA s₀ 1) P.ekLen = ekK P s₀ s.mem :=
    ek_at (T := tVW P s₀ s.mem) (ρ := rhoK P s₀) (fun i hi => (e₁.tl.ek i hi).1) e₁.rek
  obtain hs₁ : stateAt s₁.mem (kA s₀ 3) = hstate (ekK P s₀ s.mem) (Kem16.hashedBy P (P.k * P.k / 2))
      (Hybrid.dB (Kem16.kgSrc P)) := by
    rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame f₁ (fun r hr => by
      rw [stR_scratch]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (st_far hp (by decide) (by kl) (.inl (by decide))).symm
      · exact (st_far hp (by decide) (by kl) (.inl (by decide))).symm), H.hash, ← ek₁]
    refine hstate_prefix hle ?_
    obtain e1 : kA s₀ 1 = kA s₀ 1 + BitVec.ofNat 64 0 := (ptr_zero _).symm
    rw [e1, bytesAt_frame f₁ (fun q hq => ?_) (by have := kL_le hw 1; simp only [kL] at this; omega_using [hf, hh])]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hp.args.rdisj (b₁ := 1) (o₁ := 0) (l₁ := 136 * Kem16.hashedBy P (P.k * P.k / 2)) (by decide) (by decide)
        (by simp only [kL]; omega_using [hle]) (by kl) (.inr (.inl (by omega_using [hh])))
    · exact hp.args.rdisj (b₁ := 1) (o₁ := 0) (by decide) (by decide) (by simp only [kL]; omega_using [hle]) (by kl)
        (.inl (by decide))
  obtain hb : Kem16.hashedBy P (P.k * P.k / 2) ≤ Hybrid.blocks (Kem16.kgSrc P) := by
    simp only [Hybrid.blocks, Kem16.kgSrc]
    have := (Nat.le_div_iff_mul_le (k := 136) (by decide)).2
      (show Kem16.hashedBy P (P.k * P.k / 2) * 136 ≤ P.ekLen by omega_using [hle])
    omega_using [hle]
  obtain r := blocks_ok v hp (Hybrid.blocks (Kem16.kgSrc P) - Kem16.hashedBy P (P.k * P.k / 2))
    (Kem16.hashedBy P (P.k * P.k / 2)) (by omega_using [hb]) (s := s₁) ⟨kb₁, e₁, hs₁⟩
    (hd.of (fun r hr => by rw [kb₁.vcs r hr, kb.vcs r hr]) y₁)
  rw [Nat.add_sub_cancel' hb] at r
  exact WPs.mono r fun u hu => hfin u hu.1

/-- **The tail**, once every row is encoded and the matrix has absorbed its blocks of `ek`. -/
theorem tail_ok (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P s₀)
    (H : IL P s₀ (P.k * P.k) P.k (Kem16.hashedBy P (P.k * P.k / 2)) s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Kem16.kgTail v.callee P) s (DoneW P s₀ s.mem (s.gpr .x24)) :=
  tail_okWith v hp H hd fun _ hu => final_ok hp hu

end VG.Proof.MlKem.AArch64.KeyGen

end

end


/-! # The key generation hashing `ek` during the matrix is correct

`using_correctP`: `G` (`a_using_ok`), the first two pairs of the matrix
computing the first PRF outputs (`first_step`), the noise, `ŝ` and the
all-zero third state (`pre_ok`), the rest of the matrix with the rows of `t̂`
between its pairs (`matrixRows_ok`), and the tail (`tail_ok`). -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem.AArch64.Hybrid (TStk)

variable {P : KemLay}

theorem matrixRows_ne_nil (P : KemLay) (hk3 : 3 ≤ P.k) : Impl.MlKem.AArch64.Kem16P.kgMatrixRows sha3 P ≠ [] := by
  intro h
  unfold Impl.MlKem.AArch64.Kem16P.kgMatrixRows Impl.MlKem.AArch64.Kem16P.pairs at h
  split at h
  · exact List.cons_ne_nil _ _ h
  obtain h2 := (List.append_eq_nil_iff.mp h).2
  obtain hp : 0 < P.k * P.k / 2 - 2 := by
    have := Nat.mul_le_mul hk3 hk3
    omega_using [this]
  exact List.cons_ne_nil _ _ (List.flatMap_eq_nil_iff.mp h2 0 (List.mem_range.mpr hp))

/-- Only ML-KEM-768's matrix is odd, of those with three rows or more. -/
theorem three_of_single (hw : P.Wf) (hk3 : 3 ≤ P.k) (hs : Impl.MlKem.AArch64.Kem16P.single P = true) : P.k = 3 := by
  obtain ho : P.k * P.k % 2 = 1 := of_decide_eq_true hs
  have h16 : P.k * P.k ≤ 16 := hw.facts.2.2.1
  rcases (by omega_using [hk3] : P.k = 3 ∨ P.k = 4 ∨ 5 ≤ P.k) with h | h | h
  · exact h
  · rw [h] at ho; exact absurd ho (by decide)
  · have := Nat.mul_le_mul h h
    omega_using [this, h16]

/-- **After `G` and the first pair**: the second pair, the noise, `ŝ` into `dk`, and the rest of the matrix
with the rows of `t̂`. -/
theorem middle_ok {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (hr : Noise.Room P) (hk3 : 3 ≤ P.k)
    (depthP : (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P).aarch64Depth ≤ 4) (H : FInv P s₀ 2 3 s) :
    WPs [Impl.MlKem.AArch64.Kem16P.kgPair1 sha3 P, Impl.MlKem.AArch64.Kem16P.kgPre sha3 P,
      Impl.MlKem.AArch64.seqs (Impl.MlKem.AArch64.Kem16P.kgMatrixRows sha3 P)] s
      (IL P s₀ (P.k * P.k) P.k (Kem16.hashedBy P (P.k * P.k / 2))) := by
  unfold Impl.MlKem.AArch64.Kem16P.kgPair1
  cases hs : Impl.MlKem.AArch64.Kem16P.single P
  · rw [ite_eq_right Bool.false_ne_true]
    refine WPs.cons (WP.mono (first_step (sha3 := sha3) hp hk (p := 1) (by decide) hk3 H) fun s₂ h₂ => ?_)
    refine WPs.cons (WP.mono (pre_ok (sha3 := sha3) hp hr hk3 hs h₂ depthP) fun s₃ h₃ => ?_)
    exact WPs.single (WPs.seqs (matrixRows_ne_nil (sha3 := sha3) P hk3) (matrixRows_ok (sha3 := sha3) hp hk hr hk3 hs h₃))
  · obtain h3 := three_of_single hp.wf hk3 hs
    rw [ite_eq_left rfl]
    refine WPs.cons (WP.mono (xof_step (sha3 := sha3) hp hk h3 H) fun s₂ ⟨h₂, x₂⟩ => ?_)
    refine WPs.cons (WP.mono (pre_odd (sha3 := sha3) hp hr h3 hs h₂ x₂ depthP) fun s₃ h₃ => ?_)
    exact WPs.single (WPs.seqs (matrixRows_ne_nil (sha3 := sha3) P hk3) (matrixRows_odd (sha3 := sha3) hp hk hr h3 hs h₃))

/-- **The key generation up to its tail**, which runs once every row is
encoded and the matrix has absorbed its blocks of `ek`. -/
theorem using_correctWith (v : Proof.Sha3.AArch64.Permutation) (hash : FixedHash.HashFn)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 ST WK 72 6
      [⟨.x25,0,32⟩,⟨.x27,BK,1⟩] [⟨.x27,SB,32⟩,⟨.x27,SG,32⟩])
    {s₀ : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (hr : Noise.Room P) (hk3 : 3 ≤ P.k) (tables : Tables s₀)
    (ts : TStk s₀) (depthA : (FixedHashCallers.kgAUsing hash P).aarch64Depth ≤ 4)
    (depthP : (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P).aarch64Depth ≤ 4) (hd : Proof.Sha3.AArch64.D8 v.callee.name s₀)
    {tl : Prog isa} {Q : State → Prop}
    (htl : ∀ s, IL P s₀ (P.k * P.k) P.k (Kem16.hashedBy P (P.k * P.k / 2)) s →
      Proof.Sha3.AArch64.D8 v.callee.name s → WP isa tl s Q) :
    WP isa (Impl.MlKem.AArch64.Kem16P.keyGenWith sha3 hash P tl) s₀ Q := by
  unfold Impl.MlKem.AArch64.Kem16P.keyGenWith
  refine WPs.seqs (by simp) ?_
  refine WPs.cons (WP.mono_syms (WP.tablesDepth (a_using_ok hash hG hp hd) tables depthA) fun sA ⟨hA, ta⟩ hs => ?_)
  refine WPs.cons (WP.mono_syms (first_step (sha3 := sha3) hp hk (p := 0) (by decide) hk3
    (FInv.zero hA ta (ts.of hs hA.kb.sp))) fun s₁ h₁ y₁ => ?_)
  refine WPs.cons (WP.mono_syms (middle_ok (sha3 := sha3) hp hk hr hk3 depthP h₁) fun s₂ h₂ y₂ => ?_)
  refine WPs.cons (WP.mono_syms h₂ fun s₃ h₃ y₃ => WPs.cons (WP.mono_syms h₃ fun s₄ h₄ y₄ => ?_))
  exact WPs.single (htl s₄ h₄ (hd.of h₄.b.kb.vcs (y₄.trans (y₃.trans (y₂.trans (y₁.trans hs))))))

/-- **The key generation computing the first PRF outputs in the matrix is correct.** -/
theorem using_correctP (v : Proof.Sha3.AArch64.Permutation) (hash : FixedHash.HashFn)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 ST WK 72 6
      [⟨.x25,0,32⟩,⟨.x27,BK,1⟩] [⟨.x27,SB,32⟩,⟨.x27,SG,32⟩])
    {s₀ : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (hr : Noise.Room P) (hk3 : 3 ≤ P.k) (tables : Tables s₀)
    (ts : TStk s₀) (depthA : (FixedHashCallers.kgAUsing hash P).aarch64Depth ≤ 4)
    (depthP : (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P).aarch64Depth ≤ 4) (hd : Proof.Sha3.AArch64.D8 v.callee.name s₀) :
    WP isa (Impl.MlKem.AArch64.Kem16P.keyGen sha3 hash v.callee P) s₀ fun t =>
      abiPreserved s₀ t ∧ (keyGenAArch64 P).post s₀ t :=
  using_correctWith v hash hG hp hk hr hk3 tables ts depthA depthP hd fun _ h₄ d =>
    WP.mono (tail_ok v hp h₄ d) fun _ ht => ⟨ht.abi, post_ofW h₄.b ht⟩

end VG.Proof.MlKem.AArch64.KeyGen
