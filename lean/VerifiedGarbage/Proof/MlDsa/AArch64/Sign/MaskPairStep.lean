module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseCBase
public import VerifiedGarbage.Proof.MlDsa.ResidentMaskContract
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset

/-! ### `MlDsa.AArch64.Optimized.ResidentMaskAt`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Spec.Sha3 (bytesAt)

def maskPairChk (rbs wbs : List (Reg × Nat)) (seed a b ss : Ptr) : Bool :=
  sepB rbs wbs seed 132 a 1024 && sepB rbs wbs seed 132 b 1024 &&
  sepB rbs wbs seed 132 ss 8192 && sepB rbs wbs a 1024 b 1024 &&
  sepB rbs wbs a 1024 ss 8192 && sepB rbs wbs b 1024 ss 8192 &&
  inB (rbs++wbs) seed 132 && inB (rbs++wbs) a 1024 && inB (rbs++wbs) b 1024 &&
  inB (rbs++wbs) ss 8192 && inB wbs a 1024 && inB wbs b 1024 && inB wbs ss 8192

abbrev maskPairArgs (seed : Ptr) (g : Nat) (a b ss : Ptr) : List (Reg × Arg) :=
  [(.x0,.ptr seed),(.x1,.imm g),(.x2,.ptr a),(.x3,.ptr b),(.x4,.ptr ss)]

theorem maskPair_args {B : List Reg} {bs : List (Reg × Nat)} (L : LayIn B bs)
    {seed a b ss : Ptr} (g : Nat) (cs : inB bs seed 132=true)
    (ca : inB bs a 1024=true) (cb : inB bs b 1024=true) (ct : inB bs ss 8192=true) :
    ∀ x∈maskPairArgs seed g a b ss, x.2.Ok ∧ x.1∈argRegs := by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨ptr_ok (ptr_kept L cs),by decide⟩,⟨trivial,by decide⟩,
    ⟨ptr_ok (ptr_kept L ca),by decide⟩,⟨ptr_ok (ptr_kept L cb),by decide⟩,
    ⟨ptr_ok (ptr_kept L ct),by decide⟩⟩

section
variable {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s)
  {seed a b ss : Ptr} (hc : maskPairChk rbs wbs seed a b ss=true)
include L hc

theorem maskPair_cov :
    Covers ([⟨pa s seed,132⟩]++[⟨pa s a,1024⟩,⟨pa s b,1024⟩,⟨pa s ss,8192⟩]) (s.rd++s.wr) ∧
    Covers [⟨pa s a,1024⟩,⟨pa s b,1024⟩,⟨pa s ss,8192⟩] s.wr := by
  simp only [maskPairChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,_,_,_,_,cs,_,_,_,ca,cb,ct⟩ := hc
  have hW := Covers.cons (L.cW ca) (Covers.cons (L.cW cb) (L.cW ct))
  exact ⟨Covers.append_left (L.cR cs) (Covers.right hW),hW⟩

theorem maskPair_pre {g : Nat} (hg : g=2^17 ∨ g=2^19) {s1 : State}
    (h1 : Args (maskPairArgs seed g a b ss) s s1) :
    (expandMaskPairContract AArch64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s seed,132⟩] [⟨pa s a,1024⟩,⟨pa s b,1024⟩,⟨pa s ss,8192⟩]) := by
  simp only [maskPairChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨c1,c2,c3,c4,c5,c6,cs,ca,cb,ct,_,_,_⟩ := hc
  sig_pre [expandMaskPairContract,expandMaskPairSig,AArch64.abi,VG.AArch64.argRegs]
  rw [Args.r0 h1,Args.r1 h1,Args.r2 h1,Args.r3 h1,Args.r4 h1,Args.sp h1]
  simp only [Arg.val]
  rw [imm32 (by omega_using [hg])]
  cpre L
  exact hg
end

/-- Both independent masks, with the caller's layout and flag preserved. -/
theorem maskPairAt_ok {S : Nat} (hS : S<2^64) {nm : String} {cd : Prog isa}
    (C : CalleeOk S cd (expandMaskPairContract AArch64.abi S))
    {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {seed a b ss : Ptr}
    (hc : maskPairChk rbs wbs seed a b ss=true) {g : Nat} (hg : g=2^17 ∨ g=2^19) :
    WP isa (callAt nm cd (maskPairArgs seed g a b ss)) s fun t =>
      PPostB S s t [(a,1024),(b,1024),(ss,8192)] ∧ t.gpr .x24=s.gpr .x24 ∧
      PolyIs t.mem (pa s a) (toRq (bitUnpack (H (bytesAt s.mem (pa s seed) 66)
        (32*(1+bitlen (g-1)))) (g-1) g)) ∧
      PolyIs t.mem (pa s b) (toRq (bitUnpack (H (bytesAt s.mem (pa s seed+66) 66)
        (32*(1+bitlen (g-1)))) (g-1) g)) := by
  have hc' := hc
  simp only [maskPairChk,Bool.and_eq_true,and_assoc] at hc'
  obtain ⟨_,_,_,_,_,_,cs,ca,cb,ct,_,_,_⟩ := hc'
  refine WP.mono (callAt_ok hS C (maskPair_args L.ok g cs ca cb ct)
    (by simp only [List.map_cons,List.map_nil]; decide)
    (fun s1 h1 => maskPair_pre L hc hg h1) (maskPair_cov L hc).1 (maskPair_cov L hc).2)
    fun t ⟨hP,s1,h1,hq⟩ => ⟨hP.b,hP.cs .x24 (by decide) (by decide),?_⟩
  sig_post [expandMaskPairContract,expandMaskPairSig,AArch64.abi,VG.AArch64.argRegs] at hq
  rw [Args.r0 h1,Args.r1 h1,Args.r2 h1,Args.r3 h1,Args.mem h1] at hq
  simp only [Arg.val] at hq
  rw [imm32 (by omega_using [hg])] at hq
  exact hq

/-- Public pointers suffice for the paired call; neither seed is declassified. -/
theorem maskPairAt_tr {S : Nat} {nm : String} {cd : Prog isa}
    (C : CalleeOk S cd (expandMaskPairContract AArch64.abi S))
    {rbs wbs : List (Reg × Nat)} {B : List Reg} (hB : LayIn B (rbs++wbs))
    {seed a b ss : Ptr} (hc : maskPairChk rbs wbs seed a b ss=true)
    {g : Nat} (hg : g=2^17 ∨ g=2^19) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → Lay S rbs wbs x ∧ Lay S rbs wbs y ∧ SameIn B x y) :
    RelCT isa Q (callAt nm cd (maskPairArgs seed g a b ss)) fun _ _ => True := by
  have hc' := hc
  simp only [maskPairChk,Bool.and_eq_true,and_assoc] at hc'
  obtain ⟨_,_,_,_,_,_,cs,ca,cb,ct,_,_,_⟩ := hc'
  have hs := ptr_bs hB cs
  have ha := ptr_bs hB ca
  have hb := ptr_bs hB cb
  have ht := ptr_bs hB ct
  refine callAt_tr C (maskPair_args hB g cs ca cb ct)
    (by simp only [List.map_cons,List.map_nil]; decide) fun x y x1 y1 hp h1 h2 => ?_
  obtain ⟨Lx,Ly,e⟩ := hQ x y hp
  refine ⟨_,_,maskPair_pre Lx hc hg h1,?_,?_,(maskPair_cov Lx hc).1,(maskPair_cov Lx hc).2,?_,?_⟩
  · rw [e.pa hs,e.pa ha,e.pa hb,e.pa ht]; exact maskPair_pre Ly hc hg h2
  · sig_pub [expandMaskPairContract,expandMaskPairSig,AArch64.abi,VG.AArch64.argRegs]
    rw [Args.r0 h1,Args.r1 h1,Args.r2 h1,Args.r3 h1,Args.r4 h1,Args.sp h1,
      Args.r0 h2,Args.r1 h2,Args.r2 h2,Args.r3 h2,Args.r4 h2,Args.sp h2]
    simp only [Arg.val]
    exact ⟨e.2,e.pa hs,trivial,e.pa ha,e.pa hb,e.pa ht⟩
  · rw [e.pa hs,e.pa ha,e.pa hb,e.pa ht]; exact (maskPair_cov Ly hc).1
  · rw [e.pa ha,e.pa hb,e.pa ht]; exact (maskPair_cov Ly hc).2

end VG.Proof.MlDsa.AArch64

end

end


/-! ## From `MaskSeedWords.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call
open VG.Proof.MlKem.AArch64 (Keep Only)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- A copy of 32 bytes to `x28 + dst`. -/
theorem copyTo_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s)
    {b : Reg} {src dst : Nat} (hb : b∉[Reg.x9,.x10]) (hs : src%8=0) (hsb : src+32≤32768) (hsrc : inB (rbs++wbs) (b,src) 32 = true)
    (hdst : inB wbs (sc dst) 32 = true)
    (hsep : sepB rbs wbs (b,src) 32 (sc dst) 32 = true) :
    WP isa (.block (lea .x10 .x28 dst++Impl.MlKem.AArch64.copy32 b src .x10 0)) s fun t =>
      PPostB S s t [(sc dst,32)] ∧ Keep [.x9,.x10] s t ∧
        bytesAt t.mem (pa s (sc dst)) 32 = bytesAt s.mem (pa s (b,src)) 32 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hb
  refine lea_ok (by decide) _ fun s1 h1 e1 => ?_
  have eD : s1.gpr .x10 = pa s (sc dst) := e1
  have hin : Covers [⟨s.gpr b+BitVec.ofNat 64 src,32⟩] (s1.rd++s1.wr) := by
    rw [h1.rd,h1.wr]
    change Covers [⟨pa s (b,src),32⟩] (s.rd++s.wr)
    exact L.cR hsrc
  have hout : Covers [⟨pa s (sc dst)+BitVec.ofNat 64 0,32⟩] s1.wr := by
    rw [h1.wr,VG.Proof.MlKem.AArch64.ptr_zero]
    exact L.cW hdst
  refine WP.mono (Proof.MlKem.AArch64.KeyGen.copy_ok (S := s.gpr b)
    (D := pa s (sc dst)) (sb := b) (db := .x10) (so := src) (dO := 0) hb.1 (by decide) ⟨hs,hsb⟩ (by decide)
    (by
      rw [VG.Proof.MlKem.AArch64.ptr_zero]
      change (⟨pa s (b,src),32⟩ : Region).Disjoint ⟨pa s (sc dst),32⟩
      exact L.disj hsep)
    (h1.get b (by simpa using hb.2)) eD hin hout) fun t ⟨h2,hf,hb⟩ => ?_
  rw [VG.Proof.MlKem.AArch64.ptr_zero] at hf hb
  have ht : Keep [.x9,.x10] s t := (h1.keep.trans h2).mono (by simp)
  refine ⟨postB_of_keep ht (by decide) ?_,ht,?_⟩
  · rw [← h1.mem]; exact hf
  · rw [hb,h1.mem]

theorem maskSeedHalf_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s)
    {src dst : Nat} (hs : src%8=0) (hsb : src+32≤32768) (hsrc : inB (rbs++wbs) (sc src) 32 = true)
    (hdst : inB wbs (sc dst) 32 = true)
    (hsep : sepB rbs wbs (sc src) 32 (sc dst) 32 = true) :
    WP isa (.block (maskSeedHalf src dst)) s fun t =>
      PPostB S s t [(sc dst,32)] ∧ Keep [.x9,.x10] s t ∧
        bytesAt t.mem (pa s (sc dst)) 32 = bytesAt s.mem (pa s (sc src)) 32 :=
  copyTo_ok L (by decide) hs hsb hsrc hdst hsep

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `MaskSeedNonce.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (sc)
open VG.Proof.MlKem.AArch64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

theorem maskNonce_run (d r : Nat) (hr : r < 4096) (hd : d+65<4096) (s : State)
    (h1 : InRegions (s.rd ++ s.wr) (pa s (sc oKAP)) 8) (h2 : InRegions s.wr (pa s (sc (d+64))) 1)
    (h3 : InRegions s.wr (pa s (sc (d+65))) 1) :
    WP isa (.block (maskNonce d r)) s fun s' =>
      s'.mem = (s.mem.writeW (pa s (sc (d+64)))
        ((s.mem.readW (pa s (sc oKAP)) 64 + BitVec.ofNat 64 r).setWidth 8)).writeW
        (pa s (sc (d+65))) (((s.mem.readW (pa s (sc oKAP)) 64 + BitVec.ofNat 64 r) >>> 8).setWidth 8) ∧
        Keep [.x9] s s' := by
  refine wp_ldrx (a := pa s (sc oKAP)) (by decide) rfl h1 fun s₁ h₁ e₁ => wp_addImm hr fun s₂ h₂ e₂ =>
    wp_strb (a := pa s (sc (d+64))) (by omega_arith) (by rw [h₂.get .x28, h₁.get .x28]) (by rw [h₂.wr, h₁.wr]; exact h2)
      fun s₃ h₃ => wp_lsr (by decide) fun s₄ h₄ e₄ =>
        wp_strb (a := pa s (sc (d+65))) (by omega_arith) (by rw [h₄.get .x28, show s₃.gpr .x28 = s₂.gpr .x28 by
          rw [h₃.gpr], h₂.get .x28, h₁.get .x28]) (by rw [h₄.wr, h₃.wr, h₂.wr, h₁.wr]; exact h3)
          fun s₅ h₅ => wp_nil ⟨?_, ((((h₁.keep.trans h₂.keep).trans h₃.keep).trans h₄.keep).trans h₅.keep).mono
            (by simp)⟩
  rw [h₅.mem, e₄, h₄.mem, h₃.mem, show s₃.gpr .x9 = s₂.gpr .x9 by rw [h₃.gpr], e₂, e₁, h₂.mem, h₁.mem]

theorem maskNonce_okB {D : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay D rbs wbs s) {d r x : Nat} (hd : d+65<4096)
    (hr : r < 4096) (hx : x + r < 2 ^ 16) (h1 : inB (rbs ++ wbs) (sc oKAP) 8 = true)
    (h2 : inB wbs (sc (d+64)) 2 = true) (hk : s.mem.readW (pa s (sc oKAP)) 64 = BitVec.ofNat 64 x) :
    WP isa (.block (maskNonce d r)) s fun s' => PPostB D s s' [(sc (d+64), 2)] ∧
      s'.gpr .x24 = s.gpr .x24 ∧
      bytesAt s'.mem (pa s (sc (d+64))) 2 = integerToBytes (x + r) 2 := by
  have e65 : pa s (sc (d+65)) = pa s (sc (d+64)) + 1 := (pa_sc_add s (d+64) 1).symm
  have w2 := L.inW h2
  have c0 : (⟨pa s (sc (d+64)), 2⟩ : Region).Contains (pa s (sc (d+64))) 1 := by
    have := Offset.contains_base (pa s (sc (d+64))) (d := 0) (n := 1) (k := 2) (by omega_arith) (by decide)
    rwa [BitVec.add_zero] at this
  have c1 : (⟨pa s (sc (d+64)), 2⟩ : Region).Contains (pa s (sc (d+65))) 1 := by
    rw [e65]; exact Offset.contains_base _ (d := 1) (by omega_arith) (by decide)
  have i0 : InRegions s.wr (pa s (sc (d+64))) 1 := by
    have := inRegions_sub (off := 0) (l := 1) w2 (by omega_arith) (by decide)
    rwa [BitVec.add_zero] at this
  have i1 : InRegions s.wr (pa s (sc (d+65))) 1 := by
    rw [e65]; exact inRegions_sub (off := 1) (l := 1) w2 (by omega_arith) (by decide)
  refine WP.mono (maskNonce_run d r hr hd s (L.inR h1) i0 i1) fun s' ⟨hm, k⟩ => ?_
  have hf : Frame [⟨pa s (sc (d+64)), 2⟩] s.mem s'.mem := by
    rw [hm]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ c0).writeW (List.mem_singleton_self _) _ c1
  refine ⟨postB_of_keep k (by decide) hf, k.get .x24, ?_⟩
  rw [hm, e65, bytes2_write, hk, ofNat64_add, kappa_bytes hx]

end VG.Proof.MlDsa.AArch64.Sign

end

/-! ## From `MaskPairSeed.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- What a 66-byte seed at `d` needs of the layout. -/
def seedChk (rbs wbs : List (Reg × Nat)) (d : Nat) : Bool :=
  inB (rbs++wbs) (sc oMS) 32 && inB wbs (sc d) 32 && sepB rbs wbs (sc oMS) 32 (sc d) 32 &&
  inB (rbs++wbs) (sc (oMS+32)) 32 && inB wbs (sc (d+32)) 32 && sepB rbs wbs (sc (oMS+32)) 32 (sc (d+32)) 32 &&
  keepB rbs wbs [(sc d,32)] (sc oMS) 64 && keepB rbs wbs [(sc (d+32),32)] (sc d) 32 &&
  keepB rbs wbs [(sc d,32),(sc (d+32),32)] (sc oKAP) 8 && inB wbs (sc (d+64)) 2 &&
  keepB rbs wbs [(sc (d+64),2)] (sc d) 64 && decide (d+65<4096)

def seedWrites (d : Nat) : List (Ptr × Nat) := [(sc d,32),(sc (d+32),32),(sc (d+64),2)]

/-- Two word-oriented copies and two nonce stores prepare the standard 66-byte seed. -/
theorem maskSeedAt_ok {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {d r x : Nat}
    (hc : seedChk rbs wbs d=true) (hr : r<4096) (hx : x+r<2^16) {R : List Byte}
    (hR : bytesAt s.mem (pa s (sc oMS)) 64=R) (hk : s.mem.readW (pa s (sc oKAP)) 64=BitVec.ofNat 64 x) :
    WP isa (maskSeedAt d r) s fun u => PPostB S s u (seedWrites d) ∧
      bytesAt u.mem (pa u (sc d)) 66=R++integerToBytes (x+r) 2 := by
  simp only [seedChk,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨cr0,cw0,cs0,cr1,cw1,cs1,km,k0,kk,cwn,kn,hd⟩ := hc
  unfold maskSeedAt
  refine WP.seq (WP.mono (maskSeedHalf_ok L (by decide) (by decide) cr0 cw0 cs0) fun a ⟨ha,_,b0⟩ => ?_)
  have La := L.post ha
  refine WP.seq (WP.mono (maskSeedHalf_ok La (by decide) (by decide) cr1 cw1 cs1) fun b ⟨hb,_,b1⟩ => ?_)
  have hab := PPostB.trans ha hb (ws := [(sc d,32),(sc (d+32),32)]) (by simp [sc,keptRegs]) (by simp) (by simp)
  have b64 : bytesAt b.mem (pa b (sc d)) 64=R := by
    rw [show 64=32+32 from rfl,VG.Proof.MlKem.bytesAt_add,pa_sc_add,La.keepBytes hb k0,ha.pa (by simp [keptRegs]),b0,
      hb.pa (by simp [keptRegs]),b1,← VG.Proof.MlKem.bytesAt_take _ _ (by decide : 32≤64),← pa_sc_add]
    change _++bytesAt a.mem (pa a (sc oMS)+BitVec.ofNat 64 32) (64-32)=_
    rw [← VG.Proof.MlKem.bytesAt_drop _ _ (by decide : 32≤64),L.keepBytes ha km,List.take_append_drop,hR]
  refine WP.mono (maskNonce_okB (L.post hab) hd hr hx (keepB_in kk) cwn ((L.keepW hab kk).trans hk)) fun u ⟨hu,_,hbn⟩ =>
    ⟨PPostB.trans hab hu (by simp [sc,keptRegs]) (by simp [seedWrites]) (by simp [seedWrites]),?_⟩
  rw [VG.Proof.MlKem.bytesAt_add _ _ 64 2,(L.post hab).keepBytes hu kn,b64,pa_sc_add,hu.pa (by simp [keptRegs]),hbn]

end VG.Proof.MlDsa.AArch64.Sign

end
