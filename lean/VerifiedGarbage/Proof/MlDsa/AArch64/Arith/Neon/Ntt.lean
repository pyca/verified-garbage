module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Mul
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.PackedStep
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Table
public import VerifiedGarbage.Proof.MlDsa.Arith.Ntt
import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.AddSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Pro
import VerifiedGarbage.Proof.MlDsa.Round.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Spec.MlDsa
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Mul
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.PackedStep
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Pro
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Table
meta import VerifiedGarbage.Proof.MlDsa.Arith.Ntt
meta import VerifiedGarbage.Proof.MlDsa.Round.Mem
meta import VerifiedGarbage.Proof.MlKem.AArch64.Common
meta import VerifiedGarbage.Spec.MlDsa

/-! ### `MlDsa.AArch64.Arith.Neon.Layer`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Arith.Neon
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Arith.Neon
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith (Tab wp_countdown imm16)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Spec.MlDsa (Poly Zq)
open VG.Proof.MlDsa (PolyIs)

def firstZ (len : Nat) (up : Bool) : Nat := if up then 128/len else 256/len-1

theorem preLayer_ok (len : Nat) (up : Bool) (hk : 4*firstZ len up < 4096) (s : State) :
    WP isa (.block [Impl.MlKem.AArch64.mov .x2 .x0,
      .addImm .x .x3 .x1 (4*firstZ len up)]) s fun s' =>
      ((s'.gpr .x2 = s.gpr .x0 ∧ s'.gpr .x3 = coeffAddr (s.gpr .x1) (firstZ len up) ∧
        s'.mem = s.mem) ∧ Keep [.x2,.x3] s s') ∧ s'.v = s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun [Impl.MlKem.AArch64.mov,hk]

theorem counter4_ok (N : Nat) (hN : N < 65536) (s : State) :
    WP isa (.block [.movz .x .x4 (BitVec.ofNat 16 N) 0]) s fun s' =>
      ((s'.gpr .x4 = BitVec.ofNat 64 N ∧ s'.mem = s.mem) ∧ Keep [.x4] s s') ∧ s'.v = s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun [imm16 hN]

section
variable {bf : List Instr} {op : Zq → Zq → Zq → Zq × Zq} {zt : Zq → Zq}
  (hbf : VBflyOk bf op zt) {blk : Poly → Nat → Nat → Nat → Nat → Poly} (hblk : BlkOk blk op)
include hbf hblk

theorem layer_large_ok {fP zP : Addr} {len : Nat} (hlen : len ∈ [4,8,16,32,64,128])
    {tab : Nat → Nat} (hzt : TabZ tab zt) (up : Bool) (zi : Nat → Nat)
    (hzi0 : zi 0 = firstZ len up) (hzi : ∀ c < 128/len, zi c < 256)
    (hstep : ∀ c < 128/len, (if up then coeffAddr zP (zi c)+4 else coeffAddr zP (zi c)-4) =
      coeffAddr zP (zi (c+1))) {F : Poly} {s : State}
    (h0 : s.gpr .x0 = fP) (h1 : s.gpr .x1 = zP) (hc : VConsts s)
    (hP : PolyIs s.mem fP F) (ht : Tab tab s.mem zP 256) (hw : pR fP ∈ s.wr)
    (hzp : pR zP ∈ s.rd++s.wr) (hd : (pR zP).Disjoint (pR fP)) :
    WP isa (layer bf len up) s fun s' => PolyIs s'.mem fP (layF blk F len zi (128/len)) ∧ BInv fP s s' := by
  have hfacts : 4 ≤ len ∧ len%4 = 0 ∧ len ≤ 128 ∧ 2*len*(128/len) = 256 ∧
      0 < 128/len ∧ 128/len ≤ 32 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hlen
    rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨h4,hl4,hl,hcov,hN0,hN⟩ := hfacts
  have hfirst : firstZ len up < 256 := hzi0 ▸ hzi 0 hN0
  unfold layer
  rw [ite_eq_right (by omega_using [h4] : ¬ len < 4)]
  refine WP.seq (WP.mono (preLayer_ok len up (by omega_using [hfirst]) s) fun s₁ ⟨⟨⟨hx2,hx3,hm1⟩,k1⟩,hv1⟩ => ?_)
  refine WP.seq (WP.mono (counter4_ok (128/len) (by omega_using [hN]) s₁)
    fun s₂ ⟨⟨⟨hcnt,hm2⟩,k2⟩,hv2⟩ => ?_)
  have c2 : VConsts s₂ := ⟨by rw [hv2,hv1]; exact hc.q, by rw [hv2,hv1]; exact hc.qi⟩
  refine WP.mono (wp_countdown (cnt := .x4) (N := 128/len) (by omega_using [hN]) hN0
    (fun c s' => PolyIs s'.mem fP (layF blk F len zi c) ∧
      s'.gpr .x2 = coeffAddr fP (2*len*c) ∧ s'.gpr .x3 = coeffAddr zP (zi c) ∧
      BInv fP s₂ s' ∧ Tab tab s'.mem zP 256)
    (fun c hcc s' ⟨hp,hx2',hx3',hi,ht'⟩ _ => ?_)
    ⟨by rw [hm2,hm1]; exact hP,
      by rw [k2.get .x2,hx2,h0]; simp only [coeffAddr,Nat.mul_zero,BitVec.add_zero],
      by rw [k2.get .x3,hx3,h1,hzi0],BInv.refl c2,by rw [hm2,hm1]; exact ht⟩ hcnt)
    fun s' ⟨hp,_,_,hi,_⟩ => ⟨hp,⟨((k1.trans k2).trans hi.keep).mono,
      by simpa only [hm2,hm1] using hi.frame,hi.consts⟩⟩
  have hst : 2*len*c+2*len ≤ 256 := by
    have hh := Nat.mul_le_mul_left (2*len) (show c+1 ≤ 128/len by omega_using [hcc])
    rw [Nat.mul_succ,hcov] at hh; exact hh
  refine WP.mono (block_ok hbf hblk h4 hl hl4 hst (hzi c hcc) hzt up hx2' hx3' hi.consts hp ht'
    (by rw [hi.keep.wr,k2.wr,k1.wr]; exact hw)
    (by rw [hi.keep.rd,hi.keep.wr,k2.rd,k2.wr,k1.rd,k1.wr]; exact hzp))
    fun s'' ⟨hp',hx2'',hx3'',hc'',hi'⟩ =>
      ⟨⟨by rw [layF,foldl_range_succ]; exact hp',by rw [hx2'',Nat.mul_succ],
        by rw [hx3'',hx3',hstep c hcc],hi.trans hi',ht'.frame hi'.frame (by simpa using hd) (by decide)⟩,hc''⟩
end
end VG.Proof.MlDsa.AArch64.Arith.Neon

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Arith.Neon
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Arith.Neon
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith (Tab wp_countdown)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Spec.MlDsa (Poly Zq)
open VG.Proof.MlDsa (PolyIs)

section
variable {bf : List Instr} {op : Zq → Zq → Zq → Zq × Zq} {zt : Zq → Zq}
  (hbf : VBflyOk bf op zt) {blk : Poly → Nat → Nat → Nat → Nat → Poly} (hblk : BlkOk blk op)
include hbf hblk

/-- A complete length-one or length-two NTT layer, processed eight coefficients at a time. -/
theorem layer_packed_ok {fP zP : Addr} {len : Nat} (hlen : len = 1 ∨ len = 2)
    {tab : Nat → Nat} (hzt : TabZ tab zt) (up : Bool) (zi kz : Nat → Nat)
    (hk0 : kz 0 = firstZ len up)
    (hzi : ∀ u < 32, ∀ e < 4, zi ((4/len)*u+e/len) = if up then kz u+e/len else kz u-e/len)
    (hb : ∀ u < 32, up = false → 4/len ≤ kz u)
    (hbound : ∀ u < 32, baseZ len up (kz u)+4 ≤ 256)
    (hnext : ∀ u < 32, (if up then kz u+4/len else kz u-4/len) = kz (u+1))
    {F : Poly} {s : State} (h0 : s.gpr .x0 = fP) (h1 : s.gpr .x1 = zP)
    (hc : VConsts s) (hP : PolyIs s.mem fP F) (ht : Tab tab s.mem zP 256)
    (hw : pR fP ∈ s.wr) (hzp : pR zP ∈ s.rd++s.wr)
    (hd : (pR zP).Disjoint (pR fP)) :
    WP isa (layer bf len up) s fun s' =>
      PolyIs s'.mem fP (layF blk F len zi (128/len)) ∧ BInv fP s s' := by
  have hf : 4*firstZ len up < 4096 := by
    rcases hlen with rfl | rfl <;> cases up <;> decide
  have hcov : (4/len)*32 = 128/len := by rcases hlen with rfl | rfl <;> decide
  have hsmall : len < 4 := by rcases hlen with rfl | rfl <;> decide
  unfold layer
  rw [ite_eq_left hsmall]
  refine WP.seq (WP.mono (preLayer_ok len up hf s) fun s₁ ⟨⟨⟨hx2,hx3,hm1⟩,k1⟩,hv1⟩ => ?_)
  refine WP.seq (WP.mono (counter5_ok 32 (by decide) s₁)
    fun s₂ ⟨⟨⟨hcnt,hm2⟩,k2⟩,hv2⟩ => ?_)
  have c2 : VConsts s₂ := ⟨by rw [hv2,hv1]; exact hc.q,by rw [hv2,hv1]; exact hc.qi⟩
  refine WP.mono (wp_countdown (cnt := .x5) (N := 32) (by decide) (by decide)
    (fun u s' => PolyIs s'.mem fP (layF blk F len zi ((4/len)*u)) ∧
      s'.gpr .x2 = coeffAddr fP (8*u) ∧ s'.gpr .x3 = coeffAddr zP (kz u) ∧
      BInv fP s₂ s' ∧ Tab tab s'.mem zP 256)
    (fun u hu s' ⟨hp,hx2',hx3',hi,ht'⟩ _ => ?_)
    ⟨by rw [hm2,hm1]; exact hP,
      by rw [k2.get .x2,hx2,h0]; simp only [coeffAddr,Nat.mul_zero,BitVec.add_zero],
      by rw [k2.get .x3,hx3,h1,hk0],BInv.refl c2,by rw [hm2,hm1]; exact ht⟩ hcnt)
    fun s' ⟨hp,_,_,hi,_⟩ =>
      ⟨by simpa only [hcov] using hp,⟨((k1.trans k2).trans hi.keep).mono,
        by simpa only [hm2,hm1] using hi.frame,hi.consts⟩⟩
  refine WP.mono (packedStep_ok hbf hblk hlen hu zi up (hzi u hu) hzt (hb u hu)
    (hbound u hu) hi.consts hx2' hx3' hp ht'
    (by rw [hi.keep.wr,k2.wr,k1.wr]; exact hw)
    (by rw [hi.keep.rd,hi.keep.wr,k2.rd,k2.wr,k1.rd,k1.wr]; exact hzp))
    fun s'' ⟨hp',hx2'',hx3'',hc'',_,hi'⟩ =>
      ⟨⟨hp',hx2'',by rw [hx3'',hnext u hu],hi.trans hi',
        ht'.frame hi'.frame (by simpa using hd) (by decide)⟩,hc''⟩
end
end VG.Proof.MlDsa.AArch64.Arith.Neon

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Arith.Neon
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Arith.Neon
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith (Tab)
open VG.Spec.MlDsa (Poly)
open VG.Proof.MlDsa (PolyIs)

private theorem lens_cases {len : Nat} (hl : len ∈ nttLens) :
    len = 128 ∨ len = 64 ∨ len = 32 ∨ len = 16 ∨ len = 8 ∨ len = 4 ∨ len = 2 ∨ len = 1 := by
  simpa only [nttLens,List.mem_cons,List.not_mem_nil,or_false] using hl

set_option linter.unusedSimpArgs false

theorem layer_fwd_ok {fP zP : Addr} {len : Nat} (hlen : len ∈ nttLens)
    {F : Poly} {s : State} (h0 : s.gpr .x0 = fP) (h1 : s.gpr .x1 = zP)
    (hc : VConsts s) (hP : PolyIs s.mem fP F) (ht : Tab zetaTab s.mem zP 256)
    (hw : pR fP ∈ s.wr) (hzp : pR zP ∈ s.rd++s.wr) (hd : (pR zP).Disjoint (pR fP)) :
    WP isa (layer bfly len true) s fun s' => PolyIs s'.mem fP (nttLayer F len) ∧ BInv fP s s' := by
  have hl := lens_cases hlen
  by_cases hsmall : len < 4
  · have hp : len = 1 ∨ len = 2 := by omega_using [hl, hsmall]
    exact layer_packed_ok bfly_spec nttBlk_ok hp zetaTab_eq true
      (fun c => 128/len+c) (fun u => 128/len+(4/len)*u)
      (by simp [firstZ])
      (by intro u hu e he; simp only [ite_true]; omega_using [])
      (by intro u hu h; contradiction)
      (by intro u hu; rcases hp with rfl | rfl <;> simp only [baseZ,ite_true,Nat.reduceDiv] <;> omega_using [hu])
      (by intro u hu; simp only [ite_true,Nat.mul_add,Nat.mul_one]; omega_using []) h0 h1 hc hP ht hw hzp hd
  · have hl' : len ∈ [4,8,16,32,64,128] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]; omega_using [hl, hsmall]
    exact layer_large_ok bfly_spec nttBlk_ok hl' zetaTab_eq true (fun c => 128/len+c)
      (by simp [firstZ])
      (by intro c hc; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Nat.reduceDiv] at * <;> omega_using [hc])
      (by intro c hc; simp only [ite_true]; exact VG.Proof.MlDsa.AArch64.Arith.coeffAddr_next _ _)
      h0 h1 hc hP ht hw hzp hd

end VG.Proof.MlDsa.AArch64.Arith.Neon

end

/-!
# ML-DSA on AArch64: `vg_mldsa_ntt`

What the proofs of the in-place functions (`NTT`, `NTT⁻¹`) share: their
pointers are public (`inPlace_agree`), and a state satisfying their
precondition (`inPlaceSat`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Arith

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Spec.MlDsa (q n Poly Zq zetas ntt)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs)

/-- The pointers are public. -/
theorem inPlace_agree {t : Poly → Poly} (s₁ s₂ : State) (_ : (inPlaceK t).pre s₁) (_ : (inPlaceK t).pre s₂)
    (hp : (inPlaceK t).pub s₁ s₂) : VG.AArch64.Taint.Agree (VG.AArch64.Taint.ofRegs [.x0, .x1]) s₁ s₂ :=
  agree_regs hp.2.2 fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [hp.1, hp.2.1]

/-- A state satisfying the precondition. -/
def inPlaceSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 1024⟩, ⟨0x2000, 1024⟩]

end VG.Proof.MlDsa.AArch64.Arith

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Arith.Neon
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Arith.Neon
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith (inPlaceK Tab)
open VG.Spec.MlDsa (Poly)
open VG.Proof.MlDsa (PolyIs polyAt)

theorem layers_ok (bf : List Instr) (up : Bool) (tab : Nat → Nat) (step : Poly → Nat → Poly)
    (hstep : ∀ {fP zP : Addr} {len : Nat}, len ∈ nttLens → ∀ {F : Poly} {s : State},
      s.gpr .x0 = fP → s.gpr .x1 = zP → VConsts s → PolyIs s.mem fP F → Tab tab s.mem zP 256 →
      pR fP ∈ s.wr → pR zP ∈ s.rd++s.wr → (pR zP).Disjoint (pR fP) →
      WP isa (layer bf len up) s (fun s' => PolyIs s'.mem fP (step F len) ∧ BInv fP s s')) :
    ∀ (ls : List Nat), (∀ len ∈ ls, len ∈ nttLens) → ∀ {fP zP : Addr} {F : Poly} {s : State},
      s.gpr .x0 = fP → s.gpr .x1 = zP → VConsts s → PolyIs s.mem fP F → Tab tab s.mem zP 256 →
      pR fP ∈ s.wr → pR zP ∈ s.rd++s.wr → (pR zP).Disjoint (pR fP) →
      WP isa (layers bf up ls) s (fun s' => PolyIs s'.mem fP (ls.foldl step F) ∧ BInv fP s s')
  | [], _, _, _, _, _, _, _, hc, hp, _, _, _, _ => WP.block_nil ⟨hp,BInv.refl hc⟩
  | len::ls, hls, _, _, _, _, h0, h1, hc, hp, ht, hw, hz, hd => by
    refine WP.seq (WP.mono (hstep (hls len (by simp)) h0 h1 hc hp ht hw hz hd)
      fun s₁ ⟨hp1,hi⟩ => ?_)
    exact WP.mono (layers_ok bf up tab step hstep ls (fun l hl => hls l (List.mem_cons_of_mem _ hl))
      (by rw [hi.keep.get .x0,h0]) (by rw [hi.keep.get .x1,h1]) hi.consts hp1
      (ht.frame hi.frame (by simpa using hd) (by decide))
      (by rw [hi.keep.wr]; exact hw) (by rw [hi.keep.rd,hi.keep.wr]; exact hz) hd)
      fun _ ⟨hp2,hi2⟩ => ⟨hp2,hi.trans hi2⟩

theorem ntt_noCalls : VG.Impl.MlDsa.AArch64.Arith.Neon.ntt.noCalls = true := by lit_decide

theorem ntt_correct (s : State) (hs : (inPlaceK Spec.MlDsa.ntt).pre s) :
    ∃ t s', Exec isa VG.Impl.MlDsa.AArch64.Arith.Neon.ntt s t s' ∧ abiPreserved s s' ∧
      (inPlaceK Spec.MlDsa.ntt).post s s' := by
  have hw : pR (s.gpr .x0) ∈ s.wr := by rw [hs.2.1]; simp
  have hz : pR (s.gpr .x1) ∈ s.rd++s.wr := by rw [hs.1,hs.2.1]; simp
  have hrun : WP isa VG.Impl.MlDsa.AArch64.Arith.Neon.ntt s
      (fun s' => PolyIs s'.mem (s.gpr .x0) (nttLens.foldl nttLayer (polyAt s.mem (s.gpr .x0)))) := by
    refine WP.seq (WP.mono (pro_ok hs zetaTab)
      fun s₁ ⟨hp,ht,hc,_,hk⟩ => WP.mono (layers_ok bfly true zetaTab nttLayer
      (fun hl => layer_fwd_ok hl) nttLens (fun _ h => h)
      (hk.get .x0) (hk.get .x1) hc hp ht (by rw [hk.wr]; exact hw)
      (by rw [hk.rd,hk.wr]; exact hz) hs.2.2.1.symm) (fun _ h => h.1))
  obtain ⟨t,s',he,hp⟩ := hrun
  refine ⟨t,s',he,VG.Proof.MlKem.AArch64.abi_of ntt_noCalls (by lit_decide) he (by lit_decide),?_⟩
  show PolyIs _ _ _
  rw [ntt_eq_layers]
  exact hp

theorem ntt_ct : ConstantTime isa (inPlaceK Spec.MlDsa.ntt).pre (inPlaceK Spec.MlDsa.ntt).pub
    VG.Impl.MlDsa.AArch64.Arith.Neon.ntt :=
  VG.Taint.constantTime (A := taint) (VG.AArch64.Taint.ofRegs [.x0,.x1])
    VG.Proof.MlDsa.AArch64.Arith.inPlace_agree (by taint_decide)

theorem ntt_verified : Verified AArch64.target VG.Impl.MlDsa.AArch64.Arith.Neon.ntt
    (Proof.MlDsa.nttContract AArch64.abi) :=
  Verified.of_correct ntt_correct ntt_ct (by
    mldsa_implies [Proof.MlDsa.nttContract,Proof.MlDsa.inPlaceContract,Proof.MlDsa.inPlaceSig,inPlaceK,
      AArch64.abi,AArch64.argRegs] [VG.Proof.MlDsa.AArch64.Arith.inPlaceSat]
      using VG.Proof.MlDsa.AArch64.Arith.inPlaceSat)
end VG.Proof.MlDsa.AArch64.Arith.Neon
