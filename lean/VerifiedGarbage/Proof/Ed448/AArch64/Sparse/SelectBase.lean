module

public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Table
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.Select
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.X448.AArch64.BitWrite


/-! Copy a publicly indexed projective or affine entry to the point operand slots. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.X448.AArch64 (st)
open VG.Proof.X448.AArch64 (Scr Keeps Outside off ofs word write8_eq read8_eq word_write_aligned)
open VG.Proof.Ed448.AArch64.Window (dst dst_bounds)

def copySpan (n:Nat) : Nat := if n≤16 then 192 else 384

private theorem span_le (n:Nat) : copySpan n≤384 := by
  unfold copySpan
  split <;> omega_using []

private theorem dst_span {n w:Nat} (hn:n≤24) (hw:w<n) :
    832≤dst w ∧ dst w+8≤832+copySpan n := by
  simp only [copySpan,dst,VG.Impl.X448.AArch64.slot]
  split <;> omega_arith

def copyWords (n a:Nat) : List Instr := (List.range n).flatMap fun w =>
  [.ldr .x .x4 .x8 (a+8*w),st .x4 (dst w)]

private theorem copyWord_ok {s:State} {base p:Addr} (hs:Scr s base)
    (hp:s.gpr .x8=p) {w a:Nat} (hw:w<24) (ha:a%8=0) (ha':a+8*w<32768)
    (hr:InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 (a+8*w)) 8) :
    WP isa (.block [.ldr .x .x4 .x8 (a+8*w),st .x4 (dst w)]) s fun t =>
      t.mem=s.mem.writeW (off base (dst w)) (s.mem.readW (p+BitVec.ofNat 64 (a+8*w)) 64) ∧
      Keeps [.x4] s t := by
  obtain ⟨_,hd,hd8⟩:=dst_bounds hw
  have es:(a+8*w)%8=0 ∧ a+8*w<32768:=⟨by omega_using [ha],ha'⟩
  have ed:(dst w)%8=0 ∧ dst w<32768:=⟨hd8,by omega_using [hd]⟩
  have wr:=hs.write (d:=dst w) (n:=8) (by omega_using [hd])
  apply WP.of_runBlock
  simp only [st,runBlock_cons,runStep_some,runBlock_nil,exec,addr,Size.bytes,es,ed,and_self,
    ite_true,hp,hs.x3,State.read,Size.bits,BitVec.setWidth_eq,State.load,State.store,hr,wr,
    read8_eq,write8_eq,RegUpd.gpr_write,RegUpd.mem_write,RegUpd.rd_write,RegUpd.wr_write,
    ite_false,reduceCtorEq,Option.bind_some,Option.map_some,Option.some.injEq,exists_eq_left']
  refine ⟨by trivial,⟨fun r h => ?_,rfl,rfl⟩⟩
  simp only [List.mem_singleton] at h
  simp only [RegUpd.gpr_write,h,ite_false]

theorem copyWords_ok {s:State} {base p:Addr} (hs:Scr s base) (hp:s.gpr .x8=p)
    {n a:Nat} (hn:n≤24) (ha:a%8=0) (ha':a+8*n≤32768)
    (hr:∀ w<n,InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 (a+8*w)) 8)
    (hfar:∀ w<n,∀ j<8,1216≤ofs base (p+BitVec.ofNat 64 (a+8*w)+BitVec.ofNat 64 j)) :
    WP isa (.block (copyWords n a)) s fun t =>
      (∀ w<n,word t.mem base (dst w)=s.mem.readW (p+BitVec.ofNat 64 (a+8*w)) 64) ∧
      Outside base 832 (copySpan n) s.mem t.mem ∧ Keeps [.x4] s t := by
  unfold copyWords
  let inv:=fun k (t:State) =>
    (∀ w<k,word t.mem base (dst w)=s.mem.readW (p+BitVec.ofNat 64 (a+8*w)) 64) ∧
    Outside base 832 (copySpan n) s.mem t.mem ∧ Keeps [.x4] s t
  refine wp_range_flatMap (M:=isa) (N:=n) inv (fun k t hk ⟨tv,fo,kt⟩ => ?_)
    n (Nat.le_refl _) s ⟨fun _ h => by omega,Outside.refl _ _ _ _,Keeps.refl _ _⟩
  have ht:=hs.of_keeps kt (by decide)
  refine WP.mono (copyWord_ok ht ((kt.1 _ (by decide)).trans hp) (by omega_using [hn, hk]) ha (by omega_using [ha', hk])
    (by rw [kt.2.1,kt.2.2];exact hr k hk)) fun u ⟨um,ku⟩ => ?_
  obtain ⟨dlo,dhi,dal⟩:=dst_bounds (show k<24 by omega_using [hn, hk])
  have hsval:t.mem.readW (p+BitVec.ofNat 64 (a+8*k)) 64=
      s.mem.readW (p+BitVec.ofNat 64 (a+8*k)) 64 := by
    apply Mem.readW_congr
    intro j hj
    exact fo _ (Or.inr (by have := span_le n;have := hfar k hk j hj;omega_arith))
  refine ⟨fun w hw => ?_,?_,kt.trans ku⟩
  · rw [um,hsval,word_write_aligned _ _ (d:=dst k) (e:=dst w) (by omega_using [dhi]) (by have := dst_bounds (show w<24 by omega_using [hn, hk, hw]);omega_using [this])
      dal (dst_bounds (by omega_using [hn, hk, hw])).2.2]
    by_cases he:w=k
    · subst w
      rw [ite_eq_left rfl]
    · have hne:dst w≠dst k := by
        simp only [dst,VG.Impl.X448.AArch64.slot]
        omega_using [he]
      rw [ite_eq_right hne]
      exact tv w (by omega_using [hw, he])
  · rw [um]
    have dh:=dst_span hn hk
    exact fo.trans ((VG.Proof.X448.AArch64.writeW_outside _ _ _ (by omega_using [dhi])).mono dh.1 dh.2)

end VG.Proof.Ed448.AArch64.Sparse

end

/-! Direct public indexing of the immutable odd affine base-point table. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Proof.X448.AArch64 (Scr Keeps Outside off ofs word)
open VG.Proof.Ed448.AArch64.Window (dst)

structure BaseTableAt (s:State) (base p:Addr) : Prop where
  read : InRegions (s.rd++s.wr) p 8192
  far : ∀ i<8192,8192≤ofs base (p+BitVec.ofNat 64 i)
  val : ∀ i<1024,s.mem.readW (p+BitVec.ofNat 64 (8*i)) 64=baseWord i

private theorem address_fact : ∀ m<128,
    (BitVec.ofNat 64 m>>>1)<<<7=BitVec.ofNat 64 (128*(m/2)) := by decide +kernel

private def baseAddress : List Instr :=
  [.lsr .x .x11 .x11 1,.adrSym .x8 baseSym,.lsl .x .x9 .x11 7,.add .x .x8 .x8 .x9]

private theorem baseAddress_ok {s:State} {m:Nat} (hm:m<128)
    (h11:s.gpr .x11=BitVec.ofNat 64 m) :
    WP isa (.block baseAddress) s fun t =>
      t.gpr .x8=off (s.syms baseSym) (128*(m/2)) ∧
      Keeps [.x11,.x8,.x9] s t ∧ t.mem=s.mem := by
  apply WP.of_runBlock
  simp only [baseAddress,runBlock_cons,runStep_some,runBlock_nil,exec,State.read,Size.bits,
    Nat.reduceLT,ite_true,BitVec.setWidth_eq,h11,State.write,
    ite_false,reduceCtorEq,address_fact m hm,Option.some.injEq,exists_eq_left']
  refine ⟨by trivial,⟨fun r hr => ?_,rfl,rfl⟩,by trivial⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
  simp only [hr.1,hr.2.1,hr.2.2,ite_false]

theorem selectBase_ok {s:State} {base:Addr} (hs:Scr s base)
    (ht:BaseTableAt s base (s.syms baseSym)) {m:Nat}
    (hm:m<128) (h11:s.gpr .x11=BitVec.ofNat 64 m) :
    WP isa (.block selectBase) s fun t =>
      (∀ w<16,word t.mem base (dst w)=baseWord (16*(m/2)+w)) ∧
      Outside base 832 192 s.mem t.mem ∧ Keeps [.x11,.x8,.x9,.x4] s t := by
  have he:selectBase=baseAddress++copyWords 16 0:=rfl
  rw [he,WP.block_append_iff]
  refine WP.mono (baseAddress_ok hm h11) fun a ⟨a8,ka,am⟩ => ?_
  have ho:∀ w,off (s.syms baseSym) (128*(m/2))+BitVec.ofNat 64 (0+8*w)=
      s.syms baseSym+BitVec.ofNat 64 (8*(16*(m/2)+w)) := by
    intro w
    rw [off,Offset.add_add]
    exact congrArg (fun n => s.syms baseSym+BitVec.ofNat 64 n) (by omega_using [])
  refine WP.mono (copyWords_ok (n:=16) (a:=0) (hs.of_keeps ka (by decide)) a8 (by decide) (by decide) (by decide)
    (fun w hw => by
      rw [ka.2.1,ka.2.2,ho w]
      exact VG.CallLay.inRegions_sub ht.read (by omega_using [hm, hw]) (by decide))
    (fun w hw j hj => by
      rw [ho w,Offset.add_add]
      exact Nat.le_trans (by decide) (ht.far _ (by omega_using [hm, hw, hj])))) fun t ⟨tv,fo,kt⟩ => ?_
  refine ⟨fun w hw => ?_,?_,(ka.mono (by decide)).trans (kt.mono (by decide))⟩
  · rw [tv w hw,ho w,am,ht.val _ (by omega_using [hm, hw])]
  · rw [am] at fo
    exact fo

end VG.Proof.Ed448.AArch64.Sparse
