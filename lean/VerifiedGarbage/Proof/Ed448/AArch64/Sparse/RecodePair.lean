module

public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Recode
public import VerifiedGarbage.Impl.Ed448.AArch64.VerifyWindow
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Core
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.JointDigits
public import VerifiedGarbage.Proof.Ed448.WnafWide.Word
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Mem
public import VerifiedGarbage.Spec.Ed448.Contract
import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Recode
import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Step
import VerifiedGarbage.Proof.Ed448.AArch64.VerifyBits
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.X448.AArch64.BitWrite
import VerifiedGarbage.Proof.X448.AArch64.Iter


/-! The two public digit buffers are disjoint from field slots, key entries,
challenge bytes and the verifier's saved state. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.X448.AArch64 (slot)
open VG.Impl.Ed448.AArch64 (TAB)
open VG.Proof.X448.AArch64 (Outside off ofs)
open VG.Proof.X448.AArch64.Weak (Index)
open VG.Proof.X448.AArch64.Fast (BEnv)

theorem buffer_bounds {base:Addr} {m m':Mem} {o n:Nat} (h:Outside base o n m m')
    (ho:2880≤o) (hb:BEnv m base) : BEnv m' base:=by
  intro i j hj
  have hi:=i.isLt
  rw [h.limbs (Or.inl (by simp only [slot];omega_using [ho])) (by simp only [slot];omega_using []) (by omega_using [hj])]
  exact hb i j hj

theorem buffer_table {base:Addr} {m m':Mem} {o n:Nat} (h:Outside base o n m m')
    (ho:o+n≤TAB ∨ TAB+1536≤o) {P:Spec.Ed448.Point} (ht:OddTabOk m base P 8) : OddTabOk m' base P 8:=by
  have hm:∀ e<8,∀ w<24,Window.tw m' base e w=Window.tw m base e w:=by
    intro e he w hw
    exact h.word (by omega_using [ho, he, hw]) (by simp only [TAB];omega_using [he, hw])
  intro e he
  refine ⟨?_,fun w hw => ?_⟩
  · rw [Window.TPt_of_tw (hm e he)]
    exact (ht e he).1
  · rw [hm e he w hw]
    exact (ht e he).2 w hw

theorem buffer_xbounds {base:Addr} {m m':Mem} {o n:Nat} (h:Outside base o n m m')
    (ho:o+n≤TAB ∨ TAB+1536≤o)
    (hx:∀ e<8,∀ w<8,(Window.tw m base e w).toNat<VG.Proof.Curve448.AArch64.Fast.Mb) :
    ∀ e<8,∀ w<8,(Window.tw m' base e w).toNat<VG.Proof.Curve448.AArch64.Fast.Mb:=by
  intro e he w hw
  rw [Window.tw,h.word (by omega_using [ho, he, hw]) (by simp only [TAB];omega_using [he, hw])]
  exact hx e he w hw

theorem buffer_bytes {base:Addr} {m m':Mem} {o n d k:Nat} (h:Outside base o n m m')
    (ho:d+k≤o ∨ o+n≤d) (hd:d+k≤8192) :
    Spec.Ed448.bytesAt m' (off base d) k=Spec.Ed448.bytesAt m (off base d) k:=by
  unfold Spec.Ed448.bytesAt
  apply List.map_congr_left
  intro i hi
  have hi':i<k:=List.mem_range.mp hi
  exact h _ (by rw [VG.Proof.X448.AArch64.ofs_off base (by omega_using [hd, hi'])];omega_using [ho, hi'])

theorem buffer_baseTable {base p:Addr} {s t:State} {o n:Nat} (h:Outside base o n s.mem t.mem)
    (ho:o+n≤8192) (hr:t.rd++t.wr=s.rd++s.wr) (ht:BaseTableAt s base p) : BaseTableAt t base p:=by
  refine ⟨hr ▸ ht.read,ht.far,fun i hi => ?_⟩
  rw [←ht.val i hi]
  apply Mem.readW_congr
  intro j hj
  have he:p+BitVec.ofNat 64 (8*i)+BitVec.ofNat 64 j=p+BitVec.ofNat 64 (8*i+j):=
    Offset.add_add _ _ _
  rw [he]
  exact h _ (Or.inr (Nat.le_trans ho (ht.far _ (by omega_using [hi, hj]))))

end VG.Proof.Ed448.AArch64.Sparse

end

/-! ### `Ed448.AArch64.Sparse.Copy`, which only this module used -/

section

/-! Preserve signature digits while the challenge reuses the bit buffer. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.X448.AArch64 (BITS)
open VG.Proof.X448.AArch64 (Scr Keeps Outside off word read8_eq write8_eq word_write writeW_outside)

private theorem copySetup_ok {s:State} {base:Addr} (hs:Scr s base) :
    WP isa (.block [.addImm .x .x10 .x3 3400,.addImm .x .x10 .x10 3400,.addImm .x .x2 .x3 BITS,
      .movz .x .x9 58 0]) s fun u =>
      u.gpr .x10=off base SDIG ∧ u.gpr .x2=off base BITS ∧ u.gpr .x9=BitVec.ofNat 64 58 ∧
      Keeps [.x2,.x9,.x10] s u ∧ u.mem=s.mem := by
  have eb:BITS<4096:=by decide
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,State.read,Size.bits,Nat.reduceLT,eb,
    Nat.reduceMul,BitVec.shiftLeft_zero,ite_true,ite_false,reduceCtorEq,
    RegUpd.gpr_write,BitVec.setWidth_eq,hs.x3,Option.some.injEq,exists_eq_left']
  refine ⟨?_,by trivial,by trivial,⟨fun r hr => ?_,rfl,rfl⟩,rfl⟩
  · rw [Offset.add_add]
    rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [RegUpd.gpr_write,hr.1,hr.2.1,hr.2.2,ite_false]

private theorem copyWord_ok {s:State} {base:Addr} (hs:Scr s base) {i:Nat} (hi:i<58)
    (hp:s.gpr .x10=off base (SDIG+8*i)) (hq:s.gpr .x2=off base (BITS+8*i))
    (hc:s.gpr .x9=BitVec.ofNat 64 (58-i)) :
    WP isa (.block copyWord) s fun u =>
      u.mem=s.mem.writeW (off base (SDIG+8*i)) (word s.mem base (BITS+8*i)) ∧
      u.gpr .x10=off base (SDIG+8*(i+1)) ∧ u.gpr .x2=off base (BITS+8*(i+1)) ∧
      u.gpr .x9=BitVec.ofNat 64 (58-(i+1)) ∧ Keeps [.x2,.x4,.x9,.x10] s u := by
  have hr:=hs.read (d:=BITS+8*i) (n:=8) (by simp only [BITS];omega_using [hi])
  have hw:=hs.write (d:=SDIG+8*i) (n:=8) (by simp only [SDIG];omega_using [hi])
  have ea:∀ d,off base (d+8*i)+BitVec.ofNat 64 8=off base (d+8*(i+1)):=fun d =>
    Offset.add_add _ _ _
  have ec:BitVec.ofNat 64 (58-i)-BitVec.ofNat 64 1=BitVec.ofNat 64 (58-(i+1)):=by
    rw [show 58-i=58-(i+1)+1 by omega_using [hi],BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  apply WP.of_runBlock
  simp only [copyWord,runBlock_cons,runStep_some,runBlock_nil,exec,State.read,Size.bits,Size.bytes,addr,
    Nat.zero_mod,Nat.reduceMul,Nat.reduceLT,and_self,ite_true,hq,hp,BitVec.add_zero,
    State.load,State.store,hr,hw,read8_eq,write8_eq,RegUpd.gpr_write,RegUpd.rd_write,RegUpd.wr_write,RegUpd.mem_write,
    BitVec.setWidth_eq,Option.bind_some,Option.map_some,reduceCtorEq,ite_false,hc,Option.some.injEq,exists_eq_left']
  refine ⟨by trivial,ea _,ea _,ec,⟨fun r h => ?_,rfl,rfl⟩⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  simp only [RegUpd.gpr_write,h.1,h.2.1,h.2.2.1,h.2.2.2,ite_false]

private theorem copyExit : ∀ i<58,(BitVec.ofNat 64 (58-(i+1))!=0)=decide (i+1≠58):=by decide +kernel

private theorem copyLoop_ok {s:State} {base:Addr} (hs:Scr s base)
    (hp:s.gpr .x10=off base SDIG) (hq:s.gpr .x2=off base BITS) (hc:s.gpr .x9=BitVec.ofNat 64 58) :
    WP isa (.loop (.block copyWord) (.nonzero .x .x9)) s fun u =>
      (∀ i<58,word u.mem base (SDIG+8*i)=word s.mem base (BITS+8*i)) ∧
      Outside base SDIG 464 s.mem u.mem ∧ Keeps [.x2,.x4,.x9,.x10] s u := by
  refine WP.loop (M:=isa) (fun n (t:State) => ∃ i,n=58-i ∧ i<58 ∧
      t.gpr .x10=off base (SDIG+8*i) ∧ t.gpr .x2=off base (BITS+8*i) ∧ t.gpr .x9=BitVec.ofNat 64 (58-i) ∧
      (∀ j < i, word t.mem base (SDIG+8*j)=word s.mem base (BITS+8*j)) ∧
      Outside base SDIG 464 s.mem t.mem ∧ Keeps [.x2,.x4,.x9,.x10] s t) ?_ 58 s
    ⟨0,rfl,by decide,hp,hq,hc,fun _ h => absurd h (Nat.not_lt_zero _),Outside.refl _ _ _ _,Keeps.refl _ _⟩
  rintro n t ⟨i, rfl, hi, tp,tq,tc,ht,fo,kt⟩
  refine WP.mono (copyWord_ok (hs.of_keeps kt (by decide)) hi tp tq tc) fun u ⟨um,up,uq,uc,ku⟩ => ?_
  have hsrc:word t.mem base (BITS+8*i)=word s.mem base (BITS+8*i):=
    fo.word (Or.inl (by simp only [BITS,SDIG];omega_using [hi])) (by simp only [BITS];omega_using [hi])
  have hd:∀ j < i+1, word u.mem base (SDIG+8*j)=word s.mem base (BITS+8*j):=by
    intro j hj
    rw [um,word_write _ base (by simp only [SDIG];omega_using [hi]) (by simp only [SDIG];omega_using [hi,hj])]
    by_cases he:j=i
    · rw [ite_eq_left he,hsrc,he]
    · rw [ite_eq_right he]
      exact ht j (by omega_using [hj,he])
  have fu:Outside base SDIG 464 s.mem u.mem:=by
    rw [um]
    exact fo.trans ((writeW_outside _ _ _ (by simp only [SDIG];omega_using [hi])).mono
      (by omega_using []) (by omega_using [hi]))
  simp only [eval,State.read,BitVec.setWidth_eq,uc,copyExit i hi]
  by_cases hn:i+1=58
  · refine .inl ⟨by simp only [hn,ne_eq,not_true_eq_false,decide_false],fun j hj => hd j (by omega_using [hj,hn]),fu,kt.trans ku⟩
  · exact .inr ⟨by simp only [ne_eq,hn,not_false_eq_true,decide_true],58-(i+1),by omega_using [hi],i+1,rfl,
      by omega_using [hi,hn],up,uq,rfl,hd,fu,kt.trans ku⟩

private theorem word_byte (m:Mem) (base:Addr) (d:Nat) {j:Nat} (hj:j<8) :
    (word m base d).extractLsb' (8*j) 8=m (off base (d+j)) := by
  have h:=Mem.extractLsb'_read m (off base d) (n:=8) hj
  rw [read8_eq] at h
  rw [word,h,off,off,Offset.add_add]

theorem copySignatureDigits_ok {s:State} {base:Addr} (hs:Scr s base) :
    WP isa copySignatureDigits s fun u =>
      (∀ i<464,u.mem (off base (SDIG+i))=s.mem (off base (BITS+i))) ∧
      Outside base SDIG 464 s.mem u.mem ∧ Keeps [.x2,.x4,.x9,.x10] s u := by
  unfold copySignatureDigits
  refine WP.seq (WP.mono (copySetup_ok hs) fun t ⟨tp,tq,tc,kt,tm⟩ => ?_)
  refine WP.mono (copyLoop_ok (hs.of_keeps kt (by decide)) tp tq tc) fun u ⟨hd,fo,ku⟩ => ?_
  rw [tm] at hd fo
  refine ⟨fun i hi => ?_,fo,(kt.mono (by decide)).trans ku⟩
  have h:=congrArg (BitVec.extractLsb' (8*(i%8)) 8) (hd (i/8) (by omega_using [hi]))
  rw [word_byte _ _ _ (Nat.mod_lt _ (by decide)),word_byte _ _ _ (Nat.mod_lt _ (by decide)),
    Nat.add_assoc,Nat.add_assoc,Nat.div_add_mod] at h
  exact h

end VG.Proof.Ed448.AArch64.Sparse

end

end

/-! Recode both complete public scalars and run the shared sparse multiplier. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.AArch64 (KB bitsAt)
open VG.Impl.Ed448.WnafWide (digitAt scalarLimit)
open VG.Impl.X448.AArch64 (BITS ACC)
open VG.Proof.X448.AArch64 (Scr Keeps Outside off ofs)
open VG.Proof.X448.AArch64.Fast (BEnv)
open VG.Proof.Curve448.AArch64.Fast (Mb)
open VG.Proof.Ed448 (Rep baseAff dZ)
open VG.Proof.EdwardsLaw (EPoint)
open VG.Proof.X448.AArch64.Base (pt)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

/-- Recoding touches only the two public digit buffers. -/
structure PairOut (s:State) (base:Addr) (P:Spec.Ed448.Point) (S K:Nat) (t:State) : Prop where
  scr : Scr t base
  bnd : BEnv t.mem base
  tab : OddTabOk t.mem base P 8
  xb : ∀ e<8,∀ w<8,(Window.tw t.mem base e w).toNat<Mb
  bt : BaseTableAt t base (t.syms baseSym)
  sd : ∀ i<464,t.mem (off base (SDIG+i))=BitVec.ofInt 8 (digitAt true S i)
  kd : ∀ i<464,t.mem (off base (BITS+i))=BitVec.ofInt 8 (digitAt false K i)
  chk : t.gpr .x20=s.gpr .x20
  rd : t.rd=s.rd
  wr : t.wr=s.wr
  mem : ∀ x,(ofs base x<BITS ∨ BITS+472≤ofs base x) →
    (ofs base x<SDIG ∨ SDIG+464≤ofs base x) → t.mem x=s.mem x

theorem recodePair_ok {s:State} {base:Addr} {P:Spec.Ed448.Point} {S K:Nat}
    (hs:Scr s base) (hb:BEnv s.mem base) (ht:OddTabOk s.mem base P 8)
    (hxb:∀ e<8,∀ w<8,(Window.tw s.mem base e w).toNat<Mb)
    (hbt:BaseTableAt s base (s.syms baseSym)) (hS:S<scalarLimit) (hK:K<scalarLimit)
    (hsd:∀ i<456,s.mem (off base (BITS+i))=BitVec.ofNat 8 (WnafWide.bit S i))
    (hkv:Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem (off base KB) 57)=K) :
    WP isa recodePair s (PairOut s base P S K):=by
  unfold recodePair
  refine WP.seq (WP.mono_syms (recodeBits_ok true hs hS hsd) fun a ha asy => ?_)
  refine WP.seq (WP.mono_syms (copySignatureDigits_ok ha.scr) fun b ⟨bd,bo,bk⟩ bsy => ?_)
  have bs:Scr b base:=ha.scr.of_keeps bk (by decide)
  have bkbytes:Spec.Ed448.bytesAt b.mem (off base KB) 57=Spec.Ed448.bytesAt s.mem (off base KB) 57:=
    (buffer_bytes bo (Or.inl (by decide)) (by decide)).trans
      (buffer_bytes ha.mem (Or.inl (by decide)) (by decide))
  refine WP.seq (WP.mono_syms (VG.Proof.Ed448.AArch64.bitsAt_disjoint_ok bs bs.x3
    (src:=.x3) (so:=KB) (d1:=0) (d2:=BITS) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q hq => bs.read (by simp only [KB];omega_using [hq]))
    (fun q hq => Or.inl (by
      rw [VG.Proof.X448.AArch64.ofs_off' base (by simp only [KB];omega_using [hq])]
      simp only [KB,BITS]
      omega_using [hq]))) fun c ⟨cg,cr,cw,co,cd⟩ csy => ?_)
  have ck:Keeps (.x8::VG.Proof.Ed448.AArch64.bitAtRegs) b c:=⟨cg,cr,cw⟩
  have cs:Scr c base:=bs.of_keeps ck (by decide)
  have cko:Outside base BITS 472 b.mem c.mem:=co.mono (by decide) (by decide)
  have cb:BEnv c.mem base:=buffer_bounds cko (by decide)
    (buffer_bounds bo (by decide) (buffer_bounds ha.mem (by decide) hb))
  have cbits:∀ i<456,c.mem (off base (BITS+i))=BitVec.ofNat 8 (WnafWide.bit K i):=by
    intro i hi
    have h:=cd i hi
    simp only [Nat.zero_add] at h
    rw [bkbytes,hkv] at h
    simpa only [WnafWide.bit,Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod] using h
  refine WP.mono_syms (recodeBits_ok false cs hK cbits) fun d hd dsy => ?_
  have db:BEnv d.mem base:=buffer_bounds hd.mem (by decide) cb
  have dt:OddTabOk d.mem base P 8:=
    buffer_table hd.mem (Or.inl (by decide))
      (buffer_table cko (Or.inl (by decide))
        (buffer_table bo (Or.inr (by decide)) (buffer_table ha.mem (Or.inl (by decide)) ht)))
  have dx:∀ e<8,∀ w<8,(Window.tw d.mem base e w).toNat<Mb:=
    buffer_xbounds hd.mem (Or.inl (by decide))
      (buffer_xbounds cko (Or.inl (by decide))
        (buffer_xbounds bo (Or.inr (by decide)) (buffer_xbounds ha.mem (Or.inl (by decide)) hxb)))
  have bt:BaseTableAt d base (d.syms baseSym):=by
    rw [dsy,csy,bsy,asy]
    exact buffer_baseTable hd.mem (by decide) (by rw [hd.keep.2.1,hd.keep.2.2])
      (buffer_baseTable cko (by decide) (by rw [cr,cw])
        (buffer_baseTable bo (by decide) (by rw [bk.2.1,bk.2.2])
          (buffer_baseTable ha.mem (by decide) (by rw [ha.keep.2.1,ha.keep.2.2]) hbt)))
  have ds:∀ i<464,d.mem (off base (SDIG+i))=BitVec.ofInt 8 (digitAt true S i):=by
    intro i hi
    rw [hd.mem _ (Or.inr (by
      rw [VG.Proof.X448.AArch64.ofs_off' base (by simp only [SDIG];omega_using [hi])]
      simp only [BITS,SDIG];omega_using [])),cko _ (Or.inr (by
      rw [VG.Proof.X448.AArch64.ofs_off' base (by simp only [SDIG];omega_using [hi])]
      simp only [BITS,SDIG];omega_using [])),bd i hi]
    exact ha.digits i hi
  refine ⟨hd.scr,db,dt,dx,bt,ds,hd.digits,?_,?_,?_,?_⟩
  · rw [hd.keep.1 _ (by decide),ck.1 _ (by decide),bk.1 _ (by decide),ha.keep.1 _ (by decide)]
  · rw [hd.keep.2.1,cr,bk.2.1,ha.keep.2.1]
  · rw [hd.keep.2.2,cw,bk.2.2,ha.keep.2.2]
  · intro x hbits hsig
    rw [hd.mem x hbits,cko x hbits,bo x hsig,ha.mem x hbits]

end VG.Proof.Ed448.AArch64.Sparse
