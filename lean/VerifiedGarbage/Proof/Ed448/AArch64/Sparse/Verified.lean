module

public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse
public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Recode
public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Table
public import VerifiedGarbage.Impl.Ed448.AArch64.VerifyEquation
public import VerifiedGarbage.Impl.Ed448.AArch64.VerifyWindow
public import VerifiedGarbage.Impl.Ed448.WnafWide
public import VerifiedGarbage.Impl.X448.AArch64.Fast
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.AsFn
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.Call
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Core
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.JointDigits
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Local
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.TimingAdd
public import VerifiedGarbage.Proof.Ed448.AArch64.VerifyChecks
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.CopyK
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.Front
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.Move
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.TableInit
public import VerifiedGarbage.Proof.Ed448.Ref
public import VerifiedGarbage.Proof.Ed448.WnafWide.Word
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Base.AddDefs
public import VerifiedGarbage.Proof.X448.AArch64.Env
public import VerifiedGarbage.Proof.X448.AArch64.Fast.VSave
public import VerifiedGarbage.Proof.X448.AArch64.Mem
public import VerifiedGarbage.Proof.X448.AArch64.Weak.Env
public import VerifiedGarbage.Spec.Ed448.Contract
public import VerifiedGarbage.Spec.X448
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.AArch64.Target
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import VerifiedGarbage.Impl.Ed448.AArch64.ScalarBase
import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Joint
import VerifiedGarbage.Proof.Curve448.AArch64.Fast.Prelude
import VerifiedGarbage.Proof.Curve448.AArch64.Stage
import VerifiedGarbage.Proof.Ed448.AArch64.Point56.MulSlots
import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Recode
import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Step
import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.TimingDigits
import VerifiedGarbage.Proof.Ed448.AArch64.VerifyBits
import VerifiedGarbage.Proof.Ed448.AArch64.VerifyCT.Erase
import VerifiedGarbage.Proof.Ed448.AArch64.Window.Checks
import VerifiedGarbage.Proof.Ed448.Group.Decode
import VerifiedGarbage.Proof.Ed448.Group.Projective
import VerifiedGarbage.Proof.Ed448.Scalar
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.TaintSplit
import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Framework.AArch64.TaintSymMono
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.X448.AArch64.Base.Add
import VerifiedGarbage.Proof.X448.AArch64.BitWrite
import VerifiedGarbage.Proof.X448.AArch64.Fast.Erase
import VerifiedGarbage.Proof.X448.AArch64.Finish
import VerifiedGarbage.Proof.X448.AArch64.Iter
import VerifiedGarbage.Proof.X448.AArch64.Main
import VerifiedGarbage.Proof.X448.AArch64.Weak.Iter
import VerifiedGarbage.TCB.Artifact
meta import VerifiedGarbage.Impl.Ed448.AArch64.Sparse
meta import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Joint
meta import VerifiedGarbage.Impl.Ed448.WnafWide
meta import VerifiedGarbage.Proof.Ed448.AArch64.VerifyCT.Erase
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSymMono
meta import VerifiedGarbage.Proof.X448.AArch64.Fast.Erase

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

/-- All mutable regions used by recoding and joint point arithmetic. -/
def FullJointFrame (base:Addr) (m m':Mem) : Prop :=
  ∀ x,(ofs base x<64 ∨ 2880≤ofs base x) →
    (ofs base x<ACC ∨ ACC+1152≤ofs base x) →
    (ofs base x<GSAVE ∨ GSAVE+64≤ofs base x) →
    (ofs base x<BITS ∨ BITS+472≤ofs base x) →
    (ofs base x<SDIG ∨ SDIG+464≤ofs base x) → m' x=m x

theorem FullJointFrame.word {base:Addr} {m m':Mem} (h:FullJointFrame base m m') {d:Nat}
    (h1:d+8≤64 ∨ 2880≤d) (h2:d+8≤ACC ∨ ACC+1152≤d)
    (h3:d+8≤GSAVE ∨ GSAVE+64≤d) (h4:d+8≤BITS ∨ BITS+472≤d)
    (h5:d+8≤SDIG ∨ SDIG+464≤d) (hd:d+8≤8192) :
    VG.Proof.X448.AArch64.word m' base d=VG.Proof.X448.AArch64.word m base d:=by
  apply Mem.readW_congr
  intro i hi
  exact h _ (by rw [VG.Proof.X448.AArch64.ofs_off base (by omega_using [hd, hi])];omega_using [h1, hi])
    (by rw [VG.Proof.X448.AArch64.ofs_off base (by omega_using [hd, hi])];omega_using [h2, hi])
    (by rw [VG.Proof.X448.AArch64.ofs_off base (by omega_using [hd, hi])];omega_using [h3, hi])
    (by rw [VG.Proof.X448.AArch64.ofs_off base (by omega_using [hd, hi])];omega_using [h4, hi])
    (by rw [VG.Proof.X448.AArch64.ofs_off base (by omega_using [hd, hi])];omega_using [h5, hi])

structure FullJointOut (s:State) (base:Addr) (P:Spec.Ed448.Point) (S K:Nat) (t:State) : Prop where
  core : Core base t
  rep : ∀ a:EPoint dZ,Rep P a → Rep (pt (EV t.mem base) 3 4 5) ((S:Int) • baseAff+(K:Int) • a)
  chk : t.gpr .x20=s.gpr .x20
  rd : t.rd=s.rd
  wr : t.wr=s.wr
  mem : FullJointFrame base s.mem t.mem

theorem joint_ok (hA:AffineOk) {s:State} {base:Addr} {P:Spec.Ed448.Point} {S K:Nat}
    (hs:Scr s base) (hb:BEnv s.mem base) (ht:OddTabOk s.mem base P 8)
    (hxb:∀ e<8,∀ w<8,(Window.tw s.mem base e w).toNat<Mb)
    (hbt:BaseTableAt s base (s.syms baseSym)) (hS:S<scalarLimit) (hK:K<scalarLimit)
    (hsd:∀ i<456,s.mem (off base (BITS+i))=BitVec.ofNat 8 (WnafWide.bit S i))
    (hkv:Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem (off base KB) 57)=K) :
    WP isa joint s (FullJointOut s base P S K):=by
  unfold joint
  refine WP.seq (WP.mono (recodePair_ok hs hb ht hxb hbt hS hK hsd hkv) fun d hd => ?_)
  refine WP.mono (jointDigits_ok hA hd.scr hd.bnd hd.tab hd.xb hd.bt hS hK hd.sd hd.kd) fun t jt => ?_
  refine ⟨jt.core,jt.rep,jt.chk.trans hd.chk,jt.rd.trans hd.rd,jt.wr.trans hd.wr,?_⟩
  intro x hx hy hz hbits hsig
  rw [jt.mem x hx hy hz,hd.mem x hbits hsig]

end VG.Proof.Ed448.AArch64.Sparse

end

/-! ### `Ed448.AArch64.Window.Persist`, which the modules that import this one used -/

section

/-!
# Ed448 verification on AArch64: what every phase keeps

Untrusted: everything here is checked by Lean. The saved registers and the
challenge's copy (`Persist`), kept by a frame that keeps their bytes
(`Persist.of_frame`), such as the field operations' (`Outside2`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Window

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.X448.AArch64 (ld st slot ACC BITS)
open VG.Impl.X448.AArch64.Fast (saved SAVE VSAVE)
open VG.Proof.X448.AArch64 (Scr Keeps off word limbs Outside Outside2 ofs Saved)
open VG.Proof.X448.AArch64.Fast (SavedX SavedV)
open VG.Proof.X448.AArch64.Base (Bits)
open VG.Spec.Ed448 (Point)

/-- The saved registers and the challenge's copy. -/
structure Persist (base : Addr) (g : Reg → BitVec 64) (gv : VReg → BitVec 128) (b : Nat → BitVec 8) (m : Mem) :
    Prop where
  saved : Saved base g m
  savedX : SavedX base g m
  savedV : SavedV base gv m
  lrs : VG.Proof.Ed448.AArch64.LrSaved base g m
  kb : KBytes base m b

/-- A frame that keeps `[0, 64)`, `[2880, 3072)` and `[4736, 4864)`. -/
theorem Persist.of_frame {base : Addr} {g gv b} {m m' : Mem} (h : Persist base g gv b m)
    (hf : ∀ x, (ofs base x < 64 ∨ (2880 ≤ ofs base x ∧ ofs base x < 3072) ∨
      (4736 ≤ ofs base x ∧ ofs base x < 4864)) → m' x = m x) : Persist base g gv b m' := by
  have hw : ∀ d, (d + 8 ≤ 64 ∨ (2880 ≤ d ∧ d + 8 ≤ 3072)) → d + 8 ≤ 8192 → word m' base d = word m base d :=
    fun d hd hd' => Mem.readW_congr fun i hi => (hf _ (by
      rw [VG.Proof.X448.AArch64.ofs_off base (by omega_using [hd, hi])]; omega_using [hd, hi])).symm |>.symm
  have hV : VSAVE = 4736 := rfl
  have hS : SAVE = 2880 := rfl
  refine ⟨⟨(hw 0 (by decide) (by decide)).trans h.saved.1, (hw 8 (by decide) (by decide)).trans h.saved.2⟩,
    fun k hk => (hw _ (by omega_using [hS, hk]) (by omega_using [hS, hk])).trans (h.savedX k hk),
    h.savedV.frame fun d h1 h2 => hf _ (by rw [ofs_off0' base (by omega_using [hV, h2])]; omega_using [hV, h1, h2]),
    (hw LRS (by simp only [LRS]; omega_using []) (by simp only [LRS]; omega_using [])).trans h.lrs,
    h.kb.of_frame fun i hi => hf _ (by rw [kb_ofs base hi]; simp only [KB]; omega_using [hi])⟩

theorem Persist.outside2 {base : Addr} {g gv b} {m m' : Mem} (h : Persist base g gv b m)
    (hf : Outside2 base 64 2816 ACC 1152 m m') : Persist base g gv b m' :=
  h.of_frame fun x hx => hf x (by omega_using [hx]) (by simp only [ACC]; omega_using [hx])

end VG.Proof.Ed448.AArch64.Window

end

end

/-! Normalize negative A's X coordinate once to the product output bound. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.X448.AArch64 (slot)
open VG.Proof.X448.AArch64 (Scr)
open VG.Proof.X448.AArch64.Weak (Index)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd FKeep Same)
open VG.Proof.Curve448.AArch64.Fast (Mb)
open VG.Proof.Ed448.AArch64.Window (slotPt)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

theorem normalizeKey_ok {s:State} {base:Addr} (hs:Scr s base) (hb:BEnv s.mem base) :
    WP isa normalizeKey s fun t =>
      FKeep base s t ∧ BEnv t.mem base ∧ Bnd Mb t.mem base (slot 6) ∧
      Same base [6,20] s.mem t.mem ∧ slotPt t.mem base=slotPt s.mem base := by
  unfold normalizeKey
  refine WP.seq (WP.mono (constE hs hb 20 1) fun a ⟨ab,asm,ae,_,ao,ak⟩ => ?_)
  have af:FKeep base s a:=⟨ak.mono (by decide),fun x hx _ => ao x (by simp only [slot] at hx ⊢;omega_using [hx])⟩
  refine Point56.mulOpK (af.scr hs) ab 6 6 20 (Or.inr (by decide))
    fun t tk tb tm tsm te => WP.block_nil ?_
  refine ⟨af.trans tk,tb,tm,?_,?_⟩
  · exact VG.Proof.X448.AArch64.Base.Same.mono (asm.append tsm) (by decide)
  · rw [slotPt,slotPt,te,ae]
    change (⟨EV s.mem base 6*1,EV s.mem base 7,1⟩:VG.Spec.Ed448.Point)=_
    rw [Fin.mul_one]

end VG.Proof.Ed448.AArch64.Sparse

end

/-! The complete 57-byte scalar range, expressed without default power-instance changes. -/

@[expose] public section

namespace VG.Proof.Ed448.WnafWide

theorem scalarLimit_eq : Impl.Ed448.WnafWide.scalarLimit=(256:Nat)^57:=by decide +kernel

end VG.Proof.Ed448.WnafWide

end

/-!
# Ed448 verification on AArch64: the result

Untrusted: everything here is checked by Lean. `wfinish`: slots 12 and 13,
then 14 and 15, compared by two passes of `wcmp` (`eqSlotsF_ok`, each check
ORed into `x20`, then slots 14 and 15 copied into 12 and 13; `wloop_ok`), the
result `x0 = (x20 == 0)`, and the callee-saved registers restored
(`wfinish_ok`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Window

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.X448.AArch64 (ld st slot ACC X2)
open VG.Impl.X448.AArch64.Fast (saved)
open VG.Proof.X448.AArch64 (Scr Keeps off word limbs Outside Outside2 ofs Saved restore_ok workRegs)
open VG.Proof.X448.AArch64.Weak (Index Env)
open VG.Proof.X448.AArch64.Fast (SavedX SavedV restoreX_ok)
open VG.Proof.Ed448.AArch64 (CFrame CKeep eqSlotsF_ok isZero_ok or_eq_zero64)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

/-! ## What the comparisons write -/

/-- Memory beyond `X2`, `CAN`, the coefficients and slots 12–13 is unchanged. -/
def LFrame (base : Addr) (m m' : Mem) : Prop :=
  ∀ x, (ofs base x < X2 ∨ X2 + 128 ≤ ofs base x) → (ofs base x < CAN ∨ CAN + 128 ≤ ofs base x) →
    (ofs base x < ACC ∨ ACC + 512 ≤ ofs base x) → (ofs base x < slot 12 ∨ slot 14 ≤ ofs base x) → m' x = m x

theorem LFrame.trans {base : Addr} {m₁ m₂ m₃ : Mem} (h₁ : LFrame base m₁ m₂) (h₂ : LFrame base m₂ m₃) :
    LFrame base m₁ m₃ := fun x a b c d => (h₂ x a b c d).trans (h₁ x a b c d)

theorem LFrame.of_c {base : Addr} {m m' : Mem} (h : CFrame base m m') : LFrame base m m' :=
  fun x a b c _ => h x a b c

theorem LFrame.of_out {base : Addr} {m m' : Mem} {o : Nat} (ho : slot 12 ≤ o ∧ o + 128 ≤ slot 14)
    (h : Outside base o 128 m m') : LFrame base m m' :=
  fun x _ _ _ d => h x (by omega_arith)

theorem LFrame.word {base : Addr} {m m' : Mem} (h : LFrame base m m') {d : Nat}
    (h1 : d + 8 ≤ X2 ∨ X2 + 128 ≤ d) (h2 : d + 8 ≤ CAN ∨ CAN + 128 ≤ d) (h3 : d + 8 ≤ ACC ∨ ACC + 512 ≤ d)
    (h4 : d + 8 ≤ slot 12 ∨ slot 14 ≤ d) (hd : d + 8 ≤ 8192) : word m' base d = word m base d :=
  Mem.readW_congr fun i hi => h _ (by
      simp only [ofs]; rw [Offset.add_add, Mem.sub_ofNat_toNat base (by omega_arith)]; omega_arith)
    (by simp only [ofs]; rw [Offset.add_add, Mem.sub_ofNat_toNat base (by omega_arith)]; omega_arith)
    (by simp only [ofs]; rw [Offset.add_add, Mem.sub_ofNat_toNat base (by omega_arith)]; omega_arith)
    (by simp only [ofs]; rw [Offset.add_add, Mem.sub_ofNat_toNat base (by omega_arith)]; omega_arith)

theorem LFrame.saved {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : LFrame base m m') (hs : Saved base g m) :
    Saved base g m' :=
  ⟨(h.word (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (by decide)).trans hs.1,
    (h.word (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (by decide)).trans hs.2⟩

theorem LFrame.lrs {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : LFrame base m m')
    (hs : VG.Proof.Ed448.AArch64.LrSaved base g m) : VG.Proof.Ed448.AArch64.LrSaved base g m' :=
  (h.word (Or.inr (by simp only [X2, slot, LRS]; omega_arith)) (Or.inl (by simp only [CAN, LRS]; omega_arith))
    (Or.inl (by simp only [ACC, LRS]; omega_arith)) (Or.inr (by simp only [slot, LRS]; omega_arith))
    (by simp only [LRS]; omega_arith)).trans hs

theorem LFrame.savedX {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : LFrame base m m') (hs : SavedX base g m) :
    SavedX base g m' := fun k hk =>
  (h.word (Or.inr (by simp only [X2, slot, Impl.X448.AArch64.Fast.SAVE]; omega_arith))
    (Or.inl (by simp only [CAN, Impl.X448.AArch64.Fast.SAVE]; omega_arith))
    (Or.inl (by simp only [ACC, Impl.X448.AArch64.Fast.SAVE]; omega_arith))
    (Or.inr (by simp only [slot, Impl.X448.AArch64.Fast.SAVE]; omega_arith))
    (by simp only [Impl.X448.AArch64.Fast.SAVE]; omega_arith)).trans (hs k hk)

theorem LFrame.savedV {base : Addr} {v : VReg → BitVec 128} {m m' : Mem} (h : LFrame base m m') (hs : SavedV base v m) :
    SavedV base v m' := by
  have hV : Impl.X448.AArch64.Fast.VSAVE = 4736 := rfl
  refine hs.frame fun d h1 h2 => ?_
  have ho : ofs base (off base d) = d := ofs_off0' base (by omega_arith)
  exact h _ (by rw [ho]; simp only [X2, slot]; omega_arith) (by rw [ho]; simp only [CAN]; omega_arith)
    (by rw [ho]; simp only [ACC]; omega_arith) (by rw [ho]; simp only [slot]; omega_arith)

/-- A slot but 1, 12 and 13 is unchanged. -/
theorem LFrame.limbs {base : Addr} {m m' : Mem} (h : LFrame base m m') {i : Index} (hi : i.val ≠ 1)
    (h12 : i.val ≠ 12) (h13 : i.val ≠ 13) {j : Nat} (hj : j < 8) :
    limbs m' base (slot i.val) j = limbs m base (slot i.val) j := by
  have := i.isLt
  exact congrArg BitVec.toNat (h.word (by simp only [X2, slot]; omega_arith) (by simp only [CAN, slot]; omega_arith)
    (by simp only [ACC, slot]; omega_arith) (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith))

/-! ## The comparisons -/

/-- The registers the comparisons change. -/
abbrev cmpRegs : List Reg := .x19 :: .x20 :: .x17 :: workRegs

theorem decX19_ok (s : State) {n : Nat} (hn : n < 2) (hc : s.gpr .x19 = BitVec.ofNat 64 (n + 1)) :
    WP isa (.block [.subImm .x .x19 .x19 1]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 n ∧ Keeps [.x19] s t ∧ t.mem = s.mem := by
  have e : BitVec.ofNat 64 (n + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 n := by
    rcases (by omega_arith : n = 0 ∨ n = 1) with rfl | rfl <;> decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    show (1 : Nat) < 4096 from by decide, ite_true, RegUpd.gpr_write_self, BitVec.setWidth_eq, hc,
    e, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl⟩, rfl⟩

/-- **One pass**: slots 12 and 13 compared into `x20`, then 14 and 15 copied into them. -/
theorem wcmp_ok {s : State} {base : Addr} (hs : Scr s base) {n : Nat} (hn : n < 2)
    (hc : s.gpr .x19 = BitVec.ofNat 64 (n + 1))
    (hb : ∀ i : Index, 12 ≤ i.val → i.val < 16 → ∀ j < 8, limbs s.mem base (slot i.val) j < 2 ^ 63) :
    WP isa wcmp s fun t =>
      (∃ c : BitVec 64, (c = 0 ↔ EV s.mem base 12 = EV s.mem base 13) ∧ t.gpr .x20 = s.gpr .x20 ||| c) ∧
      t.gpr .x19 = BitVec.ofNat 64 n ∧ Keeps cmpRegs s t ∧ LFrame base s.mem t.mem ∧
      EV t.mem base 12 = EV s.mem base 14 ∧ EV t.mem base 13 = EV s.mem base 15 ∧
      (∀ i : Index, 12 ≤ i.val → i.val < 16 → ∀ j < 8, limbs t.mem base (slot i.val) j < 2 ^ 63) := by
  unfold wcmp
  refine WP.seq (WP.mono (eqSlotsF_ok hs 12 13 (hb 12 (by decide) (by decide)) (hb 13 (by decide) (by decide))
    (by decide) (by decide)) fun s1 ⟨cmp, k1, _⟩ => ?_)
  have hs1 := k1.scr hs
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (VG.Proof.Curve448.AArch64.copy_ok hs1 (o := slot 12) (a := slot 14) (by decide) (by decide)
    (by decide) (by decide) (Or.inr (Or.inl (by decide)))) fun s2 ⟨v2, o2, k2⟩ => ?_
  have hs2 := hs1.of_keeps k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Curve448.AArch64.copy_ok hs2 (o := slot 13) (a := slot 15) (by decide) (by decide)
    (by decide) (by decide) (Or.inr (Or.inl (by decide)))) fun s3 ⟨v3, o3, k3⟩ => ?_
  have hs3 := hs2.of_keeps k3 (by decide)
  have c3 : s3.gpr .x19 = BitVec.ofNat 64 (n + 1) := by
    rw [k3.1 _ (by decide), k2.1 _ (by decide), k1.regs.1 _ (by decide), hc]
  refine WP.mono (decX19_ok s3 hn c3) fun t ⟨ct, kt, mt⟩ => ?_
  have f : LFrame base s.mem t.mem := by
    rw [mt]
    exact ((LFrame.of_c k1.mem).trans (LFrame.of_out (by decide) o2)).trans (LFrame.of_out (by decide) o3)
  -- Slots 14 and 15, kept by the comparison and the copies.
  have l1 : ∀ i : Index, i.val ≠ 1 → i.val ≠ 12 → i.val ≠ 13 → ∀ j < 8,
      limbs s1.mem base (slot i.val) j = limbs s.mem base (slot i.val) j := fun i h1 _ _ j hj =>
    k1.mem.limbs (fun e => h1 (congrArg Fin.val e)) (by omega_arith)
  have l12 : ∀ j < 8, limbs t.mem base (slot 12) j = limbs s.mem base (slot 14) j := fun j hj => by
    rw [mt, o3.limbs (by decide) (by decide) (by omega_arith), v2 j hj]; exact l1 14 (by decide) (by decide) (by decide) j hj
  have l13 : ∀ j < 8, limbs t.mem base (slot 13) j = limbs s.mem base (slot 15) j := fun j hj => by
    rw [mt, v3 j hj, o2.limbs (by decide) (by decide) (by omega_arith)]
    exact l1 15 (by decide) (by decide) (by decide) j hj
  refine ⟨?_, ct, ?_, f, congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr l12),
    congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr l13), fun i h1 h2 j hj => ?_⟩
  · obtain ⟨c, hc, x⟩ := cmp
    exact ⟨c, hc, by rw [kt.1 _ (by decide), k3.1 _ (by decide), k2.1 _ (by decide), x]⟩
  · exact ((k1.regs.mono (fun r hr => List.mem_cons_of_mem _ hr)).trans
      ((k2.mono (by decide)).trans (k3.mono (by decide)))).trans (kt.mono (by decide))
  · rcases (by omega_arith : i.val = 12 ∨ i.val = 13 ∨ (i.val ≠ 12 ∧ i.val ≠ 13)) with e | e | ⟨e1, e2⟩
    · rw [e, l12 j hj]; exact hb 14 (by decide) (by decide) j hj
    · rw [e, l13 j hj]; exact hb 15 (by decide) (by decide) j hj
    · rw [f.limbs (by omega_arith) e1 e2 hj]; exact hb i h1 h2 j hj

theorem setX19_ok (s : State) :
    WP isa (.block [.movz .x .x19 2 0]) s fun t => t.gpr .x19 = BitVec.ofNat 64 2 ∧ Keeps [.x19] s t ∧ t.mem = s.mem := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec,
    show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r' hr => ?_, rfl, rfl⟩, rfl⟩
  · rw [RegUpd.gpr_write_self]; rfl
  · exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr)

/-- **The comparisons**: two passes of `wcmp`. -/
theorem wloop_ok {s : State} {base : Addr} (hs : Scr s base)
    (hb : ∀ i : Index, 12 ≤ i.val → i.val < 16 → ∀ j < 8, limbs s.mem base (slot i.val) j < 2 ^ 63) :
    WP isa (.seq (.block [.movz .x .x19 2 0]) (.loop wcmp (.nonzero .x .x19))) s fun t =>
      Scr t base ∧ Keeps cmpRegs s t ∧ LFrame base s.mem t.mem ∧
      (t.gpr .x20 = 0 ↔ s.gpr .x20 = 0 ∧ EV s.mem base 12 = EV s.mem base 13 ∧ EV s.mem base 14 = EV s.mem base 15) := by
  refine WP.seq (WP.mono (setX19_ok s) fun s₁ ⟨c₁, k₁, m₁⟩ => ?_)
  refine WP.loop (M := isa) (fun n (t : State) => (n = 1 ∨ n = 2) ∧ t.gpr .x19 = BitVec.ofNat 64 n ∧
      Scr t base ∧ Keeps cmpRegs s t ∧ LFrame base s.mem t.mem ∧
      (∀ i : Index, 12 ≤ i.val → i.val < 16 → ∀ j < 8, limbs t.mem base (slot i.val) j < 2 ^ 63) ∧
      (n = 2 → EV t.mem base 12 = EV s.mem base 12 ∧ EV t.mem base 13 = EV s.mem base 13 ∧
        EV t.mem base 14 = EV s.mem base 14 ∧ EV t.mem base 15 = EV s.mem base 15 ∧ t.gpr .x20 = s.gpr .x20) ∧
      (n = 1 → EV t.mem base 12 = EV s.mem base 14 ∧ EV t.mem base 13 = EV s.mem base 15 ∧
        (t.gpr .x20 = 0 ↔ s.gpr .x20 = 0 ∧ EV s.mem base 12 = EV s.mem base 13))) ?_ 2 s₁
    ⟨.inr rfl, c₁, hs.of_keeps k₁ (by decide), k₁.mono (by decide), by rw [m₁]; exact fun _ _ _ _ _ => rfl,
      by rw [m₁]; exact hb, fun _ => by rw [m₁, k₁.1 _ (by decide)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun h => absurd h (by decide)⟩
  intro n t ⟨hn, ct, ht, kt, ft, bt, e2, e1⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_arith⟩
  refine WP.mono (wcmp_ok ht (n := k) (by omega_arith) ct bt) fun u ⟨⟨c, hc, xu⟩, cu, ku, fu, u12, u13, bu⟩ => ?_
  have hu := ht.of_keeps ku (by decide)
  have kU : Keeps cmpRegs s u := kt.trans ku
  have fU : LFrame base s.mem u.mem := ft.trans fu
  simp only [eval, State.read, BitVec.setWidth_eq, cu]
  rcases (by omega_arith : k = 0 ∨ k = 1) with rfl | rfl
  · -- The second pass: done.
    obtain ⟨t12, t13, ht0⟩ := e1 rfl
    refine .inl ⟨by decide, hu, kU, fU, ?_⟩
    rw [xu, or_eq_zero64, ht0, hc, t12, t13, and_assoc]
  · -- The first pass: on to the second.
    obtain ⟨t12, t13, t14, t15, t20⟩ := e2 rfl
    refine .inr ⟨by decide, 1, by omega_arith, .inl rfl, rfl, hu, kU, fU, bu, fun h => absurd h (by decide),
      fun _ => ⟨by rw [u12, t14], by rw [u13, t15], ?_⟩⟩
    rw [xu, or_eq_zero64, t20, hc, t12, t13]

theorem wresult_eq : wresult = ([.addImm .x .x5 .x20 0] : List Instr) ++ (isZero ++
    (([.addImm .x .x0 .x5 0] : List Instr) ++ (([ld .x19 0, ld .x20 8] : List Instr) ++ (([ld .x30 LRS] : List Instr) ++
      (Impl.X448.AArch64.Fast.restore ++ Impl.X448.AArch64.Fast.vrestore))))) := by
  simp only [wresult, List.append_assoc]; rfl

/-- **The result** of the comparisons, and the registers restored. -/
theorem wfinish_ok {s : State} {base : Addr} (hs : Scr s base)
    (hb : ∀ i : Index, 12 ≤ i.val → i.val < 16 → ∀ j < 8, limbs s.mem base (slot i.val) j < 2 ^ 63)
    {g : Reg → BitVec 64} (sv : Saved base g s.mem) (svx : SavedX base g s.mem)
    (lrs : VG.Proof.Ed448.AArch64.LrSaved base g s.mem)
    {gv : VReg → BitVec 128} (svv : SavedV base gv s.mem) :
    WP isa wfinish s fun t =>
      t.gpr .x0 = (if s.gpr .x20 = 0 ∧ EV s.mem base 12 = EV s.mem base 13 ∧ EV s.mem base 14 = EV s.mem base 15
        then 1 else 0) ∧
      t.gpr .x19 = g .x19 ∧ t.gpr .x20 = g .x20 ∧ (∀ k < 8, t.gpr (saved k) = g (saved k)) ∧
      (∀ k < 8, (t.v (VG.Impl.Curve448.AArch64.Neon.V (8 + k))).extractLsb' 0 64 =
        (gv (VG.Impl.Curve448.AArch64.Neon.V (8 + k))).extractLsb' 0 64) ∧
      t.gpr .x30 = g .x30 ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  unfold wfinish
  refine WP.seq (WP.mono (wloop_ok hs hb) fun s2 ⟨hs2, k2, f02, h20⟩ => ?_)
  rw [wresult_eq, WP.block_append_iff]
  refine WP.mono (mov_ok .x5 .x20 s2) fun s3 ⟨v3, m3, k3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (isZero_ok s3) fun s4 ⟨v4, m4, k4⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mov_ok .x0 .x5 s4) fun s5 ⟨v5, m5, k5⟩ => ?_
  have k25 : Keeps (.x0 :: .x5 :: .x6 :: .x7 :: []) s2 s5 :=
    ((k3.mono (by decide)).trans (k4.mono (by decide))).trans (k5.mono (by decide))
  have hs5 : Scr s5 base := hs2.of_keeps k25 (by decide)
  have m25 : s5.mem = s2.mem := by rw [m5, m4, m3]
  rw [WP.block_append_iff]
  refine WP.mono (restore_ok hs5 (g := g) (by rw [m25]; exact LFrame.saved f02 sv)) fun s6 ⟨t19, t20, m6, k6⟩ => ?_
  have hs6 : Scr s6 base := hs5.of_keeps k6 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Curve448.AArch64.Fast.ld_ok hs6 .x30 (d := LRS) (by decide) (by decide))
    fun s6' ⟨t30, m6', k6'⟩ => ?_
  have hs6' : Scr s6' base := hs6.of_keeps k6' (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (restoreX_ok hs6' (g := g) (by rw [m6', m6, m25]; exact LFrame.savedX f02 svx))
    fun s7 ⟨tx, m7, k7⟩ => ?_
  have hs7 : Scr s7 base := hs6'.of_keeps k7 (by decide)
  refine WP.mono (VG.Proof.X448.AArch64.Fast.vrestore_ok hs7 (by rw [m7, m6', m6, m25]; exact LFrame.savedV f02 svv))
    fun t ⟨tv, mt, gt, rdt, wrt⟩ => ⟨?_, ?_, ?_, fun k hk => by rw [gt]; exact tx k hk, tv, ?_, ?_, ?_⟩
  · rw [gt, k7.1 _ (by decide), k6'.1 _ (by decide), k6.1 _ (by decide), v5, v4, v3]
    exact ite_congr (propext h20) (fun _ => rfl) (fun _ => rfl)
  · rw [gt, k7.1 _ (by decide), k6'.1 _ (by decide)]; exact t19
  · rw [gt, k7.1 _ (by decide), k6'.1 _ (by decide)]; exact t20
  · rw [gt, k7.1 _ (by decide), t30, m6, m25]; exact LFrame.lrs f02 lrs
  · rw [rdt, k7.2.1, k6'.2.1, k6.2.1, k25.2.1, k2.2.1]
  · rw [wrt, k7.2.2, k6'.2.2, k6.2.2, k25.2.2, k2.2.2]

end VG.Proof.Ed448.AArch64.Window

end

/-! ### `Ed448.AArch64.Window.Spec`, which the modules that import this one used -/

section

/-!
# Ed448 verification on AArch64: the equation, by the group law

Untrusted: everything here is checked by Lean. The group law's step from the
code's comparison of `[4]([S]B + [k](-A))` with `[4]R` to the specification's
equation (`four_iff`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Window

open VG.Proof.Ed448 (Rep dZ double double_rep identity_rep pointMul_rep pointAdd_rep pointEqual_rep
  decodePoint_rep baseAff basePoint_rep)
open VG.Proof.EdwardsLaw (EPoint)
open VG.Spec.Ed448 (Point)
open VG.Proof.X448 (addPt addPt_rep)

/-- `4 (x + y) = 4 z` exactly when `4 x = 4 z + 4 (-y)`. -/
theorem four_iff (x y z : EPoint dZ) :
    x + y + (x + y) + (x + y + (x + y)) = z + z + (z + z) ↔
      (4 : Nat) • x = (4 : Nat) • z + (4 : Nat) • (-y) := by
  have e1 : x + y + (x + y) + (x + y + (x + y)) = (4 : Nat) • x + (4 : Nat) • y := by abel
  have e2 : z + z + (z + z) = (4 : Nat) • z := by abel
  rw [e1, e2, smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]

end VG.Proof.Ed448.AArch64.Window

end

end

/-! Retain the existing cofactor comparison after joint scalar multiplication. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64 (RX RY CAN)
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.X448.AArch64 (slot ACC)
open VG.Impl.X448.AArch64.Base (constSlot)
open VG.Proof.X448.AArch64 (Scr Keeps Outside2 limbs word)
open VG.Proof.X448.AArch64.Weak (Index)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd FKeep Same)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib)
open VG.Proof.X448.AArch64.Base (pt zero_env constSlot_ok bnd_of_words F_of_words)
open VG.Proof.Ed448.AArch64.Window (Cross dbl2 copy3_ok copyS_ok pt_of_limbs bnd_copy
  crossClob crossClob_clob crossClob_ckeep dblEnv_345 dblPt_eq FV_of_limbs)
open VG.Proof.Ed448.AArch64.Point56 (mulOpK)
open VG.Spec.Ed448 (Point)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E
local notation "FV" => VG.Proof.X448.AArch64.Weak.F

theorem cross_ok {s:State} {base:Addr} (hs:Scr s base) (hb:BEnv s.mem base)
    (hz5:Bnd Mb s.mem base (slot 5)) (h20:EV s.mem base 20=1)
    (hrx:∀ i<8,limbs s.mem base RX i<Ib) (hry:∀ i<8,limbs s.mem base RY i<Ib) :
    WP isa cross s fun t =>
      Scr t base ∧ Keeps crossClob s t ∧ Outside2 base 64 2816 ACC 1152 s.mem t.mem ∧
      Cross (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5) ⟨FV s.mem base RX,FV s.mem base RY,1⟩ (EV t.mem base) ∧
      (∀ i:Index,12 ≤ i.val → i.val<16 → Bnd Mb t.mem base (slot i.val)):=by
  unfold cross
  -- `Q`, doubled twice.
  rw [WP.seq_iff]
  refine WP.mono (Point56.doubleCall_ok hs hb hz5) fun t3 ⟨k3, b3, s3, _, _, m3, e3, _⟩ => ?_
  obtain hs3 := k3.scr hs
  obtain one3 : EV t3.mem base 20 = 1 := by rw [Same.env s3 (i := 20) (by decide)]; exact h20
  rw [WP.seq_iff]
  refine WP.mono (Point56.doubleCall_ok hs3 b3 m3) fun t4 ⟨k4, b4, s4, _, _, _, e4, _⟩ => ?_
  obtain hs4 := k4.scr hs3
  obtain one4 : EV t4.mem base 20 = 1 := by rw [Same.env s4 (i := 20) (by decide)]; exact one3
  obtain q4 : VG.Proof.X448.AArch64.Base.pt (EV t4.mem base) 3 4 5 = dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5) := by
    rw [e4, dblEnv_345, one3, dblPt_eq, e3, dblEnv_345, h20, dblPt_eq]; rfl
  -- `Q` to slots 0–2, and `R` into slots 3–5.
  rw [WP.seq_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copy3_ok hs4 0 3 (by decide) (by decide) (by decide)) fun t5 ⟨v5, o5, f5, k5⟩ => ?_
  obtain hs5 := hs4.of_keeps k5 (by decide)
  -- `RX` and `RY`, kept by every step so far.
  obtain mR : ∀ o, o = RX ∨ o = RY → ∀ i < 8, limbs t5.mem base o i = limbs s.mem base o i := fun o ho i hi => by
    obtain hn : o + 8 * i + 8 ≤ 8192 := by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN] <;> omega_arith
    refine congrArg BitVec.toNat ?_
    rw [f5.word (Or.inr (by rcases ho with rfl | rfl <;> simp only [slot, RX, RY, CAN] <;> omega_arith)) hn,
      k4.mem.word (Or.inr (by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN] <;> omega_arith))
        (Or.inr (by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN, ACC] <;> omega_arith)) hn,
      k3.mem.word (Or.inr (by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN] <;> omega_arith))
        (Or.inr (by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN, ACC] <;> omega_arith)) hn]

  refine WP.mono (copyS_ok hs5 (o := slot 3) (a := RX) (by decide) (by decide) (by decide) (by decide) (by decide))
    fun t6 ⟨v6, o6, k6⟩ => ?_
  obtain hs6 := hs5.of_keeps k6 (by decide)
  refine WP.mono (copyS_ok hs6 (o := slot 4) (a := RY) (by decide) (by decide) (by decide) (by decide) (by decide))
    fun t7 ⟨v7, o7, k7⟩ => ?_
  obtain hs7 := hs6.of_keeps k7 (by decide)
  refine WP.mono (constSlot_ok hs7 (o := slot 5) (by decide) (by decide) 1) fun t8 ⟨v8, o8, k8⟩ => ?_
  obtain hs8 := hs7.of_keeps k8 (by decide)
  obtain keep8 : ∀ i : Index, i ≠ 3 → i ≠ 4 → i ≠ 5 → ∀ j < 8,
      limbs t8.mem base (slot i.val) j = limbs t5.mem base (slot i.val) j := fun i h3 h4 h5 j hj => by
    have := i.isLt
    obtain n3 : i.val ≠ 3 := fun e => h3 (Fin.ext e)
    obtain n4 : i.val ≠ 4 := fun e => h4 (Fin.ext e)
    obtain n5 : i.val ≠ 5 := fun e => h5 (Fin.ext e)
    rw [o8.limbs (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith) (by omega_arith),
      o7.limbs (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith) (by omega_arith),
      o6.limbs (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith) (by omega_arith)]
  obtain l3 : ∀ j < 8, limbs t8.mem base (slot 3) j = limbs s.mem base RX j := fun j hj => by
    rw [o8.limbs (by decide) (by decide) (by omega_arith), o7.limbs (by decide) (by decide) (by omega_arith), v6 j hj,
      mR _ (.inl rfl) j hj]
  obtain l4 : ∀ j < 8, limbs t8.mem base (slot 4) j = limbs s.mem base RY j := fun j hj => by
    rw [o8.limbs (by decide) (by decide) (by omega_arith), v7 j hj,
      o6.limbs (by simp only [RY, CAN]; decide) (by simp only [RY, CAN]; decide) (by omega_arith), mR _ (.inr rfl) j hj]
  obtain l0 : ∀ c < 3, ∀ j < 8, limbs t8.mem base (slot (0 + c)) j = limbs t4.mem base (slot (3 + c)) j :=
    fun c hc j hj => by
      rw [show limbs t8.mem base (slot (0 + c)) j = limbs t8.mem base (slot (⟨0 + c, by omega_arith⟩ : Index).val) j
        from rfl, keep8 _ (by intro h; simp [Fin.ext_iff] at h; omega_arith) (by intro h; simp [Fin.ext_iff] at h; omega_arith)
        (by intro h; simp [Fin.ext_iff] at h; omega_arith) j hj]
      exact v5 c hc j hj
  obtain b8 : BEnv t8.mem base := by
    intro i
    by_cases h3 : i = 3
    · subst h3; exact fun j hj => by show limbs t8.mem base (slot 3) j < Ib; rw [l3 j hj]; exact hrx j hj
    by_cases h4 : i = 4
    · subst h4; exact fun j hj => by show limbs t8.mem base (slot 4) j < Ib; rw [l4 j hj]; exact hry j hj
    by_cases h5 : i = 5
    · subst h5; exact bnd_of_words v8
    · refine fun j hj => ?_
      rw [keep8 i h3 h4 h5 j hj]
      by_cases h : i.val < 0 ∨ 0 + 3 ≤ i.val
      · rw [o5 i h j hj]; exact b4 i j hj
      · have : i.val = 0 + i.val := by omega_arith
        show limbs t5.mem base (slot i.val) j < Ib
        rw [this, v5 _ (by omega_arith) j hj]; exact b4 ⟨3 + i.val, by omega_arith⟩ j hj
  obtain e8 : ∀ i : Index, i ≠ 3 → i ≠ 4 → i ≠ 5 → EV t8.mem base i = EV t5.mem base i := fun i h3 h4 h5 =>
    congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr (keep8 i h3 h4 h5))
  obtain r8 : VG.Proof.X448.AArch64.Base.pt (EV t8.mem base) 3 4 5 = ⟨FV s.mem base RX, FV s.mem base RY, 1⟩ := by
    show (⟨FV t8.mem base (slot 3), FV t8.mem base (slot 4), FV t8.mem base (slot 5)⟩ : Point) = _
    rw [FV_of_limbs l3, FV_of_limbs l4, F_of_words v8]
  obtain q8 : VG.Proof.X448.AArch64.Base.pt (EV t8.mem base) 0 1 2 = dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5) := by
    rw [pt_of_limbs (x := 0) (y := 1) (z := 2) (x' := 3) (y' := 4) (z' := 5) l0 rfl rfl rfl rfl rfl rfl, q4]
  obtain one8 : EV t8.mem base 20 = 1 := by
    rw [e8 20 (by decide) (by decide) (by decide)]
    rw [show EV t5.mem base 20 = EV t4.mem base 20 from
      congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr (o5 20 (by decide)))]
    exact one4
  obtain z8 : Bnd Mb t8.mem base (slot (5 : Index).val) := fun j hj => by
    show (word t8.mem base (slot 5 + 8 * j)).toNat < Mb
    rw [v8 j hj]; exact Nat.lt_of_lt_of_le (VG.Proof.X448.AArch64.Base.limb_lt _ _) (by decide)
  -- `R`, doubled twice.
  rw [WP.seq_iff]
  refine WP.mono (Point56.doubleCall_ok hs8 b8 z8) fun t9 ⟨k9, b9, s9, _, _, m9, e9, _⟩ => ?_
  obtain hs9 := k9.scr hs8
  obtain one9 : EV t9.mem base 20 = 1 := by rw [Same.env s9 (i := 20) (by decide)]; exact one8
  rw [WP.seq_iff]
  refine WP.mono (Point56.doubleCall_ok hs9 b9 m9) fun t10 ⟨k10, b10, s10, _, _, _, e10, _⟩ => ?_
  obtain hs10 := k10.scr hs9
  obtain r10 : VG.Proof.X448.AArch64.Base.pt (EV t10.mem base) 3 4 5 = dbl2 ⟨FV s.mem base RX, FV s.mem base RY, 1⟩ := by
    rw [e10, dblEnv_345, one9, dblPt_eq, e9, dblEnv_345, one8, dblPt_eq, r8]; rfl
  obtain q10 : VG.Proof.X448.AArch64.Base.pt (EV t10.mem base) 0 1 2 = dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5) := by
    rw [← q8]; simp only [VG.Proof.X448.AArch64.Base.pt]
    rw [Same.env s10 (i := 0) (by decide), Same.env s10 (i := 1) (by decide), Same.env s10 (i := 2) (by decide),
      Same.env s9 (i := 0) (by decide), Same.env s9 (i := 1) (by decide), Same.env s9 (i := 2) (by decide)]
  -- The products.
  refine mulOpK hs10 b10 12 0 5 (Or.inr (by decide)) fun t11 k11 b11 m12 s11 e11 => ?_
  obtain hs11 := k11.scr hs10
  refine mulOpK hs11 b11 13 3 2 (Or.inr (by decide)) fun t12 k12 b12 m13 s12 e12 => ?_
  obtain hs12 := k12.scr hs11
  refine mulOpK hs12 b12 14 1 5 (Or.inr (by decide)) fun t13 k13 b13 m14 s13 e13 => ?_
  obtain hs13 := k13.scr hs12
  refine mulOpK hs13 b13 15 4 2 (Or.inr (by decide)) fun t k14 b14 m15 s14 e14 => WP.block_nil ?_
  obtain qx : EV t10.mem base 0 = (dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5)).X :=
    congrArg Point.X q10
  obtain qy : EV t10.mem base 1 = (dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5)).Y :=
    congrArg Point.Y q10
  obtain qz : EV t10.mem base 2 = (dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5)).Z :=
    congrArg Point.Z q10
  obtain rx : EV t10.mem base 3 = (dbl2 ⟨FV s.mem base RX, FV s.mem base RY, 1⟩).X := congrArg Point.X r10
  obtain ry : EV t10.mem base 4 = (dbl2 ⟨FV s.mem base RX, FV s.mem base RY, 1⟩).Y := congrArg Point.Y r10
  obtain rz : EV t10.mem base 5 = (dbl2 ⟨FV s.mem base RX, FV s.mem base RY, 1⟩).Z := congrArg Point.Z r10
  obtain kf : FKeep base t10 t := k11.trans (k12.trans (k13.trans k14))
  refine ⟨kf.scr hs10, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have ka:Keeps crossClob s t5:=((crossClob_ckeep k3).trans (crossClob_ckeep k4)).trans
      (crossClob_clob k5)
    have kb:Keeps crossClob t5 t8:=((crossClob_clob k6).trans (crossClob_clob k7)).trans
      (k8.mono (by intro r hr;simp only [List.mem_singleton] at hr;subst r;decide))
    exact ((ka.trans kb).trans ((crossClob_ckeep k9).trans (crossClob_ckeep k10))).trans
      (kf.regs.mono (by decide))
  · have o58:Outside2 base 64 2816 ACC 1152 t4.mem t8.mem:=fun x a _ => by
      rw [o8 x (by simp only [slot] at a ⊢;omega_arith),o7 x (by simp only [slot] at a ⊢;omega_arith),
        o6 x (by simp only [slot] at a ⊢;omega_arith),f5 x (by simp only [slot] at a ⊢;omega_arith)]
    exact ((((k3.mem.trans k4.mem).trans o58).trans k9.mem).trans k10.mem).trans kf.mem
  · rw [Same.env s14 (i := 12) (by decide), Same.env s13 (i := 12) (by decide), Same.env s12 (i := 12) (by decide),
      e11, Fun.update_self, qx, rz]
  · rw [Same.env s14 (i := 13) (by decide), Same.env s13 (i := 13) (by decide), e12, Fun.update_self,
      Same.env s11 (i := 3) (by decide), Same.env s11 (i := 2) (by decide), rx, qz]
  · rw [Same.env s14 (i := 14) (by decide), e13, Fun.update_self, Same.env s12 (i := 1) (by decide),
      Same.env s11 (i := 1) (by decide), Same.env s12 (i := 5) (by decide), Same.env s11 (i := 5) (by decide), qy, rz]
  · rw [e14, Fun.update_self, Same.env s13 (i := 4) (by decide), Same.env s12 (i := 4) (by decide),
      Same.env s11 (i := 4) (by decide), Same.env s13 (i := 2) (by decide), Same.env s12 (i := 2) (by decide),
      Same.env s11 (i := 2) (by decide), ry, qz]
  · intro i h1 h2
    obtain hi : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by
      rcases i with ⟨i, hlt⟩; simp only [Fin.ext_iff] at h1 h2 ⊢; omega_arith
    rcases hi with rfl | rfl | rfl | rfl
    · exact s14.bnd (by decide) (s13.bnd (by decide) (s12.bnd (by decide) m12))
    · exact s14.bnd (by decide) (s13.bnd (by decide) m13)
    · exact s14.bnd (by decide) m14
    · exact m15

end VG.Proof.Ed448.AArch64.Sparse

end

/-! Complete sparse verification: decoding, the unreduced joint equation,
cofactoring, canonical checks and restoration of every callee-saved register. -/

-- Formerly `VerifiedGarbage/Proof/Ed448/AArch64/Sparse/Equation.lean`, which only this module imported.
section

/-! Relate the jointly computed point to the original cofactored RFC equation. -/

section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG
open VG.Proof.Ed448 (Rep dZ baseAff basePoint_rep pointMul_rep pointAdd_rep double_rep
  pointEqual_rep decodePoint_rep)
open VG.Proof.EdwardsLaw (EPoint)
open VG.Spec.Ed448 (Point)

theorem equation_eq {pk sig ch:List Byte} (hpk:pk.length=57) (hsig:sig.length=114)
    (hch:ch.length=57) {a r Q:Point} (ha:Spec.Ed448.decodePoint pk=some a)
    (hr:Spec.Ed448.decodePoint (sig.take 57)=some r)
    (hq:∀ aA:EPoint dZ,Rep a aA → Rep Q
      ((Spec.Ed448.decodeLE (sig.drop 57):Int) • baseAff+
        (Spec.Ed448.decodeLE ch:Int) • (-aA))) :
    Spec.Ed448.verifyEquation pk sig ch=
      (decide (Spec.Ed448.decodeLE (sig.drop 57)<Spec.Ed448.L) &&
        Spec.Ed448.pointEqual (VG.Proof.Ed448.double (VG.Proof.Ed448.double Q))
          (VG.Proof.Ed448.double (VG.Proof.Ed448.double r))) := by
  obtain ⟨aA,hA⟩:=decodePoint_rep ha
  obtain ⟨rA,hR⟩:=decodePoint_rep hr
  have hQ:=hq aA hA
  rw [natCast_zsmul,natCast_zsmul] at hQ
  have q4:=double_rep (double_rep hQ)
  have r4:=double_rep (double_rep hR)
  have s1:=pointMul_rep 4 (pointMul_rep (Spec.Ed448.decodeLE (sig.drop 57)) basePoint_rep)
  have s2:=pointAdd_rep (pointMul_rep 4 hR)
    (pointMul_rep 4 (pointMul_rep (Spec.Ed448.decodeLE ch) hA))
  unfold Spec.Ed448.verifyEquation
  simp only [hpk,hsig,hch,bne_self_eq_false,Bool.or_false,Bool.false_eq_true,↓reduceIte,ha,hr]
  refine congrArg (decide _ && ·) (Bool.eq_iff_iff.mpr ?_)
  rw [pointEqual_rep s1 s2,pointEqual_rep q4 r4,Window.four_iff]
  simp only [smul_neg,neg_neg]

end VG.Proof.Ed448.AArch64.Sparse
end

end

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64 (RX RY CAN KB TAB)
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.WnafWide (scalarLimit)
open VG.Impl.X448.AArch64 (slot ACC BITS)
open VG.Proof.X448.AArch64 (Scr Keeps Outside off ofs limbs)
open VG.Proof.X448.AArch64.Weak (Index)
open VG.Proof.Curve448.AArch64.Fast (Ib)
open VG.Proof.X448.AArch64.Base (pt)
open VG.Proof.Ed448.AArch64.Window (Persist slotPt wfront_ok wfinish_ok FV_of_limbs ib_of_limbs dbl2)
open VG.Spec.Ed448 (bytesAt decodeLE)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E
local notation "FV" => VG.Proof.X448.AArch64.Weak.F

private theorem bytes_len (m:Mem) (p:Addr) (n:Nat) : (bytesAt m p n).length=n:=by
  simp [bytesAt]

private theorem bytes_take (m:Mem) (p:Addr) : (bytesAt m p 114).take 57=bytesAt m p 57:=by
  simp [bytesAt,←List.map_take,List.take_range]

private theorem bytes_drop (m:Mem) (p:Addr) :
    (bytesAt m p 114).drop 57=bytesAt m (p+BitVec.ofNat 64 57) 57:=by
  refine List.ext_getElem (by simp [bytesAt]) fun i _ _ => ?_
  simp only [bytesAt,List.getElem_drop,List.getElem_map,List.getElem_range]
  rw [Offset.add_add]

private theorem byte_scalar_bound (m:Mem) (p:Addr) : decodeLE (bytesAt m p 57)<scalarLimit:=by
  have h:=VG.Proof.Ed448.decodeLE_lt' (bytesAt m p 57)
  rw [bytes_len,←WnafWide.scalarLimit_eq] at h
  exact h

theorem correct (hA:AffineOk) (hR:VG.Proof.Ed448.RecoverOk) {s:State} {base:Addr}
    (h3:s.gpr .x3=base) (hw:(⟨base,8192⟩:Region)∈s.wr) (hn:base.toNat+8192≤2^64)
    (rpk:∀ i<50,InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 i) 8)
    (rsg:∀ i<107,InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 i) 8)
    (rch:∀ i<50,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 i) 8)
    (fpk:∀ i<57,8192≤ofs base (s.gpr .x0+BitVec.ofNat 64 i))
    (fsg:∀ i<114,8192≤ofs base (s.gpr .x1+BitVec.ofNat 64 i))
    (fch:∀ i<57,8192≤ofs base (s.gpr .x2+BitVec.ofNat 64 i))
    (hbt:BaseTableAt s base (s.syms baseSym)) :
    WP isa VG.Impl.Ed448.AArch64.Sparse.verifyEquation s fun t =>
      (∀ r∈preserved,t.gpr r=s.gpr r) ∧
      (∀ r∈preservedV,(t.v r).extractLsb' 0 64=(s.v r).extractLsb' 0 64) ∧
      t.gpr .x0=(if Spec.Ed448.verifyEquation (bytesAt s.mem (s.gpr .x0) 57)
        (bytesAt s.mem (s.gpr .x1) 114) (bytesAt s.mem (s.gpr .x2) 57) then 1 else 0):=by
  let S:=decodeLE (bytesAt s.mem (s.gpr .x1+BitVec.ofNat 64 57) 57)
  let K:=decodeLE (bytesAt s.mem (s.gpr .x2) 57)
  have hS:S<scalarLimit:=byte_scalar_bound _ _
  have hK:K<scalarLimit:=byte_scalar_bound _ _
  unfold VG.Impl.Ed448.AArch64.Sparse.verifyEquation
  refine WP.seq (WP.mono_syms (wfront_ok hR h3 hw hn rpk rsg rch fpk fsg fch) fun a F asy => ?_)
  have pa:Persist base s.gpr s.v (fun i => s.mem (s.gpr .x2+BitVec.ofNat 64 i)) a.mem:=
    ⟨F.saved,F.savedX,F.savedV,F.lrs,F.kb⟩
  refine WP.seq (WP.mono_syms (normalizeKey_ok F.scr F.bnd) fun b ⟨bk,bb,bx,bsm,bp⟩ bsy => ?_)
  have pb:=pa.outside2 bk.mem
  refine WP.seq (WP.mono_syms (oddTable_ok (bk.scr F.scr) bb bx) fun c T csy => ?_)
  have pc:Persist base s.gpr s.v (fun i => s.mem (s.gpr .x2+BitVec.ofNat 64 i)) c.mem:=
    pb.of_frame fun x hx => T.mem x (by omega_using [hx]) (by simp only [ACC];omega_using [hx])
      (by simp only [RX];omega_using [hx]) (by simp only [RY,CAN];omega_using [hx])
  have cbits:∀ i<456,c.mem (off base (BITS+i))=BitVec.ofNat 8 (WnafWide.bit S i):=by
    intro i hi
    have ho:ofs base (off base (BITS+i))=BITS+i:=VG.Proof.X448.AArch64.ofs_off' base (by simp only [BITS];omega_using [hi])
    rw [T.mem _ (Or.inr (by rw [ho];simp only [BITS];omega_using []))
      (Or.inl (by rw [ho];simp only [BITS,ACC];omega_using [hi]))
      (Or.inl (by rw [ho];simp only [BITS,RX];omega_using [hi]))
      (Or.inl (by rw [ho];simp only [BITS,RY,CAN];omega_using [hi])),
      bk.mem _ (Or.inr (by rw [ho];simp only [BITS];omega_using []))
        (Or.inl (by rw [ho];simp only [BITS,ACC];omega_using [hi]))]
    have hv:=F.bits i (by omega_using [hi])
    rw [VG.Proof.X448.AArch64.Base.bit_eq] at hv
    exact hv
  have ckv:decodeLE (bytesAt c.mem (off base KB) 57)=K:=by
    congr 1
    unfold bytesAt
    apply List.map_congr_left
    intro i hi
    have hi':i<57:=List.mem_range.mp hi
    rw [Offset.add_add]
    exact pc.kb i hi'
  have cbt:BaseTableAt c base (c.syms baseSym):=by
    rw [csy,bsy,asy]
    apply hbt.of_far
    · rw [T.rd,T.wr,bk.regs.2.1,bk.regs.2.2,F.rd,F.wr]
    · intro x hx
      rw [T.mem x (Or.inr (by omega_using [hx])) (Or.inr (by simp only [ACC];omega_using [hx]))
        (Or.inr (by simp only [RX];omega_using [hx])) (Or.inr (by simp only [TAB];omega_using [hx])),
        bk.mem x (Or.inr (by omega_using [hx])) (Or.inr (by simp only [ACC];omega_using [hx])),F.mem x (Or.inr hx)]
  refine WP.seq (WP.mono (joint_ok hA T.scr T.env T.tab T.xbound cbt hS hK cbits ckv) fun d J => ?_)
  have pd:Persist base s.gpr s.v (fun i => s.mem (s.gpr .x2+BitVec.ofNat 64 i)) d.mem:=
    pc.of_frame fun x hx => J.mem x (by omega_using [hx]) (by simp only [ACC];omega_using [hx])
      (by simp only [GSAVE];omega_using [hx]) (by simp only [BITS];omega_using [hx]) (by simp only [SDIG];omega_using [hx])
  have hrx:∀ i<8,limbs d.mem base RX i=limbs a.mem base (slot 8) i:=by
    intro i hi
    show (VG.Proof.X448.AArch64.word d.mem base (RX+8*i)).toNat=_
    rw [J.mem.word (Or.inr (by simp only [RX];omega_using [])) (Or.inr (by simp only [RX,ACC];omega_using []))
      (Or.inr (by simp only [RX,GSAVE];omega_using [])) (Or.inr (by simp only [RX,BITS];omega_using []))
      (Or.inr (by simp only [RX,SDIG];omega_using [])) (by simp only [RX];omega_using [hi])]
    change limbs c.mem base RX i=_
    rw [T.rx i hi]
    change limbs b.mem base (slot (8:Index).val) i=_
    exact bsm 8 (by decide) i hi
  have hry:∀ i<8,limbs d.mem base RY i=limbs a.mem base (slot 9) i:=by
    intro i hi
    show (VG.Proof.X448.AArch64.word d.mem base (RY+8*i)).toNat=_
    rw [J.mem.word (Or.inr (by simp only [RY,CAN];omega_using [])) (Or.inr (by simp only [RY,CAN,ACC];omega_using []))
      (Or.inl (by simp only [RY,CAN,GSAVE];omega_using [hi])) (Or.inr (by simp only [RY,CAN,BITS];omega_using []))
      (Or.inl (by simp only [RY,CAN,SDIG];omega_using [hi])) (by simp only [RY,CAN];omega_using [hi])]
    change limbs c.mem base RY i=_
    rw [T.ry i hi]
    change limbs b.mem base (slot (9:Index).val) i=_
    exact bsm 9 (by decide) i hi
  refine WP.seq (WP.mono (cross_ok J.core.scr J.core.env J.core.zbound J.core.one
    (ib_of_limbs hrx (F.bnd 8)) (ib_of_limbs hry (F.bnd 9)))
    fun e ⟨es,ek,em,eq,eb⟩ => ?_)
  have pe:=pd.outside2 em
  refine WP.mono (wfinish_ok es (fun i h1 h2 j hj => Nat.lt_trans (eb i h1 h2 j hj) (by decide))
    pe.saved pe.savedX pe.lrs pe.savedV) fun t ⟨t0,t19,t20,tx,tv,t30,_,_⟩ => ⟨?_,?_,?_⟩
  · intro r hr
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t19
    · exact t20
    · exact tx 0 (by decide)
    · exact tx 1 (by decide)
    · exact tx 2 (by decide)
    · exact tx 3 (by decide)
    · exact tx 4 (by decide)
    · exact tx 5 (by decide)
    · exact tx 6 (by decide)
    · exact tx 7 (by decide)
    · exact t30
  · intro r hr
    simp only [preservedV, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tv 0 (by decide)
    · exact tv 1 (by decide)
    · exact tv 2 (by decide)
    · exact tv 3 (by decide)
    · exact tv 4 (by decide)
    · exact tv 5 (by decide)
    · exact tv 6 (by decide)
    · exact tv 7 (by decide)
  · obtain ⟨c0,cA,cR,hflag,hc0,hcA,hcR⟩:=F.chk
    have heflag:e.gpr .x20=0|||c0|||cA|||cR:=by
      rw [ek.1 _ (by decide),J.chk,T.chk,bk.regs.1 _ (by decide),hflag]
    rw [t0]
    refine if_congr ?_ rfl rfl
    rw [heflag,VG.Proof.Ed448.AArch64.or_eq_zero64,VG.Proof.Ed448.AArch64.or_eq_zero64,
      VG.Proof.Ed448.AArch64.or_eq_zero64]
    cases ha:Spec.Ed448.decodePoint (bytesAt s.mem (s.gpr .x0) 57) with
    | none =>
      rw [VG.Proof.Ed448.verifyEquation_none (Or.inl ha)]
      exact ⟨fun h => absurd (hcA.mp h.1.1.2) (by rw [ha];decide),fun h => absurd h (by decide)⟩
    | some A =>
      cases hr:Spec.Ed448.decodePoint (bytesAt s.mem (s.gpr .x1) 57) with
      | none =>
        rw [VG.Proof.Ed448.verifyEquation_none (Or.inr (by rw [bytes_take];exact hr))]
        exact ⟨fun h => absurd (hcR.mp h.1.2) (by rw [hr];decide),fun h => absurd h (by decide)⟩
      | some R =>
        have cA0:cA=0:=hcA.mpr (by rw [ha];rfl)
        have cR0:cR=0:=hcR.mpr (by rw [hr];rfl)
        obtain ⟨rX,rY,rZ⟩:=F.rr R hr
        have hRpt:(⟨FV d.mem base RX,FV d.mem base RY,1⟩:Spec.Ed448.Point)=R:=by
          rw [FV_of_limbs hrx,FV_of_limbs hry]
          cases R
          simp only at rX rY rZ
          rw [←rX,←rY,←rZ]
          rfl
        have hq:∀ aA:VG.Proof.EdwardsLaw.EPoint VG.Proof.Ed448.dZ,VG.Proof.Ed448.Rep A aA →
            VG.Proof.Ed448.Rep (pt (EV d.mem base) 3 4 5)
              ((decodeLE ((bytesAt s.mem (s.gpr .x1) 114).drop 57):Int) • VG.Proof.Ed448.baseAff+
                (decodeLE (bytesAt s.mem (s.gpr .x2) 57):Int) • (-aA)):=by
          intro aA hA
          have hP:VG.Proof.Ed448.Rep (slotPt b.mem base) (-aA):=by
            rw [bp,F.na A ha]
            exact hA.neg
          have hq:=J.rep (-aA) hP
          rw [bytes_drop]
          exact hq
        rw [equation_eq (bytes_len _ _ _) (bytes_len _ _ _) (bytes_len _ _ _) ha
          (by rw [bytes_take];exact hr) hq,eq.c12,eq.c13,eq.c14,eq.c15,hRpt,cA0,cR0]
        simp only [dbl2,Spec.Ed448.pointEqual,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
          true_and,and_true,hc0]
        rw [bytes_drop]
        rfl

end VG.Proof.Ed448.AArch64.Sparse

end

/-! ### `Ed448.AArch64.Sparse.TimingPair`, which only this module used -/

section

/-! Scalar recoding has fixed work; the subsequent sparse loop uses only its public result. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse
open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.AArch64 (KB)
open VG.Impl.Ed448.WnafWide (scalarLimit)
open VG.Impl.X448.AArch64 (BITS)
open VG.Proof.X448.AArch64 (Scr off)
open VG.Proof.X448.AArch64.Fast (BEnv)
open VG.Proof.Curve448.AArch64.Fast (Mb)

structure PairInput (base tbl:Addr) (S K:Nat) (s:State) : Prop where
  scr : Scr s base
  bnd : BEnv s.mem base
  tab : ∃ P:Spec.Ed448.Point,OddTabOk s.mem base P 8
  xb : ∀ e<8,∀ w<8,(Window.tw s.mem base e w).toNat<Mb
  bt : BaseTableAt s base tbl
  bits : ∀ i<456,s.mem (off base (BITS+i))=BitVec.ofNat 8 (WnafWide.bit S i)
  kv : Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem (off base KB) 57)=K

private theorem pair_ctx {base tbl sp:Addr} {S K:Nat} {s:State} (hS:S<scalarLimit) (hK:K<scalarLimit)
    (h:Pinned sp tbl (PairInput base tbl S K) s) :
    WP isa recodePair s (Pinned sp tbl (DigitsCtx base tbl S K)):=by
  obtain ⟨P,hp⟩:=h.1.tab
  have bt:BaseTableAt s base (s.syms baseSym):=by rw [h.2.2];exact h.1.bt
  obtain ⟨tr,t,e,ht⟩:=recodePair_ok h.1.scr h.1.bnd hp h.1.xb bt hS hK h.1.bits h.1.kv
  refine ⟨tr,t,e,⟨ht.scr,ht.bnd,ht.sd,ht.kd,⟨P,ht.tab⟩,ht.xb,?_⟩,
    (Exec.sp e).trans h.2.1,by rw [Exec.syms e];exact h.2.2⟩
  have sy:t.syms baseSym=tbl:=by rw [Exec.syms e];exact h.2.2
  rw [←sy]
  exact ht.bt

private theorem pair_analysis : ∃ h,((taintS [baseSym]).check (Taint.ofRegs [.x3]) recodePair h).isSome=true:=by
  refine ⟨?h,?g⟩
  case g => taint_decide

theorem joint_ct (hA:AffineOk) (base tbl sp:Addr) (S K:Nat) (hS:S<scalarLimit) (hK:K<scalarLimit) :
    RelCT isa (fun s t => Pinned sp tbl (PairInput base tbl S K) s ∧
      Pinned sp tbl (PairInput base tbl S K) t) joint (fun _ _ => True):=by
  obtain ⟨ph,pa⟩:=pair_analysis
  have ha:∀ s t,Pinned sp tbl (PairInput base tbl S K) s ∧
      Pinned sp tbl (PairInput base tbl S K) t →
      Taint.AgreeS [baseSym] (Taint.ofRegs [.x3]) s t:=by
    intro s t h
    refine ⟨⟨h.1.2.1.trans h.2.2.1.symm,?_⟩,?_⟩
    · intro r hr
      obtain rfl:=List.mem_singleton.mp (Taint.mem_ofRegs.mp hr)
      exact h.1.1.scr.x3.trans h.2.1.scr.x3.symm
    · intro n hn;obtain rfl:=List.mem_singleton.mp hn
      exact h.1.2.2.trans h.2.2.2.symm
  exact seq_same (RelCT.taint (A:=taintS [baseSym]) (Taint.ofRegs [.x3]) ha pa)
    (fun _ h => pair_ctx hS hK h) (jointDigits_ct hA base tbl sp S K)

end VG.Proof.Ed448.AArch64.Sparse

end

end

/-! ### `Ed448.AArch64.Sparse.Timing`, which only this module used -/

section

/-! ### `Ed448.AArch64.Sparse.TimingPrepare`, which only this module used -/

section

/-! The decoding/table prefix supplies the two public scalar values to recoding. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse
open VG VG.AArch64
open VG.Impl.Ed448.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.X448.AArch64 (BITS ACC)
open VG.Proof.X448.AArch64 (off ofs)
open VG.Proof.Ed448.AArch64.Window (Persist wfront_ok)
open VG.Spec.Ed448 (bytesAt decodeLE)

structure PrepareInput (base:Addr) (S K:Nat) (s:State) : Prop where
  h3 : s.gpr .x3=base
  hw : (⟨base,8192⟩:Region)∈s.wr
  hn : base.toNat+8192≤2^64
  rpk : ∀ i<50,InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 i) 8
  rsg : ∀ i<107,InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 i) 8
  rch : ∀ i<50,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 i) 8
  fpk : ∀ i<57,8192≤ofs base (s.gpr .x0+BitVec.ofNat 64 i)
  fsg : ∀ i<114,8192≤ofs base (s.gpr .x1+BitVec.ofNat 64 i)
  fch : ∀ i<57,8192≤ofs base (s.gpr .x2+BitVec.ofNat 64 i)
  bt : BaseTableAt s base (s.syms baseSym)
  svalue : S=decodeLE (bytesAt s.mem (s.gpr .x1+BitVec.ofNat 64 57) 57)
  kvalue : K=decodeLE (bytesAt s.mem (s.gpr .x2) 57)

theorem prepare_ok (hR:VG.Proof.Ed448.RecoverOk) {s:State} {base:Addr} {S K:Nat}
    (h:PrepareInput base S K s) :
    WP isa prepare s fun t => PairInput base (t.syms baseSym) S K t:=by
  unfold prepare
  apply WP.assoc'
  refine WP.seq (WP.mono_syms (wfront_ok hR h.h3 h.hw h.hn h.rpk h.rsg h.rch h.fpk h.fsg h.fch) fun a F asy => ?_)
  have pa:Persist base s.gpr s.v (fun i => s.mem (s.gpr .x2+BitVec.ofNat 64 i)) a.mem:=
    ⟨F.saved,F.savedX,F.savedV,F.lrs,F.kb⟩
  refine WP.seq (WP.mono_syms (normalizeKey_ok F.scr F.bnd) fun b ⟨bk,bb,bx,bsm,bp⟩ bsy => ?_)
  have pb:=pa.outside2 bk.mem
  refine WP.mono_syms (oddTable_ok (bk.scr F.scr) bb bx) fun c T csy => ?_
  have pc:Persist base s.gpr s.v (fun i => s.mem (s.gpr .x2+BitVec.ofNat 64 i)) c.mem:=
    pb.of_frame fun x hx => T.mem x (by omega_using [hx]) (by simp only [ACC];omega_using [hx])
      (by simp only [RX];omega_using [hx]) (by simp only [RY,CAN];omega_using [hx])
  have cbits:∀ i<456,c.mem (off base (BITS+i))=BitVec.ofNat 8 (WnafWide.bit S i):=by
    intro i hi
    have ho:ofs base (off base (BITS+i))=BITS+i:=VG.Proof.X448.AArch64.ofs_off' base (by simp only [BITS];omega_using [hi])
    rw [T.mem _ (Or.inr (by rw [ho];simp only [BITS];omega_using []))
      (Or.inl (by rw [ho];simp only [BITS,ACC];omega_using [hi]))
      (Or.inl (by rw [ho];simp only [BITS,RX];omega_using [hi]))
      (Or.inl (by rw [ho];simp only [BITS,RY,CAN];omega_using [hi])),
      bk.mem _ (Or.inr (by rw [ho];simp only [BITS];omega_using []))
        (Or.inl (by rw [ho];simp only [BITS,ACC];omega_using [hi]))]
    have hv:=F.bits i (by omega_using [hi])
    rw [VG.Proof.X448.AArch64.Base.bit_eq,←h.svalue] at hv
    exact hv
  have cbytes:bytesAt c.mem (off base KB) 57=bytesAt s.mem (s.gpr .x2) 57:=by
    unfold bytesAt
    apply List.map_congr_left
    intro i hi
    have hi':i<57:=List.mem_range.mp hi
    rw [Offset.add_add]
    exact pc.kb i hi'
  have cbt:BaseTableAt c base (c.syms baseSym):=by
    rw [csy,bsy,asy]
    apply h.bt.of_far
    · rw [T.rd,T.wr,bk.regs.2.1,bk.regs.2.2,F.rd,F.wr]
    · intro x hx
      rw [T.mem x (Or.inr (by omega_using [hx])) (Or.inr (by simp only [ACC];omega_using [hx]))
        (Or.inr (by simp only [RX];omega_using [hx])) (Or.inr (by simp only [TAB];omega_using [hx])),
        bk.mem x (Or.inr (by omega_using [hx])) (Or.inr (by simp only [ACC];omega_using [hx])),F.mem x (Or.inr hx)]
  exact ⟨T.scr,T.env,⟨_,T.tab⟩,T.xbound,cbt,cbits,by rw [cbytes];exact h.kvalue.symm⟩

private theorem prepare_analysis : ∃ h,((taintS [baseSym]).check
    (Taint.ofRegs [.x0,.x1,.x2,.x3]) prepare h).isSome=true:=by
  apply exists_isSome_of_eraseT
  simp only [Code.eraseT,prepare,wfront,ventry,bitsAt,decodes,negA,decode,Point56.powCall,
    fnCall,Point56.powFn,asFn,ops_eraseT,List.map_append,eqSlots_eraseT,
    normalizeKey,oddTable,tableBody,Point56.addCall,Point56.addFn,Point56.doubleCall,Point56.doubleFn]
  refine ⟨?h,?g⟩
  case g => taint_decide

structure Entry (base pk sig ch:Addr) (S K:Nat) (s:State) : Prop where
  pre : PrepareInput base S K s
  pk : s.gpr .x0=pk
  sig : s.gpr .x1=sig
  ch : s.gpr .x2=ch

theorem prepare_ct (hR:VG.Proof.Ed448.RecoverOk) (base pk sig ch sp tbl:Addr) (S K:Nat) :
    RelCT isa (fun s t => Pinned sp tbl (Entry base pk sig ch S K) s ∧
      Pinned sp tbl (Entry base pk sig ch S K) t) prepare
      (fun s t => Pinned sp tbl (PairInput base tbl S K) s ∧
        Pinned sp tbl (PairInput base tbl S K) t):=by
  obtain ⟨ph,pa⟩:=prepare_analysis
  have ha:∀ s t,Pinned sp tbl (Entry base pk sig ch S K) s ∧
      Pinned sp tbl (Entry base pk sig ch S K) t →
      Taint.AgreeS [baseSym] (Taint.ofRegs [.x0,.x1,.x2,.x3]) s t:=by
    intro s t h
    refine ⟨⟨h.1.2.1.trans h.2.2.1.symm,?_⟩,?_⟩
    · intro r hr
      simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h.1.1.pk.trans h.2.1.pk.symm
      · exact h.1.1.sig.trans h.2.1.sig.symm
      · exact h.1.1.ch.trans h.2.1.ch.symm
      · exact h.1.1.pre.h3.trans h.2.1.pre.h3.symm
    · intro n hn;obtain rfl:=List.mem_singleton.mp hn
      exact h.1.2.2.trans h.2.2.2.symm
  have hw:∀ s,Pinned sp tbl (Entry base pk sig ch S K) s →
      WP isa prepare s (Pinned sp tbl (PairInput base tbl S K)):=by
    intro s h
    obtain ⟨tr,t,e,ht⟩:=prepare_ok hR h.1.pre
    have sy:t.syms baseSym=tbl:=by rw [Exec.syms e];exact h.2.2
    exact ⟨tr,t,e,sy ▸ ht,(Exec.sp e).trans h.2.1,sy⟩
  exact ((RelCT.taint (A:=taintS [baseSym]) (Taint.ofRegs [.x0,.x1,.x2,.x3]) ha pa).wp
    (fun s t h => ⟨hw s h.1,hw t h.2⟩)).mono (fun _ _ h => h) (fun _ _ h => h.2)

end VG.Proof.Ed448.AArch64.Sparse

end

end

/-! Full sparse verification timing depends only on public scalar values and addresses. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse
open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.AArch64 (wfinish wcmp wresult fnCall asFn)
open VG.Impl.Ed448.WnafWide (scalarLimit)

private theorem tail_analysis : ∃ h,((taintS [baseSym]).check (Taint.ofRegs [.x3])
    (.seq cross wfinish) h).isSome=true:=by
  apply exists_isSome_of_eraseT
  simp only [Code.eraseT,cross,wfinish,wcmp,wresult,VG.Impl.Ed448.AArch64.Point56.doubleCall,
    fnCall,VG.Impl.Ed448.AArch64.Point56.doubleFn,asFn,List.map_append,eqSlots_eraseT]
  refine ⟨?h,?g⟩
  case g => taint_decide

private theorem joint_tail_ctx (hA:AffineOk) {base sp tbl:Addr} {S K:Nat} {s:State}
    (hS:S<scalarLimit) (hK:K<scalarLimit) (h:Pinned sp tbl (PairInput base tbl S K) s) :
    WP isa joint s (Pinned sp tbl (fun t => t.gpr .x3=base)):=by
  obtain ⟨P,hp⟩:=h.1.tab
  have bt:BaseTableAt s base (s.syms baseSym):=by rw [h.2.2];exact h.1.bt
  obtain ⟨tr,t,e,ht⟩:=joint_ok hA h.1.scr h.1.bnd hp h.1.xb bt hS hK h.1.bits h.1.kv
  exact ⟨tr,t,e,ht.core.scr.x3,(Exec.sp e).trans h.2.1,by rw [Exec.syms e];exact h.2.2⟩

theorem verifyEquation_ct (hA:AffineOk) (hR:VG.Proof.Ed448.RecoverOk) (base pk sig ch sp tbl:Addr)
    (S K:Nat) (hS:S<scalarLimit) (hK:K<scalarLimit) :
    RelCT isa (fun s t => Pinned sp tbl (Entry base pk sig ch S K) s ∧
      Pinned sp tbl (Entry base pk sig ch S K) t)
      VG.Impl.Ed448.AArch64.Sparse.verifyEquation (fun _ _ => True):=by
  have ht:RelCT isa (fun s t => Pinned sp tbl (fun u => u.gpr .x3=base) s ∧
      Pinned sp tbl (fun u => u.gpr .x3=base) t) (.seq cross wfinish) (fun _ _ => True):=by
    obtain ⟨th,ta⟩:=tail_analysis
    apply RelCT.taint (A:=taintS [baseSym]) (Taint.ofRegs [.x3]) _ ta
    intro s t h
    refine ⟨⟨h.1.2.1.trans h.2.2.1.symm,?_⟩,?_⟩
    · intro r hr
      obtain rfl:=List.mem_singleton.mp (Taint.mem_ofRegs.mp hr)
      exact h.1.1.trans h.2.1.symm
    · intro n hn;obtain rfl:=List.mem_singleton.mp hn
      exact h.1.2.2.trans h.2.2.2.symm
  have hh:RelCT isa (fun s t => Pinned sp tbl (Entry base pk sig ch S K) s ∧
      Pinned sp tbl (Entry base pk sig ch S K) t)
      (.seq prepare (.seq joint (.seq cross wfinish))) (fun _ _ => True):=
    (prepare_ct hR base pk sig ch sp tbl S K).seq
      (seq_same (joint_ct hA base tbl sp S K hS hK) (fun _ h => joint_tail_ctx hA hS hK h) ht)
  exact hh.assoc.assoc

end VG.Proof.Ed448.AArch64.Sparse

end

end

/-! Correctness and timing against the unchanged reviewed Ed448 equation contract. -/

-- Formerly `VerifiedGarbage/Proof/Ed448/AArch64/Sparse/LocalCorrect.lean`, which only this module imported.
section

/-! The sparse equation meets the local correctness, ABI and timing interface. -/

section

namespace VG.Proof.Ed448.AArch64.Sparse
open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Proof.X448.AArch64 (ofs far)
open VG.Impl.Ed448.WnafWide (scalarLimit)

private theorem prepare_pre {s:State} (h:verifyEquationLocal.pre s) :
    PrepareInput (s.gpr .x3) (signatureScalar s) (challengeScalar s) s:=by
  obtain ⟨hr,hw,hpk,hsg,hch,hn,hb⟩:=h
  refine ⟨rfl,by rw [hw];simp,hn,?_,?_,?_,?_,?_,?_,held_baseTable hb ?_,rfl,rfl⟩
  · intro i hi
    exact ⟨⟨s.gpr .x0,57⟩,by rw [hr];simp,Offset.contains_base _ (by omega) (by omega)⟩
  · intro i hi
    exact ⟨⟨s.gpr .x1,114⟩,by rw [hr];simp,Offset.contains_base _ (by omega) (by omega)⟩
  · intro i hi
    exact ⟨⟨s.gpr .x2,57⟩,by rw [hr];simp,Offset.contains_base _ (by omega) (by omega)⟩
  · intro i hi;exact far hpk hi (by decide)
  · intro i hi;exact far hsg hi (by decide)
  · intro i hi;exact far hch hi (by decide)
  · rw [hr,baseWords_length];simp

private theorem scalar_bound (m:Mem) (p:Addr) :
    Spec.Ed448.decodeLE (Spec.Ed448.bytesAt m p 57)<scalarLimit:=by
  have h:=VG.Proof.Ed448.decodeLE_lt' (Spec.Ed448.bytesAt m p 57)
  have hl:(Spec.Ed448.bytesAt m p 57).length=57:=by simp [Spec.Ed448.bytesAt]
  rwa [hl,←WnafWide.scalarLimit_eq] at h

theorem equation_ok (hA:AffineOk) (hR:VG.Proof.Ed448.RecoverOk) (s:State) (h:verifyEquationLocal.pre s) :
    ∃ tr t,Exec isa VG.Impl.Ed448.AArch64.Sparse.verifyEquation s tr t ∧
      abiPreserved s t ∧ verifyEquationLocal.post s t:=by
  have p:=prepare_pre h
  obtain ⟨tr,t,e,hg,hv,hr⟩:=correct hA hR p.h3 p.hw p.hn p.rpk p.rsg p.rch p.fpk p.fsg p.fch p.bt
  exact ⟨tr,t,e,⟨hg,Exec.sp e,hv⟩,hr⟩

theorem equation_ct (hA:AffineOk) (hR:VG.Proof.Ed448.RecoverOk) :
    ConstantTime isa verifyEquationLocal.pre verifyEquationLocal.pub VG.Impl.Ed448.AArch64.Sparse.verifyEquation:=by
  intro s t tr tr' u v hs ht hp es et
  obtain ⟨hsp,h0,h1,h2,h3,hsy,hS,hK⟩:=hp
  have hd:=verifyEquation_ct hA hR (s.gpr .x3) (s.gpr .x0) (s.gpr .x1) (s.gpr .x2) s.sp
    (s.syms baseSym) (signatureScalar s) (challengeScalar s)
    (scalar_bound _ _) (scalar_bound _ _)
  apply (hd s t tr tr' u v ?_ es et).1
  refine ⟨⟨⟨prepare_pre hs,rfl,rfl,rfl⟩,rfl,rfl⟩,⟨?_,hsp.symm,hsy.symm⟩⟩
  rw [h3,hS,hK]
  exact ⟨prepare_pre ht,h0.symm,h1.symm,h2.symm⟩

theorem equation_eqOk (hA:AffineOk) (hR:VG.Proof.Ed448.RecoverOk) : EqOk:=⟨equation_ok hA hR,equation_ct hA hR⟩

end VG.Proof.Ed448.AArch64.Sparse
end

end

-- Formerly `VerifiedGarbage/Proof/Ed448/AArch64/Sparse/Affine.lean`, which only this module imported.
section

/-! The affine addition, by a call of the comb's. -/

section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.X448.AArch64 (slot ACC)
open VG.Impl.X448.AArch64.Fast (saved)
open VG.Proof.X448.AArch64 (Scr Keeps Outside Outside2 ofs)
open VG.Proof.X448.AArch64.Weak (Index)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd Same fclob indeps_ops_mul2)
open VG.Proof.X448.AArch64.Base (affEnv)
open VG.Proof.Curve448.AArch64.Fast (Mb)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

private theorem mask_ok {s:State} {base:Addr} (hs:Scr s base) :
    WP isa (.block [.movz .x .x12 0xffff 0,.movk .x .x12 0x0fff 1]) s fun t =>
      Keeps [] s t ∧ t.mem=s.mem := by
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,State.read,Size.bits,Nat.reduceMul,
    Nat.reduceLT,ite_true,RegUpd.gpr_write,BitVec.setWidth_eq,Option.some.injEq,exists_eq_left']
  refine ⟨⟨fun r _ => ?_,rfl,rfl⟩,rfl⟩
  by_cases h:r= .x12
  · subst r
    simp only [RegUpd.gpr_write,ite_true,hs.mask]
    rfl
  · simp only [RegUpd.gpr_write,h,ite_false]

theorem addAffine_ok {s:State} {base:Addr} (hs:Scr s base) (hb:BEnv s.mem base)
    (hz:Bnd Mb s.mem base (slot 19)) :
    WP isa VG.Impl.Ed448.AArch64.Sparse.addAffine s fun t =>
      AffineKeep base s t ∧ BEnv t.mem base ∧
      Same base (VG.Proof.X448.AArch64.Base.temps++[5,3,4]) s.mem t.mem ∧
      Bnd Mb t.mem base (slot 3) ∧ Bnd Mb t.mem base (slot 4) ∧ Bnd Mb t.mem base (slot 5) ∧
      EV t.mem base=affEnv 3 4 5 6 7 (EV s.mem base) := by
  unfold VG.Impl.Ed448.AArch64.Sparse.addAffine
  rw [WP.seq_iff,WP.block_append_iff]
  refine WP.mono (save_ok hs) fun a ⟨sv,fo,ag,ar,aw⟩ => ?_
  have ak:Keeps [] s a:=⟨fun _ _ => congrFun ag _,ar,aw⟩
  have ha:Scr a base:=hs.of_keeps ak (by decide)
  refine WP.mono (mask_ok ha) fun b ⟨bk,bm⟩ => ?_
  have hb':Scr b base:=ha.of_keeps bk (by decide)
  have bb:BEnv b.mem base:=by rw [bm];exact save_bounds fo hb
  have bz:Bnd Mb b.mem base (slot 19):=by
    rw [bm]
    intro j hj
    rw [fo.limbs (Or.inl (by decide)) (by decide) (by omega)]
    exact hz j hj
  refine WP.seq (WP.mono (VG.Proof.X448.AArch64.Base.affCall_ok hb' bb bz)
    fun c ⟨⟨ckr,ckm⟩,cb,cs,cx,cy,cz,ce⟩ => ?_)
  have hsv:Saved base s.gpr c.mem:=fun i hi => by
    rw [ckm.word (Or.inr (by simp only [GSAVE];omega)) (Or.inr (by simp only [ACC,GSAVE];omega)) (by simp only [GSAVE];omega),bm]
    exact sv i hi
  refine WP.mono (restore_ok (hb'.of_keeps ckr (by decide)) hsv) fun t ⟨tg,tm,tk⟩ => ?_
  refine ⟨⟨?_,tg,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · exact ((ak.mono (by decide)).trans (bk.mono (by decide))).trans
      (ckr.trans (tk.mono (by decide)))
  · intro x hx hy hz
    rw [tm,ckm x hx hy,bm,fo x hz]
  · rw [tm]
    exact cb
  · intro i hi j hj
    rw [tm,cs i hi j hj,bm]
    have h:=i.isLt
    exact fo.limbs (Or.inl (by simp only [slot,GSAVE];omega)) (by simp only [slot];omega) (by omega)
  · rw [tm]
    exact cx
  · rw [tm]
    exact cy
  · rw [tm]
    exact cz
  · rw [tm,ce,bm,save_env fo]

theorem affine_ok : AffineOk:=⟨fun hs hb hz => addAffine_ok hs hb hz⟩

end VG.Proof.Ed448.AArch64.Sparse
end

end

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse
open VG VG.AArch64 VG.Impl.Ed448.AArch64.Sparse

theorem verified_eqOk (hR:VG.Proof.Ed448.RecoverOk) : EqOk:=equation_eqOk affine_ok hR

end VG.Proof.Ed448.AArch64.Sparse
