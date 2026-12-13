module

public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Joint
public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Recode
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Core
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.JointStep
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Mem
import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Magnitude
import VerifiedGarbage.Proof.Ed448.AArch64.VerifyChecks
import VerifiedGarbage.Proof.Ed448.AArch64.Window.Move
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.X448.AArch64.Weak.Counters


/-! The descending joint loop represents the complete unreduced scalar pair. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.WnafWide (digitAt residual)
open VG.Impl.X448.AArch64 (BITS)
open VG.Proof.X448.AArch64 (off)
open VG.Proof.X448.AArch64.Base (pt)
open VG.Proof.Ed448 (Rep baseAff dZ)
open VG.Proof.EdwardsLaw (EPoint)
open VG.Proof.Curve448.AArch64.Fast (Mb)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

theorem baseDigit_bound (k i:Nat) : -127≤digitAt true k i ∧ digitAt true k i≤127:=by
  have h:=WnafWide.digit_bounds true (residual true k i)
  change (-128:Int)<digitAt true k i ∧ digitAt true k i<128 at h
  omega_using [h]

theorem keyDigit_bound (k i:Nat) : -15≤digitAt false k i ∧ digitAt false k i≤15:=by
  have h:=WnafWide.digit_bounds false (residual false k i)
  change (-16:Int)<digitAt false k i ∧ digitAt false k i<16 at h
  omega_using [h]

structure JointInv (s₀:State) (base:Addr) (P:Spec.Ed448.Point) (S K n:Nat) (s:State) : Prop where
  bound : n≤464
  core : Core base s
  counter : s.gpr .x19=BitVec.ofNat 64 n
  tab : OddTabOk s.mem base P 8
  xb : ∀ e<8,∀ w<8,(Window.tw s.mem base e w).toNat<Mb
  baseTable : BaseTableAt s base (s.syms baseSym)
  sd : ∀ i<464,s.mem (off base (SDIG+i))=BitVec.ofInt 8 (digitAt true S i)
  kd : ∀ i<464,s.mem (off base (BITS+i))=BitVec.ofInt 8 (digitAt false K i)
  rep : ∀ a:EPoint dZ,Rep P a → Rep (pt (EV s.mem base) 3 4 5)
    ((residual true S n:Int) • baseAff+(residual false K n:Int) • a)
  chk : s.gpr .x20=s₀.gpr .x20
  rd : s.rd=s₀.rd
  wr : s.wr=s₀.wr
  mem : JointFrame base s₀.mem s.mem

theorem jointRound_ok (hA:AffineOk) {s₀ s:State} {base:Addr} {P:Spec.Ed448.Point} {S K i:Nat}
    (h:JointInv s₀ base P S K (i+1) s) :
    WP isa step s fun t => JointInv s₀ base P S K i t ∧ t.gpr .x9=BitVec.ofNat 64 i:=by
  have hi:i<464:=by have := h.bound;omega_using [this]
  refine WP.mono_syms (jointStep_ok hA h.core h.tab h.xb h.baseTable hi h.counter
    (baseDigit_bound S i) (keyDigit_bound K i) (h.sd i hi) (h.kd i hi))
    fun t ⟨tc,tk,t19,t9,tp⟩ sy => ?_
  refine ⟨⟨by omega_using [hi],tc,t19,tk.mem.oddTable h.tab,tk.mem.xbounds h.xb,?_,?_,?_,?_,?_,?_,?_,?_⟩,t9⟩
  · rw [sy]
    exact h.baseTable.of_frame (by rw [tk.regs.2.1,tk.regs.2.2]) tk.mem
  · intro j hj
    rw [tk.mem.baseDigit hj]
    exact h.sd j hj
  · intro j hj
    rw [tk.mem.keyDigit hj]
    exact h.kd j hj
  · intro a ha
    rw [tp]
    exact WnafWide.round_rep (h.rep a ha)
      (WnafWide.keyEntry_rep ha (WnafWide.digit_zero_or_odd false _))
  · rw [tk.regs.1 _ (by decide)]
    exact h.chk
  · rw [tk.regs.2.1]
    exact h.rd
  · rw [tk.regs.2.2]
    exact h.wr
  · exact fun x a b c => (tk.mem x a b c).trans (h.mem x a b c)

private theorem counter_zero : ∀ i<464,(BitVec.ofNat 64 i==0)=decide (i=0):=by decide +kernel

theorem jointLoop_ok (hA:AffineOk) {s₀ s:State} {base:Addr} {P:Spec.Ed448.Point} {S K n:Nat}
    (hn:0<n) (h:JointInv s₀ base P S K n s) :
    WP isa (.loop step (.nonzero .x .x9)) s (JointInv s₀ base P S K 0):=by
  refine WP.loop (M:=isa) (body:=step) (c:=.nonzero .x .x9)
    (Q:=JointInv s₀ base P S K 0)
    (fun m s => 0<m ∧ JointInv s₀ base P S K m s) ?_ n s ⟨hn,h⟩
  intro m s ⟨hm,h⟩
  obtain ⟨i,rfl⟩:∃ i,m=i+1:=⟨m-1,by omega_using [hm]⟩
  refine WP.mono (jointRound_ok hA h) fun t ⟨ht,t9⟩ => ?_
  have hi:i<464:=by have := h.bound;omega_using [this]
  simp only [eval,State.read,BitVec.setWidth_eq,t9,bne,counter_zero i hi]
  by_cases hz:i=0
  · subst i
    exact Or.inl ⟨rfl,ht⟩
  · refine Or.inr ⟨?_,i,by omega_using [],by omega_using [hz],ht⟩
    simp only [hz,decide_false,Bool.not_false]

end VG.Proof.Ed448.AArch64.Sparse

end

/-! Leading-zero scanning stops at the first nonzero pair, including the all-zero pair. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.X448.AArch64 (BITS)
open VG.Proof.X448.AArch64 (Scr Keeps off)

abbrev trimClob : List Reg := [.x19,.x2,.x11,.x7,.x9,.x4]

private theorem guard_fact : ∀ i<464,
    (BitVec.ofNat 64 i-(1#64))>>>63=(if i=0 then 1 else 0):=by decide +kernel

private theorem trimTail_ok {s:State} {i:Nat} (hi:i<464)
    (hc:s.gpr .x19=BitVec.ofNat 64 i) {ds dk:Int}
    (hsd:-127≤ds ∧ ds≤127) (hkd:-127≤dk ∧ dk≤127)
    (h7:s.gpr .x7=(BitVec.ofInt 8 ds).setWidth 64)
    (h11:s.gpr .x11=(BitVec.ofInt 8 dk).setWidth 64) :
    WP isa (.block [.logic .orr .x .x9 .x7 .x11,.subImm .x .x4 .x19 1,
      .lsr .x .x4 .x4 63,.logic .orr .x .x9 .x9 .x4]) s fun t =>
      (t.gpr .x9==0)=decide (ds=0 ∧ dk=0 ∧ i≠0) ∧ Keeps [.x9,.x4] s t ∧ t.mem=s.mem:=by
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,State.read,Size.bits,Nat.reduceLT,
    ite_true,RegUpd.gpr_write,BitVec.setWidth_eq,h7,h11,hc,guard_fact i hi,
    ite_false,reduceCtorEq,Option.some.injEq,exists_eq_left']
  refine ⟨?_,⟨fun r hr => ?_,rfl,rfl⟩,rfl⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,VG.Proof.Ed448.AArch64.or_eq_zero64]
    have hs:=encoded_zero hsd
    have hk:=encoded_zero hkd
    have hs':((BitVec.ofInt 8 ds).setWidth 64=0)↔ds=0:=by
      simpa only [beq_iff_eq,decide_eq_true_eq] using Bool.eq_iff_iff.mp hs
    have hk':((BitVec.ofInt 8 dk).setWidth 64=0)↔dk=0:=by
      simpa only [beq_iff_eq,decide_eq_true_eq] using Bool.eq_iff_iff.mp hk
    rw [hs',hk']
    by_cases hz:i=0 <;> simp [hz]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [RegUpd.gpr_write,hr.1,hr.2,ite_false]

theorem trimStep_ok {s:State} {base:Addr} (hs:Scr s base) {i:Nat} (hi:i<464)
    (hc:s.gpr .x19=BitVec.ofNat 64 (i+1)) {ds dk:Int}
    (hsd:-127≤ds ∧ ds≤127) (hkd:-127≤dk ∧ dk≤127)
    (hbs:s.mem (off base (SDIG+i))=BitVec.ofInt 8 ds)
    (hbk:s.mem (off base (BITS+i))=BitVec.ofInt 8 dk) :
    WP isa (.block trimStep) s fun t =>
      t.gpr .x19=BitVec.ofNat 64 i ∧
      (t.gpr .x9==0)=decide (ds=0 ∧ dk=0 ∧ i≠0) ∧ Keeps trimClob s t ∧ t.mem=s.mem:=by
  have he:trimStep=[.subImm .x .x19 .x19 1]++(baseDigit++([.addImm .x .x7 .x11 0]++
      (keyDigit++[.logic .orr .x .x9 .x7 .x11,.subImm .x .x4 .x19 1,
        .lsr .x .x4 .x4 63,.logic .orr .x .x9 .x9 .x4]))):=by simp only [trimStep,List.append_assoc]
  rw [he,WP.block_append_iff]
  refine WP.mono (VG.Proof.X448.AArch64.Weak.decCounter_ok (by omega_using [hi]) hc)
    fun a ⟨a19,ag,am,ar,aw,_⟩ => ?_
  have ak:Keeps [.x19] s a:=⟨fun r hr => ag r (by simpa only [List.mem_singleton] using hr),ar,aw⟩
  have ha:=hs.of_keeps ak (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (baseDigit_ok ha hi a19) fun b ⟨b11,bk,bm⟩ => ?_
  have hb:=ha.of_keeps bk (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (Window.mov_ok .x7 .x11 b) fun c ⟨c7,cm,ck⟩ => ?_
  have hc':=hb.of_keeps ck (by decide)
  rw [WP.block_append_iff]
  have c19:c.gpr .x19=BitVec.ofNat 64 i:=(ck.1 _ (by decide)).trans ((bk.1 _ (by decide)).trans a19)
  refine WP.mono (keyDigit_ok hc' hi c19) fun d ⟨d11,dk',dm⟩ => ?_
  have d19:d.gpr .x19=BitVec.ofNat 64 i:=(dk'.1 _ (by decide)).trans c19
  have d7:d.gpr .x7=(BitVec.ofInt 8 ds).setWidth 64:=by
    rw [dk'.1 _ (by decide),c7,b11,am,hbs]
  have d11':d.gpr .x11=(BitVec.ofInt 8 dk).setWidth 64:=by rw [d11,cm,bm,am,hbk]
  refine WP.mono (trimTail_ok hi d19 hsd hkd d7 d11') fun t ⟨tz,tk,tm⟩ => ?_
  refine ⟨(tk.1 _ (by decide)).trans d19,tz,?_,?_⟩
  · have k1:Keeps trimClob s b:=(ak.mono (by decide)).trans (bk.mono (by decide))
    have k2:Keeps trimClob b d:=(ck.mono (by decide)).trans (dk'.mono (by decide))
    exact (k1.trans k2).trans (tk.mono (by decide))
  · rw [tm,dm,cm,bm,am]

end VG.Proof.Ed448.AArch64.Sparse

end

/-! Complete joint multiplication from the two public signed digit streams. -/

-- Formerly `VerifiedGarbage/Proof/Ed448/AArch64/Sparse/Trim.lean`, which only this module imported.
section

/-! Leading zero pairs may be omitted: both remaining recoded scalars are zero above the chosen start. -/

section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.WnafWide (digitAt residual)
open VG.Impl.X448.AArch64 (BITS)
open VG.Proof.X448.AArch64 (Scr Keeps off)

private theorem residual_zero {wide:Bool} {k i:Nat}
    (hr:residual wide k (i+1)=0) (hd:digitAt wide k i=0) : residual wide k i=0:=by
  have h:=WnafWide.residual_step wide k i
  rw [hr,hd] at h
  omega

theorem trim_ok {s:State} {base:Addr} (hs:Scr s base) {S K:Nat}
    (hS:S<VG.Impl.Ed448.WnafWide.scalarLimit) (hK:K<VG.Impl.Ed448.WnafWide.scalarLimit) (hc:s.gpr .x19=BitVec.ofNat 64 464)
    (hsd:∀ i<464,s.mem (off base (SDIG+i))=BitVec.ofInt 8 (digitAt true S i))
    (hkd:∀ i<464,s.mem (off base (BITS+i))=BitVec.ofInt 8 (digitAt false K i)) :
    WP isa (.loop (.block trimStep) (.zero .x .x9)) s fun t =>
      ∃ i<464,t.gpr .x19=BitVec.ofNat 64 i ∧ residual true S (i+1)=0 ∧ residual false K (i+1)=0 ∧
        Keeps trimClob s t ∧ t.mem=s.mem:=by
  have rS:residual true S 464=0:=WnafWide.residual_end true (k:=S) (by exact hS)
  have rK:residual false K 464=0:=WnafWide.residual_end false (k:=K) (by exact hK)
  let inv:=fun m (t:State) =>
    0<m ∧ m≤464 ∧ t.gpr .x19=BitVec.ofNat 64 m ∧
      residual true S m=0 ∧ residual false K m=0 ∧ Keeps trimClob s t ∧ t.mem=s.mem
  refine WP.loop (M:=isa) (body:=.block trimStep) (c:=.zero .x .x9)
    (Q:=fun t => ∃ i<464,t.gpr .x19=BitVec.ofNat 64 i ∧ residual true S (i+1)=0 ∧
      residual false K (i+1)=0 ∧ Keeps trimClob s t ∧ t.mem=s.mem)
    inv ?_ 464 s ⟨by decide,by decide,hc,rS,rK,Keeps.refl _ _,rfl⟩
  intro m u ⟨hm,hm',u19,rs,rk,ku,um⟩
  obtain ⟨i,rfl⟩:∃ i,m=i+1:=⟨m-1,by omega⟩
  have hi:i<464:=by omega
  refine WP.mono (trimStep_ok (ds:=digitAt true S i) (dk:=digitAt false K i) (hs.of_keeps ku (by decide)) hi u19
    (baseDigit_bound S i) (by have := keyDigit_bound K i;omega)
    (by rw [um];exact hsd i hi) (by rw [um];exact hkd i hi))
    fun t ⟨t19,tz,kt,tm⟩ => ?_
  simp only [eval,State.read,BitVec.setWidth_eq,tz]
  by_cases hz:digitAt true S i=0 ∧ digitAt false K i=0 ∧ i≠0
  · refine Or.inr ⟨?_,i,by omega,?_⟩
    · exact congrArg some (decide_eq_true hz)
    · exact ⟨by omega,by omega,t19,residual_zero rs hz.1,residual_zero rk hz.2.1,
        ku.trans kt,tm.trans um⟩
  · refine Or.inl ⟨?_,i,hi,t19,rs,rk,ku.trans kt,tm.trans um⟩
    exact congrArg some (decide_eq_false hz)

end VG.Proof.Ed448.AArch64.Sparse
end

end

-- Formerly `VerifiedGarbage/Proof/Ed448/AArch64/Sparse/JointInit.lean`, which only this module imported.
section

/-! Initialize a bounded neutral accumulator and the joint public counter. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.X448.AArch64 (slot ACC)
open VG.Impl.X448.AArch64.Base (constSlot)
open VG.Proof.X448.AArch64 (Scr Keeps Outside2 limbs word)
open VG.Proof.X448.AArch64.Weak (Index)
open VG.Proof.X448.AArch64.Fast (BEnv)
open VG.Proof.Curve448.AArch64.Fast (Mb)
open VG.Proof.X448.AArch64.Base (pt limb_lt)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

theorem jointInit_ok {s:State} {base:Addr} (hs:Scr s base) (hb:BEnv s.mem base) :
    WP isa (.block init) s fun t => Core base t ∧ t.gpr .x19=BitVec.ofNat 64 464 ∧
      pt (EV t.mem base) 3 4 5=Spec.Ed448.identity ∧
      Outside2 base 64 2816 ACC 1152 s.mem t.mem ∧
      Keeps (.x19::pointClob) s t := by
  simp only [init,List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (constE hs hb 3 0) fun a ⟨ab,_,ae,_,ao,ak⟩ => ?_
  have ha:=hs.of_keeps ak (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (constE ha ab 4 1) fun b ⟨bb,_,be,_,bo,bk⟩ => ?_
  have hb':=ha.of_keeps bk (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (constE hb' bb 5 1) fun c ⟨cb,_,ce,cv,co,ck⟩ => ?_
  have hc:=hb'.of_keeps ck (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (constE hc cb 19 0) fun d ⟨db,dsm,de,dv,do',dk⟩ => ?_
  have hd:=hc.of_keeps dk (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (constE hd db 20 1) fun e ⟨eb,esm,ee,_,eo,ek⟩ => ?_
  have he:=hd.of_keeps ek (by decide)
  refine WP.mono (VG.Proof.X448.AArch64.Weak.setCounter_ok e 464 (by decide))
    fun t ⟨t19,tg,tm,tr,tw⟩ => ?_
  have tk:Keeps [.x19] e t:=⟨fun r hr => tg r (by simpa only [List.mem_singleton] using hr),tr,tw⟩
  have et:EV t.mem base=EV e.mem base:=by rw [tm]
  refine ⟨⟨he.of_keeps tk (by decide),?_,?_,?_,?_⟩,t19,?_,?_,?_⟩
  · rw [tm]
    exact eb
  · intro w hw
    rw [tm,esm 19 (by decide) w hw]
    change (word d.mem base (slot (19:Index).val+8*w)).toNat=0
    rw [dv w hw,Window.limb_zero]
    rfl
  · rw [et,ee]
    rfl
  · intro w hw
    change limbs t.mem base (slot (5:Index).val) w<Mb
    rw [tm,esm 5 (by decide) w hw,dsm 5 (by decide) w hw]
    change (word c.mem base (slot (5:Index).val+8*w)).toNat<Mb
    rw [cv w hw]
    exact Nat.lt_of_lt_of_le (limb_lt 1 w) (by decide)
  · rw [et,ee,de,ce,be,ae]
    rfl
  · intro x hx _
    rw [tm,eo x (by simp only [slot] at hx ⊢;omega_using [hx]),do' x (by simp only [slot] at hx ⊢;omega_using [hx]),
      co x (by simp only [slot] at hx ⊢;omega_using [hx]),bo x (by simp only [slot] at hx ⊢;omega_using [hx]),
      ao x (by simp only [slot] at hx ⊢;omega_using [hx])]
  · have k1:Keeps (.x19::pointClob) s c:=((ak.mono (by decide)).trans (bk.mono (by decide))).trans
      (ck.mono (by decide))
    have k2:Keeps (.x19::pointClob) c t:=((dk.mono (by decide)).trans (ek.mono (by decide))).trans
      (tk.mono (by decide))
    exact k1.trans k2

end VG.Proof.Ed448.AArch64.Sparse
end

end

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.WnafWide (digitAt residual)
open VG.Impl.X448.AArch64 (BITS)
open VG.Proof.X448.AArch64 (Scr Keeps off)
open VG.Proof.X448.AArch64.Fast (BEnv)
open VG.Proof.Curve448.AArch64.Fast (Mb)
open VG.Proof.X448.AArch64.Base (pt)
open VG.Proof.Ed448 (Rep baseAff dZ)
open VG.Proof.EdwardsLaw (EPoint)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

theorem incCounter_ok {s:State} {i:Nat} (hc:s.gpr .x19=BitVec.ofNat 64 i) :
    WP isa (.block [.addImm .x .x19 .x19 1]) s fun t =>
      t.gpr .x19=BitVec.ofNat 64 (i+1) ∧ Keeps [.x19] s t ∧ t.mem=s.mem:=by
  apply WP.of_runBlock
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,State.read,Size.bits,Nat.reduceLT,
    ite_true,RegUpd.gpr_write,BitVec.setWidth_eq,hc,Option.some.injEq,exists_eq_left']
  refine ⟨(BitVec.ofNat_add i 1).symm,⟨fun r hr => ?_,rfl,rfl⟩,rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write,hr,ite_false]

structure JointOut (s:State) (base:Addr) (P:Spec.Ed448.Point) (S K:Nat) (t:State) : Prop where
  core : Core base t
  rep : ∀ a:EPoint dZ,Rep P a → Rep (pt (EV t.mem base) 3 4 5) ((S:Int) • baseAff+(K:Int) • a)
  chk : t.gpr .x20=s.gpr .x20
  rd : t.rd=s.rd
  wr : t.wr=s.wr
  mem : JointFrame base s.mem t.mem

theorem jointDigits_ok (hA:AffineOk) {s:State} {base:Addr} {P:Spec.Ed448.Point} {S K:Nat}
    (hs:Scr s base) (hb:BEnv s.mem base) (ht:OddTabOk s.mem base P 8)
    (hxb:∀ e<8,∀ w<8,(Window.tw s.mem base e w).toNat<Mb)
    (hbt:BaseTableAt s base (s.syms baseSym)) (hS:S<VG.Impl.Ed448.WnafWide.scalarLimit) (hK:K<VG.Impl.Ed448.WnafWide.scalarLimit)
    (hsd:∀ i<464,s.mem (off base (SDIG+i))=BitVec.ofInt 8 (digitAt true S i))
    (hkd:∀ i<464,s.mem (off base (BITS+i))=BitVec.ofInt 8 (digitAt false K i)) :
    WP isa jointDigits s (JointOut s base P S K):=by
  unfold jointDigits
  refine WP.seq (WP.mono_syms (jointInit_ok hs hb) fun a ⟨ha,a19,ap,af,ak⟩ asy => ?_)
  have fa:JointFrame base s.mem a.mem:=fun x hx hy _ => af x hx hy
  have asd:∀ i<464,a.mem (off base (SDIG+i))=BitVec.ofInt 8 (digitAt true S i):=by
    intro i hi
    rw [fa.baseDigit hi]
    exact hsd i hi
  have akd:∀ i<464,a.mem (off base (BITS+i))=BitVec.ofInt 8 (digitAt false K i):=by
    intro i hi
    rw [fa.keyDigit hi]
    exact hkd i hi
  refine WP.seq (WP.mono_syms (trim_ok ha.scr hS hK a19 asd akd)
    fun b ⟨i,hi,b19,rs,rk,bk,bm⟩ bsy => ?_)
  have hb':=ha.regsOnly bk bm (by decide)
  refine WP.seq (WP.mono_syms (incCounter_ok b19) fun c ⟨c19,ck,cm⟩ csy => ?_)
  have hc:=hb'.regsOnly ck cm (by decide)
  have mc:c.mem=a.mem:=cm.trans bm
  have fc:JointFrame base s.mem c.mem:=by rw [mc];exact fa
  have cs:Keeps (.x19::pointClob) s c:=
    ak.trans ((bk.mono (by decide)).trans (ck.mono (by decide)))
  have ci:JointInv c base P S K (i+1) c:=by
    refine ⟨by omega_using [hi],hc,c19,fc.oddTable ht,fc.xbounds hxb,?_,?_,?_,?_,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
    · rw [csy,bsy,asy]
      exact hbt.of_frame (by rw [cs.2.1,cs.2.2]) fc
    · intro j hj
      rw [mc]
      exact asd j hj
    · intro j hj
      rw [mc]
      exact akd j hj
    · intro q _
      rw [mc,ap,rs,rk]
      simpa only [Int.natCast_zero,zero_smul,add_zero] using VG.Proof.Ed448.identity_rep
  refine WP.mono (jointLoop_ok hA (by omega_using []) ci) fun t ht => ?_
  refine ⟨ht.core,?_,?_,?_,?_,fun x a b c => (ht.mem x a b c).trans (fc x a b c)⟩
  · intro a ha
    exact ht.rep a ha
  · rw [ht.chk,cs.1 _ (by decide)]
  · rw [ht.rd,cs.2.1]
  · rw [ht.wr,cs.2.2]

end VG.Proof.Ed448.AArch64.Sparse
