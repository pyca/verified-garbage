module

public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Joint
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.JointDigits
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.TimingAdd
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.TimingLoop
import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.TrimStep
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Joint
meta import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Recode
meta import VerifiedGarbage.Impl.Ed448.WnafWide
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSymMono

/-! Leading-zero scanning reveals only the two public scalar streams. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse
open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.WnafWide (digitAt)

private theorem trim_ctx {base tbl sp:Addr} {S K i:Nat} {s:State} (hi:i<464)
    (h:Pinned sp tbl (TimingCtx base tbl S K (i+1)) s) :
    WP isa (.block trimStep) s fun t => Pinned sp tbl (TimingCtx base tbl S K i) t ∧
      (t.gpr .x9==0)=decide (digitAt true S i=0 ∧ digitAt false K i=0 ∧ i≠0):=by
  obtain ⟨tr,t,e,t19,t9,tk,tm⟩:=trimStep_ok h.1.core.scr hi h.1.counter
    (baseDigit_bound S i) (by have :=keyDigit_bound K i;omega_using [this]) (h.1.sd i hi) (h.1.kd i hi)
  exact ⟨tr,t,e,⟨h.1.regsOnly tk tm (by decide) t19,(Exec.sp e).trans h.2.1,
    by rw [Exec.syms e];exact h.2.2⟩,t9⟩

theorem trim_ct (base tbl sp:Addr) (S K n:Nat) (hn:0<n) (hn':n≤464) :
    RelCT isa (fun s t => Pinned sp tbl (TimingCtx base tbl S K n) s ∧
      Pinned sp tbl (TimingCtx base tbl S K n) t)
      (.loop (.block trimStep) (.zero .x .x9)) (fun s t => ∃ i<464,
        Pinned sp tbl (TimingCtx base tbl S K i) s ∧ Pinned sp tbl (TimingCtx base tbl S K i) t):=by
  let I:=fun m s t => 0<m ∧ m≤464 ∧ Pinned sp tbl (TimingCtx base tbl S K m) s ∧
    Pinned sp tbl (TimingCtx base tbl S K m) t
  have hl:=RelCT.loop (M:=isa) (body:=.block trimStep) (c:=.zero .x .x9) (Q:=fun s t => ∃ i<464,Pinned sp tbl (TimingCtx base tbl S K i) s ∧
    Pinned sp tbl (TimingCtx base tbl S K i) t) I
  apply (hl ?_ n).mono (fun _ _ h => ⟨hn,hn',h⟩) (fun _ _ h => h)
  intro m
  by_cases hm:0<m ∧ m≤464
  · obtain ⟨i,rfl⟩:∃ i,m=i+1:=⟨m-1,by omega_using [hm]⟩
    have hi:i<464:=by omega_using [hm]
    have hs:RelCT isa (I (i+1)) (.block trimStep) (fun _ _ => True):=
      RelCT.taint (A:=taintS [baseSym]) (Taint.ofRegs [.x3,.x19])
        (fun _ _ h => timingCtx_agree h.2.2) (by taint_decide)
    apply (hs.wp (fun _ _ h => ⟨trim_ctx hi h.2.2.1,trim_ctx hi h.2.2.2⟩)).mono
      (fun _ _ h => h)
    intro s t h
    obtain ⟨_,⟨hs,s9⟩,⟨ht,t9⟩⟩:=h
    simp only [eval,State.read,BitVec.setWidth_eq,s9,t9]
    refine ⟨trivial,fun _ => ⟨i,hi,hs,ht⟩,?_⟩
    intro hc
    have hd:digitAt true S i=0 ∧ digitAt false K i=0 ∧ i≠0:=of_decide_eq_true (Option.some.inj hc)
    exact ⟨i,by omega_using [],by omega_using [hd],by omega_using [hm],hs,ht⟩
  · exact RelCT.of_false (fun _ _ h => hm ⟨h.1,h.2.1⟩)

end VG.Proof.Ed448.AArch64.Sparse

end

/-! Complete relational timing for the sparse multiplier once recoding is complete. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse
open VG VG.AArch64
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.WnafWide (digitAt)
open VG.Impl.X448.AArch64 (BITS)
open VG.Proof.X448.AArch64 (Scr off)
open VG.Proof.X448.AArch64.Fast (BEnv)
open VG.Proof.Curve448.AArch64.Fast (Mb)

structure DigitsCtx (base tbl:Addr) (S K:Nat) (s:State) : Prop where
  scr : Scr s base
  bnd : BEnv s.mem base
  sd : ∀ i<464,s.mem (off base (SDIG+i))=BitVec.ofInt 8 (digitAt true S i)
  kd : ∀ i<464,s.mem (off base (BITS+i))=BitVec.ofInt 8 (digitAt false K i)
  tab : ∃ P:Spec.Ed448.Point,OddTabOk s.mem base P 8
  xb : ∀ e<8,∀ w<8,(Window.tw s.mem base e w).toNat<Mb
  bt : BaseTableAt s base tbl

private theorem init_ctx {base tbl:Addr} {S K:Nat} {s:State} (h:DigitsCtx base tbl S K s) :
    WP isa (.block init) s (TimingCtx base tbl S K 464):=by
  refine WP.mono (jointInit_ok h.scr h.bnd) fun t ⟨tc,t19,_,tf,tk⟩ => ?_
  have k:JointFrame base s.mem t.mem:=fun x a b _ => tf x a b
  refine ⟨tc,t19,?_,?_,?_,k.xbounds h.xb,h.bt.of_frame (by rw [tk.2.1,tk.2.2]) k⟩
  · intro j hj;rw [k.baseDigit hj];exact h.sd j hj
  · intro j hj;rw [k.keyDigit hj];exact h.kd j hj
  · obtain ⟨P,hp⟩:=h.tab;exact ⟨P,k.oddTable hp⟩

private theorem pin_ctx {sp tbl:Addr} {A B:State → Prop} {p:Prog isa}
    (hw:∀ s,A s → WP isa p s B) {s:State} (h:Pinned sp tbl A s) :
    WP isa p s (Pinned sp tbl B):=wp_pinned hw h

theorem jointDigits_ct (hA:AffineOk) (base tbl sp:Addr) (S K:Nat) :
    RelCT isa (fun s t => Pinned sp tbl (DigitsCtx base tbl S K) s ∧
      Pinned sp tbl (DigitsCtx base tbl S K) t) jointDigits (fun _ _ => True):=by
  unfold jointDigits
  have ha:∀ s t,Pinned sp tbl (DigitsCtx base tbl S K) s ∧
      Pinned sp tbl (DigitsCtx base tbl S K) t →
      Taint.AgreeS [baseSym] (Taint.ofRegs [.x3]) s t:=by
    intro s t h
    refine ⟨⟨h.1.2.1.trans h.2.2.1.symm,?_⟩,?_⟩
    · intro r hr
      obtain rfl:=List.mem_singleton.mp (Taint.mem_ofRegs.mp hr)
      exact h.1.1.scr.x3.trans h.2.1.scr.x3.symm
    · intro n hn;obtain rfl:=List.mem_singleton.mp hn
      exact h.1.2.2.trans h.2.2.2.symm
  apply seq_same (RelCT.taint (A:=taintS [baseSym]) (Taint.ofRegs [.x3]) ha (by taint_decide))
    (fun _ h => pin_ctx (fun _ h => init_ctx h) h)
  apply (trim_ct base tbl sp S K 464 (by decide) (by decide)).seq
  apply RelCT.exists_
  intro i
  by_cases hi:i<464
  · have hw:∀ s,Pinned sp tbl (TimingCtx base tbl S K i) s →
        WP isa (.block [.addImm .x .x19 .x19 1]) s (Pinned sp tbl (TimingCtx base tbl S K (i+1))):=by
      intro s h
      apply pin_ctx (fun s hc => ?_) h
      refine WP.mono (incCounter_ok hc.counter) fun t ⟨t19,tk,tm⟩ => hc.regsOnly tk tm (by decide) t19
    apply (seq_same (RelCT.taint (A:=taintS [baseSym]) (Taint.ofRegs [.x3,.x19])
      (fun _ _ h => timingCtx_agree h) (by taint_decide)) hw
      (jointLoop_ct hA base tbl sp S K (i+1) (by omega_using []) (by omega_using [hi]))).mono
      (fun _ _ h => h.2) (fun _ _ h => h)
  · exact RelCT.of_false (fun _ _ h => hi h.1)

end VG.Proof.Ed448.AArch64.Sparse
