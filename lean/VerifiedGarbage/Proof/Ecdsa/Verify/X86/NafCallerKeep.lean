module

public import VerifiedGarbage.Impl.Ecdsa.P256.X86Comb
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombFrontCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombTailCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafAddShared
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafSetupTiming
public import VerifiedGarbage.Proof.Ecdsa.X86.CombTaint
public import VerifiedGarbage.Proof.Ecdsa.X86.Fixed
public import VerifiedGarbage.Proof.Weierstrass.WinLay
public import VerifiedGarbage.Proof.Weierstrass.X86.CallOps
public import VerifiedGarbage.Proof.Weierstrass.X86.Ladder
public import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P256
public import VerifiedGarbage.Proof.Weierstrass.X86.NafFinish
public import VerifiedGarbage.Proof.Weierstrass.X86.NafTable
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombPointTail
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafDigitChecks
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafMulSetup
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafPrepChecks
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafWindowChecks
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.Points
import VerifiedGarbage.Proof.Ecdsa.Verify.X86.WindowPoints
import VerifiedGarbage.Proof.Ecdsa.X86.CombLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.TComb
meta import VerifiedGarbage.Impl.Ecdsa.P256.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombCT
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombFrontCT
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombPointTail
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.CombTailCT
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafDigitChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafPrepChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.NafWindowChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.Points
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86.WindowPoints
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombLit
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombTaint
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.CallWith
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.CallOps
meta import VerifiedGarbage.Proof.Weierstrass.X86.MontLit.P256
meta import VerifiedGarbage.Proof.Weierstrass.X86.TComb

/-! ## Ecdsa.Verify.X86.NafMulReady -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86
open VG VG.X86 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86
open VG.Impl.Ecdsa.X86 VG.Impl.Ecdsa.Verify.X86
open VG.Impl.Ecdh.X86 (PX PY)
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass
open VG.Proof.Ecdsa.X86 Spec.Weierstrass

structure NafMulInput (c : Cfg) (base : Addr) (P : Point c.C) (k : Nat) (x y : Fe c.C) (s : State) : Prop where
  scr : Scr s base size c.dep
  fixed : ∃ g,Fixed c base g s.mem
  px_lt : sv c base s PX<c.C.p
  py_lt : sv c base s PY<c.C.p
  point : Rep c.C (tmv c.C c.n base s (c.sl PX))
    (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P
  px : tmv c.C c.n base s (c.sl PX)=x
  py : tmv c.C c.n base s (c.sl PY)=y
  scalar : sv c base s V=k

structure NafMulReady (base : Addr) (P : Point p256Comb.C) (k : Nat) (x y : Fe p256Comb.C) (s : State) : Prop where
  fixed : ∃ g,Fixed p256Comb base g s.mem
  field : Inv nafK.M base size p256Comb.C.p (·∈nafSlots nafK) (winRo nafK) (tmv p256Comb.C p256Comb.n base s) s
  input : NafInput nafK p256Comb.C base P k s
  px : tmv p256Comb.C p256Comb.n base s (p256Comb.sl PX)=x
  py : tmv p256Comb.C p256Comb.n base s (p256Comb.sl PY)=y
  b : sv p256Comb base s EM=p256Comb.mont p256Comb.C.b
  count : s.gpr .esi=257

theorem nafMulReady_ok (hc : CfgOk p256Comb) (hC : Law p256Comb.C)
    {base : Addr} {P : Point p256Comb.C} {k : Nat} {x y : Fe p256Comb.C} {s : State}
    (h : NafMulInput p256Comb base P k x y s) :
    WP isa (.seq nafSetB (Naf.prep 3580 (p256Comb.sl V) 3520)) s fun t =>
      Keeps powClob s t ∧ NafMulReady base P k x y t := by
  obtain ⟨g,hg⟩ := h.fixed
  refine WP.mono (windowMulQ_setup_ok hc rfl hC h.scr hg h.px_lt h.py_lt h.point)
    fun t ⟨kt,_,ft,it,pt,px,py,bt,ct⟩ => ?_
  rw [h.scalar] at pt
  refine ⟨kt,⟨g,ft⟩,it,pt,?_,?_,bt,ct⟩
  · change toM _ _ (sv p256Comb base t PX)=x
    rw [px]; exact h.px
  · change toM _ _ (sv p256Comb base t PY)=y
    rw [py]; exact h.py

theorem nafMulReady_pair {base : Addr} {P : Point p256Comb.C} {k : Nat} {x y : Fe p256Comb.C}
    {s t : State} (hs : NafMulReady base P k x y s) (ht : NafMulReady base P k x y t)
    (hp : NafPublic s t) :
    FieldPair nafK.M base size p256Comb.C.p (·∈nafSlots nafK) (winRo nafK)
      (tmv p256Comb.C p256Comb.n base s) 257 s t := by
  obtain ⟨_,fs⟩ := hs.fixed
  obtain ⟨_,ft⟩ := ht.fixed
  refine ⟨hs.field,⟨ht.field.scr,ht.field.mod,ht.field.sl,ht.field.lt,?_⟩,hp,hs.count,ht.count⟩
  intro a ha
  change a∈[p256Comb.sl AP,p256Comb.sl EM,p256Comb.sl ZERO,p256Comb.sl PX,p256Comb.sl PY,p256Comb.sl ONEP] at ha
  change tmv p256Comb.C p256Comb.n base t a=tmv p256Comb.C p256Comb.n base s a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · change toM _ _ (sv p256Comb base t AP)=toM _ _ (sv p256Comb base s AP)
    exact congrArg (fun z => toM p256Comb.C.p (2^(64*p256Comb.n)) z) (ft.ap.trans fs.ap.symm)
  · change toM _ _ (sv p256Comb base t EM)=toM _ _ (sv p256Comb base s EM)
    rw [ht.b,hs.b]
  · change toM _ _ (sv p256Comb base t ZERO)=toM _ _ (sv p256Comb base s ZERO)
    exact congrArg (fun z => toM p256Comb.C.p (2^(64*p256Comb.n)) z) (ft.zero.trans fs.zero.symm)
  · exact ht.px.trans hs.px.symm
  · exact ht.py.trans hs.py.symm
  · change toM _ _ (sv p256Comb base t ONEP)=toM _ _ (sv p256Comb base s ONEP)
    exact congrArg (fun z => toM p256Comb.C.p (2^(64*p256Comb.n)) z) (ft.onep.trans fs.onep.symm)

end VG.Proof.Ecdsa.Verify.X86

end

/-! ### `Ecdsa.Verify.X86.NafCallerInput`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Impl.Ecdsa.Verify.X86
open VG.Impl.Ecdh.X86 (PX PY)
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Ecdsa.X86 VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass
open Spec.Weierstrass

abbrev vPeer (c : Cfg) (s₀ : State) : Point c.C :=
  Ecdh.X86.peerPt c (s₀.mem (ptr s₀ 0)=4) (keyX c s₀) (keyY c s₀)
abbrev vScalar (c : Cfg) (s₀ : State) : Nat :=
  (Fin.ofNat c.C.n (sigR c s₀)*Fin.ofNat c.C.n (sigS c s₀)^(c.C.n-2)).val
abbrev vPeerX (c : Cfg) (s₀ : State) : Fe c.C :=
  if KeyOk c s₀ then Fin.ofNat c.C.p (keyX c s₀) else Fin.ofNat c.C.p c.C.gx
abbrev vPeerY (c : Cfg) (s₀ : State) : Fe c.C :=
  if KeyOk c s₀ then Fin.ofNat c.C.p (keyY c s₀) else Fin.ofNat c.C.p c.C.gy

abbrev VPointInput (s₀ : State) (base : Addr) (s : State) : Prop :=
  Keep p256Comb s₀ base s ∧ VPublicValues p256Comb s₀ base s

theorem vValues_naf {c : Cfg} (hc : CfgOk c) (hC : Law c.C)
    {s₀ r₀ s : State} {base : Addr} (hs : Keep c r₀ base s)
    (hv : VPublicValues c s₀ base s) :
    NafMulInput c base (vPeer c s₀) (vScalar c s₀) (vPeerX c s₀) (vPeerY c s₀) s :=
  ⟨hs.scr,⟨r₀.gpr,hs.fixed⟩,hv.px_lt,hv.py_lt,hv.point hc hC hs.fixed,hv.px,hv.py,hv.scalar⟩

theorem vPointInput_naf (hc : CfgOk p256Comb) (hC : Law p256Comb.C)
    {s₀ s : State} {base : Addr} (h : VPointInput s₀ base s) :
    NafMulInput p256Comb base (vPeer p256Comb s₀) (vScalar p256Comb s₀) (vPeerX p256Comb s₀) (vPeerY p256Comb s₀) s :=
  vValues_naf hc hC h.1 h.2

theorem vKeepNafWf {s₀ s : State} {extra : List Region} (hp : VPre p256Comb s₀ extra)
    (h : Keep p256Comb s₀ (ptr s₀ 3) s) : VG.X86.Taint.Wf nafτ s := by
  have hw := vKeepCombWf hp h
  exact ⟨hw.lens,hw.bases,hw.wbases,(fun he => (Nat.not_lt_zero _ he).elim),
    hw.argBases,hw.stk,hw.frames,hw.room⟩

theorem vKeepNafPublic {s₀ t₀ s t : State} {extra₁ extra₂ : List Region}
    (hp : VPre p256Comb s₀ extra₁) (hq : VPre p256Comb t₀ extra₂)
    (ks : Keep p256Comb s₀ (ptr s₀ 3) s) (kt : Keep p256Comb t₀ (ptr t₀ 3) t)
    (he : s₀.gpr .esp=t₀.gpr .esp) (ha : ∀ j<4,arg s₀ j=arg t₀ j) : NafPublic s t := by
  refine ⟨vKeepNafWf hp ks,vKeepNafWf hq kt,?_,ks.esp.trans (he.trans kt.esp.symm),?_⟩
  · apply widen32_inj
    exact ks.scr.edi.trans ((congrArg (BitVec.setWidth 64) (ha 3 (by decide))).trans kt.scr.edi.symm)
  · rw [ks.wr,kt.wr,hp.wr,hq.wr]
    simp only [ptr,ha 3 (by decide)]

end VG.Proof.Ecdsa.Verify.X86

end

end

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86
open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Impl.Ecdsa.Verify.X86
open VG.Impl.Ecdh.X86 (PX PY)
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Ecdsa.X86 VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass
open Spec.Weierstrass

def vNafCode : Prog isa := Cfg.windowMulQ p256Comb
materialize_code vNafCode

theorem vSave_sp : SpOk vSaveCode p256Comb.stk := ⟨NoSp.of_all (by lit_decide),by lit_decide⟩
theorem vNaf_sp : SpOk vNafCode p256Comb.stk := ⟨NoSp.of_all (by lit_decide),by lit_decide⟩

theorem vSave_input (hc : CfgOk p256Comb) {s₀ s : State} {base : Addr}
    (h : VPointInput s₀ base s) : WP isa vSaveCode s (VPointInput s₀ base) := by
  refine h.1.withSp vSave_sp (WP.mono (save_ok hc h.1.scr) (fun t ⟨st,kt,ut,_⟩ ft => ?_))
  refine ⟨⟨st,(kt.gpr _ (by decide)).trans h.1.esp,kt.rd.trans h.1.rd,kt.wr.trans h.1.wr,
    h.1.fixed.unch hc.n10 h.1.scr.nowrap (fixedOk_slW (by decide)) ut,ft,h.1.sp_lo⟩,?_⟩
  apply h.2.transfer
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;>
    exact sv_unch ut hc.n10 h.1.scr.nowrap (by decide) (apart_slW (by decide))

theorem vNaf_keep (hc : CfgOk p256Comb) (hC : Law p256Comb.C) (ha : AM3 p256Comb.C)
    {s₀ s : State} {base : Addr} (h : VPointInput s₀ base s) :
    WP isa vNafCode s (Keep p256Comb s₀ base) := by
  have hi := vPointInput_naf hc hC h
  refine h.1.withSp vNaf_sp (WP.mono (windowMulQ_ok hc rfl hC ha h.1.scr h.1.fixed
    (Ecdh.X86.peerPt_onCurve hc _ _ _) hi.px_lt hi.py_lt hi.point) (fun t ⟨kt,ut,_⟩ ft => ?_))
  exact ⟨h.1.scr.of_keeps kt (by decide),(kt.gpr _ (by decide)).trans h.1.esp,
    kt.rd.trans h.1.rd,kt.wr.trans h.1.wr,
    h.1.fixed.unch hc.n10 h.1.scr.nowrap (windowW_fixed rfl) ut,ft,h.1.sp_lo⟩

end VG.Proof.Ecdsa.Verify.X86
