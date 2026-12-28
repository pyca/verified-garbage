module

public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointLayout
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedSource
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Main
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointPrep
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedBridge
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedTable
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Framework.AArch64.Syms

@[expose] public section
namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64 Spec.Weierstrass

def pointRanges : List (Nat×Nat) := prepRanges ++ winW P521Joint.K ++ PubNaf.cacheW P521Joint.K

theorem point_bounds : ∀w∈pointRanges,w.1+w.2≤8192 := by decide

theorem point_fixed : FixedOk p521 pointRanges := by unfold FixedOk; decide

open VG.Impl.Ecdh.AArch64 (PX PY)

theorem points_ok (hc : CfgOk p521) (hC : Law p521.C) (hO : PrimeOrder p521.C) (hn : 17≤p521.C.n)
 {s : State} {base T : Addr} {g : Reg→BitVec 64} (hs : Scr s base (size p521)) (F : Fixed p521 base g s.mem)
 (px : sv p521 base s PX<p521.C.p) (py : sv p521 base s PY<p521.C.p)
 (source : FixedGenerator p521.C base 8192 (G p521.C) T s)
 (ub : sv p521 base s U<2^521) (vb : sv p521 base s V<2^521)
 {P : Point p521.C} (hP : onCurve p521.C P=true)
 (hr : Rep p521.C (tmv p521.C p521.n base s (p521.sl PX)) (tmv p521.C p521.n base s (p521.sl PY))
  (tmv p521.C p521.n base s (p521.sl ONEP)) P) :
 WP isa P521Joint.points s fun t=>Scr t base (size p521) ∧ Unch base pointRanges s.mem t.mem ∧
  sv p521 base t RX<p521.C.p ∧ sv p521 base t RZ<p521.C.p ∧
  Rep p521.C (tmv p521.C p521.n base t (p521.sl RX)) (tmv p521.C p521.n base t (p521.sl RY))
   (tmv p521.C p521.n base t (p521.sl RZ))
   (add (mul (sv p521 base s U) (G p521.C)) (mul (sv p521 base s V) P)) := by
 have hp := unitMod_pow_two hc.p_odd (64*P521Joint.K.M.n)
 have hone : P521Joint.K.one<p521.C.p := Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])
 have one : toM p521.C.p (2^(64*P521Joint.K.M.n)) (p521.mont 1)=1 := by
  rw [show P521Joint.K.M.n=p521.n from rfl,toM_cmont hc.toBaseCfgOk]; rfl
 have pn : p521.C.p<2^(64*P521Joint.K.M.n) := by
  simpa only [show P521Joint.K.M.n=p521.n from rfl] using hc.p_lt
 rw [P521Joint.points]
 apply WP.assoc
 refine WP.seq (WP.mono_syms (prepare_ok hc hC hs F px py hr)
   fun a ⟨sa,ma,fa,_,_,ua,ra,wa,_,za,ga⟩ sy=>?_)
 have srca := source.unch ua (by decide) ra wa sy
 have az : tmv p521.C P521Joint.K.M.n base a P521Joint.K.P.z=1 := by
  simpa only [P521Joint.K,VG.Impl.Ecdsa.Verify.AArch64.Cfg.packedNafQ,Cfg.winCfg,Cfg.MP',Cfg.pt] using za
 refine WP.mono (window_source_ok (packedNafLay hc rfl) hp hC hc.am3 pn hone one hO hn hP hc.onG
  sa ma fa az vb
  ub srca ga)
  fun t ⟨st,kt,ut,_,lt,rep⟩=>?_
 have un : Unch base pointRanges s.mem t.mem := by
  simpa only [pointRanges,List.append_assoc] using ua.trans ut
 have ltr : ∀x∈[p521.sl RX,p521.sl RY,p521.sl RZ],wordsVal t.mem base x p521.n<p521.C.p := by
  simpa only [P521Joint.K,VG.Impl.Ecdsa.Verify.AArch64.Cfg.packedNafQ,Cfg.winCfg,Cfg.MP',Cfg.pt] using lt
 have rr : Rep p521.C (tmv p521.C p521.n base t (p521.sl RX)) (tmv p521.C p521.n base t (p521.sl RY))
  (tmv p521.C p521.n base t (p521.sl RZ))
  (add (mul (sv p521 base s U) (G p521.C)) (mul (sv p521 base s V) P)) := by
  simpa only [P521Joint.K,VG.Impl.Ecdsa.Verify.AArch64.Cfg.packedNafQ,Cfg.winCfg,Cfg.MP',Cfg.pt] using rep
 exact ⟨st,un,ltr _ (by simp),ltr _ (by simp),rr⟩
end VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
