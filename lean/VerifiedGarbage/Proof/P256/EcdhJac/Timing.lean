module

public import VerifiedGarbage.Impl.P256.EcdhJac.Frontend
public import VerifiedGarbage.Proof.Ecdh.AArch64.Contract
public import VerifiedGarbage.Proof.Ecdh.AArch64.MulOk
public import VerifiedGarbage.Proof.Ecdh.AArch64.Prefix
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.P256.EcdhJac.Lit
import VerifiedGarbage.Proof.Ecdh.AArch64.Lit
import VerifiedGarbage.Proof.Ecdh.AArch64.Peer
import VerifiedGarbage.Proof.Ecdh.AArch64.Verified
import VerifiedGarbage.Proof.Ecdsa.AArch64.Verified
import VerifiedGarbage.Proof.Ed25519.AArch64.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.P256.EcdhJac.Setup
import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
meta import VerifiedGarbage.Proof.Ecdh.AArch64.Contract
meta import VerifiedGarbage.Proof.Ecdh.AArch64.Lit
meta import VerifiedGarbage.Proof.Ecdh.AArch64.MulOk
meta import VerifiedGarbage.Proof.Ecdh.AArch64.Prefix
meta import VerifiedGarbage.Proof.Ecdh.AArch64.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Verified
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.P256.EcdhJac.Lit
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb

/-! ## P256.EcdhJac.Prefix -/

@[expose] public section

namespace VG.Proof.P256.EcdhJac.Frontend
open VG.Proof.Ecdh.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open VG.Impl.Ecdh.AArch64 (QY R2P BP QXM QYM W0 W1 W2 W3 PX PY)
variable {c : Cfg}

theorem beforeMul_eq' (c : Cfg) : Impl.P256.EcdhJac.Frontend.before c =
    .seq (.block Impl.Ecdh.AArch64.Cfg.args)
      (.seq (.block (c.setupWith none))
      (.seq (.block (Impl.Ecdh.AArch64.Cfg.peer c)) (Impl.Ecdh.AArch64.Cfg.validate c))) := rfl

theorem beforeMul_ok (hc : CfgOk c) (hC : Law c.C) {s₀ : State} (hp : EPre c s₀) :
    WP isa (Impl.P256.EcdhJac.Frontend.before c) s₀ fun s =>
      MulInput c s ∧ s.gpr .x0 = s₀.gpr .x3 ∧ s.gpr .x20 = s₀.gpr .x0 := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hsz : size = 8192 := rfl
  have hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  rw [beforeMul_eq']
  refine WP.seq (WP.mono (args_ok s₀) fun s₁ ⟨x4₁, x6₁, x3₁, x2₁, k₁⟩ => ?_)
  have x1₁ : s₁.gpr .x1 = s₀.gpr .x1 := k₁.gpr _ (by decide)
  have x0₁ : s₁.gpr .x0 = s₀.gpr .x0 := k₁.gpr _ (by decide)
  have hrd₁ : s₁.rd ++ s₁.wr = s₀.rd ++ s₀.wr := by rw [k₁.rd, k₁.wr]
  have hl8 := hc.len8
  have hhi := hc.len_hi
  have hsp : SetupPre c s₁ := by
    refine ⟨by rw [k₁.wr, hp.wr, x4₁]; simp, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_, ?_, ?_,
      by rw [x4₁]; exact hp.sc_fit⟩
    · rw [x3₁, hrd₁, hp.rd]
      exact ⟨_, by simp, Offset.contains_base _ he (by omega_using [h7, hhi, he])⟩
    · rw [x1₁, hrd₁, hp.rd]
      exact ⟨_, by simp, Offset.contains_base _ he (by omega_using [h7, hhi, he])⟩
    · rw [x2₁, hrd₁, hp.rd, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact ⟨⟨s₀.gpr .x2, 1 + 2 * c.C.len⟩, by simp, Offset.contains_base _ (by omega_using [he]) (by omega_using [h7, hhi, he])⟩
    · rw [x1₁, x4₁]; exact hp.d_sc
    · rw [x2₁, x4₁]; exact hp.peer_sc.sub_left (Offset.sub_base _ (by omega_using []))
    · rw [x3₁, x4₁]; exact hp.d_sc
  refine WP.seq (WP.mono (Setup.setup_only_ok hc hsp) fun s₂ S₂ => ?_)
  rw [x4₁] at S₂
  have hn := S₂.scr.nowrap
  have hq₂ : s₂.gpr .x6 = s₀.gpr .x2 := by rw [S₂.gpr _ (by decide), x6₁]
  have hrw₂ : s₂.rd ++ s₂.wr = s₀.rd ++ s₀.wr := by rw [S₂.rd, S₂.wr, hrd₁]
  -- The peer's key.
  refine WP.seq (WP.mono (peer_ok hc S₂.scr hq₂ (by rw [hrw₂, hp.rd]; simp) hp.peer_sc)
    fun s₃ ⟨hs₃, k₃, U₃, r2₃, bp₃, y₃, f₃⟩ => ?_)
  have F₃ := S₂.fixed.unch h7 hn ((fixedOk_slW (l := [R2P, BP, QY]) (by decide)).append fixedOk_flag) U₃
  have e₃ : ∀ {i}, i < 45 → i ∉ [R2P, BP, QY] → i ≠ FLAG →
      sv c (s₀.gpr .x3) s₃ i = sv c (s₀.gpr .x3) s₂ i := fun hi hl hf =>
    sv_unch U₃ h7 hn hi (apart_append (apart_slW hl) (apart_flag h0 hf))
  have x₃ : sv c (s₀.gpr .x3) s₃ E = sv c (s₀.gpr .x3) s₂ E := e₃ (by decide) (by decide) (by decide)
  -- The peer's key has not changed.
  have W₂ : Outside (s₀.gpr .x3) 0 size s₀.mem s₂.mem := fun x hx =>
    (S₂.unch x fun w hw => by rw [List.mem_singleton.mp hw]; exact hx).trans (congrFun k₁.mem x)
  have hq0 : s₂.mem (s₀.gpr .x2) = s₀.mem (s₀.gpr .x2) := by
    have := keep_of_disjoint' W₂ hp.peer_sc (by omega_using [hsz]) (i := 0) (by omega_using []) (by omega_using [h7, hhi])
    rwa [BitVec.add_zero] at this
  -- What the code checks of the peer's key so far.
  have hf₃ : word s₃.mem (s₀.gpr .x3) (c.sl FLAG) = mask (s₀.mem (s₀.gpr .x2) = 4) := by
    rw [f₃, S₂.flag, BitVec.allOnes_and, hq0]
  refine WP.mono (validate_ok hc hs₃ F₃ r2₃ bp₃ hf₃)
    fun s₄ ⟨hs₄, g₄, rd₄, wr₄, U₄, f₄, px_lt, py_lt, px, py⟩ => ?_
  have F₄ := F₃.unch h7 hn ((fixedOk_slW (l := [QXM, QYM, TMP, W0, W1, W2, W3, PY]) (by decide)).append
    fixedOk_flag) U₄
  refine ⟨⟨_, _, peerPt c (s₀.mem (s₀.gpr .x2) = 4)
      (sv c (s₀.gpr .x3) s₃ E) (sv c (s₀.gpr .x3) s₃ QY),
      hs₄, F₄, peerPt_onCurve hc _ _ _, px_lt, py_lt, ?_⟩, hs₄.x0, ?_⟩
  · have h := peerPt_rep hC _ _ _ px py
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (sv c (s₀.gpr .x3) s₄ PX))
      (toM c.C.p (2 ^ (64 * c.n)) (sv c (s₀.gpr .x3) s₄ PY))
      (toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₄.mem (s₀.gpr .x3) (c.sl ONEP) c.n)) _
    rw [F₄.onep, toM_one hpR]
    exact h
  · rw [g₄ _ (x20_not_clob h7), k₃.gpr _ (by decide), S₂.x20, x0₁]

end VG.Proof.P256.EcdhJac.Frontend

end

@[expose] public section

namespace VG.Proof.P256.EcdhJac
open VG VG.AArch64 VG.Proof.Ecdh.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Impl.Ecdsa.AArch64

theorem keepsV : Impl.P256.EcdhJac.exchange.allInstrs AArch64.keepsV = true := by lit_decide

theorem middle_callsKeep : CallsKeep finish := by lit_decide

theorem middle_keepsUntouched : KeepsUntouched finish := by lit_decide

abbrev Public := AArch64.Taint.Agree (Taint.ofRegs [.x0,.x20])
abbrev Ready (s t : State) : Prop := MulInput p256 s ∧ MulInput p256 t ∧ Public s t

theorem before_ct : ConstantTime isa (fun _ => True)
    (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x1,.x2,.x3])) before :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0,.x1,.x2,.x3])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem multiply_ct : ConstantTime isa (fun _ => True) Public multiply :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0,.x20])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem finish_ct : ConstantTime isa (fun _ => True) Public finish :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0,.x20])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem before_relCT (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.AArch64.InvSounds) :
    RelCT isa (fun s t => ecdhAArch64.pre s ∧ ecdhAArch64.pre t ∧ ecdhAArch64.pub s t)
      before Ready := by
  intro s t ts tt s' t' ⟨ps,pt,h0,h1,h2,h3,hsp⟩ es et
  obtain ⟨_,_,es',hs,xs,os⟩ := Frontend.beforeMul_ok (p256_ok hI) hL (pre_of ps)
  obtain ⟨_,_,et',ht,xt,ot⟩ := Frontend.beforeMul_ok (p256_ok hI) hL (pre_of pt)
  obtain ⟨_,rfl⟩ := es.det es'
  obtain ⟨_,rfl⟩ := et.det et'
  have pub : AArch64.Taint.Agree (Taint.ofRegs [.x0,.x1,.x2,.x3]) s t := by
    refine ⟨hsp,?_⟩
    intro r hr
    simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  refine ⟨before_ct _ _ _ _ _ _ trivial trivial pub es et,hs,ht,
    (Exec.sp es).trans (hsp.trans (Exec.sp et).symm),?_⟩
  intro r hr
  simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact xs.trans (h3.trans xt.symm)
  · exact os.trans (h0.trans ot.symm)

/-- Recover the public output pointer after its round trip through private scratch. -/
theorem multiply_relCT (hm : MulWithInverseOk p256 mq p256.pPow) : RelCT isa Ready multiply Public := by
  intro s t ts tt s' t' ⟨⟨bs,gs,ps,hss,fs,hps,lxs,lys,reps⟩,
    ⟨bt,gt,pt,hst,ft,hpt,lxt,lyt,rept⟩,hp⟩ es et
  have ws := hm hss fs hps lxs lys reps (rest:=.block [])
    (R:=fun u => MulPost p256 bs gs ps (sv p256 bs s K) s u) (fun _ h => WP.block_nil h)
  have wt := hm hst ft hpt lxt lyt rept (rest:=.block [])
    (R:=fun u => MulPost p256 bt gt pt (sv p256 bt t K) t u) (fun _ h => WP.block_nil h)
  obtain ⟨_,_,xs,hs⟩ := WP.assoc' ws
  obtain ⟨_,_,xt,ht⟩ := WP.assoc' wt
  have esn : Exec isa (.seq multiply (.block [])) s (ts++[]) s' := .seq es (.block rfl)
  have etn : Exec isa (.seq multiply (.block [])) t (tt++[]) t' := .seq et (.block rfl)
  obtain ⟨_,rfl⟩ := esn.det xs
  obtain ⟨_,rfl⟩ := etn.det xt
  refine ⟨multiply_ct _ _ _ _ _ _ trivial trivial hp es et,
    (Exec.sp es).trans (hp.1.trans (Exec.sp et).symm),?_⟩
  intro r hr
  simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact hs.scr.x0.trans (hss.x0.symm.trans ((hp.2 _ (by simp [Taint.mem_ofRegs])).trans
      (hst.x0.trans ht.scr.x0.symm)))
  · exact hs.x20.trans ((hp.2 _ (by simp [Taint.mem_ofRegs])).trans ht.x20.symm)

private theorem regroup {s t : State} {tr}
    (h : Exec isa Impl.P256.EcdhJac.exchange s tr t) :
    Exec isa (.seq before (.seq multiply finish)) s tr t := by
  cases h with
  | seq a h => cases h with
    | seq b h => cases h with
      | seq c h => cases h with
        | seq d h => cases h with
          | seq p h => cases h with
            | seq w h => cases h with
              | seq i f =>
                simpa only [before, multiply, mq, finish, Impl.P256.EcdhJac.Frontend.before,
                  Impl.P256.EcdhJac.c, List.append_assoc] using
                  (Exec.seq (Exec.seq a (Exec.seq b (Exec.seq c d)))
                    (Exec.seq (Exec.seq (Exec.seq p w) i) f))

theorem constantTime (hL : Weierstrass.Law Spec.P256.curve)
    (hI : Weierstrass.AArch64.InvSounds) (hm : MulWithInverseOk p256 mq p256.pPow) :
    ConstantTime isa ecdhAArch64.pre ecdhAArch64.pub Impl.P256.EcdhJac.exchange := by
  have hf : RelCT isa Public finish (fun _ _ => True) := by
    intro s t ts tt s' t' hp es et
    exact ⟨finish_ct _ _ _ _ _ _ trivial trivial hp es et,trivial⟩
  have h := RelCT.constantTime ((before_relCT hL hI).seq ((multiply_relCT hm).seq hf))
  intro s t ts tt s' t' ps pt hp es et
  exact h _ _ _ _ _ _ ps pt hp (regroup es) (regroup et)

end VG.Proof.P256.EcdhJac
