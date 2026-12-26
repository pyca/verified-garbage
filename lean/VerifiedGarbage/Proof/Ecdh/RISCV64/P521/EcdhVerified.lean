module

public import VerifiedGarbage.Proof.Ecdh.RISCV64.Narrows
public import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.Exchange
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.RISCV64.Scrub
public import VerifiedGarbage.Impl.Ecdh.P521.RISCV64
import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.EcdhLit
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInvCT
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.Exchange
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Spec.EcKey.P521
meta import VerifiedGarbage.Spec.Ecdh.Generic
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.EcdhLit
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P521.MulVerified
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P521.MulVerified
import VerifiedGarbage.Proof.Weierstrass.RISCV64.P521Field.Verified
public import VerifiedGarbage.Spec.Ecdh.P521
public import VerifiedGarbage.Proof.Ecdh.Widen
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
meta import VerifiedGarbage.Proof.Weierstrass.RISCV64.P521Field.Verified
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
meta import VerifiedGarbage.Proof.EcKey.RISCV64.Scrub
meta import VerifiedGarbage.Impl.Ecdh.P521.RISCV64
meta import VerifiedGarbage.Spec.Ecdh.P521
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInvCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.RelCT

/-!
# ECDH over P-521 on RISC-V: `Verified`

`ecdh_rv` with the function's constant time (`ecdh_rel`), by taint tracking (only the
pointers, in `a0`–`a3`, public: every address is a pointer plus a constant,
and the only branches are the callees' loops, on their counters).
-/

@[expose] public section

-- `p`, below `2^521`, is evaluated.
set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdh.RISCV64.P521

open VG VG.RISCV64 VG.Impl.Ecdh.RISCV64 VG.Proof.Ecdsa.RISCV64.P521 VG.Proof.Ecdh.RISCV64.DivInvCT

/-- On entry: the precondition, with the pointers. -/
def E0 (d : Addr × Addr × Addr × Addr) (s : State) : Prop :=
  ecdhRV.pre s ∧ s.gpr .a0 = d.1 ∧ s.gpr .a1 = d.2.1 ∧ s.gpr .a2 = d.2.2.1 ∧ s.gpr .a3 = d.2.2.2

/-- Two runs with the same pointers: the setup, by the taint analysis from the pointers, leaves the
output in `s2` and the working space in `s3` and `s0` (`ExchangeAll.lean`'s `setup_ok`); each piece
after it keeps them, the inversion by its correctness (`TKit.invP_div`); the end by the taint analysis
from them. -/
theorem ecdh_rel (hD : DivInv.DivOk W.p) : RelCT isa (Two E0) ecdhP521 fun _ _ => True := by
  unfold ecdhP521 Cfg.ecdhFn Cfg.tail
  refine RelCT.assoc (RelCT.seq (R := Two fun (d : Addr × Addr × Addr × Addr) => AtW d.1 d.2.2.2) ?_ ?_)
  · -- The setup.
    refine two_runs (two_taint (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3])
      (fun d s₁ s₂ ⟨_, h0, h1, h2, h3⟩ ⟨_, g0, g1, g2, g3⟩ hsp => ⟨hsp, fun r hr => ?_⟩)
      (by taint_decide_sum [])) fun d s t s' ⟨hp, h0, _, _, h3⟩ he => ?_
    · simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [h0, g0]
      · rw [h1, g1]
      · rw [h2, g2]
      · rw [h3, g3]
    · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hp
      obtain S := runs_of_wp (kit.setup_ok ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩) he
      exact ⟨h3 ▸ S.ws, S.s2.trans h0, S.s3.trans h3⟩
  -- The check, the point to `R`, and `d`'s range.
  refine RelCT.seq (step (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P521.mulSum, VG.Proof.Weierstrass.RISCV64.P521Field.mulASum,
    VG.Proof.Weierstrass.RISCV64.P521Field.addASum, VG.Proof.Weierstrass.RISCV64.P521Field.subASum])
    fun _ _ _ _ _ h he => runs_wsCall (by lit_decide) h he) ?_
  refine RelCT.seq (step (by taint_decide_sum []) fun _ _ _ _ _ h he => runs_noWrite (by lit_decide) h he) ?_
  refine RelCT.assoc' (RelCT.seq (step (by taint_decide_sum [])
    fun _ _ _ _ _ h he => runs_kc (fun _ _ hw => WP.mono (TKit.range_ok Impl.Ecdsa.RISCV64.p521 (by decide) hw) fun _ h => h.1.kc)
      h he) ?_)
  -- `[d]P`.
  refine RelCT.assoc' (RelCT.seq (step (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P521.mulSum, VG.Proof.Weierstrass.RISCV64.P521Field.mulASum,
    VG.Proof.Weierstrass.RISCV64.P521Field.addASum, VG.Proof.Weierstrass.RISCV64.P521Field.subASum])
    fun _ _ _ _ _ h he => runs_wsCall (by lit_decide) h he) ?_)
  -- `Z^(p-2)`.
  refine RelCT.assoc' (RelCT.seq (step (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P521.mulSum, VG.Proof.Weierstrass.RISCV64.P521Field.mulASum,
    VG.Proof.Weierstrass.RISCV64.P521Field.addASum, VG.Proof.Weierstrass.RISCV64.P521Field.subASum])
    fun _ _ _ _ _ h he => runs_kc (fun s base hw => WP.mono (VG.Proof.Ecdh.RISCV64.P521.tkit.invP_div rfl hD hw) fun _ h => h.1) h he) ?_)
  -- `x`, and the end.
  exact last (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P521.mulSum, VG.Proof.Weierstrass.RISCV64.P521Field.mulASum,
    VG.Proof.Weierstrass.RISCV64.P521Field.addASum, VG.Proof.Weierstrass.RISCV64.P521Field.subASum])

theorem ecdh_ct (hD : DivInv.DivOk W.p) : ConstantTime isa ecdhRV.pre ecdhRV.pub ecdhP521 :=
  constantTime_of_two (fun s₁ _ h₁ h₂ ⟨hsp, e0, e1, e2, e3⟩ =>
    ⟨(s₁.gpr .a0, s₁.gpr .a1, s₁.gpr .a2, s₁.gpr .a3), ⟨h₁, rfl, rfl, rfl, rfl⟩, ⟨h₂, e0.symm, e1.symm, e2.symm,
      e3.symm⟩, hsp⟩) (ecdh_rel hD)

/-- A state satisfying the precondition. -/
def ecdhSat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x3000 | .a3 => 0x8000 | _ => 0
  sp := 0x20000
  mem _ := 0
  rd := [⟨0x2000, 66⟩, ⟨0x3000, 133⟩]
  wr := [⟨0x1000, 66⟩, ⟨0x8000, 8192⟩]

theorem ecdh_verified8 (hL : VG.Proof.Weierstrass.Law W) (hD : DivInv.DivOk W.p) :
    Verified RISCV64.target ecdhP521 (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst RISCV64.abi) :=
  Verified.of_correct (ecdh_rv hL hD) (ecdh_ct hD)
    { pre := by
        sig_implies_pre [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, ecdhRV, ex, RISCV64.abi,
          RISCV64.argRegs]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, ecdhRV, ex, RISCV64.abi,
          RISCV64.argRegs]
        show match ex s.mem (s.gpr .a1) (s.gpr .a2) with
          | some z => BitVec.setWidth 32 (s'.gpr .a0) = 1 ∧ Spec.Ecdsa.bytesAt s'.mem (s.gpr .a0) 66 = z
          | none => BitVec.setWidth 32 (s'.gpr .a0) = 0 ∧
            Spec.Ecdsa.bytesAt s'.mem (s.gpr .a0) 66 = List.replicate 66 0
        have h' : match ex s.mem (s.gpr .a1) (s.gpr .a2) with
            | some z => s'.gpr .a0 = 1 ∧ Spec.Ecdsa.bytesAt s'.mem (s.gpr .a0) 66 = z
            | none => s'.gpr .a0 = 0 ∧ Spec.Ecdsa.bytesAt s'.mem (s.gpr .a0) 66 = List.replicate 66 0 := h
        revert h'
        generalize ex s.mem (s.gpr .a1) (s.gpr .a2) = q
        rcases q with _ | z <;> exact fun h => ⟨by rw [h.1]; rfl, h.2⟩
      pub := by
        sig_implies_pub [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, ecdhRV, ex, RISCV64.abi,
          RISCV64.argRegs]
      sat := by
        sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.EcKey.scratchWords, ecdhRV, ex, RISCV64.abi,
          RISCV64.argRegs] [ecdhSat] using ecdhSat }

/-! ## With `vg_ecdh_p521`'s working space -/

/-- A state satisfying the precondition with `vg_ecdh_p521`'s working space. -/
def ecdhSatW : State := { ecdhSat with wr := [⟨0x1000, 66⟩, ⟨0x8000, 16384⟩] }

theorem satW : ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst RISCV64.abi 0
    Spec.Ecdh.P521.scratchWords).pre s := by
  sig_implies_sat [Spec.EcKey.P521.inst, Spec.Ecdh.Instance.exchangeContract,
    Spec.Ecdh.Instance.exchangeSig, Spec.P521.curve, Spec.Ecdh.P521.scratchWords, RISCV64.abi,
    RISCV64.argRegs, ecdhSatW, ecdhSat] [ecdhSatW, ecdhSat] using ecdhSatW

theorem ecdh_verified (hL : VG.Proof.Weierstrass.Law W) (hD : DivInv.DivOk W.p) :
    Verified RISCV64.target ecdhP521 (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst RISCV64.abi 0
      Spec.Ecdh.P521.scratchWords) :=
  Verified.widen (ecdh_verified8 hL hD) (fun s => Proof.Ecdh.narrowWr Spec.EcKey.scratchWords s.wr)
    (fun _ hs => (Proof.Ecdh.pre_narrow narrows (by decide) hs).2)
    (fun _ hs => (Proof.Ecdh.pre_narrow narrows (by decide) hs).1)
    (fun _ _ _ h => Proof.Ecdh.post_narrow narrows h)
    (fun _ _ _ _ h => Proof.Ecdh.pub_narrow narrows h) satW

/-- `vg_ecdh_p521` as emitted, cleanup included (`Impl.Ecdh.RISCV64.Fn.exchangeP521`),
meets its contract in constant time and returns without secret residue. -/
theorem exchange_scrubbed (hL : VG.Proof.Weierstrass.Law W) (hD : DivInv.DivOk W.p) :
    VerifiedScrubbed RISCV64.target Impl.Ecdh.RISCV64.Fn.exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst RISCV64.abi 16 Spec.Ecdh.P521.scratchWords) 32 :=
  RISCV64.Scrub.framedScrubbedAll (api := Spec.Ecdh.P521.exchangeApi) (W := 0)
    { code := ecdhP521, verified := ecdh_verified hL hD }
    (EcKey.RISCV64.Scrub.exchangeOut _ _ [] Spec.Ecdh.P521.scratchWords) (by dsimp only; lit_decide)
    (hsat := by frame_sat)

end VG.Proof.Ecdh.RISCV64.P521
