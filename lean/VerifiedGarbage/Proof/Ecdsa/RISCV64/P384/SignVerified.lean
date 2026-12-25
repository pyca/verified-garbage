module

public import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.Sign
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Spec.Ecdsa.P384
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.SignLit
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Ecdsa.Contract
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.Sign
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Spec.Ecdsa.P384
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.SignLit
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.CombVerified
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.CombVerified
public import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInvCT
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.RISCV64.Syms
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInvCT
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.RISCV64.Syms

/-!
# ECDSA signatures over P-384 on RISC-V: constant time

`vg_ecdsa_p384_sign`'s constant time, by taint tracking (only the pointers,
in `a0`–`a4`, and the comb's table's address public: every address is a
pointer or the table's address plus a constant, and the only branches are
the callees' loops, on their counters), for its calls by
RFC 6979's signature (`Proof/Ecdsa/Rfc6979/RISCV64/P384.lean`).
-/

@[expose] public section

-- `p`, below `2^384`, is evaluated.
set_option exponentiation.threshold 512

namespace VG.Proof.Ecdsa.RISCV64.P384

open VG VG.RISCV64 VG.Impl.Ecdsa.RISCV64.Sign VG.Proof.Ecdh.RISCV64.DivInvCT VG.Proof.Weierstrass.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Ecdh.RISCV64

/-- On entry: the precondition, with the pointers and the comb's table. -/
def S0 (d : Addr × Addr × Addr × Addr × Addr × Addr) (s : State) : Prop :=
  signRVC.pre s ∧ s.gpr .a0 = d.1 ∧ s.gpr .a1 = d.2.1 ∧ s.gpr .a2 = d.2.2.1 ∧ s.gpr .a3 = d.2.2.2.1 ∧
    s.gpr .a4 = d.2.2.2.2.1 ∧ s.syms Impl.Ecdsa.RISCV64.Comb.p384Sym = d.2.2.2.2.2

/-- Two runs with the same pointers and table: the setup, by the taint analysis from them, leaves the
output in `s2` and the working space in `s3` and `s0` (`SignAll.Kit.setup_ok`); each piece after it
keeps them, the inversions by their correctness (`divP_ok`, `divN_ok`); the end by the taint analysis
from them. -/
theorem sign_rel (hDN : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.n) (hDP : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) :
    RelCT isa (Two S0) signP384 fun _ _ => True := by
  unfold signP384 Cfg.sign Cfg.signWith VG.Impl.Ecdh.RISCV64.Cfg.tail Cfg.back Cfg.scalars
  simp only [progs]
  refine RelCT.seq (R := Two fun (d : Addr × Addr × Addr × Addr × Addr × Addr) =>
    AtWS [Impl.Ecdsa.RISCV64.Comb.p384Sym] d.1 d.2.2.2.2.1 fun _ => d.2.2.2.2.2) ?_ ?_
  · -- The setup.
    refine two_runs (two_taint (A := taintSym [Impl.Ecdsa.RISCV64.Comb.p384Sym])
      (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4])
      (fun d s₁ s₂ ⟨_, h0, h1, h2, h3, h4, hy⟩ ⟨_, g0, g1, g2, g3, g4, gy⟩ hsp =>
        ⟨⟨hsp, fun r hr => ?_⟩, fun n hn => ?_⟩)
      (by taint_decide_sum [])) fun d s t s' ⟨hp, h0, _, _, _, h4, hy⟩ he => ?_
    · simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [h0, g0]
      · rw [h1, g1]
      · rw [h2, g2]
      · rw [h3, g3]
      · rw [h4, g4]
    · simp only [List.mem_singleton] at hn; subst hn; rw [hy, gy]
    · obtain ⟨hs₀, -⟩ := hp
      obtain ⟨hrd, hwr, hod, hdd, hed, hkd, hfo, hfd, hfe, hfk, hfs, hal⟩ := hs₀
      simp only [stripConsts_gpr, stripConsts_wr] at hrd hwr hod hdd hed hkd hfo hfd hfe hfk hfs hal
      obtain S := runs_of_wp (skit.setup_ok
        ⟨stripConsts_rd_mem (by rw [hrd]; exact .head _), stripConsts_rd_mem (by rw [hrd]; exact .tail _ (.head _)),
          stripConsts_rd_mem (by rw [hrd]; exact .tail _ (.tail _ (.head _))), hwr, hod, hdd, hed, hkd, hfo, hfd,
          hfe, hfk, hfs, hal⟩) he
      refine ⟨⟨h4 ▸ S.ws, S.s2.trans h0, S.s3.trans h4⟩, fun n hn => ?_⟩
      simp only [List.mem_singleton] at hn; subst hn; rw [Exec.syms he, hy]
  -- `k`'s range.
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [])
    fun _ _ _ _ _ h he => runs_kc (fun _ _ hw => WP.mono (TKit.range_ok Impl.Ecdsa.RISCV64.p384 (by decide) hw)
      fun _ h => h.1.kc) h he) ?_)
  -- `[k]G`.
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum])
    fun _ _ _ _ _ h he => runs_wsCall (by lit_decide) h he) ?_)
  -- `Z^(p-2)`.
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum])
    fun _ _ _ _ _ h he => runs_kc (fun s base hw => by
      rw [VG.Impl.Ecdh.RISCV64.Cfg.invP]; simp only [show Impl.Ecdsa.RISCV64.p384.divInv = true from rfl]
      exact WP.mono (VG.Proof.Ecdh.RISCV64.P384.divP_ok rfl hDP hw) fun _ h => h.1) h he) ?_)
  -- `x`, `r`, and `k R`.
  refine RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum])
    fun _ _ _ _ _ h he => runs_noWrite (by lit_decide) h he) ?_
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum])
    fun _ _ _ _ _ h he => runs_noWrite (by lit_decide) h he) ?_)
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum])
    fun _ _ _ _ _ h he => runs_noWrite (by lit_decide) h he) ?_)
  -- `(k R)^(n-2)`.
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum])
    fun _ _ _ _ _ h he => runs_kc (fun s base hw => by
      rw [Cfg.invN]; simp only [show Impl.Ecdsa.RISCV64.p384.divInv = true from rfl]
      exact WP.mono (divN_ok rfl hDN hw) fun _ h => h.1) h he) ?_)
  -- `s`, and the end.
  exact lastS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum])

theorem sign_ct (hDN : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.n) (hDP : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) :
    ConstantTime isa signRVC.pre signRVC.pub signP384 :=
  constantTime_of_two (fun s₁ _ h₁ h₂ ⟨⟨hsp, e0, e1, e2, e3, e4⟩, ey⟩ =>
    ⟨(s₁.gpr .a0, s₁.gpr .a1, s₁.gpr .a2, s₁.gpr .a3, s₁.gpr .a4, s₁.syms Impl.Ecdsa.RISCV64.Comb.p384Sym),
      ⟨h₁, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨h₂, e0.symm, e1.symm, e2.symm, e3.symm, e4.symm, ey.symm⟩, hsp⟩) (sign_rel hDN hDP)

end VG.Proof.Ecdsa.RISCV64.P384
