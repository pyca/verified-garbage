module

public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdsa.Verify.RISCV64.Hash
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyHash
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Verify.RISCV64.Hash
meta import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyHash
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.CombVerified
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.VerifyLit
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.CombVerified
meta import VerifiedGarbage.Spec.Ecdsa.Verify.P384
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.VerifyLit
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
public import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInvCT
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.RISCV64.Syms
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInvCT
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.RISCV64.Syms
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.Sign
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.Sign
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.VerifyAll
public import VerifiedGarbage.Proof.Ecdh.RISCV64.P384.Exchange
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyComb
public import VerifiedGarbage.Proof.Framework.RISCV64.Consts
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.JointComb
public import VerifiedGarbage.Spec.Ecdsa.Verify
public import VerifiedGarbage.Proof.Ecdsa.Verify
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.RISCV64.Scrub
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyFn
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.VerifyAll
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.P384.Exchange
meta import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyComb
meta import VerifiedGarbage.Proof.Framework.RISCV64.Consts
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.JointComb
meta import VerifiedGarbage.Spec.Ecdsa.Verify
meta import VerifiedGarbage.Proof.Ecdsa.Verify
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
meta import VerifiedGarbage.Proof.EcKey.RISCV64.Scrub
meta import VerifiedGarbage.Impl.Ecdsa.RISCV64.VerifyFn

/-! ### `Ecdsa.RISCV64.P384.Verify`, which only this module used -/

section

/-!
# ECDSA verification over P-384 on RISC-V: correctness

`vg_ecdsa_p384_verify` meets its contract by register (`verifyRV`, with the comb's table (`verifyRVC`)),
given the group law (`verify_rv`). The proof is the one of every curve, `VerifyAll.Kit.verify_ok`
(`Proof/Ecdsa/RISCV64/VerifyAll.lean`), from what `vkit` says of this one, with `[u]G + [v]Q`
by the comb and windows (`JointComb.jointComb_ok`), with the comb's table, which the code before
it leaves alone.
-/

@[expose] public section

-- `p`, below `2^384`, is evaluated.

set_option exponentiation.threshold 512

namespace VG.Proof.Ecdsa.RISCV64.P384

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Impl.Ecdsa.RISCV64 VG.Impl.Ecdh.RISCV64 VG.Impl.Ecdh.RISCV64.Cfg
open VG.Impl.Ecdsa.RISCV64.Sign VG.Impl.Ecdsa.RISCV64.Verify
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64 VG.Proof.Ecdh.RISCV64.P384
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Curve Fe Point ofBytes toBytes)
open VG.Spec.Ecdsa (bytesAt hashToInt)

/-- Whether the signature at `sig` of `digest` verifies with the key at `pk`,
as the specification answers. -/
abbrev vf (m : Mem) (pk digest sig : Addr) : Bool :=
  Spec.Ecdsa.verify W (bytesAt m pk 97) (hashToInt W (bytesAt m digest 48)) (bytesAt m sig 96)

def verifyRV : Contract isa where
  pre s :=
    let pk : Region := ⟨s.gpr .a0, 97⟩
    let digest : Region := ⟨s.gpr .a1, 48⟩
    let sig : Region := ⟨s.gpr .a2, 96⟩
    let scratch : Region := ⟨s.gpr .a3, 8192⟩
    s.rd = [pk, digest, sig] ∧ s.wr = [scratch] ∧ pk.Disjoint scratch ∧ digest.Disjoint scratch ∧
      sig.Disjoint scratch ∧ (s.gpr .a0).toNat + 97 ≤ 2 ^ 64 ∧ (s.gpr .a1).toNat + 48 ≤ 2 ^ 64 ∧
      (s.gpr .a2).toNat + 96 ≤ 2 ^ 64 ∧ (s.gpr .a3).toNat + 8192 ≤ 2 ^ 64 ∧ (s.gpr .a3).toNat % 8 = 0
  post s s' := s'.gpr .a0 = if vf s.mem (s.gpr .a0) (s.gpr .a1) (s.gpr .a2) then 1 else 0
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧
    s₁.gpr .a2 = s₂.gpr .a2 ∧ s₁.gpr .a3 = s₂.gpr .a3

/-- `verifyRV` with the comb's table (`abi.withConsts`): `verifyRV` for the
state without it, and what the table adds. -/
def verifyRVC : Contract isa where
  pre s := verifyRV.pre (stripConsts Impl.Ecdsa.RISCV64.Comb.p384CombConsts s) ∧
    ConstsOk Impl.Ecdsa.RISCV64.Comb.p384CombConsts 0 s
  post := verifyRV.post
  pub s₁ s₂ := verifyRV.pub s₁ s₂ ∧ s₁.syms Impl.Ecdsa.RISCV64.Comb.p384Sym = s₂.syms Impl.Ecdsa.RISCV64.Comb.p384Sym

/-- What the proofs shared by every curve (`VerifyAll.lean`) need of this one: the signature's kit,
and that a number of the signature's bytes is below `2 n`. -/
def vkit : VerifyAll.Kit where
  toSKit := skit
  n2 := by decide

theorem verify_rv (hL : VG.Proof.Weierstrass.Law W) (hDN : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.n) (hDP : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) (s : State)
    (hs : verifyRVC.pre s) :
    ∃ t s', Exec isa VerifyComb.verifyP384 s t s' ∧ abiPreserved s s' ∧ verifyRVC.post s s' := by
  obtain ⟨hs₀, hk⟩ := hs
  obtain ⟨hrd, hwr, hpd, hdd, hsd, hfp, hfd, hfg, hfs, hal⟩ := hs₀
  simp only [stripConsts_gpr, stripConsts_wr] at hrd hwr hpd hdd hsd hfp hfd hfg hfs hal
  obtain ⟨t, s', he, h⟩ := vkit.verify_ok hL (s := s) (T := Comb.TabAt (s.gpr .a3))
    (JW := VG.Proof.Ecdsa.RISCV64.P384.JointComb.combW) ⟨by decide, by decide, by decide, by decide⟩
    ⟨stripConsts_rd_mem (by rw [hrd]; exact .head _), stripConsts_rd_mem (by rw [hrd]; exact .tail _ (.head _)),
      stripConsts_rd_mem (by rw [hrd]; exact .tail _ (.tail _ (.head _))), hwr, hpd, hdd, hsd, hfp, hfd, hfg, hfs, hal⟩
    (fun s₁ sy₁ rd₁ F₁ =>
      (Comb.tabAt_of_consts hk (by rw [hwr]; simp)).of_frame sy₁ rd₁ F₁ (Comb.tab_wr_of_consts hk))
    (fun hT hw h => JointComb.wp_tab (JointComb.wsCall_noFrames vkit.checkNF) hT hw h)
    (fun hT sy rd hW U => hT.of_unch sy rd hW U)
    (fun J hT => WP.mono (VG.Proof.Ecdsa.RISCV64.P384.JointComb.jointComb_ok hL
        ⟨J.ws, J.tc.ap, J.bp, J.tc.zero, J.tc.onep, J.gx, J.gy, J.qx, J.qy, J.q, J.on⟩ J.s3
        ⟨J.tc.mp, J.tc.mn, J.tc.zero, J.tc.one, J.tc.onep, J.tc.ap, J.tc.b3p, J.tc.expp⟩ hT J.wr J.u J.v)
      fun _ ⟨K₆, U₆, pR₆⟩ => ⟨K₆, U₆, pR₆.rep, pR₆.x, pR₆.y, pR₆.z⟩) (fun _ => hDN) (fun _ => hDP)
  exact ⟨t, s', he, h⟩

end VG.Proof.Ecdsa.RISCV64.P384

end

end

/-!
# ECDSA verification over P-384 on RISC-V: `Verified`

`verify_rv` with the function's constant time, by taint tracking (only the
pointers, in `a0`–`a3`, and the comb's table's address public, although the
contract lets every input affect timing), under `abi.withConsts` of the
comb's table (`verifyRVC_implies`, from `verifyRV_implies` without it, as for
signatures).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.RISCV64.P384

open VG VG.RISCV64 VG.Impl.Ecdsa.RISCV64.Verify VG.Proof.Ecdh.RISCV64.DivInvCT VG.Proof.Weierstrass.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64 VG.Proof.Ecdh.RISCV64

/-- On entry: the precondition, with the pointers and the comb's table. -/
def V0 (d : Addr × Addr × Addr × Addr × Addr) (s : State) : Prop :=
  verifyRVC.pre s ∧ s.gpr .a0 = d.1 ∧ s.gpr .a1 = d.2.1 ∧ s.gpr .a2 = d.2.2.1 ∧ s.gpr .a3 = d.2.2.2.1 ∧
    s.syms Impl.Ecdsa.RISCV64.Comb.p384Sym = d.2.2.2.2

/-- Two runs with the same pointers and table: the setup, by the taint analysis from them, leaves the
key's pointer in `s2` and the working space in `s3` and `s0` (`VerifyAll.Kit.vsetup_ok`); each piece
after it keeps them, the inversions by their correctness (`divN_ok`, `divP_ok`); the end by the taint
analysis from them. -/
theorem verify_rel (hDN : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.n) (hDP : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) :
    RelCT isa (Two V0) Impl.Ecdsa.RISCV64.VerifyComb.verifyP384 fun _ _ => True := by
  unfold Impl.Ecdsa.RISCV64.VerifyComb.verifyP384 Impl.Ecdsa.RISCV64.VerifyComb.Cfg.verify
    Impl.Ecdsa.RISCV64.VerifyComb.Cfg.joint Cfg.uv
  simp only [progs]
  refine RelCT.seq (R := Two fun (d : Addr × Addr × Addr × Addr × Addr) =>
    AtWS [Impl.Ecdsa.RISCV64.Comb.p384Sym] d.1 d.2.2.2.1 fun _ => d.2.2.2.2) ?_ ?_
  · -- The setup.
    refine two_runs (two_taint (A := taintSym [Impl.Ecdsa.RISCV64.Comb.p384Sym])
      (Taint.ofRegs [.a0, .a1, .a2, .a3])
      (fun d s₁ s₂ ⟨_, h0, h1, h2, h3, hy⟩ ⟨_, g0, g1, g2, g3, gy⟩ hsp =>
        ⟨⟨hsp, fun r hr => ?_⟩, fun n hn => ?_⟩)
      (by taint_decide_sum [])) fun d s t s' ⟨hp, h0, _, _, h3, hy⟩ he => ?_
    · simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [h0, g0]
      · rw [h1, g1]
      · rw [h2, g2]
      · rw [h3, g3]
    · simp only [List.mem_singleton] at hn; subst hn; rw [hy, gy]
    · obtain ⟨hs₀, -⟩ := hp
      obtain ⟨hrd, hwr, hpd, hdd, hsd, hfp, hfd, hfg, hfs, hal⟩ := hs₀
      simp only [stripConsts_gpr, stripConsts_wr] at hrd hwr hpd hdd hsd hfp hfd hfg hfs hal
      obtain S := runs_of_wp (vkit.vsetup_ok
        ⟨stripConsts_rd_mem (by rw [hrd]; exact .head _), stripConsts_rd_mem (by rw [hrd]; exact .tail _ (.head _)),
          stripConsts_rd_mem (by rw [hrd]; exact .tail _ (.tail _ (.head _))), hwr, hpd, hdd, hsd, hfp, hfd, hfg,
          hfs, hal⟩) he
      refine ⟨⟨h3 ▸ S.ws, S.s2.trans h0, S.s3.trans h3⟩, fun n hn => ?_⟩
      simp only [List.mem_singleton] at hn; subst hn; rw [Exec.syms he, hy]
  -- The check, and the constants modulo `n`.
  refine RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum])
    fun _ _ _ _ _ h he => runs_wsCall (by lit_decide) h he) ?_
  refine RelCT.seq (stepS _ (by taint_decide_sum []) fun _ _ _ _ _ h he => runs_keepsS0 (by lit_decide) (by lit_decide) h he) ?_
  -- `s R`.
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum]) fun _ _ _ _ _ h he => runs_keepsS0 (by lit_decide) (by lit_decide) h he) ?_)
  -- `w = (s R)^(n-2)`.
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum])
    fun _ _ _ _ _ h he => runs_kc (fun s base hw => by
      rw [Sign.Cfg.invN]; simp only [show Impl.Ecdsa.RISCV64.p384.divInv = true from rfl]
      exact WP.mono (divN_ok rfl hDN hw) fun _ h => h.1) h he) ?_)
  -- `u` and `v`.
  refine RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum]) fun _ _ _ _ _ h he => runs_keepsS0 (by lit_decide) (by lit_decide) h he) ?_
  -- `R = [u]G + [v]Q`.
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum []) fun _ _ _ _ _ h he => runs_keepsS0 (by lit_decide) (by lit_decide) h he) ?_)
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum])
    fun _ _ _ _ _ h he => runs_wsCall (by lit_decide) h he) ?_)
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum []) fun _ _ _ _ _ h he => runs_keepsS0 (by lit_decide) (by lit_decide) h he) ?_)
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum])
    fun _ _ _ _ _ h he => runs_wsCall (by lit_decide) h he) ?_)
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum []) fun _ _ _ _ _ h he => runs_keepsS0 (by lit_decide) (by lit_decide) h he) ?_)
  refine RelCT.assoc' (RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum]) fun _ _ _ _ _ h he => runs_keepsS0 (by lit_decide) (by lit_decide) h he) ?_)
  refine RelCT.seq (stepS _ (by taint_decide_sum []) fun _ _ _ _ _ h he => runs_keepsS0 (by lit_decide) (by lit_decide) h he) ?_
  -- `Z^(p-2)`.
  refine RelCT.seq (stepS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum])
    fun _ _ _ _ _ h he => runs_kc (fun s base hw => by
      rw [VG.Impl.Ecdh.RISCV64.Cfg.invP]; simp only [show Impl.Ecdsa.RISCV64.p384.divInv = true from rfl]
      exact WP.mono (VG.Proof.Ecdh.RISCV64.P384.divP_ok rfl hDP hw) fun _ h => h.1) h he) ?_
  -- `x`, the comparison, and the end.
  exact lastS _ (by taint_decide_sum [VG.Proof.Ecdsa.RISCV64.P384.Comb.mulGSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pMulSymSum, VG.Proof.Ecdsa.RISCV64.P384.Comb.pAddSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.Comb.pSubSymSum, VG.Proof.Ecdsa.RISCV64.P384.nMulSymSum,
      VG.Proof.Ecdsa.RISCV64.P384.nAddSymSum, VG.Proof.Ecdsa.RISCV64.P384.nSubSymSum])

theorem verify_ct (hDN : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.n) (hDP : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) :
    ConstantTime isa verifyRVC.pre verifyRVC.pub Impl.Ecdsa.RISCV64.VerifyComb.verifyP384 :=
  constantTime_of_two (fun s₁ _ h₁ h₂ ⟨⟨hsp, e0, e1, e2, e3⟩, ey⟩ =>
    ⟨(s₁.gpr .a0, s₁.gpr .a1, s₁.gpr .a2, s₁.gpr .a3, s₁.syms Impl.Ecdsa.RISCV64.Comb.p384Sym),
      ⟨h₁, rfl, rfl, rfl, rfl, rfl⟩, ⟨h₂, e0.symm, e1.symm, e2.symm, e3.symm, ey.symm⟩, hsp⟩) (verify_rel hDN hDP)

/-- A state satisfying the precondition without the table. -/
def verifySat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x3000 | .a3 => 0x8000 | _ => 0
  sp := 0x20000
  mem _ := 0
  rd := [⟨0x1000, 97⟩, ⟨0x2000, 48⟩, ⟨0x3000, 96⟩]
  wr := [⟨0x8000, 8192⟩]

theorem verifyRV_implies : verifyRV.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst RISCV64.abi) :=
    { pre := by
        sig_implies_pre [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract,
          Proof.Ecdsa.verifySig, Spec.P384.curve, Spec.Ecdsa.scratchWords, verifyRV, vf, RISCV64.abi,
          RISCV64.argRegs]
      post := by
        intro s s' _ h
        sig_post [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract,
          Proof.Ecdsa.verifySig, Spec.P384.curve, Spec.Ecdsa.scratchWords, verifyRV, vf, RISCV64.abi,
          RISCV64.argRegs]
        have h' : s'.gpr .a0 = if vf s.mem (s.gpr .a0) (s.gpr .a1) (s.gpr .a2) then 1 else 0 := h
        rw [h']
        show BitVec.setWidth 32 (if vf s.mem (s.gpr .a0) (s.gpr .a1) (s.gpr .a2) then 1 else 0) =
          if vf s.mem (s.gpr .a0) (s.gpr .a1) (s.gpr .a2) then 1 else 0
        split <;> rfl
      pub := by
        sig_implies_pub [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract,
          Proof.Ecdsa.verifySig, Spec.P384.curve, Spec.Ecdsa.scratchWords, verifyRV, vf, RISCV64.abi,
          RISCV64.argRegs]
      sat := by
        sig_implies_sat [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract,
          Proof.Ecdsa.verifySig, Spec.P384.curve, Spec.Ecdsa.scratchWords, verifyRV, vf, RISCV64.abi,
          RISCV64.argRegs] [verifySat] using verifySat }

/-- A state satisfying the precondition with the table. -/
def verifySatC : State :=
  { verifySat with mem := Comb.combSatMem, rd := verifySat.rd ++ [⟨0x100000, 98304⟩], syms := fun _ => 0x100000 }

theorem verify_sat : (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst
    (RISCV64.abi.withConsts Impl.Ecdsa.RISCV64.Comb.p384CombConsts)).pre verifySatC := by
  have hl := Comb.combWords_length
  have held := Comb.combSatMem_held
  rw [show Impl.Ecdsa.RISCV64.Comb.p384CombConsts = [(Impl.Ecdsa.RISCV64.Comb.p384Sym,
    Impl.Ecdsa.RISCV64.Comb.p384CombWords)] from rfl]
  obtain ⟨W', eW⟩ : ∃ W, Impl.Ecdsa.RISCV64.Comb.p384CombWords = W := ⟨_, rfl⟩
  rw [eW] at hl held ⊢
  generalize e : verifySatC = s
  sig_pre [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig, Spec.P384.curve,
    Spec.Ecdsa.scratchWords, RISCV64.abi, RISCV64.argRegs, Abi.withConsts, Abi.constRegions, Abi.constsHeld,
    stackBelow]
  subst e
  rw [hl]
  refine ⟨by decide, rfl, fun i hi => held i (by rw [hl]; exact hi), by decide, fun r hr => ?_, by decide, rfl, rfl,
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    by decide, by decide, by decide, by decide, by decide⟩
  change r ∈ [⟨0x8000, 8192⟩] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  exact Region.disjoint_of_sep (by decide)

theorem verifyRVC_implies :
    verifyRVC.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst
      (RISCV64.abi.withConsts Impl.Ecdsa.RISCV64.Comb.p384CombConsts)) :=
  { pre := fun _ hs => ⟨verifyRV_implies.pre _ (pre_consts.mp hs).1, (pre_consts.mp hs).2⟩
    post := fun s s' hs hp => post_consts.mpr (verifyRV_implies.post (stripConsts _ s) s'
      (pre_consts.mp hs).1 hp)
    pub := fun s₁ s₂ h₁ h₂ hp => ⟨verifyRV_implies.pub (stripConsts _ s₁) (stripConsts _ s₂)
        (pre_consts.mp h₁).1 (pre_consts.mp h₂).1 (pub_consts.mp hp).1,
      (pub_consts.mp hp).2 _ List.mem_cons_self⟩
    sat := ⟨verifySatC, verify_sat⟩ }

theorem verify_verified (hL : VG.Proof.Weierstrass.Law W) (hDN : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.n) (hDP : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) :
    Verified RISCV64.target Impl.Ecdsa.RISCV64.VerifyComb.verifyP384 (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst
      (RISCV64.abi.withConsts Impl.Ecdsa.RISCV64.Comb.p384CombConsts)) :=
  Verified.of_correct (verify_rv hL hDN hDP) (verify_ct hDN hDP) verifyRVC_implies


/-- `vg_ecdsa_p384_verify`, taking the hash function's output: the
verification above, run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified (hL : VG.Proof.Weierstrass.Law W) (hDN : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.n) (hDP : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) :
    Verified RISCV64.target
      (Impl.Ecdsa.RISCV64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.RISCV64.VerifyComb.verifyP384)
      (Spec.Ecdsa.Instance.verifyHashContract Spec.Ecdsa.P384.inst (RISCV64.abi.withConsts Impl.Ecdsa.RISCV64.Comb.p384CombConsts) 80) :=
  Proof.Ecdsa.Verify.RISCV64.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide) (verify_verified hL hDN hDP)
    (by taint_decide) (Proof.Ecdsa.Verify.RISCV64.hashSat_cons (by decide) verify_sat (by decide) fun r hr => by
      simp only [verifySatC, verifySat, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

/-- `vg_ecdsa_p384_verify` as emitted, cleanup included
(`Impl.Ecdsa.RISCV64.Fn.verifyP384`), meets its contract in constant time and
returns without secret residue. -/
theorem verifyHash_scrubbed (hL : VG.Proof.Weierstrass.Law W) (hDN : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.n) (hDP : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) :
    VerifiedScrubbed RISCV64.target Impl.Ecdsa.RISCV64.Fn.verifyP384
      (Spec.Ecdsa.Instance.verifyHashContract Spec.Ecdsa.P384.inst (RISCV64.abi.withConsts Impl.Ecdsa.RISCV64.Comb.p384CombConsts) 80) 32 :=
  RISCV64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi) (W := 80)
    { code := Impl.Ecdsa.RISCV64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false
        Impl.Ecdsa.RISCV64.VerifyComb.verifyP384
      verified := verifyHash_verified hL hDN hDP }
    (EcKey.RISCV64.Scrub.verifyHashOut _ Impl.Ecdsa.RISCV64.Comb.p384CombConsts _) (by dsimp only; lit_decide)

end VG.Proof.Ecdsa.RISCV64.P384
