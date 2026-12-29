module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyTopBody
public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyTopCTMain
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubSign
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AArch64.SideFill

/-!
# SLH-DSA (SHAKE) on AArch64: verification, verified and without secret residue

`verify` meets `verifyContract` in constant time (`verify_verified`, from
`verify_correct`, `verify_ct` and `vg_implies`). The shared entry and its cleanup are proved
in `Shared.lean`. What the cleanup needs of the
code is evaluated by the kernel once for each parameter set and each
single-state Keccak, with both hash calls represented by holes
(`KeyGen.stubOf`), whatever the names of the functions (`verify_fill`): its
frames nest at most three deep where `thash4`'s, two deep, fill the holes
(`Code.aarch64Depth2`); and `T` gives it of its own
code (`Thash4Impl.side`, `Thash4Impl.depth`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.VerifyTop

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa.AArch64.KeyGen (Shake6 fnsOf stubOf)
open VG.Proof.SlhDsa.AArch64.Sign (fnsOf')

/-! ## `Verified` -/

theorem vg_implies {p : Params} (hz : Sz p) : (vgK p).Implies (verifyContract p AArch64.abi 64) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨verifySat p, verifySat_pre hz⟩⟩
  · sig_pre [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, AArch64.abi, VG.AArch64.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, h⟩
  · sig_post [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, AArch64.abi, VG.AArch64.argRegs]
    exact h
  · have hv := vpub_of h
    have g : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7], s₁.gpr r = s₂.gpr r := hv.regs
    refine ⟨g _ (by decide), g _ (by decide), g _ (by decide), g _ (by decide), g _ (by decide), g _ (by decide),
      g _ (by decide), g _ (by decide), hv.sp, ?_, ?_, ?_, ?_⟩
    · show bytesAt _ _ _ = bytesAt _ _ _
      rw [hv.pk, g .x0 (by decide)]
    · show bytesAt _ _ _ = bytesAt _ _ _
      rw [hv.msg, g .x1 (by decide), g .x2 (by decide)]
    · show bytesAt _ _ _ = bytesAt _ _ _
      rw [hv.ctx, g .x3 (by decide), g .x4 (by decide)]
    · show bytesAt _ _ _ = bytesAt _ _ _
      rw [hv.sig, g .x5 (by decide), g .x6 (by decide)]

theorem Shake6.hh {p : Params} (hp : Shake6 p) : p.hp = 3 ∨ p.hp = 4 ∨ p.hp = 8 ∨ p.hp = 9 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `vg_slhdsa_shake_*_verify` for a SHAKE parameter set `p`, over any
implementation `T` of `thash4`, meets `verifyContract` in constant time. -/
theorem verify_verified {p : Params} (hS : Shake6 p) {f : Impl.SlhDsa.AArch64.Shake.Fns}
    (v : Proof.Sha3.AArch64.Permutation) (hv : f.keccak = v.callee) (T : Thash4Impl p.family p.n) (ht : f.t4 = T.code) (ht1 : f.t1 = T.t1)
    (g : Impl.SlhDsa.AArch64.Verify.VFns) (hpr : f.prep = .block []) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Verify.verify p f g) (Spec.SlhDsa.verifyContract p AArch64.abi 64) :=
  have hp := (X86_64.VerifyTop.S6.parS hS).toVPar
  Verified.of_correct (verify_correct hp (Shake6.shake hS) (Shake6.hh hS) v hv T ht ht1 g hpr)
    (verify_ct (.inl hS) hp (Shake6.shake hS) (Shake6.hh hS) v hv hpr T ht ht1 g)
    (vg_implies (Sz.of_vpar hp))

/-! ## The cleanup -/

/-- `verify`'s internal functions for the variant over `T` and the parameter set named `set`. -/
abbrev vfnsOf {φ : Family} {n : Nat} (T : Thash4Impl φ n) (set : String) : Impl.SlhDsa.AArch64.Verify.VFns :=
  Impl.SlhDsa.AArch64.Verify.VFns.ofVariant n set T.sfx

def verifyStub (f : Impl.SlhDsa.AArch64.Shake.Fns) : Impl.SlhDsa.AArch64.Shake.Fns :=
  { stubOf f with t1 := .seq (.block []) (.block []) }

theorem verify_fill {p : Params} (hp : Shake6 p) (sha3 apple : Bool) (sfx set : String) :
    Impl.SlhDsa.AArch64.Verify.verify p (fnsOf' p sha3 apple sfx set) (Impl.SlhDsa.AArch64.Verify.VFns.ofVariant p.n set sfx) =
      Code.fill2 (.call (fnsOf' p sha3 apple sfx set).t4name (fnsOf' p sha3 apple sfx set).t4)
        (.call (fnsOf' p sha3 apple sfx set).t1name (fnsOf' p sha3 apple sfx set).t1)
        (Impl.SlhDsa.AArch64.Verify.verify p (verifyStub (fnsOf' p sha3 apple sfx set))
          (Impl.SlhDsa.AArch64.Verify.VFns.ofVariant p.n set sfx)) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sha3 <;> kernel_rfl

/-- What the kernel evaluates of verification, for a parameter set and
Keccak: with both hash calls holes of depth 3, it writes no PSTATE.DIT, its
frames nest at most four deep, and frame records can be added to it. -/
noncomputable def vstubB (p : Params) (sha3 apple : Bool) (sfx set : String) : Bool :=
  sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Verify.verify p (verifyStub (fnsOf' p sha3 apple sfx set))
      (Impl.SlhDsa.AArch64.Verify.VFns.ofVariant p.n set sfx)) &&
    (Nat.ble (Code.aarch64Depth2 3 3 (Impl.SlhDsa.AArch64.Verify.verify p (verifyStub (fnsOf' p sha3 apple sfx set))
      (Impl.SlhDsa.AArch64.Verify.VFns.ofVariant p.n set sfx))) 4 &&
      Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Verify.verify p (verifyStub (fnsOf' p sha3 apple sfx set))
      (Impl.SlhDsa.AArch64.Verify.VFns.ofVariant p.n set sfx)) .rust true)

/-- In one evaluation, as the parameter sets share code and the three checks all of it. -/
theorem vstub_all (apple : Bool) (sfx set : String) :
    (vstubB shake_128s false apple sfx set &&
      (vstubB shake_128s true apple sfx set &&
      (vstubB shake_128f false apple sfx set &&
      (vstubB shake_128f true apple sfx set &&
      (vstubB shake_192s false apple sfx set &&
      (vstubB shake_192s true apple sfx set &&
      (vstubB shake_192f false apple sfx set &&
      (vstubB shake_192f true apple sfx set &&
      (vstubB shake_256s false apple sfx set &&
      (vstubB shake_256s true apple sfx set &&
      (vstubB shake_256f false apple sfx set &&
      (vstubB shake_256f true apple sfx set)))))))))))) = true := by
  unfold vstubB; rw_lit; kernel_rw; kernel_rfl

theorem vstub_ok {p : Params} (hp : Shake6 p) (sha3 apple : Bool) (sfx set : String) :
    vstubB p sha3 apple sfx set = true := by
  have h := vstub_all apple sfx set
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sha3 <;> with_reducible assumption

theorem verify_side {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Verify.verify p (fnsOf p T set) (vfnsOf T set)) = true ∧
      (Impl.SlhDsa.AArch64.Verify.verify p (fnsOf p T set) (vfnsOf T set)).aarch64Depth ≤ 4 := by
  have h := Bool.and_eq_true_iff.mp (vstub_ok hp T.sha3 T.apple T.sfx set)
  have ht := KeyGen.t4_side hp.shake T set
  have ht1 : (fnsOf p T set).t1 = T.t1 := (T.t1_eq hp.shake).symm
  exact side_depth_of_fill2 (verify_fill hp T.sha3 T.apple T.sfx set) (da := 3) (db := 3)
    (by simpa only [sideAll] using ht.1) (by simpa only [Code.aarch64Depth] using ht.2)
    (by simpa only [sideAll] using (show sideAll (fun i => !i.writesDit) (fnsOf p T set).t1 = true by rw [ht1]; exact T.t1_side))
    (by simpa only [Code.aarch64Depth] using (show (fnsOf p T set).t1.aarch64Depth ≤ 3 by rw [ht1]; exact T.t1_depth))
    h.1 (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h.2).1)

/-- What frame records need of verification, for each parameter set and Keccak, with both hashes holes. -/
theorem vstub_plain {p : Params} (hp : Shake6 p) (sha3 apple : Bool) (sfx set : String) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Verify.verify p (verifyStub (fnsOf' p sha3 apple sfx set))
      (Impl.SlhDsa.AArch64.Verify.VFns.ofVariant p.n set sfx)) .rust true = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (vstub_ok hp sha3 apple sfx set)).2).2

theorem verify_plain {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Verify.verify p (fnsOf p T set) (vfnsOf T set)) .rust true = true := by
  have ht : Impl.Frame.AArch64.plain (fnsOf p T set).t4 .rust true = true := by
    rw [show (fnsOf p T set).t4 = T.code from (T.code_eq hp.shake).symm]; exact T.plain
  have ht1 : Impl.Frame.AArch64.plain (fnsOf p T set).t1 .rust true = true := by
    rw [show (fnsOf p T set).t1 = T.t1 from (T.t1_eq hp.shake).symm]; exact T.t1_plain
  exact (congrArg (Impl.Frame.AArch64.plain · .rust true) (verify_fill hp T.sha3 T.apple T.sfx set)).trans
    (plain_fill2 (plain_call_of ht) (plain_call_of ht1) (vstub_plain hp T.sha3 T.apple T.sfx set))

theorem verifyOk (p : Params) :
    ScrubAllOk (verifyContract p AArch64.abi 64) 64 ((verifySig p).retBits AArch64.abi.ptrBits) :=
  scrubAllOk_regs (sig := verifySig p) (Nat.le_of_ble_eq_true rfl) (by decide) (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end VG.Proof.SlhDsa.AArch64.VerifyTop
