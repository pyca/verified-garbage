module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.AArch64.SignCT
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubKeyGen
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.SlhDsa.AArch64.ForsCTFin
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on AArch64: signing without secret residue

Signing's direct calls have at most 64 bytes of frames. The shared SHAKE
entry and its cleanup are proved in `Shared.lean`.
What the cleanup
needs of the code is evaluated by the kernel once for each parameter set and
each single-state Keccak, of the code with `thash4`'s and
`wotsLeaves4`'s calls holes (`KeyGen.stubOf`), whatever the names of the
functions (`sign_fill`), and `T` gives it of its own code
(`KeyGen.t4_side`, `KeyGen.wots_side`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sign

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Spec.SlhDsa
open VG.Proof.SlhDsa.AArch64.KeyGen (Shake6 fnsOf stubOf)

/-- The functions of a variant, by its Keccak. -/
abbrev fnsOf' (p : Params) (sha3 apple : Bool) (sfx set : String) : Impl.SlhDsa.AArch64.Shake.Fns :=
  Impl.SlhDsa.AArch64.Shake.Fns.ofVariant p sha3 apple sfx set

theorem sign_fill {p : Params} (hp : Shake6 p) (sha3 apple : Bool) (sfx set : String) :
    Impl.SlhDsa.AArch64.Shake.sign p (fnsOf' p sha3 apple sfx set) =
      Code.fill2 (.call (fnsOf' p sha3 apple sfx set).t4name (fnsOf' p sha3 apple sfx set).t4)
        (.call (fnsOf' p sha3 apple sfx set).wotsName (fnsOf' p sha3 apple sfx set).wots)
        (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 apple sfx set))) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sha3 <;> kernel_rfl

/-- What the kernel evaluates of signing, for a parameter set and Keccak: with
`thash4` and `wotsLeaves4` holes of depth 3, it writes no PSTATE.DIT, its frames are at most 64
bytes deep, the sponge functions', and frame records can be added to it. -/
noncomputable def stubB (p : Params) (sha3 apple : Bool) (sfx set : String) : Bool :=
  sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 apple sfx set))) &&
    (Nat.ble (Code.aarch64Depth2 3 3 (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 apple sfx set)))) 4 &&
      Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 apple sfx set))) .rust true)

/-- In one evaluation, as the parameter sets share code and the three checks all of it. -/
theorem stub_all (apple : Bool) (sfx set : String) :
    (stubB shake_128s false apple sfx set &&
      (stubB shake_128s true apple sfx set &&
      (stubB shake_128f false apple sfx set &&
      (stubB shake_128f true apple sfx set &&
      (stubB shake_192s false apple sfx set &&
      (stubB shake_192s true apple sfx set &&
      (stubB shake_192f false apple sfx set &&
      (stubB shake_192f true apple sfx set &&
      (stubB shake_256s false apple sfx set &&
      (stubB shake_256s true apple sfx set &&
      (stubB shake_256f false apple sfx set &&
      (stubB shake_256f true apple sfx set)))))))))))) = true := by
  unfold stubB; rw_lit; kernel_rw; kernel_rfl

theorem stub_ok {p : Params} (hp : Shake6 p) (sha3 apple : Bool) (sfx set : String) :
    stubB p sha3 apple sfx set = true := by
  have h := stub_all apple sfx set
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sha3 <;> with_reducible assumption

theorem stub_side {p : Params} (hp : Shake6 p) (sha3 apple : Bool) (sfx set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 apple sfx set))) = true ∧
      Nat.ble (Code.aarch64Depth2 3 3 (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 apple sfx set)))) 4 =
        true :=
  have h := Bool.and_eq_true_iff.mp (stub_ok hp sha3 apple sfx set)
  ⟨h.1, (Bool.and_eq_true_iff.mp h.2).1⟩

theorem sign_side {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.sign p (fnsOf p T set)) = true ∧
      (Impl.SlhDsa.AArch64.Shake.sign p (fnsOf p T set)).aarch64Depth ≤ 4 := by
  have h := stub_side hp T.sha3 T.apple T.sfx set
  exact (KeyGen.t4_side hp.shake T set).fill2 (KeyGen.wots_side hp T set) (sign_fill hp T.sha3 T.apple T.sfx set) h.1 h.2

/-- What frame records need of signing, for each parameter set and Keccak, with its callees holes. -/
theorem stub_plain {p : Params} (hp : Shake6 p) (sha3 apple : Bool) (sfx set : String) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 apple sfx set))) .rust true =
      true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (stub_ok hp sha3 apple sfx set)).2).2

theorem sign_plain {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Shake.sign p (fnsOf p T set)) .rust true = true := by
  rw [show fnsOf p T set = fnsOf' p T.sha3 T.apple T.sfx set from rfl, sign_fill hp]
  exact plain_fill2 (plain_call_of (KeyGen.t4_side hp.shake T set).plain) (plain_call_of (KeyGen.wots_side hp T set).plain)
    (stub_plain hp T.sha3 T.apple T.sfx set)

/-- `forsSign` over `T` has frames at most 32 bytes deep, its permutation's. -/
theorem fors_depth {p : Params} (hs : p.family = .shake) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.AArch64.Shake.forsCode p (fnsOf p T set)).aarch64Depth ≤ 3 := by
  have e : Impl.SlhDsa.AArch64.Shake.forsCode p (fnsOf p T set) =
      Impl.SlhDsa.AArch64.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k (fnsOf p T set).t4name
        (fnsOf p T set).levelsName T.code := by
    rw [T.code_eq hs]; rfl
  rw [e]
  exact Fors.fors_depth _ _ _ _ _ T.depth (Levels.levels_depth _ _ T.depth)

theorem signOk (p : Params) :
    ScrubAllOk (signContract p AArch64.abi 64) 64 ((signSig p).retBits AArch64.abi.ptrBits) :=
  scrubAllOk_regs (sig := signSig p) (Nat.le_of_ble_eq_true rfl) (by decide) (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int AArch64.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int AArch64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m rnd p.n)
      rw [e]
      exact h

theorem Shake6.lp {p : Params} (hp : Shake6 p) : LP p := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨by decide, by decide, by decide, .inl rfl⟩, by decide, by decide, by decide, by decide, by decide,
      by decide⟩

/-- `forsSign` over `T`, as signing calls it. -/
theorem forsV {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.forsCode p (fnsOf p T set)) (forsContract p) := by
  have e : Impl.SlhDsa.AArch64.Shake.forsCode p (fnsOf p T set) =
      Impl.SlhDsa.AArch64.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k (fnsOf p T set).t4name
        (fnsOf p T set).levelsName T.code := by
    rw [T.code_eq hp.shake]; rfl
  have hA : Fors.As p := by unfold Fors.As; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [e]
  exact Fors.fors_verified hp.sz hA T _ _

end VG.Proof.SlhDsa.AArch64.Sign
