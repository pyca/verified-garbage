module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.SignCT
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubKeyGen
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.AArch64.ForsCTFin
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on AArch64: signing without secret residue

Signing as emitted (`Impl.SlhDsa.AArch64.Fn.sign`), over any implementation
`T` of `thash4`: its code with every register the calling convention does
not preserve cleared and the 48 bytes below its stack pointer, the frames of
the sponge functions, zeroed (`scrubAll 48 32 Clear.all`). What the cleanup
needs of the code is evaluated by the kernel once for each parameter set and
each single-state Keccak, of the code with `thash4`'s calls holes
(`KeyGen.stubOf`), whatever the names of the functions (`sign_fill`), and
`T` gives it of its own code (`Thash4Impl.side`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sign

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Spec.SlhDsa
open VG.Proof.SlhDsa.AArch64.KeyGen (Shake6 fnsOf stubOf)

/-- The depth of code with holes filled by code of depth at most `d`: the
code's own, a hole counting `d` (`Code.aarch64Depth2 d 0`), rather than the
code's plus `d`. -/
theorem depth_fillCalls (n : String) (b e : Prog AArch64.isa) {d : Nat} (hb : b.aarch64Depth ≤ d) :
    (Code.fillCalls n b e).aarch64Depth ≤ Code.aarch64Depth2 d 0 e := by
  induction e with
  | block is => exact Nat.zero_le _
  | seq x y ihx ihy =>
    simp only [Code.fillCalls, Code.aarch64Depth, Code.aarch64Depth2]
    exact Nat.max_le.mpr ⟨Nat.le_trans ihx (Nat.le_max_left _ _), Nat.le_trans ihy (Nat.le_max_right _ _)⟩
  | ite cd t e iht ihe =>
    simp only [Code.fillCalls, Code.aarch64Depth, Code.aarch64Depth2]
    exact Nat.max_le.mpr ⟨Nat.le_trans iht (Nat.le_max_left _ _), Nat.le_trans ihe (Nat.le_max_right _ _)⟩
  | loop x cd ih => simpa only [Code.fillCalls, Code.aarch64Depth, Code.aarch64Depth2] using ih
  | call m body ih =>
    cases body with
    | block is =>
      cases is with
      | nil => simpa only [Code.fillCalls, Code.aarch64Depth, Code.aarch64Depth2] using hb
      | cons i is => exact Nat.zero_le _
    | seq x y =>
      unfold Code.aarch64Depth2
      split
      · rename_i h; cases h
      · exact Nat.le_of_eq (by
          rename_i h; cases h; simp only [Code.fillCalls, Code.aarch64Depth, Nat.max_self])
      · simpa only [Code.fillCalls, Code.aarch64Depth] using ih
    | _ => simpa only [Code.fillCalls, Code.aarch64Depth, Code.aarch64Depth2] using ih
  | frame i x j ih =>
    simp only [Code.fillCalls, Code.aarch64Depth, Code.aarch64Depth2]
    omega_using [ih]
  | icall i m x y => exact Nat.le_refl _

/-- The functions of a variant, by its Keccak. -/
abbrev fnsOf' (p : Params) (sha3 : Bool) (sfx set : String) : Impl.SlhDsa.AArch64.Shake.Fns :=
  Impl.SlhDsa.AArch64.Shake.Fns.ofVariant p sha3 sfx set

theorem sign_fill {p : Params} (hp : Shake6 p) (sha3 : Bool) (sfx set : String) :
    Impl.SlhDsa.AArch64.Shake.sign p (fnsOf' p sha3 sfx set) =
      Code.fillCalls (fnsOf' p sha3 sfx set).t4name (fnsOf' p sha3 sfx set).t4
        (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 sfx set))) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sha3 <;> kernel_rfl

/-- What the kernel evaluates of signing, for each parameter set and Keccak:
with `thash4` a hole of depth 2, its frames are at most 48 bytes deep, the
sponge functions', and it writes no PSTATE.DIT. -/
theorem stub_ok {p : Params} (hp : Shake6 p) (sha3 : Bool) (sfx set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 sfx set))) = true ∧
      Nat.ble (Code.aarch64Depth2 2 0 (Impl.SlhDsa.AArch64.Shake.sign p (stubOf (fnsOf' p sha3 sfx set)))) 3 =
        true := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sha3 <;>
    exact ⟨by kernel_rfl, by kernel_rfl⟩

theorem sign_side {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.sign p (fnsOf p T set)) = true ∧
      (Impl.SlhDsa.AArch64.Shake.sign p (fnsOf p T set)).aarch64Depth ≤ 3 := by
  have h := stub_ok hp T.sha3 T.sfx set
  have ht := KeyGen.t4_side hp.shake T set
  rw [show fnsOf p T set = fnsOf' p T.sha3 T.sfx set from rfl, sign_fill hp]
  exact ⟨sideAll_fillCalls ht.1 h.1, Nat.le_trans (depth_fillCalls _ _ _ ht.2) (Nat.le_of_ble_eq_true h.2)⟩

/-- `forsSign` over `T` has frames at most 32 bytes deep, its permutation's. -/
theorem fors_depth {p : Params} (hs : p.family = .shake) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.AArch64.Shake.forsCode p (fnsOf p T set)).aarch64Depth ≤ 2 := by
  have e : Impl.SlhDsa.AArch64.Shake.forsCode p (fnsOf p T set) =
      Impl.SlhDsa.AArch64.Fors.forsSign ⟨p.n, p.len⟩ p.a p.k (fnsOf p T set).t4name
        (fnsOf p T set).levelsName T.code := by
    rw [T.code_eq hs]; rfl
  rw [e]
  exact Fors.fors_depth _ _ _ _ _ T.depth (Levels.levels_depth _ _ T.depth)

theorem signOk (p : Params) :
    ScrubAllOk (signContract p AArch64.abi 48) 48 ((signSig p).retBits AArch64.abi.ptrBits) :=
  scrubAllOk_regs (sig := signSig p) (Nat.le_of_ble_eq_true rfl) (by decide) (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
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

/-- `vg_slhdsa_shake_*_sign` as emitted, over any implementation `T` of
`thash4` and `forsSign` and `xmssTree` over it verified against their
contracts, meets its contract in constant time and returns without secret
residue. -/
theorem sign_scrubbed {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (module name set : String)
    (hx : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.xmssCode p (fnsOf p T set)) (xmssContract p))
    (hf : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.forsCode p (fnsOf p T set)) (forsContract p)) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.sign p (fnsOf p T set))
      ((signApi p module name).contract AArch64.abi 48) 32 := by
  have hv := sign_verified (.inl hp) (VG.Proof.SlhDsa.X86_64.VerifyTop.S6.parS hp) (Shake6.lp hp) (kperm T.sha3)
    (kperm_callee T.sha3).symm rfl hx (KeyGen.xmss_depth hp T set) hf (fors_depth hp.shake T set)
  have hs := sign_side hp T set
  exact verifiedScrubbedClearAll hv (signOk p) ⟨by decide, by decide, by decide⟩ (by omega) hs.1 (by decide)

theorem sign_spSafe (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    (Impl.SlhDsa.AArch64.Fn.sign p f).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_forall (fun _ => rfl) _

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

/-! The parameter sets, as their registrations name them. -/

theorem sign128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.sign shake_128s (fnsOf shake_128s T "128s"))
      (signShake_128sApi.contract AArch64.abi 48) 32 :=
  sign_scrubbed (.inl rfl) T _ _ "128s" (KeyGen.xmssV (.inl rfl) T "128s") (forsV (.inl rfl) T "128s")

theorem sign128s_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.AArch64.Fn.sign shake_128s (fnsOf shake_128s T "128s")).all (fun i => !isa.writesSp i) = true :=
  sign_spSafe _ _

theorem sign128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.sign shake_128f (fnsOf shake_128f T "128f"))
      (signShake_128fApi.contract AArch64.abi 48) 32 :=
  sign_scrubbed (.inr (.inl rfl)) T _ _ "128f" (KeyGen.xmssV (.inr (.inl rfl)) T "128f") (forsV (.inr (.inl rfl)) T "128f")

theorem sign128f_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.AArch64.Fn.sign shake_128f (fnsOf shake_128f T "128f")).all (fun i => !isa.writesSp i) = true :=
  sign_spSafe _ _

theorem sign256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.sign shake_256s (fnsOf shake_256s T "256s"))
      (signShake_256sApi.contract AArch64.abi 48) 32 :=
  sign_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) T _ _ "256s" (KeyGen.xmssV (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s") (forsV (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s")

theorem sign256s_spSafe (T : Thash4Impl .shake 32) :
    (Impl.SlhDsa.AArch64.Fn.sign shake_256s (fnsOf shake_256s T "256s")).all (fun i => !isa.writesSp i) = true :=
  sign_spSafe _ _

end VG.Proof.SlhDsa.AArch64.Sign
