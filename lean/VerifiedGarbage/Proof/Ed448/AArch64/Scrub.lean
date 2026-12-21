module

public import VerifiedGarbage.Spec.Ed448.Contract
public import VerifiedGarbage.Impl.X448.AArch64.Base
public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse.Table
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Sha3.AArch64.EntryS
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AArch64.SideFill
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Proof.Ed448.AArch64.PublicKey.Verified
public import VerifiedGarbage.Proof.Ed448.AArch64.SignCached.Verified
public import VerifiedGarbage.Proof.Ed448.AArch64.Verify.Verified
import VerifiedGarbage.Proof.Ed448.AArch64.BaseVerified
import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Verified
import VerifiedGarbage.Proof.Ed448.Facts
import VerifiedGarbage.Proof.Ed448.Local
import VerifiedGarbage.Proof.Ed448.AArch64.Verify.Main
import VerifiedGarbage.Proof.Sha3.AArch64.Scrub
public import VerifiedGarbage.Impl.Ed448.AArch64.PublicKey
public import VerifiedGarbage.Impl.Ed448.AArch64.SignCached
public import VerifiedGarbage.Impl.Ed448.AArch64.Verify
public import VerifiedGarbage.Proof.Ed448.WholeLocal

/-!
# Ed448 on AArch64, without secret residue

The postconditions of `vg_ed448_public_key` and `vg_ed448_sign_cached` read
the memory on return only within their outputs, and that of
`vg_ed448_verify` not at all (`Scrub.ScrubAllOk`, from
`Proof.Ed448.WholeLocal`): each function as emitted
(`Impl.Ed448.AArch64.Fn`), generic over the Keccak permutation it calls,
returns with every register the calling convention does not preserve cleared
and its whole stack zeroed. `Fn` below has the theorem of each, which its registration binds.

What the cleanup needs of the code (`Scrub.scrubSide`) is proved of each
function's own instructions here, once, with a permutation that does nothing
in its place (`Proof.Sha3.AArch64.Scrub.stub`), of the sponge's functions it
calls in `Proof.Sha3.AArch64.Scrub`, and of each implementation of the
permutation where it is defined (`Permutation.scrub`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub

theorem publicKeyOk : ScrubAllOk
    (Spec.Ed448.publicKeyContract (AArch64.abi.withConsts Impl.X448.AArch64.Base.combConsts) 448)
    448 (Spec.Ed448.publicKeySig.retBits AArch64.abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.Ed448.publicKeySig)
    (c₀ := (Impl.X448.AArch64.Base.combSym, Impl.X448.AArch64.Base.combWords)) (cs := []) (W := 448)
    (by decide) (by decide) (Nat.le_refl _) (WholeLocal.publicKeyPostOut_local _)

theorem signCachedOk : ScrubAllOk
    (Spec.Ed448.signCachedContract (AArch64.abi.withConsts Impl.X448.AArch64.Base.combConsts) 448)
    448 (Spec.Ed448.signCachedSig.retBits AArch64.abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.Ed448.signCachedSig)
    (c₀ := (Impl.X448.AArch64.Base.combSym, Impl.X448.AArch64.Base.combWords)) (cs := []) (W := 448)
    (by decide) (by decide) (Nat.le_refl _) (WholeLocal.signCachedPostOut_local _)

theorem verifyOk : ScrubAllOk
    (Spec.Ed448.verifyContract (AArch64.abi.withConsts Impl.Ed448.AArch64.Sparse.baseConsts) 448)
    448 (Spec.Ed448.verifySig.retBits AArch64.abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.Ed448.verifySig)
    (c₀ := (Impl.Ed448.AArch64.Sparse.baseSym, Impl.Ed448.AArch64.Sparse.baseWords)) (cs := []) (W := 448)
    (by decide) (by decide) (Nat.le_refl _) (WholeLocal.verifyPostOut_local _)

/-! ## What the cleanup needs of the code -/

open VG.Proof.Sha3.AArch64 (Permutation)
open VG.Proof.Sha3.AArch64.Scrub (stub absorbWith_side padWith_side squeezeWith_side)
open VG.Impl.Ed448.AArch64

private theorem publicKey_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee)
    (h0 : sideAll p (PublicKey.publicKeyWith stub) = true)
    (ha : sideAll p (Impl.Sha3.AArch64.Stream.absorbWith c) = true)
    (hp : sideAll p (Impl.Sha3.AArch64.Stream.padWith c) = true)
    (hs : sideAll p (Impl.Sha3.AArch64.Stream.squeezeWith c) = true) :
    sideAll p (PublicKey.publicKeyWith c) = true := by
  simp only [PublicKey.publicKeyWith, Impl.Ed25519.AArch64.Whole.wrap, sideAll_framed, PublicKey.body, PublicKey.hash,
    Impl.Ed25519.AArch64.Whole.callWith, Impl.Sha3.AArch64.callAs, sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, ha, hp, hs, and_self]

private theorem signCached_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee)
    (h0 : sideAll p (SignCached.signCachedWith stub) = true)
    (ha : sideAll p (Impl.Sha3.AArch64.Stream.absorbWith c) = true)
    (hp : sideAll p (Impl.Sha3.AArch64.Stream.padWith c) = true)
    (hs : sideAll p (Impl.Sha3.AArch64.Stream.squeezeWith c) = true) :
    sideAll p (SignCached.signCachedWith c) = true := by
  simp only [SignCached.signCachedWith, Impl.Ed25519.AArch64.Whole.wrap, sideAll_framed, SignCached.body,
    SignCached.seedHash, SignCached.nonceHash, SignCached.chalHash, Impl.Ed448.AArch64.Whole.zeroSt,
    Impl.Ed448.AArch64.Whole.kabs, Impl.Ed448.AArch64.Whole.kpad, Impl.Ed448.AArch64.Whole.ksqz,
    Impl.Ed448.AArch64.Whole.callS, Impl.Sha3.AArch64.callAs, sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, ha, hp, hs, and_self]

private theorem verify_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee)
    (h0 : sideAll p (Verify.verifyWith stub) = true)
    (ha : sideAll p (Impl.Sha3.AArch64.Stream.absorbWith c) = true)
    (hp : sideAll p (Impl.Sha3.AArch64.Stream.padWith c) = true)
    (hs : sideAll p (Impl.Sha3.AArch64.Stream.squeezeWith c) = true) :
    sideAll p (Verify.verifyWith c) = true := by
  simp only [Verify.verifyWith, Impl.Ed25519.AArch64.Whole.wrap, sideAll_framed, Verify.body, Verify.hash,
    Impl.Ed448.AArch64.Whole.zeroSt, Impl.Ed448.AArch64.Whole.kabs, Impl.Ed448.AArch64.Whole.kpad,
    Impl.Ed448.AArch64.Whole.ksqz, Impl.Ed448.AArch64.Whole.callS, Impl.Sha3.AArch64.callAs, sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, ha, hp, hs, and_self]

private theorem stub_side :
    (sideAll (fun i => !i.writesDit) (PublicKey.publicKeyWith stub) &&
      sideAll (fun i => !i.writesDit) (SignCached.signCachedWith stub) &&
      sideAll (fun i => !i.writesDit) (Verify.verifyWith stub)) = true := by
  kernel_rfl

private theorem sponge_side (v : Permutation) :
    sideAll (fun i => !i.writesDit) (Impl.Sha3.AArch64.Stream.absorbWith v.callee) = true ∧
    sideAll (fun i => !i.writesDit) (Impl.Sha3.AArch64.Stream.padWith v.callee) = true ∧
    sideAll (fun i => !i.writesDit) (Impl.Sha3.AArch64.Stream.squeezeWith v.callee) = true :=
  ⟨sideAll_noDit_of_calleeSide (absorbWith_side v (own := Impl.Sha3.AArch64.Fn.updateOwn) (by decide)),
    sideAll_noDit_of_calleeSide (padWith_side v (own := Impl.Sha3.AArch64.Fn.xofFinalizeOwn) (by decide)),
    sideAll_noDit_of_calleeSide (squeezeWith_side v (own := Impl.Sha3.AArch64.Fn.finalizeOwn) (by decide))⟩

theorem publicKey_side (v : Permutation) :
    sideAll (fun i => !i.writesDit) (PublicKey.publicKeyWith v.callee) = true ∧ 16 * (PublicKey.publicKeyWith v.callee).aarch64Depth ≤ 400 := by
  have h := stub_side
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha, hp, hs⟩ := sponge_side v
  refine ⟨publicKey_all v.callee h.1.1 ha hp hs, ?_⟩
  simp only [PublicKey.publicKeyWith, Impl.Ed25519.AArch64.Whole.wrap, Impl.Frame.AArch64.framed, Code.aarch64Depth,
    Instr.frameUnits, Nat.zero_max, Nat.reduceDiv]
  exact Nat.le_trans (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Nat.add_le_add_right (Proof.Ed448.AArch64.PublicKey.body_depth v) 20) 1))
    (by decide)

theorem signCached_side (v : Permutation) :
    sideAll (fun i => !i.writesDit) (SignCached.signCachedWith v.callee) = true ∧ 16 * (SignCached.signCachedWith v.callee).aarch64Depth ≤ 400 := by
  have h := stub_side
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha, hp, hs⟩ := sponge_side v
  refine ⟨signCached_all v.callee h.1.2 ha hp hs, ?_⟩
  simp only [SignCached.signCachedWith, Impl.Ed25519.AArch64.Whole.wrap, Impl.Frame.AArch64.framed, Code.aarch64Depth,
    Instr.frameUnits, Nat.zero_max, Nat.reduceDiv]
  exact Nat.le_trans (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Nat.add_le_add_right (Proof.Ed448.AArch64.SignCached.body_depth v) 20) 1))
    (by decide)

theorem verify_side (v : Permutation) :
    sideAll (fun i => !i.writesDit) (Verify.verifyWith v.callee) = true ∧ 16 * (Verify.verifyWith v.callee).aarch64Depth ≤ 400 := by
  have h := stub_side
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha, hp, hs⟩ := sponge_side v
  refine ⟨verify_all v.callee h.2 ha hp hs, ?_⟩
  simp only [Verify.verifyWith, Impl.Ed25519.AArch64.Whole.wrap, Impl.Frame.AArch64.framed, Code.aarch64Depth,
    Instr.frameUnits, Nat.zero_max, Nat.max_zero, Nat.reduceDiv]
  exact Nat.le_trans (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Nat.add_le_add_right (Proof.Ed448.AArch64.Verify.body_depth v) 20) 1))
    (by decide)

/-! ## Calling the sponge by addresses -/

open VG.Proof.Sha3.AArch64 (Via)
open VG.Impl.Ed448.AArch64.Fn (addrs)
open VG.Impl.Ed448.AArch64.Whole (Src kabs kpad ksqz)

/-- The frame that holds the addresses. -/
theorem addrs_frame (c : Impl.Sha3.AArch64.Callee) : Impl.Sha3.AArch64.frameDS (addrs c).length 0 = 48 := by
  rw [show (addrs c).length = 3 from rfl]; decide

section Via
variable (c : Impl.Sha3.AArch64.Callee)

private theorem via_as (k : Nat) {n : String} {b : Prog isa} (h : (addrs c)[k]? = some n) :
    Via (addrs c) 336 (.call n b) (Impl.Sha3.AArch64.callAs true (Impl.Ed448.AArch64.Whole.addrAt k) n b) :=
  .byAddr h

private theorem kabs_via {scr : Nat} {src len pos : Src} :
    Via (addrs c) 336 (kabs c scr src len pos) (kabs c scr src len pos true) := .seq .refl (via_as c 0 rfl)

private theorem kpad_via {scr : Nat} {pos : Src} :
    Via (addrs c) 336 (kpad c scr pos) (kpad c scr pos true) := .seq .refl (via_as c 1 rfl)

private theorem ksqz_via {scr : Nat} {out : Src} :
    Via (addrs c) 336 (ksqz c scr out) (ksqz c scr out true) := .seq .refl (via_as c 2 rfl)

private theorem wrap_via {b b' : Prog isa} (h : Via (addrs c) 336 b b') :
    Via (addrs c) 0 (Impl.Ed25519.AArch64.Whole.wrap b) (Impl.Ed25519.AArch64.Whole.wrap b') :=
  .frame (.seq .refl (.frame (.seq .refl h)))

private theorem publicKey_via :
    Via (addrs c) 0 (PublicKey.publicKeyWith c) (PublicKey.publicKeyWith c true) :=
  wrap_via c (.seq (.seq .refl (.seq .refl (.seq (.seq .refl (via_as c 0 rfl))
    (.seq (.seq .refl (via_as c 1 rfl)) (.seq .refl (via_as c 2 rfl)))))) .refl)

private theorem signCached_via :
    Via (addrs c) 0 (SignCached.signCachedWith c) (SignCached.signCachedWith c true) :=
  wrap_via c (.seq .refl (.seq
    (.seq .refl (.seq (kabs_via c) (.seq (kpad_via c) (ksqz_via c))))
    (.seq .refl (.seq
      (.seq .refl (.seq (kabs_via c) (.seq (kabs_via c) (.seq (kabs_via c) (.seq (kabs_via c)
        (.seq (kpad_via c) (ksqz_via c)))))))
      (.seq .refl (.seq .refl (.seq
        (.seq .refl (.seq (kabs_via c) (.seq (kabs_via c) (.seq (kabs_via c) (.seq (kabs_via c) (.seq (kabs_via c)
          (.seq (kpad_via c) (ksqz_via c)))))))) .refl)))))))

private theorem verify_via :
    Via (addrs c) 0 (Verify.verifyWith c) (Verify.verifyWith c true) :=
  .seq .refl (.ite (wrap_via c (.seq .refl (.seq
    (.seq .refl (.seq (kabs_via c) (.seq (kabs_via c) (.seq (kabs_via c) (.seq (kabs_via c) (.seq (kabs_via c)
      (.seq (kpad_via c) (ksqz_via c)))))))) .refl))) .refl)

end Via

end VG.Proof.Ed448.AArch64.Scrub

/-! ## The functions

Of each function `Artifacts/Ed448/AArch64.lean` registers, with the
implementation `v` of the permutation: the code that is emitted
(`Impl.Ed448.AArch64.Fn`) meets the function's contract in constant time and
returns without secret residue. -/

namespace VG.Proof.Ed448.AArch64.Fn

open VG.AArch64 VG.AArch64.Scrub
open VG.Proof.Sha3.AArch64 (Permutation)

theorem publicKey (v : Permutation) :
    VerifiedScrubbed target (Impl.Ed448.AArch64.Fn.publicKey v.callee)
      (Spec.Ed448.publicKeyContract ((abi.withConsts Impl.X448.AArch64.Base.combConsts).withFns (Impl.Ed448.AArch64.Fn.addrs v.callee)) (448 + 16 * 3 + 16)) 0 :=
  Proof.Sha3.AArch64.recordedEntryAll (d := 3) (sig := Spec.Ed448.publicKeySig) (stack := 400) (F := 48)
    (Scrub.addrs_frame v.callee) (by decide) rfl
    (Proof.Ed448.AArch64.PublicKey.publicKey_verified v Proof.Ed448.AArch64.scalarBase_baseOk) (Scrub.publicKey_via v.callee) (Scrub.publicKey_side v).1 (Scrub.publicKey_side v).2
    (Nat.le_of_ble_eq_true rfl) rfl (fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h)
    (WholeLocal.publicKeyPost_local _) (fun vs m m₁ m₂ r hlen _ hb h => WholeLocal.publicKeyPostOut_local _ vs m m₁ m₂ r hlen hb h)
    trivial (publicKey_local _) (Proof.Ed448.AArch64.PublicKey.sat_of (.inr (.inr rfl))) Scrub.publicKeyOk (by decide) (by decide)

theorem signCached (v : Permutation) :
    VerifiedScrubbed target (Impl.Ed448.AArch64.Fn.signCached v.callee)
      (Spec.Ed448.signCachedContract ((abi.withConsts Impl.X448.AArch64.Base.combConsts).withFns (Impl.Ed448.AArch64.Fn.addrs v.callee)) (448 + 16 * 3 + 16)) 0 :=
  Proof.Sha3.AArch64.recordedEntryAll (d := 3) (sig := Spec.Ed448.signCachedSig) (stack := 400) (F := 48)
    (Scrub.addrs_frame v.callee) (by decide) rfl
    (Proof.Ed448.AArch64.SignCached.signCached_verified v Proof.Ed448.AArch64.scalarBase_baseOk) (Scrub.signCached_via v.callee) (Scrub.signCached_side v).1 (Scrub.signCached_side v).2
    (Nat.le_of_ble_eq_true rfl) rfl (WholeLocal.signCachedPre_local _)
    (WholeLocal.signCachedPost_local _) (fun vs m m₁ m₂ r hlen _ hb h => WholeLocal.signCachedPostOut_local _ vs m m₁ m₂ r hlen hb h)
    trivial (signCached_local _) (Proof.Ed448.AArch64.SignCached.sat_of (.inr (.inr rfl))) Scrub.signCachedOk (by decide) (by decide)

theorem verify (v : Permutation) :
    VerifiedScrubbed target (Impl.Ed448.AArch64.Fn.verify v.callee)
      (Spec.Ed448.verifyContract ((abi.withConsts Impl.Ed448.AArch64.Sparse.baseConsts).withFns (Impl.Ed448.AArch64.Fn.addrs v.callee)) (448 + 16 * 3 + 16)) 32 :=
  Proof.Sha3.AArch64.recordedEntryAll (d := 3) (sig := Spec.Ed448.verifySig) (stack := 400) (F := 48)
    (Scrub.addrs_frame v.callee) (by decide) rfl
    (Proof.Ed448.AArch64.Verify.verify_verified v
      (Proof.Ed448.AArch64.Sparse.verified_eqOk Proof.Ed448.recover_ok)) (Scrub.verify_via v.callee) (Scrub.verify_side v).1 (Scrub.verify_side v).2
    (Nat.le_of_ble_eq_true rfl) rfl (fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h)
    (fun vs m₁ m₂ m' r hlen hb h => WholeLocal.verifyPost_local _ vs m₁ m₂ m' r hlen
      (by erw [Curry.apply_const]; exact trivial) hb h) (fun vs m m₁ m₂ r hlen _ hb h => WholeLocal.verifyPostOut_local _ vs m m₁ m₂ r hlen hb h)
    (fun vs m₁ m₂ hlen hb => WholeLocal.verifyLeak_local _ _ rfl vs m₁ m₂ hlen
      (by erw [Curry.apply_const]; exact trivial) hb) (verify_local _) (Proof.Ed448.AArch64.Verify.sat_of (.inr (.inr rfl))) Scrub.verifyOk (by decide) (by decide)

-- The registrations' elaborator would otherwise unfold the functions, with what they
-- call, to unify `Fn.publicKey ?c` with `Fn.publicKey v.callee` before it knows `v`.
set_option allowUnsafeReducibility true in
attribute [irreducible] Impl.Ed448.AArch64.Fn.publicKey Impl.Ed448.AArch64.Fn.signCached
  Impl.Ed448.AArch64.Fn.verify

end VG.Proof.Ed448.AArch64.Fn
