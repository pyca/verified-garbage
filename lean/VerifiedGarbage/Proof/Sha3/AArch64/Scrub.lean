module

public import VerifiedGarbage.Spec.Sha3.Instances
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Sha3.AArch64.Instances
public import VerifiedGarbage.Impl.Sha3.AArch64.Instances
import VerifiedGarbage.Proof.Framework.AArch64.Framed
import VerifiedGarbage.Proof.Sha3.PostOut
import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SHA-3's and SHAKE's functions on AArch64, as emitted

`vg_sha3_*_update`, `vg_shake*_update`, `vg_sha3_*_finalize`,
`vg_shake*_finalize` and `vg_shake*_squeeze` are the sponge's functions with
their cleanup (`Impl.Sha3.AArch64.Fn`): each returns with every register it
may leave secret cleared and its whole stack zeroed. `Fn` below has the
theorem of each, with every implementation of the permutation: it meets its
contract in constant time (`Proof.Sha3.AArch64.Instances`) and returns
without secret residue (`VerifiedScrubbed`), which is what its registration
binds.

Their postconditions read the memory on return only within their buffers
(`Proof.Sha3.PostOut`; the `…Ok` theorems). What the cleanup needs of the
code (`Scrub.scrubSide`) is proved of each function's own instructions
here, once, with a permutation that does nothing in its place (`stub`), and
of each implementation where it is defined (`Permutation.scrub`): no proof
here evaluates an implementation's code.

These functions run on a working space in their frame and zero all of it:
the permutation, `pad` and `squeeze` store bytes of the state through
pointers into the buffers, which the analysis of the window's bytes
(`RTaintG`) cannot tell apart from pointers into the frame, so that it finds
no byte of the window the same in both runs on return.
-/

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub VG.Spec.Sha3
open VG.Proof.Sha3.AArch64 (Permutation)

theorem absorbOk (rate W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (updateContract abi rate W) W (updateSig.retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := updateSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    (Proof.Sha3.PostOut.updatePost_out rate 64)

theorem finalizeOk (H : HashFn) (W : Nat) (hlen : H.len < 2 ^ 64 := by decide)
    (hW : 0 < W := by decide) :
    ScrubAllOk (finalizeContract abi H W) W ((finalizeSig H.len).retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := finalizeSig H.len) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    (Proof.Sha3.PostOut.finalizePost_out H 64 hlen)

theorem xofFinalizeOk (X : Xof) (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (xofFinalizeContract abi X W) W (xofFinalizeSig.retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := xofFinalizeSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    (Proof.Sha3.PostOut.xofFinalizePost_out X 64)

theorem xofSqueezeOk (X : Xof) (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (xofSqueezeContract abi X W) W (xofSqueezeSig.retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := xofSqueezeSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    (Proof.Sha3.PostOut.xofSqueezePost_out X)

/-! ## What the cleanup needs of the code

Of each function with any permutation `c`, from the same of the function
with `stub` (its own instructions), of `c`'s code, and of `c`'s function for
whole blocks if it has one. -/

/-- A permutation that does nothing: a function's code with it has the
function's own instructions only. -/
def stub (fr : Impl.Frame.AArch64.Frames := .rust) : Impl.Sha3.AArch64.Callee :=
  { name := "", code := .block [], suffix := "", clear := ⟨[], [], []⟩, blocks := some ("", .block []), frames := fr }

/-- What the cleanup needs of the instructions of a `linkFrame`. -/
private noncomputable def linkAll (p : Instr → Bool) (fr : Impl.Frame.AArch64.Frames) : Bool :=
  sideAll p (Impl.Sha3.AArch64.Stream.linkFrame fr (.block []))

private theorem linkFrame_all (p : Instr → Bool) (fr : Impl.Frame.AArch64.Frames) (c : Prog isa) :
    sideAll p (Impl.Sha3.AArch64.Stream.linkFrame fr c) = (linkAll p fr && sideAll p c) := by
  cases fr with
  | rust => simp only [linkAll, Impl.Sha3.AArch64.Stream.linkFrame, sideAll_framed]; rfl
  | go =>
    simp [linkAll, Impl.Sha3.AArch64.Stream.linkFrame, Impl.StackScratch.AArch64.saving, sideAll, Code.allInstrs,
      Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

private theorem stub_frames (fr : Impl.Frame.AArch64.Frames) : (stub fr).frames = fr := rfl

private theorem tryBlocks_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee)
    (h0 : sideAll p (Impl.Sha3.AArch64.Stream.tryBlocks (stub c.frames)) = true)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll p code = true) :
    sideAll p (Impl.Sha3.AArch64.Stream.tryBlocks c) = true := by
  rcases h : c.blocks with _ | ⟨n, code⟩
  · simp only [Impl.Sha3.AArch64.Stream.tryBlocks, h]; rfl
  · simp only [Impl.Sha3.AArch64.Stream.tryBlocks, stub, h, sideAll, Bool.and_eq_true] at h0 ⊢
    simp only [h0, ho n code h, and_self]

private theorem absorb_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee) (rate : Nat)
    (h0 : sideAll p (Impl.Sha3.AArch64.Instances.absorb (stub c.frames) rate) = true) (hc : sideAll p c.code = true)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll p code = true) :
    sideAll p (Impl.Sha3.AArch64.Instances.absorb c rate) = true := by
  simp only [Impl.Sha3.AArch64.Instances.absorb, Impl.Sha3.AArch64.Instances.update,
    Impl.StackScratch.AArch64.withStackScratch, Impl.Sha3.AArch64.Stream.absorbWith, linkFrame_all, stub_frames,
    Impl.Sha3.AArch64.Stream.absorbMainWith,
    Impl.Sha3.AArch64.Stream.absorbBodyWith, Impl.Sha3.AArch64.Stream.permuteAtWith, sideAll,
    Bool.and_eq_true] at h0 ⊢
  have ht := tryBlocks_all c (by simp only [h0]) ho
  simp only [h0, hc, ht, and_self]

private theorem finalize_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee) (rate len : Nat)
    (h0 : sideAll p (Impl.Sha3.AArch64.Instances.finalize (stub c.frames) rate len) = true) (hc : sideAll p c.code = true) :
    sideAll p (Impl.Sha3.AArch64.Instances.finalize c rate len) = true := by
  simp only [Impl.Sha3.AArch64.Instances.finalize, Impl.Sha3.AArch64.Instances.finBody,
    Impl.StackScratch.AArch64.withStackScratch, Impl.Sha3.AArch64.Stream.padWith, linkFrame_all,
    Impl.Sha3.AArch64.Stream.padMainWith, Impl.Sha3.AArch64.Stream.squeezeWith,
    Impl.Sha3.AArch64.Stream.squeezeMainWith, Impl.Sha3.AArch64.Stream.squeezeBodyWith,
    Impl.Sha3.AArch64.Stream.permuteAtWith, stub, sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, hc, and_self]

private theorem xofFinalize_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee) (rate : Nat)
    (h0 : sideAll p (Impl.Sha3.AArch64.Instances.xofFinalize (stub c.frames) rate) = true) (hc : sideAll p c.code = true) :
    sideAll p (Impl.Sha3.AArch64.Instances.xofFinalize c rate) = true := by
  simp only [Impl.Sha3.AArch64.Instances.xofFinalize, Impl.StackScratch.AArch64.withStackScratch,
    Impl.Sha3.AArch64.Stream.padWith, linkFrame_all, Impl.Sha3.AArch64.Stream.padMainWith, stub, sideAll,
    Bool.and_eq_true] at h0 ⊢
  simp only [h0, hc, and_self]

private theorem xofSqueeze_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee) (rate : Nat)
    (h0 : sideAll p (Impl.Sha3.AArch64.Instances.xofSqueeze (stub c.frames) rate) = true) (hc : sideAll p c.code = true) :
    sideAll p (Impl.Sha3.AArch64.Instances.xofSqueeze c rate) = true := by
  simp only [Impl.Sha3.AArch64.Instances.xofSqueeze, Impl.StackScratch.AArch64.withStackScratch,
    Impl.Sha3.AArch64.Stream.squeezeWith, linkFrame_all, Impl.Sha3.AArch64.Stream.squeezeMainWith,
    Impl.Sha3.AArch64.Stream.squeezeBodyWith, Impl.Sha3.AArch64.Stream.permuteAtWith, stub,
    sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, hc, and_self]

/-! The functions' own instructions write only the registers `Impl/` states
(`Impl.Sha3.AArch64.Fn.updateOwn`, `Impl.Sha3.AArch64.Fn.finalizeOwn`, `Impl.Sha3.AArch64.Fn.xofFinalizeOwn`), at any rate. -/

private theorem absorb_own (fr : Impl.Frame.AArch64.Frames) (rate : Nat) :
    calleeSide (Impl.Sha3.AArch64.Instances.absorb (stub fr) rate) Impl.Sha3.AArch64.Fn.updateOwn = true := by
  cases fr <;> kernel_rfl

private theorem finalize_own (fr : Impl.Frame.AArch64.Frames) (rate len : Nat) :
    calleeSide (Impl.Sha3.AArch64.Instances.finalize (stub fr) rate len) Impl.Sha3.AArch64.Fn.finalizeOwn = true := by
  cases fr <;> kernel_rfl

private theorem xofFinalize_own (fr : Impl.Frame.AArch64.Frames) (rate : Nat) :
    calleeSide (Impl.Sha3.AArch64.Instances.xofFinalize (stub fr) rate) Impl.Sha3.AArch64.Fn.xofFinalizeOwn = true := by
  cases fr <;> kernel_rfl

private theorem xofSqueeze_own (fr : Impl.Frame.AArch64.Frames) (rate : Nat) :
    calleeSide (Impl.Sha3.AArch64.Instances.xofSqueeze (stub fr) rate) Impl.Sha3.AArch64.Fn.finalizeOwn = true := by
  cases fr <;> kernel_rfl

theorem update_side (v : Permutation) (rate : Nat) :
    scrubSide (Impl.Sha3.AArch64.Instances.absorb v.callee rate) 704 64
      (Impl.Sha3.AArch64.Fn.updateOwn.union v.callee.clear) [] = true := by
  refine scrubSide_union (by decide) ?_ (by decide)
    (absorb_all v.callee rate (sideAll_union_left (absorb_own _ rate)) (sideAll_union_right v.scrub)
      fun n code h => sideAll_union_right (v.blocksScrub n code h)) (by decide)
  simp only [Impl.Sha3.AArch64.Instances.absorb, Impl.Sha3.AArch64.Instances.update,
    Impl.StackScratch.AArch64.withStackScratch, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.reduceDiv]
  exact Nat.mul_le_mul_left 16 (Nat.add_le_add_right v.absorb_depth 40)

theorem finalize_side (v : Permutation) (rate len : Nat) :
    scrubSide (Impl.Sha3.AArch64.Instances.finalize v.callee rate len) 736 0
      (Impl.Sha3.AArch64.Fn.finalizeOwn.union v.callee.clear) [] = true := by
  refine scrubSide_union (by decide) ?_ (by decide)
    (finalize_all v.callee rate len (sideAll_union_left (finalize_own _ rate len))
      (sideAll_union_right v.scrub)) (by decide)
  simp only [Impl.Sha3.AArch64.Instances.finalize, Impl.Sha3.AArch64.Instances.finBody,
    Impl.StackScratch.AArch64.withStackScratch, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.max_zero, Nat.reduceDiv]
  exact Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.max_le.mpr ⟨v.pad_depth, v.squeeze_depth⟩) _)

theorem xofFinalize_side (v : Permutation) (rate : Nat) :
    scrubSide (Impl.Sha3.AArch64.Instances.xofFinalize v.callee rate) 704 0
      (Impl.Sha3.AArch64.Fn.xofFinalizeOwn.union v.callee.clear) [] = true := by
  refine scrubSide_union (by decide) ?_ (by decide)
    (xofFinalize_all v.callee rate (sideAll_union_left (xofFinalize_own _ rate))
      (sideAll_union_right v.scrub)) (by decide)
  simp only [Impl.Sha3.AArch64.Instances.xofFinalize, Impl.StackScratch.AArch64.withStackScratch,
    Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.reduceDiv]
  exact Nat.mul_le_mul_left 16 (Nat.add_le_add_right v.pad_depth 40)

theorem xofSqueeze_side (v : Permutation) (rate : Nat) :
    scrubSide (Impl.Sha3.AArch64.Instances.xofSqueeze v.callee rate) 704 64
      (Impl.Sha3.AArch64.Fn.finalizeOwn.union v.callee.clear) [] = true := by
  refine scrubSide_union (by decide) ?_ (by decide)
    (xofSqueeze_all v.callee rate (sideAll_union_left (xofSqueeze_own _ rate))
      (sideAll_union_right v.scrub)) (by decide)
  simp only [Impl.Sha3.AArch64.Instances.xofSqueeze, Impl.StackScratch.AArch64.withStackScratch,
    Code.aarch64Depth, Instr.frameUnits, Nat.zero_max, Nat.reduceDiv]
  exact Nat.mul_le_mul_left 16 (Nat.add_le_add_right v.squeeze_depth 40)

/-! ## The sponge's functions, in a function that calls them

A function that absorbs, pads and squeezes with the permutation `v` (a
signature scheme hashing with SHAKE) needs the same of them, for its own
registers `own` and `v`'s: from the sponge's own instructions, which write
only registers of `update`'s, `xofFinalize`'s and `finalize`'s, which `own` is
to include, and `v`'s own proof. -/

private theorem absorbWith_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee)
    (h0 : sideAll p (Impl.Sha3.AArch64.Stream.absorbWith (stub c.frames)) = true) (hc : sideAll p c.code = true)
    (ho : ∀ n code, c.blocks = some (n, code) → sideAll p code = true) :
    sideAll p (Impl.Sha3.AArch64.Stream.absorbWith c) = true := by
  simp only [Impl.Sha3.AArch64.Stream.absorbWith, linkFrame_all, stub_frames, Impl.Sha3.AArch64.Stream.absorbMainWith,
    Impl.Sha3.AArch64.Stream.absorbBodyWith, Impl.Sha3.AArch64.Stream.permuteAtWith, sideAll,
    Bool.and_eq_true] at h0 ⊢
  have ht := tryBlocks_all c (by simp only [h0]) ho
  simp only [h0, hc, ht, and_self]

private theorem padWith_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee)
    (h0 : sideAll p (Impl.Sha3.AArch64.Stream.padWith (stub c.frames)) = true) (hc : sideAll p c.code = true) :
    sideAll p (Impl.Sha3.AArch64.Stream.padWith c) = true := by
  simp only [Impl.Sha3.AArch64.Stream.padWith, linkFrame_all, Impl.Sha3.AArch64.Stream.padMainWith, stub, sideAll,
    Bool.and_eq_true] at h0 ⊢
  simp only [h0, hc, and_self]

private theorem squeezeWith_all {p : Instr → Bool} (c : Impl.Sha3.AArch64.Callee)
    (h0 : sideAll p (Impl.Sha3.AArch64.Stream.squeezeWith (stub c.frames)) = true) (hc : sideAll p c.code = true) :
    sideAll p (Impl.Sha3.AArch64.Stream.squeezeWith c) = true := by
  simp only [Impl.Sha3.AArch64.Stream.squeezeWith, linkFrame_all, Impl.Sha3.AArch64.Stream.squeezeMainWith,
    Impl.Sha3.AArch64.Stream.squeezeBodyWith, Impl.Sha3.AArch64.Stream.permuteAtWith, stub, sideAll,
    Bool.and_eq_true] at h0 ⊢
  simp only [h0, hc, and_self]

private theorem absorbWith_own (fr : Impl.Frame.AArch64.Frames) :
    calleeSide (Impl.Sha3.AArch64.Stream.absorbWith (stub fr)) Impl.Sha3.AArch64.Fn.updateOwn = true := by
  cases fr <;> kernel_rfl

private theorem padWith_own (fr : Impl.Frame.AArch64.Frames) :
    calleeSide (Impl.Sha3.AArch64.Stream.padWith (stub fr)) Impl.Sha3.AArch64.Fn.xofFinalizeOwn = true := by
  cases fr <;> kernel_rfl

private theorem squeezeWith_own (fr : Impl.Frame.AArch64.Frames) :
    calleeSide (Impl.Sha3.AArch64.Stream.squeezeWith (stub fr)) Impl.Sha3.AArch64.Fn.finalizeOwn = true := by
  cases fr <;> kernel_rfl

theorem absorbWith_side (v : Permutation) {own : Impl.Scrub.AArch64.Clear}
    (hs : (Impl.Sha3.AArch64.Fn.updateOwn.gprs.all own.gprs.contains &&
      Impl.Sha3.AArch64.Fn.updateOwn.vecs.all own.vecs.contains &&
      Impl.Sha3.AArch64.Fn.updateOwn.his.all own.his.contains) = true) :
    calleeSide (Impl.Sha3.AArch64.Stream.absorbWith v.callee) (own.union v.callee.clear) = true :=
  absorbWith_all v.callee (calleeSide_union_mono hs (sideAll_union_left (absorbWith_own _)))
    (sideAll_union_right v.scrub) fun n code h => sideAll_union_right (v.blocksScrub n code h)

theorem padWith_side (v : Permutation) {own : Impl.Scrub.AArch64.Clear}
    (hs : (Impl.Sha3.AArch64.Fn.xofFinalizeOwn.gprs.all own.gprs.contains &&
      Impl.Sha3.AArch64.Fn.xofFinalizeOwn.vecs.all own.vecs.contains &&
      Impl.Sha3.AArch64.Fn.xofFinalizeOwn.his.all own.his.contains) = true) :
    calleeSide (Impl.Sha3.AArch64.Stream.padWith v.callee) (own.union v.callee.clear) = true :=
  padWith_all v.callee (calleeSide_union_mono hs (sideAll_union_left (padWith_own _)))
    (sideAll_union_right v.scrub)

theorem squeezeWith_side (v : Permutation) {own : Impl.Scrub.AArch64.Clear}
    (hs : (Impl.Sha3.AArch64.Fn.finalizeOwn.gprs.all own.gprs.contains &&
      Impl.Sha3.AArch64.Fn.finalizeOwn.vecs.all own.vecs.contains &&
      Impl.Sha3.AArch64.Fn.finalizeOwn.his.all own.his.contains) = true) :
    calleeSide (Impl.Sha3.AArch64.Stream.squeezeWith v.callee) (own.union v.callee.clear) = true :=
  squeezeWith_all v.callee (calleeSide_union_mono hs (sideAll_union_left (squeezeWith_own _)))
    (sideAll_union_right v.scrub)

end VG.Proof.Sha3.AArch64.Scrub

/-! ## The functions

Of each function `Artifacts/Sha3/AArch64.lean` registers, with the
implementation `v` of the permutation: the code that is emitted
(`Impl.Sha3.AArch64.Fn`) meets the function's contract in constant time and
returns without secret residue. -/

namespace VG.Proof.Sha3.AArch64.Fn

open VG.AArch64 VG.AArch64.Scrub VG.Spec.Sha3
open VG.Proof.Sha3.AArch64 (Permutation)

/-- `update_sha3_224`, before the function is put in its frame. -/
theorem update_sha3_224.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update.body v.callee hashSha3_224.rate)
      (updateContract abi hashSha3_224.rate 704) 64 :=
  verifiedScrubbedAll (api := updateSha3_224Api)
    { code := Impl.Sha3.AArch64.Instances.absorb v.callee hashSha3_224.rate,
      verified := Proof.Sha3.AArch64.Instances.absorb_sha3_224 v }
    _ (Scrub.absorbOk _ 704) (Scrub.update_side v _)

/-- `update_sha3_224`, in its frame. -/
theorem update_sha3_224 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update v.callee hashSha3_224.rate)
      (updateContract abi hashSha3_224.rate (704 + 16)) 64 :=
  AArch64.framed_ok .abi (update_sha3_224.body v) (by unfold Impl.Sha3.AArch64.Fn.update.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.update_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.absorbOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `finalize_sha3_224`, before the function is put in its frame. -/
theorem finalize_sha3_224.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.finalize.body v.callee hashSha3_224.rate hashSha3_224.len)
      (finalizeContract abi hashSha3_224 (64 + 672)) 0 :=
  verifiedScrubbedAll (api := finalizeSha3_224Api)
    { code := Impl.Sha3.AArch64.Instances.finalize v.callee hashSha3_224.rate hashSha3_224.len,
      verified := Proof.Sha3.AArch64.Instances.finalize_sha3_224 v }
    _ (Scrub.finalizeOk hashSha3_224 (64 + 672)) (Scrub.finalize_side v _ _)

/-- `finalize_sha3_224`, in its frame. -/
theorem finalize_sha3_224 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.finalize v.callee hashSha3_224.rate hashSha3_224.len)
      (finalizeContract abi hashSha3_224 (64 + 672 + 16)) 0 :=
  AArch64.framed_ok .abi (finalize_sha3_224.body v) (by unfold Impl.Sha3.AArch64.Fn.finalize.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.finalize_side v _ _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.finalizeOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `update_sha3_256`, before the function is put in its frame. -/
theorem update_sha3_256.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update.body v.callee hashSha3_256.rate)
      (updateContract abi hashSha3_256.rate 704) 64 :=
  verifiedScrubbedAll (api := updateSha3_256Api)
    { code := Impl.Sha3.AArch64.Instances.absorb v.callee hashSha3_256.rate,
      verified := Proof.Sha3.AArch64.Instances.absorb_sha3_256 v }
    _ (Scrub.absorbOk _ 704) (Scrub.update_side v _)

/-- `update_sha3_256`, in its frame. -/
theorem update_sha3_256 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update v.callee hashSha3_256.rate)
      (updateContract abi hashSha3_256.rate (704 + 16)) 64 :=
  AArch64.framed_ok .abi (update_sha3_256.body v) (by unfold Impl.Sha3.AArch64.Fn.update.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.update_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.absorbOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `finalize_sha3_256`, before the function is put in its frame. -/
theorem finalize_sha3_256.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.finalize.body v.callee hashSha3_256.rate hashSha3_256.len)
      (finalizeContract abi hashSha3_256 (64 + 672)) 0 :=
  verifiedScrubbedAll (api := finalizeSha3_256Api)
    { code := Impl.Sha3.AArch64.Instances.finalize v.callee hashSha3_256.rate hashSha3_256.len,
      verified := Proof.Sha3.AArch64.Instances.finalize_sha3_256 v }
    _ (Scrub.finalizeOk hashSha3_256 (64 + 672)) (Scrub.finalize_side v _ _)

/-- `finalize_sha3_256`, in its frame. -/
theorem finalize_sha3_256 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.finalize v.callee hashSha3_256.rate hashSha3_256.len)
      (finalizeContract abi hashSha3_256 (64 + 672 + 16)) 0 :=
  AArch64.framed_ok .abi (finalize_sha3_256.body v) (by unfold Impl.Sha3.AArch64.Fn.finalize.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.finalize_side v _ _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.finalizeOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `update_sha3_384`, before the function is put in its frame. -/
theorem update_sha3_384.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update.body v.callee hashSha3_384.rate)
      (updateContract abi hashSha3_384.rate 704) 64 :=
  verifiedScrubbedAll (api := updateSha3_384Api)
    { code := Impl.Sha3.AArch64.Instances.absorb v.callee hashSha3_384.rate,
      verified := Proof.Sha3.AArch64.Instances.absorb_sha3_384 v }
    _ (Scrub.absorbOk _ 704) (Scrub.update_side v _)

/-- `update_sha3_384`, in its frame. -/
theorem update_sha3_384 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update v.callee hashSha3_384.rate)
      (updateContract abi hashSha3_384.rate (704 + 16)) 64 :=
  AArch64.framed_ok .abi (update_sha3_384.body v) (by unfold Impl.Sha3.AArch64.Fn.update.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.update_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.absorbOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `finalize_sha3_384`, before the function is put in its frame. -/
theorem finalize_sha3_384.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.finalize.body v.callee hashSha3_384.rate hashSha3_384.len)
      (finalizeContract abi hashSha3_384 (64 + 672)) 0 :=
  verifiedScrubbedAll (api := finalizeSha3_384Api)
    { code := Impl.Sha3.AArch64.Instances.finalize v.callee hashSha3_384.rate hashSha3_384.len,
      verified := Proof.Sha3.AArch64.Instances.finalize_sha3_384 v }
    _ (Scrub.finalizeOk hashSha3_384 (64 + 672)) (Scrub.finalize_side v _ _)

/-- `finalize_sha3_384`, in its frame. -/
theorem finalize_sha3_384 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.finalize v.callee hashSha3_384.rate hashSha3_384.len)
      (finalizeContract abi hashSha3_384 (64 + 672 + 16)) 0 :=
  AArch64.framed_ok .abi (finalize_sha3_384.body v) (by unfold Impl.Sha3.AArch64.Fn.finalize.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.finalize_side v _ _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.finalizeOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `update_sha3_512`, before the function is put in its frame. -/
theorem update_sha3_512.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update.body v.callee hashSha3_512.rate)
      (updateContract abi hashSha3_512.rate 704) 64 :=
  verifiedScrubbedAll (api := updateSha3_512Api)
    { code := Impl.Sha3.AArch64.Instances.absorb v.callee hashSha3_512.rate,
      verified := Proof.Sha3.AArch64.Instances.absorb_sha3_512 v }
    _ (Scrub.absorbOk _ 704) (Scrub.update_side v _)

/-- `update_sha3_512`, in its frame. -/
theorem update_sha3_512 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update v.callee hashSha3_512.rate)
      (updateContract abi hashSha3_512.rate (704 + 16)) 64 :=
  AArch64.framed_ok .abi (update_sha3_512.body v) (by unfold Impl.Sha3.AArch64.Fn.update.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.update_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.absorbOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `finalize_sha3_512`, before the function is put in its frame. -/
theorem finalize_sha3_512.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.finalize.body v.callee hashSha3_512.rate hashSha3_512.len)
      (finalizeContract abi hashSha3_512 (64 + 672)) 0 :=
  verifiedScrubbedAll (api := finalizeSha3_512Api)
    { code := Impl.Sha3.AArch64.Instances.finalize v.callee hashSha3_512.rate hashSha3_512.len,
      verified := Proof.Sha3.AArch64.Instances.finalize_sha3_512 v }
    _ (Scrub.finalizeOk hashSha3_512 (64 + 672)) (Scrub.finalize_side v _ _)

/-- `finalize_sha3_512`, in its frame. -/
theorem finalize_sha3_512 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.finalize v.callee hashSha3_512.rate hashSha3_512.len)
      (finalizeContract abi hashSha3_512 (64 + 672 + 16)) 0 :=
  AArch64.framed_ok .abi (finalize_sha3_512.body v) (by unfold Impl.Sha3.AArch64.Fn.finalize.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.finalize_side v _ _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.finalizeOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `update_shake128`, before the function is put in its frame. -/
theorem update_shake128.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update.body v.callee xofShake128.rate)
      (updateContract abi xofShake128.rate 704) 64 :=
  verifiedScrubbedAll (api := updateShake128Api)
    { code := Impl.Sha3.AArch64.Instances.absorb v.callee xofShake128.rate,
      verified := Proof.Sha3.AArch64.Instances.absorb_shake128 v }
    _ (Scrub.absorbOk _ 704) (Scrub.update_side v _)

/-- `update_shake128`, in its frame. -/
theorem update_shake128 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.update v.callee xofShake128.rate)
      (updateContract abi xofShake128.rate (704 + 16)) 64 :=
  AArch64.framed_ok .abi (update_shake128.body v) (by unfold Impl.Sha3.AArch64.Fn.update.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.update_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.absorbOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `finalize_shake128`, before the function is put in its frame. -/
theorem finalize_shake128.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.xofFinalize.body v.callee xofShake128.rate)
      (xofFinalizeContract abi xofShake128 (64 + 640)) 0 :=
  verifiedScrubbedAll (api := finalizeShake128Api)
    { code := Impl.Sha3.AArch64.Instances.xofFinalize v.callee xofShake128.rate,
      verified := Proof.Sha3.AArch64.Instances.finalize_shake128 v }
    _ (Scrub.xofFinalizeOk xofShake128 (64 + 640)) (Scrub.xofFinalize_side v _)

/-- `finalize_shake128`, in its frame. -/
theorem finalize_shake128 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.xofFinalize v.callee xofShake128.rate)
      (xofFinalizeContract abi xofShake128 (64 + 640 + 16)) 0 :=
  AArch64.framed_ok .abi (finalize_shake128.body v) (by unfold Impl.Sha3.AArch64.Fn.xofFinalize.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.xofFinalize_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.xofFinalizeOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `squeeze_shake128`, before the function is put in its frame. -/
theorem squeeze_shake128.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.xofSqueeze.body v.callee xofShake128.rate)
      (xofSqueezeContract abi xofShake128 (64 + 640)) 64 :=
  verifiedScrubbedAll (api := squeezeShake128Api)
    { code := Impl.Sha3.AArch64.Instances.xofSqueeze v.callee xofShake128.rate,
      verified := Proof.Sha3.AArch64.Instances.squeeze_shake128 v }
    _ (Scrub.xofSqueezeOk xofShake128 (64 + 640)) (Scrub.xofSqueeze_side v _)

/-- `squeeze_shake128`, in its frame. -/
theorem squeeze_shake128 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.xofSqueeze v.callee xofShake128.rate)
      (xofSqueezeContract abi xofShake128 (64 + 640 + 16)) 64 :=
  AArch64.framed_ok .abi (squeeze_shake128.body v) (by unfold Impl.Sha3.AArch64.Fn.xofSqueeze.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.xofSqueeze_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.xofSqueezeOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `finalize_shake256`, before the function is put in its frame. -/
theorem finalize_shake256.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.xofFinalize.body v.callee xofShake256.rate)
      (xofFinalizeContract abi xofShake256 (64 + 640)) 0 :=
  verifiedScrubbedAll (api := finalizeShake256Api)
    { code := Impl.Sha3.AArch64.Instances.xofFinalize v.callee xofShake256.rate,
      verified := Proof.Sha3.AArch64.Instances.finalize_shake256 v }
    _ (Scrub.xofFinalizeOk xofShake256 (64 + 640)) (Scrub.xofFinalize_side v _)

/-- `finalize_shake256`, in its frame. -/
theorem finalize_shake256 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.xofFinalize v.callee xofShake256.rate)
      (xofFinalizeContract abi xofShake256 (64 + 640 + 16)) 0 :=
  AArch64.framed_ok .abi (finalize_shake256.body v) (by unfold Impl.Sha3.AArch64.Fn.xofFinalize.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.xofFinalize_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.xofFinalizeOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

/-- `squeeze_shake256`, before the function is put in its frame. -/
theorem squeeze_shake256.body (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.xofSqueeze.body v.callee xofShake256.rate)
      (xofSqueezeContract abi xofShake256 (64 + 640)) 64 :=
  verifiedScrubbedAll (api := squeezeShake256Api)
    { code := Impl.Sha3.AArch64.Instances.xofSqueeze v.callee xofShake256.rate,
      verified := Proof.Sha3.AArch64.Instances.squeeze_shake256 v }
    _ (Scrub.xofSqueezeOk xofShake256 (64 + 640)) (Scrub.xofSqueeze_side v _)

/-- `squeeze_shake256`, in its frame. -/
theorem squeeze_shake256 (v : Permutation) :
    VerifiedScrubbed target (Impl.Sha3.AArch64.Fn.xofSqueeze v.callee xofShake256.rate)
      (xofSqueezeContract abi xofShake256 (64 + 640 + 16)) 64 :=
  AArch64.framed_ok .abi (squeeze_shake256.body v) (by unfold Impl.Sha3.AArch64.Fn.xofSqueeze.body; exact AArch64.noIcall_scrubAll (AArch64.noIcall_of_scrubSide (Scrub.xofSqueeze_side v _))) (by decide)
    (by decide) (Proof.Sha3.AArch64.Scrub.xofSqueezeOk _ _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (Nat.le_of_ble_eq_true rfl))

end VG.Proof.Sha3.AArch64.Fn
