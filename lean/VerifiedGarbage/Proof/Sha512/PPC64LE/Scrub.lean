module

public import VerifiedGarbage.Impl.Hmac.Stream.PPC64LE.Fn
public import VerifiedGarbage.Impl.Sha512.PPC64LE.Fn
public import VerifiedGarbage.Impl.Sha512.PPC64LE.Stream
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha384
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512_224
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512_256
public import VerifiedGarbage.Proof.MdStream.DigestScratch
public import VerifiedGarbage.Proof.Sha512.Contract
public import VerifiedGarbage.Proof.Sha512.Digest
public import VerifiedGarbage.Proof.Sha512.PPC64LE.Compress
public import VerifiedGarbage.Proof.Sha512.PPC64LE.Contract
public import VerifiedGarbage.Proof.Sha512.PPC64LE.Stream.Md
public import VerifiedGarbage.Proof.Sha512.PPC64LE.Stream.Init
public import VerifiedGarbage.Proof.Sha512.Scratch
public import VerifiedGarbage.Spec.Sha512
public import VerifiedGarbage.Spec.Sha512.Contract
public import VerifiedGarbage.TCB.Artifact
import VerifiedGarbage.Proof.Framework.Lit
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub


/-!
# Sha512 on PPC64LE: the shared contracts

Untrusted: everything here is checked by Lean. The proofs are written against
per-target contracts (`Proof/Sha512/PPC64LE/Contract.lean`); these theorems move
them to the shared contracts of `Spec/Sha512/Contract.lean`, which the
artifacts are emitted with.

The shared contracts give the functions more scratch than these ones use (1328
bytes for `compress`, 1376 for `update` and `finalize`, sized for the x86-64
AVX2 compression function): the per-target contracts are first widened to
that scratch (`Verified.widen`, the same code running with the same trace and
result), then moved to the shared ones: `update` and `finalize` (as opposed
to `updateScratch` and `finalizeScratch`, which other code calls) run in a
frame that allocates it (`Verified.stackScratch`).
-/

@[expose] public section

namespace VG.Proof.Sha512.PPC64LE.Shared

open _root_.VG.PPC64LE

/-- `updatePPC64LE` with 1376 bytes of scratch. -/
def updateWide : Contract PPC64LE.isa :=
  { Proof.Sha512.updatePPC64LE with
    pre := fun s =>
      let state : Region := ⟨s.gpr .r3, 192⟩
      let data : Region := ⟨s.gpr .r5, (s.gpr .r6).toNat⟩
      let scratch : Region := ⟨s.gpr .r7, 1376⟩
      let stack : Region := ⟨s.sp - 48, 48⟩
      s.rd = [data] ∧ s.wr = [state, scratch] ∧
      state.Disjoint scratch ∧ data.Disjoint state ∧ data.Disjoint scratch ∧
      48 ≤ s.sp.toNat ∧ stack.Disjoint state ∧ stack.Disjoint data ∧ stack.Disjoint scratch }

/-- `finalizePPC64LE` with 1376 bytes of scratch. -/
def finalizeWide : Contract PPC64LE.isa :=
  { Proof.Sha512.finalizePPC64LE with
    pre := fun s =>
      let state : Region := ⟨s.gpr .r3, 192⟩
      let out : Region := ⟨s.gpr .r5, 64⟩
      let scratch : Region := ⟨s.gpr .r6, 1376⟩
      let stack : Region := ⟨s.sp - 48, 48⟩
      s.rd = [] ∧ s.wr = [state, out, scratch] ∧
      state.Disjoint out ∧ state.Disjoint scratch ∧ out.Disjoint scratch ∧
      48 ≤ s.sp.toNat ∧ stack.Disjoint state ∧ stack.Disjoint out ∧ stack.Disjoint scratch }

theorem pfx {a : Addr} {m n : Nat} (h : Nat.ble m n = true) : Region.Prefix ⟨a, m⟩ ⟨a, n⟩ :=
  ⟨rfl, Nat.le_of_ble_eq_true h⟩
theorem sub224 (a : Addr) : Region.Sub ⟨a, 224⟩ ⟨a, 1376⟩ := Region.sub_prefix (by decide)

theorem updateWide_verified (hsat : ∃ s, updateWide.pre s) :
    Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.update updateWide :=
  Verified.widen Proof.Sha512.PPC64LE.Stream.Update.update_verified
    (fun s => [⟨s.gpr .r3, 192⟩, ⟨s.gpr .r7, 224⟩])
    (fun _ ⟨h₁, _, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ =>
      ⟨h₁, rfl, h₃.sub_right (sub224 _), h₄, h₅.sub_right (sub224 _), h₆, h₇, h₈, h₉.sub_right (sub224 _)⟩)
    (fun _ ⟨_, h₂, _⟩ => h₂ ▸ .cons (pfx rfl) (.cons (pfx rfl) .nil))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) hsat

theorem finalizeWide_verified (hsat : ∃ s, finalizeWide.pre s) :
    Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.finalize finalizeWide :=
  Verified.widen Proof.Sha512.PPC64LE.Stream.Finalize.finalize_verified
    (fun s => [⟨s.gpr .r3, 192⟩, ⟨s.gpr .r5, 64⟩, ⟨s.gpr .r6, 224⟩])
    (fun _ ⟨h₁, _, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ =>
      ⟨h₁, rfl, h₃, h₄.sub_right (sub224 _), h₅.sub_right (sub224 _), h₆, h₇, h₈, h₉.sub_right (sub224 _)⟩)
    (fun _ ⟨_, h₂, _⟩ => h₂ ▸ .cons (pfx rfl) (.cons (pfx rfl)
      (.cons (pfx rfl) .nil)))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) hsat

/-- A state satisfying `updateWide.pre`. -/
def updateSat : State :=
  { Proof.Sha512.PPC64LE.Stream.Update.sat with wr := [⟨0x1000, 192⟩, ⟨0x3000, 1376⟩] }

/-- A state satisfying `finalizeWide.pre`. -/
def finalizeSat : State :=
  { Proof.Sha512.PPC64LE.Stream.Finalize.sat with
    wr := [⟨0x1000, 192⟩, ⟨0x2000, 64⟩, ⟨0x3000, 1376⟩] }

theorem init (iv : Spec.Sha512.HashValue) :
    Verified PPC64LE.target (Impl.Sha512.PPC64LE.Stream.init iv) (Spec.Sha512.initContract PPC64LE.abi iv) :=
  (Proof.Sha512.PPC64LE.Stream.init_verified iv).of_implies (by
    contract_implies [Spec.Sha512.initContract, Spec.Sha512.initSig, Proof.Sha512.initPPC64LE,
      PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Sha512.PPC64LE.Stream.initSat] using Proof.Sha512.PPC64LE.Stream.initSat)

theorem updateScratch : Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.update
    (Proof.Sha512.updateScratchContract PPC64LE.abi 48) := by
  have hi : updateWide.Implies (Proof.Sha512.updateScratchContract PPC64LE.abi 48) := by
    contract_implies [Proof.Sha512.updateScratchContract, Proof.Sha512.updateScratchSig, updateWide,
      Proof.Sha512.updatePPC64LE, PPC64LE.abi, PPC64LE.argRegs]
      [updateSat, Proof.Sha512.PPC64LE.Stream.Update.sat,
        MdStream.PPC64LE.Update.sat, Impl.Sha512.PPC64LE.mdParams] using updateSat
  exact (updateWide_verified hi.sat_left).of_implies hi

theorem finalizeScratch : Verified PPC64LE.target Impl.Sha512.PPC64LE.Stream.finalize
    (Proof.Sha512.finalizeScratchContract PPC64LE.abi 48) := by
  have hi : finalizeWide.Implies (Proof.Sha512.finalizeScratchContract PPC64LE.abi 48) := by
    contract_implies [Proof.Sha512.finalizeScratchContract, Proof.Sha512.finalizeScratchSig,
      finalizeWide,
      Proof.Sha512.finalizePPC64LE, PPC64LE.abi, PPC64LE.argRegs]
      [finalizeSat, Proof.Sha512.PPC64LE.Stream.Finalize.sat,
        MdStream.PPC64LE.Finalize.satD, Impl.Sha512.PPC64LE.mdParams] using finalizeSat
  exact (finalizeWide_verified hi.sat_left).of_implies hi

/-- `update`: `updateScratch` with its working space in a frame of its own. -/
theorem update : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r7 Impl.Sha512.PPC64LE.Stream.update)
    (Spec.Sha512.updateContract PPC64LE.abi (48 + 1408)) :=
  PPC64LE.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 172) (stack := 48) (bytes := 1408)
    updateScratch (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sha512.updatePost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Sha512.updatePostOut_local _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-- `finalize`: `finalizeScratch` with its working space in a frame of its own. -/
theorem finalize : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize)
    (Spec.Sha512.finalizeContract PPC64LE.abi (48 + 1408)) :=
  PPC64LE.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 172) (stack := 48) (bytes := 1408)
    finalizeScratch (by decide) (by decide)
    (fun _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sha512.finalizePost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Sha512.finalizePostOut_local _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-! ## The truncated digests

`finalize384`, `finalize512_256` and `finalize512_224` write the first 48,
32 and 28 bytes of the final hash value (`finalizeDPPC64LE`); for the
algorithm's initial hash value, that is its digest. Widened to the shared
scratch and with their working space in a frame of their own, they are
`Spec.Sha512.finalizeDigestContract`. -/

/-- `finalizeDPPC64LE D` with 1376 bytes of scratch, for the `D`-byte `digest`
of the messages hashed from `iv`. -/
def finalizeDigestWide (iv : Spec.Sha512.HashValue) (D : Nat) (digest : List Byte → List Byte) :
    Contract PPC64LE.isa where
  pre s :=
    let state : Region := ⟨s.gpr .r3, 192⟩
    let out : Region := ⟨s.gpr .r5, D⟩
    let scratch : Region := ⟨s.gpr .r6, 1376⟩
    let stack : Region := ⟨s.sp - 48, 48⟩
    s.rd = [] ∧ s.wr = [state, out, scratch] ∧
    state.Disjoint out ∧ state.Disjoint scratch ∧ out.Disjoint scratch ∧
    48 ≤ s.sp.toNat ∧ stack.Disjoint state ∧ stack.Disjoint out ∧ stack.Disjoint scratch
  post s s' := ∀ m, Spec.Sha512.Repr iv s.mem (s.gpr .r3) m → m.length < 2 ^ 64 →
    s.gpr .r4 = BitVec.ofNat 64 m.length → Spec.Sha512.bytesAt s'.mem (s.gpr .r5) D = digest m
  pub s₁ s₂ :=
    s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.sp = s₂.sp

theorem finalizeDigestWide_of {code : Prog isa} {D : Nat} {iv : Spec.Sha512.HashValue}
    {digest : List Byte → List Byte} (hv : Verified PPC64LE.target code (Proof.Sha512.finalizeDPPC64LE D))
    (hdg : ∀ m, (Spec.Sha512.finalHash iv m).take D = digest m)
    (hsat : ∃ s, (finalizeDigestWide iv D digest).pre s) :
    Verified PPC64LE.target code (finalizeDigestWide iv D digest) :=
  Verified.widen hv
    (fun s => [⟨s.gpr .r3, 192⟩, ⟨s.gpr .r5, D⟩, ⟨s.gpr .r6, 224⟩])
    (fun _ ⟨h₁, _, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ =>
      ⟨h₁, rfl, h₃, h₄.sub_right (sub224 _), h₅.sub_right (sub224 _), h₆, h₇, h₈, h₉.sub_right (sub224 _)⟩)
    (fun _ ⟨_, h₂, _⟩ => h₂ ▸ .cons (pfx rfl) (.cons ⟨rfl, Nat.le_refl _⟩ (.cons (pfx rfl) .nil)))
    (fun _ _ _ h m hr hl hc => (h iv m hr hl hc).trans (hdg m)) (fun _ _ _ _ h => h) hsat

/-- A state satisfying `finalizeDigestWide.pre`. -/
def finalizeDigestSat (D : Nat) : State :=
  { Proof.Sha512.PPC64LE.Stream.Finalize.sat with
    wr := [⟨0x1000, 192⟩, ⟨0x2000, D⟩, ⟨0x3000, 1376⟩] }

theorem finalizeDigestScratchImplies48 (iv : Spec.Sha512.HashValue) (digest : List Byte → List Byte) :
    (finalizeDigestWide iv 48 digest).Implies (Proof.Sha512.finalizeDigestScratchContract PPC64LE.abi iv 48 digest 48) := by
  contract_implies [Proof.Sha512.finalizeDigestScratchContract, Proof.Sha512.finalizeDigestScratchSig,
    Spec.Sha512.finalizeDigestPost, finalizeDigestWide, PPC64LE.abi, PPC64LE.argRegs]
    [finalizeDigestSat, Proof.Sha512.PPC64LE.Stream.Finalize.sat,
      MdStream.PPC64LE.Finalize.satD, Impl.Sha512.PPC64LE.mdParams] using finalizeDigestSat 48

theorem finalizeDigestScratchImplies32 (iv : Spec.Sha512.HashValue) (digest : List Byte → List Byte) :
    (finalizeDigestWide iv 32 digest).Implies (Proof.Sha512.finalizeDigestScratchContract PPC64LE.abi iv 32 digest 48) := by
  contract_implies [Proof.Sha512.finalizeDigestScratchContract, Proof.Sha512.finalizeDigestScratchSig,
    Spec.Sha512.finalizeDigestPost, finalizeDigestWide, PPC64LE.abi, PPC64LE.argRegs]
    [finalizeDigestSat, Proof.Sha512.PPC64LE.Stream.Finalize.sat,
      MdStream.PPC64LE.Finalize.satD, Impl.Sha512.PPC64LE.mdParams] using finalizeDigestSat 32

theorem finalizeDigestScratchImplies28 (iv : Spec.Sha512.HashValue) (digest : List Byte → List Byte) :
    (finalizeDigestWide iv 28 digest).Implies (Proof.Sha512.finalizeDigestScratchContract PPC64LE.abi iv 28 digest 48) := by
  contract_implies [Proof.Sha512.finalizeDigestScratchContract, Proof.Sha512.finalizeDigestScratchSig,
    Spec.Sha512.finalizeDigestPost, finalizeDigestWide, PPC64LE.abi, PPC64LE.argRegs]
    [finalizeDigestSat, Proof.Sha512.PPC64LE.Stream.Finalize.sat,
      MdStream.PPC64LE.Finalize.satD, Impl.Sha512.PPC64LE.mdParams] using finalizeDigestSat 28

theorem finalizeDigestScratchImplies (iv : Spec.Sha512.HashValue) (digest : List Byte → List Byte) {D : Nat}
    (hD : D = 48 ∨ D = 32 ∨ D = 28) :
    (finalizeDigestWide iv D digest).Implies (Proof.Sha512.finalizeDigestScratchContract PPC64LE.abi iv D digest 48) := by
  rcases hD with rfl | rfl | rfl
  exacts [finalizeDigestScratchImplies48 iv digest, finalizeDigestScratchImplies32 iv digest,
    finalizeDigestScratchImplies28 iv digest]

/-- A truncated digest's `finalize`, with its working space in a frame of its own. -/
theorem finalizeDigest_of {code : Prog isa} {D : Nat} {iv : Spec.Sha512.HashValue}
    {digest : List Byte → List Byte} (hD : D = 48 ∨ D = 32 ∨ D = 28)
    (hv : Verified PPC64LE.target code (Proof.Sha512.finalizeDPPC64LE D))
    (hdg : ∀ m, (Spec.Sha512.finalHash iv m).take D = digest m) :
    Verified PPC64LE.target (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 code)
      (Spec.Sha512.finalizeDigestContract PPC64LE.abi iv D digest (48 + 1408)) := by
  have hi := finalizeDigestScratchImplies iv digest hD
  have h := (finalizeDigestWide_of hv hdg hi.sat_left).of_implies hi
  rcases hD with rfl | rfl | rfl <;>
  exact PPC64LE.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 172) (stack := 48) (bytes := 1408)
    h (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sha512.finalizeDigestPost_local _ _ _ _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Sha512.finalizeDigestPostOut_local _ _ _ _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

theorem finalize384 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize384)
    (Spec.Sha512.finalizeDigestContract PPC64LE.abi Spec.Sha512.H0_384 48 Spec.Sha512.sha384 (48 + 1408)) :=
  finalizeDigest_of (.inl rfl) Proof.Sha512.PPC64LE.Stream.Finalize.finalize384_verified fun _ => rfl

theorem finalize512_256 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize512_256)
    (Spec.Sha512.finalizeDigestContract PPC64LE.abi Spec.Sha512.H0_512_256 32 Spec.Sha512.sha512_256
      (48 + 1408)) :=
  finalizeDigest_of (.inr (.inl rfl)) Proof.Sha512.PPC64LE.Stream.Finalize.finalize512_256_verified fun _ => rfl

theorem finalize512_224 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize512_224)
    (Spec.Sha512.finalizeDigestContract PPC64LE.abi Spec.Sha512.H0_512_224 28 Spec.Sha512.sha512_224
      (48 + 1408)) :=
  finalizeDigest_of (.inr (.inr rfl)) Proof.Sha512.PPC64LE.Stream.Finalize.finalize512_224_verified fun _ => rfl

end VG.Proof.Sha512.PPC64LE.Shared

end

/-!
# SHA-384, SHA-512, SHA-512/224 and SHA-512/256 on PPC64LE, without secret residue

The streaming functions with frames and the one-shot digests, followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers and the stack their frames used. Their postconditions
read the memory on return only within their buffers. HMAC, PBKDF2 and the
other functions built on the hash call their code as internal functions of
their own (`*_scratch`), not these. The `init` functions read no memory, and
need no clearing (`Proof/Sha512/PPC64LE/Stream/Init.lean`).
-/

@[expose] public section

namespace VG.Proof.Sha512.PPC64LE

open VG.PPC64LE VG.PPC64LE.Scrub

/-- `vg_sha512_update` as emitted (`Impl.Sha512.PPC64LE.Fn.update`) meets its
contract in constant time and returns without secret residue. -/
theorem update_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.update
      (Spec.Sha512.updateContract PPC64LE.abi (48 + 1408 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.updateApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 1408 .r7 Impl.Sha512.PPC64LE.Stream.update
      verified := Shared.update }
    1456 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sha512.updatePostOut_local 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha512_finalize` as emitted (`Impl.Sha512.PPC64LE.Fn.finalize`) meets its
contract in constant time and returns without secret residue. -/
theorem finalize_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.finalize
      (Spec.Sha512.finalizeContract PPC64LE.abi (48 + 1408 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.finalizeApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize
      verified := Shared.finalize }
    1456 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sha512.finalizePostOut_local 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha384_finalize` as emitted (`Impl.Sha512.PPC64LE.Fn.finalize384`) meets
its contract in constant time and returns without secret residue. -/
theorem finalize384_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.finalize384
      (Spec.Sha512.finalizeDigestContract PPC64LE.abi Spec.Sha512.H0_384 48 Spec.Sha512.sha384 (48 + 1408 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.finalize384Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize384
      verified := Shared.finalize384 }
    1456 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sha512.finalizeDigestPostOut_local Spec.Sha512.H0_384 48 Spec.Sha512.sha384 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha512_224_finalize` as emitted (`Impl.Sha512.PPC64LE.Fn.finalize512_224`)
meets its contract in constant time and returns without secret residue. -/
theorem finalize512_224_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.finalize512_224
      (Spec.Sha512.finalizeDigestContract PPC64LE.abi Spec.Sha512.H0_512_224 28 Spec.Sha512.sha512_224 (48 + 1408 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.finalize512_224Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize512_224
      verified := Shared.finalize512_224 }
    1456 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sha512.finalizeDigestPostOut_local Spec.Sha512.H0_512_224 28 Spec.Sha512.sha512_224 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha512_256_finalize` as emitted (`Impl.Sha512.PPC64LE.Fn.finalize512_256`)
meets its contract in constant time and returns without secret residue. -/
theorem finalize512_256_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.finalize512_256
      (Spec.Sha512.finalizeDigestContract PPC64LE.abi Spec.Sha512.H0_512_256 32 Spec.Sha512.sha512_256 (48 + 1408 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.finalize512_256Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 1408 .r6 Impl.Sha512.PPC64LE.Stream.finalize512_256
      verified := Shared.finalize512_256 }
    1456 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sha512.finalizeDigestPostOut_local Spec.Sha512.H0_512_256 32 Spec.Sha512.sha512_256 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha384_digest` as emitted (`Impl.Sha512.PPC64LE.Fn.digest384`) meets its
contract in constant time and returns without secret residue. -/
theorem digest384_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.digest384
      (Spec.Sha512.digestContract PPC64LE.abi 48 Spec.Sha512.sha384 (96 + Impl.MdStream.PPC64LE.Digest.frameBytes Impl.Hmac.Stream.PPC64LE.sha384Hash + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.digest384Api) {
      code := Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha384Hash
      verified := Proof.Hmac.Stream.PPC64LE.Sha384.digest }
    704 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.MdStream.Digest.digestPostOut_local 48 Spec.Sha512.sha384 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha512_digest` as emitted (`Impl.Sha512.PPC64LE.Fn.digest512`) meets its
contract in constant time and returns without secret residue. -/
theorem digest512_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.digest512
      (Spec.Sha512.digestContract PPC64LE.abi 64 Spec.Sha512.sha512 (96 + Impl.MdStream.PPC64LE.Digest.frameBytes Impl.Hmac.Stream.PPC64LE.sha512Hash + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.digest512Api) {
      code := Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha512Hash
      verified := Proof.Hmac.Stream.PPC64LE.Sha512.digest }
    704 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.MdStream.Digest.digestPostOut_local 64 Spec.Sha512.sha512 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha512_224_digest` as emitted (`Impl.Sha512.PPC64LE.Fn.digest512_224`) meets its
contract in constant time and returns without secret residue. -/
theorem digest512_224_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.digest512_224
      (Spec.Sha512.digestContract PPC64LE.abi 28 Spec.Sha512.sha512_224 (96 + Impl.MdStream.PPC64LE.Digest.frameBytes Impl.Hmac.Stream.PPC64LE.sha512_224Hash + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.digest512_224Api) {
      code := Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha512_224Hash
      verified := Proof.Hmac.Stream.PPC64LE.Sha512_224.digest }
    704 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.MdStream.Digest.digestPostOut_local 28 Spec.Sha512.sha512_224 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha512_256_digest` as emitted (`Impl.Sha512.PPC64LE.Fn.digest512_256`) meets its
contract in constant time and returns without secret residue. -/
theorem digest512_256_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha512.PPC64LE.Fn.digest512_256
      (Spec.Sha512.digestContract PPC64LE.abi 32 Spec.Sha512.sha512_256 (96 + Impl.MdStream.PPC64LE.Digest.frameBytes Impl.Hmac.Stream.PPC64LE.sha512_256Hash + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha512.digest512_256Api) {
      code := Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha512_256Hash
      verified := Proof.Hmac.Stream.PPC64LE.Sha512_256.digest }
    704 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.MdStream.Digest.digestPostOut_local 32 Spec.Sha512.sha512_256 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- SHA-512's `init` from the initial hash value `iv` needs no cleanup: it reads no memory, so what it leaves is a function of its
arguments. It meets its contract in constant time and returns without secret residue. -/
theorem init_scrubbed (iv : Spec.Sha512.HashValue) :
    VerifiedScrubbed PPC64LE.target (Impl.Sha512.PPC64LE.Stream.init iv)
      (Spec.Sha512.initContract PPC64LE.abi iv) 0 :=
  ⟨Proof.Sha512.PPC64LE.Shared.init iv, Proof.Sha512.PPC64LE.Stream.init_noResidue _ _ _, (fun _ _ _ h => by cases h),
    Code.fpSafe_of_forall (fun _ => rfl) _⟩

end VG.Proof.Sha512.PPC64LE
