module

public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Md5.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Impl.Md5.X86.Stream
public import VerifiedGarbage.Impl.StackScratch.X86
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Md5.Contract
public import VerifiedGarbage.Proof.Md5.X86.Lit
public import VerifiedGarbage.Proof.Md5.X86.Stream.Md
public import VerifiedGarbage.Spec.Md5.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.StackScratch
import VerifiedGarbage.Proof.Md5.PostOut
import VerifiedGarbage.Proof.Md5.Scratch
import VerifiedGarbage.Proof.Md5.X86.Compress
meta import VerifiedGarbage.Impl.Md5.X86.Stream
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Md5.PostOut
meta import VerifiedGarbage.Proof.Md5.X86.Lit
meta import VerifiedGarbage.Spec.Md5.Contract
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-!
# MD5 on x86: the shared contracts

The proofs are written against per-target contracts
(`Proof/Md5/X86/Contract.lean`); these theorems move them to the shared
contracts of `Spec/Md5/Contract.lean`, which the artifacts are emitted with.

The shared contract of `update` lets it write its arguments: the per-target
contract, under which it only reads them, is first widened to writable
arguments (`Verified.narrowTo`, the same code running with the same trace
and result), then moved to the shared one. `update` and `finalize` call the
compression function, using the 20 bytes of stack below the return address.

`update` and `finalize` keep their working space in a frame of their own:
they are `updateScratch` and `finalizeScratch` (the shared contracts with
the working space as an argument, which HMAC's and PBKDF2's code calls) run
in a frame that allocates it (`Verified.stackScratch`).
-/

@[expose] public section

namespace VG.Proof.Md5.X86.Shared

open _root_.VG.X86

/-- `updateX86` with its arguments writable. -/
def updateWide : Contract X86.isa :=
  { Proof.Md5.updateX86 with
    pre := fun s =>
      let state : Region := ⟨(arg s 0).setWidth 64, 80⟩
      let data : Region := ⟨(arg s 3).setWidth 64, (arg s 4).toNat⟩
      let scratch : Region := ⟨(arg s 5).setWidth 64, 112⟩
      let args : Region := ⟨argAddr s 0, 24⟩
      let ret : Region := ⟨(s.gpr .esp).setWidth 64, 4⟩
      let stack : Region := ⟨(s.gpr .esp).setWidth 64 - 20, 20⟩
      s.rd = [data] ∧ s.wr = [state, scratch, args] ∧
      state.Disjoint scratch ∧ args.Disjoint state ∧ args.Disjoint scratch ∧
      data.Disjoint state ∧ data.Disjoint scratch ∧
      ret.Disjoint state ∧ ret.Disjoint scratch ∧ stack.Disjoint state ∧ stack.Disjoint scratch ∧
      stack.Disjoint data ∧
      (arg s 0).toNat + 80 ≤ 2 ^ 32 ∧ (arg s 3).toNat + (arg s 4).toNat ≤ 2 ^ 32 ∧
      (arg s 5).toNat + 112 ≤ 2 ^ 32 ∧ 20 ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 28 ≤ 2 ^ 32 }

/-- Rewrites the per-target contracts at a narrowed state (`arg` does not
unfold cheaply). -/
tactic_template "narrow" : tactic =>
  `(tactic| simp only [Proof.Md5.updateX86, updateWide, VG.X86.arg_withRegions, VG.X86.argAddr_withRegions,
                     State.withRegions_gpr, State.withRegions_mem, State.withRegions_rd, State.withRegions_wr])

/-- `narrow` at a location. -/
tactic_template "narrow" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [Proof.Md5.updateX86, updateWide, VG.X86.arg_withRegions, VG.X86.argAddr_withRegions,
                     State.withRegions_gpr, State.withRegions_mem, State.withRegions_rd, State.withRegions_wr] $loc)

/-- `update` only reads its arguments. -/
theorem updateWide_verified (hsat : ∃ s, updateWide.pre s) :
    Verified X86.target Impl.Md5.X86.Stream.update updateWide :=
  Verified.narrowTo Proof.Md5.X86.Stream.Update.update_verified
    (fun s => [⟨(arg s 3).setWidth 64, (arg s 4).toNat⟩, ⟨argAddr s 0, 24⟩])
    (fun s => [⟨(arg s 0).setWidth 64, 80⟩, ⟨(arg s 5).setWidth 64, 112⟩])
    (fun _ h => by
      obtain ⟨_, _, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇⟩ := h
      narrow
      exact ⟨trivial, trivial, h₃, h₆, h₇, h₄, h₅, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇⟩)
    (fun _ h => by
      obtain ⟨h₁, h₂, _⟩ := h
      rw [h₁, h₂]
      refine Covers.of_sub fun r hr => ?_
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), 0, by simp, by simp⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_singleton_self _))), 0, by simp, by simp⟩
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self, 0, by simp, by simp⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), 0, by simp,
          by simp⟩)
    (fun _ h => by
      obtain ⟨_, h₂, _⟩ := h
      rw [h₂]
      refine Covers.of_sub fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_self, 0, by simp, by simp⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, 0, by simp, by simp⟩)
    (fun _ _ _ h => by narrow at h ⊢; exact h)
    (fun _ _ _ _ h => by narrow; exact h) hsat

/-- A state satisfying `updateWide.pre`. -/
def updateSat : State :=
  { Proof.Md5.X86.Stream.Update.sat with
    rd := [⟨0x2000, 0⟩], wr := [⟨0x1000, 80⟩, ⟨0x3000, 112⟩, ⟨0x5004, 24⟩] }

theorem init :
    Verified X86.target Impl.Md5.X86.Stream.init (Spec.Md5.initContract X86.abi) :=
  Proof.Md5.X86.Stream.init_verified.of_implies (by
    contract_implies [Spec.Md5.initContract, Spec.Md5.initSig, Proof.Md5.initX86,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
      [Proof.Md5.X86.Stream.initSat, Proof.Md5.X86.Stream.initSatMem, X86.arg, X86.argAddr, Mem.readW,
        Mem.read] using Proof.Md5.X86.Stream.initSat)

theorem updateWide_implies : updateWide.Implies (Proof.Md5.updateScratchContract X86.abi 20) := by
  contract_implies [Proof.Md5.updateScratchContract, Proof.Md5.updateScratchSig, updateWide,
    Proof.Md5.updateX86, Proof.Md5.countX86, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    [updateSat, Proof.Md5.X86.Stream.Update.sat, MdStream.X86.Update.sat, MdStream.X86.Update.sat₀,
      MdStream.X86.Update.satMem, X86.arg, X86.argAddr, Mem.readW, Mem.read] using updateSat

theorem updateScratch :
    Verified X86.target Impl.Md5.X86.Stream.update (Proof.Md5.updateScratchContract X86.abi 20) :=
  (updateWide_verified updateWide_implies.sat_left).of_implies updateWide_implies

theorem finalizeScratch :
    Verified X86.target Impl.Md5.X86.Stream.finalize (Proof.Md5.finalizeScratchContract X86.abi 20) :=
  Proof.Md5.X86.Stream.Finalize.finalize_verified.of_implies (by
    contract_implies [Proof.Md5.finalizeScratchContract, Proof.Md5.finalizeScratchSig,
      Proof.Md5.finalizeX86, Proof.Md5.countX86, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
      [Proof.Md5.X86.Stream.Finalize.sat, MdStream.X86.Finalize.sat, MdStream.X86.Finalize.sat₀,
        MdStream.X86.Finalize.satMem, Impl.Md5.X86.Stream.params, X86.arg, X86.argAddr, Mem.readW,
        Mem.read] using Proof.Md5.X86.Stream.Finalize.sat)

/-- A state satisfying `update`'s precondition. -/
def updateFrameSat : State :=
  { MdStream.X86.Update.sat₀ with rd := [⟨0x2000, 0⟩], wr := [⟨0x1000, 80⟩, ⟨0x5004, 20⟩] }

theorem update : Verified X86.target
    (Impl.StackScratch.X86.withStackScratch 140 5 Impl.Md5.X86.Stream.update)
    (Spec.Md5.updateContract X86.abi (20 + 140)) :=
  X86.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 14) (stack := 20) (bytes := 140)
    updateScratch (by decide) (by lit_decide) (by lit_decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Md5.updatePost_local _) (fun vs m m₁ m₂ r hl _ hb => Proof.Md5.updatePostOut_local _ vs m m₁ m₂ r hl hb)
    (by implies_sat [Spec.Md5.updateContract, Spec.Md5.updateSig, X86.abi, X86.argSlots, X86.argVal,
        X86.argBytes]
      [updateFrameSat, MdStream.X86.Update.sat₀, MdStream.X86.Update.satMem, X86.arg, X86.argAddr,
        Mem.readW, Mem.read] using updateFrameSat)

/-- A state satisfying `finalize`'s precondition. -/
def finalizeFrameSat : State :=
  { MdStream.X86.Finalize.sat₀ with wr := [⟨0x1000, 80⟩, ⟨0x2000, 16⟩, ⟨0x5004, 16⟩] }

theorem finalize : Verified X86.target
    (Impl.StackScratch.X86.withStackScratch 136 4 Impl.Md5.X86.Stream.finalize)
    (Spec.Md5.finalizeContract X86.abi (20 + 136)) :=
  X86.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 14) (stack := 20) (bytes := 136)
    finalizeScratch (by decide) (by lit_decide) (by lit_decide)
    (fun _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Md5.finalizePost_local _) (fun vs m m₁ m₂ r hl _ hb => Proof.Md5.finalizePostOut_local _ vs m m₁ m₂ r hl hb)
    (by implies_sat [Spec.Md5.finalizeContract, Spec.Md5.finalizeSig, X86.abi, X86.argSlots,
        X86.argVal, X86.argBytes]
      [finalizeFrameSat, MdStream.X86.Finalize.sat₀, MdStream.X86.Finalize.satMem, X86.arg,
        X86.argAddr, Mem.readW, Mem.read] using finalizeFrameSat)

end VG.Proof.Md5.X86.Shared

end

/-!
# MD5's streaming functions on x86 (32-bit), without secret residue

The functions as emitted (`Impl.Md5.X86.Fn`): `vg_md5_init`, which calls
nothing and has no frame, followed by the clearing of the registers a callee
may change (`X86.Scrub.verifiedScrubbed`); `vg_md5_update` and
`vg_md5_finalize`, whose working space is in a frame of their own, with the
stack they and the compression function use zeroed first
(`X86.Scrub.verifiedScrubbedAll`), given that their postconditions read the
memory on return only within the buffers (`Proof.Md5.PostOut`). HMAC-MD5 and
PBKDF2-HMAC-MD5 call `vg_md5_init`'s code as the internal `vg_md5_init_core`
(`Proof.Pbkdf2.Stream.X86.md5H`).
-/

@[expose] public section

namespace VG.Proof.Md5.X86.Scrub

open VG.Spec.Md5 VG.X86 VG.X86.Scrub

theorem updateOut (stack : Nat) : PostOut (updateContract X86.abi stack) (updateSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain (Proof.Md5.updatePost_out 32)

theorem finalizeOut (stack : Nat) : PostOut (finalizeContract X86.abi stack) (finalizeSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain (Proof.Md5.finalizePost_out 32)

/-- `vg_md5_init` as emitted (`Impl.Md5.X86.Fn.init`) meets its contract in constant
time and returns without secret residue. -/
theorem init_scrubbed : VerifiedScrubbed target Impl.Md5.X86.Fn.init (initContract X86.abi) 0 :=
  verifiedScrubbed (api := Spec.Md5.initApi) { code := Impl.Md5.X86.Stream.init, verified := Shared.init }

/-- `vg_md5_update` as emitted (`Impl.Md5.X86.Fn.update`) meets its contract in constant
time and returns without secret residue. -/
theorem update_scrubbed :
    VerifiedScrubbed target Impl.Md5.X86.Fn.update (updateContract X86.abi (20 + 140 + 32)) 0 :=
  framedWipedOf (Proof.Md5.update_local X86.abi) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.Md5.updateApi)
      { code := Impl.StackScratch.X86.withStackScratch 140 5 Impl.Md5.X86.Stream.update
        stack := 20 + 140
        verified := Shared.update }
      (updateOut _)

/-- `vg_md5_finalize` as emitted (`Impl.Md5.X86.Fn.finalize`) meets its contract in
constant time and returns without secret residue. -/
theorem finalize_scrubbed :
    VerifiedScrubbed target Impl.Md5.X86.Fn.finalize (finalizeContract X86.abi (20 + 136 + 32)) 0 :=
  framedWipedOf (Proof.Md5.finalize_local X86.abi) (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Spec.Md5.finalizeApi)
      { code := Impl.StackScratch.X86.withStackScratch 136 4 Impl.Md5.X86.Stream.finalize
        stack := 20 + 136
        verified := Shared.finalize }
      (finalizeOut _)

end VG.Proof.Md5.X86.Scrub
