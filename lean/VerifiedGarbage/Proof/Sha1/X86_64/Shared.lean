module

public import VerifiedGarbage.Impl.Sha1.X86_64.Stream
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
public import VerifiedGarbage.Proof.MdStream.X86_64.FinalizeCT
public import VerifiedGarbage.Proof.MdStream.X86_64.UpdateCT
public import VerifiedGarbage.Proof.Sha1.Contract
public import VerifiedGarbage.Proof.Sha1.Md
public import VerifiedGarbage.Proof.Sha1.X86_64.Compress
public import VerifiedGarbage.Spec.Sha1.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.MdStream.X86_64.Words
import VerifiedGarbage.Proof.Sha1.Scratch
import VerifiedGarbage.Proof.Sha1.Stream
import VerifiedGarbage.Proof.Sha1.X86_64.ShaNi.Compress
meta import VerifiedGarbage.Impl.Sha1.X86_64.Stream
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.MdStream.X86_64.FinalizeCT
meta import VerifiedGarbage.Proof.MdStream.X86_64.UpdateCT
meta import VerifiedGarbage.Proof.MdStream.X86_64.Words
meta import VerifiedGarbage.Proof.Sha1.Md
meta import VerifiedGarbage.Proof.Sha1.Stream
meta import VerifiedGarbage.Proof.Sha1.X86_64.Compress
meta import VerifiedGarbage.Proof.Sha1.X86_64.ShaNi.Compress

/-!
# Streaming SHA-1 on x86-64: `init`
-/

@[expose] public section

namespace VG.Proof.Sha1.X86_64.Stream

open VG VG.X86_64 VG.Impl.Sha1.X86_64.Stream
open VG.Impl.Sha1.X86_64 (at_)
open VG.Proof.Sha1.X86_64 (ea_at contains_offset' writeState stateAt_writeState)

/-! ## `init` -/

theorem init_eq : init = .block [
    .mov32 .rax (.imm 0x67452301), .store32 (at_ .rdi (4 * 0)) .rax,
    .mov32 .rax (.imm 0xefcdab89), .store32 (at_ .rdi (4 * 1)) .rax,
    .mov32 .rax (.imm 0x98badcfe), .store32 (at_ .rdi (4 * 2)) .rax,
    .mov32 .rax (.imm 0x10325476), .store32 (at_ .rdi (4 * 3)) .rax,
    .mov32 .rax (.imm 0xc3d2e1f0), .store32 (at_ .rdi (4 * 4)) .rax] := rfl

theorem init_post {s₀ : State}
    (hret : Region.Disjoint ⟨s₀.gpr .rsp, 8⟩ ⟨s₀.gpr .rdi, 84⟩) (g : Reg → BitVec 64)
    (hg : ∀ r, r ≠ .rax → g r = s₀.gpr r) :
    gprPreserved s₀ { s₀ with gpr := g, mem := writeState s₀.mem (s₀.gpr .rdi) Spec.Sha1.H0 } ∧
      Proof.Sha1.initX86_64.post s₀
        { s₀ with gpr := g, mem := writeState s₀.mem (s₀.gpr .rdi) Spec.Sha1.H0 } := by
  have hf : Frame [⟨s₀.gpr .rdi, 84⟩] s₀.mem (writeState s₀.mem (s₀.gpr .rdi) Spec.Sha1.H0) := by
    have c : ∀ k, k < 5 → (⟨s₀.gpr .rdi, 84⟩ : Region).Contains
        (s₀.gpr .rdi + BitVec.ofInt 64 ((4 * k : Nat) : Int)) (32 / 8) :=
      fun k hk => contains_offset' (by omega_using [hk]) (by omega_using [hk])
    simp only [writeState]
    refine ((((((Frame.refl _ _).writeW ?_ _ (c 0 ?_)).writeW ?_ _ (c 1 ?_)).writeW ?_ _
      (c 2 ?_)).writeW ?_ _ (c 3 ?_)).writeW ?_ _ (c 4 ?_)) <;> simp
  refine ⟨⟨fun r hr => hg r ?_, ?_⟩, Stream.repr_nil (stateAt_writeState _ _ _)⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact hf.readW (Region.contains_self _ _) (by simpa using hret) (by decide)

set_option simprocs false in
theorem init_correct {s₀ : State} (hp : Proof.Sha1.initX86_64.pre s₀) :
    WP isa init s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sha1.initX86_64.post s₀ s' := by
  obtain ⟨hrd, hwr, hret⟩ := hp
  have o : ∀ k, k < 5 → InRegions s₀.wr (s₀.gpr .rdi + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 :=
    fun k hk => ⟨⟨s₀.gpr .rdi, 84⟩, by simp [hwr], contains_offset' (by omega_using [hk]) (by omega_using [hk])⟩
  have o0 := o 0 (by omega_using []); have o1 := o 1 (by omega_using []); have o2 := o 2 (by omega_using [])
  have o3 := o 3 (by omega_using []); have o4 := o 4 (by omega_using [])
  rw [init_eq]
  apply WP.of_runBlock
  simp (config := {decide := true}) only [runBlock_cons, runStep_some,
    runBlock_nil, exec, readSrc32, isa, ea_at, State.store32,
    State.setReg32, State.setReg, o0, o1, o2, o3, o4, ite_true, ite_false,
    Option.map_some, Option.some.injEq, exists_eq_left']
  exact init_post hret _ fun r hr => by simp [hr]

/-- A state satisfying the precondition. -/
def initSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 84⟩]

theorem init_verified : Verified X86_64.target init Proof.Sha1.initX86_64 := by
  refine ⟨fun s hs => ?_, ?_, ⟨initSat, rfl, rfl, ?_⟩⟩
  · obtain ⟨t, s', he, h⟩ := init_correct hs
    exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he h.1, h.2⟩
  · refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) ?_ (by taint_decide)
    intro s₁ s₂ _ _ h
    exact Taint.agree_ofRegs fun r hr => by simp at hr; subst hr; exact h
  · exact Region.disjoint_of_sep (by decide)

end VG.Proof.Sha1.X86_64.Stream

end

/-! ### `Sha1.X86_64.Stream.Md`, which this module and modules that import it used -/

section

/-!
# Streaming SHA-1 on x86-64: `update` and `finalize`

`update` and `finalize` are the generic streaming code
(`Impl/MdStream/X86_64.lean`), so they are verified by the generic proofs
(`Proof/MdStream/X86_64/`) for SHA-1's instance (`Proof/Sha1/Md.lean`), for
any implementation `f` of the compression function (`CalleeOk`: `scalar_ok`,
`shani_ok`), given what SHA-1's own pieces do: its length field and digest
(`shape`) and that the taint analysis accepts its code between the calls
(`taints`).
-/

@[expose] public section

namespace VG.Proof.Sha1.X86_64.Stream

open VG VG.X86_64 VG.Proof.MdStream VG.Proof.MdStream.X86_64
open VG.Impl.MdStream.X86_64 (len64 out32)
open VG.Impl.Sha1.X86_64.Stream (Callee update finalize)

abbrev params := Impl.Sha1.X86_64.Stream.params

theorem dims : Dims params := ⟨.inl rfl, by decide, by decide, by decide⟩

theorem shape : Shape (P := params) md where
  lenV s := (lenV64_ok true s).mono fun _ ⟨g, rd, wr, m, x0, x7⟩ => ⟨g, rd, wr, m, x0, x7⟩
  len s hout := by
    rw [show params.len = len64 76 true ++ [] from rfl]
    exact len64_ok hout fun s' g rd wr m => WP.block_nil ⟨g, rd, wr, m⟩
  out s hin hout hd := by
    refine (out32_ok (n := 5) true (by decide) hin hout hd).mono fun s' ⟨g, rd, wr, m⟩ => ⟨g, rd, wr, ?_⟩
    rw [m, digest_eq]

theorem taints : Taints params :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩, by decide, by decide⟩

theorem scalar_ok : CalleeOk (P := params) md Callee.scalar.code :=
  .of_verified compress_verified.1 compress_verified.2.1 (by rw [← Code.allInstrs_eq]; decide +kernel)
    (by decide +kernel)

theorem shani_ok : CalleeOk (P := params) md Callee.shani.code :=
  .of_verified ShaNi.compress_verified.1 ShaNi.compress_verified.2.1
    (by rw [← Code.allInstrs_eq]; decide +kernel) (by decide +kernel)

/-- `params` with no working space for the compression function, for
`vg_sha1_compress_shani`, which uses none: the code made with it is part of
the functions that call no function made with `params` by name (HMAC's
`init` for a key of at most a block). -/
abbrev params0 : Impl.MdStream.X86_64.Params := { params with so := 0 }

theorem taints0 : Taints params0 :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩, by decide, by decide⟩

theorem shani_ok0 : CalleeOk (P := params0) md Callee.shani.code :=
  .of_verified ShaNi.compress_verified0.1 ShaNi.compress_verified0.2.1
    (by rw [← Code.allInstrs_eq]; decide +kernel) (by decide +kernel)

theorem dims0 : Dims params0 := ⟨dims.B, dims.N, dims.L, by decide⟩

theorem shape0 : Shape (P := params0) md := ⟨shape.len, shape.lenV, shape.out⟩

/-- `update` made with no working space for the compression function. -/
theorem Update.verified0 {f : Callee} (hf : CalleeOk (P := params0) md f.code)
    (hm : (Impl.MdStream.X86_64.update params0 f.name f.code).allInstrs (fun i => !loadsMxcsr i) = true) :
    Verified X86_64.target (Impl.MdStream.X86_64.update params0 f.name f.code) (Proof.Sha1.updateX86_64S 48) :=
  have h := MdStream.X86_64.Update.verified dims0 taints0 hf hm
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h m hr hc => h Spec.Sha1.H0 m hr hc, fun _ _ _ _ h => h, h.2.2⟩

/-- `finalize` made with no working space for the compression function. -/
theorem Finalize.verified0 {f : Callee} (hf : CalleeOk (P := params0) md f.code)
    (hm : (Impl.MdStream.X86_64.finalize params0 f.name f.code).allInstrs (fun i => !loadsMxcsr i) = true) :
    Verified X86_64.target (Impl.MdStream.X86_64.finalize params0 f.name f.code) (Proof.Sha1.finalizeX86_64S 48) :=
  have h := MdStream.X86_64.Finalize.verified dims0 shape0 taints0 hf hm
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h m hr hc => h Spec.Sha1.H0 m hr trivial hc, fun _ _ _ _ h => h, h.2.2⟩

namespace Update

/-- `update` is verified if it never loads MXCSR. -/
theorem verified_of {f : Callee} (hf : CalleeOk (P := params) md f.code)
    (hm : (update f).allInstrs (fun i => !loadsMxcsr i) = true) :
    Verified X86_64.target (update f) Proof.Sha1.updateX86_64 :=
  have h := MdStream.X86_64.Update.verified dims taints hf hm
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h m hr hc => h Spec.Sha1.H0 m hr hc, fun _ _ _ _ h => h, h.2.2⟩

/-- A state satisfying `update`'s precondition. -/
abbrev sat : State := MdStream.X86_64.Update.sat params

end Update

namespace Finalize

/-- `finalize` is verified if it never loads MXCSR. -/
theorem verified_of {f : Callee} (hf : CalleeOk (P := params) md f.code)
    (hm : (finalize f).allInstrs (fun i => !loadsMxcsr i) = true) :
    Verified X86_64.target (finalize f) Proof.Sha1.finalizeX86_64 :=
  have h := MdStream.X86_64.Finalize.verified dims shape taints hf hm
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h m hr hc => h Spec.Sha1.H0 m hr trivial hc, fun _ _ _ _ h => h, h.2.2⟩

/-- A state satisfying `finalize`'s precondition. -/
abbrev sat : State := MdStream.X86_64.Finalize.sat params

end Finalize

end VG.Proof.Sha1.X86_64.Stream

end

end

/-!
# Sha1 on X86_64: the shared contracts

The proofs are written against per-target contracts
(`Proof/Sha1/X86_64/Compress.lean`); these theorems move them to the shared
contracts of `Spec/Sha1/Contract.lean`, which the artifacts are emitted with.
`update` and `finalize` hold for any implementation `f` of the compression
function.

`update` and `finalize` keep their working space in a frame of their own:
they are `updateScratch` and `finalizeScratch` (the shared contracts with
the working space as an argument, which HMAC's and PBKDF2's code calls) run
in a frame that allocates it (`Verified.stackScratch`), for an `f` that uses
no stack.
-/

@[expose] public section

namespace VG.Proof.Sha1.X86_64.Shared

theorem init :
    Verified X86_64.target Impl.Sha1.X86_64.Stream.init (Spec.Sha1.initContract X86_64.abi) :=
  Proof.Sha1.X86_64.Stream.init_verified.of_implies (by
    contract_implies [Spec.Sha1.initContract, Spec.Sha1.initSig, Proof.Sha1.initX86_64,
      X86_64.abi, X86_64.argRegs]
      [Proof.Sha1.X86_64.Stream.initSat] using Proof.Sha1.X86_64.Stream.initSat)

theorem updateScratchImplies :
    Proof.Sha1.updateX86_64.Implies (Proof.Sha1.updateScratchContract X86_64.abi 8) := by
  sig_implies [Proof.Sha1.updateScratchContract, Proof.Sha1.updateScratchSig, Proof.Sha1.updateX86_64,
    X86_64.abi, X86_64.argRegs]
    [Proof.Sha1.X86_64.Stream.Update.sat,
      MdStream.X86_64.Update.sat, Impl.Sha1.X86_64.Stream.params] using Proof.Sha1.X86_64.Stream.Update.sat

theorem finalizeScratchImplies :
    Proof.Sha1.finalizeX86_64.Implies (Proof.Sha1.finalizeScratchContract X86_64.abi 8) := by
  sig_implies [Proof.Sha1.finalizeScratchContract, Proof.Sha1.finalizeScratchSig,
    Proof.Sha1.finalizeX86_64, X86_64.abi, X86_64.argRegs]
    [Proof.Sha1.X86_64.Stream.Finalize.sat,
      MdStream.X86_64.Finalize.sat, Impl.Sha1.X86_64.Stream.params] using Proof.Sha1.X86_64.Stream.Finalize.sat

open VG.Impl.Sha1.X86_64.Stream (Callee) in
/-- `updateScratch`, for any compression function `f` (see `Variant.lean`). -/
theorem updateScratch {f : Callee} (hf : MdStream.X86_64.CalleeOk (P := Stream.params) md f.code)
    (hm : f.code.allInstrs (fun i => !X86_64.loadsMxcsr i) = true) :
    Verified X86_64.target (Impl.Sha1.X86_64.Stream.update f) (Proof.Sha1.updateScratchContract X86_64.abi 8) :=
  (Proof.Sha1.X86_64.Stream.Update.verified_of hf (by
    simp only [Impl.Sha1.X86_64.Stream.update, Impl.MdStream.X86_64.update, Impl.MdStream.X86_64.updateBody,
      Impl.MdStream.X86_64.updateTail, Impl.MdStream.X86_64.keepR11, Impl.MdStream.X86_64.compressN,
      Impl.MdStream.X86_64.compressWith,
      Code.allInstrs, hm,
      Bool.true_and]
    decide +kernel)).of_implies updateScratchImplies

open VG.Impl.Sha1.X86_64.Stream (Callee) in
theorem update_spSafe {f : Callee} (h : f.code.all (fun i => !X86_64.isa.writesSp i) = true) :
    (Impl.Sha1.X86_64.Stream.update f).all (fun i => !X86_64.isa.writesSp i) = true := by
  simp only [Impl.Sha1.X86_64.Stream.update, Impl.MdStream.X86_64.update, Impl.MdStream.X86_64.updateBody,
    Impl.MdStream.X86_64.updateTail, Impl.MdStream.X86_64.keepR11, Impl.MdStream.X86_64.compressN,
    Impl.MdStream.X86_64.compressWith, Code.all, h,
    Bool.true_and]
  decide +kernel

open VG.Impl.Sha1.X86_64.Stream (Callee) in
/-- `finalizeScratch`, for any compression function `f` (see `Variant.lean`). -/
theorem finalizeScratch {f : Callee} (hf : MdStream.X86_64.CalleeOk (P := Stream.params) md f.code)
    (hm : f.code.allInstrs (fun i => !X86_64.loadsMxcsr i) = true) :
    Verified X86_64.target (Impl.Sha1.X86_64.Stream.finalize f)
      (Proof.Sha1.finalizeScratchContract X86_64.abi 8) :=
  (Proof.Sha1.X86_64.Stream.Finalize.verified_of hf (by
    simp only [Impl.Sha1.X86_64.Stream.finalize, Impl.MdStream.X86_64.finalize,
      Impl.MdStream.X86_64.finalizeBody, Impl.MdStream.X86_64.compressAt, Impl.MdStream.X86_64.compressWith,
      Code.allInstrs, hm, Bool.true_and]
    decide +kernel)).of_implies finalizeScratchImplies

open VG.Impl.Sha1.X86_64.Stream (Callee) in
theorem finalize_spSafe {f : Callee} (h : f.code.all (fun i => !X86_64.isa.writesSp i) = true) :
    (Impl.Sha1.X86_64.Stream.finalize f).all (fun i => !X86_64.isa.writesSp i) = true := by
  simp only [Impl.Sha1.X86_64.Stream.finalize, Impl.MdStream.X86_64.finalize,
    Impl.MdStream.X86_64.finalizeBody, Impl.MdStream.X86_64.compressAt, Impl.MdStream.X86_64.compressWith,
    Code.all, h, Bool.true_and]
  decide +kernel

open VG.Impl.Sha1.X86_64.Stream (Callee) in
theorem update_depth {f : Callee} (h : f.code.x86_64Depth = 0) :
    (Impl.Sha1.X86_64.Stream.update f).x86_64Depth ≤ 8 := by
  simp only [Impl.Sha1.X86_64.Stream.update, Impl.MdStream.X86_64.update, Impl.MdStream.X86_64.updateBody,
    Impl.MdStream.X86_64.updateTail, Impl.MdStream.X86_64.keepR11, Impl.MdStream.X86_64.compressN,
    Impl.MdStream.X86_64.compressWith,
    Code.x86_64Depth, h]
  decide +kernel

open VG.Impl.Sha1.X86_64.Stream (Callee) in
theorem finalize_depth {f : Callee} (h : f.code.x86_64Depth = 0) :
    (Impl.Sha1.X86_64.Stream.finalize f).x86_64Depth ≤ 8 := by
  simp only [Impl.Sha1.X86_64.Stream.finalize, Impl.MdStream.X86_64.finalize,
    Impl.MdStream.X86_64.finalizeBody, Impl.MdStream.X86_64.compressAt, Impl.MdStream.X86_64.compressWith,
    Code.x86_64Depth, h]
  decide +kernel

open VG.Impl.Sha1.X86_64.Stream (Callee) in
/-- `update`: `updateScratch` with its working space in a frame of its own. -/
theorem update {f : Callee} (hf : MdStream.X86_64.CalleeOk (P := Stream.params) md f.code)
    (hm : f.code.allInstrs (fun i => !X86_64.loadsMxcsr i) = true)
    (hs : f.code.all (fun i => !X86_64.isa.writesSp i) = true) (hd : f.code.x86_64Depth = 0) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackScratch 168 .r8 (Impl.Sha1.X86_64.Stream.update f))
      (Spec.Sha1.updateContract X86_64.abi (8 + 168)) :=
  X86_64.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 20) (stack := 8) (bytes := 168)
    (updateScratch hf hm) (by decide) (by decide) (by decide) (update_spSafe hs) (update_depth hd)
    (Proof.Sha1.updatePostOut_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

open VG.Impl.Sha1.X86_64.Stream (Callee) in
/-- `finalize`: `finalizeScratch` with its working space in a frame of its own. -/
theorem finalize {f : Callee} (hf : MdStream.X86_64.CalleeOk (P := Stream.params) md f.code)
    (hm : f.code.allInstrs (fun i => !X86_64.loadsMxcsr i) = true)
    (hs : f.code.all (fun i => !X86_64.isa.writesSp i) = true) (hd : f.code.x86_64Depth = 0) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackScratch 168 .rcx (Impl.Sha1.X86_64.Stream.finalize f))
      (Spec.Sha1.finalizeContract X86_64.abi (8 + 168)) :=
  X86_64.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 20) (stack := 8) (bytes := 168)
    (finalizeScratch hf hm) (by decide) (by decide) (by decide) (finalize_spSafe hs) (finalize_depth hd)
    (Proof.Sha1.finalizePostOut_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-! ## With no working space for the compression function

`update` and `finalize` made with none (`Stream.params0`), for an
implementation that uses none (`vg_sha1_compress_shani`): in a frame of 56
bytes, where the code made for every implementation takes 168. -/

section Zero

open VG.Impl.Sha1.X86_64.Stream (Callee)
open VG.Proof.Sha1.X86_64.Stream (params0)
open Impl.MdStream.X86_64 (updateBody updateTail keepR11 compressN compressAt compressWith finalizeBody)

variable {f : Callee}

theorem update0_mxcsr (hm : f.code.allInstrs (fun i => !X86_64.loadsMxcsr i) = true) :
    (Impl.MdStream.X86_64.update params0 f.name f.code).allInstrs (fun i => !X86_64.loadsMxcsr i) = true := by
  simp only [Impl.MdStream.X86_64.update, updateBody, updateTail, keepR11, compressN, compressWith, Code.allInstrs, hm,
    Bool.true_and]
  decide +kernel

theorem update0_spSafe (hs : f.code.all (fun i => !X86_64.isa.writesSp i) = true) :
    (Impl.MdStream.X86_64.update params0 f.name f.code).all (fun i => !X86_64.isa.writesSp i) = true := by
  simp only [Impl.MdStream.X86_64.update, updateBody, updateTail, keepR11, compressN, compressWith, Code.all, hs,
    Bool.true_and]
  decide +kernel

theorem update0_depth (hd : f.code.x86_64Depth = 0) :
    (Impl.MdStream.X86_64.update params0 f.name f.code).x86_64Depth ≤ 8 := by
  simp only [Impl.MdStream.X86_64.update, updateBody, updateTail, keepR11, compressN, compressWith,
    Code.x86_64Depth, hd]
  decide +kernel

theorem finalize0_mxcsr (hm : f.code.allInstrs (fun i => !X86_64.loadsMxcsr i) = true) :
    (Impl.MdStream.X86_64.finalize params0 f.name f.code).allInstrs (fun i => !X86_64.loadsMxcsr i) = true := by
  simp only [Impl.MdStream.X86_64.finalize, finalizeBody, compressAt, compressWith, Code.allInstrs, hm,
    Bool.true_and]
  decide +kernel

theorem finalize0_spSafe (hs : f.code.all (fun i => !X86_64.isa.writesSp i) = true) :
    (Impl.MdStream.X86_64.finalize params0 f.name f.code).all (fun i => !X86_64.isa.writesSp i) = true := by
  simp only [Impl.MdStream.X86_64.finalize, finalizeBody, compressAt, compressWith, Code.all, hs, Bool.true_and]
  decide +kernel

theorem finalize0_depth (hd : f.code.x86_64Depth = 0) :
    (Impl.MdStream.X86_64.finalize params0 f.name f.code).x86_64Depth ≤ 8 := by
  simp only [Impl.MdStream.X86_64.finalize, finalizeBody, compressAt, compressWith, Code.x86_64Depth, hd]
  decide +kernel

variable (hf : MdStream.X86_64.CalleeOk (P := params0) md f.code)
  (hm : f.code.allInstrs (fun i => !X86_64.loadsMxcsr i) = true)
include hf hm

/-- `update` made with no working space for the compression function,
against the shared contract with the 6 words of working space it uses. -/
theorem updateScratch0 :
    Verified X86_64.target (Impl.MdStream.X86_64.update params0 f.name f.code)
      (Proof.Sha1.updateScratchContractW 6 X86_64.abi 8) :=
  (Proof.Sha1.X86_64.Stream.Update.verified0 hf (update0_mxcsr hm)).of_implies (by
    sig_implies [Proof.Sha1.updateScratchContractW, Proof.Sha1.updateScratchSigW, Proof.Sha1.updateX86_64S,
      X86_64.abi, X86_64.argRegs]
      [MdStream.X86_64.Update.sat, Impl.Sha1.X86_64.Stream.params] using MdStream.X86_64.Update.sat params0)

/-- `finalize` made with no working space for the compression function, likewise. -/
theorem finalizeScratch0 :
    Verified X86_64.target (Impl.MdStream.X86_64.finalize params0 f.name f.code)
      (Proof.Sha1.finalizeScratchContractW 6 X86_64.abi 8) :=
  (Proof.Sha1.X86_64.Stream.Finalize.verified0 hf (finalize0_mxcsr hm)).of_implies (by
    sig_implies [Proof.Sha1.finalizeScratchContractW, Proof.Sha1.finalizeScratchSigW,
      Proof.Sha1.finalizeX86_64S, X86_64.abi, X86_64.argRegs]
      [MdStream.X86_64.Finalize.sat, Impl.Sha1.X86_64.Stream.params] using MdStream.X86_64.Finalize.sat params0)

variable (hs : f.code.all (fun i => !X86_64.isa.writesSp i) = true) (hd : f.code.x86_64Depth = 0)
include hs hd

/-- `update` made with no working space for the compression function, with
its working space in a frame of its own. -/
theorem update0 :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackScratch 56 .r8 (Impl.MdStream.X86_64.update params0 f.name f.code))
      (Spec.Sha1.updateContract X86_64.abi (8 + 56)) :=
  X86_64.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 6) (stack := 8) (bytes := 56)
    (updateScratch0 hf hm) (by decide) (by decide) (by decide) (update0_spSafe hs) (update0_depth hd)
    (Proof.Sha1.updatePostOut_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-- `finalize` made with no working space for the compression function, likewise. -/
theorem finalize0 :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackScratch 56 .rcx (Impl.MdStream.X86_64.finalize params0 f.name f.code))
      (Spec.Sha1.finalizeContract X86_64.abi (8 + 56)) :=
  X86_64.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 6) (stack := 8) (bytes := 56)
    (finalizeScratch0 hf hm) (by decide) (by decide) (by decide) (finalize0_spSafe hs) (finalize0_depth hd)
    (Proof.Sha1.finalizePostOut_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end Zero
end VG.Proof.Sha1.X86_64.Shared
