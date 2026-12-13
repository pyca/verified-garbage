module

public import VerifiedGarbage.Impl.Sm3.X86_64.Stream
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.MdStream.X86_64.FinalizeCT
public import VerifiedGarbage.Proof.MdStream.X86_64.UpdateCT
public import VerifiedGarbage.Proof.Sm3.Md
public import VerifiedGarbage.Proof.Sm3.Scratch
public import VerifiedGarbage.Proof.Sm3.X86_64.Compress
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.MdStream.X86_64.Words
import VerifiedGarbage.Proof.Sm3.Stream
import VerifiedGarbage.Proof.Sm3.X86_64.Lit
meta import VerifiedGarbage.Impl.Sm3.X86_64.Stream
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.MdStream.X86_64.FinalizeCT
meta import VerifiedGarbage.Proof.MdStream.X86_64.UpdateCT
meta import VerifiedGarbage.Proof.MdStream.X86_64.Words
meta import VerifiedGarbage.Proof.Sm3.Md
meta import VerifiedGarbage.Proof.Sm3.Stream
meta import VerifiedGarbage.Proof.Sm3.X86_64.Compress
meta import VerifiedGarbage.Proof.Sm3.X86_64.Lit

/-!
# Streaming SM3 on x86-64: `init`
-/

@[expose] public section

namespace VG.Proof.Sm3.X86_64.Stream

open VG VG.X86_64 VG.Impl.Sm3.X86_64.Stream
open VG.Impl.Sm3.X86_64 (at_)
open VG.Proof.Sm3.X86_64 (ea_at contains_offset' writeState stateAt_writeState)

/-! ## `init` -/

theorem init_eq : init = .block [
    .mov32 .rax (.imm 0x7380166f), .store32 (at_ .rdi (4 * 0)) .rax,
    .mov32 .rax (.imm 0x4914b2b9), .store32 (at_ .rdi (4 * 1)) .rax,
    .mov32 .rax (.imm 0x172442d7), .store32 (at_ .rdi (4 * 2)) .rax,
    .mov32 .rax (.imm 0xda8a0600), .store32 (at_ .rdi (4 * 3)) .rax,
    .mov32 .rax (.imm 0xa96f30bc), .store32 (at_ .rdi (4 * 4)) .rax,
    .mov32 .rax (.imm 0x163138aa), .store32 (at_ .rdi (4 * 5)) .rax,
    .mov32 .rax (.imm 0xe38dee4d), .store32 (at_ .rdi (4 * 6)) .rax,
    .mov32 .rax (.imm 0xb0fb0e4e), .store32 (at_ .rdi (4 * 7)) .rax] := rfl

theorem init_post {s₀ : State}
    (hret : Region.Disjoint ⟨s₀.gpr .rsp, 8⟩ ⟨s₀.gpr .rdi, 96⟩) (g : Reg → BitVec 64)
    (hg : ∀ r, r ≠ .rax → g r = s₀.gpr r) :
    gprPreserved s₀ { s₀ with gpr := g, mem := writeState s₀.mem (s₀.gpr .rdi) Spec.Sm3.iv } ∧
      Proof.Sm3.initX86_64.post s₀
        { s₀ with gpr := g, mem := writeState s₀.mem (s₀.gpr .rdi) Spec.Sm3.iv } := by
  have hf : Frame [⟨s₀.gpr .rdi, 96⟩] s₀.mem (writeState s₀.mem (s₀.gpr .rdi) Spec.Sm3.iv) := by
    have c : ∀ k, k < 8 → (⟨s₀.gpr .rdi, 96⟩ : Region).Contains
        (s₀.gpr .rdi + BitVec.ofInt 64 ((4 * k : Nat) : Int)) (32 / 8) :=
      fun k hk => contains_offset' (by omega_using [hk]) (by omega_using [hk])
    simp only [writeState]
    refine (((((((((Frame.refl _ _).writeW ?_ _ (c 0 ?_)).writeW ?_ _ (c 1 ?_)).writeW ?_ _
      (c 2 ?_)).writeW ?_ _ (c 3 ?_)).writeW ?_ _ (c 4 ?_)).writeW ?_ _ (c 5 ?_)).writeW ?_ _
      (c 6 ?_)).writeW ?_ _ (c 7 ?_)) <;> simp
  refine ⟨⟨fun r hr => hg r ?_, ?_⟩, Stream.repr_nil (stateAt_writeState _ _ _)⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact hf.readW (Region.contains_self _ _) (by simpa using hret) (by decide)

set_option simprocs false in
theorem init_correct {s₀ : State} (hp : Proof.Sm3.initX86_64.pre s₀) :
    WP isa init s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sm3.initX86_64.post s₀ s' := by
  obtain ⟨hrd, hwr, hret⟩ := hp
  have o : ∀ k, k < 8 → InRegions s₀.wr (s₀.gpr .rdi + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 :=
    fun k hk => ⟨⟨s₀.gpr .rdi, 96⟩, by simp [hwr], contains_offset' (by omega_using [hk]) (by omega_using [hk])⟩
  have o0 := o 0 (by omega_using []); have o1 := o 1 (by omega_using []); have o2 := o 2 (by omega_using [])
  have o3 := o 3 (by omega_using []); have o4 := o 4 (by omega_using []); have o5 := o 5 (by omega_using [])
  have o6 := o 6 (by omega_using []); have o7 := o 7 (by omega_using [])
  rw [init_eq]
  apply WP.of_runBlock
  simp (config := {decide := true}) only [runBlock_cons, runStep_some,
    runBlock_nil, exec, readSrc32, isa, ea_at, State.store32,
    State.setReg32, State.setReg, o0, o1, o2, o3, o4, o5, o6, o7, ite_true, ite_false,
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
  wr := [⟨0x1000, 96⟩]

theorem init_verified : Verified X86_64.target init Proof.Sm3.initX86_64 := by
  refine ⟨fun s hs => ?_, ?_, ⟨initSat, rfl, rfl, ?_⟩⟩
  · obtain ⟨t, s', he, h⟩ := init_correct hs
    exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he h.1, h.2⟩
  · refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) ?_ (by taint_decide)
    intro s₁ s₂ _ _ h
    exact Taint.agree_ofRegs fun r hr => by simp at hr; subst hr; exact h
  · exact Region.disjoint_of_sep (by decide)

end VG.Proof.Sm3.X86_64.Stream

end

/-! ### `Sm3.X86_64.Stream.Md`, which only this module used -/

section

/-!
# Streaming SM3 on x86-64: `update` and `finalize`

`update` and `finalize` are the generic streaming code
(`Impl/MdStream/X86_64.lean`), so they are verified by the generic proofs
(`Proof/MdStream/X86_64/`) for SM3's instance (`Proof/Sm3/Md.lean`), given
what SM3's own pieces do: its length field and digest (`shape`), that the
taint analysis accepts its code between the calls (`taints`), and that its
compression function is verified (`callee`).
-/

@[expose] public section

namespace VG.Proof.Sm3.X86_64.Stream

open VG VG.X86_64 VG.Proof.MdStream VG.Proof.MdStream.X86_64
open VG.Impl.MdStream.X86_64 (len64 out32)

abbrev params := Impl.Sm3.X86_64.Stream.params

theorem dims : Dims params := ⟨.inl rfl, by decide, by decide, by decide⟩

theorem shape : Shape (P := params) md where
  lenV s := (lenV64_ok true s).mono fun _ ⟨g, rd, wr, m, x0, x7⟩ => ⟨g, rd, wr, m, x0, x7⟩
  len s hout := by
    rw [show params.len = len64 88 true ++ [] from rfl]
    exact len64_ok hout fun s' g rd wr m => WP.block_nil ⟨g, rd, wr, m⟩
  out s hin hout hd := by
    refine (out32_ok (n := 8) true (by decide) hin hout hd).mono fun s' ⟨g, rd, wr, m⟩ => ⟨g, rd, wr, ?_⟩
    rw [m, digest_eq]

theorem taints : Taints params :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩, by decide, by decide⟩

theorem callee : CalleeOk (P := params) md Impl.Sm3.X86_64.compress :=
  .of_verified compress_verified.1 compress_verified.2.1 (by rw [← Code.allInstrs_eq]; lit_decide)
    (by lit_decide)

namespace Update

theorem update_verified : Verified X86_64.target Impl.Sm3.X86_64.Stream.update Proof.Sm3.updateX86_64 :=
  have h := MdStream.X86_64.Update.verified (name := "vg_sm3_compress") dims taints callee (by lit_decide)
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h m hr hc => h Spec.Sm3.iv m hr hc, fun _ _ _ _ h => h, h.2.2⟩

/-- A state satisfying `update`'s precondition. -/
abbrev sat : State := MdStream.X86_64.Update.sat params

end Update

namespace Finalize

theorem finalize_verified : Verified X86_64.target Impl.Sm3.X86_64.Stream.finalize Proof.Sm3.finalizeX86_64 :=
  have h := MdStream.X86_64.Finalize.verified (name := "vg_sm3_compress") dims shape taints callee (by lit_decide)
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h m hr hc => h Spec.Sm3.iv m hr trivial hc, fun _ _ _ _ h => h, h.2.2⟩

/-- A state satisfying `finalize`'s precondition. -/
abbrev sat : State := MdStream.X86_64.Finalize.sat params

end Finalize

end VG.Proof.Sm3.X86_64.Stream

end

end

/-!
# SM3 on x86-64: the shared contracts

The proofs are written against per-target contracts
(`Proof/Sm3/X86_64/Compress.lean`); these theorems move them to the shared
contracts of `Spec/Sm3/Contract.lean`, which the artifacts are emitted with.

`update` and `finalize` keep their working space (20 words: the compression
function's 112 bytes, then our caller's callee-saved registers) in a frame of
their own: they are `updateScratch` and `finalizeScratch` (the shared
contracts with the working space as an argument, `Proof/Sm3/Scratch.lean`)
run in a frame that allocates it (`Verified.stackScratch`).
-/

@[expose] public section

namespace VG.Proof.Sm3.X86_64.Shared

theorem init :
    Verified X86_64.target Impl.Sm3.X86_64.Stream.init (Spec.Sm3.initContract X86_64.abi) :=
  Proof.Sm3.X86_64.Stream.init_verified.of_implies (by
    contract_implies [Spec.Sm3.initContract, Spec.Sm3.initSig, Proof.Sm3.initX86_64,
      X86_64.abi, X86_64.argRegs]
      [Proof.Sm3.X86_64.Stream.initSat] using Proof.Sm3.X86_64.Stream.initSat)

theorem updateScratch :
    Verified X86_64.target Impl.Sm3.X86_64.Stream.update (Proof.Sm3.updateScratchContract X86_64.abi 20 8) :=
  Proof.Sm3.X86_64.Stream.Update.update_verified.of_implies (by
    sig_implies [Proof.Sm3.updateScratchContract, Proof.Sm3.updateScratchSig, Spec.Sm3.updateSig,
      Proof.Sm3.updateX86_64, X86_64.abi, X86_64.argRegs]
      [Proof.Sm3.X86_64.Stream.Update.sat,
        MdStream.X86_64.Update.sat, Impl.Sm3.X86_64.Stream.params] using Proof.Sm3.X86_64.Stream.Update.sat)

theorem finalizeScratch :
    Verified X86_64.target Impl.Sm3.X86_64.Stream.finalize (Proof.Sm3.finalizeScratchContract X86_64.abi 20 8) :=
  Proof.Sm3.X86_64.Stream.Finalize.finalize_verified.of_implies (by
    sig_implies [Proof.Sm3.finalizeScratchContract, Proof.Sm3.finalizeScratchSig, Spec.Sm3.finalizeSig,
      Proof.Sm3.finalizeX86_64, X86_64.abi, X86_64.argRegs]
      [Proof.Sm3.X86_64.Stream.Finalize.sat,
        MdStream.X86_64.Finalize.sat, Impl.Sm3.X86_64.Stream.params] using Proof.Sm3.X86_64.Stream.Finalize.sat)

theorem update : Verified X86_64.target
    (Impl.StackScratch.X86_64.withStackScratch 168 .r8 Impl.Sm3.X86_64.Stream.update)
    (Spec.Sm3.updateContract X86_64.abi (8 + 168)) :=
  X86_64.Verified.stackScratch (sig := Spec.Sm3.updateSig) (nm := "scratch") (e := .u64) (n := 20)
    (stack := 8) (bytes := 168)
    (by rw [← Proof.Sm3.updateScratchContract_eq]; exact updateScratch) (by decide) (by decide)
    (by decide) (Code.all_of_spTest (by lit_decide)) (by lit_decide)
    (Proof.Sm3.updatePostOut_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

theorem finalize : Verified X86_64.target
    (Impl.StackScratch.X86_64.withStackScratch 168 .rcx Impl.Sm3.X86_64.Stream.finalize)
    (Spec.Sm3.finalizeContract X86_64.abi (8 + 168)) :=
  X86_64.Verified.stackScratch (sig := Spec.Sm3.finalizeSig) (nm := "scratch") (e := .u64) (n := 20)
    (stack := 8) (bytes := 168)
    (by rw [← Proof.Sm3.finalizeScratchContract_eq]; exact finalizeScratch) (by decide) (by decide)
    (by decide) (Code.all_of_spTest (by lit_decide)) (by lit_decide)
    (Proof.Sm3.finalizePostOut_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end VG.Proof.Sm3.X86_64.Shared
