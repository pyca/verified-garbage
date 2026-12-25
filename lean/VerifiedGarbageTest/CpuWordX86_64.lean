module

import VerifiedGarbage.TCB.Rust
meta import VerifiedGarbage.TCB.Rust
import VerifiedGarbageTest.RenderOnly
meta import VerifiedGarbageTest.RenderOnly
import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.TCB.X86_64.Go.Print
meta import VerifiedGarbage.TCB.X86_64.Go.Print
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# The word that says what CPU the code runs on (`movCpu`) on x86-64

A function `() -> u32` that reads the word, branches on one of its bits and
returns 1 on either path is proven correct and constant time, though nothing
is known of the word: the branch is the same in every run. The emitter
renders the word as the `static` detection stores, and refuses a function
that reads it but needs no CPU feature, which could run before detection.
-/

namespace VG.Test.CpuWordX86_64
open VG VG.X86_64

def sig : Sig := { params := [], ret := some .u32 }

def contract : Contract isa :=
  sig.contract abi (post := fun m m' r => r = 1 ∧ m' = m)

def code : Prog isa :=
  .seq (.block [.movCpu .rax, .alu32 .and .rax (.imm 0x1000000)])
    (.ite .ne (.block [.mov32 .rax (.imm 1)]) (.block [.movImm64 .rax 1]))

/-- Both paths return 1, whatever the word is. -/
theorem code_ok (s : State) :
    ∃ t s', Exec isa code s t s' ∧ s'.gpr .rax = 1 ∧ s'.mem = s.mem ∧ s'.mxcsr = s.mxcsr ∧
      ∀ r ≠ .rax, s'.gpr r = s.gpr r := by
  obtain ⟨b, hb⟩ : ∃ b, isa.eval .ne (((execBlock isa
      [.movCpu .rax, .alu32 .and .rax (.imm 0x1000000)] s).getD (s, [])).1) = some b := ⟨_, rfl⟩
  cases b
  · refine ⟨_, _, .seq (.block rfl) (.iteF hb (.block rfl)), rfl, rfl, rfl, fun r hr => ?_⟩
    simp only [State.setReg32, arithFlags, State.setFlags, State.setReg, hr, ite_false]
  · refine ⟨_, _, .seq (.block rfl) (.iteT hb (.block rfl)), rfl, rfl, rfl, fun r hr => ?_⟩
    simp only [State.setReg32, arithFlags, State.setFlags, State.setReg, hr, ite_false]

/-- A state satisfying the precondition: the stack at `0x10000`. -/
def sat : State where
  gpr r := if r = .rsp then 0x10000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := []

/-- The branch on the word is the same in every run. -/
theorem verified : Verified target code contract := by
  refine ⟨fun s _ => ?_, VG.Taint.constantTime (A := taint) (Taint.ofRegs []) (fun s₁ s₂ _ _ _ =>
    Taint.agree_ofRegs fun r hr => absurd hr (by simp)) (by taint_decide), ⟨sat, ?_⟩⟩
  · obtain ⟨t, s', e, ha, hm, hx, hg⟩ := code_ok s
    refine ⟨t, s', e, ⟨fun r hr => hg r fun h => ?_, by rw [hm], by rw [hx]⟩, ?_⟩
    · subst h; exact absurd hr (by decide)
    · sig_post [contract, sig, abi, argRegs]
      simp only [ha, hm]
      decide
  · sig_pre [contract, sig, abi, argRegs, stackBelow, sat]

def artifact : EmitArtifact where
  target := .of (renderOnly target) emitter
  api := { module := "test", name := "vg_test_cpu", sig := sig, safety := []
           summary := "Returns 1." }
  code := code
  contract := contract
  verified := renderOnly_verified verified

/-- The rendering: the `static` that detection stores, in a RIP-relative operand. -/
def expected : String := "/// Returns 1.
///
/// It returns without secret residue: what it leaves in the registers, the flags and the stack below the caller's stack pointer is determined by what its caller left there and by public data (`Target.noResidue`).
///
/// # Safety
///
///
#[unsafe(naked)]
pub unsafe extern \"sysv64\" fn vg_test_cpu() -> u32 {
    core::arch::naked_asm!(
        r#\"mov eax, dword ptr [rip + {VG_CPU_FEATURES}]
.base64 \"JQAAAAE=\"
jne 20f
.base64 \"SMfAAQAAAA==\"
jmp 21f
20:
.base64 \"uAEAAAA=\"
21:
.base64 \"ww==\"
.p2align 6\"#,
        VG_CPU_FEATURES = sym verified_garbage_cpu::detect::DETECTED,
    )
}
"

#guard Rust.function artifact (fun _ => "") == expected

-- The code may run before detection, as it needs no feature.
#guard !(Rust.checkConsts (.of artifact.toArtifact)).isOk
#guard !(Rust.checkCpuWord "" "" [cpuWord] []).isOk
#guard (Rust.checkCpuWord "" "" [cpuWord] ["avx"]).isOk
#guard (Rust.checkCpuWord "" "" ["VG_TEST_TABLE"] []).isOk
-- No table takes the word's name.
#guard Rust.tableName "VG_TEST_TABLE" && !Rust.tableName cpuWord
#guard Instr.asm (.movCpu .rdx) == ["mov edx, dword ptr [rip + VG_CPU_FEATURES]"]
#guard (Instr.movCpu .rdx).requires.isEmpty
#guard addrs (.movCpu .rdx) sat == []
#guard isa.writesSp (.movCpu .rdx) == false
#guard isa.writesSp (.movCpu .rsp) == true
-- Go's code reads 0: its module detects nothing for it.
#guard X86_64Go.printer.symLines (.movCpu .rdx) == some [.text "MOVL $0, DX"]
#guard (X86_64Go.printer.unencodable (.movCpu .rdx)).isNone

end VG.Test.CpuWordX86_64
