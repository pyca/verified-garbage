module

import VerifiedGarbage.Proof.Framework.X86.ResidueTaintSound
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.TaintCTAll
meta import VerifiedGarbage.Proof.Framework.X86.ResidueTaintSound
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.TaintCTAll

/-!
# A loop that zeroes a buffer, in the x86 residue analysis

`rtaint` analyses a loop of `RTaint.wipeBody off` whole (`RTaint.loopK`)
when it enters it with `ecx` at a known offset into the window, a positive
multiple of 64 bytes above `esp`: here a frame of 1024 bytes holding a
secret, zeroed by such a loop from `esp + 1024` down, which leaves nothing
secret (`done`). From an invariant alone it could not place the loop's
stores, through `ecx` at a different offset each pass.
-/

namespace VG.Test.X86WipeLoop

open VG VG.X86

/-- A frame of 1024 bytes: a secret (loaded through `eax`) stored at byte
512 of it, then the frame zeroed 64 bytes a pass from its top down. -/
def wiped : Prog isa :=
  .frame (.alloc 1024)
    (.seq (.block [.movdquLoad .xmm1 ⟨.eax, 0⟩, .movdquStore ⟨.esp, 512⟩ .xmm1, .xop (.bin .pxor .xmm1 .xmm1),
        .xop (.bin .pxor .xmm0 .xmm0), .mov .ecx (.reg .esp), .alu .add .ecx (.imm 1024)])
      (.seq (.loop (.block (RTaint.wipeBody 0)) .ne) (.block [.mov .ecx (.imm 0)])))
    (.free 1024)

/-- The residue analysis ends with nothing secret. -/
theorem wiped_done : rtaint.Ends (RTaint.init 1024 0) wiped (RTaint.done 0) := ⟨_, by taint_decide_ct⟩

end VG.Test.X86WipeLoop
