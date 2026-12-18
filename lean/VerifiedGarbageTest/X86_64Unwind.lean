module

import VerifiedGarbage.TCB.X86_64.Unwind
meta import VerifiedGarbage.TCB.X86_64.Unwind

/-! Golden tests for the unwind information of a frame whose size is in a
register (`allocDyn`) on x86-64 (`TCB/Unwind.lean`, `TCB/X86_64/Unwind.lean`):
the directives the emitter writes, and the code it refuses to write them for.
`ci/unwind/selftest.c` (`vg_good_dyn`) has the same directives, which
libunwind checks at every instruction. -/
namespace VG.Test.X86_64Unwind
open X86_64

/-- The text of the lines. -/
private def text (ls : List Line) : List String :=
  ls.map fun
    | .text t | .code t _ => t
    | .call n => "call " ++ n
    | .sym s _ n => s ++ n

-- ULEB128 and SLEB128, DWARF 5 §7.6, Figures 7.8 and 7.9.
#guard [2, 127, 128, 129, 130, 12857].map Unwind.uleb ==
  [[2], [127], [0x80, 1], [0x81, 1], [0x82, 1], [0xb9, 0x64]]
#guard [2, -2, 127, -127, 128, -128, 129, -129].map Unwind.sleb ==
  [[2], [0x7e], [0xff, 0], [0x81, 0x7f], [0x80, 1], [0x80, 0x7f], [0x81, 1], [0xff, 0x7e]]

/-- A frame of `allocDyn rcx rax`, inside a frame that saves `rbp` and around
a frame of a register and a cold branch. -/
private def dyn : Prog isa :=
  .frame (.save [.rbp])
    (.seq (.block [.movImm64 .rbp 5])
      (.frame (.allocDyn .rcx .rax 8192)
        (.seq (.frame (.push [.rdx]) (.block []) (.pop .rdx 1))
          (.ite .e (.seq (.seq (.block []) (.block [])) (.block [.movImm64 .rdx 1])) (.block [])))
        .freeDyn))
    (.restore [.rbp])

#guard Unwind.check printer unwindSpec dyn == none

-- Inside the push's loop the CFA is `rax + rcx - 4072`, then `rax + 16`,
-- then the back chain at `rsp` plus the frames inside the frame, plus 16;
-- every rule of the function is `.cfi_def_cfa` or an expression.
#guard text (Unwind.function printer unwindSpec true dyn) ==
  [".cfi_startproc",
    "push rbp", ".cfi_def_cfa 7, 16", ".cfi_offset 6, -16",
    "mov rbp, 5",
    "mov rax, rsp", "sub rax, rcx", "add rax, 4088",
    ".cfi_escape 0xf, 0x6, 0x70, 0x98, 0x60, 0x72, 0x0, 0x22",
    "jmp 5f", "4:", "sub rsp, 4096", "test byte ptr [rsp], 0", "5:", "cmp rsp, rax", "ja 4b",
    "lea rsp, [rax - 4096]", "lea rax, [rsp + rcx + 8]",
    ".cfi_escape 0xf, 0x2, 0x70, 0x10",
    "mov QWORD PTR [rsp], rax",
    ".cfi_escape 0xf, 0x5, 0x77, 0x0, 0x6, 0x23, 0x10",
    "push rdx", ".cfi_escape 0xf, 0x5, 0x77, 0x8, 0x6, 0x23, 0x10",
    "pop rdx", ".cfi_escape 0xf, 0x5, 0x77, 0x0, 0x6, 0x23, 0x10",
    "je 20f", "21:",
    "pop rsp", ".cfi_def_cfa 7, 16",
    "pop rbp", ".cfi_def_cfa 7, 8", ".cfi_same_value 6",
    "ret",
    "20:", ".cfi_escape 0xf, 0x5, 0x77, 0x0, 0x6, 0x23, 0x10", ".cfi_offset 6, -16",
    "mov rdx, 1", "jmp 21b",
    ".cfi_endproc"]

-- A function with no such frame keeps `.cfi_def_cfa_offset`.
#guard text (Unwind.function printer unwindSpec true
    (.frame (.push [.rdx]) (.block []) (.pop .rdx 1))) ==
  [".cfi_startproc", "push rdx", ".cfi_def_cfa_offset 16", "pop rdx", ".cfi_def_cfa_offset 8", "ret",
    ".cfi_endproc"]

-- The rules are refused for a frame of `allocDyn` around one that saves
-- registers (`codeOk`), inside another, or popped other than by `freeDyn`.
#guard (Unwind.check printer unwindSpec
    (.frame (.allocDyn .rcx .rax 8192) (.frame (.save [.rbx]) (.block []) (.restore [.rbx])) .freeDyn)).isSome
#guard (Unwind.check printer unwindSpec
    (.frame (.allocDyn .rcx .rax 8192) (.frame (.allocDyn .rdx .rax 8192) (.block []) .freeDyn) .freeDyn)).isSome
#guard (Unwind.check printer unwindSpec (.frame (.allocDyn .rcx .rax 8192) (.block []) (.addRsp 8))).isSome
#guard (Unwind.check printer unwindSpec (.frame (.subRsp 8) (.block []) .freeDyn)).isSome

end VG.Test.X86_64Unwind
