module

import VerifiedGarbage.TCB.Cfi
meta import VerifiedGarbage.TCB.Cfi

/-!
# Golden tests for call frame information

`Cfi.x86_64` of small functions, and code it must refuse to describe.
-/

namespace VG.Test.Cfi

/-- The text of `ls` with its call frame information, or the error. -/
def cfi (ls : List String) : Except String (List String) :=
  (VG.Cfi.x86_64 (ls.map fun t => if t.endsWith ":" then .text t else .code t [])).map
    (·.map fun | .text t | .code t _ => t | _ => "")

def fails (ls : List String) : Bool := !(cfi ls).isOk

-- A leaf function: the state on entry, at every instruction.
#guard (cfi ["xor eax, eax", "ret"]).toOption ==
  some [".cfi_startproc", "xor eax, eax", "ret", ".cfi_endproc"]

-- A frame record; `rsp` may then move as it likes; the wipe after it, by `rsp` again.
#guard (cfi ["push rbp", "mov rbp, rsp", "push rbx", "sub rsp, 56", "add rsp, 56", "pop rbx",
    "pop rbp", "sub rsp, 72", "add rsp, 72", "ret"]).toOption ==
  some [".cfi_startproc", "push rbp", ".cfi_def_cfa_offset 16", ".cfi_offset rbp, -16",
    "mov rbp, rsp", ".cfi_def_cfa_register rbp", ".cfi_undefined rbx",
    "push rbx", "sub rsp, 56", "add rsp, 56", "pop rbx",
    "pop rbp", ".cfi_def_cfa rsp, 8", ".cfi_restore rbp",
    "sub rsp, 72", ".cfi_def_cfa_offset 80", "add rsp, 72", ".cfi_def_cfa_offset 8",
    "ret", ".cfi_endproc"]

-- Without a record, `push rbp` is a push like any other; `sub rsp, -128` moves up.
#guard (cfi ["push rbp", "add rsp, -128", "sub rsp, -128", "add rsp, 8", "ret"]).toOption ==
  some [".cfi_startproc", "push rbp", ".cfi_def_cfa_offset 16",
    "add rsp, -128", ".cfi_def_cfa_offset 144", "sub rsp, -128", ".cfi_def_cfa_offset 16",
    "add rsp, 8", ".cfi_def_cfa_offset 8", "ret", ".cfi_endproc"]

-- Cold code after the return is in the state of the branch to it.
#guard (cfi ["push rbp", "mov rbp, rsp", "je 20f", "21:", "pop rbp", "ret",
    "20:", "xor eax, eax", "jmp 21b"]).toOption ==
  some [".cfi_startproc", "push rbp", ".cfi_def_cfa_offset 16", ".cfi_offset rbp, -16",
    "mov rbp, rsp", ".cfi_def_cfa_register rbp", "je 20f", "21:",
    "pop rbp", ".cfi_def_cfa rsp, 8", ".cfi_restore rbp", "ret",
    "20:", ".cfi_def_cfa rbp, 16", ".cfi_offset rbp, -16", "xor eax, eax", "jmp 21b",
    ".cfi_endproc"]

-- A label reached in two states, from above or below; a frame left open; `rsp`
-- moved above the return address, or by an unknown amount; a record elsewhere.
#guard fails ["je 20f", "sub rsp, 8", "20:", "ret"]
#guard fails ["20:", "sub rsp, 8", "jne 20b", "add rsp, 8", "ret"]
#guard fails ["sub rsp, 8", "ret"]
#guard fails ["add rsp, 8", "ret"]
#guard fails ["sub rsp, rax", "ret"]
#guard fails ["mov rsp, rax", "ret"]
#guard fails ["sub rsp, 8", "push rbp", "mov rbp, rsp", "pop rbp", "add rsp, 8", "ret"]
#guard fails ["mov rbp, rsp", "ret"]
#guard fails ["xor eax, eax"]

end VG.Test.Cfi
