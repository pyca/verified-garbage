module

public import VerifiedGarbage.Impl.ChaCha20Poly1305.X86_64.SealGather

/-!
# AES-GCM one-shot encryption out of place, from a list of slices: x86-64

The test, from the entry of `vg_aes_gcm_seal_gather_prepared` with the
arguments where the caller put them (`nonce_len = rcx`, `aad_len = r9`,
`src = [rsp + 8]`, `src_count = [rsp + 16]`, `len = [rsp + 32]`), of whether
the text is a TLS record's (a 12-byte nonce, at most 16 bytes of additional
data, one or two slices, the second ending at most 16 bytes after the
first's whole blocks: `frontTest`). `DirectGather.dispatch` chooses its path
by `frontCore`.
-/

@[expose] public section

namespace VG.Impl.AesGcm.X86_64.SealGather

open VG.X86_64
open VG.Impl.ChaCha20Poly1305.X86_64.SealGather (next advance)

/-! ## A TLS record's text, before the entry -/

/-- From the entry: `CF` if the text is shorter than `t` bytes. -/
def frontLen (t : Nat) : List Instr := [.mov .rax (.mem (at_ .rsp 32)), .alu .cmp .rax (imm t)]

/-- `r11` nonzero unless the nonce is 12 bytes long, the additional data at
most 16 and there are one or two slices (`r11` starts at `nonce_len - 12`,
and each test leaves it as it was or makes it nonzero); `CF` unless there
are one or two. -/
def frontArgs : List Instr :=
  [.mov .r11 (.reg .rcx), .alu .sub .r11 (imm 12), .alu .cmp .r9 (imm 17), .cmov .ae .r11 (.reg .r9),
    .mov .rax (.mem (at_ .rsp 16)), .alu .sub .rax (imm 1), .alu .cmp .rax (imm 2), .cmov .ae .r11 (.reg .rax)]

/-- With one or two slices, `r11` made nonzero unless at most 16 bytes of
text follow the whole blocks of the first slice (of length `a`, in `r10`),
and the first slice is at least 256 bytes long if the text is (and always,
if `long`). -/
def frontSlice (long : Bool) : List Instr :=
  [.mov .r10 (.mem (at_ .rsp 8)), .mov .r10 (.mem (at_ .r10 8)),
    .mov .rax (.reg .r10), .shift .shr .rax 4, .shift .shl .rax 4, .alu .add .rax (imm 16),
    .alu .cmp .rax (.mem (at_ .rsp 32)), .cmov .ae .rax (.reg .r11), .alu .or .r11 (.reg .rax),
    .mov .rax (.mem (at_ .rsp 32))] ++ (if long then [.alu .or .rax (imm 256)] else []) ++
  [.shift .shr .rax 8, .alu .cmp .r10 (imm 256), .cmov .ae .rax (.reg .r11), .alu .or .r11 (.reg .rax)]

/-- The tests of `frontArgs` and `frontSlice long`; `ZF` if all pass. -/
def frontCore (long : Bool) : Prog isa :=
  .seq (.block frontArgs)
    (.seq (.ite .ae (.block []) (.block (frontSlice long))) (.block [.alu .test .r11 (.reg .r11)]))

/-- From the entry, with the arguments where the caller put them: `ZF` if the
text is a TLS record's (a 12-byte nonce, at most 16 bytes of additional
data, and one or two slices, the second ending at most 16 bytes after the
first's whole blocks; `frontSlice long`). Only `rax`, `r10` and `r11` change; on
512-bit registers (`long`) a text shorter than 256 bytes leaves after the
first comparison. -/
def frontTest (long : Bool) : Prog isa :=
  if long then .seq (.block (frontLen 256)) (.ite .b (.block []) (frontCore long)) else frontCore long

end VG.Impl.AesGcm.X86_64.SealGather
