module

public import VerifiedGarbage.Impl.AesGcm.X86_64.SealGather
public import VerifiedGarbage.Impl.AesGcm.X86_64.Short

/-!
# AES-GCM on x86-64: the whole blocks of a text whose prefix is elsewhere

The blocks around the call of a whole-blocks function that runs out of
place on the whole blocks at `src`, which `vg_aes_gcm_open_split`
(`OpenSplit.prefix`) and the gathering of `DirectGather` (`firstBlocks`)
make: the test whether there are any (`preTest`), the call's arguments
(`preArgs`), and the total length put back where `oneBlocks` keeps the
length of what it encrypts (`fixTlen`).
-/

@[expose] public section

namespace VG.Impl.AesGcm.X86_64.SealSplit

open VG.X86_64
open VG.Impl.AesGcm.X86_64 (at_ imm ptr Callees Fn save restore tagOut oneAad oneBlocks oneCrypt oneTag copyLoop
  stO roundsO alenO tlenO dataO lenO auxO tlO aadO bScrO)

/-- The number of whole blocks at `src` into `rax`, `ZF` if none. -/
def preTest : List Instr :=
  [.mov .rax (.mem (at_ .r15 tlenO)), .shift .shr .rax 4, .alu .test .rax (.reg .rax)]

/-- The arguments `(ctx, rounds, counter, y, src, n, dst, n, scratch)` of the
call for the `rax` whole blocks at `src`, with `scratch`, `n` and `dst` in `rax`,
`r10` and `r11`, to be pushed. -/
def preArgs : List Instr :=
  ([.mov .rdi (.reg .r13), .mov .rsi (.mem (at_ .r15 roundsO))] : List Instr) ++ ptr .rdx .r14 48 ++
    ptr .rcx .r14 16 ++ ([.mov .r8 (.mem (at_ .r15 tlO)), .mov .r9 (.reg .rax), .mov .r10 (.reg .rax),
      .mov .r11 (.mem (at_ .r15 dataO))] : List Instr) ++ ptr .rax .r15 bScrO

/-- The total length put back where `oneBlocks` kept the length of what it
encrypted. -/
def fixTlen : List Instr :=
  [.mov .rax (.mem (at_ .r15 auxO)), .store (at_ .r15 tlenO) .rax]

end VG.Impl.AesGcm.X86_64.SealSplit
