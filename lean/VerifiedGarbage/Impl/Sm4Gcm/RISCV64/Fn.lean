module

public import VerifiedGarbage.Impl.Sm4Gcm.RISCV64
public import VerifiedGarbage.Impl.StackScratch.RISCV64.Args
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64
public import VerifiedGarbage.Impl.Frame.RISCV64.Args

/-!
# SM4-GCM on RISC-V, as emitted

Each function, on its stack scratch (`Impl.StackScratch.RISCV64`),
followed by its cleanup, `Impl.Scrub.RISCV64.scrubAll`, which zeroes all the
stack their frames use and clears the caller-saved registers but the
result's bits.
-/

@[expose] public section

namespace VG.Impl.Sm4Gcm.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed framedArgs)

open VG.RISCV64 VG.Impl.Scrub.RISCV64 VG.Impl.StackScratch.RISCV64

/-- `vg_sm4_gcm_init`, then its cleanup. -/
def init : Prog isa :=
  framed (scrubAll 0 5808 (withStackScratch 2560 .a2 VG.Impl.Sm4Gcm.RISCV64.init))

/-- `vg_sm4_gcm_seal`, then its cleanup. -/
def «seal» : Prog isa :=
  framed (scrubAll 0 5824 (withStackScratchArgs 2576 0 VG.Impl.Sm4Gcm.RISCV64.«seal»))

/-- `vg_sm4_gcm_open`, then its cleanup, in a frame that holds its frame record
and a copy of its argument on the stack. -/
def «open» : Prog isa :=
  framedArgs 1 <| scrubAll 32 5824 (withStackScratchArgs 2576 1 VG.Impl.Sm4Gcm.RISCV64.«open»)

/-- `vg_sm4_gcm_stream_encrypt`, then its cleanup. -/
def streamEncrypt : Prog isa :=
  framed (scrubAll 0 5808 (withStackScratch 2560 .a6 VG.Impl.Sm4Gcm.RISCV64.streamEncrypt))

/-- `vg_sm4_gcm_stream_decrypt`, then its cleanup. -/
def streamDecrypt : Prog isa :=
  framed (scrubAll 0 5808 (withStackScratch 2560 .a6 VG.Impl.Sm4Gcm.RISCV64.streamDecrypt))

/-- `vg_sm4_gcm_stream_finish`, then its cleanup. -/
def streamFinish : Prog isa :=
  framed (scrubAll 0 5808 (withStackScratch 2560 .a5 VG.Impl.Sm4Gcm.RISCV64.streamFinish))

/-- `vg_sm4_gcm_stream_verify`, then its cleanup. -/
def streamVerify : Prog isa :=
  framed (scrubAll 32 5808 (withStackScratch 2560 .a6 VG.Impl.Sm4Gcm.RISCV64.streamVerify))

end VG.Impl.Sm4Gcm.RISCV64.Fn
