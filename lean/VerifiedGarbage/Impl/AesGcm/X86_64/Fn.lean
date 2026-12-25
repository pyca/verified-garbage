module

public import VerifiedGarbage.Impl.AesGcm.X86_64.BoundedSeal

public import VerifiedGarbage.Impl.AesGcm.X86_64
public import VerifiedGarbage.Impl.AesGcm.X86_64.Short
public import VerifiedGarbage.Impl.AesGcm.X86_64.FastOpen
public import VerifiedGarbage.Impl.Gcm.X86_64.Flag
public import VerifiedGarbage.Impl.AesGcm.X86_64.OpenToSplit
public import VerifiedGarbage.Impl.AesGcm.X86_64.OpenTo
public import VerifiedGarbage.Impl.AesGcm.X86_64.SealGather
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.ForwardCall.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Scrub.X86_64.InRecord

/-! # AES-GCM on x86-64: the functions as emitted

Each function, over the callees `c`, in a frame whose size its
implementations decide (`n` bytes of stack in all), then its cleanup
(`Impl.Scrub.X86_64.scrubAll v rb n`): every vector register at the level
`v` and every caller-saved register but the `rb` bits of the result
cleared, and the `n` bytes of stack its frames and calls use wiped.
-/

@[expose] public section

namespace VG.Impl.AesGcm.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)
open VG.Impl.StackScratch.X86_64 (withStackScratch withStackArgScratch)

/-- `Spec.Gcm.initApi`'s function as emitted, in `n` bytes of stack. -/
def init.body (v : VecLevel) (n : Nat) (c : Callees) : Prog isa :=
  scrubAll v 0 n (withStackScratch (n - 8) .rcx (Impl.AesGcm.X86_64.init c))

/-- `init.body` saving its own frame record. -/
def init (v : VecLevel) (n : Nat) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.framed (init.body v n c)

/-- `Spec.Gcm.streamInitApi`'s function as emitted, in `n` bytes of stack. -/
def streamInit.body (v : VecLevel) (n : Nat) (c : Callees) : Prog isa :=
  scrubAll v 0 n (withStackScratch (n - 8) .r8 (Impl.AesGcm.X86_64.streamInit c))

/-- `streamInit.body` saving its own frame record. -/
def streamInit (v : VecLevel) (n : Nat) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.framed (streamInit.body v n c)

/-- `Spec.Gcm.streamAadApi`'s function as emitted, in `n` bytes of stack. -/
def streamAad.body (v : VecLevel) (n : Nat) (c : Callees) : Prog isa :=
  scrubAll v 0 n (withStackScratch (n - 8) .r9 (Impl.AesGcm.X86_64.streamAad c))

/-- `streamAad.body` saving its own frame record. -/
def streamAad (v : VecLevel) (n : Nat) (c : Callees) : Prog isa :=
  Impl.Frame.X86_64.framed (streamAad.body v n c)

/-- `Spec.Gcm.streamFinishApi`'s function as emitted, in `n` bytes of stack. -/
def streamFinish (v : VecLevel) (n : Nat) (c : Callees) : Prog isa :=
  scrubAll v 0 n (withStackArgScratch (n - 8) 0 (Impl.AesGcm.X86_64.streamFinish c))

/-- `Spec.Gcm.streamVerifyApi`'s function as emitted, in `n` bytes of stack. -/
def streamVerify (v : VecLevel) (n : Nat) (c : Callees) : Prog isa :=
  scrubAll v 32 n (withStackArgScratch (n - 8) 1 (Impl.AesGcm.X86_64.streamVerify c))

/-! ## On a prepared key context

Each function below reads its stack arguments in its own code, so it is
called by a forwarding call from inside a frame record in Go's shape
(`fwdScrub`), which copies them where its code reads them: `name` is the
name of that callee, an internal function.

`short` and `fin` are the variant's (`GcmImpl.short`, `GcmImpl.fin`); `cp`
are the callees with the whole-blocks functions on prepared powers, and `t`
the count of powers that chooses them (`Impl.Gcm.X86_64.Flag.onFlag`). -/

/-- Code `c` that reads `m` stack arguments where the ABI puts them, called
by a forwarding call (`forwardG bytes 16`) from inside a Go-shaped frame
record (`goFramed`), the whole `stack + bytes + 8` bytes it uses wiped on
return (`scrubAll v rb`). Each `bytes` is the least, at least `8 * m` and
8 more than a multiple of 32, so that `c`'s frame keeps its alignment to 32
bytes relative to the caller's stack pointer (`bytes + 24`, the record, the
copies and the return address, a multiple of 32): open_to's 56 bytes
measured up to 50% slower on 15-byte records with AVX, its 72 as fast as
before. The wipe is `scrubAllRec`'s, whose 32-byte stores the record leaves
where they were without it. -/
def fwdScrub (v : VecLevel) (rb stack bytes m : Nat) (name : String) (c : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed
    (Impl.Scrub.X86_64.scrubAllRec v rb (stack + bytes + 8) (Impl.ForwardCall.X86_64.forwardG bytes 16 m name c))

/-- `vg_aes_gcm_open`'s code calling `c` (`GcmImpl.openCode`). -/
def openCode (short : Bool) (c : Callees) : Prog isa :=
  if short then Impl.AesGcm.X86_64.Short.«open» c else Impl.AesGcm.X86_64.«open» c

/-- `open`'s code on prepared powers calling `c` (`GcmImpl.openCodeP`). -/
def openCodeP (short : Bool) (c : Callees) : Prog isa :=
  if short then
    Impl.AesGcm.X86_64.Short.«open» c Impl.AesGcm.X86_64.Short.powersP
      (Impl.AesGcm.X86_64.FastOpen.sel c (Impl.AesGcm.X86_64.Short.openLong c)) Impl.AesGcm.X86_64.Short.ghashP
  else
    Impl.AesGcm.X86_64.FastOpen.openFin
      (Impl.AesGcm.X86_64.FastOpen.sel c (Impl.AesGcm.X86_64.Short.openLong c) Impl.AesGcm.X86_64.Short.finKsA true)

/-- `Spec.Gcm.openPreparedApi`'s function on the key context alone, as emitted. -/
def openW (v : VecLevel) (short : Bool) (c : Callees) (name : String) : Prog isa :=
  fwdScrub v 32 2632 40 4 name (withStackArgScratch 2608 4 (openCode short c))

/-- `Spec.Gcm.streamEncryptPreparedApi`'s function on the key context alone, as emitted. -/
def streamEncryptW (v : VecLevel) (c : Callees) (name : String) : Prog isa :=
  fwdScrub v 0 2608 8 1 name (withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncrypt c))

/-- `Spec.Gcm.streamDecryptPreparedApi`'s function on the key context alone, as emitted. -/
def streamDecryptW (v : VecLevel) (c : Callees) (name : String) : Prog isa :=
  fwdScrub v 0 2608 8 1 name (withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamDecrypt c))

/-- `Spec.Gcm.openPreparedApi`'s function, as `sealP`. -/
def openP (v : VecLevel) (t : Nat) (short : Bool) (cp c : Callees) (name : String) : Prog isa :=
  fwdScrub v 32 2632 40 4 name (Impl.Gcm.X86_64.Flag.onFlag t (withStackArgScratch 2608 4 (openCodeP short cp))
    (withStackArgScratch 2608 4 (openCode short c)))

/-- `Spec.Gcm.streamEncryptPreparedApi`'s function, as `sealP`. -/
def streamEncryptP (v : VecLevel) (t : Nat) (cp c : Callees) (name : String) : Prog isa :=
  fwdScrub v 0 2608 8 1 name (Impl.Gcm.X86_64.Flag.onFlag t
    (withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncrypt cp))
    (withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncrypt c)))

/-- `streamEncryptP` with the whole blocks of the prepared key by `f`, the
out-of-place `vg_aes_gcm_seal_blocks`, in place. -/
def streamEncryptPS (v : VecLevel) (t : Nat) (cp c : Callees) (f : Fn) (name : String) : Prog isa :=
  fwdScrub v 0 2608 8 1 name (Impl.Gcm.X86_64.Flag.onFlag t
    (withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncryptTo cp f))
    (withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncrypt c)))

/-- `streamEncryptPS` at the level `w` where a seal leaf `f` is given,
`streamEncryptP` at `v` where none is. -/
def streamEncryptPO (v w : VecLevel) (t : Nat) (cp c : Callees) (name : String) : Option Fn → Prog isa
  | some f => streamEncryptPS w t cp c f name
  | none => streamEncryptP v t cp c name

/-- `Spec.Gcm.streamDecryptPreparedApi`'s function, as `sealP`. -/
def streamDecryptP (v : VecLevel) (t : Nat) (cp c : Callees) (name : String) : Prog isa :=
  fwdScrub v 0 2608 8 1 name (Impl.Gcm.X86_64.Flag.onFlag t
    (withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamDecrypt cp))
    (withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamDecrypt c)))

/-- `Spec.Gcm.openToPreparedApi`'s function on the key context alone, calling
`S` (`vg_aes_gcm_open_split`), as emitted. -/
def openToW (v : VecLevel) (S : Fn) (name : String) : Prog isa :=
  fwdScrub v 32 2776 72 6 name (withStackArgScratch 2624 6 (Impl.AesGcm.X86_64.OpenToSplit.openToSplit S))

/-- `vg_aes_gcm_open_to`'s code on prepared powers: in one pass from `thr`
bytes on by `fS` if `sel`, else by a copy and `fO`. -/
def openToCodeP (sel : Bool) (w : Impl.ChaCha20Poly1305.X86_64.SealGather.Width) (fO fS : Fn) : Prog isa :=
  if sel then Impl.AesGcm.X86_64.OpenToSplit.openToSel Impl.AesGcm.X86_64.OpenToSplit.thr w fO fS
  else Impl.AesGcm.X86_64.OpenTo.openTo w fO

/-- `Spec.Gcm.openToPreparedApi`'s function, by the count `t` on the
prepared powers (`openToCodeP`) or on the key context (`openToW`'s), as
emitted. -/
def openToP (v : VecLevel) (t : Nat) (sel : Bool) (w : Impl.ChaCha20Poly1305.X86_64.SealGather.Width)
    (fO fS S : Fn) (name : String) : Prog isa :=
  fwdScrub v 32 2776 72 6 name (Impl.Gcm.X86_64.Flag.onFlag t (openToCodeP sel w fO fS)
    (withStackArgScratch 2624 6 (Impl.AesGcm.X86_64.OpenToSplit.openToSplit S)))

end VG.Impl.AesGcm.X86_64.Fn
