module

public import VerifiedGarbage.Impl.AesGcmSiv.X86_64RegShared
public import VerifiedGarbage.Impl.AesGcmSiv.X86_64Stitch
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots

/-! # AES-GCM-SIV on x86-64: the functions as emitted

`vg_aes_gcm_siv_seal` and `vg_aes_gcm_siv_open`: in registers, with
interleaved loops `lp` if any (`sealReg`, `openReg`, in 784 bytes of
stack), or over the callees `c` and the block function `e`, in 3856 bytes (and the 64 of its call)
(`sealSoft`, `openSoft`), and with the AVX2 copies, by the lengths unless
the code takes them already (`sealAvx2`, `openAvx2`). Each is followed by
its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every vector register at
the level `v` and every caller-saved register but the `rb` bits of the
result cleared, and its whole stack wiped.
-/

@[expose] public section

namespace VG.Impl.AesGcmSiv.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)
open VG.Impl.AesGcm.X86_64 (Callees Fn at_)
open VG.Impl.StackScratch.X86_64 (withStackArgScratch)
open VG.Impl.AesGcmSiv.X86_64Stitch (Loops)

/-- `seal` in registers, with the loops `lp` if any. -/
def regSealCode : Option Loops → Prog isa
  | some lp => Impl.AesGcmSiv.X86_64RegShared.sealL lp
  | none => Impl.AesGcmSiv.X86_64RegShared.seal

/-- `open` in registers, as `regSealCode`. -/
def regOpenCode : Option Loops → Prog isa
  | some lp => Impl.AesGcmSiv.X86_64RegShared.openL lp
  | none => Impl.AesGcmSiv.X86_64RegShared.open

/-- `seal` over the callees `c` and `e`, with the loops `lp` if any. -/
def sealCode (c : Callees) (e : Fn) (wide : Bool) : Option Loops → Prog isa
  | some lp => Impl.AesGcmSiv.X86_64Stitch.«seal» lp c e wide
  | none => Impl.AesGcmSiv.X86_64.«seal» c e wide

/-- `open` over the callees `c` and `e`, as `sealCode`. -/
def openCode (c : Callees) (e : Fn) (wide : Bool) : Option Loops → Prog isa
  | some lp => Impl.AesGcmSiv.X86_64Stitch.«open» lp c e wide
  | none => Impl.AesGcmSiv.X86_64.«open» c e wide

/-- Clears the carry flag exactly when `len ||| aad_len` is 128 or more. -/
def cmpLens : List Instr :=
  [.mov .rax (.mem (at_ .rsp 8)), .alu .or .rax (.reg .r8), .alu .cmp .rax (.imm 128)]

/-- `wide` when the text or the additional data is 128 bytes or more, and
`narrow` otherwise. -/
def bySize (wide narrow : Prog isa) : Prog isa :=
  .seq (.block cmpLens) (Code.iteCold .ae wide narrow)

/-- `seal` with the AVX2 copies: by the lengths unless `w`, where the code
takes them already. -/
def sealAvx2Code (c : Callees) (e : Fn) (w : Bool) (lp : Option Loops) : Prog isa :=
  if w then withStackArgScratch 3848 2 (sealCode c e true lp)
  else bySize (withStackArgScratch 3848 2 (sealCode c e true lp)) (withStackArgScratch 3848 2 (sealCode c e false lp))

/-- `open` with the AVX2 copies, as `sealAvx2Code`. -/
def openAvx2Code (c : Callees) (e : Fn) (w : Bool) (lp : Option Loops) : Prog isa :=
  if w then withStackArgScratch 3848 2 (openCode c e true lp)
  else bySize (withStackArgScratch 3848 2 (openCode c e true lp)) (withStackArgScratch 3848 2 (openCode c e false lp))

/-- `Spec.GcmSiv.sealApi`'s function in registers, as emitted. -/
def sealReg (v : VecLevel) (lp : Option Loops) : Prog isa :=
  scrubAll v 0 784 (withStackArgScratch 776 2 (regSealCode lp))

/-- `Spec.GcmSiv.openApi`'s function in registers, as emitted. -/
def openReg (v : VecLevel) (lp : Option Loops) : Prog isa :=
  scrubAll v 32 784 (withStackArgScratch 776 2 (regOpenCode lp))

/-- The bytes of stack a frame's push takes (`Emitter.frameBytes`). -/
def pushBytes : Instr → Nat
  | .push rs => 8 * rs.length
  | .subRsp bytes => bytes
  | _ => 0

/-- Where `n` is in `fns`, if it is. -/
def slotIdx (n : String) : List String → Option Nat
  | [] => none
  | f :: fs => if f = n then some 0 else (slotIdx n fs).map (· + 1)

/-- `c`, which runs with `rsp` at `off` bytes below its value on entry, with
its direct calls of the functions `fns` made instead through the words above
its `m` stack arguments, where `forwardS` stores their addresses
(`call qword ptr [rsp + disp]`): the code is then the same whichever
functions those are. Calls in the code of the functions it calls are left
as they are. -/
def slotify (m : Nat) (fns : List String) : Nat → Prog isa → Prog isa
  | off, .call n b =>
    match slotIdx n fns with
    | some i => .icall (.callm { base := .rsp, disp := ((off + 8 * (m + 1 + i) : Nat) : Int) }) n b (.block [])
    | none => .call n b
  | off, .seq a b => .seq (slotify m fns off a) (slotify m fns off b)
  | off, .ite k t e => .ite k (slotify m fns off t) (slotify m fns off e)
  | off, .loop b k => .loop (slotify m fns off b) k
  | off, .frame i b j => .frame i (slotify m fns (off + pushBytes i) b) j
  | _, c => c

/-- The functions that the code over `c` and `e` calls through slots. -/
def slotFns (c : Callees) (e : Fn) : List String := [c.ctr.name, c.key.name, c.gh.name, e.name]

/-- `body`, over `c` and `e` (with 2 stack arguments), emitted once as
`name`, which calls them through slots, called with their addresses. -/
def shared (name : String) (c : Callees) (e : Fn) (body : Prog isa) : Prog isa :=
  Impl.ForwardCall.X86_64.forwardS 56 2 (slotFns c e) name (slotify 2 (slotFns c e) 0 body)

/-- The name of the shared function `fn` of the code with the loops `lp`. -/
def sharedName (fn : String) (lp : Option Loops) : String :=
  fn ++ (if lp.isSome then "_stitch" else "") ++ "_shared"

/-- The shared function of `seal` over the callees, with the AVX2 copies if `wide`. -/
def sealSoftName (wide : Bool) (lp : Option Loops) : String :=
  sharedName (if wide then "vg_aes_gcm_siv_seal_wide" else "vg_aes_gcm_siv_seal") lp

/-- The shared function of `open` over the callees, as `sealSoftName`. -/
def openSoftName (wide : Bool) (lp : Option Loops) : String :=
  sharedName (if wide then "vg_aes_gcm_siv_open_wide" else "vg_aes_gcm_siv_open") lp

/-- The shared function of `seal` with the AVX2 copies, by the lengths unless `w`. -/
def sealAvx2Name (w : Bool) (lp : Option Loops) : String :=
  if w then sealSoftName true lp else sharedName "vg_aes_gcm_siv_seal_avx2" lp

/-- The shared function of `open` with the AVX2 copies, as `sealAvx2Name`. -/
def openAvx2Name (w : Bool) (lp : Option Loops) : String :=
  if w then openSoftName true lp else sharedName "vg_aes_gcm_siv_open_avx2" lp

/-- `Spec.GcmSiv.sealApi`'s function over `c` and `e`, as emitted. -/
def sealSoft (v : VecLevel) (c : Callees) (e : Fn) (wide : Bool) (lp : Option Loops) : Prog isa :=
  scrubAll v 0 3920 (shared (sealSoftName wide lp) c e (withStackArgScratch 3848 2 (sealCode c e wide lp)))

/-- `Spec.GcmSiv.openApi`'s function over `c` and `e`, as emitted. -/
def openSoft (v : VecLevel) (c : Callees) (e : Fn) (wide : Bool) (lp : Option Loops) : Prog isa :=
  scrubAll v 32 3920 (shared (openSoftName wide lp) c e (withStackArgScratch 3848 2 (openCode c e wide lp)))

/-- `Spec.GcmSiv.sealApi`'s function with the AVX2 copies, as emitted. -/
def sealAvx2 (v : VecLevel) (c : Callees) (e : Fn) (w : Bool) (lp : Option Loops) : Prog isa :=
  scrubAll v 0 3920 (shared (sealAvx2Name w lp) c e (sealAvx2Code c e w lp))

/-- `Spec.GcmSiv.openApi`'s function with the AVX2 copies, as emitted. -/
def openAvx2 (v : VecLevel) (c : Callees) (e : Fn) (w : Bool) (lp : Option Loops) : Prog isa :=
  scrubAll v 32 3920 (shared (openAvx2Name w lp) c e (openAvx2Code c e w lp))

end VG.Impl.AesGcmSiv.X86_64.Fn
