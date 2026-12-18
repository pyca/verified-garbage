module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fn
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots

/-! # SLH-DSA (SHAKE) on x86-64: code shared by the implementations of `thash4`

Each implementation of `thash4` (`T`) has its own entry for each function:
it puts `T`'s address in a frame (`Impl.ForwardCall.X86_64.forwardAt`) and
calls code that is the same for every implementation, which calls `thash4`
through that slot (`call qword ptr [rsp + d]`) and every other function it
calls by a name of its own (`slotC`). The entry's cleanup is the one of the
function it replaces, over the stack its frame and its call add.

`slotC t j d c` is `c`, run `d` bytes below the stack pointer on entry to the
shared code, whose slot is `j` bytes above it, with every call of `t` made
through the slot and every other call `n` of a function that calls `t`
(`callsT`) made a call of `n ++ "_s" ++ toString e`, where `e` is how far that
function's slot is above its own stack pointer on entry: its code depends on
that and on nothing else of where it is called from. Calls of functions that
do not call `t`, such as the Keccak sponge, stay as they are.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Shared

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- The bytes of stack the push of a frame of SLH-DSA's code takes: `push`
of registers or `sub rsp`. `none` for any other push, whose frame `slotC`
leaves as it is. -/
def pushBytes : Instr → Option Nat
  | .push rs => some (8 * rs.length)
  | .subRsp n => some n
  | _ => none

/-- Whether `c` calls `t`, directly or through the functions it calls. -/
def callsT (t : String) : Prog isa → Bool
  | .block _ => false
  | .seq a b | .ite _ a b => callsT t a || callsT t b
  | .loop b _ => callsT t b
  | .call n b => n == t || callsT t b
  | .frame _ b _ => callsT t b
  | .icall .. => false

/-- `c`, `d` bytes below the stack pointer on entry to the shared code, with
its calls of `t` made through the slot `j` bytes above that, and its other
calls renamed for where their slot is. -/
def slotC (t : String) (j : Nat) : Nat → Prog isa → Prog isa
  | _, .block is => .block is
  | d, .seq a b => .seq (slotC t j d a) (slotC t j d b)
  | d, .ite k a b => .ite k (slotC t j d a) (slotC t j d b)
  | d, .loop b k => .loop (slotC t j d b) k
  | d, .call n b =>
    if n = t then .icall (.callm { base := .rsp, disp := ((d + j : Nat) : Int) }) n b (.block [])
    else if callsT t b then .call (n ++ "_s" ++ toString (d + 8 + j)) (slotC t j (d + 8) b)
    else .call n b
  | d, .frame i b k =>
    match pushBytes i with
    | some e => .frame i (slotC t j (d + e) b) k
    | none => .frame i b k
  | _, .icall i n b nx => .icall i n b nx

/-- The name of SHAKE's `thash4` for outputs of `n` bytes, with the suffix
`sfx` of its implementation. -/
def t4Name (n : Nat) (sfx : String) : String := s!"vg_slhdsa_shake_thash4_n{n}{sfx}"

/-- The functions of the parameter set `p`, named `set`, over the `thash4`
`t4` named `t4name`, by the names of the shared code. -/
def fnsShared (p : Spec.SlhDsa.Params) (t4name : String) (t4 : Prog isa) (set : String) : Shake.Fns where
  t4name := t4name
  t4 := t4
  wotsName := s!"vg_slhdsa_shake_wots4_n{p.n}"
  levelsName := s!"vg_slhdsa_shake_levels_n{p.n}"
  xmssName := s!"vg_slhdsa_shake_xmss_{set}"
  forsName := s!"vg_slhdsa_shake_fors_{set}"

/-- `vg_slhdsa_shake_{set}_keygen{sfx}`, as emitted: its cleanup over a call,
with `thash4`'s address at the top of a frame of 120 bytes, of
`vg_slhdsa_shake_{set}_keygen_shared`. The slot is 120 bytes above the shared
code's stack pointer, so that the tree code it calls is the code signing
calls, whose slot is there too. -/
def keyGen (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  scrubAll v 0 176 (ForwardCall.X86_64.forwardAt 120 14 [f.t4name] s!"vg_slhdsa_shake_{set}_keygen_shared"
    (slotC f.t4name 120 0 (Shake.keyGen p f)))

/-- The name of the signing code that signing and deterministic signing
share. -/
def signBodyName (set : String) : String := s!"vg_slhdsa_shake_{set}_sign_body"

/-- The name `slotC` gives it, called from a frame of 16 bytes with the slot
24 bytes above the stack pointer of the code that calls it. -/
def signBodySlotted (set : String) : String := signBodyName set ++ "_s48"

/-- `vg_slhdsa_shake_{set}_sign{sfx}`, as emitted: its cleanup over a call,
with its two stack arguments and `thash4`'s address in a frame of 24 bytes,
of `vg_slhdsa_shake_{set}_sign_shared`, which calls the signing code with its
stack arguments forwarded in a frame of 16 bytes, as deterministic signing
does. -/
def sign (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  scrubAll v 32 176 (ForwardCall.X86_64.forwardS 24 2 [f.t4name] s!"vg_slhdsa_shake_{set}_sign_shared"
    (slotC f.t4name 24 0 (ForwardCall.X86_64.forward 16 2 (signBodyName set) (Shake.sign p f))))

/-- `vg_slhdsa_shake_{set}_sign_deterministic{sfx}`, as emitted: its cleanup
over a call, with its stack argument, then the address of the shared signing
code (unused, so that the next slot is where signing's is), then `thash4`'s,
in a frame of 24 bytes, of
`vg_slhdsa_shake_{set}_sign_deterministic_shared`, which calls the signing
code (`Fn.signDetBody`) with `thash4`'s slot 24 bytes above its stack pointer
on entry, as signing does. -/
def signDeterministic (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  scrubAll v 32 176 (ForwardCall.X86_64.forwardS 24 1 [signBodySlotted set, f.t4name]
    s!"vg_slhdsa_shake_{set}_sign_deterministic_shared"
    (slotC f.t4name 24 0 (Fn.signDetBody p (signBodyName set) (Shake.sign p f))))

/-- `vg_slhdsa_shake_{set}_verify{sfx}`, as emitted: its cleanup over a
call, with its two stack arguments and `thash4`'s address in a frame of 24
bytes, of `vg_slhdsa_shake_{set}_verify_shared`. -/
def verify (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  scrubAll v 32 144 (ForwardCall.X86_64.forwardS 24 2 [f.t4name] s!"vg_slhdsa_shake_{set}_verify_shared"
    (slotC f.t4name 24 0 (Verify.verify p f (Verify.VFns.ofVariant set ""))))

end VG.Impl.SlhDsa.X86_64.Shared
