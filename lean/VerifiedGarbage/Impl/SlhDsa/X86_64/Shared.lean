module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fn
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.ClearAll

/-! # SLH-DSA (SHAKE) on x86-64: code shared by the implementations of `thash4`

Each implementation (`thash4`, `T`, and `wotsLeaves4` over it) has its own
entry for each function: it puts `T`'s address in a frame
(`Impl.ForwardCall.X86_64.forwardAt`), then `wotsLeaves4`'s for key generation
and signing (`slotShake`) and that of the leaves of a subtree of FORS for signing, and calls code that is the same for every
implementation, which calls `thash4` through that slot (`call qword ptr [rsp + d]`) and every other function it
calls by a name of its own (`slotC`). The entry's cleanup is over the stack its
frame and its calls add too, and is a call of a function (`scrubAllShared`).
Every entry's cleans the 216 bytes that SHA2's signing uses, so that there is
one such function for each level of the vector registers.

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
open VG.Impl.Scrub.X86_64 (VecLevel scrubAllShared)

/-- The bytes of stack the push of a frame of SLH-DSA's code takes: `push`
of registers or `sub rsp`. `none` for any other push, whose frame `slotC`
leaves as it is. -/
def pushBytes : Instr → Option Nat
  | .push rs => some (8 * rs.length)
  | .subRsp n => some n
  | _ => none

/-- Whether `c` calls one of the functions `ts` names, directly or through
the functions it calls. -/
def callsAny (ts : List (String × Nat)) : Prog isa → Bool
  | .block _ => false
  | .seq a b | .ite _ a b => callsAny ts a || callsAny ts b
  | .loop b _ => callsAny ts b
  | .call n b => ts.any (·.1 == n) || callsAny ts b
  | .frame _ b _ => callsAny ts b
  | .icall .. => false

/-- `c`, `d` bytes below the stack pointer on entry to the shared code, with
its calls of each function `(t, j)` of `ts` made through its slot `j` bytes
above that, its calls of each function `(t, t', j)` of `ws` made through a
slot `j` that holds `t'`, whose code is `t`'s changed in the same way, and its
other calls of functions that call one of `ts` renamed
`rn n ++ "_s" ++ toString e`, `e` how far the slot `j₀` is above the
callee's stack pointer on entry. -/
def slotCW (ws : List (String × String × Nat)) (ts : List (String × Nat)) (j₀ : Nat) (rn : String → String) :
    Nat → Prog isa → Prog isa
  | _, .block is => .block is
  | d, .seq a b => .seq (slotCW ws ts j₀ rn d a) (slotCW ws ts j₀ rn d b)
  | d, .ite k a b => .ite k (slotCW ws ts j₀ rn d a) (slotCW ws ts j₀ rn d b)
  | d, .loop b k => .loop (slotCW ws ts j₀ rn d b) k
  | d, .call n b =>
    match ts.find? (·.1 == n) with
    | some (_, j) => .icall (.callm { base := .rsp, disp := ((d + j : Nat) : Int) }) n b (.block [])
    | none =>
      match ws.find? (·.1 == n) with
      | some (_, n', j) =>
        .icall (.callm { base := .rsp, disp := ((d + j : Nat) : Int) }) n' (slotCW ws ts j₀ rn (d + 8) b) (.block [])
      | none =>
        if callsAny ts b then .call (rn n ++ "_s" ++ toString (d + 8 + j₀)) (slotCW ws ts j₀ rn (d + 8) b)
        else .call n b
  | d, .frame i b k =>
    match pushBytes i with
    | some e => .frame i (slotCW ws ts j₀ rn (d + e) b) k
    | none => .frame i b k
  | _, .icall i n b nx => .icall i n b nx

/-- `slotCW` with every function that has a slot called as it is. -/
abbrev slotCL (ts : List (String × Nat)) (j₀ : Nat) (rn : String → String) : Nat → Prog isa → Prog isa :=
  slotCW [] ts j₀ rn

/-- `slotCL` for the one function `t`, whose slot is `j` bytes above the
shared code's stack pointer on entry. -/
abbrev slotC (t : String) (j : Nat) : Nat → Prog isa → Prog isa := slotCL [(t, j)] j id

/-- The name of an implementation's `wotsLeaves4`, or of its leaves of a
subtree of FORS, named `w` before its calls
of `thash4` are made through its slot, which is then 136 bytes above the
stack pointer on entry, as `slotCW` names what it changes. -/
def wotsSlotted (w : String) : String := w ++ "_s136"

/-- `c` with its calls of `thash4` made through the slot `j` bytes above the
shared code's stack pointer on entry, and those of `wotsLeaves4`, which calls
`thash4` in that way too, through the slot after it. So the implementations of
`thash4` that differ in nothing else share one `wotsLeaves4`. -/
def slotShake (f : Shake.Fns) (j : Nat) : Prog isa → Prog isa :=
  slotCW [(f.wotsName, wotsSlotted f.wotsName, j + 8)] [(f.t4name, j)] j id 0

/-- The names of the functions in those slots, in their order. -/
def shakeNames (f : Shake.Fns) : List String := [f.t4name, wotsSlotted f.wotsName]

/-- `slotShake` for signing: the calls of the leaves of a subtree of FORS,
which call `thash4` as `wotsLeaves4` does, are made through a third slot. -/
def slotShakeS (f : Shake.Fns) (j : Nat) : Prog isa → Prog isa :=
  slotCW [(f.wotsName, wotsSlotted f.wotsName, j + 8), (f.leavesName, wotsSlotted f.leavesName, j + 16)] [(f.t4name, j)] j id 0

/-- The names of the functions in signing's slots, in their order. -/
def shakeNamesS (f : Shake.Fns) : List String := [f.t4name, wotsSlotted f.wotsName, wotsSlotted f.leavesName]

/-- The name of SHAKE's `thash4` for outputs of `n` bytes, with the suffix
`sfx` of its implementation. -/
def t4Name (n : Nat) (sfx : String) : String := s!"vg_slhdsa_shake_thash4_n{n}{sfx}"

/-- The functions of the parameter set `p`, named `set`, over the `thash4`
`t4` named `t4name`, the `wotsLeaves4` `wots` named `wotsName` and the
leaves of a subtree of FORS `leaves` named `leavesName`, by the
names of the shared code. -/
def fnsShared (p : Spec.SlhDsa.Params) (t4name : String) (t4 : Prog isa) (wotsName : String) (wots : Prog isa)
    (leavesName : String) (leaves : Prog isa)
    (set : String) : Shake.Fns where
  t4name := t4name
  t4 := t4
  wotsName := wotsName
  wots := wots
  leavesName := leavesName
  leaves := leaves
  levelsName := s!"vg_slhdsa_levels_n{p.n}"
  xmssName := s!"vg_slhdsa_xmss_{set}"
  forsName := s!"vg_slhdsa_fors_{set}"

/-- `vg_slhdsa_shake_{set}_keygen{sfx}`, as emitted: its cleanup over a call,
with the addresses of `thash4` and `wotsLeaves4` at the top of a frame of 128
bytes, of `vg_slhdsa_shake_{set}_keygen_shared`. The first slot is 120 bytes above the shared
code's stack pointer, so that the tree code it calls is the code signing
calls, whose slot is there too. -/
def keyGen.body (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  scrubAllShared v 0 216 (ForwardCall.X86_64.forwardAt 128 14 (shakeNames f) s!"vg_slhdsa_shake_{set}_keygen_shared"
    (slotShake f 120 (Shake.keyGen p f)))

/-- `keyGen.body` in a frame record of Go's shape (`goFramed`). -/
def keyGen (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed (keyGen.body v p f set)

/-- The name of the signing code that signing and deterministic signing
share. -/
def signBodyName (set : String) : String := s!"vg_slhdsa_shake_{set}_sign_body"

/-- The name `slotCW` gives it, called from a frame of 16 bytes with `thash4`'s slot
24 bytes above the stack pointer of the code that calls it. -/
def signBodySlotted (set : String) : String := signBodyName set ++ "_s48"

/-- `vg_slhdsa_shake_{set}_sign{sfx}`, as emitted: its cleanup over a call,
with its two stack arguments and the addresses of `thash4`, `wotsLeaves4` and
the leaves of a subtree of FORS in a frame of 40 bytes, of `vg_slhdsa_shake_{set}_sign_shared`, which calls the signing code with its
stack arguments forwarded in a frame of 16 bytes, as deterministic signing
does. -/
def sign.body (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  scrubAllShared v 32 216 (ForwardCall.X86_64.forwardSG 40 16 2 (shakeNamesS f) s!"vg_slhdsa_shake_{set}_sign_shared"
    (slotShakeS f 24 (ForwardCall.X86_64.forward 16 2 (signBodyName set) (Shake.sign p f))))

/-- `sign.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where `sign.body` reads them. -/
def sign (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed (sign.body v p f set)

/-- `vg_slhdsa_shake_{set}_sign_deterministic{sfx}`, as emitted: its cleanup
over a call, with its stack argument, then the address of the shared signing
code (unused, so that the next slots are where signing's are), then `thash4`'s,
`wotsLeaves4`'s and those of the leaves of a subtree of FORS, in a frame of 40 bytes, of
`vg_slhdsa_shake_{set}_sign_deterministic_shared`, which calls the signing
code (`Fn.signDetBody`) with `thash4`'s slot 24 bytes above its stack pointer
on entry, as signing does. -/
def signDeterministic.body (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  scrubAllShared v 32 216 (ForwardCall.X86_64.forwardSG 40 16 1 (signBodySlotted set :: shakeNamesS f)
    s!"vg_slhdsa_shake_{set}_sign_deterministic_shared"
    (slotShakeS f 24 (Fn.signDetBody p (signBodyName set) (Shake.sign p f))))

/-- `signDeterministic.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where `signDeterministic.body` reads them. -/
def signDeterministic (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed (signDeterministic.body v p f set)

/-- `vg_slhdsa_shake_{set}_verify{sfx}`, as emitted: its cleanup over a
call, with its two stack arguments and `thash4`'s address in a frame of 24
bytes, of `vg_slhdsa_shake_{set}_verify_shared`. -/
def verify.body (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  scrubAllShared v 32 216 (ForwardCall.X86_64.forwardSG 24 16 2 [f.t4name] s!"vg_slhdsa_shake_{set}_verify_shared"
    (slotC f.t4name 24 0 (Verify.verify p f (Verify.VFns.ofVariant p f set ""))))

/-- `verify.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where `verify.body` reads them. -/
def verify (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed (verify.body v p f set)

/-! ## SHA2

SHA2's code calls six functions of its implementation: `thash4`,
`wotsLeaves4`, the leaves of a subtree of FORS, the compression function, and SHA-256's streaming `update` and
`finalize` (`init` is the same for every implementation). The calls of
`thash4` of the second and third are made through the slot too, as SHAKE's are. Their slots are
consecutive, in that order, the first where SHAKE has `thash4`'s; verification
has those of `thash1` and of the chains of a WOTS⁺ signature in place of
the second and third, and key generation has no third. The functions above them
keep the names of `Sha2.Fns.ofVariant`, without the implementation's suffix
(`stripSfx`). -/

/-- `n` without the suffix `sfx`. -/
def stripSfx (sfx n : String) : String :=
  if n.toList.drop (n.length - sfx.length) == sfx.toList then String.ofList (n.toList.take (n.length - sfx.length)) else n

/-- The name of the function of the chains of a WOTS⁺ signature, named `c`
before its calls of `thash4` are made through its slot, which is then 112
bytes above the stack pointer on entry, as `slotCW` names what it changes. -/
def chainsSlotted (c : String) : String := c ++ "_s112"

/-- The functions of SHA2's implementation that verification calls and their
slots, the first `j` bytes above the shared code's stack pointer on entry, but
for the chains', whose slot is the third. -/
def sha2TargetsV (f : Sha2.Fns) (g : Sha2.VFns) (j : Nat) : List (String × Nat) :=
  [(f.t4name, j), (g.t1name, j + 8), (f.cName, j + 24), (f.hs.updN, j + 32), (f.hs.finN, j + 40)]

/-- Their names, in the order of their slots. -/
def sha2NamesV (f : Sha2.Fns) (g : Sha2.VFns) : List String :=
  [f.t4name, g.t1name, chainsSlotted g.chainsName, f.cName, f.hs.updN, f.hs.finN]

/-- The function of the chains, its name once its calls of `thash4` are made
through a slot, and its own slot, as in `slotCW`. -/
def sha2Chains (g : Sha2.VFns) (j : Nat) : List (String × String × Nat) :=
  [(g.chainsName, chainsSlotted g.chainsName, j + 16)]

/-- Those that signing calls, but for `wotsLeaves4` and the leaves of a
subtree of FORS, whose slots are the second and third. -/
def sha2Targets (f : Sha2.Fns) (j : Nat) : List (String × Nat) :=
  [(f.t4name, j), (f.cName, j + 24), (f.hs.updN, j + 32), (f.hs.finN, j + 40)]

/-- Their names, in the order of their slots. -/
def sha2Names (f : Sha2.Fns) : List String :=
  [f.t4name, wotsSlotted f.wotsName, wotsSlotted f.leavesName, f.cName, f.hs.updN, f.hs.finN]

/-- `wotsLeaves4`, its name once its calls of `thash4` are made through a
slot, and its own slot, as in `slotCW`. -/
def sha2Wots (f : Sha2.Fns) (j : Nat) : List (String × String × Nat) := [(f.wotsName, wotsSlotted f.wotsName, j + 8)]

/-- Those of signing: `wotsLeaves4` and the leaves of a subtree of FORS. -/
def sha2Leaves (f : Sha2.Fns) (j : Nat) : List (String × String × Nat) :=
  [(f.wotsName, wotsSlotted f.wotsName, j + 8), (f.leavesName, wotsSlotted f.leavesName, j + 16)]

/-- `c` with the calls of the functions `ts` and `ws` made through their
slots, the first `j` bytes above the shared code's stack pointer on entry. -/
def slotSha2 (ws : Nat → List (String × String × Nat)) (ts : Nat → List (String × Nat)) (sfx : String) (j : Nat) :
    Prog isa → Prog isa :=
  slotCW (ws j) (ts j) j (stripSfx sfx) 0

/-- The name of the signing code that SHA2's signing and deterministic
signing share. -/
def signBodyNameSha2 (set : String) : String := s!"vg_slhdsa_sha2_{set}_sign_body"

/-- The name `slotCL` gives it. -/
def signBodySlottedSha2 (set : String) : String := signBodyNameSha2 set ++ "_s48"

/-- The functions of SHA2's implementation that key generation calls,
`thash4` and the compression function, and their slots, `wotsLeaves4`'s
between them. -/
def sha2TargetsKG (f : Sha2.Fns) (j : Nat) : List (String × Nat) :=
  [(f.t4name, j), (f.cName, j + 16)]

/-- Their names, in the order of their slots. -/
def sha2NamesKG (f : Sha2.Fns) : List String := [f.t4name, wotsSlotted f.wotsName, f.cName]

/-- `vg_slhdsa_sha2_{set}_keygen{sfx}`, as emitted: as SHAKE's, with the slots
of its functions (`sha2TargetsKG`) at the top of a frame of 136 bytes. -/
def keyGenSha2.body (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  scrubAllShared v 0 216 (ForwardCall.X86_64.forwardAt 136 14 (sha2NamesKG f) s!"vg_slhdsa_sha2_{set}_keygen_shared"
    (slotSha2 (sha2Wots f) (sha2TargetsKG f) sfx 120 (Sha2.keyGen p f)))

/-- `keyGenSha2.body` in a frame record of Go's shape (`goFramed`). -/
def keyGenSha2 (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed (keyGenSha2.body v p f set sfx)

/-- `vg_slhdsa_sha2_{set}_sign{sfx}`, as emitted: as SHAKE's. -/
def signSha2.body (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  scrubAllShared v 32 216 (ForwardCall.X86_64.forwardSG 64 16 2 (sha2Names f) s!"vg_slhdsa_sha2_{set}_sign_shared"
    (slotSha2 (sha2Leaves f) (sha2Targets f) sfx 24 (ForwardCall.X86_64.forward 16 2 (signBodyNameSha2 set) (Sha2.sign p f))))

/-- `signSha2.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where `signSha2.body` reads them. -/
def signSha2 (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed (signSha2.body v p f set sfx)

/-- `vg_slhdsa_sha2_{set}_sign_deterministic{sfx}`, as emitted: as SHAKE's. -/
def signDeterministicSha2.body (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  scrubAllShared v 32 216 (ForwardCall.X86_64.forwardSG 64 16 1 (signBodySlottedSha2 set :: sha2Names f)
    s!"vg_slhdsa_sha2_{set}_sign_deterministic_shared"
    (slotSha2 (sha2Leaves f) (sha2Targets f) sfx 24 (Fn.signDetBody p (signBodyNameSha2 set) (Sha2.sign p f))))

/-- `signDeterministicSha2.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where `signDeterministicSha2.body` reads them. -/
def signDeterministicSha2 (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed (signDeterministicSha2.body v p f set sfx)

/-- `vg_slhdsa_sha2_{set}_verify{sfx}`, as emitted: as SHAKE's. -/
def verifySha2.body (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (g : Sha2.VFns) (set sfx : String) : Prog isa :=
  scrubAllShared v 32 216 (ForwardCall.X86_64.forwardSG 64 16 2 (sha2NamesV f g) s!"vg_slhdsa_sha2_{set}_verify_shared"
    (slotSha2 (sha2Chains g) (sha2TargetsV f g) sfx 24 (Sha2.verify p f g.toVFns)))

/-- `verifySha2.body` in a frame record of Go's shape (`goFramed`), above which its stack
arguments sit 16 bytes higher than the ABI has them, where `verifySha2.body` reads them. -/
def verifySha2 (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (g : Sha2.VFns) (set sfx : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed (verifySha2.body v p f g set sfx)

end VG.Impl.SlhDsa.X86_64.Shared
