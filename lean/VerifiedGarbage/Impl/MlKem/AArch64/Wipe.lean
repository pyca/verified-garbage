module

public import VerifiedGarbage.Impl.MlKem.AArch64.Kem
public import VerifiedGarbage.Impl.CallWipe.AArch64
public import VerifiedGarbage.Impl.Zeroize.AArch64Wide
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Impl.Frame.AArch64

/-!
# ML-KEM on AArch64: the functions that wipe their working space

Each function of ML-KEM-768 and ML-KEM-1024 taking `scratch` calls the
function named for it and `sfx` (the suffix of its instance), then
`vg_zeroize` on all of `scratch` (`callWipe`): 32768 bytes for ML-KEM-768
and 49152 for ML-KEM-1024, none of whose implementations has a smaller bound
on what it writes there. Each body calls its core with the address of the single-state permutation
`p` in `d8` and those of the two- and three-state permutations `L` in its frame (`entryS`), by
which the core calls them (`callAs`): one core for every instance.
Each function saves its frame record (`framed`); a body, which keeps those addresses
in its frame, has two for Go's functions (`.go`, `framedData`).
The prehashed encapsulation entry shuffles its arguments before this frame
and calls the ordinary encapsulation core.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Wipe

open VG.AArch64 VG.Impl.CallWipe.AArch64
open VG.Impl.Sha3.AArch64 (entryS)
open VG.Impl.Frame.AArch64 (framedData)

/-- `c`, with its frame record and those of the functions it calls. -/
def recorded (c : Prog isa) : Prog isa :=
  Impl.Frame.AArch64.framed (Impl.Frame.AArch64.recordCalls 3 c (lf := true))

/-- The name of the function `m` where it is called `d` bytes of frames below the entry: a core
calls the rejection of a pair's extra blocks, and so does its sampling with PRF outputs, whose
frame record is between them (`viaSAt`). -/
def nested (d : Nat) (m : String) : String :=
  if d = 32 ∧ m = "vg_mlkem_extra_pair_w16" then "vg_mlkem_extra_pair_w16_nested" else m

/-- The core whose code calls the functions `L` by name is `c`: it calls them by their addresses
in the entry's frame. -/
def core (L : List String) (c : Prog isa) : Prog isa :=
  Impl.Sha3.AArch64.viaSAt L 0 (recorded c) nested

/-- A call of the code `body` of the function `fn` with `p`'s address in
`d8` and those of `L` in its frame, then of `vg_zeroize` on the first `n` bytes
of the buffer whose address is in `r`. -/
def wiped (frames : Impl.Frame.AArch64.Frames) (r : Reg) (n : Nat) (fn sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  callWipe r n (fn ++ "_body" ++ sfx) (framedData frames (entryS L [(p, .v8)] (fn ++ "_core") (core L body))) "vg_zeroize"
    Impl.Zeroize.AArch64.zeroizeWide

/-- Recognize the canonical argument shuffle at generation time and place it
before the entry's frame to share the ordinary encapsulation core. -/
def wipedH (frames : Impl.Frame.AArch64.Frames) (n : Nat) (fn sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  match body with
  | .seq (.block is) rest =>
    if is = hArgs then
      callWipe .x5 n ((fn ++ "_h") ++ "_body" ++ sfx)
        (framedData frames (.seq (.block hArgs) (entryS L [(p, .v8)] (fn ++ "_core") (core L rest))))
        "vg_zeroize" Impl.Zeroize.AArch64.zeroizeWide
    else wiped frames .x5 n (fn ++ "_h") sfx p L body
  | _ => wiped frames .x5 n (fn ++ "_h") sfx p L body

/-- `vg_mlkem768_keygen_matrix`. -/
def keyGenM (frames : Impl.Frame.AArch64.Frames) (sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  wiped frames .x3 32768 "vg_mlkem768_keygen_matrix" sfx p L body

/-- `vg_mlkem768_encaps_h`. -/
def encapsH (frames : Impl.Frame.AArch64.Frames) (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wipedH frames 32768 "vg_mlkem768_encaps" sfx p L body

/-- `vg_mlkem768_encaps`. -/
def encaps (frames : Impl.Frame.AArch64.Frames) (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wiped frames .x4 32768 "vg_mlkem768_encaps" sfx p L body

/-- `vg_mlkem768_decaps_matrix`. -/
def decapsM (frames : Impl.Frame.AArch64.Frames) (sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  wiped frames .x3 32768 "vg_mlkem768_decaps_matrix" sfx p L body

/-- `vg_mlkem1024_keygen_matrix`. -/
def keyGenM1024 (frames : Impl.Frame.AArch64.Frames) (sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  wiped frames .x3 49152 "vg_mlkem1024_keygen_matrix" sfx p L body

/-- `vg_mlkem1024_encaps_h`. -/
def encapsH1024 (frames : Impl.Frame.AArch64.Frames) (sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  wipedH frames 49152 "vg_mlkem1024_encaps" sfx p L body

/-- `vg_mlkem1024_encaps`. -/
def encaps1024 (frames : Impl.Frame.AArch64.Frames) (sfx p : String) (L : List String) (body : Prog isa) : Prog isa := wiped frames .x4 49152 "vg_mlkem1024_encaps" sfx p L body

/-- `vg_mlkem1024_decaps_matrix`. -/
def decapsM1024 (frames : Impl.Frame.AArch64.Frames) (sfx p : String) (L : List String) (body : Prog isa) : Prog isa :=
  wiped frames .x3 49152 "vg_mlkem1024_decaps_matrix" sfx p L body

end VG.Impl.MlKem.AArch64.Wipe
