module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Scrub.X86_64.Vclear
public import VerifiedGarbage.Impl.MlKem.X86_64.CheckEk
public import VerifiedGarbage.Impl.MlKem.X86_64.CheckEkAvx2
public import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
public import VerifiedGarbage.Impl.MlKem1024.X86_64.CheckEkAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Wipe
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots

/-! # ML-KEM on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and the `n` bytes of stack its frames use zeroed.
The functions that call others run it all in the frame Go's assembler writes
for a `TEXT` of 8 bytes (`goFramed`), which holds a frame record for Rust's
callers and Go's alike.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll scrubAllCall)
open VG.Impl.Frame.X86_64 (goFramed)

/-- `Spec.MlKem.checkEkApi`'s function as emitted. -/
def checkEk : Prog isa := scrubAll .sse 32 0 Impl.MlKem.X86_64.checkEk

/-- `Spec.MlKem.checkEkApi`'s function with AVX2 as emitted. -/
def checkEkAvx2 : Prog isa := scrubAll .avx 32 0 Impl.MlKem.X86_64.checkEkAvx2

/-- `Spec.MlKem1024.checkEkApi`'s function as emitted. -/
def checkEk1024 : Prog isa := scrubAll .sse 32 0 Impl.MlKem1024.X86_64.checkEk1024

/-- `Spec.MlKem1024.checkEkApi`'s function with AVX2 as emitted. -/
def checkEk1024Avx2 : Prog isa := scrubAll .avx 32 0 Impl.MlKem1024.X86_64.checkEk1024Avx2

/-- `vg_mlkem768_keygen` as emitted, over the implementation `c` of `vg_mlkem_sample_ntt4`
(its names ending with `sfx`) and the zeroize function `zcode` named
`zname`, its cleanup at the level `v`. -/
def keyGen (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.keyGenW c sfx zname zcode)

/-- `encapsH`'s code and cleanup, without its frame record. -/
def encapsH.body (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.encapsHW c sfx zname zcode)

/-- `vg_mlkem768_encaps_h` as emitted, over the implementation `c` of `vg_mlkem_sample_ntt4`
(its names ending with `sfx`) and the zeroize function `zcode` named
`zname`, its cleanup at the level `v`. -/
def encapsH (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  goFramed (encapsH.body v c sfx zname zcode)

/-- `encaps`'s code and cleanup, without its frame record. -/
def encaps.body (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.encapsW c sfx zname zcode)

/-- `vg_mlkem768_encaps` as emitted, over the implementation `c` of `vg_mlkem_sample_ntt4`
(its names ending with `sfx`) and the zeroize function `zcode` named
`zname`, its cleanup at the level `v`. -/
def encaps (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  goFramed (encaps.body v c sfx zname zcode)

/-- `vg_mlkem768_decaps` as emitted, over the implementation `c` of `vg_mlkem_sample_ntt4`
(its names ending with `sfx`) and the zeroize function `zcode` named
`zname`, its cleanup at the level `v`. -/
def decaps (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.decapsW c sfx zname zcode)

/-- `keyGenM`'s code and cleanup, without its frame record. -/
def keyGenM.body (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.keyGenMW c sfx zname zcode)

/-- `vg_mlkem768_keygen_matrix` as emitted, over the implementation `c` of
`vg_mlkem_sample_ntt4` (its names ending with `sfx`) and the zeroize function
`zcode` named `zname`, its cleanup at the level `v`. -/
def keyGenM (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  goFramed (keyGenM.body v c sfx zname zcode)

/-- `decapsM`'s code and cleanup, without its frame record. -/
def decapsM.body (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.decapsMW c sfx zname zcode)

/-- `vg_mlkem768_decaps_matrix` as emitted, over the implementation `c` of
`vg_mlkem_sample_ntt4` (its names ending with `sfx`) and the zeroize function
`zcode` named `zname`, its cleanup at the level `v`. -/
def decapsM (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  goFramed (decapsM.body v c sfx zname zcode)

/-- `vg_mlkem1024_keygen` as emitted, over the implementation `c` of `vg_mlkem_sample_ntt4`
(its names ending with `sfx`) and the zeroize function `zcode` named
`zname`, its cleanup at the level `v`. -/
def keyGen1024 (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.keyGen1024W c sfx zname zcode)

/-- `encapsH1024`'s code and cleanup, without its frame record. -/
def encapsH1024.body (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.encapsH1024W c sfx zname zcode)

/-- `vg_mlkem1024_encaps_h` as emitted, over the implementation `c` of `vg_mlkem_sample_ntt4`
(its names ending with `sfx`) and the zeroize function `zcode` named
`zname`, its cleanup at the level `v`. -/
def encapsH1024 (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  goFramed (encapsH1024.body v c sfx zname zcode)

/-- `encaps1024`'s code and cleanup, without its frame record. -/
def encaps1024.body (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.encaps1024W c sfx zname zcode)

/-- `vg_mlkem1024_encaps` as emitted, over the implementation `c` of `vg_mlkem_sample_ntt4`
(its names ending with `sfx`) and the zeroize function `zcode` named
`zname`, its cleanup at the level `v`. -/
def encaps1024 (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  goFramed (encaps1024.body v c sfx zname zcode)

/-- `vg_mlkem1024_decaps` as emitted, over the implementation `c` of `vg_mlkem_sample_ntt4`
(its names ending with `sfx`) and the zeroize function `zcode` named
`zname`, its cleanup at the level `v`. -/
def decaps1024 (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.decaps1024W c sfx zname zcode)

/-- `keyGen1024M`'s code and cleanup, without its frame record. -/
def keyGen1024M.body (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.keyGen1024MW c sfx zname zcode)

/-- `vg_mlkem1024_keygen_matrix` as emitted, over the implementation `c` of
`vg_mlkem_sample_ntt4` (its names ending with `sfx`) and the zeroize function
`zcode` named `zname`, its cleanup at the level `v`. -/
def keyGen1024M (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  goFramed (keyGen1024M.body v c sfx zname zcode)

/-- `decaps1024M`'s code and cleanup, without its frame record. -/
def decaps1024M.body (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  scrubAll v 32 56 (Impl.MlKem.X86_64.decaps1024MW c sfx zname zcode)

/-- `vg_mlkem1024_decaps_matrix` as emitted, over the implementation `c` of
`vg_mlkem_sample_ntt4` (its names ending with `sfx`) and the zeroize function
`zcode` named `zname`, its cleanup at the level `v`. -/
def decaps1024M (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  goFramed (decaps1024M.body v c sfx zname zcode)

/-! ## Code shared by permutations

Implementations of `vg_mlkem_sample_ntt4` that differ only in the
permutation of their hashes of one input at a time can share their callers'
code: each function's entry stores the addresses of the permutation's sponge
functions (`Stream.spongeNames`) in slots above its return address and calls
the shared code, which calls them through the slots
(`Stream.SpongeVia.slots`). -/

/-- The bytes of an entry's frame: the slots of the three sponge functions. -/
def slotBytes : Nat := 24

/-- The functions of public address in the contract of a function as emitted
for `e`: with slots, the sponge functions `fns`. -/
def _root_.VG.Impl.MlKem.X86_64.Entry.fns : Impl.MlKem.X86_64.Entry → List String → List String
  | .direct, _ => []
  | .slots, fns => fns

/-- The stack of a function as emitted for `e`: its own 56 bytes, an entry's
frame and call, and the frame record. -/
def _root_.VG.Impl.MlKem.X86_64.Entry.stack : Impl.MlKem.X86_64.Entry → Nat
  | .direct => 56 + 16
  | .slots => 56 + slotBytes + 8 + 16

/-- The function `w c`, as emitted for `e`: with `e = .slots`, an entry that
fills the slots and calls the code shared by the permutations, named `name`;
its cleanup at the level `v`. -/
def entry (e : Impl.MlKem.X86_64.Entry) (v : VecLevel) (c : Callee4) (name : String) (w : Callee4 → Prog isa) : Prog isa :=
  match e with
  | .direct => goFramed (scrubAll v 32 56 (w c))
  | .slots => goFramed (scrubAllCall v 32 (56 + slotBytes + 8)
      (VG.Impl.ForwardCall.X86_64.forwardAt slotBytes 0 (Impl.Sha3.X86_64.Stream.spongeNames c.keccak) name (w c.slots)))

/-- `vg_mlkem768_encaps` as emitted for `e`. -/
def encapsE (e : Impl.MlKem.X86_64.Entry) (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  entry e v c ("vg_mlkem768_encaps_shared" ++ sfx) fun c => Impl.MlKem.X86_64.encapsW c sfx zname zcode

/-- `vg_mlkem768_keygen_matrix` as emitted for `e`. -/
def keyGenME (e : Impl.MlKem.X86_64.Entry) (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  entry e v c ("vg_mlkem768_keygen_matrix_shared" ++ sfx) fun c => Impl.MlKem.X86_64.keyGenMW c sfx zname zcode

/-- `vg_mlkem768_decaps_matrix` as emitted for `e`. -/
def decapsME (e : Impl.MlKem.X86_64.Entry) (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  entry e v c ("vg_mlkem768_decaps_matrix_shared" ++ sfx) fun c => Impl.MlKem.X86_64.decapsMW c sfx zname zcode

/-- `vg_mlkem1024_encaps_h` as emitted for `e`. -/
def encapsH1024E (e : Impl.MlKem.X86_64.Entry) (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  entry e v c ("vg_mlkem1024_encaps_h_shared" ++ sfx) fun c => Impl.MlKem.X86_64.encapsH1024W c sfx zname zcode

/-- `vg_mlkem1024_encaps` as emitted for `e`. -/
def encaps1024E (e : Impl.MlKem.X86_64.Entry) (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  entry e v c ("vg_mlkem1024_encaps_shared" ++ sfx) fun c => Impl.MlKem.X86_64.encaps1024W c sfx zname zcode

/-- `vg_mlkem1024_keygen_matrix` as emitted for `e`. -/
def keyGen1024ME (e : Impl.MlKem.X86_64.Entry) (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  entry e v c ("vg_mlkem1024_keygen_matrix_shared" ++ sfx) fun c => Impl.MlKem.X86_64.keyGen1024MW c sfx zname zcode

/-- `vg_mlkem1024_decaps_matrix` as emitted for `e`. -/
def decaps1024ME (e : Impl.MlKem.X86_64.Entry) (v : VecLevel) (c : Callee4) (sfx zname : String) (zcode : Prog isa) : Prog isa :=
  entry e v c ("vg_mlkem1024_decaps_matrix_shared" ++ sfx) fun c => Impl.MlKem.X86_64.decaps1024MW c sfx zname zcode

end VG.Impl.MlKem.X86_64.Fn
