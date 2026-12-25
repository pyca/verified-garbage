module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-!
# The cleanup inside a Go-shaped frame record (x86-64)

`scrubAll` wipes the stack in `chunksA n`, whose 32-byte stores end at the
top of their chunk, so their alignment follows the stack pointer at the
wipe. A frame record in Go's shape (`Impl.Frame.X86_64.goFramed`: `push rbp`
and `sub rsp, 8`) moves that stack pointer 16 bytes down from where a
function without the record wipes, which splits half of those stores across
cache lines where they were aligned before: AES-GCM's prepared open got
about 25 ns slower on 15-byte TLS records with AVX. `scrubAllRec` wipes the
same bytes with 16 more at the top in a chunk of their own (`chunksRec`),
which puts its 32-byte stores back where they were without the record,
relative to the caller's stack pointer.
-/

@[expose] public section

namespace VG.Impl.Scrub.X86_64

open VG.X86_64

/-- `scrubAll`'s cleanup, wiping every granule of the chunks `cs`. -/
def scrubAllC (v : VecLevel) (rb : Nat) (cs : List Nat) (c : Prog isa) (lm : Nat := loopMin) : Prog isa :=
  kSeq (scrubWith v rb xregs (psOf (wipeKs cs)) (gsAll (wipeKs cs)) (wipeKs cs) cs c .avx lm) (kRegsOf c)

/-- `n` bytes of stack in chunks for a wipe inside a Go-shaped frame record:
8 bytes at the top (the stack pointer on entry is 8 off 16), then 16 (the
record's), then `chunks`, whose 32-byte stores are then as far from the
caller's stack pointer as `chunksA`'s are without the record. -/
def chunksRec (n : Nat) : List Nat := if n ≤ 24 then chunksA n else 8 :: 16 :: chunks (n - 24)

/-- `scrubAll` inside a Go-shaped frame record: every granule of the `n`
bytes, in `chunksRec n`. -/
def scrubAllRec (v : VecLevel) (rb n : Nat) (c : Prog isa) (lm : Nat := loopMin) : Prog isa :=
  scrubAllC v rb (chunksRec n) c lm

end VG.Impl.Scrub.X86_64
