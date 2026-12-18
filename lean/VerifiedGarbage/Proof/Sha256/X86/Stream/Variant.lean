module

public import VerifiedGarbage.Proof.Sha256.X86.Shared

/-!
# Streaming SHA-256 parameterized by compression on x86

The functional and ABI proofs hold once for every verified compression
function. Each backend supplies constant-time certificates for its emitted
streaming code, checked against the same streaming contracts.
-/

@[expose] public section

namespace VG.Proof.Sha256.X86.Stream

open VG.X86
open VG.Proof.MdStream VG.Proof.MdStream.X86

/-- `dims`, with the table of the compression function `tbl`. -/
theorem dimsT (tbl : Option String) : Dims { params with tbl := tbl } 160 :=
  ⟨dims.B, dims.N, dims.L, dims.so, dims.S⟩

variable {name : String} {code : Prog isa} {tbl : Option String}
  (hcomp : CalleeOk (P := { params with tbl := tbl }) md code)
include hcomp

/-- Any verified compressor gives the same SHA-256 update contract. -/
theorem update_of (ct : ConstantTime isa (updK (P := { params with tbl := tbl }) md 160).pre
    (updK (P := { params with tbl := tbl }) md 160).pub (Impl.MdStream.X86.update { params with tbl := tbl } name code)) :
    Verified X86.target (Impl.MdStream.X86.update { params with tbl := tbl } name code) Proof.Sha256.updateX86 := by
  have h := MdStream.X86.Update.verified (name := name) (dimsT tbl) hcomp ct
  exact Verified.of_implies h
    ⟨fun _ h => h, fun _ _ _ h iv m hr hc => h iv m hr hc,
      fun _ _ _ _ h => h, h.2.2⟩

/-- Any verified compressor gives the same SHA-256 finalization contract. -/
theorem finalize_of (ct : ConstantTime isa (finK (P := { params with tbl := tbl }) md 160).pre
    (finK (P := { params with tbl := tbl }) md 160).pub (Impl.MdStream.X86.finalize { params with tbl := tbl } name code)) :
    Verified X86.target (Impl.MdStream.X86.finalize { params with tbl := tbl } name code) Proof.Sha256.finalizeX86 := by
  have h := MdStream.X86.Finalize.verified (name := name) (dimsT tbl)
    (P := { params with tbl := tbl }) ⟨shape.len, shape.out⟩ hcomp ct
  exact Verified.of_implies h
    ⟨fun _ h => h, fun _ _ _ h iv m hr hc => h iv m hr trivial hc,
      fun _ _ _ _ h => h, h.2.2⟩

end VG.Proof.Sha256.X86.Stream
