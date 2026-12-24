module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainExit
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Chain
import all Init.Data.Nat.Bitwise.Basic

-- separate module: its proofs build in parallel with `P384ChainRun`'s, which `P384ChainEnd` also imports

/-!
# P-384 on x86-64 with AVX512_IFMA: the chain's end is a program of checked blocks

`exitCode` (`Impl/Fe48/X86_64/P384ChainExit.lean`) is three parts of `FldS.lean`'s blocks, each checked (`exit_run0` to
`exit_run2`), from the elements a window starts with and the constants (`xK0`) to the sum's coordinates in lanes 0 to 2
of the slot at 3008 (`xKE`); its values are linear combinations of atoms (`FldSym.lean`), the inputs and the products,
which `xVal` names.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384ChainExit

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Proof.Fe48.X86_64.P384Chain (parW)
open VG.Impl.Fe48.X86_64.P384ChainExit VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

/-- The chain's end's inputs: the chain's point, the last column, the tables' scale and the constants `3 b`, `3` and
`R mod p`. -/
structure ExitIn (m : Nat) where
  X : Fin m
  N : Fin m
  H : Fin m
  L : Fin m
  xc : Fin m
  nc : Fin m
  zc : Fin m
  U0 : Fin m
  C : Fin m
  U2 : Fin m
  U3 : Fin m
  Kb : Fin m
  K3 : Fin m
  KR : Fin m
def xo0 : List Out := [⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, [⟨8, 1, false⟩]⟩, ⟨150, 0, [⟨0, 1, false⟩]⟩, ⟨150, 1, [⟨1, 1, false⟩]⟩, ⟨150, 2, [⟨2, 1, false⟩]⟩, ⟨150, 3, [⟨3, 1, false⟩]⟩, ⟨68, 3, [⟨4, 1, false⟩]⟩, ⟨84, 3, [⟨5, 1, false⟩]⟩, ⟨92, 3, [⟨6, 1, false⟩]⟩, ⟨60, 0, [⟨7, 1, false⟩]⟩, ⟨60, 1, [⟨8, 1, false⟩]⟩, ⟨60, 2, [⟨9, 1, false⟩]⟩, ⟨60, 3, [⟨10, 1, false⟩]⟩, ⟨52, 0, [⟨11, 1, false⟩]⟩, ⟨52, 1, [⟨12, 1, false⟩]⟩, ⟨52, 2, [⟨13, 1, false⟩]⟩, ⟨52, 3, [⟨14, 1, false⟩]⟩, ⟨160, 0, [⟨15, 1, false⟩]⟩, ⟨160, 1, [⟨16, 1, false⟩]⟩, ⟨160, 2, [⟨17, 1, false⟩]⟩, ⟨142, 0, [⟨18, 1, false⟩]⟩, ⟨142, 1, [⟨19, 1, false⟩]⟩, ⟨142, 2, [⟨20, 1, false⟩]⟩, ⟨142, 3, [⟨21, 1, false⟩]⟩]

def xo1 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, [⟨10, 1, false⟩]⟩, ⟨8, 0, [⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨2, 6, true⟩, ⟨17, 1, false⟩]⟩, ⟨8, 3, [⟨10, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨150, 0, [⟨4, 1, false⟩]⟩, ⟨150, 1, [⟨5, 1, false⟩]⟩, ⟨150, 2, [⟨6, 1, false⟩]⟩, ⟨150, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨8, 1, false⟩]⟩, ⟨84, 3, [⟨9, 1, false⟩]⟩, ⟨92, 3, [⟨10, 1, false⟩]⟩, ⟨60, 0, [⟨11, 1, false⟩]⟩, ⟨60, 1, [⟨12, 1, false⟩]⟩, ⟨60, 2, [⟨13, 1, false⟩]⟩, ⟨60, 3, [⟨14, 1, false⟩]⟩, ⟨52, 0, [⟨15, 1, false⟩]⟩, ⟨52, 1, [⟨16, 1, false⟩]⟩, ⟨52, 2, [⟨17, 1, false⟩]⟩, ⟨52, 3, [⟨18, 1, false⟩]⟩, ⟨160, 0, [⟨19, 1, false⟩]⟩, ⟨160, 1, [⟨20, 1, false⟩]⟩, ⟨160, 2, [⟨21, 1, false⟩]⟩, ⟨142, 0, [⟨22, 1, false⟩]⟩, ⟨142, 1, [⟨23, 1, false⟩]⟩, ⟨142, 2, [⟨24, 1, false⟩]⟩, ⟨142, 3, [⟨25, 1, false⟩]⟩]

def xo2 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨26, 3, false⟩]⟩, ⟨0, 1, [⟨11, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨26, 3, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 3, [⟨9, 1, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨102, 2, [⟨6, 1, false⟩]⟩, ⟨102, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩, ⟨160, 0, [⟨23, 1, false⟩]⟩, ⟨160, 1, [⟨24, 1, false⟩]⟩, ⟨160, 2, [⟨25, 1, false⟩]⟩, ⟨142, 0, [⟨26, 1, false⟩]⟩, ⟨142, 1, [⟨27, 1, false⟩]⟩, ⟨142, 2, [⟨28, 1, false⟩]⟩, ⟨142, 3, [⟨29, 1, false⟩]⟩]

def xo3 : List Out := [⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨4, 2, true⟩, ⟨26, 2, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩, ⟨5, 2, false⟩]⟩, ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩, ⟨160, 0, [⟨23, 1, false⟩]⟩, ⟨160, 1, [⟨24, 1, false⟩]⟩, ⟨160, 2, [⟨25, 1, false⟩]⟩, ⟨142, 0, [⟨26, 1, false⟩]⟩, ⟨142, 1, [⟨27, 1, false⟩]⟩, ⟨142, 2, [⟨28, 1, false⟩]⟩, ⟨142, 3, [⟨29, 1, false⟩]⟩]

def xo4 : List Out := [⟨0, 0, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨27, 3, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨14, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨26, 3, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩, ⟨0, 1, true⟩, ⟨27, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨11, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩, ⟨160, 0, [⟨23, 1, false⟩]⟩, ⟨160, 1, [⟨24, 1, false⟩]⟩, ⟨160, 2, [⟨25, 1, false⟩]⟩, ⟨142, 0, [⟨26, 1, false⟩]⟩, ⟨142, 1, [⟨27, 1, false⟩]⟩, ⟨142, 2, [⟨28, 1, false⟩]⟩, ⟨142, 3, [⟨29, 1, false⟩]⟩]

def xo5 : List Out := [⟨0, 0, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨0, 1, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨8, 2, [⟨5, 1, false⟩, ⟨4, 2, true⟩, ⟨24, 2, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨102, 2, [⟨6, 1, false⟩]⟩, ⟨102, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨8, 1, false⟩]⟩, ⟨84, 3, [⟨9, 1, false⟩]⟩, ⟨92, 3, [⟨10, 1, false⟩]⟩, ⟨60, 0, [⟨11, 1, false⟩]⟩, ⟨60, 1, [⟨12, 1, false⟩]⟩, ⟨60, 2, [⟨13, 1, false⟩]⟩, ⟨60, 3, [⟨14, 1, false⟩]⟩, ⟨52, 0, [⟨15, 1, false⟩]⟩, ⟨52, 1, [⟨16, 1, false⟩]⟩, ⟨52, 2, [⟨17, 1, false⟩]⟩, ⟨52, 3, [⟨18, 1, false⟩]⟩, ⟨160, 0, [⟨19, 1, false⟩]⟩, ⟨160, 1, [⟨20, 1, false⟩]⟩, ⟨160, 2, [⟨21, 1, false⟩]⟩, ⟨142, 0, [⟨22, 1, false⟩]⟩, ⟨142, 1, [⟨23, 1, false⟩]⟩, ⟨142, 2, [⟨24, 1, false⟩]⟩, ⟨142, 3, [⟨25, 1, false⟩]⟩]

def xo6 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩, ⟨5, 3, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨8, 2, true⟩, ⟨26, 2, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨2, 6, true⟩, ⟨21, 1, false⟩]⟩, ⟨8, 3, []⟩, ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩, ⟨160, 0, [⟨23, 1, false⟩]⟩, ⟨160, 1, [⟨24, 1, false⟩]⟩, ⟨160, 2, [⟨25, 1, false⟩]⟩, ⟨142, 0, [⟨26, 1, false⟩]⟩, ⟨142, 1, [⟨27, 1, false⟩]⟩, ⟨142, 2, [⟨28, 1, false⟩]⟩, ⟨142, 3, [⟨29, 1, false⟩]⟩]

def xo7 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨26, 3, false⟩]⟩, ⟨0, 1, [⟨10, 1, false⟩, ⟨9, 3, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨26, 3, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 3, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨118, 0, [⟨4, 1, false⟩]⟩, ⟨118, 1, [⟨5, 1, false⟩]⟩, ⟨118, 2, [⟨6, 1, false⟩]⟩, ⟨118, 3, [⟨7, 1, false⟩]⟩, ⟨110, 0, [⟨8, 1, false⟩]⟩, ⟨110, 1, [⟨9, 1, false⟩]⟩, ⟨110, 2, [⟨10, 1, false⟩]⟩, ⟨110, 3, [⟨11, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩, ⟨160, 0, [⟨23, 1, false⟩]⟩, ⟨160, 1, [⟨24, 1, false⟩]⟩, ⟨160, 2, [⟨25, 1, false⟩]⟩, ⟨142, 0, [⟨26, 1, false⟩]⟩, ⟨142, 1, [⟨27, 1, false⟩]⟩, ⟨142, 2, [⟨28, 1, false⟩]⟩, ⟨142, 3, [⟨29, 1, false⟩]⟩]

def xo8 : List Out := [⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨4, 2, true⟩, ⟨30, 2, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨0, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩]⟩, ⟨126, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨12, 1, false⟩]⟩, ⟨110, 1, [⟨13, 1, false⟩]⟩, ⟨110, 2, [⟨14, 1, false⟩]⟩, ⟨110, 3, [⟨15, 1, false⟩]⟩, ⟨68, 3, [⟨16, 1, false⟩]⟩, ⟨84, 3, [⟨17, 1, false⟩]⟩, ⟨92, 3, [⟨18, 1, false⟩]⟩, ⟨60, 0, [⟨19, 1, false⟩]⟩, ⟨60, 1, [⟨20, 1, false⟩]⟩, ⟨60, 2, [⟨21, 1, false⟩]⟩, ⟨60, 3, [⟨22, 1, false⟩]⟩, ⟨52, 0, [⟨23, 1, false⟩]⟩, ⟨52, 1, [⟨24, 1, false⟩]⟩, ⟨52, 2, [⟨25, 1, false⟩]⟩, ⟨52, 3, [⟨26, 1, false⟩]⟩, ⟨160, 0, [⟨27, 1, false⟩]⟩, ⟨160, 1, [⟨28, 1, false⟩]⟩, ⟨160, 2, [⟨29, 1, false⟩]⟩, ⟨142, 0, [⟨30, 1, false⟩]⟩, ⟨142, 1, [⟨31, 1, false⟩]⟩, ⟨142, 2, [⟨32, 1, false⟩]⟩, ⟨142, 3, [⟨33, 1, false⟩]⟩]

def xo9 : List Out := [⟨0, 0, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨0, 2, true⟩, ⟨27, 2, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩]⟩, ⟨0, 3, [⟨12, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨26, 3, false⟩]⟩, ⟨8, 1, [⟨7, 1, false⟩]⟩, ⟨8, 2, [⟨7, 1, false⟩]⟩, ⟨8, 3, [⟨14, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨8, 1, false⟩]⟩, ⟨110, 1, [⟨9, 1, false⟩]⟩, ⟨110, 2, [⟨10, 1, false⟩]⟩, ⟨110, 3, [⟨11, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩, ⟨160, 0, [⟨23, 1, false⟩]⟩, ⟨160, 1, [⟨24, 1, false⟩]⟩, ⟨160, 2, [⟨25, 1, false⟩]⟩, ⟨142, 0, [⟨26, 1, false⟩]⟩, ⟨142, 1, [⟨27, 1, false⟩]⟩, ⟨142, 2, [⟨28, 1, false⟩]⟩, ⟨142, 3, [⟨29, 1, false⟩]⟩]

def xo10 : List Out := [⟨0, 0, [⟨1, 2, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨0, 2, [⟨2, 2, false⟩]⟩, ⟨0, 3, [⟨1, 2, false⟩, ⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨8, 0, [⟨3, 2, false⟩]⟩, ⟨8, 1, [⟨13, 1, false⟩]⟩, ⟨8, 2, [⟨11, 2, false⟩]⟩, ⟨8, 3, [⟨3, 2, false⟩, ⟨13, 1, false⟩]⟩, ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨102, 2, [⟨6, 1, false⟩]⟩, ⟨102, 3, [⟨7, 1, false⟩]⟩, ⟨110, 0, [⟨8, 1, false⟩]⟩, ⟨110, 1, [⟨9, 1, false⟩]⟩, ⟨110, 2, [⟨10, 1, false⟩]⟩, ⟨110, 3, [⟨11, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩, ⟨160, 0, [⟨23, 1, false⟩]⟩, ⟨160, 1, [⟨24, 1, false⟩]⟩, ⟨160, 2, [⟨25, 1, false⟩]⟩, ⟨142, 0, [⟨26, 1, false⟩]⟩, ⟨142, 1, [⟨27, 1, false⟩]⟩, ⟨142, 2, [⟨28, 1, false⟩]⟩, ⟨142, 3, [⟨29, 1, false⟩]⟩]

def xo11 : List Out := [⟨0, 0, [⟨5, 2, false⟩, ⟨6, 2, false⟩]⟩, ⟨0, 1, [⟨10, 1, false⟩, ⟨4, 2, false⟩, ⟨6, 2, false⟩]⟩, ⟨0, 2, [⟨27, 1, false⟩]⟩, ⟨0, 3, [⟨28, 1, false⟩]⟩, ⟨8, 0, [⟨7, 2, false⟩, ⟨15, 2, false⟩]⟩, ⟨8, 1, [⟨17, 1, false⟩, ⟨15, 2, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨0, 1, false⟩, ⟨2, 3, false⟩]⟩, ⟨126, 0, [⟨0, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩]⟩, ⟨126, 3, [⟨3, 1, false⟩]⟩, ⟨68, 3, [⟨16, 1, false⟩]⟩, ⟨84, 3, [⟨17, 1, false⟩]⟩, ⟨92, 3, [⟨18, 1, false⟩]⟩, ⟨60, 0, [⟨19, 1, false⟩]⟩, ⟨60, 1, [⟨20, 1, false⟩]⟩, ⟨60, 2, [⟨21, 1, false⟩]⟩, ⟨60, 3, [⟨22, 1, false⟩]⟩, ⟨52, 0, [⟨23, 1, false⟩]⟩, ⟨52, 1, [⟨24, 1, false⟩]⟩, ⟨52, 2, [⟨25, 1, false⟩]⟩, ⟨52, 3, [⟨26, 1, false⟩]⟩, ⟨160, 0, [⟨27, 1, false⟩]⟩, ⟨160, 1, [⟨28, 1, false⟩]⟩, ⟨160, 2, [⟨29, 1, false⟩]⟩, ⟨142, 0, [⟨30, 1, false⟩]⟩, ⟨142, 1, [⟨31, 1, false⟩]⟩, ⟨142, 2, [⟨32, 1, false⟩]⟩, ⟨142, 3, [⟨33, 1, false⟩]⟩]

def xo12 : List Out := [⟨0, 0, [⟨0, 1, false⟩, ⟨4, 1, true⟩, ⟨6, 1, true⟩, ⟨22, 2, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩, ⟨2, 1, true⟩, ⟨0, 3, false⟩, ⟨4, 3, true⟩, ⟨6, 3, true⟩, ⟨16, 1, false⟩]⟩, ⟨0, 2, [⟨1, 1, false⟩, ⟨5, 1, true⟩, ⟨6, 1, true⟩, ⟨24, 2, false⟩]⟩, ⟨0, 3, [⟨5, 1, false⟩, ⟨2, 1, true⟩, ⟨0, 3, false⟩, ⟨4, 3, true⟩, ⟨6, 3, true⟩, ⟨18, 1, false⟩]⟩, ⟨8, 0, [⟨19, 1, false⟩]⟩, ⟨8, 1, [⟨7, 1, false⟩, ⟨4, 1, true⟩, ⟨5, 1, true⟩, ⟨23, 2, false⟩]⟩, ⟨8, 2, [⟨5, 1, false⟩, ⟨2, 1, false⟩, ⟨0, 3, true⟩, ⟨4, 3, false⟩, ⟨6, 3, false⟩, ⟨24, 3, false⟩]⟩, ⟨8, 3, [⟨5, 1, false⟩, ⟨2, 1, false⟩, ⟨0, 3, true⟩, ⟨4, 3, false⟩, ⟨6, 3, false⟩, ⟨25, 3, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨4, 1, false⟩]⟩, ⟨126, 1, [⟨5, 1, false⟩]⟩, ⟨126, 2, [⟨6, 1, false⟩]⟩, ⟨126, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨8, 1, false⟩]⟩, ⟨84, 3, [⟨9, 1, false⟩]⟩, ⟨92, 3, [⟨10, 1, false⟩]⟩, ⟨60, 0, [⟨11, 1, false⟩]⟩, ⟨60, 1, [⟨12, 1, false⟩]⟩, ⟨60, 2, [⟨13, 1, false⟩]⟩, ⟨60, 3, [⟨14, 1, false⟩]⟩, ⟨52, 0, [⟨15, 1, false⟩]⟩, ⟨52, 1, [⟨16, 1, false⟩]⟩, ⟨52, 2, [⟨17, 1, false⟩]⟩, ⟨52, 3, [⟨18, 1, false⟩]⟩, ⟨160, 0, [⟨19, 1, false⟩]⟩, ⟨160, 1, [⟨20, 1, false⟩]⟩, ⟨160, 2, [⟨21, 1, false⟩]⟩, ⟨142, 0, [⟨22, 1, false⟩]⟩, ⟨142, 1, [⟨23, 1, false⟩]⟩, ⟨142, 2, [⟨24, 1, false⟩]⟩, ⟨142, 3, [⟨25, 1, false⟩]⟩]

def xo13 : List Out := [⟨0, 0, [⟨8, 3, false⟩, ⟨10, 3, true⟩, ⟨26, 3, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩, ⟨9, 1, true⟩, ⟨10, 1, true⟩, ⟨27, 2, false⟩]⟩, ⟨0, 2, [⟨11, 1, false⟩, ⟨8, 1, true⟩, ⟨9, 1, true⟩, ⟨28, 2, false⟩]⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨0, 1, false⟩, ⟨7, 1, true⟩, ⟨26, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨7, 1, true⟩, ⟨27, 1, false⟩]⟩, ⟨8, 2, [⟨8, 3, false⟩, ⟨10, 3, true⟩, ⟨28, 3, false⟩]⟩, ⟨8, 3, []⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩, ⟨160, 0, [⟨23, 1, false⟩]⟩, ⟨160, 1, [⟨24, 1, false⟩]⟩, ⟨160, 2, [⟨25, 1, false⟩]⟩, ⟨142, 0, [⟨26, 1, false⟩]⟩, ⟨142, 1, [⟨27, 1, false⟩]⟩, ⟨142, 2, [⟨28, 1, false⟩]⟩, ⟨142, 3, [⟨29, 1, false⟩]⟩]

def xo14 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨1, 1, true⟩, ⟨22, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩, ⟨0, 1, false⟩]⟩, ⟨0, 2, [⟨6, 1, false⟩, ⟨2, 1, false⟩]⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨21, 1, false⟩]⟩, ⟨8, 1, [⟨21, 1, false⟩]⟩, ⟨8, 2, [⟨21, 1, false⟩]⟩, ⟨8, 3, []⟩, ⟨68, 3, [⟨8, 1, false⟩]⟩, ⟨84, 3, [⟨9, 1, false⟩]⟩, ⟨92, 3, [⟨10, 1, false⟩]⟩, ⟨60, 0, [⟨11, 1, false⟩]⟩, ⟨60, 1, [⟨12, 1, false⟩]⟩, ⟨60, 2, [⟨13, 1, false⟩]⟩, ⟨60, 3, [⟨14, 1, false⟩]⟩, ⟨52, 0, [⟨15, 1, false⟩]⟩, ⟨52, 1, [⟨16, 1, false⟩]⟩, ⟨52, 2, [⟨17, 1, false⟩]⟩, ⟨52, 3, [⟨18, 1, false⟩]⟩, ⟨142, 0, [⟨22, 1, false⟩]⟩, ⟨142, 1, [⟨23, 1, false⟩]⟩, ⟨142, 2, [⟨24, 1, false⟩]⟩, ⟨142, 3, [⟨25, 1, false⟩]⟩]

def xo15 : List Out := [⟨126, 0, [⟨0, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩]⟩]

def xL0 : List BlkL := [.loop (renO 110 102 xo0) (LanesK.loopM6 0 2496 2240 xIn0 xOut0) (LanesK.loopM7 0 2496 2240 xIn0 xOut0) (LanesK.loopBody 0 2496 2240 xIn0 xOut0),
  .prod false 2496 2240 2496,
  .loop (renO 118 126 xo1) (LanesK.loopM6 2496 2752 3008 xIn1 xOut1) (LanesK.loopM7 2496 2752 3008 xIn1 xOut1) (LanesK.loopBody 2496 2752 3008 xIn1 xOut1),
  .prod false 2752 3008 2752,
  .loop (renO 126 44 xo2) (LanesK.loopM6 2752 3008 384 xIn2 xOut2) (LanesK.loopM7 2752 3008 384 xIn2 xOut2) (LanesK.loopBody 2752 3008 384 xIn2 xOut2),
  .prod false 3008 384 3008,
  .loop (renO 150 44 xo3) (LanesK.loopM6 3008 3776 384 xIn3 xOut3) (LanesK.loopM7 3008 3776 384 xIn3 xOut3) (LanesK.loopBody 3008 3776 384 xIn3 xOut3),
  .prod false 3776 384 3776,
  .loop (renO 126 44 xo4) (LanesK.loopM6 3776 3008 384 xIn4 xOut4) (LanesK.loopM7 3776 3008 384 xIn4 xOut4) (LanesK.loopBody 3776 3008 384 xIn4 xOut4),
  .prod false 3008 384 3008]

def xIds0 : List Nat := [22, 23, 24, 25, 26]

def xL1 : List BlkL := [.loop (renO 150 118 xo5) (LanesK.loopM6 3008 3776 2752 xIn5 xOut5) (LanesK.loopM7 3008 3776 2752 xIn5 xOut5) (LanesK.loopBody 3008 3776 2752 xIn5 xOut5),
  .prod false 3776 2752 3776,
  .loop (renO 126 44 xo6) (LanesK.loopM6 3776 3008 384 xIn6 xOut6) (LanesK.loopM7 3776 3008 384 xIn6 xOut6) (LanesK.loopBody 3776 3008 384 xIn6 xOut6),
  .prod false 3008 384 3008,
  .loop (renO 150 44 xo7) (LanesK.loopM6 3008 3776 384 xIn7 xOut7) (LanesK.loopM7 3008 3776 384 xIn7 xOut7) (LanesK.loopBody 3008 3776 384 xIn7 xOut7),
  .prod false 3776 384 0,
  .gen xo8 xIn8 xOut8,
  .prod false 0 0 2752,
  .loop (renO 150 44 xo9) (LanesK.loopM6 2752 3776 384 xIn9 xOut9) (LanesK.loopM7 2752 3776 384 xIn9 xOut9) (LanesK.loopBody 2752 3776 384 xIn9 xOut9),
  .prod false 3776 384 3776]

def xIds1 : List Nat := [27, 28, 29, 30, 31]

def xL2 : List BlkL := [.loop (renO 44 126 xo10) (LanesK.loopM6 3776 384 3008 xIn10 xOut10) (LanesK.loopM7 3776 384 3008 xIn10 xOut10) (LanesK.loopBody 3776 384 3008 xIn10 xOut10),
  .prod false 384 3008 0,
  .gen xo11 xIn11 xOut11,
  .prod false 0 0 2496,
  .loop (renO 118 150 xo12) (LanesK.loopM6 2496 2752 3776 xIn12 xOut12) (LanesK.loopM7 2496 2752 3776 xIn12 xOut12) (LanesK.loopBody 2496 2752 3776 xIn12 xOut12),
  .prod false 2752 3776 2752,
  .loop (renO 150 44 xo13) (LanesK.loopM6 2752 3776 384 xIn13 xOut13) (LanesK.loopM7 2752 3776 384 xIn13 xOut13) (LanesK.loopBody 2752 3776 384 xIn13 xOut13),
  .prod false 3776 384 3776,
  .loop (renO 102 118 xo14) (LanesK.loopM6 3776 2240 2752 xIn14 xOut14) (LanesK.loopM7 3776 2240 2752 xIn14 xOut14) (LanesK.loopBody 3776 2240 2752 xIn14 xOut14),
  .prod false 2240 2752 2240,
  .loop (renO 0 8 xo15) (LanesK.loopM6 2240 0 0 xIn15 xOut15) (LanesK.loopM7 2240 0 0 xIn15 xOut15) (LanesK.loopBody 2240 0 0 xIn15 xOut15)]

def xIds2 : List Nat := [32, 33, 34, 35, 36]

def xK0 : List EntS := [⟨150, 0, 9, 0⟩, ⟨150, 1, 8, 0⟩, ⟨150, 2, 9, 0⟩, ⟨150, 3, 3, 0⟩, ⟨68, 3, 3, 0⟩, ⟨84, 3, 2, 0⟩, ⟨92, 3, 1, 0⟩, ⟨60, 0, 1, 0⟩, ⟨60, 1, 2, 0⟩, ⟨60, 2, 1, 0⟩, ⟨60, 3, 1, 0⟩, ⟨52, 0, 8, -7⟩, ⟨52, 1, 8, -7⟩, ⟨52, 2, 8, -7⟩, ⟨52, 3, 8, -7⟩, ⟨160, 0, 1, 0⟩, ⟨160, 1, 1, 0⟩, ⟨160, 2, 1, 0⟩, ⟨142, 0, 2, -1⟩, ⟨142, 1, 2, -1⟩, ⟨142, 2, 2, -1⟩, ⟨142, 3, 2, -1⟩]

def xK1 : List EntS := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩, ⟨102, 0, 1, 0⟩, ⟨102, 1, 1, 0⟩, ⟨102, 2, 1, 0⟩, ⟨102, 3, 1, 0⟩, ⟨68, 3, 3, 0⟩, ⟨84, 3, 2, 0⟩, ⟨92, 3, 1, 0⟩, ⟨60, 0, 1, 0⟩, ⟨60, 1, 2, 0⟩, ⟨60, 2, 1, 0⟩, ⟨60, 3, 1, 0⟩, ⟨52, 0, 8, -7⟩, ⟨52, 1, 8, -7⟩, ⟨52, 2, 8, -7⟩, ⟨52, 3, 8, -7⟩, ⟨160, 0, 1, 0⟩, ⟨160, 1, 1, 0⟩, ⟨160, 2, 1, 0⟩, ⟨142, 0, 2, -1⟩, ⟨142, 1, 2, -1⟩, ⟨142, 2, 2, -1⟩, ⟨142, 3, 2, -1⟩]

def xK2 : List EntS := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩, ⟨102, 0, 1, 0⟩, ⟨102, 1, 1, 0⟩, ⟨102, 2, 1, 0⟩, ⟨102, 3, 1, 0⟩, ⟨110, 0, 1, 0⟩, ⟨110, 1, 1, 0⟩, ⟨110, 2, 1, 0⟩, ⟨110, 3, 1, 0⟩, ⟨68, 3, 3, 0⟩, ⟨84, 3, 2, 0⟩, ⟨92, 3, 1, 0⟩, ⟨60, 0, 1, 0⟩, ⟨60, 1, 2, 0⟩, ⟨60, 2, 1, 0⟩, ⟨60, 3, 1, 0⟩, ⟨52, 0, 8, -7⟩, ⟨52, 1, 8, -7⟩, ⟨52, 2, 8, -7⟩, ⟨52, 3, 8, -7⟩, ⟨160, 0, 1, 0⟩, ⟨160, 1, 1, 0⟩, ⟨160, 2, 1, 0⟩, ⟨142, 0, 2, -1⟩, ⟨142, 1, 2, -1⟩, ⟨142, 2, 2, -1⟩, ⟨142, 3, 2, -1⟩]

def xKE : List EntS := [⟨126, 0, 1, 0⟩, ⟨126, 1, 1, 0⟩, ⟨126, 2, 1, 0⟩]

def xS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨5, 1, false⟩], [⟨10, 1, false⟩], [⟨15, 1, false⟩], [⟨19, 1, false⟩], [⟨23, 1, false⟩], [⟨27, 1, false⟩], [⟨28, 1, false⟩], [⟨33, 1, false⟩], [⟨38, 1, false⟩], [⟨43, 1, false⟩], [⟨44, 1, false⟩], [⟨49, 1, false⟩], [⟨54, 1, false⟩], [⟨59, 1, false⟩], [⟨60, 1, false⟩], [⟨65, 1, false⟩], [⟨70, 1, false⟩], [⟨72, 1, false⟩], [⟨77, 1, false⟩], [⟨82, 1, false⟩], [⟨87, 1, false⟩]]

def xS1 : List (List Tm) := [[⟨104, 1, false⟩], [⟨105, 1, false⟩], [⟨106, 1, false⟩], [⟨107, 1, false⟩], [⟨100, 1, false⟩], [⟨101, 1, false⟩], [⟨102, 1, false⟩], [⟨103, 1, false⟩], [⟨19, 1, false⟩], [⟨23, 1, false⟩], [⟨27, 1, false⟩], [⟨28, 1, false⟩], [⟨33, 1, false⟩], [⟨38, 1, false⟩], [⟨43, 1, false⟩], [⟨44, 1, false⟩], [⟨49, 1, false⟩], [⟨54, 1, false⟩], [⟨59, 1, false⟩], [⟨60, 1, false⟩], [⟨65, 1, false⟩], [⟨70, 1, false⟩], [⟨72, 1, false⟩], [⟨77, 1, false⟩], [⟨82, 1, false⟩], [⟨87, 1, false⟩]]

def xS2 : List (List Tm) := [[⟨124, 1, false⟩], [⟨125, 1, false⟩], [⟨126, 1, false⟩], [⟨127, 1, false⟩], [⟨120, 1, false⟩], [⟨121, 1, false⟩], [⟨122, 1, false⟩], [⟨123, 1, false⟩], [⟨104, 1, false⟩], [⟨105, 1, false⟩], [⟨106, 1, false⟩], [⟨107, 1, false⟩], [⟨19, 1, false⟩], [⟨23, 1, false⟩], [⟨27, 1, false⟩], [⟨28, 1, false⟩], [⟨33, 1, false⟩], [⟨38, 1, false⟩], [⟨43, 1, false⟩], [⟨44, 1, false⟩], [⟨49, 1, false⟩], [⟨54, 1, false⟩], [⟨59, 1, false⟩], [⟨60, 1, false⟩], [⟨65, 1, false⟩], [⟨70, 1, false⟩], [⟨72, 1, false⟩], [⟨77, 1, false⟩], [⟨82, 1, false⟩], [⟨87, 1, false⟩]]

def xS3 : List (List Tm) := [[⟨144, 1, false⟩], [⟨145, 1, false⟩], [⟨146, 1, false⟩]]

section
variable {m : Nat} [NeZero m]

def xL_P2y (I : ExitIn m) : Fin m := (I.nc)

def xP_g0 (I : ExitIn m) : Fin m := (I.N) * (I.N)

def xP_A0 (I : ExitIn m) : Fin m := (I.L) * (I.L)

def xP_q0 (I : ExitIn m) : Fin m := (I.L) * (I.X)

def xP_Z0 (I : ExitIn m) : Fin m := (I.H) * (I.C)

def xP_b0 (I : ExitIn m) : Fin m := (xP_g0 I) * (I.X)

def xP_LA0 (I : ExitIn m) : Fin m := (I.L) * (xP_A0 I)

def xP_h0 (I : ExitIn m) : Fin m := (xP_g0 I) * (xP_g0 I - Fin.ofNat m 6 * xP_q0 I)

def xP_dd (I : ExitIn m) : Fin m := (I.zc) * (I.zc)

def xL_N1 (I : ExitIn m) : Fin m := (xP_h0 I + Fin.ofNat m 2 * xP_LA0 I)

def xL_X1 (I : ExitIn m) : Fin m := (xP_A0 I - Fin.ofNat m 2 * xP_b0 I)

def xL_D0 (I : ExitIn m) : Fin m := (xP_A0 I - Fin.ofNat m 3 * xP_b0 I)

def xP_DD0 (I : ExitIn m) : Fin m := (xL_D0 I) * (xL_D0 I)

def xP_LN0 (I : ExitIn m) : Fin m := (I.L) * (xL_N1 I)

def xP_g1 (I : ExitIn m) : Fin m := (xL_N1 I) * (xL_N1 I)

def xP_Z1 (I : ExitIn m) : Fin m := (xP_Z0 I) * (I.N)

def xL_L1 (I : ExitIn m) : Fin m := (xP_DD0 I + xP_LN0 I)

def xP_b1 (I : ExitIn m) : Fin m := (xP_g1 I) * (xL_X1 I)

def xP_A1 (I : ExitIn m) : Fin m := (xL_L1 I) * (xL_L1 I)

def xP_G1 (I : ExitIn m) : Fin m := (xP_g1 I) * (xP_g1 I)

def xP_Z2 (I : ExitIn m) : Fin m := (xP_Z1 I) * (xL_N1 I)

def xL_X2 (I : ExitIn m) : Fin m := (xP_A1 I - Fin.ofNat m 2 * xP_b1 I)

def xL_D1 (I : ExitIn m) : Fin m := (xP_A1 I - Fin.ofNat m 3 * xP_b1 I)

def xP_M1 (I : ExitIn m) : Fin m := (xL_L1 I) * (xL_D1 I)

def xP_Q1 (I : ExitIn m) : Fin m := (xL_D1 I) * (xP_A1 I - xP_b1 I)

def xP_u1 (I : ExitIn m) : Fin m := (xL_L1 I) * (xP_G1 I)

def xP_ddd (I : ExitIn m) : Fin m := (I.zc) * (xP_dd I)

def xL_N2 (I : ExitIn m) : Fin m := (xP_G1 I + Fin.ofNat m 2 * xP_M1 I)

def xL_L2 (I : ExitIn m) : Fin m := (xP_u1 I + Fin.ofNat m 3 * xP_Q1 I)

def xL_P2z (I : ExitIn m) : Fin m := (Fin.ofNat m 2 * xP_ddd I)

def xP_g2 (I : ExitIn m) : Fin m := (xL_N2 I) * (xL_N2 I)

def xP_A2 (I : ExitIn m) : Fin m := (xL_L2 I) * (xL_L2 I)

def xP_q2 (I : ExitIn m) : Fin m := (xL_L2 I) * (xL_X2 I)

def xP_Z3 (I : ExitIn m) : Fin m := (xP_Z2 I) * (xL_N2 I)

def xP_b2 (I : ExitIn m) : Fin m := (xP_g2 I) * (xL_X2 I)

def xP_LA2 (I : ExitIn m) : Fin m := (xL_L2 I) * (xP_A2 I)

def xP_h2 (I : ExitIn m) : Fin m := (xP_g2 I) * (xP_g2 I - Fin.ofNat m 6 * xP_q2 I)

def xL_N3 (I : ExitIn m) : Fin m := (xP_h2 I + Fin.ofNat m 2 * xP_LA2 I)

def xL_X3 (I : ExitIn m) : Fin m := (xP_A2 I - Fin.ofNat m 2 * xP_b2 I)

def xL_D2 (I : ExitIn m) : Fin m := (xP_A2 I - Fin.ofNat m 3 * xP_b2 I)

def xP_DD2 (I : ExitIn m) : Fin m := (xL_D2 I) * (xL_D2 I)

def xP_LN2 (I : ExitIn m) : Fin m := (xL_L2 I) * (xL_N3 I)

def xP_g3 (I : ExitIn m) : Fin m := (xL_N3 I) * (xL_N3 I)

def xP_Z4 (I : ExitIn m) : Fin m := (xP_Z3 I) * (xL_N3 I)

def xL_L3 (I : ExitIn m) : Fin m := (xP_DD2 I + xP_LN2 I)

def xP_b3 (I : ExitIn m) : Fin m := (xP_g3 I) * (xL_X3 I)

def xP_A3 (I : ExitIn m) : Fin m := (xL_L3 I) * (xL_L3 I)

def xP_G3 (I : ExitIn m) : Fin m := (xP_g3 I) * (xP_g3 I)

def xP_ZZ (I : ExitIn m) : Fin m := (xP_Z4 I) * (xP_Z4 I)

def xL_X4 (I : ExitIn m) : Fin m := (xP_A3 I - Fin.ofNat m 2 * xP_b3 I)

def xL_D3 (I : ExitIn m) : Fin m := (xP_A3 I - Fin.ofNat m 3 * xP_b3 I)

def xP_M3 (I : ExitIn m) : Fin m := (xL_L3 I) * (xL_D3 I)

def xP_XZ (I : ExitIn m) : Fin m := (xL_X4 I) * (xP_Z4 I)

def xP_ZZZ (I : ExitIn m) : Fin m := (xP_ZZ I) * (xP_Z4 I)

def xP_xz (I : ExitIn m) : Fin m := (I.xc) * (I.zc)

def xL_N4 (I : ExitIn m) : Fin m := (xP_G3 I + Fin.ofNat m 2 * xP_M3 I)

def xL_P1x (I : ExitIn m) : Fin m := (Fin.ofNat m 2 * xP_XZ I)

def xL_P1y (I : ExitIn m) : Fin m := (xL_N4 I)

def xL_P1z (I : ExitIn m) : Fin m := (Fin.ofNat m 2 * xP_ZZZ I)

def xL_P2x (I : ExitIn m) : Fin m := (Fin.ofNat m 2 * xP_xz I)

def xP_t0 (I : ExitIn m) : Fin m := (xL_P1x I) * (xL_P2x I)

def xP_t1 (I : ExitIn m) : Fin m := (xL_P1y I) * (xL_P2y I)

def xP_t2 (I : ExitIn m) : Fin m := (xL_P1z I) * (xL_P2z I)

def xP_t3p (I : ExitIn m) : Fin m := (xL_P1x I + xL_P1y I) * (xL_P2x I + xL_P2y I)

def xL_t3 (I : ExitIn m) : Fin m := (xP_t3p I - xP_t0 I - xP_t1 I)

def xL_t1d (I : ExitIn m) : Fin m := (Fin.ofNat m 3 * xP_t0 I - Fin.ofNat m 3 * xP_t2 I)

def xP_t4p (I : ExitIn m) : Fin m := (xL_P1x I + xL_P1z I) * (xL_P2x I + xL_P2z I)

def xP_t5p (I : ExitIn m) : Fin m := (xL_P1y I + xL_P1z I) * (xL_P2y I + xL_P2z I)

def xP_bt2 (I : ExitIn m) : Fin m := (I.Kb) * (xP_t2 I)

def xP_r3 (I : ExitIn m) : Fin m := (I.K3) * (xP_t0 I + Fin.ofNat m 3 * xP_t2 I)

def xL_t4 (I : ExitIn m) : Fin m := (xP_t4p I - xP_t0 I - xP_t2 I)

def xL_t5 (I : ExitIn m) : Fin m := (xP_t5p I - xP_t1 I - xP_t2 I)

def xL_X3b (I : ExitIn m) : Fin m := (xP_t1 I - xP_bt2 I + Fin.ofNat m 3 * xL_t4 I)

def xL_Z3c (I : ExitIn m) : Fin m := (xP_t1 I + xP_bt2 I - Fin.ofNat m 3 * xL_t4 I)

def xP_bt4 (I : ExitIn m) : Fin m := (xL_t4 I) * (I.Kb)

def xP_X3a (I : ExitIn m) : Fin m := (xL_X3b I) * (xL_t3 I)

def xP_Z3a (I : ExitIn m) : Fin m := (xL_t5 I) * (xL_Z3c I)

def xP_Y3a (I : ExitIn m) : Fin m := (xL_X3b I) * (xL_Z3c I)

def xL_t4b (I : ExitIn m) : Fin m := (xP_bt4 I - xP_r3 I)

def xP_s1 (I : ExitIn m) : Fin m := (xL_t1d I) * (xL_t4b I)

def xP_s2 (I : ExitIn m) : Fin m := (xL_t5 I) * (xL_t4b I)

def xP_s3 (I : ExitIn m) : Fin m := (xL_t3 I) * (xL_t1d I)

def xL_Xr (I : ExitIn m) : Fin m := (xP_X3a I - xP_s2 I)

def xL_Yr (I : ExitIn m) : Fin m := (xP_Y3a I + xP_s1 I)

def xL_Zr (I : ExitIn m) : Fin m := (xP_Z3a I + xP_s3 I)

def xP_Xf (I : ExitIn m) : Fin m := (xL_Xr I) * (I.KR)

def xP_Yf (I : ExitIn m) : Fin m := (xL_Yr I) * (I.KR)

def xP_Zf (I : ExitIn m) : Fin m := (xL_Zr I) * (I.KR)

/-- The atoms' values: inputs and biases (`0`), then the products of each round. -/
def xVal (I : ExitIn m) : Nat → Nat → Fin m
  | 0, _ => I.X
  | 1, _ => I.N
  | 2, _ => I.H
  | 3, _ => I.L
  | 4, _ => I.xc
  | 5, _ => I.nc
  | 6, _ => I.zc
  | 7, _ => I.U0
  | 8, _ => I.C
  | 9, _ => I.U2
  | 10, _ => I.U3
  | 15, _ => I.Kb
  | 16, _ => I.K3
  | 17, _ => I.KR
  | 22, 0 => xP_g0 I
  | 22, 1 => xP_A0 I
  | 22, 2 => xP_q0 I
  | 22, 3 => xP_Z0 I
  | 23, 0 => xP_b0 I
  | 23, 1 => xP_LA0 I
  | 23, 2 => xP_h0 I
  | 23, 3 => xP_dd I
  | 24, 0 => xP_DD0 I
  | 24, 1 => xP_LN0 I
  | 24, 2 => xP_g1 I
  | 24, 3 => xP_Z1 I
  | 25, 0 => xP_b1 I
  | 25, 1 => xP_A1 I
  | 25, 2 => xP_G1 I
  | 25, 3 => xP_Z2 I
  | 26, 0 => xP_M1 I
  | 26, 1 => xP_Q1 I
  | 26, 2 => xP_u1 I
  | 26, 3 => xP_ddd I
  | 27, 0 => xP_g2 I
  | 27, 1 => xP_A2 I
  | 27, 2 => xP_q2 I
  | 27, 3 => xP_Z3 I
  | 28, 0 => xP_b2 I
  | 28, 1 => xP_LA2 I
  | 28, 2 => xP_h2 I
  | 29, 0 => xP_DD2 I
  | 29, 1 => xP_LN2 I
  | 29, 2 => xP_g3 I
  | 29, 3 => xP_Z4 I
  | 30, 0 => xP_b3 I
  | 30, 1 => xP_A3 I
  | 30, 2 => xP_G3 I
  | 30, 3 => xP_ZZ I
  | 31, 0 => xP_M3 I
  | 31, 1 => xP_XZ I
  | 31, 2 => xP_ZZZ I
  | 31, 3 => xP_xz I
  | 32, 0 => xP_t0 I
  | 32, 1 => xP_t1 I
  | 32, 2 => xP_t2 I
  | 32, 3 => xP_t3p I
  | 33, 0 => xP_t4p I
  | 33, 1 => xP_t5p I
  | 33, 2 => xP_bt2 I
  | 33, 3 => xP_r3 I
  | 34, 0 => xP_bt4 I
  | 34, 1 => xP_X3a I
  | 34, 2 => xP_Z3a I
  | 34, 3 => xP_Y3a I
  | 35, 0 => xP_s1 I
  | 35, 1 => xP_s2 I
  | 35, 2 => xP_s3 I
  | 36, 0 => xP_Xf I
  | 36, 1 => xP_Yf I
  | 36, 2 => xP_Zf I
  | _, _ => 0

/-- The values of the atoms, by number: atom `4a + p` is `a`\'s in lane `p`. -/
def xEnv (I : ExitIn m) (a : Nat) : Fin m := xVal I (a / 4) (a % 4)

def xO0 : List (Nat × List Tm × List Tm) := [(88, [⟨5, 1, false⟩], [⟨5, 1, false⟩]), (89, [⟨15, 1, false⟩], [⟨15, 1, false⟩]), (90, [⟨15, 1, false⟩], [⟨0, 1, false⟩]), (91, [⟨10, 1, false⟩], [⟨33, 1, false⟩]), (92, [⟨88, 1, false⟩], [⟨0, 1, false⟩]), (93, [⟨15, 1, false⟩], [⟨89, 1, false⟩]), (94, [⟨88, 1, false⟩], [⟨88, 1, false⟩, ⟨90, 6, true⟩, ⟨54, 1, false⟩]), (95, [⟨27, 1, false⟩], [⟨27, 1, false⟩]), (96, [⟨89, 1, false⟩, ⟨92, 3, true⟩, ⟨72, 3, false⟩], [⟨89, 1, false⟩, ⟨92, 3, true⟩, ⟨72, 3, false⟩]), (97, [⟨15, 1, false⟩], [⟨94, 1, false⟩, ⟨93, 2, false⟩]), (98, [⟨94, 1, false⟩, ⟨93, 2, false⟩], [⟨94, 1, false⟩, ⟨93, 2, false⟩]), (99, [⟨91, 1, false⟩], [⟨5, 1, false⟩]), (100, [⟨98, 1, false⟩], [⟨89, 1, false⟩, ⟨92, 2, true⟩, ⟨72, 2, false⟩]), (101, [⟨96, 1, false⟩, ⟨97, 1, false⟩], [⟨96, 1, false⟩, ⟨97, 1, false⟩]), (102, [⟨98, 1, false⟩], [⟨98, 1, false⟩]), (103, [⟨99, 1, false⟩], [⟨94, 1, false⟩, ⟨93, 2, false⟩]), (104, [⟨96, 1, false⟩, ⟨97, 1, false⟩], [⟨101, 1, false⟩, ⟨100, 3, true⟩, ⟨72, 3, false⟩]), (105, [⟨101, 1, false⟩, ⟨100, 3, true⟩, ⟨77, 3, false⟩], [⟨101, 1, false⟩, ⟨100, 1, true⟩, ⟨77, 1, false⟩]), (106, [⟨96, 1, false⟩, ⟨97, 1, false⟩], [⟨102, 1, false⟩]), (107, [⟨27, 1, false⟩], [⟨95, 1, false⟩])]

def xO1 : List (Nat × List Tm × List Tm) := [(108, [⟨102, 1, false⟩, ⟨104, 2, false⟩], [⟨102, 1, false⟩, ⟨104, 2, false⟩]), (109, [⟨106, 1, false⟩, ⟨105, 3, false⟩], [⟨106, 1, false⟩, ⟨105, 3, false⟩]), (110, [⟨106, 1, false⟩, ⟨105, 3, false⟩], [⟨101, 1, false⟩, ⟨100, 2, true⟩, ⟨82, 2, false⟩]), (111, [⟨103, 1, false⟩], [⟨102, 1, false⟩, ⟨104, 2, false⟩]), (112, [⟨108, 1, false⟩], [⟨101, 1, false⟩, ⟨100, 2, true⟩, ⟨72, 2, false⟩]), (113, [⟨106, 1, false⟩, ⟨105, 3, false⟩], [⟨109, 1, false⟩]), (114, [⟨108, 1, false⟩], [⟨108, 1, false⟩, ⟨110, 6, true⟩, ⟨54, 1, false⟩]), (115, [], []), (116, [⟨109, 1, false⟩, ⟨112, 3, true⟩, ⟨72, 3, false⟩], [⟨109, 1, false⟩, ⟨112, 3, true⟩, ⟨72, 3, false⟩]), (117, [⟨106, 1, false⟩, ⟨105, 3, false⟩], [⟨114, 1, false⟩, ⟨113, 2, false⟩]), (118, [⟨114, 1, false⟩, ⟨113, 2, false⟩], [⟨114, 1, false⟩, ⟨113, 2, false⟩]), (119, [⟨111, 1, false⟩], [⟨114, 1, false⟩, ⟨113, 2, false⟩]), (120, [⟨118, 1, false⟩], [⟨109, 1, false⟩, ⟨112, 2, true⟩, ⟨72, 2, false⟩]), (121, [⟨116, 1, false⟩, ⟨117, 1, false⟩], [⟨116, 1, false⟩, ⟨117, 1, false⟩]), (122, [⟨118, 1, false⟩], [⟨118, 1, false⟩]), (123, [⟨119, 1, false⟩], [⟨119, 1, false⟩]), (124, [⟨116, 1, false⟩, ⟨117, 1, false⟩], [⟨121, 1, false⟩, ⟨120, 3, true⟩, ⟨72, 3, false⟩]), (125, [⟨121, 1, false⟩, ⟨120, 2, true⟩, ⟨77, 2, false⟩], [⟨119, 1, false⟩]), (126, [⟨123, 1, false⟩], [⟨119, 1, false⟩]), (127, [⟨19, 1, false⟩], [⟨27, 1, false⟩])]

def xO2 : List (Nat × List Tm × List Tm) := [(128, [⟨125, 2, false⟩], [⟨127, 2, false⟩]), (129, [⟨122, 1, false⟩, ⟨124, 2, false⟩], [⟨23, 1, false⟩]), (130, [⟨126, 2, false⟩], [⟨107, 2, false⟩]), (131, [⟨125, 2, false⟩, ⟨122, 1, false⟩, ⟨124, 2, false⟩], [⟨127, 2, false⟩, ⟨23, 1, false⟩]), (132, [⟨125, 2, false⟩, ⟨126, 2, false⟩], [⟨127, 2, false⟩, ⟨107, 2, false⟩]), (133, [⟨122, 1, false⟩, ⟨124, 2, false⟩, ⟨126, 2, false⟩], [⟨23, 1, false⟩, ⟨107, 2, false⟩]), (134, [⟨60, 1, false⟩], [⟨130, 1, false⟩]), (135, [⟨65, 1, false⟩], [⟨128, 1, false⟩, ⟨130, 3, false⟩]), (136, [⟨132, 1, false⟩, ⟨128, 1, true⟩, ⟨130, 1, true⟩, ⟨72, 2, false⟩], [⟨60, 1, false⟩]), (137, [⟨129, 1, false⟩, ⟨134, 1, true⟩, ⟨132, 3, false⟩, ⟨128, 3, true⟩, ⟨130, 3, true⟩, ⟨49, 1, false⟩], [⟨131, 1, false⟩, ⟨128, 1, true⟩, ⟨129, 1, true⟩, ⟨77, 2, false⟩]), (138, [⟨133, 1, false⟩, ⟨129, 1, true⟩, ⟨130, 1, true⟩, ⟨82, 2, false⟩], [⟨129, 1, false⟩, ⟨134, 1, false⟩, ⟨132, 3, true⟩, ⟨128, 3, false⟩, ⟨130, 3, false⟩, ⟨82, 3, false⟩]), (139, [⟨129, 1, false⟩, ⟨134, 1, true⟩, ⟨132, 3, false⟩, ⟨128, 3, true⟩, ⟨130, 3, true⟩, ⟨59, 1, false⟩], [⟨129, 1, false⟩, ⟨134, 1, false⟩, ⟨132, 3, true⟩, ⟨128, 3, false⟩, ⟨130, 3, false⟩, ⟨87, 3, false⟩]), (140, [⟨128, 3, false⟩, ⟨130, 3, true⟩, ⟨72, 3, false⟩], [⟨136, 1, false⟩, ⟨135, 1, true⟩, ⟨72, 1, false⟩]), (141, [⟨133, 1, false⟩, ⟨129, 1, true⟩, ⟨130, 1, true⟩, ⟨77, 2, false⟩], [⟨136, 1, false⟩, ⟨135, 1, true⟩, ⟨77, 1, false⟩]), (142, [⟨131, 1, false⟩, ⟨128, 1, true⟩, ⟨129, 1, true⟩, ⟨82, 2, false⟩], [⟨128, 3, false⟩, ⟨130, 3, true⟩, ⟨82, 3, false⟩]), (143, [], []), (144, [⟨137, 1, false⟩, ⟨141, 1, true⟩, ⟨72, 1, false⟩], [⟨70, 1, false⟩]), (145, [⟨139, 1, false⟩, ⟨140, 1, false⟩], [⟨70, 1, false⟩]), (146, [⟨138, 1, false⟩, ⟨142, 1, false⟩], [⟨70, 1, false⟩]), (147, [], [])]

theorem xob_g0 (I : ExitIn m) : xEnv I 88 = evF (xEnv I) [⟨5, 1, false⟩] * evF (xEnv I) [⟨5, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_g0, Bool.cond_false, fin1]
  grind

theorem xob_A0 (I : ExitIn m) : xEnv I 89 = evF (xEnv I) [⟨15, 1, false⟩] * evF (xEnv I) [⟨15, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_A0, Bool.cond_false, fin1]
  grind

theorem xob_q0 (I : ExitIn m) : xEnv I 90 = evF (xEnv I) [⟨15, 1, false⟩] * evF (xEnv I) [⟨0, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_q0, Bool.cond_false, fin1]
  grind

theorem xob_Z0 (I : ExitIn m) : xEnv I 91 = evF (xEnv I) [⟨10, 1, false⟩] * evF (xEnv I) [⟨33, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Z0, Bool.cond_false, fin1]
  grind

theorem xob_b0 (I : ExitIn m) : xEnv I 92 = evF (xEnv I) [⟨88, 1, false⟩] * evF (xEnv I) [⟨0, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_b0, Bool.cond_false, fin1]
  grind

theorem xob_LA0 (I : ExitIn m) : xEnv I 93 = evF (xEnv I) [⟨15, 1, false⟩] * evF (xEnv I) [⟨89, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_LA0, Bool.cond_false, fin1]
  grind

theorem xob_h0 (I : ExitIn m) : xEnv I 94 = evF (xEnv I) [⟨88, 1, false⟩] * evF (xEnv I) [⟨88, 1, false⟩, ⟨90, 6, true⟩, ⟨54, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_h0, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_dd (I : ExitIn m) : xEnv I 95 = evF (xEnv I) [⟨27, 1, false⟩] * evF (xEnv I) [⟨27, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_dd, Bool.cond_false, fin1]
  grind

theorem xob_DD0 (I : ExitIn m) : xEnv I 96 = evF (xEnv I) [⟨89, 1, false⟩, ⟨92, 3, true⟩, ⟨72, 3, false⟩] * evF (xEnv I) [⟨89, 1, false⟩, ⟨92, 3, true⟩, ⟨72, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_DD0, xL_D0, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_LN0 (I : ExitIn m) : xEnv I 97 = evF (xEnv I) [⟨15, 1, false⟩] * evF (xEnv I) [⟨94, 1, false⟩, ⟨93, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_LN0, xL_N1, Bool.cond_false, fin1]
  grind

theorem xob_g1 (I : ExitIn m) : xEnv I 98 = evF (xEnv I) [⟨94, 1, false⟩, ⟨93, 2, false⟩] * evF (xEnv I) [⟨94, 1, false⟩, ⟨93, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_g1, xL_N1, Bool.cond_false, fin1]
  grind

theorem xob_Z1 (I : ExitIn m) : xEnv I 99 = evF (xEnv I) [⟨91, 1, false⟩] * evF (xEnv I) [⟨5, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Z1, Bool.cond_false, fin1]
  grind

theorem xob_b1 (I : ExitIn m) : xEnv I 100 = evF (xEnv I) [⟨98, 1, false⟩] * evF (xEnv I) [⟨89, 1, false⟩, ⟨92, 2, true⟩, ⟨72, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_b1, xL_X1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_A1 (I : ExitIn m) : xEnv I 101 = evF (xEnv I) [⟨96, 1, false⟩, ⟨97, 1, false⟩] * evF (xEnv I) [⟨96, 1, false⟩, ⟨97, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_A1, xL_L1, Bool.cond_false, fin1]
  grind

theorem xob_G1 (I : ExitIn m) : xEnv I 102 = evF (xEnv I) [⟨98, 1, false⟩] * evF (xEnv I) [⟨98, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_G1, Bool.cond_false, fin1]
  grind

theorem xob_Z2 (I : ExitIn m) : xEnv I 103 = evF (xEnv I) [⟨99, 1, false⟩] * evF (xEnv I) [⟨94, 1, false⟩, ⟨93, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Z2, xL_N1, Bool.cond_false, fin1]
  grind

theorem xob_M1 (I : ExitIn m) : xEnv I 104 = evF (xEnv I) [⟨96, 1, false⟩, ⟨97, 1, false⟩] * evF (xEnv I) [⟨101, 1, false⟩, ⟨100, 3, true⟩, ⟨72, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_M1, xL_D1, xL_L1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_Q1 (I : ExitIn m) : xEnv I 105 = evF (xEnv I) [⟨101, 1, false⟩, ⟨100, 3, true⟩, ⟨77, 3, false⟩] * evF (xEnv I) [⟨101, 1, false⟩, ⟨100, 1, true⟩, ⟨77, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Q1, xL_D1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_u1 (I : ExitIn m) : xEnv I 106 = evF (xEnv I) [⟨96, 1, false⟩, ⟨97, 1, false⟩] * evF (xEnv I) [⟨102, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_u1, xL_L1, Bool.cond_false, fin1]
  grind

theorem xob_ddd (I : ExitIn m) : xEnv I 107 = evF (xEnv I) [⟨27, 1, false⟩] * evF (xEnv I) [⟨95, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_ddd, Bool.cond_false, fin1]
  grind

theorem xob_g2 (I : ExitIn m) : xEnv I 108 = evF (xEnv I) [⟨102, 1, false⟩, ⟨104, 2, false⟩] * evF (xEnv I) [⟨102, 1, false⟩, ⟨104, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_g2, xL_N2, Bool.cond_false, fin1]
  grind

theorem xob_A2 (I : ExitIn m) : xEnv I 109 = evF (xEnv I) [⟨106, 1, false⟩, ⟨105, 3, false⟩] * evF (xEnv I) [⟨106, 1, false⟩, ⟨105, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_A2, xL_L2, Bool.cond_false, fin1]
  grind

theorem xob_q2 (I : ExitIn m) : xEnv I 110 = evF (xEnv I) [⟨106, 1, false⟩, ⟨105, 3, false⟩] * evF (xEnv I) [⟨101, 1, false⟩, ⟨100, 2, true⟩, ⟨82, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_q2, xL_X2, xL_L2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_Z3 (I : ExitIn m) : xEnv I 111 = evF (xEnv I) [⟨103, 1, false⟩] * evF (xEnv I) [⟨102, 1, false⟩, ⟨104, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Z3, xL_N2, Bool.cond_false, fin1]
  grind

theorem xob_b2 (I : ExitIn m) : xEnv I 112 = evF (xEnv I) [⟨108, 1, false⟩] * evF (xEnv I) [⟨101, 1, false⟩, ⟨100, 2, true⟩, ⟨72, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_b2, xL_X2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_LA2 (I : ExitIn m) : xEnv I 113 = evF (xEnv I) [⟨106, 1, false⟩, ⟨105, 3, false⟩] * evF (xEnv I) [⟨109, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_LA2, xL_L2, Bool.cond_false, fin1]
  grind

theorem xob_h2 (I : ExitIn m) : xEnv I 114 = evF (xEnv I) [⟨108, 1, false⟩] * evF (xEnv I) [⟨108, 1, false⟩, ⟨110, 6, true⟩, ⟨54, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_h2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_dummy6_3 (I : ExitIn m) : xEnv I 115 = evF (xEnv I) [] * evF (xEnv I) [] := by
  simp only [xEnv, xVal, evF]
  grind

theorem xob_DD2 (I : ExitIn m) : xEnv I 116 = evF (xEnv I) [⟨109, 1, false⟩, ⟨112, 3, true⟩, ⟨72, 3, false⟩] * evF (xEnv I) [⟨109, 1, false⟩, ⟨112, 3, true⟩, ⟨72, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_DD2, xL_D2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_LN2 (I : ExitIn m) : xEnv I 117 = evF (xEnv I) [⟨106, 1, false⟩, ⟨105, 3, false⟩] * evF (xEnv I) [⟨114, 1, false⟩, ⟨113, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_LN2, xL_N3, xL_L2, Bool.cond_false, fin1]
  grind

theorem xob_g3 (I : ExitIn m) : xEnv I 118 = evF (xEnv I) [⟨114, 1, false⟩, ⟨113, 2, false⟩] * evF (xEnv I) [⟨114, 1, false⟩, ⟨113, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_g3, xL_N3, Bool.cond_false, fin1]
  grind

theorem xob_Z4 (I : ExitIn m) : xEnv I 119 = evF (xEnv I) [⟨111, 1, false⟩] * evF (xEnv I) [⟨114, 1, false⟩, ⟨113, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Z4, xL_N3, Bool.cond_false, fin1]
  grind

theorem xob_b3 (I : ExitIn m) : xEnv I 120 = evF (xEnv I) [⟨118, 1, false⟩] * evF (xEnv I) [⟨109, 1, false⟩, ⟨112, 2, true⟩, ⟨72, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_b3, xL_X3, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_A3 (I : ExitIn m) : xEnv I 121 = evF (xEnv I) [⟨116, 1, false⟩, ⟨117, 1, false⟩] * evF (xEnv I) [⟨116, 1, false⟩, ⟨117, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_A3, xL_L3, Bool.cond_false, fin1]
  grind

theorem xob_G3 (I : ExitIn m) : xEnv I 122 = evF (xEnv I) [⟨118, 1, false⟩] * evF (xEnv I) [⟨118, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_G3, Bool.cond_false, fin1]
  grind

theorem xob_ZZ (I : ExitIn m) : xEnv I 123 = evF (xEnv I) [⟨119, 1, false⟩] * evF (xEnv I) [⟨119, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_ZZ, Bool.cond_false, fin1]
  grind

theorem xob_M3 (I : ExitIn m) : xEnv I 124 = evF (xEnv I) [⟨116, 1, false⟩, ⟨117, 1, false⟩] * evF (xEnv I) [⟨121, 1, false⟩, ⟨120, 3, true⟩, ⟨72, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_M3, xL_D3, xL_L3, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_XZ (I : ExitIn m) : xEnv I 125 = evF (xEnv I) [⟨121, 1, false⟩, ⟨120, 2, true⟩, ⟨77, 2, false⟩] * evF (xEnv I) [⟨119, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_XZ, xL_X4, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_ZZZ (I : ExitIn m) : xEnv I 126 = evF (xEnv I) [⟨123, 1, false⟩] * evF (xEnv I) [⟨119, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_ZZZ, Bool.cond_false, fin1]
  grind

theorem xob_xz (I : ExitIn m) : xEnv I 127 = evF (xEnv I) [⟨19, 1, false⟩] * evF (xEnv I) [⟨27, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_xz, Bool.cond_false, fin1]
  grind

theorem xob_t0 (I : ExitIn m) : xEnv I 128 = evF (xEnv I) [⟨125, 2, false⟩] * evF (xEnv I) [⟨127, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_t0, xL_P2x, xL_P1x, Bool.cond_false]
  grind

theorem xob_t1 (I : ExitIn m) : xEnv I 129 = evF (xEnv I) [⟨122, 1, false⟩, ⟨124, 2, false⟩] * evF (xEnv I) [⟨23, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_t1, xL_P2y, xL_P1y, xL_N4, Bool.cond_false, fin1]
  grind

theorem xob_t2 (I : ExitIn m) : xEnv I 130 = evF (xEnv I) [⟨126, 2, false⟩] * evF (xEnv I) [⟨107, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_t2, xL_P2z, xL_P1z, Bool.cond_false]
  grind

theorem xob_t3p (I : ExitIn m) : xEnv I 131 = evF (xEnv I) [⟨125, 2, false⟩, ⟨122, 1, false⟩, ⟨124, 2, false⟩] * evF (xEnv I) [⟨127, 2, false⟩, ⟨23, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_t3p, xL_P2x, xL_P2y, xL_P1x, xL_P1y, xL_N4, Bool.cond_false, fin1]
  grind

theorem xob_t4p (I : ExitIn m) : xEnv I 132 = evF (xEnv I) [⟨125, 2, false⟩, ⟨126, 2, false⟩] * evF (xEnv I) [⟨127, 2, false⟩, ⟨107, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_t4p, xL_P2x, xL_P2z, xL_P1x, xL_P1z, Bool.cond_false]
  grind

theorem xob_t5p (I : ExitIn m) : xEnv I 133 = evF (xEnv I) [⟨122, 1, false⟩, ⟨124, 2, false⟩, ⟨126, 2, false⟩] * evF (xEnv I) [⟨23, 1, false⟩, ⟨107, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_t5p, xL_P2y, xL_P2z, xL_P1y, xL_N4, xL_P1z, Bool.cond_false, fin1]
  grind

theorem xob_bt2 (I : ExitIn m) : xEnv I 134 = evF (xEnv I) [⟨60, 1, false⟩] * evF (xEnv I) [⟨130, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_bt2, Bool.cond_false, fin1]
  grind

theorem xob_r3 (I : ExitIn m) : xEnv I 135 = evF (xEnv I) [⟨65, 1, false⟩] * evF (xEnv I) [⟨128, 1, false⟩, ⟨130, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_r3, Bool.cond_false, fin1]
  grind

theorem xob_bt4 (I : ExitIn m) : xEnv I 136 = evF (xEnv I) [⟨132, 1, false⟩, ⟨128, 1, true⟩, ⟨130, 1, true⟩, ⟨72, 2, false⟩] * evF (xEnv I) [⟨60, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_bt4, xL_t4, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_X3a (I : ExitIn m) : xEnv I 137 = evF (xEnv I) [⟨129, 1, false⟩, ⟨134, 1, true⟩, ⟨132, 3, false⟩, ⟨128, 3, true⟩, ⟨130, 3, true⟩, ⟨49, 1, false⟩] * evF (xEnv I) [⟨131, 1, false⟩, ⟨128, 1, true⟩, ⟨129, 1, true⟩, ⟨77, 2, false⟩] := by
  simp only [xEnv, xVal, evF, xP_X3a, xL_t3, xL_X3b, xL_t4, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_Z3a (I : ExitIn m) : xEnv I 138 = evF (xEnv I) [⟨133, 1, false⟩, ⟨129, 1, true⟩, ⟨130, 1, true⟩, ⟨82, 2, false⟩] * evF (xEnv I) [⟨129, 1, false⟩, ⟨134, 1, false⟩, ⟨132, 3, true⟩, ⟨128, 3, false⟩, ⟨130, 3, false⟩, ⟨82, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Z3a, xL_Z3c, xL_t4, xL_t5, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_Y3a (I : ExitIn m) : xEnv I 139 = evF (xEnv I) [⟨129, 1, false⟩, ⟨134, 1, true⟩, ⟨132, 3, false⟩, ⟨128, 3, true⟩, ⟨130, 3, true⟩, ⟨59, 1, false⟩] * evF (xEnv I) [⟨129, 1, false⟩, ⟨134, 1, false⟩, ⟨132, 3, true⟩, ⟨128, 3, false⟩, ⟨130, 3, false⟩, ⟨87, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Y3a, xL_Z3c, xL_t4, xL_X3b, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_s1 (I : ExitIn m) : xEnv I 140 = evF (xEnv I) [⟨128, 3, false⟩, ⟨130, 3, true⟩, ⟨72, 3, false⟩] * evF (xEnv I) [⟨136, 1, false⟩, ⟨135, 1, true⟩, ⟨72, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_s1, xL_t4b, xL_t1d, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_s2 (I : ExitIn m) : xEnv I 141 = evF (xEnv I) [⟨133, 1, false⟩, ⟨129, 1, true⟩, ⟨130, 1, true⟩, ⟨77, 2, false⟩] * evF (xEnv I) [⟨136, 1, false⟩, ⟨135, 1, true⟩, ⟨77, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_s2, xL_t4b, xL_t5, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_s3 (I : ExitIn m) : xEnv I 142 = evF (xEnv I) [⟨131, 1, false⟩, ⟨128, 1, true⟩, ⟨129, 1, true⟩, ⟨82, 2, false⟩] * evF (xEnv I) [⟨128, 3, false⟩, ⟨130, 3, true⟩, ⟨82, 3, false⟩] := by
  simp only [xEnv, xVal, evF, xP_s3, xL_t1d, xL_t3, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_dummy13_3 (I : ExitIn m) : xEnv I 143 = evF (xEnv I) [] * evF (xEnv I) [] := by
  simp only [xEnv, xVal, evF]
  grind

theorem xob_Xf (I : ExitIn m) : xEnv I 144 = evF (xEnv I) [⟨137, 1, false⟩, ⟨141, 1, true⟩, ⟨72, 1, false⟩] * evF (xEnv I) [⟨70, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Xf, xL_Xr, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem xob_Yf (I : ExitIn m) : xEnv I 145 = evF (xEnv I) [⟨139, 1, false⟩, ⟨140, 1, false⟩] * evF (xEnv I) [⟨70, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Yf, xL_Yr, Bool.cond_false, fin1]
  grind

theorem xob_Zf (I : ExitIn m) : xEnv I 146 = evF (xEnv I) [⟨138, 1, false⟩, ⟨142, 1, false⟩] * evF (xEnv I) [⟨70, 1, false⟩] := by
  simp only [xEnv, xVal, evF, xP_Zf, xL_Zr, Bool.cond_false, fin1]
  grind

theorem xob_dummy14_3 (I : ExitIn m) : xEnv I 147 = evF (xEnv I) [] * evF (xEnv I) [] := by
  simp only [xEnv, xVal, evF]
  grind

theorem exit_ok0 (I : ExitIn m) : ∀ q ∈ xO0, xEnv I q.1 = evF (xEnv I) q.2.1 * evF (xEnv I) q.2.2 := by
  intro q hq
  simp only [xO0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [xob_g0 I, xob_A0 I, xob_q0 I, xob_Z0 I, xob_b0 I, xob_LA0 I, xob_h0 I, xob_dd I, xob_DD0 I, xob_LN0 I, xob_g1 I, xob_Z1 I, xob_b1 I, xob_A1 I, xob_G1 I, xob_Z2 I, xob_M1 I, xob_Q1 I, xob_u1 I, xob_ddd I]

theorem exit_ok1 (I : ExitIn m) : ∀ q ∈ xO1, xEnv I q.1 = evF (xEnv I) q.2.1 * evF (xEnv I) q.2.2 := by
  intro q hq
  simp only [xO1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [xob_g2 I, xob_A2 I, xob_q2 I, xob_Z3 I, xob_b2 I, xob_LA2 I, xob_h2 I, xob_dummy6_3 I, xob_DD2 I, xob_LN2 I, xob_g3 I, xob_Z4 I, xob_b3 I, xob_A3 I, xob_G3 I, xob_ZZ I, xob_M3 I, xob_XZ I, xob_ZZZ I, xob_xz I]

theorem exit_ok2 (I : ExitIn m) : ∀ q ∈ xO2, xEnv I q.1 = evF (xEnv I) q.2.1 * evF (xEnv I) q.2.2 := by
  intro q hq
  simp only [xO2, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [xob_t0 I, xob_t1 I, xob_t2 I, xob_t3p I, xob_t4p I, xob_t5p I, xob_bt2 I, xob_r3 I, xob_bt4 I, xob_X3a I, xob_Z3a I, xob_Y3a I, xob_s1 I, xob_s2 I, xob_s3 I, xob_dummy13_3 I, xob_Xf I, xob_Yf I, xob_Zf I, xob_dummy14_3 I]

end

theorem exit_run0 : RunL parW 8 7 14 0 16 zN xK0 xL0 (renK 126 xK1) := by decide +kernel

theorem exit_run1 : RunL parW 8 7 14 0 16 zN (renK 126 xK1) xL1 (renK 150 xK2) := by decide +kernel

theorem exit_run2 : RunL parW 8 7 14 0 16 zN (renK 150 xK2) xL2 xKE := by decide +kernel

theorem exit_num0 : numbered (xL0.map BlkL.blk) xIds0 = true := by decide +kernel

theorem exit_sym0 : symRun xS0 (xL0.map BlkL.blk) xIds0 = xS1 := by decide +kernel

theorem exit_num1 : numbered (xL1.map BlkL.blk) xIds1 = true := by decide +kernel

theorem exit_sym1 : symRun xS1 (xL1.map BlkL.blk) xIds1 = xS2 := by decide +kernel

theorem exit_num2 : numbered (xL2.map BlkL.blk) xIds2 = true := by decide +kernel

theorem exit_sym2 : symRun xS2 (xL2.map BlkL.blk) xIds2 = xS3 := by decide +kernel

theorem exit_obl0 : oblig xS0 (xL0.map BlkL.blk) xIds0 = xO0 := by decide +kernel

theorem exit_obl1 : oblig xS1 (xL1.map BlkL.blk) xIds1 = xO1 := by decide +kernel

theorem exit_obl2 : oblig xS2 (xL2.map BlkL.blk) xIds2 = xO2 := by decide +kernel

end VG.Proof.Fe48.X86_64.P384ChainExit
