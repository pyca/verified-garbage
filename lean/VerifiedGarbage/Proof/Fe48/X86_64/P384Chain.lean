module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Chain
public import VerifiedGarbage.Proof.Fe48.X86_64.P384N
public import VerifiedGarbage.Proof.Fe48.X86_64.FldSym

/-!
# P-384 on x86-64 with AVX512_IFMA: a window's code is a program of checked blocks

`winCode` (`Impl/Fe48/X86_64/P384Chain.lean`) is two parts (`wC0`, `wC1`) of `FldS.lean`'s blocks, each checked
(`win_run0`, `win_run1`) from the elements the window starts with (`wK0`) back to them: the chain can run it again.
Its values are linear combinations of atoms (`FldSym.lean`), the inputs and the products, which `wVal` names.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Chain

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384Chain VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

/-- What a window writes: its working slots, the products' spill, and the chain's slots. -/
def zW : List (Nat × Nat) := [(2240, 1056), (3552, 512)]

def parW : Par := { parC with zs := zW }

/-- A window's inputs: the chain's point and the column. -/
structure WinIn (m : Nat) where
  X : Fin m
  N : Fin m
  H : Fin m
  L : Fin m
  xc : Fin m
  nc : Fin m
  zc : Fin m
  C : Fin m

deriving instance DecidableEq for Tm

def wo0 : List Out := [⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, [⟨7, 1, false⟩]⟩, ⟨143, 0, [⟨0, 1, false⟩]⟩, ⟨143, 1, [⟨1, 1, false⟩]⟩, ⟨143, 2, [⟨2, 1, false⟩]⟩, ⟨143, 3, [⟨3, 1, false⟩]⟩, ⟨151, 0, [⟨4, 1, false⟩]⟩, ⟨151, 1, [⟨5, 1, false⟩]⟩, ⟨151, 2, [⟨6, 1, false⟩]⟩, ⟨151, 3, [⟨7, 1, false⟩]⟩, ⟨52, 0, [⟨8, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩, ⟨52, 2, [⟨10, 1, false⟩]⟩, ⟨52, 3, [⟨11, 1, false⟩]⟩]

def wo1 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, [⟨10, 1, false⟩]⟩, ⟨8, 0, [⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨2, 6, true⟩, ⟨14, 1, false⟩]⟩, ⟨8, 3, [⟨10, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨143, 0, [⟨4, 1, false⟩]⟩, ⟨143, 1, [⟨5, 1, false⟩]⟩, ⟨143, 2, [⟨6, 1, false⟩]⟩, ⟨143, 3, [⟨7, 1, false⟩]⟩, ⟨151, 0, [⟨8, 1, false⟩]⟩, ⟨151, 1, [⟨9, 1, false⟩]⟩, ⟨151, 2, [⟨10, 1, false⟩]⟩, ⟨151, 3, [⟨11, 1, false⟩]⟩, ⟨52, 0, [⟨12, 1, false⟩]⟩, ⟨52, 1, [⟨13, 1, false⟩]⟩, ⟨52, 2, [⟨14, 1, false⟩]⟩, ⟨52, 3, [⟨15, 1, false⟩]⟩]

def wo2 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨16, 1, false⟩]⟩, ⟨0, 1, [⟨11, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨16, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 3, [⟨9, 1, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨102, 2, [⟨6, 1, false⟩]⟩, ⟨102, 3, [⟨7, 1, false⟩]⟩, ⟨151, 0, [⟨12, 1, false⟩]⟩, ⟨151, 1, [⟨13, 1, false⟩]⟩, ⟨151, 2, [⟨14, 1, false⟩]⟩, ⟨151, 3, [⟨15, 1, false⟩]⟩, ⟨52, 0, [⟨16, 1, false⟩]⟩, ⟨52, 1, [⟨17, 1, false⟩]⟩, ⟨52, 2, [⟨18, 1, false⟩]⟩, ⟨52, 3, [⟨19, 1, false⟩]⟩]

def wo3 : List Out := [⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨4, 2, true⟩, ⟨16, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩, ⟨5, 2, false⟩]⟩, ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨151, 0, [⟨12, 1, false⟩]⟩, ⟨151, 1, [⟨13, 1, false⟩]⟩, ⟨151, 2, [⟨14, 1, false⟩]⟩, ⟨151, 3, [⟨15, 1, false⟩]⟩, ⟨52, 0, [⟨16, 1, false⟩]⟩, ⟨52, 1, [⟨17, 1, false⟩]⟩, ⟨52, 2, [⟨18, 1, false⟩]⟩, ⟨52, 3, [⟨19, 1, false⟩]⟩]

def wo4 : List Out := [⟨0, 0, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨17, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨14, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨16, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩, ⟨0, 1, true⟩, ⟨17, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨11, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨8, 1, false⟩]⟩, ⟨110, 1, [⟨9, 1, false⟩]⟩, ⟨110, 2, [⟨10, 1, false⟩]⟩, ⟨110, 3, [⟨11, 1, false⟩]⟩, ⟨151, 0, [⟨12, 1, false⟩]⟩, ⟨151, 1, [⟨13, 1, false⟩]⟩, ⟨151, 2, [⟨14, 1, false⟩]⟩, ⟨151, 3, [⟨15, 1, false⟩]⟩, ⟨52, 0, [⟨16, 1, false⟩]⟩, ⟨52, 1, [⟨17, 1, false⟩]⟩, ⟨52, 2, [⟨18, 1, false⟩]⟩, ⟨52, 3, [⟨19, 1, false⟩]⟩]

def wo5 : List Out := [⟨0, 0, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨0, 1, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨8, 2, [⟨5, 1, false⟩, ⟨4, 2, true⟩, ⟨18, 1, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨102, 2, [⟨6, 1, false⟩]⟩, ⟨102, 3, [⟨7, 1, false⟩]⟩, ⟨110, 0, [⟨8, 1, false⟩]⟩, ⟨110, 1, [⟨9, 1, false⟩]⟩, ⟨110, 2, [⟨10, 1, false⟩]⟩, ⟨110, 3, [⟨11, 1, false⟩]⟩, ⟨151, 0, [⟨12, 1, false⟩]⟩, ⟨151, 1, [⟨13, 1, false⟩]⟩, ⟨151, 2, [⟨14, 1, false⟩]⟩, ⟨151, 3, [⟨15, 1, false⟩]⟩, ⟨52, 0, [⟨16, 1, false⟩]⟩, ⟨52, 1, [⟨17, 1, false⟩]⟩, ⟨52, 2, [⟨18, 1, false⟩]⟩, ⟨52, 3, [⟨19, 1, false⟩]⟩]

def wo6 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩, ⟨5, 3, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨8, 2, true⟩, ⟨20, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨2, 6, true⟩, ⟨22, 1, false⟩]⟩, ⟨8, 3, []⟩, ⟨126, 0, [⟨0, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩]⟩, ⟨126, 3, [⟨3, 1, false⟩]⟩, ⟨118, 0, [⟨4, 1, false⟩]⟩, ⟨118, 1, [⟨5, 1, false⟩]⟩, ⟨118, 2, [⟨6, 1, false⟩]⟩, ⟨118, 3, [⟨7, 1, false⟩]⟩, ⟨110, 0, [⟨12, 1, false⟩]⟩, ⟨110, 1, [⟨13, 1, false⟩]⟩, ⟨110, 2, [⟨14, 1, false⟩]⟩, ⟨110, 3, [⟨15, 1, false⟩]⟩, ⟨151, 0, [⟨16, 1, false⟩]⟩, ⟨151, 1, [⟨17, 1, false⟩]⟩, ⟨151, 2, [⟨18, 1, false⟩]⟩, ⟨151, 3, [⟨19, 1, false⟩]⟩, ⟨52, 0, [⟨20, 1, false⟩]⟩, ⟨52, 1, [⟨21, 1, false⟩]⟩, ⟨52, 2, [⟨22, 1, false⟩]⟩, ⟨52, 3, [⟨23, 1, false⟩]⟩]

def wo7 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨20, 1, false⟩]⟩, ⟨0, 1, [⟨10, 1, false⟩, ⟨9, 3, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨20, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 3, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨4, 1, false⟩]⟩, ⟨126, 1, [⟨5, 1, false⟩]⟩, ⟨126, 2, [⟨6, 1, false⟩]⟩, ⟨126, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩, ⟨110, 0, [⟨12, 1, false⟩]⟩, ⟨110, 1, [⟨13, 1, false⟩]⟩, ⟨110, 2, [⟨14, 1, false⟩]⟩, ⟨110, 3, [⟨15, 1, false⟩]⟩, ⟨151, 0, [⟨16, 1, false⟩]⟩, ⟨151, 1, [⟨17, 1, false⟩]⟩, ⟨151, 2, [⟨18, 1, false⟩]⟩, ⟨151, 3, [⟨19, 1, false⟩]⟩, ⟨52, 0, [⟨20, 1, false⟩]⟩, ⟨52, 1, [⟨21, 1, false⟩]⟩, ⟨52, 2, [⟨22, 1, false⟩]⟩, ⟨52, 3, [⟨23, 1, false⟩]⟩]

def wo8 : List Out := [⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨4, 2, true⟩, ⟨24, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨3, 1, false⟩]⟩, ⟨143, 0, [⟨0, 1, false⟩]⟩, ⟨143, 1, [⟨1, 1, false⟩]⟩, ⟨143, 2, [⟨2, 1, false⟩]⟩, ⟨143, 3, [⟨3, 1, false⟩]⟩, ⟨118, 0, [⟨12, 1, false⟩]⟩, ⟨118, 1, [⟨13, 1, false⟩]⟩, ⟨118, 2, [⟨14, 1, false⟩]⟩, ⟨118, 3, [⟨15, 1, false⟩]⟩, ⟨110, 0, [⟨16, 1, false⟩]⟩, ⟨110, 1, [⟨17, 1, false⟩]⟩, ⟨110, 2, [⟨18, 1, false⟩]⟩, ⟨110, 3, [⟨19, 1, false⟩]⟩, ⟨151, 0, [⟨20, 1, false⟩]⟩, ⟨151, 1, [⟨21, 1, false⟩]⟩, ⟨151, 2, [⟨22, 1, false⟩]⟩, ⟨151, 3, [⟨23, 1, false⟩]⟩, ⟨52, 0, [⟨24, 1, false⟩]⟩, ⟨52, 1, [⟨25, 1, false⟩]⟩, ⟨52, 2, [⟨26, 1, false⟩]⟩, ⟨52, 3, [⟨27, 1, false⟩]⟩]

def wo9 : List Out := [⟨0, 0, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨16, 1, false⟩]⟩, ⟨0, 2, [⟨1, 1, false⟩, ⟨0, 2, true⟩, ⟨22, 1, false⟩]⟩, ⟨0, 3, [⟨17, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨20, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩]⟩, ⟨8, 2, [⟨15, 1, false⟩]⟩, ⟨8, 3, [⟨7, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨143, 0, [⟨4, 1, false⟩]⟩, ⟨143, 1, [⟨5, 1, false⟩]⟩, ⟨143, 2, [⟨6, 1, false⟩]⟩, ⟨143, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩, ⟨110, 0, [⟨12, 1, false⟩]⟩, ⟨110, 1, [⟨13, 1, false⟩]⟩, ⟨110, 2, [⟨14, 1, false⟩]⟩, ⟨110, 3, [⟨15, 1, false⟩]⟩, ⟨151, 0, [⟨16, 1, false⟩]⟩, ⟨151, 1, [⟨17, 1, false⟩]⟩, ⟨151, 2, [⟨18, 1, false⟩]⟩, ⟨151, 3, [⟨19, 1, false⟩]⟩, ⟨52, 0, [⟨20, 1, false⟩]⟩, ⟨52, 1, [⟨21, 1, false⟩]⟩, ⟨52, 2, [⟨22, 1, false⟩]⟩, ⟨52, 3, [⟨23, 1, false⟩]⟩]

def wo10 : List Out := [⟨0, 0, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨24, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨0, 3, [⟨19, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨24, 1, false⟩]⟩, ⟨8, 1, [⟨7, 1, false⟩]⟩, ⟨8, 2, [⟨15, 1, false⟩]⟩, ⟨8, 3, [⟨7, 1, false⟩]⟩, ⟨126, 0, [⟨0, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩]⟩, ⟨126, 3, [⟨3, 1, false⟩]⟩, ⟨143, 0, [⟨8, 1, false⟩]⟩, ⟨143, 1, [⟨9, 1, false⟩]⟩, ⟨143, 2, [⟨10, 1, false⟩]⟩, ⟨143, 3, [⟨11, 1, false⟩]⟩, ⟨151, 0, [⟨20, 1, false⟩]⟩, ⟨151, 1, [⟨21, 1, false⟩]⟩, ⟨151, 2, [⟨22, 1, false⟩]⟩, ⟨151, 3, [⟨23, 1, false⟩]⟩, ⟨52, 0, [⟨24, 1, false⟩]⟩, ⟨52, 1, [⟨25, 1, false⟩]⟩, ⟨52, 2, [⟨26, 1, false⟩]⟩, ⟨52, 3, [⟨27, 1, false⟩]⟩]

def wo11 : List Out := [⟨0, 0, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨16, 1, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩, ⟨6, 1, true⟩, ⟨18, 1, false⟩]⟩, ⟨0, 3, [⟨0, 4, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨16, 1, false⟩]⟩, ⟨8, 1, [⟨0, 4, false⟩]⟩, ⟨8, 2, [⟨0, 4, false⟩]⟩, ⟨8, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨4, 1, false⟩]⟩, ⟨126, 1, [⟨5, 1, false⟩]⟩, ⟨126, 2, [⟨6, 1, false⟩]⟩, ⟨126, 3, [⟨7, 1, false⟩]⟩, ⟨143, 0, [⟨8, 1, false⟩]⟩, ⟨143, 1, [⟨9, 1, false⟩]⟩, ⟨143, 2, [⟨10, 1, false⟩]⟩, ⟨143, 3, [⟨11, 1, false⟩]⟩, ⟨151, 0, [⟨12, 1, false⟩]⟩, ⟨151, 1, [⟨13, 1, false⟩]⟩, ⟨151, 2, [⟨14, 1, false⟩]⟩, ⟨151, 3, [⟨15, 1, false⟩]⟩, ⟨52, 0, [⟨16, 1, false⟩]⟩, ⟨52, 1, [⟨17, 1, false⟩]⟩, ⟨52, 2, [⟨18, 1, false⟩]⟩, ⟨52, 3, [⟨19, 1, false⟩]⟩]

def wo12 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨6, 1, true⟩, ⟨20, 1, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩, ⟨2, 1, true⟩, ⟨1, 2, true⟩, ⟨3, 1, true⟩, ⟨22, 1, false⟩]⟩, ⟨0, 3, [⟨18, 1, false⟩]⟩, ⟨8, 0, [⟨0, 1, false⟩, ⟨2, 1, true⟩, ⟨1, 3, true⟩, ⟨20, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨2, 1, true⟩, ⟨1, 2, true⟩, ⟨3, 1, false⟩, ⟨22, 1, false⟩]⟩, ⟨8, 3, [⟨15, 1, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨8, 1, false⟩]⟩, ⟨126, 1, [⟨9, 1, false⟩]⟩, ⟨126, 2, [⟨10, 1, false⟩]⟩, ⟨126, 3, [⟨11, 1, false⟩]⟩, ⟨52, 0, [⟨20, 1, false⟩]⟩, ⟨52, 1, [⟨21, 1, false⟩]⟩, ⟨52, 2, [⟨22, 1, false⟩]⟩, ⟨52, 3, [⟨23, 1, false⟩]⟩]

def wo13 : List Out := [⟨143, 0, [⟨4, 1, false⟩, ⟨6, 1, true⟩, ⟨5, 2, true⟩, ⟨12, 1, false⟩]⟩, ⟨143, 1, [⟨0, 2, true⟩, ⟨1, 2, true⟩, ⟨13, 1, false⟩]⟩, ⟨143, 2, [⟨9, 1, false⟩, ⟨10, 1, true⟩, ⟨14, 1, false⟩]⟩, ⟨143, 3, [⟨2, 3, false⟩]⟩, ⟨151, 0, []⟩, ⟨151, 1, []⟩, ⟨151, 2, []⟩, ⟨151, 3, [⟨3, 2, false⟩]⟩, ⟨52, 0, [⟨12, 1, false⟩]⟩, ⟨52, 1, [⟨13, 1, false⟩]⟩, ⟨52, 2, [⟨14, 1, false⟩]⟩, ⟨52, 3, [⟨15, 1, false⟩]⟩]

def wB0 : List Blk := [.lin wo0 (Lanes.genLin mb wIn0 wOut0),
  .mul,
  .lin wo1 (Lanes.genLin mb wIn1 wOut1),
  .mul,
  .lin wo2 (Lanes.genLin mb wIn2 wOut2),
  .mul,
  .lin wo3 (Lanes.genLin mb wIn3 wOut3),
  .mul,
  .lin wo4 (Lanes.genLin mb wIn4 wOut4),
  .mul,
  .lin wo5 (Lanes.genLin mb wIn5 wOut5),
  .mul,
  .lin wo6 (Lanes.genLin mb wIn6 wOut6),
  .mul]

def wIds0 : List Nat := [12, 13, 14, 15, 16, 17, 18]

def wB1 : List Blk := [.lin wo7 (Lanes.genLin mb wIn7 wOut7),
  .mul,
  .lin wo8 (Lanes.genLin mb wIn8 wOut8),
  .mul,
  .lin wo9 (Lanes.genLin mb wIn9 wOut9),
  .mul,
  .lin wo10 (Lanes.genLin mb wIn10 wOut10),
  .mul,
  .lin wo11 (Lanes.genLin mb wIn11 wOut11),
  .mul,
  .lin wo12 (Lanes.genLin mb wIn12 wOut12),
  .mul,
  .lin wo13 (Lanes.genLin mb wIn13 wOut13)]

def wIds1 : List Nat := [19, 20, 21, 22, 23, 24]

def wK0 : List EntS := [⟨143, 0, 9, 0⟩, ⟨143, 1, 8, -3⟩, ⟨143, 2, 9, 0⟩, ⟨143, 3, 3, 0⟩, ⟨151, 0, 3, 0⟩, ⟨151, 1, 2, 0⟩, ⟨151, 2, 1, 0⟩, ⟨151, 3, 2, 0⟩, ⟨52, 0, 8, -7⟩, ⟨52, 1, 8, -7⟩, ⟨52, 2, 8, -7⟩, ⟨52, 3, 8, -7⟩]

def wK1 : List EntS := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩, ⟨126, 0, 1, 0⟩, ⟨126, 1, 1, 0⟩, ⟨126, 2, 1, 0⟩, ⟨126, 3, 1, 0⟩, ⟨118, 0, 1, 0⟩, ⟨118, 1, 1, 0⟩, ⟨118, 2, 1, 0⟩, ⟨118, 3, 1, 0⟩, ⟨110, 0, 1, 0⟩, ⟨110, 1, 1, 0⟩, ⟨110, 2, 1, 0⟩, ⟨110, 3, 1, 0⟩, ⟨151, 0, 3, 0⟩, ⟨151, 1, 2, 0⟩, ⟨151, 2, 1, 0⟩, ⟨151, 3, 2, 0⟩, ⟨52, 0, 8, -7⟩, ⟨52, 1, 8, -7⟩, ⟨52, 2, 8, -7⟩, ⟨52, 3, 8, -7⟩]

def wS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨5, 1, false⟩], [⟨10, 1, false⟩], [⟨15, 1, false⟩], [⟨16, 1, false⟩], [⟨21, 1, false⟩], [⟨26, 1, false⟩], [⟨31, 1, false⟩], [⟨32, 1, false⟩], [⟨37, 1, false⟩], [⟨42, 1, false⟩], [⟨47, 1, false⟩]]

def wS1 : List (List Tm) := [[⟨72, 1, false⟩], [⟨73, 1, false⟩], [⟨74, 1, false⟩], [⟨75, 1, false⟩], [⟨68, 1, false⟩], [⟨69, 1, false⟩], [⟨70, 1, false⟩], [⟨71, 1, false⟩], [⟨64, 1, false⟩], [⟨65, 1, false⟩], [⟨66, 1, false⟩], [⟨67, 1, false⟩], [⟨52, 1, false⟩], [⟨53, 1, false⟩], [⟨54, 1, false⟩], [⟨55, 1, false⟩], [⟨16, 1, false⟩], [⟨21, 1, false⟩], [⟨26, 1, false⟩], [⟨31, 1, false⟩], [⟨32, 1, false⟩], [⟨37, 1, false⟩], [⟨42, 1, false⟩], [⟨47, 1, false⟩]]

def wS2 : List (List Tm) := [[⟨92, 1, false⟩, ⟨94, 1, true⟩, ⟨93, 2, true⟩, ⟨32, 1, false⟩], [⟨96, 2, true⟩, ⟨97, 2, true⟩, ⟨37, 1, false⟩], [⟨85, 1, false⟩, ⟨86, 1, true⟩, ⟨42, 1, false⟩], [⟨98, 3, false⟩], [], [], [], [⟨99, 2, false⟩], [⟨32, 1, false⟩], [⟨37, 1, false⟩], [⟨42, 1, false⟩], [⟨47, 1, false⟩]]

section
variable {m : Nat} [NeZero m]

def wP_g0 (I : WinIn m) : Fin m := (I.N) * (I.N)

def wP_A0 (I : WinIn m) : Fin m := (I.L) * (I.L)

def wP_q0 (I : WinIn m) : Fin m := (I.L) * (I.X)

def wP_Z0 (I : WinIn m) : Fin m := (I.H) * (I.C)

def wP_b0 (I : WinIn m) : Fin m := (wP_g0 I) * (I.X)

def wP_LA0 (I : WinIn m) : Fin m := (I.L) * (wP_A0 I)

def wP_h0 (I : WinIn m) : Fin m := (wP_g0 I) * (wP_g0 I - Fin.ofNat m 6 * wP_q0 I)

def wP_dd (I : WinIn m) : Fin m := (I.zc) * (I.zc)

def wL_N1 (I : WinIn m) : Fin m := (wP_h0 I + Fin.ofNat m 2 * wP_LA0 I)

def wL_X1 (I : WinIn m) : Fin m := (wP_A0 I - Fin.ofNat m 2 * wP_b0 I)

def wL_D0 (I : WinIn m) : Fin m := (wP_A0 I - Fin.ofNat m 3 * wP_b0 I)

def wP_DD0 (I : WinIn m) : Fin m := (wL_D0 I) * (wL_D0 I)

def wP_LN0 (I : WinIn m) : Fin m := (I.L) * (wL_N1 I)

def wP_g1 (I : WinIn m) : Fin m := (wL_N1 I) * (wL_N1 I)

def wP_Z1 (I : WinIn m) : Fin m := (wP_Z0 I) * (I.N)

def wL_L1 (I : WinIn m) : Fin m := (wP_DD0 I + wP_LN0 I)

def wP_b1 (I : WinIn m) : Fin m := (wP_g1 I) * (wL_X1 I)

def wP_A1 (I : WinIn m) : Fin m := (wL_L1 I) * (wL_L1 I)

def wP_G1 (I : WinIn m) : Fin m := (wP_g1 I) * (wP_g1 I)

def wP_Z2 (I : WinIn m) : Fin m := (wP_Z1 I) * (wL_N1 I)

def wL_X2 (I : WinIn m) : Fin m := (wP_A1 I - Fin.ofNat m 2 * wP_b1 I)

def wL_D1 (I : WinIn m) : Fin m := (wP_A1 I - Fin.ofNat m 3 * wP_b1 I)

def wP_M1 (I : WinIn m) : Fin m := (wL_L1 I) * (wL_D1 I)

def wP_Q1 (I : WinIn m) : Fin m := (wL_D1 I) * (wP_A1 I - wP_b1 I)

def wP_u1 (I : WinIn m) : Fin m := (wL_L1 I) * (wP_G1 I)

def wP_ddd (I : WinIn m) : Fin m := (I.zc) * (wP_dd I)

def wL_N2 (I : WinIn m) : Fin m := (wP_G1 I + Fin.ofNat m 2 * wP_M1 I)

def wL_L2 (I : WinIn m) : Fin m := (wP_u1 I + Fin.ofNat m 3 * wP_Q1 I)

def wP_g2 (I : WinIn m) : Fin m := (wL_N2 I) * (wL_N2 I)

def wP_A2 (I : WinIn m) : Fin m := (wL_L2 I) * (wL_L2 I)

def wP_q2 (I : WinIn m) : Fin m := (wL_L2 I) * (wL_X2 I)

def wP_Z3 (I : WinIn m) : Fin m := (wP_Z2 I) * (wL_N2 I)

def wP_b2 (I : WinIn m) : Fin m := (wP_g2 I) * (wL_X2 I)

def wP_LA2 (I : WinIn m) : Fin m := (wL_L2 I) * (wP_A2 I)

def wP_h2 (I : WinIn m) : Fin m := (wP_g2 I) * (wP_g2 I - Fin.ofNat m 6 * wP_q2 I)

def wL_N3 (I : WinIn m) : Fin m := (wP_h2 I + Fin.ofNat m 2 * wP_LA2 I)

def wL_X3 (I : WinIn m) : Fin m := (wP_A2 I - Fin.ofNat m 2 * wP_b2 I)

def wL_D2 (I : WinIn m) : Fin m := (wP_A2 I - Fin.ofNat m 3 * wP_b2 I)

def wP_DD2 (I : WinIn m) : Fin m := (wL_D2 I) * (wL_D2 I)

def wP_LN2 (I : WinIn m) : Fin m := (wL_L2 I) * (wL_N3 I)

def wP_g3 (I : WinIn m) : Fin m := (wL_N3 I) * (wL_N3 I)

def wP_Z4 (I : WinIn m) : Fin m := (wP_Z3 I) * (wL_N3 I)

def wL_L3 (I : WinIn m) : Fin m := (wP_DD2 I + wP_LN2 I)

def wP_b3 (I : WinIn m) : Fin m := (wP_g3 I) * (wL_X3 I)

def wP_A3 (I : WinIn m) : Fin m := (wL_L3 I) * (wL_L3 I)

def wP_G3 (I : WinIn m) : Fin m := (wP_g3 I) * (wP_g3 I)

def wP_ZZ (I : WinIn m) : Fin m := (wP_Z4 I) * (wP_Z4 I)

def wL_X4 (I : WinIn m) : Fin m := (wP_A3 I - Fin.ofNat m 2 * wP_b3 I)

def wL_D3 (I : WinIn m) : Fin m := (wP_A3 I - Fin.ofNat m 3 * wP_b3 I)

def wP_M3 (I : WinIn m) : Fin m := (wL_L3 I) * (wL_D3 I)

def wP_U (I : WinIn m) : Fin m := (I.xc) * (wP_ZZ I)

def wP_U1 (I : WinIn m) : Fin m := (wL_X4 I) * (wP_dd I)

def wP_yz (I : WinIn m) : Fin m := (I.nc) * (wP_Z4 I)

def wL_N4 (I : WinIn m) : Fin m := (wP_G3 I + Fin.ofNat m 2 * wP_M3 I)

def wL_Hd (I : WinIn m) : Fin m := (wP_U I - wP_U1 I)

def wP_I (I : WinIn m) : Fin m := (wL_Hd I) * (wL_Hd I)

def wP_S2 (I : WinIn m) : Fin m := (wP_yz I) * (wP_ZZ I)

def wP_S1 (I : WinIn m) : Fin m := (wL_N4 I) * (wP_ddd I)

def wP_ddZZ (I : WinIn m) : Fin m := (wP_dd I) * (wP_ZZ I)

def wL_r (I : WinIn m) : Fin m := (wP_S2 I - wP_S1 I)

def wP_RR (I : WinIn m) : Fin m := (wL_r I) * (wL_r I)

def wP_V4 (I : WinIn m) : Fin m := (wP_U1 I) * (Fin.ofNat m 4 * wP_I I)

def wP_J (I : WinIn m) : Fin m := (wL_Hd I) * (Fin.ofNat m 4 * wP_I I)

def wP_Zq4 (I : WinIn m) : Fin m := (Fin.ofNat m 4 * wP_I I) * (wP_ddZZ I)

def wL_Xo (I : WinIn m) : Fin m := (wP_RR I - wP_J I - Fin.ofNat m 2 * wP_V4 I)

def wL_E (I : WinIn m) : Fin m := (wP_RR I - wP_J I - Fin.ofNat m 3 * wP_V4 I)

def wP_rE (I : WinIn m) : Fin m := (wL_r I) * (wL_E I)

def wP_SJ (I : WinIn m) : Fin m := (wP_S1 I) * (wP_J I)

def wP_Lf (I : WinIn m) : Fin m := (wL_Xo I - wP_Zq4 I) * (wL_Xo I + wP_Zq4 I)

def wP_Cp (I : WinIn m) : Fin m := (I.zc) * (wP_Z4 I)

def wL_No (I : WinIn m) : Fin m := (-Fin.ofNat m 2 * wP_rE I - Fin.ofNat m 2 * wP_SJ I)

def wL_Co (I : WinIn m) : Fin m := (Fin.ofNat m 2 * wP_Cp I)

def wL_Lo (I : WinIn m) : Fin m := (Fin.ofNat m 3 * wP_Lf I)

/-- The atoms' values: inputs and biases (`0`), then the products of each round. -/
def wVal (I : WinIn m) : Nat → Nat → Fin m
  | 0, _ => I.X
  | 1, _ => I.N
  | 2, _ => I.H
  | 3, _ => I.L
  | 4, _ => I.xc
  | 5, _ => I.nc
  | 6, _ => I.zc
  | 7, _ => I.C
  | 12, 0 => wP_g0 I
  | 12, 1 => wP_A0 I
  | 12, 2 => wP_q0 I
  | 12, 3 => wP_Z0 I
  | 13, 0 => wP_b0 I
  | 13, 1 => wP_LA0 I
  | 13, 2 => wP_h0 I
  | 13, 3 => wP_dd I
  | 14, 0 => wP_DD0 I
  | 14, 1 => wP_LN0 I
  | 14, 2 => wP_g1 I
  | 14, 3 => wP_Z1 I
  | 15, 0 => wP_b1 I
  | 15, 1 => wP_A1 I
  | 15, 2 => wP_G1 I
  | 15, 3 => wP_Z2 I
  | 16, 0 => wP_M1 I
  | 16, 1 => wP_Q1 I
  | 16, 2 => wP_u1 I
  | 16, 3 => wP_ddd I
  | 17, 0 => wP_g2 I
  | 17, 1 => wP_A2 I
  | 17, 2 => wP_q2 I
  | 17, 3 => wP_Z3 I
  | 18, 0 => wP_b2 I
  | 18, 1 => wP_LA2 I
  | 18, 2 => wP_h2 I
  | 19, 0 => wP_DD2 I
  | 19, 1 => wP_LN2 I
  | 19, 2 => wP_g3 I
  | 19, 3 => wP_Z4 I
  | 20, 0 => wP_b3 I
  | 20, 1 => wP_A3 I
  | 20, 2 => wP_G3 I
  | 20, 3 => wP_ZZ I
  | 21, 0 => wP_M3 I
  | 21, 1 => wP_U I
  | 21, 2 => wP_U1 I
  | 21, 3 => wP_yz I
  | 22, 0 => wP_I I
  | 22, 1 => wP_S2 I
  | 22, 2 => wP_S1 I
  | 22, 3 => wP_ddZZ I
  | 23, 0 => wP_RR I
  | 23, 1 => wP_V4 I
  | 23, 2 => wP_J I
  | 23, 3 => wP_Zq4 I
  | 24, 0 => wP_rE I
  | 24, 1 => wP_SJ I
  | 24, 2 => wP_Lf I
  | 24, 3 => wP_Cp I
  | _, _ => 0

/-- The values of the atoms, by number: atom `4a + p` is `a`\'s in lane `p`. -/
def wEnv (I : WinIn m) (a : Nat) : Fin m := wVal I (a / 4) (a % 4)

def wO0 : List (Nat × List Tm × List Tm) := [(48, [⟨5, 1, false⟩], [⟨5, 1, false⟩]), (49, [⟨15, 1, false⟩], [⟨15, 1, false⟩]), (50, [⟨15, 1, false⟩], [⟨0, 1, false⟩]), (51, [⟨10, 1, false⟩], [⟨31, 1, false⟩]), (52, [⟨48, 1, false⟩], [⟨0, 1, false⟩]), (53, [⟨15, 1, false⟩], [⟨49, 1, false⟩]), (54, [⟨48, 1, false⟩], [⟨48, 1, false⟩, ⟨50, 6, true⟩, ⟨42, 1, false⟩]), (55, [⟨26, 1, false⟩], [⟨26, 1, false⟩]), (56, [⟨49, 1, false⟩, ⟨52, 3, true⟩, ⟨32, 1, false⟩], [⟨49, 1, false⟩, ⟨52, 3, true⟩, ⟨32, 1, false⟩]), (57, [⟨15, 1, false⟩], [⟨54, 1, false⟩, ⟨53, 2, false⟩]), (58, [⟨54, 1, false⟩, ⟨53, 2, false⟩], [⟨54, 1, false⟩, ⟨53, 2, false⟩]), (59, [⟨51, 1, false⟩], [⟨5, 1, false⟩]), (60, [⟨58, 1, false⟩], [⟨49, 1, false⟩, ⟨52, 2, true⟩, ⟨32, 1, false⟩]), (61, [⟨56, 1, false⟩, ⟨57, 1, false⟩], [⟨56, 1, false⟩, ⟨57, 1, false⟩]), (62, [⟨58, 1, false⟩], [⟨58, 1, false⟩]), (63, [⟨59, 1, false⟩], [⟨54, 1, false⟩, ⟨53, 2, false⟩]), (64, [⟨56, 1, false⟩, ⟨57, 1, false⟩], [⟨61, 1, false⟩, ⟨60, 3, true⟩, ⟨32, 1, false⟩]), (65, [⟨61, 1, false⟩, ⟨60, 3, true⟩, ⟨37, 1, false⟩], [⟨61, 1, false⟩, ⟨60, 1, true⟩, ⟨37, 1, false⟩]), (66, [⟨56, 1, false⟩, ⟨57, 1, false⟩], [⟨62, 1, false⟩]), (67, [⟨26, 1, false⟩], [⟨55, 1, false⟩]), (68, [⟨62, 1, false⟩, ⟨64, 2, false⟩], [⟨62, 1, false⟩, ⟨64, 2, false⟩]), (69, [⟨66, 1, false⟩, ⟨65, 3, false⟩], [⟨66, 1, false⟩, ⟨65, 3, false⟩]), (70, [⟨66, 1, false⟩, ⟨65, 3, false⟩], [⟨61, 1, false⟩, ⟨60, 2, true⟩, ⟨42, 1, false⟩]), (71, [⟨63, 1, false⟩], [⟨62, 1, false⟩, ⟨64, 2, false⟩]), (72, [⟨68, 1, false⟩], [⟨61, 1, false⟩, ⟨60, 2, true⟩, ⟨32, 1, false⟩]), (73, [⟨66, 1, false⟩, ⟨65, 3, false⟩], [⟨69, 1, false⟩]), (74, [⟨68, 1, false⟩], [⟨68, 1, false⟩, ⟨70, 6, true⟩, ⟨42, 1, false⟩]), (75, [], [])]

def wO1 : List (Nat × List Tm × List Tm) := [(76, [⟨69, 1, false⟩, ⟨72, 3, true⟩, ⟨32, 1, false⟩], [⟨69, 1, false⟩, ⟨72, 3, true⟩, ⟨32, 1, false⟩]), (77, [⟨66, 1, false⟩, ⟨65, 3, false⟩], [⟨74, 1, false⟩, ⟨73, 2, false⟩]), (78, [⟨74, 1, false⟩, ⟨73, 2, false⟩], [⟨74, 1, false⟩, ⟨73, 2, false⟩]), (79, [⟨71, 1, false⟩], [⟨74, 1, false⟩, ⟨73, 2, false⟩]), (80, [⟨78, 1, false⟩], [⟨69, 1, false⟩, ⟨72, 2, true⟩, ⟨32, 1, false⟩]), (81, [⟨76, 1, false⟩, ⟨77, 1, false⟩], [⟨76, 1, false⟩, ⟨77, 1, false⟩]), (82, [⟨78, 1, false⟩], [⟨78, 1, false⟩]), (83, [⟨79, 1, false⟩], [⟨79, 1, false⟩]), (84, [⟨76, 1, false⟩, ⟨77, 1, false⟩], [⟨81, 1, false⟩, ⟨80, 3, true⟩, ⟨32, 1, false⟩]), (85, [⟨16, 1, false⟩], [⟨83, 1, false⟩]), (86, [⟨81, 1, false⟩, ⟨80, 2, true⟩, ⟨42, 1, false⟩], [⟨55, 1, false⟩]), (87, [⟨21, 1, false⟩], [⟨79, 1, false⟩]), (88, [⟨85, 1, false⟩, ⟨86, 1, true⟩, ⟨32, 1, false⟩], [⟨85, 1, false⟩, ⟨86, 1, true⟩, ⟨32, 1, false⟩]), (89, [⟨87, 1, false⟩], [⟨83, 1, false⟩]), (90, [⟨82, 1, false⟩, ⟨84, 2, false⟩], [⟨67, 1, false⟩]), (91, [⟨55, 1, false⟩], [⟨83, 1, false⟩]), (92, [⟨89, 1, false⟩, ⟨90, 1, true⟩, ⟨32, 1, false⟩], [⟨89, 1, false⟩, ⟨90, 1, true⟩, ⟨32, 1, false⟩]), (93, [⟨86, 1, false⟩], [⟨88, 4, false⟩]), (94, [⟨85, 1, false⟩, ⟨86, 1, true⟩, ⟨42, 1, false⟩], [⟨88, 4, false⟩]), (95, [⟨88, 4, false⟩], [⟨91, 1, false⟩]), (96, [⟨89, 1, false⟩, ⟨90, 1, true⟩, ⟨32, 1, false⟩], [⟨92, 1, false⟩, ⟨94, 1, true⟩, ⟨93, 3, true⟩, ⟨32, 1, false⟩]), (97, [⟨90, 1, false⟩], [⟨94, 1, false⟩]), (98, [⟨92, 1, false⟩, ⟨94, 1, true⟩, ⟨93, 2, true⟩, ⟨95, 1, true⟩, ⟨42, 1, false⟩], [⟨92, 1, false⟩, ⟨94, 1, true⟩, ⟨93, 2, true⟩, ⟨95, 1, false⟩, ⟨42, 1, false⟩]), (99, [⟨26, 1, false⟩], [⟨79, 1, false⟩])]

theorem wob_g0 (I : WinIn m) : wEnv I 48 = evF (wEnv I) [⟨5, 1, false⟩] * evF (wEnv I) [⟨5, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_g0, Bool.cond_false, fin1]
  grind

theorem wob_A0 (I : WinIn m) : wEnv I 49 = evF (wEnv I) [⟨15, 1, false⟩] * evF (wEnv I) [⟨15, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_A0, Bool.cond_false, fin1]
  grind

theorem wob_q0 (I : WinIn m) : wEnv I 50 = evF (wEnv I) [⟨15, 1, false⟩] * evF (wEnv I) [⟨0, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_q0, Bool.cond_false, fin1]
  grind

theorem wob_Z0 (I : WinIn m) : wEnv I 51 = evF (wEnv I) [⟨10, 1, false⟩] * evF (wEnv I) [⟨31, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z0, Bool.cond_false, fin1]
  grind

theorem wob_b0 (I : WinIn m) : wEnv I 52 = evF (wEnv I) [⟨48, 1, false⟩] * evF (wEnv I) [⟨0, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_b0, Bool.cond_false, fin1]
  grind

theorem wob_LA0 (I : WinIn m) : wEnv I 53 = evF (wEnv I) [⟨15, 1, false⟩] * evF (wEnv I) [⟨49, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_LA0, Bool.cond_false, fin1]
  grind

theorem wob_h0 (I : WinIn m) : wEnv I 54 = evF (wEnv I) [⟨48, 1, false⟩] * evF (wEnv I) [⟨48, 1, false⟩, ⟨50, 6, true⟩, ⟨42, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_h0, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_dd (I : WinIn m) : wEnv I 55 = evF (wEnv I) [⟨26, 1, false⟩] * evF (wEnv I) [⟨26, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_dd, Bool.cond_false, fin1]
  grind

theorem wob_DD0 (I : WinIn m) : wEnv I 56 = evF (wEnv I) [⟨49, 1, false⟩, ⟨52, 3, true⟩, ⟨32, 1, false⟩] * evF (wEnv I) [⟨49, 1, false⟩, ⟨52, 3, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_DD0, wL_D0, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_LN0 (I : WinIn m) : wEnv I 57 = evF (wEnv I) [⟨15, 1, false⟩] * evF (wEnv I) [⟨54, 1, false⟩, ⟨53, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_LN0, wL_N1, Bool.cond_false, fin1]
  grind

theorem wob_g1 (I : WinIn m) : wEnv I 58 = evF (wEnv I) [⟨54, 1, false⟩, ⟨53, 2, false⟩] * evF (wEnv I) [⟨54, 1, false⟩, ⟨53, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_g1, wL_N1, Bool.cond_false, fin1]
  grind

theorem wob_Z1 (I : WinIn m) : wEnv I 59 = evF (wEnv I) [⟨51, 1, false⟩] * evF (wEnv I) [⟨5, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z1, Bool.cond_false, fin1]
  grind

theorem wob_b1 (I : WinIn m) : wEnv I 60 = evF (wEnv I) [⟨58, 1, false⟩] * evF (wEnv I) [⟨49, 1, false⟩, ⟨52, 2, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_b1, wL_X1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_A1 (I : WinIn m) : wEnv I 61 = evF (wEnv I) [⟨56, 1, false⟩, ⟨57, 1, false⟩] * evF (wEnv I) [⟨56, 1, false⟩, ⟨57, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_A1, wL_L1, Bool.cond_false, fin1]
  grind

theorem wob_G1 (I : WinIn m) : wEnv I 62 = evF (wEnv I) [⟨58, 1, false⟩] * evF (wEnv I) [⟨58, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_G1, Bool.cond_false, fin1]
  grind

theorem wob_Z2 (I : WinIn m) : wEnv I 63 = evF (wEnv I) [⟨59, 1, false⟩] * evF (wEnv I) [⟨54, 1, false⟩, ⟨53, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z2, wL_N1, Bool.cond_false, fin1]
  grind

theorem wob_M1 (I : WinIn m) : wEnv I 64 = evF (wEnv I) [⟨56, 1, false⟩, ⟨57, 1, false⟩] * evF (wEnv I) [⟨61, 1, false⟩, ⟨60, 3, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_M1, wL_D1, wL_L1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_Q1 (I : WinIn m) : wEnv I 65 = evF (wEnv I) [⟨61, 1, false⟩, ⟨60, 3, true⟩, ⟨37, 1, false⟩] * evF (wEnv I) [⟨61, 1, false⟩, ⟨60, 1, true⟩, ⟨37, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Q1, wL_D1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_u1 (I : WinIn m) : wEnv I 66 = evF (wEnv I) [⟨56, 1, false⟩, ⟨57, 1, false⟩] * evF (wEnv I) [⟨62, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_u1, wL_L1, Bool.cond_false, fin1]
  grind

theorem wob_ddd (I : WinIn m) : wEnv I 67 = evF (wEnv I) [⟨26, 1, false⟩] * evF (wEnv I) [⟨55, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_ddd, Bool.cond_false, fin1]
  grind

theorem wob_g2 (I : WinIn m) : wEnv I 68 = evF (wEnv I) [⟨62, 1, false⟩, ⟨64, 2, false⟩] * evF (wEnv I) [⟨62, 1, false⟩, ⟨64, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_g2, wL_N2, Bool.cond_false, fin1]
  grind

theorem wob_A2 (I : WinIn m) : wEnv I 69 = evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 3, false⟩] * evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 3, false⟩] := by
  simp only [wEnv, wVal, evF, wP_A2, wL_L2, Bool.cond_false, fin1]
  grind

theorem wob_q2 (I : WinIn m) : wEnv I 70 = evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 3, false⟩] * evF (wEnv I) [⟨61, 1, false⟩, ⟨60, 2, true⟩, ⟨42, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_q2, wL_X2, wL_L2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_Z3 (I : WinIn m) : wEnv I 71 = evF (wEnv I) [⟨63, 1, false⟩] * evF (wEnv I) [⟨62, 1, false⟩, ⟨64, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z3, wL_N2, Bool.cond_false, fin1]
  grind

theorem wob_b2 (I : WinIn m) : wEnv I 72 = evF (wEnv I) [⟨68, 1, false⟩] * evF (wEnv I) [⟨61, 1, false⟩, ⟨60, 2, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_b2, wL_X2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_LA2 (I : WinIn m) : wEnv I 73 = evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 3, false⟩] * evF (wEnv I) [⟨69, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_LA2, wL_L2, Bool.cond_false, fin1]
  grind

theorem wob_h2 (I : WinIn m) : wEnv I 74 = evF (wEnv I) [⟨68, 1, false⟩] * evF (wEnv I) [⟨68, 1, false⟩, ⟨70, 6, true⟩, ⟨42, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_h2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_dummy6 (I : WinIn m) : wEnv I 75 = evF (wEnv I) [] * evF (wEnv I) [] := by
  simp only [wEnv, wVal, evF]
  grind

theorem wob_DD2 (I : WinIn m) : wEnv I 76 = evF (wEnv I) [⟨69, 1, false⟩, ⟨72, 3, true⟩, ⟨32, 1, false⟩] * evF (wEnv I) [⟨69, 1, false⟩, ⟨72, 3, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_DD2, wL_D2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_LN2 (I : WinIn m) : wEnv I 77 = evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 3, false⟩] * evF (wEnv I) [⟨74, 1, false⟩, ⟨73, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_LN2, wL_N3, wL_L2, Bool.cond_false, fin1]
  grind

theorem wob_g3 (I : WinIn m) : wEnv I 78 = evF (wEnv I) [⟨74, 1, false⟩, ⟨73, 2, false⟩] * evF (wEnv I) [⟨74, 1, false⟩, ⟨73, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_g3, wL_N3, Bool.cond_false, fin1]
  grind

theorem wob_Z4 (I : WinIn m) : wEnv I 79 = evF (wEnv I) [⟨71, 1, false⟩] * evF (wEnv I) [⟨74, 1, false⟩, ⟨73, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z4, wL_N3, Bool.cond_false, fin1]
  grind

theorem wob_b3 (I : WinIn m) : wEnv I 80 = evF (wEnv I) [⟨78, 1, false⟩] * evF (wEnv I) [⟨69, 1, false⟩, ⟨72, 2, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_b3, wL_X3, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_A3 (I : WinIn m) : wEnv I 81 = evF (wEnv I) [⟨76, 1, false⟩, ⟨77, 1, false⟩] * evF (wEnv I) [⟨76, 1, false⟩, ⟨77, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_A3, wL_L3, Bool.cond_false, fin1]
  grind

theorem wob_G3 (I : WinIn m) : wEnv I 82 = evF (wEnv I) [⟨78, 1, false⟩] * evF (wEnv I) [⟨78, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_G3, Bool.cond_false, fin1]
  grind

theorem wob_ZZ (I : WinIn m) : wEnv I 83 = evF (wEnv I) [⟨79, 1, false⟩] * evF (wEnv I) [⟨79, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_ZZ, Bool.cond_false, fin1]
  grind

theorem wob_M3 (I : WinIn m) : wEnv I 84 = evF (wEnv I) [⟨76, 1, false⟩, ⟨77, 1, false⟩] * evF (wEnv I) [⟨81, 1, false⟩, ⟨80, 3, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_M3, wL_D3, wL_L3, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_U (I : WinIn m) : wEnv I 85 = evF (wEnv I) [⟨16, 1, false⟩] * evF (wEnv I) [⟨83, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_U, Bool.cond_false, fin1]
  grind

theorem wob_U1 (I : WinIn m) : wEnv I 86 = evF (wEnv I) [⟨81, 1, false⟩, ⟨80, 2, true⟩, ⟨42, 1, false⟩] * evF (wEnv I) [⟨55, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_U1, wL_X4, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_yz (I : WinIn m) : wEnv I 87 = evF (wEnv I) [⟨21, 1, false⟩] * evF (wEnv I) [⟨79, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_yz, Bool.cond_false, fin1]
  grind

theorem wob_I (I : WinIn m) : wEnv I 88 = evF (wEnv I) [⟨85, 1, false⟩, ⟨86, 1, true⟩, ⟨32, 1, false⟩] * evF (wEnv I) [⟨85, 1, false⟩, ⟨86, 1, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_I, wL_Hd, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_S2 (I : WinIn m) : wEnv I 89 = evF (wEnv I) [⟨87, 1, false⟩] * evF (wEnv I) [⟨83, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_S2, Bool.cond_false, fin1]
  grind

theorem wob_S1 (I : WinIn m) : wEnv I 90 = evF (wEnv I) [⟨82, 1, false⟩, ⟨84, 2, false⟩] * evF (wEnv I) [⟨67, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_S1, wL_N4, Bool.cond_false, fin1]
  grind

theorem wob_ddZZ (I : WinIn m) : wEnv I 91 = evF (wEnv I) [⟨55, 1, false⟩] * evF (wEnv I) [⟨83, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_ddZZ, Bool.cond_false, fin1]
  grind

theorem wob_RR (I : WinIn m) : wEnv I 92 = evF (wEnv I) [⟨89, 1, false⟩, ⟨90, 1, true⟩, ⟨32, 1, false⟩] * evF (wEnv I) [⟨89, 1, false⟩, ⟨90, 1, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_RR, wL_r, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_V4 (I : WinIn m) : wEnv I 93 = evF (wEnv I) [⟨86, 1, false⟩] * evF (wEnv I) [⟨88, 4, false⟩] := by
  simp only [wEnv, wVal, evF, wP_V4, Bool.cond_false, fin1]
  grind

theorem wob_J (I : WinIn m) : wEnv I 94 = evF (wEnv I) [⟨85, 1, false⟩, ⟨86, 1, true⟩, ⟨42, 1, false⟩] * evF (wEnv I) [⟨88, 4, false⟩] := by
  simp only [wEnv, wVal, evF, wP_J, wL_Hd, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_Zq4 (I : WinIn m) : wEnv I 95 = evF (wEnv I) [⟨88, 4, false⟩] * evF (wEnv I) [⟨91, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Zq4, Bool.cond_false, fin1]
  grind

theorem wob_rE (I : WinIn m) : wEnv I 96 = evF (wEnv I) [⟨89, 1, false⟩, ⟨90, 1, true⟩, ⟨32, 1, false⟩] * evF (wEnv I) [⟨92, 1, false⟩, ⟨94, 1, true⟩, ⟨93, 3, true⟩, ⟨32, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_rE, wL_E, wL_r, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_SJ (I : WinIn m) : wEnv I 97 = evF (wEnv I) [⟨90, 1, false⟩] * evF (wEnv I) [⟨94, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_SJ, Bool.cond_false, fin1]
  grind

theorem wob_Lf (I : WinIn m) : wEnv I 98 = evF (wEnv I) [⟨92, 1, false⟩, ⟨94, 1, true⟩, ⟨93, 2, true⟩, ⟨95, 1, true⟩, ⟨42, 1, false⟩] * evF (wEnv I) [⟨92, 1, false⟩, ⟨94, 1, true⟩, ⟨93, 2, true⟩, ⟨95, 1, false⟩, ⟨42, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Lf, wL_Xo, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_Cp (I : WinIn m) : wEnv I 99 = evF (wEnv I) [⟨26, 1, false⟩] * evF (wEnv I) [⟨79, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Cp, Bool.cond_false, fin1]
  grind

theorem win_ok0 (I : WinIn m) : ∀ q ∈ wO0, wEnv I q.1 = evF (wEnv I) q.2.1 * evF (wEnv I) q.2.2 := by
  intro q hq
  simp only [wO0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [wob_g0 I, wob_A0 I, wob_q0 I, wob_Z0 I, wob_b0 I, wob_LA0 I, wob_h0 I, wob_dd I, wob_DD0 I, wob_LN0 I, wob_g1 I, wob_Z1 I, wob_b1 I, wob_A1 I, wob_G1 I, wob_Z2 I, wob_M1 I, wob_Q1 I, wob_u1 I, wob_ddd I, wob_g2 I, wob_A2 I, wob_q2 I, wob_Z3 I, wob_b2 I, wob_LA2 I, wob_h2 I, wob_dummy6 I]

theorem win_ok1 (I : WinIn m) : ∀ q ∈ wO1, wEnv I q.1 = evF (wEnv I) q.2.1 * evF (wEnv I) q.2.2 := by
  intro q hq
  simp only [wO1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [wob_DD2 I, wob_LN2 I, wob_g3 I, wob_Z4 I, wob_b3 I, wob_A3 I, wob_G3 I, wob_ZZ I, wob_M3 I, wob_U I, wob_U1 I, wob_yz I, wob_I I, wob_S2 I, wob_S1 I, wob_ddZZ I, wob_RR I, wob_V4 I, wob_J I, wob_Zq4 I, wob_rE I, wob_SJ I, wob_Lf I, wob_Cp I]

end

theorem win_run0 : RunS parW 8 8 7 14 0 16 zN wK0 wB0 wK1 := by decide +kernel

theorem win_run1 : RunS parW 8 8 7 14 0 16 zN wK1 wB1 wK0 := by decide +kernel

theorem win_num0 : numbered wB0 wIds0 = true := by decide +kernel

theorem win_sym0 : symRun wS0 wB0 wIds0 = wS1 := by decide +kernel

theorem win_num1 : numbered wB1 wIds1 = true := by decide +kernel

theorem win_sym1 : symRun wS1 wB1 wIds1 = wS2 := by decide +kernel

theorem win_obl0 : oblig wS0 wB0 wIds0 = wO0 := by decide +kernel

theorem win_obl1 : oblig wS1 wB1 wIds1 = wO1 := by decide +kernel

end VG.Proof.Fe48.X86_64.P384Chain
