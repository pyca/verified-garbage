module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Chain
public import VerifiedGarbage.Proof.Fe48.X86_64.P384N
public import VerifiedGarbage.Proof.Fe48.X86_64.FldSym
public import VerifiedGarbage.Proof.Fe48.X86_64.FldLGen
import all Init.Data.Nat.Bitwise.Basic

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
def zW : List (Nat × Nat) := [(384, 256), (896, 256), (2240, 1056), (3776, 256)]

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
  U0 : Fin m
  C : Fin m
  U2 : Fin m
  U3 : Fin m

deriving instance DecidableEq for Tm

def wo0 : List Out := [⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, [⟨8, 1, false⟩]⟩, ⟨150, 0, [⟨0, 1, false⟩]⟩, ⟨150, 1, [⟨1, 1, false⟩]⟩, ⟨150, 2, [⟨2, 1, false⟩]⟩, ⟨150, 3, [⟨3, 1, false⟩]⟩, ⟨68, 3, [⟨4, 1, false⟩]⟩, ⟨84, 3, [⟨5, 1, false⟩]⟩, ⟨92, 3, [⟨6, 1, false⟩]⟩, ⟨60, 0, [⟨7, 1, false⟩]⟩, ⟨60, 1, [⟨8, 1, false⟩]⟩, ⟨60, 2, [⟨9, 1, false⟩]⟩, ⟨60, 3, [⟨10, 1, false⟩]⟩, ⟨52, 0, [⟨11, 1, false⟩]⟩, ⟨52, 1, [⟨12, 1, false⟩]⟩, ⟨52, 2, [⟨13, 1, false⟩]⟩, ⟨52, 3, [⟨14, 1, false⟩]⟩]

def wo1 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, [⟨10, 1, false⟩]⟩, ⟨8, 0, [⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨2, 6, true⟩, ⟨17, 1, false⟩]⟩, ⟨8, 3, [⟨10, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨150, 0, [⟨4, 1, false⟩]⟩, ⟨150, 1, [⟨5, 1, false⟩]⟩, ⟨150, 2, [⟨6, 1, false⟩]⟩, ⟨150, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨8, 1, false⟩]⟩, ⟨84, 3, [⟨9, 1, false⟩]⟩, ⟨92, 3, [⟨10, 1, false⟩]⟩, ⟨60, 0, [⟨11, 1, false⟩]⟩, ⟨60, 1, [⟨12, 1, false⟩]⟩, ⟨60, 2, [⟨13, 1, false⟩]⟩, ⟨60, 3, [⟨14, 1, false⟩]⟩, ⟨52, 0, [⟨15, 1, false⟩]⟩, ⟨52, 1, [⟨16, 1, false⟩]⟩, ⟨52, 2, [⟨17, 1, false⟩]⟩, ⟨52, 3, [⟨18, 1, false⟩]⟩]

def wo2 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨19, 1, false⟩]⟩, ⟨0, 1, [⟨11, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨19, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 3, [⟨9, 1, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨102, 2, [⟨6, 1, false⟩]⟩, ⟨102, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩]

def wo3 : List Out := [⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨4, 2, true⟩, ⟨19, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩, ⟨5, 2, false⟩]⟩, ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩]

def wo4 : List Out := [⟨0, 0, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨20, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨14, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨19, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩, ⟨0, 1, true⟩, ⟨20, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨11, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨110, 0, [⟨8, 1, false⟩]⟩, ⟨110, 1, [⟨9, 1, false⟩]⟩, ⟨110, 2, [⟨10, 1, false⟩]⟩, ⟨110, 3, [⟨11, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩]

def wo5 : List Out := [⟨0, 0, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨0, 1, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 3, false⟩]⟩, ⟨8, 2, [⟨5, 1, false⟩, ⟨4, 2, true⟩, ⟨21, 1, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨118, 1, [⟨1, 1, false⟩]⟩, ⟨118, 2, [⟨2, 1, false⟩]⟩, ⟨118, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨102, 2, [⟨6, 1, false⟩]⟩, ⟨102, 3, [⟨7, 1, false⟩]⟩, ⟨110, 0, [⟨8, 1, false⟩]⟩, ⟨110, 1, [⟨9, 1, false⟩]⟩, ⟨110, 2, [⟨10, 1, false⟩]⟩, ⟨110, 3, [⟨11, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩]

def wo6 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩, ⟨5, 3, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨8, 2, true⟩, ⟨23, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨2, 6, true⟩, ⟨25, 1, false⟩]⟩, ⟨8, 3, []⟩, ⟨126, 0, [⟨0, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩]⟩, ⟨126, 3, [⟨3, 1, false⟩]⟩, ⟨118, 0, [⟨4, 1, false⟩]⟩, ⟨118, 1, [⟨5, 1, false⟩]⟩, ⟨118, 2, [⟨6, 1, false⟩]⟩, ⟨118, 3, [⟨7, 1, false⟩]⟩, ⟨110, 0, [⟨12, 1, false⟩]⟩, ⟨110, 1, [⟨13, 1, false⟩]⟩, ⟨110, 2, [⟨14, 1, false⟩]⟩, ⟨110, 3, [⟨15, 1, false⟩]⟩, ⟨68, 3, [⟨16, 1, false⟩]⟩, ⟨84, 3, [⟨17, 1, false⟩]⟩, ⟨92, 3, [⟨18, 1, false⟩]⟩, ⟨60, 0, [⟨19, 1, false⟩]⟩, ⟨60, 1, [⟨20, 1, false⟩]⟩, ⟨60, 2, [⟨21, 1, false⟩]⟩, ⟨60, 3, [⟨22, 1, false⟩]⟩, ⟨52, 0, [⟨23, 1, false⟩]⟩, ⟨52, 1, [⟨24, 1, false⟩]⟩, ⟨52, 2, [⟨25, 1, false⟩]⟩, ⟨52, 3, [⟨26, 1, false⟩]⟩]

def wo7 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨23, 1, false⟩]⟩, ⟨0, 1, [⟨10, 1, false⟩, ⟨9, 3, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨0, 3, [⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨5, 1, false⟩, ⟨0, 3, true⟩, ⟨23, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨8, 3, [⟨2, 1, false⟩, ⟨1, 2, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨4, 1, false⟩]⟩, ⟨126, 1, [⟨5, 1, false⟩]⟩, ⟨126, 2, [⟨6, 1, false⟩]⟩, ⟨126, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩, ⟨110, 0, [⟨12, 1, false⟩]⟩, ⟨110, 1, [⟨13, 1, false⟩]⟩, ⟨110, 2, [⟨14, 1, false⟩]⟩, ⟨110, 3, [⟨15, 1, false⟩]⟩, ⟨68, 3, [⟨16, 1, false⟩]⟩, ⟨84, 3, [⟨17, 1, false⟩]⟩, ⟨92, 3, [⟨18, 1, false⟩]⟩, ⟨60, 0, [⟨19, 1, false⟩]⟩, ⟨60, 1, [⟨20, 1, false⟩]⟩, ⟨60, 2, [⟨21, 1, false⟩]⟩, ⟨60, 3, [⟨22, 1, false⟩]⟩, ⟨52, 0, [⟨23, 1, false⟩]⟩, ⟨52, 1, [⟨24, 1, false⟩]⟩, ⟨52, 2, [⟨25, 1, false⟩]⟩, ⟨52, 3, [⟨26, 1, false⟩]⟩]

def wo8 : List Out := [⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨9, 1, false⟩, ⟨4, 2, true⟩, ⟨27, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨3, 1, false⟩]⟩, ⟨150, 0, [⟨0, 1, false⟩]⟩, ⟨150, 1, [⟨1, 1, false⟩]⟩, ⟨150, 2, [⟨2, 1, false⟩]⟩, ⟨150, 3, [⟨3, 1, false⟩]⟩, ⟨118, 0, [⟨12, 1, false⟩]⟩, ⟨118, 1, [⟨13, 1, false⟩]⟩, ⟨118, 2, [⟨14, 1, false⟩]⟩, ⟨118, 3, [⟨15, 1, false⟩]⟩, ⟨110, 0, [⟨16, 1, false⟩]⟩, ⟨110, 1, [⟨17, 1, false⟩]⟩, ⟨110, 2, [⟨18, 1, false⟩]⟩, ⟨110, 3, [⟨19, 1, false⟩]⟩, ⟨68, 3, [⟨20, 1, false⟩]⟩, ⟨84, 3, [⟨21, 1, false⟩]⟩, ⟨92, 3, [⟨22, 1, false⟩]⟩, ⟨60, 0, [⟨23, 1, false⟩]⟩, ⟨60, 1, [⟨24, 1, false⟩]⟩, ⟨60, 2, [⟨25, 1, false⟩]⟩, ⟨60, 3, [⟨26, 1, false⟩]⟩, ⟨52, 0, [⟨27, 1, false⟩]⟩, ⟨52, 1, [⟨28, 1, false⟩]⟩, ⟨52, 2, [⟨29, 1, false⟩]⟩, ⟨52, 3, [⟨30, 1, false⟩]⟩]

def wo9 : List Out := [⟨0, 0, [⟨4, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨16, 1, false⟩]⟩, ⟨0, 2, [⟨1, 1, false⟩, ⟨0, 2, true⟩, ⟨25, 1, false⟩]⟩, ⟨0, 3, [⟨17, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨0, 3, true⟩, ⟨23, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩]⟩, ⟨8, 2, [⟨15, 1, false⟩]⟩, ⟨8, 3, [⟨7, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨150, 0, [⟨4, 1, false⟩]⟩, ⟨150, 1, [⟨5, 1, false⟩]⟩, ⟨150, 2, [⟨6, 1, false⟩]⟩, ⟨150, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨8, 1, false⟩]⟩, ⟨118, 1, [⟨9, 1, false⟩]⟩, ⟨118, 2, [⟨10, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩, ⟨110, 0, [⟨12, 1, false⟩]⟩, ⟨110, 1, [⟨13, 1, false⟩]⟩, ⟨110, 2, [⟨14, 1, false⟩]⟩, ⟨110, 3, [⟨15, 1, false⟩]⟩, ⟨68, 3, [⟨16, 1, false⟩]⟩, ⟨84, 3, [⟨17, 1, false⟩]⟩, ⟨92, 3, [⟨18, 1, false⟩]⟩, ⟨60, 0, [⟨19, 1, false⟩]⟩, ⟨60, 1, [⟨20, 1, false⟩]⟩, ⟨60, 2, [⟨21, 1, false⟩]⟩, ⟨60, 3, [⟨22, 1, false⟩]⟩, ⟨52, 0, [⟨23, 1, false⟩]⟩, ⟨52, 1, [⟨24, 1, false⟩]⟩, ⟨52, 2, [⟨25, 1, false⟩]⟩, ⟨52, 3, [⟨26, 1, false⟩]⟩]

def wo10 : List Out := [⟨0, 0, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨27, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨6, 1, false⟩, ⟨0, 2, false⟩]⟩, ⟨0, 3, [⟨19, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨27, 1, false⟩]⟩, ⟨8, 1, [⟨7, 1, false⟩]⟩, ⟨8, 2, [⟨15, 1, false⟩]⟩, ⟨8, 3, [⟨7, 1, false⟩]⟩, ⟨126, 0, [⟨0, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩]⟩, ⟨126, 2, [⟨2, 1, false⟩]⟩, ⟨126, 3, [⟨3, 1, false⟩]⟩, ⟨150, 0, [⟨8, 1, false⟩]⟩, ⟨150, 1, [⟨9, 1, false⟩]⟩, ⟨150, 2, [⟨10, 1, false⟩]⟩, ⟨150, 3, [⟨11, 1, false⟩]⟩, ⟨68, 3, [⟨20, 1, false⟩]⟩, ⟨84, 3, [⟨21, 1, false⟩]⟩, ⟨92, 3, [⟨22, 1, false⟩]⟩, ⟨60, 0, [⟨23, 1, false⟩]⟩, ⟨60, 1, [⟨24, 1, false⟩]⟩, ⟨60, 2, [⟨25, 1, false⟩]⟩, ⟨60, 3, [⟨26, 1, false⟩]⟩, ⟨52, 0, [⟨27, 1, false⟩]⟩, ⟨52, 1, [⟨28, 1, false⟩]⟩, ⟨52, 2, [⟨29, 1, false⟩]⟩, ⟨52, 3, [⟨30, 1, false⟩]⟩]

def wo11 : List Out := [⟨0, 0, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨19, 1, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩, ⟨6, 1, true⟩, ⟨21, 1, false⟩]⟩, ⟨0, 3, [⟨0, 4, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨19, 1, false⟩]⟩, ⟨8, 1, [⟨0, 4, false⟩]⟩, ⟨8, 2, [⟨0, 4, false⟩]⟩, ⟨8, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨4, 1, false⟩]⟩, ⟨126, 1, [⟨5, 1, false⟩]⟩, ⟨126, 2, [⟨6, 1, false⟩]⟩, ⟨126, 3, [⟨7, 1, false⟩]⟩, ⟨150, 0, [⟨8, 1, false⟩]⟩, ⟨150, 1, [⟨9, 1, false⟩]⟩, ⟨150, 2, [⟨10, 1, false⟩]⟩, ⟨150, 3, [⟨11, 1, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨16, 1, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩]

def wo12 : List Out := [⟨0, 0, [⟨5, 1, false⟩, ⟨6, 1, true⟩, ⟨23, 1, false⟩]⟩, ⟨0, 1, [⟨6, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩, ⟨2, 1, true⟩, ⟨1, 2, true⟩, ⟨3, 1, true⟩, ⟨25, 1, false⟩]⟩, ⟨0, 3, [⟨18, 1, false⟩]⟩, ⟨8, 0, [⟨0, 1, false⟩, ⟨2, 1, true⟩, ⟨1, 3, true⟩, ⟨23, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩, ⟨2, 1, true⟩, ⟨1, 2, true⟩, ⟨3, 1, false⟩, ⟨25, 1, false⟩]⟩, ⟨8, 3, [⟨15, 1, false⟩]⟩, ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩]⟩, ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨8, 1, false⟩]⟩, ⟨126, 1, [⟨9, 1, false⟩]⟩, ⟨126, 2, [⟨10, 1, false⟩]⟩, ⟨126, 3, [⟨11, 1, false⟩]⟩, ⟨68, 3, [⟨16, 1, false⟩]⟩, ⟨84, 3, [⟨17, 1, false⟩]⟩, ⟨92, 3, [⟨18, 1, false⟩]⟩, ⟨60, 0, [⟨19, 1, false⟩]⟩, ⟨60, 1, [⟨20, 1, false⟩]⟩, ⟨60, 2, [⟨21, 1, false⟩]⟩, ⟨60, 3, [⟨22, 1, false⟩]⟩, ⟨52, 0, [⟨23, 1, false⟩]⟩, ⟨52, 1, [⟨24, 1, false⟩]⟩, ⟨52, 2, [⟨25, 1, false⟩]⟩, ⟨52, 3, [⟨26, 1, false⟩]⟩]

def wo13 : List Out := [⟨150, 0, [⟨4, 1, false⟩, ⟨6, 1, true⟩, ⟨5, 2, true⟩, ⟨19, 1, false⟩]⟩, ⟨150, 1, [⟨0, 2, true⟩, ⟨1, 2, true⟩, ⟨20, 1, false⟩]⟩, ⟨150, 2, [⟨9, 1, false⟩, ⟨10, 1, true⟩, ⟨21, 1, false⟩]⟩, ⟨150, 3, [⟨2, 3, false⟩]⟩, ⟨68, 3, [⟨12, 1, false⟩]⟩, ⟨84, 3, [⟨13, 1, false⟩]⟩, ⟨92, 3, [⟨14, 1, false⟩]⟩, ⟨60, 0, [⟨15, 1, false⟩]⟩, ⟨60, 1, [⟨3, 2, false⟩]⟩, ⟨60, 2, [⟨17, 1, false⟩]⟩, ⟨60, 3, [⟨18, 1, false⟩]⟩, ⟨52, 0, [⟨19, 1, false⟩]⟩, ⟨52, 1, [⟨20, 1, false⟩]⟩, ⟨52, 2, [⟨21, 1, false⟩]⟩, ⟨52, 3, [⟨22, 1, false⟩]⟩]

def wL0 : List BlkL := [.loop (renO 110 102 wo0) (LanesK.loopM6 0 2496 2240 wIn0 wOut0) (LanesK.loopM7 0 2496 2240 wIn0 wOut0) (LanesK.loopBody 0 2496 2240 wIn0 wOut0),
  .prod false 2496 2240 2496,
  .loop (renO 118 126 wo1) (LanesK.loopM6 2496 2752 3008 wIn1 wOut1) (LanesK.loopM7 2496 2752 3008 wIn1 wOut1) (LanesK.loopBody 2496 2752 3008 wIn1 wOut1),
  .prod false 2752 3008 2752,
  .loop (renO 126 44 wo2) (LanesK.loopM6 2752 3008 384 wIn2 wOut2) (LanesK.loopM7 2752 3008 384 wIn2 wOut2) (LanesK.loopBody 2752 3008 384 wIn2 wOut2),
  .prod false 3008 384 3008,
  .loop (renO 150 44 wo3) (LanesK.loopM6 3008 3776 384 wIn3 wOut3) (LanesK.loopM7 3008 3776 384 wIn3 wOut3) (LanesK.loopBody 3008 3776 384 wIn3 wOut3),
  .prod false 3776 384 3776,
  .loop (renO 126 44 wo4) (LanesK.loopM6 3776 3008 384 wIn4 wOut4) (LanesK.loopM7 3776 3008 384 wIn4 wOut4) (LanesK.loopBody 3776 3008 384 wIn4 wOut4),
  .prod false 3008 384 3008,
  .loop (renO 150 44 wo5) (LanesK.loopM6 3008 3776 384 wIn5 wOut5) (LanesK.loopM7 3008 3776 384 wIn5 wOut5) (LanesK.loopBody 3008 3776 384 wIn5 wOut5),
  .prod false 3776 384 0,
  .gen wo6 wIn6 wOut6,
  .prod false 0 0 0]

def wIds0 : List Nat := [15, 16, 17, 18, 19, 20, 21]

def wL1 : List BlkL := [.gen wo7 wIn7 wOut7,
  .prod false 0 0 0,
  .gen wo8 wIn8 wOut8,
  .prod false 0 0 0,
  .gen wo9 wIn9 wOut9,
  .prod false 0 0 0,
  .gen wo10 wIn10 wOut10,
  .prod false 0 0 2496,
  .loop (renO 118 44 wo11) (LanesK.loopM6 2496 2752 384 wIn11 wOut11) (LanesK.loopM7 2496 2752 384 wIn11 wOut11) (LanesK.loopBody 2496 2752 384 wIn11 wOut11),
  .prod false 2752 384 0,
  .gen wo12 wIn12 wOut12,
  .prod false 0 0 2240,
  .loop (renO 0 8 wo13) (LanesK.loopM6 2240 0 0 wIn13 wOut13) (LanesK.loopM7 2240 0 0 wIn13 wOut13) (LanesK.loopBody 2240 0 0 wIn13 wOut13)]

def wIds1 : List Nat := [22, 23, 24, 25, 26, 27]

def wK0 : List EntS := [⟨150, 0, 9, 0⟩, ⟨150, 1, 8, 0⟩, ⟨150, 2, 9, 0⟩, ⟨150, 3, 3, 0⟩, ⟨68, 3, 3, 0⟩, ⟨84, 3, 2, 0⟩, ⟨92, 3, 1, 0⟩, ⟨60, 0, 1, 0⟩, ⟨60, 1, 2, 0⟩, ⟨60, 2, 1, 0⟩, ⟨60, 3, 1, 0⟩, ⟨52, 0, 8, -7⟩, ⟨52, 1, 8, -7⟩, ⟨52, 2, 8, -7⟩, ⟨52, 3, 8, -7⟩]

def wK1 : List EntS := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩, ⟨126, 0, 1, 0⟩, ⟨126, 1, 1, 0⟩, ⟨126, 2, 1, 0⟩, ⟨126, 3, 1, 0⟩, ⟨118, 0, 1, 0⟩, ⟨118, 1, 1, 0⟩, ⟨118, 2, 1, 0⟩, ⟨118, 3, 1, 0⟩, ⟨110, 0, 1, 0⟩, ⟨110, 1, 1, 0⟩, ⟨110, 2, 1, 0⟩, ⟨110, 3, 1, 0⟩, ⟨68, 3, 3, 0⟩, ⟨84, 3, 2, 0⟩, ⟨92, 3, 1, 0⟩, ⟨60, 0, 1, 0⟩, ⟨60, 1, 2, 0⟩, ⟨60, 2, 1, 0⟩, ⟨60, 3, 1, 0⟩, ⟨52, 0, 8, -7⟩, ⟨52, 1, 8, -7⟩, ⟨52, 2, 8, -7⟩, ⟨52, 3, 8, -7⟩]

def wS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨5, 1, false⟩], [⟨10, 1, false⟩], [⟨15, 1, false⟩], [⟨19, 1, false⟩], [⟨23, 1, false⟩], [⟨27, 1, false⟩], [⟨28, 1, false⟩], [⟨33, 1, false⟩], [⟨38, 1, false⟩], [⟨43, 1, false⟩], [⟨44, 1, false⟩], [⟨49, 1, false⟩], [⟨54, 1, false⟩], [⟨59, 1, false⟩]]

def wS1 : List (List Tm) := [[⟨84, 1, false⟩], [⟨85, 1, false⟩], [⟨86, 1, false⟩], [⟨87, 1, false⟩], [⟨80, 1, false⟩], [⟨81, 1, false⟩], [⟨82, 1, false⟩], [⟨83, 1, false⟩], [⟨76, 1, false⟩], [⟨77, 1, false⟩], [⟨78, 1, false⟩], [⟨79, 1, false⟩], [⟨64, 1, false⟩], [⟨65, 1, false⟩], [⟨66, 1, false⟩], [⟨67, 1, false⟩], [⟨19, 1, false⟩], [⟨23, 1, false⟩], [⟨27, 1, false⟩], [⟨28, 1, false⟩], [⟨33, 1, false⟩], [⟨38, 1, false⟩], [⟨43, 1, false⟩], [⟨44, 1, false⟩], [⟨49, 1, false⟩], [⟨54, 1, false⟩], [⟨59, 1, false⟩]]

def wS2 : List (List Tm) := [[⟨104, 1, false⟩, ⟨106, 1, true⟩, ⟨105, 2, true⟩, ⟨44, 1, false⟩], [⟨108, 2, true⟩, ⟨109, 2, true⟩, ⟨49, 1, false⟩], [⟨97, 1, false⟩, ⟨98, 1, true⟩, ⟨54, 1, false⟩], [⟨110, 3, false⟩], [⟨19, 1, false⟩], [⟨23, 1, false⟩], [⟨27, 1, false⟩], [⟨28, 1, false⟩], [⟨111, 2, false⟩], [⟨38, 1, false⟩], [⟨43, 1, false⟩], [⟨44, 1, false⟩], [⟨49, 1, false⟩], [⟨54, 1, false⟩], [⟨59, 1, false⟩]]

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
  | 7, _ => I.U0
  | 8, _ => I.C
  | 9, _ => I.U2
  | 10, _ => I.U3
  | 15, 0 => wP_g0 I
  | 15, 1 => wP_A0 I
  | 15, 2 => wP_q0 I
  | 15, 3 => wP_Z0 I
  | 16, 0 => wP_b0 I
  | 16, 1 => wP_LA0 I
  | 16, 2 => wP_h0 I
  | 16, 3 => wP_dd I
  | 17, 0 => wP_DD0 I
  | 17, 1 => wP_LN0 I
  | 17, 2 => wP_g1 I
  | 17, 3 => wP_Z1 I
  | 18, 0 => wP_b1 I
  | 18, 1 => wP_A1 I
  | 18, 2 => wP_G1 I
  | 18, 3 => wP_Z2 I
  | 19, 0 => wP_M1 I
  | 19, 1 => wP_Q1 I
  | 19, 2 => wP_u1 I
  | 19, 3 => wP_ddd I
  | 20, 0 => wP_g2 I
  | 20, 1 => wP_A2 I
  | 20, 2 => wP_q2 I
  | 20, 3 => wP_Z3 I
  | 21, 0 => wP_b2 I
  | 21, 1 => wP_LA2 I
  | 21, 2 => wP_h2 I
  | 22, 0 => wP_DD2 I
  | 22, 1 => wP_LN2 I
  | 22, 2 => wP_g3 I
  | 22, 3 => wP_Z4 I
  | 23, 0 => wP_b3 I
  | 23, 1 => wP_A3 I
  | 23, 2 => wP_G3 I
  | 23, 3 => wP_ZZ I
  | 24, 0 => wP_M3 I
  | 24, 1 => wP_U I
  | 24, 2 => wP_U1 I
  | 24, 3 => wP_yz I
  | 25, 0 => wP_I I
  | 25, 1 => wP_S2 I
  | 25, 2 => wP_S1 I
  | 25, 3 => wP_ddZZ I
  | 26, 0 => wP_RR I
  | 26, 1 => wP_V4 I
  | 26, 2 => wP_J I
  | 26, 3 => wP_Zq4 I
  | 27, 0 => wP_rE I
  | 27, 1 => wP_SJ I
  | 27, 2 => wP_Lf I
  | 27, 3 => wP_Cp I
  | _, _ => 0

/-- The values of the atoms, by number: atom `4a + p` is `a`\'s in lane `p`. -/
def wEnv (I : WinIn m) (a : Nat) : Fin m := wVal I (a / 4) (a % 4)

def wO0 : List (Nat × List Tm × List Tm) := [(60, [⟨5, 1, false⟩], [⟨5, 1, false⟩]), (61, [⟨15, 1, false⟩], [⟨15, 1, false⟩]), (62, [⟨15, 1, false⟩], [⟨0, 1, false⟩]), (63, [⟨10, 1, false⟩], [⟨33, 1, false⟩]), (64, [⟨60, 1, false⟩], [⟨0, 1, false⟩]), (65, [⟨15, 1, false⟩], [⟨61, 1, false⟩]), (66, [⟨60, 1, false⟩], [⟨60, 1, false⟩, ⟨62, 6, true⟩, ⟨54, 1, false⟩]), (67, [⟨27, 1, false⟩], [⟨27, 1, false⟩]), (68, [⟨61, 1, false⟩, ⟨64, 3, true⟩, ⟨44, 1, false⟩], [⟨61, 1, false⟩, ⟨64, 3, true⟩, ⟨44, 1, false⟩]), (69, [⟨15, 1, false⟩], [⟨66, 1, false⟩, ⟨65, 2, false⟩]), (70, [⟨66, 1, false⟩, ⟨65, 2, false⟩], [⟨66, 1, false⟩, ⟨65, 2, false⟩]), (71, [⟨63, 1, false⟩], [⟨5, 1, false⟩]), (72, [⟨70, 1, false⟩], [⟨61, 1, false⟩, ⟨64, 2, true⟩, ⟨44, 1, false⟩]), (73, [⟨68, 1, false⟩, ⟨69, 1, false⟩], [⟨68, 1, false⟩, ⟨69, 1, false⟩]), (74, [⟨70, 1, false⟩], [⟨70, 1, false⟩]), (75, [⟨71, 1, false⟩], [⟨66, 1, false⟩, ⟨65, 2, false⟩]), (76, [⟨68, 1, false⟩, ⟨69, 1, false⟩], [⟨73, 1, false⟩, ⟨72, 3, true⟩, ⟨44, 1, false⟩]), (77, [⟨73, 1, false⟩, ⟨72, 3, true⟩, ⟨49, 1, false⟩], [⟨73, 1, false⟩, ⟨72, 1, true⟩, ⟨49, 1, false⟩]), (78, [⟨68, 1, false⟩, ⟨69, 1, false⟩], [⟨74, 1, false⟩]), (79, [⟨27, 1, false⟩], [⟨67, 1, false⟩]), (80, [⟨74, 1, false⟩, ⟨76, 2, false⟩], [⟨74, 1, false⟩, ⟨76, 2, false⟩]), (81, [⟨78, 1, false⟩, ⟨77, 3, false⟩], [⟨78, 1, false⟩, ⟨77, 3, false⟩]), (82, [⟨78, 1, false⟩, ⟨77, 3, false⟩], [⟨73, 1, false⟩, ⟨72, 2, true⟩, ⟨54, 1, false⟩]), (83, [⟨75, 1, false⟩], [⟨74, 1, false⟩, ⟨76, 2, false⟩]), (84, [⟨80, 1, false⟩], [⟨73, 1, false⟩, ⟨72, 2, true⟩, ⟨44, 1, false⟩]), (85, [⟨78, 1, false⟩, ⟨77, 3, false⟩], [⟨81, 1, false⟩]), (86, [⟨80, 1, false⟩], [⟨80, 1, false⟩, ⟨82, 6, true⟩, ⟨54, 1, false⟩]), (87, [], [])]

def wO1 : List (Nat × List Tm × List Tm) := [(88, [⟨81, 1, false⟩, ⟨84, 3, true⟩, ⟨44, 1, false⟩], [⟨81, 1, false⟩, ⟨84, 3, true⟩, ⟨44, 1, false⟩]), (89, [⟨78, 1, false⟩, ⟨77, 3, false⟩], [⟨86, 1, false⟩, ⟨85, 2, false⟩]), (90, [⟨86, 1, false⟩, ⟨85, 2, false⟩], [⟨86, 1, false⟩, ⟨85, 2, false⟩]), (91, [⟨83, 1, false⟩], [⟨86, 1, false⟩, ⟨85, 2, false⟩]), (92, [⟨90, 1, false⟩], [⟨81, 1, false⟩, ⟨84, 2, true⟩, ⟨44, 1, false⟩]), (93, [⟨88, 1, false⟩, ⟨89, 1, false⟩], [⟨88, 1, false⟩, ⟨89, 1, false⟩]), (94, [⟨90, 1, false⟩], [⟨90, 1, false⟩]), (95, [⟨91, 1, false⟩], [⟨91, 1, false⟩]), (96, [⟨88, 1, false⟩, ⟨89, 1, false⟩], [⟨93, 1, false⟩, ⟨92, 3, true⟩, ⟨44, 1, false⟩]), (97, [⟨19, 1, false⟩], [⟨95, 1, false⟩]), (98, [⟨93, 1, false⟩, ⟨92, 2, true⟩, ⟨54, 1, false⟩], [⟨67, 1, false⟩]), (99, [⟨23, 1, false⟩], [⟨91, 1, false⟩]), (100, [⟨97, 1, false⟩, ⟨98, 1, true⟩, ⟨44, 1, false⟩], [⟨97, 1, false⟩, ⟨98, 1, true⟩, ⟨44, 1, false⟩]), (101, [⟨99, 1, false⟩], [⟨95, 1, false⟩]), (102, [⟨94, 1, false⟩, ⟨96, 2, false⟩], [⟨79, 1, false⟩]), (103, [⟨67, 1, false⟩], [⟨95, 1, false⟩]), (104, [⟨101, 1, false⟩, ⟨102, 1, true⟩, ⟨44, 1, false⟩], [⟨101, 1, false⟩, ⟨102, 1, true⟩, ⟨44, 1, false⟩]), (105, [⟨98, 1, false⟩], [⟨100, 4, false⟩]), (106, [⟨97, 1, false⟩, ⟨98, 1, true⟩, ⟨54, 1, false⟩], [⟨100, 4, false⟩]), (107, [⟨100, 4, false⟩], [⟨103, 1, false⟩]), (108, [⟨101, 1, false⟩, ⟨102, 1, true⟩, ⟨44, 1, false⟩], [⟨104, 1, false⟩, ⟨106, 1, true⟩, ⟨105, 3, true⟩, ⟨44, 1, false⟩]), (109, [⟨102, 1, false⟩], [⟨106, 1, false⟩]), (110, [⟨104, 1, false⟩, ⟨106, 1, true⟩, ⟨105, 2, true⟩, ⟨107, 1, true⟩, ⟨54, 1, false⟩], [⟨104, 1, false⟩, ⟨106, 1, true⟩, ⟨105, 2, true⟩, ⟨107, 1, false⟩, ⟨54, 1, false⟩]), (111, [⟨27, 1, false⟩], [⟨91, 1, false⟩])]

theorem wob_g0 (I : WinIn m) : wEnv I 60 = evF (wEnv I) [⟨5, 1, false⟩] * evF (wEnv I) [⟨5, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_g0, Bool.cond_false, fin1]
  grind

theorem wob_A0 (I : WinIn m) : wEnv I 61 = evF (wEnv I) [⟨15, 1, false⟩] * evF (wEnv I) [⟨15, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_A0, Bool.cond_false, fin1]
  grind

theorem wob_q0 (I : WinIn m) : wEnv I 62 = evF (wEnv I) [⟨15, 1, false⟩] * evF (wEnv I) [⟨0, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_q0, Bool.cond_false, fin1]
  grind

theorem wob_Z0 (I : WinIn m) : wEnv I 63 = evF (wEnv I) [⟨10, 1, false⟩] * evF (wEnv I) [⟨33, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z0, Bool.cond_false, fin1]
  grind

theorem wob_b0 (I : WinIn m) : wEnv I 64 = evF (wEnv I) [⟨60, 1, false⟩] * evF (wEnv I) [⟨0, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_b0, Bool.cond_false, fin1]
  grind

theorem wob_LA0 (I : WinIn m) : wEnv I 65 = evF (wEnv I) [⟨15, 1, false⟩] * evF (wEnv I) [⟨61, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_LA0, Bool.cond_false, fin1]
  grind

theorem wob_h0 (I : WinIn m) : wEnv I 66 = evF (wEnv I) [⟨60, 1, false⟩] * evF (wEnv I) [⟨60, 1, false⟩, ⟨62, 6, true⟩, ⟨54, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_h0, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_dd (I : WinIn m) : wEnv I 67 = evF (wEnv I) [⟨27, 1, false⟩] * evF (wEnv I) [⟨27, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_dd, Bool.cond_false, fin1]
  grind

theorem wob_DD0 (I : WinIn m) : wEnv I 68 = evF (wEnv I) [⟨61, 1, false⟩, ⟨64, 3, true⟩, ⟨44, 1, false⟩] * evF (wEnv I) [⟨61, 1, false⟩, ⟨64, 3, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_DD0, wL_D0, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_LN0 (I : WinIn m) : wEnv I 69 = evF (wEnv I) [⟨15, 1, false⟩] * evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_LN0, wL_N1, Bool.cond_false, fin1]
  grind

theorem wob_g1 (I : WinIn m) : wEnv I 70 = evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 2, false⟩] * evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_g1, wL_N1, Bool.cond_false, fin1]
  grind

theorem wob_Z1 (I : WinIn m) : wEnv I 71 = evF (wEnv I) [⟨63, 1, false⟩] * evF (wEnv I) [⟨5, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z1, Bool.cond_false, fin1]
  grind

theorem wob_b1 (I : WinIn m) : wEnv I 72 = evF (wEnv I) [⟨70, 1, false⟩] * evF (wEnv I) [⟨61, 1, false⟩, ⟨64, 2, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_b1, wL_X1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_A1 (I : WinIn m) : wEnv I 73 = evF (wEnv I) [⟨68, 1, false⟩, ⟨69, 1, false⟩] * evF (wEnv I) [⟨68, 1, false⟩, ⟨69, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_A1, wL_L1, Bool.cond_false, fin1]
  grind

theorem wob_G1 (I : WinIn m) : wEnv I 74 = evF (wEnv I) [⟨70, 1, false⟩] * evF (wEnv I) [⟨70, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_G1, Bool.cond_false, fin1]
  grind

theorem wob_Z2 (I : WinIn m) : wEnv I 75 = evF (wEnv I) [⟨71, 1, false⟩] * evF (wEnv I) [⟨66, 1, false⟩, ⟨65, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z2, wL_N1, Bool.cond_false, fin1]
  grind

theorem wob_M1 (I : WinIn m) : wEnv I 76 = evF (wEnv I) [⟨68, 1, false⟩, ⟨69, 1, false⟩] * evF (wEnv I) [⟨73, 1, false⟩, ⟨72, 3, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_M1, wL_D1, wL_L1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_Q1 (I : WinIn m) : wEnv I 77 = evF (wEnv I) [⟨73, 1, false⟩, ⟨72, 3, true⟩, ⟨49, 1, false⟩] * evF (wEnv I) [⟨73, 1, false⟩, ⟨72, 1, true⟩, ⟨49, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Q1, wL_D1, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_u1 (I : WinIn m) : wEnv I 78 = evF (wEnv I) [⟨68, 1, false⟩, ⟨69, 1, false⟩] * evF (wEnv I) [⟨74, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_u1, wL_L1, Bool.cond_false, fin1]
  grind

theorem wob_ddd (I : WinIn m) : wEnv I 79 = evF (wEnv I) [⟨27, 1, false⟩] * evF (wEnv I) [⟨67, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_ddd, Bool.cond_false, fin1]
  grind

theorem wob_g2 (I : WinIn m) : wEnv I 80 = evF (wEnv I) [⟨74, 1, false⟩, ⟨76, 2, false⟩] * evF (wEnv I) [⟨74, 1, false⟩, ⟨76, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_g2, wL_N2, Bool.cond_false, fin1]
  grind

theorem wob_A2 (I : WinIn m) : wEnv I 81 = evF (wEnv I) [⟨78, 1, false⟩, ⟨77, 3, false⟩] * evF (wEnv I) [⟨78, 1, false⟩, ⟨77, 3, false⟩] := by
  simp only [wEnv, wVal, evF, wP_A2, wL_L2, Bool.cond_false, fin1]
  grind

theorem wob_q2 (I : WinIn m) : wEnv I 82 = evF (wEnv I) [⟨78, 1, false⟩, ⟨77, 3, false⟩] * evF (wEnv I) [⟨73, 1, false⟩, ⟨72, 2, true⟩, ⟨54, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_q2, wL_X2, wL_L2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_Z3 (I : WinIn m) : wEnv I 83 = evF (wEnv I) [⟨75, 1, false⟩] * evF (wEnv I) [⟨74, 1, false⟩, ⟨76, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z3, wL_N2, Bool.cond_false, fin1]
  grind

theorem wob_b2 (I : WinIn m) : wEnv I 84 = evF (wEnv I) [⟨80, 1, false⟩] * evF (wEnv I) [⟨73, 1, false⟩, ⟨72, 2, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_b2, wL_X2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_LA2 (I : WinIn m) : wEnv I 85 = evF (wEnv I) [⟨78, 1, false⟩, ⟨77, 3, false⟩] * evF (wEnv I) [⟨81, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_LA2, wL_L2, Bool.cond_false, fin1]
  grind

theorem wob_h2 (I : WinIn m) : wEnv I 86 = evF (wEnv I) [⟨80, 1, false⟩] * evF (wEnv I) [⟨80, 1, false⟩, ⟨82, 6, true⟩, ⟨54, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_h2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_dummy6_3 (I : WinIn m) : wEnv I 87 = evF (wEnv I) [] * evF (wEnv I) [] := by
  simp only [wEnv, wVal, evF]
  grind

theorem wob_DD2 (I : WinIn m) : wEnv I 88 = evF (wEnv I) [⟨81, 1, false⟩, ⟨84, 3, true⟩, ⟨44, 1, false⟩] * evF (wEnv I) [⟨81, 1, false⟩, ⟨84, 3, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_DD2, wL_D2, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_LN2 (I : WinIn m) : wEnv I 89 = evF (wEnv I) [⟨78, 1, false⟩, ⟨77, 3, false⟩] * evF (wEnv I) [⟨86, 1, false⟩, ⟨85, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_LN2, wL_N3, wL_L2, Bool.cond_false, fin1]
  grind

theorem wob_g3 (I : WinIn m) : wEnv I 90 = evF (wEnv I) [⟨86, 1, false⟩, ⟨85, 2, false⟩] * evF (wEnv I) [⟨86, 1, false⟩, ⟨85, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_g3, wL_N3, Bool.cond_false, fin1]
  grind

theorem wob_Z4 (I : WinIn m) : wEnv I 91 = evF (wEnv I) [⟨83, 1, false⟩] * evF (wEnv I) [⟨86, 1, false⟩, ⟨85, 2, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Z4, wL_N3, Bool.cond_false, fin1]
  grind

theorem wob_b3 (I : WinIn m) : wEnv I 92 = evF (wEnv I) [⟨90, 1, false⟩] * evF (wEnv I) [⟨81, 1, false⟩, ⟨84, 2, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_b3, wL_X3, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_A3 (I : WinIn m) : wEnv I 93 = evF (wEnv I) [⟨88, 1, false⟩, ⟨89, 1, false⟩] * evF (wEnv I) [⟨88, 1, false⟩, ⟨89, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_A3, wL_L3, Bool.cond_false, fin1]
  grind

theorem wob_G3 (I : WinIn m) : wEnv I 94 = evF (wEnv I) [⟨90, 1, false⟩] * evF (wEnv I) [⟨90, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_G3, Bool.cond_false, fin1]
  grind

theorem wob_ZZ (I : WinIn m) : wEnv I 95 = evF (wEnv I) [⟨91, 1, false⟩] * evF (wEnv I) [⟨91, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_ZZ, Bool.cond_false, fin1]
  grind

theorem wob_M3 (I : WinIn m) : wEnv I 96 = evF (wEnv I) [⟨88, 1, false⟩, ⟨89, 1, false⟩] * evF (wEnv I) [⟨93, 1, false⟩, ⟨92, 3, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_M3, wL_D3, wL_L3, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_U (I : WinIn m) : wEnv I 97 = evF (wEnv I) [⟨19, 1, false⟩] * evF (wEnv I) [⟨95, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_U, Bool.cond_false, fin1]
  grind

theorem wob_U1 (I : WinIn m) : wEnv I 98 = evF (wEnv I) [⟨93, 1, false⟩, ⟨92, 2, true⟩, ⟨54, 1, false⟩] * evF (wEnv I) [⟨67, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_U1, wL_X4, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_yz (I : WinIn m) : wEnv I 99 = evF (wEnv I) [⟨23, 1, false⟩] * evF (wEnv I) [⟨91, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_yz, Bool.cond_false, fin1]
  grind

theorem wob_I (I : WinIn m) : wEnv I 100 = evF (wEnv I) [⟨97, 1, false⟩, ⟨98, 1, true⟩, ⟨44, 1, false⟩] * evF (wEnv I) [⟨97, 1, false⟩, ⟨98, 1, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_I, wL_Hd, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_S2 (I : WinIn m) : wEnv I 101 = evF (wEnv I) [⟨99, 1, false⟩] * evF (wEnv I) [⟨95, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_S2, Bool.cond_false, fin1]
  grind

theorem wob_S1 (I : WinIn m) : wEnv I 102 = evF (wEnv I) [⟨94, 1, false⟩, ⟨96, 2, false⟩] * evF (wEnv I) [⟨79, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_S1, wL_N4, Bool.cond_false, fin1]
  grind

theorem wob_ddZZ (I : WinIn m) : wEnv I 103 = evF (wEnv I) [⟨67, 1, false⟩] * evF (wEnv I) [⟨95, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_ddZZ, Bool.cond_false, fin1]
  grind

theorem wob_RR (I : WinIn m) : wEnv I 104 = evF (wEnv I) [⟨101, 1, false⟩, ⟨102, 1, true⟩, ⟨44, 1, false⟩] * evF (wEnv I) [⟨101, 1, false⟩, ⟨102, 1, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_RR, wL_r, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_V4 (I : WinIn m) : wEnv I 105 = evF (wEnv I) [⟨98, 1, false⟩] * evF (wEnv I) [⟨100, 4, false⟩] := by
  simp only [wEnv, wVal, evF, wP_V4, Bool.cond_false, fin1]
  grind

theorem wob_J (I : WinIn m) : wEnv I 106 = evF (wEnv I) [⟨97, 1, false⟩, ⟨98, 1, true⟩, ⟨54, 1, false⟩] * evF (wEnv I) [⟨100, 4, false⟩] := by
  simp only [wEnv, wVal, evF, wP_J, wL_Hd, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_Zq4 (I : WinIn m) : wEnv I 107 = evF (wEnv I) [⟨100, 4, false⟩] * evF (wEnv I) [⟨103, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Zq4, Bool.cond_false, fin1]
  grind

theorem wob_rE (I : WinIn m) : wEnv I 108 = evF (wEnv I) [⟨101, 1, false⟩, ⟨102, 1, true⟩, ⟨44, 1, false⟩] * evF (wEnv I) [⟨104, 1, false⟩, ⟨106, 1, true⟩, ⟨105, 3, true⟩, ⟨44, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_rE, wL_E, wL_r, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_SJ (I : WinIn m) : wEnv I 109 = evF (wEnv I) [⟨102, 1, false⟩] * evF (wEnv I) [⟨106, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_SJ, Bool.cond_false, fin1]
  grind

theorem wob_Lf (I : WinIn m) : wEnv I 110 = evF (wEnv I) [⟨104, 1, false⟩, ⟨106, 1, true⟩, ⟨105, 2, true⟩, ⟨107, 1, true⟩, ⟨54, 1, false⟩] * evF (wEnv I) [⟨104, 1, false⟩, ⟨106, 1, true⟩, ⟨105, 2, true⟩, ⟨107, 1, false⟩, ⟨54, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Lf, wL_Xo, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem wob_Cp (I : WinIn m) : wEnv I 111 = evF (wEnv I) [⟨27, 1, false⟩] * evF (wEnv I) [⟨91, 1, false⟩] := by
  simp only [wEnv, wVal, evF, wP_Cp, Bool.cond_false, fin1]
  grind

theorem win_ok0 (I : WinIn m) : ∀ q ∈ wO0, wEnv I q.1 = evF (wEnv I) q.2.1 * evF (wEnv I) q.2.2 := by
  intro q hq
  simp only [wO0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [wob_g0 I, wob_A0 I, wob_q0 I, wob_Z0 I, wob_b0 I, wob_LA0 I, wob_h0 I, wob_dd I, wob_DD0 I, wob_LN0 I, wob_g1 I, wob_Z1 I, wob_b1 I, wob_A1 I, wob_G1 I, wob_Z2 I, wob_M1 I, wob_Q1 I, wob_u1 I, wob_ddd I, wob_g2 I, wob_A2 I, wob_q2 I, wob_Z3 I, wob_b2 I, wob_LA2 I, wob_h2 I, wob_dummy6_3 I]

theorem win_ok1 (I : WinIn m) : ∀ q ∈ wO1, wEnv I q.1 = evF (wEnv I) q.2.1 * evF (wEnv I) q.2.2 := by
  intro q hq
  simp only [wO1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [wob_DD2 I, wob_LN2 I, wob_g3 I, wob_Z4 I, wob_b3 I, wob_A3 I, wob_G3 I, wob_ZZ I, wob_M3 I, wob_U I, wob_U1 I, wob_yz I, wob_I I, wob_S2 I, wob_S1 I, wob_ddZZ I, wob_RR I, wob_V4 I, wob_J I, wob_Zq4 I, wob_rE I, wob_SJ I, wob_Lf I, wob_Cp I]

end

theorem win_run0 : RunL parW 8 7 14 0 16 zN wK0 wL0 wK1 := by decide +kernel

theorem win_run1 : RunL parW 8 7 14 0 16 zN wK1 wL1 wK0 := by decide +kernel

theorem win_num0 : numbered (wL0.map BlkL.blk) wIds0 = true := by decide +kernel

theorem win_sym0 : symRun wS0 (wL0.map BlkL.blk) wIds0 = wS1 := by decide +kernel

theorem win_num1 : numbered (wL1.map BlkL.blk) wIds1 = true := by decide +kernel

theorem win_sym1 : symRun wS1 (wL1.map BlkL.blk) wIds1 = wS2 := by decide +kernel

theorem win_obl0 : oblig wS0 (wL0.map BlkL.blk) wIds0 = wO0 := by decide +kernel

theorem win_obl1 : oblig wS1 (wL1.map BlkL.blk) wIds1 = wO1 := by decide +kernel

end VG.Proof.Fe48.X86_64.P384Chain
