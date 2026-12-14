module

public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.TCB.X86.Isa
meta import VerifiedGarbage.Spec.MlKem.Contract
meta import VerifiedGarbage.TCB.X86.Isa
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit

/-!
# Literals of code whose calls' names have numbers in them

`materialize_code` (`Proof/Framework/Lit.lean`) of code whose names are interpolated
(`s!"…{n}"`), which the kernel evaluates: where the call is made, by a function that returns
the name (the code's own or a specification's), and in a function with a literal of its own
that the code calls.
-/

@[expose] public section

namespace VG.Test.LitNames

open VG VG.X86

def body (n : Nat) : Prog isa := .block (List.replicate n (.mov .eax (.imm 0)))

/-- The name is interpolated where the call is made. -/
def inline (n : Nat) : Prog isa := .call s!"f_{n}" (body n)

/-- The name is returned by a function. -/
def name (n : Nat) : String := s!"g_{n}_{n + 100}"
def helper (n : Nat) : Prog isa := .call (name n) (body n)

/-- The name is returned by a function of a specification. -/
def ofSpec : Prog isa := .call (Spec.MlKem.mlKem768.fn "f") (body 1)

def pair (f : Nat → Prog isa) : Prog isa := .seq (f 0) (f 12)
def inlinePair : Prog isa := pair inline
def helperPair : Prog isa := pair helper

/-- The code of `inlinePair` and `helperPair`, not by those names: the literal refers to theirs. -/
def callInline : Prog isa := .call "c" (pair inline)
def callHelper : Prog isa := .call "c" (pair helper)

materialize_code ofSpec
materialize_code inlinePair
materialize_code helperPair
materialize_code callInline
materialize_code callHelper

example : ofSpec.lit = .call "vg_mlkem768_f" (body 1) := rfl
example : callInline = .call "c" inlinePair.lit := callInline.lit_eq
example : callHelper = .call "c" helperPair.lit := callHelper.lit_eq
example : helperPair.lit = .seq (.call "g_0_100" (body 0)) (.call "g_12_112" (body 12)) := rfl

end VG.Test.LitNames
