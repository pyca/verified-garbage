module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Plane

/-!
# P-384 on x86-64 with AVX512_IFMA: the odd tables

From the plane states of `P_j`, `4P_j` and `e` of `2P_j`'s state (`P384Plane.lean`'s parts), for the four parts at
once (lanes are parts): `P_j, 3P_j, …, 15P_j` as `(x z², y z³)` at one scale `z` for all four parts (crypto-notes'
`odd384`), in 77 rounds of four products (`mulNI`, `sqrNI`): the last twelve multiply the entries that sums gave by 1, so
that every entry's limbs are below `U`, and one gives the scale `z` itself. The blocks between the products are written by
`Lanes.genLin` from the specifications below, which a generator wrote; what they compute is checked
(`Proof/Fe48/X86_64/P384Odd.lean`).

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Odd

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64.P384Plane

/-- Four squares, as a call. -/
def sqrP : Prog isa := .call "vg_p384_sqrni_ifma" (.block sqrNI)

/-- Prototype: a product (`sq`: a square) with its operands in the slots at `a` and `b` or in registers (`0`), and
its result into the slot at `o` or left in registers (`0`); the slots' addresses in `r8` and `r9`. -/
def prodX (sq : Bool) (a b o : Nat) : Prog isa :=
  let ld := a != 0
  let st := o != 0
  let nm := (if sq then "vg_p384_sqr" else "vg_p384_mul") ++ (if ld then "m" else "r") ++ (if st then "m" else "r") ++ "_ifma"
  let core : Prog isa := if sq then sqrP else mulP
  let body : Prog isa := .seq (.block (if ld then LanesK.ldA ++ (if sq then [] else LanesK.ldB) else []))
    (.seq core (.block (if st then LanesK.stR else [])))
  let leas : List Instr := (if ld then [.lea .r8 (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi a)] else []) ++
    (if ld && !sq then [.lea .r9 (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi b)] else []) ++
    (if st then [.lea .rdx (VG.Impl.Rsa.X86_64.CrtIfma.at_ .rdi o)] else [])
  if !ld && !st then core else .seq (.block leas) (.call nm body)

def oIn0 : List Nat := [0, 52, 160, 102, 168, 176, 184, 192, 200, 208, 216, 150, 142]
def oOut0 : List Lanes.OutV := [⟨0, [[⟨2, 3, 1, false⟩, ⟨2, 0, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨1, 0, 1, false⟩], [⟨5, 3, 1, false⟩, ⟨5, 0, 1, true⟩, ⟨5, 2, 1, true⟩, ⟨1, 1, 1, false⟩], [⟨7, 3, 1, false⟩, ⟨7, 0, 1, true⟩, ⟨7, 2, 1, true⟩, ⟨1, 2, 1, false⟩], [⟨9, 3, 1, false⟩, ⟨9, 0, 1, true⟩, ⟨9, 2, 1, true⟩, ⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩]

def oIn1 : List Nat := [0, 52, 160, 168, 176, 184, 192, 200, 208, 216, 150, 142]
def oOut1 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨3, 1, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨9, 1, 1, false⟩]]⟩,
  ⟨60, [[⟨3, 0, 1, false⟩], [⟨5, 0, 1, false⟩], [⟨7, 0, 1, false⟩], [⟨9, 0, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 2, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨9, 2, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 3, 1, false⟩], [⟨5, 3, 1, false⟩], [⟨7, 3, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨3, 1, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨9, 1, 1, false⟩]]⟩,
  ⟨52, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩]

def oIn2 : List Nat := [0, 60, 68, 84, 92, 52, 160, 176, 192, 208, 150, 142]
def oOut2 : List Lanes.OutV := [⟨0, [[⟨6, 3, 1, false⟩, ⟨6, 0, 1, true⟩, ⟨5, 0, 1, false⟩], [⟨7, 3, 1, false⟩, ⟨7, 0, 1, true⟩, ⟨5, 1, 1, false⟩], [⟨8, 3, 1, false⟩, ⟨8, 0, 1, true⟩, ⟨5, 2, 1, false⟩], [⟨9, 3, 1, false⟩, ⟨9, 0, 1, true⟩, ⟨5, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨6, 1, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨9, 1, 1, false⟩]]⟩,
  ⟨60, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩]

def oIn3 : List Nat := [0, 102, 110, 60, 68, 84, 92, 52, 160, 176, 192, 208, 150, 142]
def oOut3 : List Lanes.OutV := [⟨0, [[⟨8, 2, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨11, 2, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩]

def oIn4 : List Nat := [0, 118, 102, 110, 60, 68, 84, 92, 52, 160, 176, 192, 208, 150, 142]
def oOut4 : List Lanes.OutV := [⟨0, [[⟨9, 0, 1, false⟩], [⟨10, 0, 1, false⟩], [⟨11, 0, 1, false⟩], [⟨12, 0, 1, false⟩]]⟩,
  ⟨8, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩]

def oIn5 : List Nat := [0, 102, 118, 110, 60, 68, 84, 92, 52, 150, 142]
def oOut5 : List Lanes.OutV := [⟨0, [[⟨1, 0, 4, false⟩], [⟨1, 1, 4, false⟩], [⟨1, 2, 4, false⟩], [⟨1, 3, 4, false⟩]]⟩,
  ⟨8, [[⟨2, 0, 1, false⟩, ⟨0, 0, 1, false⟩], [⟨2, 1, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨2, 2, 1, false⟩, ⟨0, 2, 1, false⟩], [⟨2, 3, 1, false⟩, ⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩]

def oIn6 : List Nat := [0, 126, 102, 118, 110, 60, 68, 84, 92, 52, 150, 142]
def oOut6 : List Lanes.OutV := [⟨0, [[⟨2, 0, 4, false⟩], [⟨2, 1, 4, false⟩], [⟨2, 2, 4, false⟩], [⟨2, 3, 4, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩]

def oIn7 : List Nat := [0, 160, 126, 102, 118, 110, 60, 68, 84, 92, 52, 150, 142]
def oOut7 : List Lanes.OutV := [⟨0, [[⟨4, 0, 1, false⟩, ⟨2, 0, 1, false⟩, ⟨3, 0, 1, false⟩], [⟨4, 1, 1, false⟩, ⟨2, 1, 1, false⟩, ⟨3, 1, 1, false⟩], [⟨4, 2, 1, false⟩, ⟨2, 2, 1, false⟩, ⟨3, 2, 1, false⟩], [⟨4, 3, 1, false⟩, ⟨2, 3, 1, false⟩, ⟨3, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩]

def oIn8 : List Nat := [0, 168, 160, 126, 102, 118, 110, 60, 68, 84, 92, 52, 150, 142]
def oOut8 : List Lanes.OutV := [⟨0, [[⟨2, 0, 3, false⟩], [⟨2, 1, 3, false⟩], [⟨2, 2, 3, false⟩], [⟨2, 3, 3, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨0, 0, 1, false⟩, ⟨2, 0, 2, true⟩, ⟨1, 0, 1, true⟩, ⟨11, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨2, 1, 2, true⟩, ⟨1, 1, 1, true⟩, ⟨11, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨2, 2, 2, true⟩, ⟨1, 2, 1, true⟩, ⟨11, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨2, 3, 2, true⟩, ⟨1, 3, 1, true⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨0, 0, 1, false⟩, ⟨2, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨11, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨2, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨11, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨2, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨11, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨2, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩]

def oIn9 : List Nat := [0, 126, 168, 160, 102, 118, 110, 60, 68, 84, 92, 52, 150, 142]
def oOut9 : List Lanes.OutV := [⟨0, [[⟨3, 0, 3, false⟩], [⟨3, 1, 3, false⟩], [⟨3, 2, 3, false⟩], [⟨3, 3, 3, false⟩]]⟩,
  ⟨8, [[⟨5, 0, 1, false⟩, ⟨4, 0, 1, true⟩, ⟨11, 0, 1, false⟩], [⟨5, 1, 1, false⟩, ⟨4, 1, 1, true⟩, ⟨11, 1, 1, false⟩], [⟨5, 2, 1, false⟩, ⟨4, 2, 1, true⟩, ⟨11, 2, 1, false⟩], [⟨5, 3, 1, false⟩, ⟨4, 3, 1, true⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩]

def oIn10 : List Nat := [0, 102, 126, 168, 110, 60, 68, 84, 92, 52, 150, 142]
def oOut10 : List Lanes.OutV := [⟨0, [[⟨7, 0, 1, false⟩, ⟨5, 0, 1, true⟩, ⟨9, 0, 1, false⟩], [⟨7, 1, 1, false⟩, ⟨5, 1, 1, true⟩, ⟨9, 1, 1, false⟩], [⟨7, 2, 1, false⟩, ⟨5, 2, 1, true⟩, ⟨9, 2, 1, false⟩], [⟨7, 3, 1, false⟩, ⟨5, 3, 1, true⟩, ⟨9, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩]

def oIn11 : List Nat := [0, 84, 102, 126, 168, 110, 60, 68, 92, 52, 150, 142]
def oOut11 : List Lanes.OutV := [⟨0, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩]

def oIn12 : List Nat := [0, 68, 84, 102, 126, 168, 110, 60, 92, 52, 150, 142]
def oOut12 : List Lanes.OutV := [⟨0, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩]

def oIn13 : List Nat := [0, 118, 68, 84, 102, 126, 168, 110, 60, 92, 52, 150, 142]
def oOut13 : List Lanes.OutV := [⟨0, [[⟨1, 0, 4, false⟩], [⟨1, 1, 4, false⟩], [⟨1, 2, 4, false⟩], [⟨1, 3, 4, false⟩]]⟩,
  ⟨8, [[⟨2, 0, 1, false⟩, ⟨0, 0, 1, false⟩], [⟨2, 1, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨2, 2, 1, false⟩, ⟨0, 2, 1, false⟩], [⟨2, 3, 1, false⟩, ⟨0, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩]

def oIn14 : List Nat := [0, 160, 118, 68, 84, 102, 126, 168, 110, 60, 92, 52, 150, 142]
def oOut14 : List Lanes.OutV := [⟨0, [[⟨2, 0, 4, false⟩], [⟨2, 1, 4, false⟩], [⟨2, 2, 4, false⟩], [⟨2, 3, 4, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩]

def oIn15 : List Nat := [0, 176, 160, 118, 68, 84, 102, 126, 168, 110, 60, 92, 52, 150, 142]
def oOut15 : List Lanes.OutV := [⟨0, [[⟨4, 0, 1, false⟩, ⟨2, 0, 1, false⟩, ⟨3, 0, 1, false⟩], [⟨4, 1, 1, false⟩, ⟨2, 1, 1, false⟩, ⟨3, 1, 1, false⟩], [⟨4, 2, 1, false⟩, ⟨2, 2, 1, false⟩, ⟨3, 2, 1, false⟩], [⟨4, 3, 1, false⟩, ⟨2, 3, 1, false⟩, ⟨3, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩]

def oIn16 : List Nat := [0, 184, 176, 160, 118, 68, 84, 102, 126, 168, 110, 60, 92, 52, 150, 142]
def oOut16 : List Lanes.OutV := [⟨0, [[⟨2, 0, 3, false⟩], [⟨2, 1, 3, false⟩], [⟨2, 2, 3, false⟩], [⟨2, 3, 3, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨0, 0, 1, false⟩, ⟨2, 0, 2, true⟩, ⟨1, 0, 1, true⟩, ⟨13, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨2, 1, 2, true⟩, ⟨1, 1, 1, true⟩, ⟨13, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨2, 2, 2, true⟩, ⟨1, 2, 1, true⟩, ⟨13, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨2, 3, 2, true⟩, ⟨1, 3, 1, true⟩, ⟨13, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨0, 0, 1, false⟩, ⟨2, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨13, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨2, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨13, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨2, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨13, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨2, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨13, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩]

def oIn17 : List Nat := [0, 184, 192, 176, 160, 118, 68, 84, 102, 126, 168, 110, 60, 92, 52, 150, 142]
def oOut17 : List Lanes.OutV := [⟨0, [[⟨3, 0, 3, false⟩], [⟨3, 1, 3, false⟩], [⟨3, 2, 3, false⟩], [⟨3, 3, 3, false⟩]]⟩,
  ⟨8, [[⟨6, 0, 1, false⟩, ⟨5, 0, 1, true⟩, ⟨14, 0, 1, false⟩], [⟨6, 1, 1, false⟩, ⟨5, 1, 1, true⟩, ⟨14, 1, 1, false⟩], [⟨6, 2, 1, false⟩, ⟨5, 2, 1, true⟩, ⟨14, 2, 1, false⟩], [⟨6, 3, 1, false⟩, ⟨5, 3, 1, true⟩, ⟨14, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩]

def oIn18 : List Nat := [0, 176, 184, 192, 160, 118, 68, 84, 102, 126, 168, 110, 60, 92, 52, 150, 142]
def oOut18 : List Lanes.OutV := [⟨0, [[⟨6, 0, 1, false⟩, ⟨4, 0, 1, false⟩, ⟨5, 0, 1, false⟩], [⟨6, 1, 1, false⟩, ⟨4, 1, 1, false⟩, ⟨5, 1, 1, false⟩], [⟨6, 2, 1, false⟩, ⟨4, 2, 1, false⟩, ⟨5, 2, 1, false⟩], [⟨6, 3, 1, false⟩, ⟨4, 3, 1, false⟩, ⟨5, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩]

def oIn19 : List Nat := [0, 68, 176, 184, 192, 84, 102, 126, 168, 110, 60, 92, 52, 150, 142]
def oOut19 : List Lanes.OutV := [⟨0, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩]

def oIn20 : List Nat := [0, 92, 68, 176, 184, 192, 84, 102, 126, 168, 60, 52, 150, 142]
def oOut20 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩]

def oIn21 : List Nat := [0, 110, 92, 68, 176, 184, 192, 84, 102, 126, 168, 60, 52, 150, 142]
def oOut21 : List Lanes.OutV := [⟨0, [[⟨1, 0, 6, false⟩], [⟨1, 1, 6, false⟩], [⟨1, 2, 6, false⟩], [⟨1, 3, 6, false⟩]]⟩,
  ⟨8, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩]

def oIn22 : List Nat := [0, 92, 68, 176, 184, 192, 84, 102, 126, 168, 60, 52, 150, 142]
def oOut22 : List Lanes.OutV := [⟨0, [[⟨10, 0, 4, false⟩], [⟨10, 1, 4, false⟩], [⟨10, 2, 4, false⟩], [⟨10, 3, 4, false⟩]]⟩,
  ⟨8, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩]

def oIn23 : List Nat := [0, 92, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut23 : List Lanes.OutV := [⟨0, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩]

def oIn24 : List Nat := [0, 60, 92, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut24 : List Lanes.OutV := [⟨0, [[⟨10, 0, 1, false⟩, ⟨6, 0, 1, true⟩, ⟨11, 0, 1, false⟩], [⟨10, 1, 1, false⟩, ⟨6, 1, 1, true⟩, ⟨11, 1, 1, false⟩], [⟨10, 2, 1, false⟩, ⟨6, 2, 1, true⟩, ⟨11, 2, 1, false⟩], [⟨10, 3, 1, false⟩, ⟨6, 3, 1, true⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨6, 0, 1, false⟩, ⟨9, 0, 1, true⟩, ⟨11, 0, 1, false⟩], [⟨6, 1, 1, false⟩, ⟨9, 1, 1, true⟩, ⟨11, 1, 1, false⟩], [⟨6, 2, 1, false⟩, ⟨9, 2, 1, true⟩, ⟨11, 2, 1, false⟩], [⟨6, 3, 1, false⟩, ⟨9, 3, 1, true⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨0, 0, 1, false⟩, ⟨2, 0, 2, true⟩, ⟨11, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨2, 1, 2, true⟩, ⟨11, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨2, 2, 2, true⟩, ⟨11, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨2, 3, 2, true⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩]

def oIn25 : List Nat := [0, 92, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut25 : List Lanes.OutV := [⟨0, [[⟨10, 0, 1, false⟩, ⟨5, 0, 1, true⟩, ⟨11, 0, 1, false⟩], [⟨10, 1, 1, false⟩, ⟨5, 1, 1, true⟩, ⟨11, 1, 1, false⟩], [⟨10, 2, 1, false⟩, ⟨5, 2, 1, true⟩, ⟨11, 2, 1, false⟩], [⟨10, 3, 1, false⟩, ⟨5, 3, 1, true⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨9, 0, 1, false⟩, ⟨5, 0, 1, true⟩, ⟨11, 0, 1, false⟩], [⟨9, 1, 1, false⟩, ⟨5, 1, 1, true⟩, ⟨11, 1, 1, false⟩], [⟨9, 2, 1, false⟩, ⟨5, 2, 1, true⟩, ⟨11, 2, 1, false⟩], [⟨9, 3, 1, false⟩, ⟨5, 3, 1, true⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩]

def oIn26 : List Nat := [0, 110, 92, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut26 : List Lanes.OutV := [⟨0, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩]

def oIn27 : List Nat := [0, 118, 110, 92, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut27 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩]

def oIn28 : List Nat := [0, 92, 118, 110, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut28 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
  ⟨160, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩]

def oIn29 : List Nat := [0, 160, 92, 118, 110, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut29 : List Lanes.OutV := [⟨0, [[⟨1, 1, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩,
  ⟨160, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩]

def oIn30 : List Nat := [0, 160, 92, 118, 110, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut30 : List Lanes.OutV := [⟨0, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩]

def oIn31 : List Nat := [0, 160, 92, 118, 110, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut31 : List Lanes.OutV := [⟨0, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩]

def oIn32 : List Nat := [0, 60, 92, 118, 110, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut32 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩]

def oIn33 : List Nat := [0, 92, 60, 118, 110, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut33 : List Lanes.OutV := [⟨0, [[⟨1, 0, 3, false⟩], [⟨1, 1, 3, false⟩], [⟨1, 2, 3, false⟩], [⟨1, 3, 3, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩]

def oIn34 : List Nat := [0, 118, 92, 60, 110, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut34 : List Lanes.OutV := [⟨0, [[⟨2, 0, 3, false⟩], [⟨2, 1, 3, false⟩], [⟨2, 2, 3, false⟩], [⟨2, 3, 3, false⟩]]⟩,
  ⟨8, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩]

def oIn35 : List Nat := [0, 92, 118, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut35 : List Lanes.OutV := [⟨0, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨7, 0, 1, false⟩, ⟨10, 0, 1, true⟩, ⟨12, 0, 1, false⟩], [⟨7, 1, 1, false⟩, ⟨10, 1, 1, true⟩, ⟨12, 1, 1, false⟩], [⟨7, 2, 1, false⟩, ⟨10, 2, 1, true⟩, ⟨12, 2, 1, false⟩], [⟨7, 3, 1, false⟩, ⟨10, 3, 1, true⟩, ⟨12, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩]

def oIn36 : List Nat := [0, 110, 92, 118, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut36 : List Lanes.OutV := [⟨0, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨12, 0, 1, false⟩, ⟨8, 0, 1, true⟩, ⟨13, 0, 1, false⟩], [⟨12, 1, 1, false⟩, ⟨8, 1, 1, true⟩, ⟨13, 1, 1, false⟩], [⟨12, 2, 1, false⟩, ⟨8, 2, 1, true⟩, ⟨13, 2, 1, false⟩], [⟨12, 3, 1, false⟩, ⟨8, 3, 1, true⟩, ⟨13, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩]

def oIn37 : List Nat := [0, 92, 110, 118, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut37 : List Lanes.OutV := [⟨0, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨12, 0, 1, false⟩, ⟨7, 0, 1, true⟩, ⟨13, 0, 1, false⟩], [⟨12, 1, 1, false⟩, ⟨7, 1, 1, true⟩, ⟨13, 1, 1, false⟩], [⟨12, 2, 1, false⟩, ⟨7, 2, 1, true⟩, ⟨13, 2, 1, false⟩], [⟨12, 3, 1, false⟩, ⟨7, 3, 1, true⟩, ⟨13, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩]

def oIn38 : List Nat := [0, 200, 92, 110, 118, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut38 : List Lanes.OutV := [⟨0, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨12, 0, 1, false⟩, ⟨8, 0, 1, true⟩, ⟨14, 0, 1, false⟩], [⟨12, 1, 1, false⟩, ⟨8, 1, 1, true⟩, ⟨14, 1, 1, false⟩], [⟨12, 2, 1, false⟩, ⟨8, 2, 1, true⟩, ⟨14, 2, 1, false⟩], [⟨12, 3, 1, false⟩, ⟨8, 3, 1, true⟩, ⟨14, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩]

def oIn39 : List Nat := [0, 110, 200, 92, 118, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut39 : List Lanes.OutV := [⟨0, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩]

def oIn40 : List Nat := [0, 208, 110, 200, 92, 118, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut40 : List Lanes.OutV := [⟨0, [[⟨5, 0, 3, false⟩], [⟨5, 1, 3, false⟩], [⟨5, 2, 3, false⟩], [⟨5, 3, 3, false⟩]]⟩,
  ⟨8, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩]

def oIn41 : List Nat := [0, 118, 208, 110, 200, 92, 60, 68, 176, 184, 192, 84, 102, 126, 168, 52, 150, 142]
def oOut41 : List Lanes.OutV := [⟨0, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 3, false⟩], [⟨1, 1, 3, false⟩], [⟨1, 2, 3, false⟩], [⟨1, 3, 3, false⟩]]⟩,
  ⟨168, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩]

def oIn42 : List Nat := [0, 168, 118, 208, 110, 200, 92, 60, 68, 176, 184, 192, 84, 102, 126, 52, 150, 142]
def oOut42 : List Lanes.OutV := [⟨0, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩]

def oIn43 : List Nat := [0, 160, 168, 118, 208, 110, 200, 92, 60, 68, 176, 184, 192, 84, 102, 126, 52, 150, 142]
def oOut43 : List Lanes.OutV := [⟨0, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 3, false⟩], [⟨3, 1, 3, false⟩], [⟨3, 2, 3, false⟩], [⟨3, 3, 3, false⟩]]⟩,
  ⟨224, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

def oIn44 : List Nat := [0, 224, 160, 168, 118, 208, 110, 200, 92, 60, 68, 176, 184, 192, 84, 102, 52, 150, 142]
def oOut44 : List Lanes.OutV := [⟨0, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

def oIn45 : List Nat := [0, 168, 224, 160, 118, 208, 110, 200, 92, 60, 68, 176, 184, 192, 84, 102, 52, 150, 142]
def oOut45 : List Lanes.OutV := [⟨0, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨4, 0, 3, false⟩], [⟨4, 1, 3, false⟩], [⟨4, 2, 3, false⟩], [⟨4, 3, 3, false⟩]]⟩,
  ⟨232, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

def oIn46 : List Nat := [0, 232, 168, 224, 160, 118, 208, 110, 200, 92, 60, 68, 176, 184, 84, 102, 52, 150, 142]
def oOut46 : List Lanes.OutV := [⟨0, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨5, 0, 3, false⟩], [⟨5, 1, 3, false⟩], [⟨5, 2, 3, false⟩], [⟨5, 3, 3, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

def oIn47 : List Nat := [0, 118, 232, 168, 224, 160, 208, 110, 200, 92, 60, 68, 176, 84, 102, 52, 150, 142]
def oOut47 : List Lanes.OutV := [⟨0, [[⟨12, 0, 1, false⟩, ⟨14, 0, 1, true⟩, ⟨15, 0, 1, false⟩], [⟨12, 1, 1, false⟩, ⟨14, 1, 1, true⟩, ⟨15, 1, 1, false⟩], [⟨12, 2, 1, false⟩, ⟨14, 2, 1, true⟩, ⟨15, 2, 1, false⟩], [⟨12, 3, 1, false⟩, ⟨14, 3, 1, true⟩, ⟨15, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩]

def oIn48 : List Nat := [0, 92, 118, 232, 168, 224, 160, 208, 110, 200, 60, 68, 176, 84, 102, 52, 150, 142]
def oOut48 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩]

def oIn49 : List Nat := [0, 126, 92, 118, 232, 168, 224, 160, 208, 110, 200, 60, 68, 176, 84, 102, 52, 150, 142]
def oOut49 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩, ⟨3, 0, 1, true⟩, ⟨7, 0, 2, true⟩, ⟨16, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨3, 1, 1, true⟩, ⟨7, 1, 2, true⟩, ⟨16, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨3, 2, 1, true⟩, ⟨7, 2, 2, true⟩, ⟨16, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨3, 3, 1, true⟩, ⟨7, 3, 2, true⟩, ⟨16, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨0, 0, 1, false⟩, ⟨3, 0, 1, true⟩, ⟨7, 0, 1, true⟩, ⟨16, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨3, 1, 1, true⟩, ⟨7, 1, 1, true⟩, ⟨16, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨3, 2, 1, true⟩, ⟨7, 2, 1, true⟩, ⟨16, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨3, 3, 1, true⟩, ⟨7, 3, 1, true⟩, ⟨16, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

def oIn50 : List Nat := [0, 126, 92, 118, 232, 168, 224, 160, 208, 110, 200, 60, 68, 176, 84, 102, 52, 150, 142]
def oOut50 : List Lanes.OutV := [⟨0, [[⟨14, 0, 1, false⟩, ⟨13, 0, 1, true⟩, ⟨16, 0, 1, false⟩], [⟨14, 1, 1, false⟩, ⟨13, 1, 1, true⟩, ⟨16, 1, 1, false⟩], [⟨14, 2, 1, false⟩, ⟨13, 2, 1, true⟩, ⟨16, 2, 1, false⟩], [⟨14, 3, 1, false⟩, ⟨13, 3, 1, true⟩, ⟨16, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨0, 0, 1, false⟩, ⟨6, 0, 1, true⟩, ⟨16, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨6, 1, 1, true⟩, ⟨16, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨6, 2, 1, true⟩, ⟨16, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨6, 3, 1, true⟩, ⟨16, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

def oIn51 : List Nat := [0, 216, 126, 92, 118, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut51 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩]

def oIn52 : List Nat := [0, 176, 216, 126, 92, 118, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut52 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩, ⟨5, 0, 1, true⟩, ⟨7, 0, 2, true⟩, ⟨16, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨5, 1, 1, true⟩, ⟨7, 1, 2, true⟩, ⟨16, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨5, 2, 1, true⟩, ⟨7, 2, 2, true⟩, ⟨16, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨5, 3, 1, true⟩, ⟨7, 3, 2, true⟩, ⟨16, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩, ⟨5, 0, 1, true⟩, ⟨7, 0, 1, true⟩, ⟨16, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨5, 1, 1, true⟩, ⟨7, 1, 1, true⟩, ⟨16, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨5, 2, 1, true⟩, ⟨7, 2, 1, true⟩, ⟨16, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨5, 3, 1, true⟩, ⟨7, 3, 1, true⟩, ⟨16, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

def oIn53 : List Nat := [0, 118, 216, 126, 92, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut53 : List Lanes.OutV := [⟨0, [[⟨12, 0, 1, false⟩, ⟨13, 0, 1, false⟩], [⟨12, 1, 1, false⟩, ⟨13, 1, 1, false⟩], [⟨12, 2, 1, false⟩, ⟨13, 2, 1, false⟩], [⟨12, 3, 1, false⟩, ⟨13, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨0, 0, 1, false⟩, ⟨5, 0, 1, true⟩, ⟨15, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨5, 1, 1, true⟩, ⟨15, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨5, 2, 1, true⟩, ⟨15, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨5, 3, 1, true⟩, ⟨15, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩]

def oIn54 : List Nat := [0, 240, 118, 216, 126, 92, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut54 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

def oIn55 : List Nat := [0, 176, 240, 118, 216, 126, 92, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut55 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩, ⟨6, 0, 1, true⟩, ⟨8, 0, 2, true⟩, ⟨17, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨6, 1, 1, true⟩, ⟨8, 1, 2, true⟩, ⟨17, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨6, 2, 1, true⟩, ⟨8, 2, 2, true⟩, ⟨17, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨6, 3, 1, true⟩, ⟨8, 3, 2, true⟩, ⟨17, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨0, 0, 1, false⟩, ⟨6, 0, 1, true⟩, ⟨8, 0, 1, true⟩, ⟨17, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨6, 1, 1, true⟩, ⟨8, 1, 1, true⟩, ⟨17, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨6, 2, 1, true⟩, ⟨8, 2, 1, true⟩, ⟨17, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨6, 3, 1, true⟩, ⟨8, 3, 1, true⟩, ⟨17, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn56 : List Nat := [0, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut56 : List Lanes.OutV := [⟨0, [[⟨14, 0, 1, false⟩, ⟨16, 0, 1, false⟩], [⟨14, 1, 1, false⟩, ⟨16, 1, 1, false⟩], [⟨14, 2, 1, false⟩, ⟨16, 2, 1, false⟩], [⟨14, 3, 1, false⟩, ⟨16, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨0, 0, 1, false⟩, ⟨7, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨7, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨7, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨7, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn57 : List Nat := [0, 248, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut57 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨20, 0, 1, false⟩], [⟨20, 1, 1, false⟩], [⟨20, 2, 1, false⟩], [⟨20, 3, 1, false⟩]]⟩]

def oIn58 : List Nat := [0, 176, 248, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut58 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩, ⟨8, 0, 1, true⟩, ⟨12, 0, 2, true⟩, ⟨19, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨8, 1, 1, true⟩, ⟨12, 1, 2, true⟩, ⟨19, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨8, 2, 1, true⟩, ⟨12, 2, 2, true⟩, ⟨19, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨8, 3, 1, true⟩, ⟨12, 3, 2, true⟩, ⟨19, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨0, 0, 1, false⟩, ⟨8, 0, 1, true⟩, ⟨12, 0, 1, true⟩, ⟨19, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨8, 1, 1, true⟩, ⟨12, 1, 1, true⟩, ⟨19, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨8, 2, 1, true⟩, ⟨12, 2, 1, true⟩, ⟨19, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨8, 3, 1, true⟩, ⟨12, 3, 1, true⟩, ⟨19, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨20, 0, 1, false⟩], [⟨20, 1, 1, false⟩], [⟨20, 2, 1, false⟩], [⟨20, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨21, 0, 1, false⟩], [⟨21, 1, 1, false⟩], [⟨21, 2, 1, false⟩], [⟨21, 3, 1, false⟩]]⟩]

def oIn59 : List Nat := [0, 192, 248, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 208, 110, 60, 68, 84, 102, 52, 150, 142]
def oOut59 : List Lanes.OutV := [⟨0, [[⟨16, 0, 1, false⟩, ⟨18, 0, 1, true⟩, ⟨19, 0, 1, false⟩], [⟨16, 1, 1, false⟩, ⟨18, 1, 1, true⟩, ⟨19, 1, 1, false⟩], [⟨16, 2, 1, false⟩, ⟨18, 2, 1, true⟩, ⟨19, 2, 1, false⟩], [⟨16, 3, 1, false⟩, ⟨18, 3, 1, true⟩, ⟨19, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩, ⟨11, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨11, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨11, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨11, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨20, 0, 1, false⟩], [⟨20, 1, 1, false⟩], [⟨20, 2, 1, false⟩], [⟨20, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨21, 0, 1, false⟩], [⟨21, 1, 1, false⟩], [⟨21, 2, 1, false⟩], [⟨21, 3, 1, false⟩]]⟩]

def oIn60 : List Nat := [0, 102, 192, 248, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 110, 60, 68, 84, 52, 150, 142]
def oOut60 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨20, 0, 1, false⟩], [⟨20, 1, 1, false⟩], [⟨20, 2, 1, false⟩], [⟨20, 3, 1, false⟩]]⟩]

def oIn61 : List Nat := [0, 176, 102, 192, 248, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 110, 60, 68, 84, 52, 150, 142]
def oOut61 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩, ⟨10, 0, 1, true⟩, ⟨14, 0, 2, true⟩, ⟨19, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨10, 1, 1, true⟩, ⟨14, 1, 2, true⟩, ⟨19, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨10, 2, 1, true⟩, ⟨14, 2, 2, true⟩, ⟨19, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨10, 3, 1, true⟩, ⟨14, 3, 2, true⟩, ⟨19, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨0, 0, 1, false⟩, ⟨10, 0, 1, true⟩, ⟨14, 0, 1, true⟩, ⟨19, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨10, 1, 1, true⟩, ⟨14, 1, 1, true⟩, ⟨19, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨10, 2, 1, true⟩, ⟨14, 2, 1, true⟩, ⟨19, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨10, 3, 1, true⟩, ⟨14, 3, 1, true⟩, ⟨19, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨20, 0, 1, false⟩], [⟨20, 1, 1, false⟩], [⟨20, 2, 1, false⟩], [⟨20, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨21, 0, 1, false⟩], [⟨21, 1, 1, false⟩], [⟨21, 2, 1, false⟩], [⟨21, 3, 1, false⟩]]⟩]

def oIn62 : List Nat := [0, 200, 102, 192, 248, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 110, 60, 68, 84, 52, 150, 142]
def oOut62 : List Lanes.OutV := [⟨0, [[⟨17, 0, 1, false⟩, ⟨18, 0, 1, true⟩, ⟨19, 0, 1, false⟩], [⟨17, 1, 1, false⟩, ⟨18, 1, 1, true⟩, ⟨19, 1, 1, false⟩], [⟨17, 2, 1, false⟩, ⟨18, 2, 1, true⟩, ⟨19, 2, 1, false⟩], [⟨17, 3, 1, false⟩, ⟨18, 3, 1, true⟩, ⟨19, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨0, 0, 1, false⟩, ⟨13, 0, 1, true⟩, ⟨19, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨13, 1, 1, true⟩, ⟨19, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨13, 2, 1, true⟩, ⟨19, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨13, 3, 1, true⟩, ⟨19, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨20, 0, 1, false⟩], [⟨20, 1, 1, false⟩], [⟨20, 2, 1, false⟩], [⟨20, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨21, 0, 1, false⟩], [⟨21, 1, 1, false⟩], [⟨21, 2, 1, false⟩], [⟨21, 3, 1, false⟩]]⟩]

def oIn63 : List Nat := [0, 68, 200, 102, 192, 248, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut63 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn64 : List Nat := [0, 84, 68, 200, 102, 192, 248, 184, 240, 118, 216, 126, 92, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut64 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩, ⟨12, 0, 1, true⟩, ⟨14, 0, 2, true⟩, ⟨18, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨12, 1, 1, true⟩, ⟨14, 1, 2, true⟩, ⟨18, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨12, 2, 1, true⟩, ⟨14, 2, 2, true⟩, ⟨18, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨12, 3, 1, true⟩, ⟨14, 3, 2, true⟩, ⟨18, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨0, 0, 1, false⟩, ⟨12, 0, 1, true⟩, ⟨14, 0, 1, true⟩, ⟨18, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨12, 1, 1, true⟩, ⟨14, 1, 1, true⟩, ⟨18, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨12, 2, 1, true⟩, ⟨14, 2, 1, true⟩, ⟨18, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨12, 3, 1, true⟩, ⟨14, 3, 1, true⟩, ⟨18, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨20, 0, 1, false⟩], [⟨20, 1, 1, false⟩], [⟨20, 2, 1, false⟩], [⟨20, 3, 1, false⟩]]⟩]

def oIn65 : List Nat := [0, 84, 68, 200, 102, 192, 248, 184, 240, 118, 216, 126, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut65 : List Lanes.OutV := [⟨0, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨0, 0, 1, false⟩, ⟨12, 0, 1, true⟩, ⟨17, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨12, 1, 1, true⟩, ⟨17, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨12, 2, 1, true⟩, ⟨17, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨12, 3, 1, true⟩, ⟨17, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn66 : List Nat := [0, 92, 84, 68, 200, 102, 192, 248, 184, 240, 118, 216, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut66 : List Lanes.OutV := [⟨0, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn67 : List Nat := [0, 176, 92, 84, 68, 200, 102, 192, 248, 184, 240, 216, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut67 : List Lanes.OutV := [⟨0, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn68 : List Nat := [0, 184, 176, 92, 84, 68, 200, 102, 192, 248, 240, 216, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut68 : List Lanes.OutV := [⟨0, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn69 : List Nat := [0, 192, 184, 176, 92, 84, 68, 200, 102, 248, 240, 216, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut69 : List Lanes.OutV := [⟨0, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn70 : List Nat := [0, 200, 192, 184, 176, 92, 84, 68, 102, 248, 240, 216, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut70 : List Lanes.OutV := [⟨0, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn71 : List Nat := [0, 208, 200, 192, 184, 176, 92, 68, 102, 248, 240, 216, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut71 : List Lanes.OutV := [⟨0, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn72 : List Nat := [0, 216, 208, 200, 192, 184, 176, 92, 68, 102, 248, 240, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut72 : List Lanes.OutV := [⟨0, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn73 : List Nat := [0, 240, 216, 208, 200, 192, 184, 176, 92, 68, 102, 248, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut73 : List Lanes.OutV := [⟨0, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn74 : List Nat := [0, 248, 240, 216, 208, 200, 192, 184, 176, 92, 68, 102, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut74 : List Lanes.OutV := [⟨0, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨256, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn75 : List Nat := [0, 256, 248, 240, 216, 208, 200, 192, 184, 176, 92, 68, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut75 : List Lanes.OutV := [⟨0, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨264, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨256, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn76 : List Nat := [0, 264, 256, 248, 240, 216, 208, 200, 192, 184, 176, 92, 232, 168, 224, 160, 60, 52, 150, 142]
def oOut76 : List Lanes.OutV := [⟨0, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩,
  ⟨272, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨264, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨256, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨19, 0, 1, false⟩], [⟨19, 1, 1, false⟩], [⟨19, 2, 1, false⟩], [⟨19, 3, 1, false⟩]]⟩]

def oIn77 : List Nat := [0, 272, 264, 256, 248, 240, 216, 208, 200, 192, 184, 176, 232, 168, 224, 160, 60, 52, 142]
def oOut77 : List Lanes.OutV := [⟨52, [[⟨17, 0, 1, false⟩], [⟨17, 1, 1, false⟩], [⟨17, 2, 1, false⟩], [⟨17, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨15, 0, 1, false⟩], [⟨15, 1, 1, false⟩], [⟨15, 2, 1, false⟩], [⟨15, 3, 1, false⟩]]⟩,
  ⟨168, [[⟨13, 0, 1, false⟩], [⟨13, 1, 1, false⟩], [⟨13, 2, 1, false⟩], [⟨13, 3, 1, false⟩]]⟩,
  ⟨176, [[⟨11, 0, 1, false⟩], [⟨11, 1, 1, false⟩], [⟨11, 2, 1, false⟩], [⟨11, 3, 1, false⟩]]⟩,
  ⟨184, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩,
  ⟨192, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨200, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨208, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨216, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨224, [[⟨14, 0, 1, false⟩], [⟨14, 1, 1, false⟩], [⟨14, 2, 1, false⟩], [⟨14, 3, 1, false⟩]]⟩,
  ⟨232, [[⟨12, 0, 1, false⟩], [⟨12, 1, 1, false⟩], [⟨12, 2, 1, false⟩], [⟨12, 3, 1, false⟩]]⟩,
  ⟨240, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨248, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨256, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨264, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨272, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨280, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨16, 0, 1, false⟩], [⟨16, 1, 1, false⟩], [⟨16, 2, 1, false⟩], [⟨16, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨18, 0, 1, false⟩], [⟨18, 1, 1, false⟩], [⟨18, 2, 1, false⟩], [⟨18, 3, 1, false⟩]]⟩]

/-- Part 0 of the code. -/
def oddC0 : Prog isa :=
  .seq ((LanesK.loopLin 896 2496 0 oIn0 oOut0)) <|
  .seq ((prodX false 2496 2240 2496)) <|
  .seq ((LanesK.loopLin 2496 0 0 oIn1 oOut1)) <|
  .seq ((prodX false 2496 1920 2752)) <|
  .seq ((LanesK.loopLin 2752 3008 0 oIn2 oOut2)) <|
  .seq ((prodX false 3008 2752 3008)) <|
  .seq ((LanesK.loopLin 3008 4352 0 oIn3 oOut3)) <|
  .seq ((prodX false 4352 2240 4352)) <|
  .seq ((LanesK.loopLin 4352 4864 3008 oIn4 oOut4)) <|
  .seq ((prodX false 4864 3008 4864)) <|
  .seq ((LanesK.loopLin 4864 4352 4096 oIn5 oOut5)) <|
  .seq ((prodX false 4352 4096 4352)) <|
  .seq ((LanesK.loopLin 4352 4608 0 oIn6 oOut6)) <|
  .seq ((prodX false 4608 2752 4608)) <|
  .seq ((LanesK.loopLin 4608 4864 0 oIn7 oOut7)) <|
  (prodX true 4864 0 4864)

/-- Part 1 of the code. -/
def oddC1 : Prog isa :=
  .seq ((LanesK.loopLin 4864 4608 5120 oIn8 oOut8)) <|
  .seq ((prodX false 4608 5120 4608)) <|
  .seq ((LanesK.loopLin 4608 4864 5120 oIn9 oOut9)) <|
  .seq ((prodX false 4864 5120 4864)) <|
  .seq ((LanesK.loopLin 4864 2752 0 oIn10 oOut10)) <|
  .seq ((prodX false 2752 2496 2752)) <|
  .seq ((LanesK.loopLin 2752 4096 0 oIn11 oOut11)) <|
  .seq ((prodX false 4096 2496 4096)) <|
  .seq ((LanesK.loopLin 4096 0 0 oIn12 oOut12)) <|
  .seq ((prodX false 896 2496 4608)) <|
  .seq ((LanesK.loopLin 4608 4864 5120 oIn13 oOut13)) <|
  .seq ((prodX false 4864 5120 4864)) <|
  .seq ((LanesK.loopLin 4864 5120 0 oIn14 oOut14)) <|
  .seq ((prodX false 5120 1152 5120)) <|
  .seq ((LanesK.loopLin 5120 5376 0 oIn15 oOut15)) <|
  (prodX true 5376 0 5376)

/-- Part 2 of the code. -/
def oddC2 : Prog isa :=
  .seq ((LanesK.loopLin 5376 5632 0 oIn16 oOut16)) <|
  .seq ((prodX false 5632 4096 5632)) <|
  .seq ((LanesK.loopLin 5632 5376 5888 oIn17 oOut17)) <|
  .seq ((prodX false 5376 5888 5376)) <|
  .seq ((LanesK.loopLin 5376 5632 0 oIn18 oOut18)) <|
  .seq ((prodX false 5632 4608 5632)) <|
  .seq ((LanesK.loopLin 5632 2752 0 oIn19 oOut19)) <|
  .seq ((prodX false 2752 2496 2752)) <|
  .seq ((LanesK.loopLin 2752 0 0 oIn20 oOut20)) <|
  .seq ((prodX true 2752 0 2752)) <|
  .seq ((LanesK.loopLin 2752 4096 0 oIn21 oOut21)) <|
  .seq ((prodX false 4096 2752 4096)) <|
  .seq ((LanesK.loopLin 4096 2496 0 oIn22 oOut22)) <|
  .seq ((prodX false 2496 4096 2496)) <|
  .seq ((LanesK.loopLin 2496 0 0 oIn23 oOut23)) <|
  (prodX false 5120 5120 2496)

/-- Part 3 of the code. -/
def oddC3 : Prog isa :=
  .seq ((LanesK.loopLin 2496 2752 4096 oIn24 oOut24)) <|
  .seq ((prodX false 2752 4096 2752)) <|
  .seq ((LanesK.loopLin 2752 4096 5376 oIn25 oOut25)) <|
  .seq ((prodX false 4096 5376 4096)) <|
  .seq ((LanesK.loopLin 4096 0 0 oIn26 oOut26)) <|
  .seq ((prodX false 2496 4096 4096)) <|
  .seq ((LanesK.loopLin 4096 0 5376 oIn27 oOut27)) <|
  .seq ((prodX false 4096 5376 5376)) <|
  .seq ((LanesK.loopLin 5376 0 5632 oIn28 oOut28)) <|
  .seq ((prodX false 5376 5632 5376)) <|
  .seq ((LanesK.loopLin 5376 5632 5888 oIn29 oOut29)) <|
  .seq ((prodX false 5632 5888 5632)) <|
  .seq ((LanesK.loopLin 5632 5376 0 oIn30 oOut30)) <|
  .seq ((prodX false 5376 5632 5376)) <|
  .seq ((LanesK.loopLin 5376 5632 0 oIn31 oOut31)) <|
  (prodX false 5632 4096 5632)

/-- Part 4 of the code. -/
def oddC4 : Prog isa :=
  .seq ((LanesK.loopLin 5632 0 4096 oIn32 oOut32)) <|
  .seq ((prodX false 5632 4096 4096)) <|
  .seq ((LanesK.loopLin 4096 5376 5632 oIn33 oOut33)) <|
  .seq ((prodX false 5376 5632 5376)) <|
  .seq ((LanesK.loopLin 5376 4096 0 oIn34 oOut34)) <|
  .seq ((prodX false 4096 2496 4096)) <|
  .seq ((LanesK.loopLin 4096 0 5376 oIn35 oOut35)) <|
  .seq ((prodX false 1920 5376 4096)) <|
  .seq ((LanesK.loopLin 4096 5632 5376 oIn36 oOut36)) <|
  .seq ((prodX false 5632 5376 5632)) <|
  .seq ((LanesK.loopLin 5632 0 4096 oIn37 oOut37)) <|
  .seq ((prodX false 2496 4096 4096)) <|
  .seq ((LanesK.loopLin 4096 5888 5632 oIn38 oOut38)) <|
  .seq ((prodX false 5888 5632 5888)) <|
  .seq ((LanesK.loopLin 5888 0 0 oIn39 oOut39)) <|
  (prodX true 2752 0 4096)

/-- Part 5 of the code. -/
def oddC5 : Prog isa :=
  .seq ((LanesK.loopLin 4096 5888 6144 oIn40 oOut40)) <|
  .seq ((prodX false 5888 6144 5888)) <|
  .seq ((LanesK.loopLin 5888 6144 4096 oIn41 oOut41)) <|
  .seq ((prodX false 6144 4096 6144)) <|
  .seq ((LanesK.loopLin 6144 0 0 oIn42 oOut42)) <|
  .seq ((prodX false 2240 4352 5888)) <|
  .seq ((LanesK.loopLin 5888 0 6400 oIn43 oOut43)) <|
  .seq ((prodX false 3008 6400 3008)) <|
  .seq ((LanesK.loopLin 3008 0 5888 oIn44 oOut44)) <|
  .seq ((prodX false 1664 5888 3008)) <|
  .seq ((LanesK.loopLin 3008 0 5888 oIn45 oOut45)) <|
  .seq ((prodX false 5120 5888 3008)) <|
  .seq ((LanesK.loopLin 3008 0 5120 oIn46 oOut46)) <|
  .seq ((prodX false 4864 5120 3008)) <|
  .seq ((LanesK.loopLin 3008 4864 5120 oIn47 oOut47)) <|
  (prodX false 4864 5120 4864)

/-- Part 6 of the code. -/
def oddC6 : Prog isa :=
  .seq ((LanesK.loopLin 4864 0 0 oIn48 oOut48)) <|
  .seq ((prodX true 4864 0 4864)) <|
  .seq ((LanesK.loopLin 4864 5120 5888 oIn49 oOut49)) <|
  .seq ((prodX false 5120 5888 5120)) <|
  .seq ((LanesK.loopLin 5120 4864 0 oIn50 oOut50)) <|
  .seq ((prodX false 4864 5376 4864)) <|
  .seq ((LanesK.loopLin 4864 0 0 oIn51 oOut51)) <|
  .seq ((prodX true 4864 0 4864)) <|
  .seq ((LanesK.loopLin 4864 5120 0 oIn52 oOut52)) <|
  .seq ((prodX false 5120 4608 5120)) <|
  .seq ((LanesK.loopLin 5120 4864 0 oIn53 oOut53)) <|
  .seq ((prodX false 4864 2496 4864)) <|
  .seq ((LanesK.loopLin 4864 0 0 oIn54 oOut54)) <|
  .seq ((prodX true 4864 0 5120)) <|
  .seq ((LanesK.loopLin 5120 5376 0 oIn55 oOut55)) <|
  (prodX false 5376 4608 5376)

/-- Part 7 of the code. -/
def oddC7 : Prog isa :=
  .seq ((LanesK.loopLin 5376 5120 0 oIn56 oOut56)) <|
  .seq ((prodX false 5120 5632 5120)) <|
  .seq ((LanesK.loopLin 5120 0 0 oIn57 oOut57)) <|
  .seq ((prodX true 5120 0 5376)) <|
  .seq ((LanesK.loopLin 5376 7168 0 oIn58 oOut58)) <|
  .seq ((prodX false 7168 4608 7168)) <|
  .seq ((LanesK.loopLin 7168 5376 0 oIn59 oOut59)) <|
  .seq ((prodX false 5376 5632 5376)) <|
  .seq ((LanesK.loopLin 5376 0 0 oIn60 oOut60)) <|
  .seq ((prodX true 5376 0 5632)) <|
  .seq ((LanesK.loopLin 5632 7168 0 oIn61 oOut61)) <|
  .seq ((prodX false 7168 4608 7168)) <|
  .seq ((LanesK.loopLin 7168 4608 0 oIn62 oOut62)) <|
  .seq ((prodX false 4608 2496 4608)) <|
  .seq ((LanesK.loopLin 4608 0 0 oIn63 oOut63)) <|
  (prodX true 4608 0 2496)

/-- Part 8 of the code. -/
def oddC8 : Prog isa :=
  .seq ((LanesK.loopLin 2496 4608 5632 oIn64 oOut64)) <|
  .seq ((prodX false 4608 5632 4608)) <|
  .seq ((LanesK.loopLin 4608 0 0 oIn65 oOut65)) <|
  .seq ((prodX false 3008 3776 2496)) <|
  .seq ((LanesK.loopLin 2496 0 0 oIn66 oOut66)) <|
  .seq ((prodX false 2752 3776 2496)) <|
  .seq ((LanesK.loopLin 2496 2752 0 oIn67 oOut67)) <|
  .seq ((prodX false 2752 3776 2752)) <|
  .seq ((LanesK.loopLin 2752 2496 0 oIn68 oOut68)) <|
  .seq ((prodX false 2496 3776 2496)) <|
  .seq ((LanesK.loopLin 2496 2752 0 oIn69 oOut69)) <|
  .seq ((prodX false 2752 3776 2752)) <|
  .seq ((LanesK.loopLin 2752 0 0 oIn70 oOut70)) <|
  .seq ((prodX false 1664 3776 1664)) <|
  .seq ((LanesK.loopLin 1664 2496 0 oIn71 oOut71)) <|
  (prodX false 2496 3776 2496)

/-- Part 9 of the code. -/
def oddC9 : Prog isa :=
  .seq ((LanesK.loopLin 2496 1664 0 oIn72 oOut72)) <|
  .seq ((prodX false 1664 3776 1664)) <|
  .seq ((LanesK.loopLin 1664 2496 0 oIn73 oOut73)) <|
  .seq ((prodX false 2496 3776 2496)) <|
  .seq ((LanesK.loopLin 2496 0 0 oIn74 oOut74)) <|
  .seq ((prodX false 2240 3776 1664)) <|
  .seq ((LanesK.loopLin 1664 0 0 oIn75 oOut75)) <|
  .seq ((prodX false 1152 3776 1152)) <|
  .seq ((LanesK.loopLin 1152 0 0 oIn76 oOut76)) <|
  .seq ((prodX false 1920 3776 1152)) <|
  (LanesK.loopLin 1152 0 0 oIn77 oOut77)

/-- The odd tables' code. -/
def oddCode : Prog isa :=
  .seq (.block (LanesK.stAt 896)) <| .seq oddC0 <| .seq oddC1 <| .seq oddC2 <| .seq oddC3 <| .seq oddC4 <| .seq oddC5 <| .seq oddC6 <| .seq oddC7 <| .seq oddC8 <| oddC9

end VG.Impl.Fe48.X86_64.P384Odd
