module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384C6
public import VerifiedGarbage.Proof.Fe48.X86_64.P384N
public import VerifiedGarbage.Proof.Fe48.X86_64.FldL
public import VerifiedGarbage.Proof.Fe48.X86_64.FldSym
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Fe48.X86_64.FldFast
import all Init.Data.Nat.Bitwise.Basic

/-!
# P-384 on x86-64 with AVX512_IFMA: the six-base comb's chain step is a program of checked blocks

One column of the chain (`P384C6.bodySteps`), from the elements `chK` (the table entry `T`, `R`'s lanes `R4` and
`R5`, the constants) back to the same elements: its blocks (`chL`) are checked (`ch_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384C6 VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

deriving instance DecidableEq for Tm

/-- What a column writes: its slots and the products' spill. -/
def zCh : List (Nat × Nat) := [(640, 256), (2240, 256), (3264, 32), (3808, 512), (4832, 256), (5344, 256), (7136, 256)]

def parCh : Par := { parC with zs := zCh }

theorem parCh_sub : SubZ parCh.zs zN := by decide

theorem prodsCh : ProdsS parCh Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parCh_sub

theorem parL_Ch : ParL parCh := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def chK : List EntS := [⟨199, 0, 5, 0⟩, ⟨199, 1, 8, 0⟩, ⟨199, 2, 5, 0⟩, ⟨199, 3, 8, 0⟩, ⟨52, 0, 1, 0⟩, ⟨52, 1, 8, 0⟩, ⟨52, 2, 1, 0⟩, ⟨52, 3, 1, 0⟩, ⟨183, 0, 1, 0⟩, ⟨183, 1, 1, 0⟩, ⟨183, 2, 1, 0⟩, ⟨183, 3, 1, 0⟩, ⟨60, 0, 2, -1⟩, ⟨60, 1, 8, -7⟩, ⟨60, 2, 13, -12⟩, ⟨60, 3, 1, 0⟩]

def chL : List BlkL := [
  .loop [⟨255, 0, [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨13, 1, false⟩]⟩, ⟨255, 1, [⟨1, 1, false⟩]⟩, ⟨255, 2, [⟨5, 1, false⟩]⟩, ⟨255, 3, []⟩, ⟨151, 0, [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨13, 1, false⟩]⟩, ⟨151, 1, [⟨9, 1, false⟩]⟩, ⟨151, 2, [⟨9, 1, false⟩]⟩, ⟨151, 3, []⟩, ⟨199, 0, [⟨0, 1, false⟩]⟩, ⟨199, 1, [⟨1, 1, false⟩]⟩, ⟨199, 2, [⟨2, 1, false⟩]⟩, ⟨199, 3, [⟨3, 1, false⟩]⟩, ⟨52, 0, [⟨4, 1, false⟩]⟩, ⟨52, 1, [⟨5, 1, false⟩]⟩, ⟨52, 2, [⟨6, 1, false⟩]⟩, ⟨52, 3, [⟨7, 1, false⟩]⟩, ⟨183, 0, [⟨8, 1, false⟩]⟩, ⟨183, 1, [⟨9, 1, false⟩]⟩, ⟨183, 2, [⟨10, 1, false⟩]⟩, ⟨183, 3, [⟨11, 1, false⟩]⟩, ⟨60, 0, [⟨12, 1, false⟩]⟩, ⟨60, 1, [⟨13, 1, false⟩]⟩, ⟨60, 2, [⟨14, 1, false⟩]⟩, ⟨60, 3, [⟨15, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [183, 52, 60, 199] [⟨255, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩,
    ⟨151, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [183, 52, 60, 199] [⟨255, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩,
    ⟨151, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [183, 52, 60, 199] [⟨255, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩,
    ⟨151, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩]),
  .lin [⟨255, 0, [⟨0, 1, false⟩]⟩, ⟨255, 1, [⟨1, 1, false⟩]⟩, ⟨255, 2, [⟨2, 1, false⟩]⟩, ⟨255, 3, [⟨3, 1, false⟩]⟩, ⟨151, 0, [⟨4, 1, false⟩]⟩, ⟨151, 1, [⟨5, 1, false⟩]⟩, ⟨151, 2, [⟨6, 1, false⟩]⟩, ⟨151, 3, [⟨7, 1, false⟩]⟩, ⟨199, 0, [⟨8, 1, false⟩]⟩, ⟨199, 1, [⟨9, 1, false⟩]⟩, ⟨199, 2, [⟨10, 1, false⟩]⟩, ⟨199, 3, [⟨11, 1, false⟩]⟩, ⟨52, 0, [⟨12, 1, false⟩]⟩, ⟨52, 1, [⟨13, 1, false⟩]⟩, ⟨52, 2, [⟨14, 1, false⟩]⟩, ⟨52, 3, [⟨15, 1, false⟩]⟩, ⟨183, 0, [⟨16, 1, false⟩]⟩, ⟨183, 1, [⟨17, 1, false⟩]⟩, ⟨183, 2, [⟨18, 1, false⟩]⟩, ⟨183, 3, [⟨19, 1, false⟩]⟩, ⟨60, 0, [⟨20, 1, false⟩]⟩, ⟨60, 1, [⟨21, 1, false⟩]⟩, ⟨60, 2, [⟨22, 1, false⟩]⟩, ⟨60, 3, [⟨23, 1, false⟩]⟩] 16 16 [],
  .prod false 7136 3808 3808,
  .loop [⟨255, 0, [⟨1, 1, false⟩, ⟨12, 2, true⟩, ⟨2, 1, false⟩, ⟨16, 2, false⟩]⟩, ⟨255, 1, [⟨0, 1, false⟩]⟩, ⟨255, 2, [⟨15, 1, false⟩, ⟨14, 1, true⟩, ⟨8, 4, true⟩, ⟨17, 1, false⟩]⟩, ⟨255, 3, []⟩, ⟨102, 0, [⟨1, 1, false⟩, ⟨12, 2, true⟩, ⟨2, 1, false⟩, ⟨16, 2, false⟩]⟩, ⟨102, 1, [⟨15, 1, false⟩, ⟨14, 2, false⟩, ⟨8, 8, false⟩]⟩, ⟨102, 2, [⟨12, 2, false⟩, ⟨2, 1, true⟩, ⟨16, 1, false⟩]⟩, ⟨102, 3, []⟩, ⟨151, 0, [⟨0, 1, false⟩]⟩, ⟨151, 1, [⟨1, 1, false⟩]⟩, ⟨151, 2, [⟨2, 1, false⟩]⟩, ⟨151, 3, [⟨3, 1, false⟩]⟩, ⟨199, 0, [⟨4, 1, false⟩]⟩, ⟨199, 1, [⟨5, 1, false⟩]⟩, ⟨199, 2, [⟨6, 1, false⟩]⟩, ⟨199, 3, [⟨7, 1, false⟩]⟩, ⟨52, 0, [⟨8, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩, ⟨52, 2, [⟨10, 1, false⟩]⟩, ⟨52, 3, [⟨11, 1, false⟩]⟩, ⟨183, 0, [⟨12, 1, false⟩]⟩, ⟨183, 1, [⟨13, 1, false⟩]⟩, ⟨183, 2, [⟨14, 1, false⟩]⟩, ⟨183, 3, [⟨15, 1, false⟩]⟩, ⟨60, 0, [⟨16, 1, false⟩]⟩, ⟨60, 1, [⟨17, 1, false⟩]⟩, ⟨60, 2, [⟨18, 1, false⟩]⟩, ⟨60, 3, [⟨19, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [151, 183, 60, 52] [⟨255, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨3, 0, 4, true⟩, ⟨2, 1, 1, false⟩], []]⟩,
    ⟨102, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 2, false⟩, ⟨3, 0, 8, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [151, 183, 60, 52] [⟨255, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨3, 0, 4, true⟩, ⟨2, 1, 1, false⟩], []]⟩,
    ⟨102, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 2, false⟩, ⟨3, 0, 8, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [151, 183, 60, 52] [⟨255, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨3, 0, 4, true⟩, ⟨2, 1, 1, false⟩], []]⟩,
    ⟨102, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 2, false⟩, ⟨3, 0, 8, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 1, false⟩], []]⟩]),
  .lin [⟨255, 0, [⟨0, 1, false⟩]⟩, ⟨255, 1, [⟨1, 1, false⟩]⟩, ⟨255, 2, [⟨2, 1, false⟩]⟩, ⟨255, 3, [⟨3, 1, false⟩]⟩, ⟨102, 0, [⟨4, 1, false⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩, ⟨102, 2, [⟨6, 1, false⟩]⟩, ⟨102, 3, [⟨7, 1, false⟩]⟩, ⟨151, 0, [⟨8, 1, false⟩]⟩, ⟨151, 1, [⟨9, 1, false⟩]⟩, ⟨151, 2, [⟨10, 1, false⟩]⟩, ⟨151, 3, [⟨11, 1, false⟩]⟩, ⟨199, 0, [⟨12, 1, false⟩]⟩, ⟨199, 1, [⟨13, 1, false⟩]⟩, ⟨199, 2, [⟨14, 1, false⟩]⟩, ⟨199, 3, [⟨15, 1, false⟩]⟩, ⟨52, 0, [⟨16, 1, false⟩]⟩, ⟨52, 1, [⟨17, 1, false⟩]⟩, ⟨52, 2, [⟨18, 1, false⟩]⟩, ⟨52, 3, [⟨19, 1, false⟩]⟩, ⟨183, 0, [⟨20, 1, false⟩]⟩, ⟨183, 1, [⟨21, 1, false⟩]⟩, ⟨183, 2, [⟨22, 1, false⟩]⟩, ⟨183, 3, [⟨23, 1, false⟩]⟩, ⟨60, 0, [⟨24, 1, false⟩]⟩, ⟨60, 1, [⟨25, 1, false⟩]⟩, ⟨60, 2, [⟨26, 1, false⟩]⟩, ⟨60, 3, [⟨27, 1, false⟩]⟩] 16 16 [],
  .prod false 7136 2240 2240,
  .loop [⟨255, 0, [⟨5, 1, false⟩, ⟨16, 2, true⟩, ⟨6, 1, false⟩, ⟨20, 2, false⟩]⟩, ⟨255, 1, [⟨0, 1, false⟩, ⟨1, 4, true⟩, ⟨21, 1, false⟩]⟩, ⟨255, 2, [⟨2, 1, false⟩]⟩, ⟨255, 3, []⟩, ⟨159, 0, [⟨0, 1, false⟩, ⟨1, 4, true⟩, ⟨21, 1, false⟩]⟩, ⟨159, 1, [⟨0, 1, false⟩, ⟨1, 4, true⟩, ⟨21, 1, false⟩]⟩, ⟨159, 2, [⟨4, 1, false⟩]⟩, ⟨159, 3, []⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨151, 0, [⟨4, 1, false⟩]⟩, ⟨151, 1, [⟨5, 1, false⟩]⟩, ⟨151, 2, [⟨6, 1, false⟩]⟩, ⟨151, 3, [⟨7, 1, false⟩]⟩, ⟨199, 0, [⟨8, 1, false⟩]⟩, ⟨199, 1, [⟨9, 1, false⟩]⟩, ⟨199, 2, [⟨10, 1, false⟩]⟩, ⟨199, 3, [⟨11, 1, false⟩]⟩, ⟨52, 0, [⟨12, 1, false⟩]⟩, ⟨52, 1, [⟨13, 1, false⟩]⟩, ⟨52, 2, [⟨14, 1, false⟩]⟩, ⟨52, 3, [⟨15, 1, false⟩]⟩, ⟨183, 0, [⟨16, 1, false⟩]⟩, ⟨183, 1, [⟨17, 1, false⟩]⟩, ⟨183, 2, [⟨18, 1, false⟩]⟩, ⟨183, 3, [⟨19, 1, false⟩]⟩, ⟨60, 0, [⟨20, 1, false⟩]⟩, ⟨60, 1, [⟨21, 1, false⟩]⟩, ⟨60, 2, [⟨22, 1, false⟩]⟩, ⟨60, 3, [⟨23, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [151, 183, 60, 102] [⟨255, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, false⟩], []]⟩,
    ⟨159, [[⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 0, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [151, 183, 60, 102] [⟨255, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, false⟩], []]⟩,
    ⟨159, [[⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 0, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [151, 183, 60, 102] [⟨255, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, false⟩], []]⟩,
    ⟨159, [[⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 0, 1, false⟩], []]⟩]),
  .lin [⟨255, 0, [⟨0, 1, false⟩]⟩, ⟨255, 1, [⟨1, 1, false⟩]⟩, ⟨255, 2, [⟨2, 1, false⟩]⟩, ⟨255, 3, [⟨3, 1, false⟩]⟩, ⟨159, 0, [⟨4, 1, false⟩]⟩, ⟨159, 1, [⟨5, 1, false⟩]⟩, ⟨159, 2, [⟨6, 1, false⟩]⟩, ⟨159, 3, [⟨7, 1, false⟩]⟩, ⟨102, 0, [⟨8, 1, false⟩]⟩, ⟨102, 1, [⟨9, 1, false⟩]⟩, ⟨102, 2, [⟨10, 1, false⟩]⟩, ⟨102, 3, [⟨11, 1, false⟩]⟩, ⟨151, 0, [⟨12, 1, false⟩]⟩, ⟨151, 1, [⟨13, 1, false⟩]⟩, ⟨151, 2, [⟨14, 1, false⟩]⟩, ⟨151, 3, [⟨15, 1, false⟩]⟩, ⟨199, 0, [⟨16, 1, false⟩]⟩, ⟨199, 1, [⟨17, 1, false⟩]⟩, ⟨199, 2, [⟨18, 1, false⟩]⟩, ⟨199, 3, [⟨19, 1, false⟩]⟩, ⟨52, 0, [⟨20, 1, false⟩]⟩, ⟨52, 1, [⟨21, 1, false⟩]⟩, ⟨52, 2, [⟨22, 1, false⟩]⟩, ⟨52, 3, [⟨23, 1, false⟩]⟩, ⟨183, 0, [⟨24, 1, false⟩]⟩, ⟨183, 1, [⟨25, 1, false⟩]⟩, ⟨183, 2, [⟨26, 1, false⟩]⟩, ⟨183, 3, [⟨27, 1, false⟩]⟩, ⟨60, 0, [⟨28, 1, false⟩]⟩, ⟨60, 1, [⟨29, 1, false⟩]⟩, ⟨60, 2, [⟨30, 1, false⟩]⟩, ⟨60, 3, [⟨31, 1, false⟩]⟩] 16 16 [],
  .prod false 7136 4064 4064,
  .loop [⟨255, 0, [⟨6, 1, false⟩]⟩, ⟨255, 1, [⟨20, 2, false⟩, ⟨10, 1, true⟩, ⟨24, 1, false⟩]⟩, ⟨255, 2, [⟨1, 1, false⟩]⟩, ⟨255, 3, [⟨19, 1, false⟩]⟩, ⟨52, 0, [⟨0, 1, false⟩, ⟨2, 4, false⟩]⟩, ⟨52, 1, [⟨0, 1, false⟩, ⟨2, 8, false⟩]⟩, ⟨52, 2, [⟨4, 1, false⟩, ⟨5, 4, true⟩, ⟨25, 1, false⟩]⟩, ⟨52, 3, [⟨1, 1, false⟩]⟩, ⟨159, 0, [⟨0, 1, false⟩]⟩, ⟨159, 1, [⟨1, 1, false⟩]⟩, ⟨159, 2, [⟨2, 1, false⟩]⟩, ⟨159, 3, [⟨3, 1, false⟩]⟩, ⟨199, 0, [⟨12, 1, false⟩]⟩, ⟨199, 1, [⟨13, 1, false⟩]⟩, ⟨199, 2, [⟨14, 1, false⟩]⟩, ⟨199, 3, [⟨15, 1, false⟩]⟩, ⟨183, 0, [⟨20, 1, false⟩]⟩, ⟨183, 1, [⟨21, 1, false⟩]⟩, ⟨183, 2, [⟨22, 1, false⟩]⟩, ⟨183, 3, [⟨23, 1, false⟩]⟩, ⟨60, 0, [⟨24, 1, false⟩]⟩, ⟨60, 1, [⟨25, 1, false⟩]⟩, ⟨60, 2, [⟨26, 1, false⟩]⟩, ⟨60, 3, [⟨27, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [102, 183, 151, 60, 159, 52] [⟨255, [[⟨0, 2, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
    ⟨52, [[⟨4, 0, 1, false⟩, ⟨4, 2, 4, false⟩], [⟨4, 0, 1, false⟩, ⟨4, 2, 8, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 4, true⟩, ⟨3, 1, 1, false⟩], [⟨4, 1, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [102, 183, 151, 60, 159, 52] [⟨255, [[⟨0, 2, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
    ⟨52, [[⟨4, 0, 1, false⟩, ⟨4, 2, 4, false⟩], [⟨4, 0, 1, false⟩, ⟨4, 2, 8, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 4, true⟩, ⟨3, 1, 1, false⟩], [⟨4, 1, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [102, 183, 151, 60, 159, 52] [⟨255, [[⟨0, 2, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
    ⟨52, [[⟨4, 0, 1, false⟩, ⟨4, 2, 4, false⟩], [⟨4, 0, 1, false⟩, ⟨4, 2, 8, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 4, true⟩, ⟨3, 1, 1, false⟩], [⟨4, 1, 1, false⟩]]⟩]),
  .lin [⟨255, 0, [⟨0, 1, false⟩]⟩, ⟨255, 1, [⟨1, 1, false⟩]⟩, ⟨255, 2, [⟨2, 1, false⟩]⟩, ⟨255, 3, [⟨3, 1, false⟩]⟩, ⟨52, 0, [⟨4, 1, false⟩]⟩, ⟨52, 1, [⟨5, 1, false⟩]⟩, ⟨52, 2, [⟨6, 1, false⟩]⟩, ⟨52, 3, [⟨7, 1, false⟩]⟩, ⟨159, 0, [⟨8, 1, false⟩]⟩, ⟨159, 1, [⟨9, 1, false⟩]⟩, ⟨159, 2, [⟨10, 1, false⟩]⟩, ⟨159, 3, [⟨11, 1, false⟩]⟩, ⟨199, 0, [⟨12, 1, false⟩]⟩, ⟨199, 1, [⟨13, 1, false⟩]⟩, ⟨199, 2, [⟨14, 1, false⟩]⟩, ⟨199, 3, [⟨15, 1, false⟩]⟩, ⟨183, 0, [⟨16, 1, false⟩]⟩, ⟨183, 1, [⟨17, 1, false⟩]⟩, ⟨183, 2, [⟨18, 1, false⟩]⟩, ⟨183, 3, [⟨19, 1, false⟩]⟩, ⟨60, 0, [⟨20, 1, false⟩]⟩, ⟨60, 1, [⟨21, 1, false⟩]⟩, ⟨60, 2, [⟨22, 1, false⟩]⟩, ⟨60, 3, [⟨23, 1, false⟩]⟩] 16 16 [],
  .prod false 7136 640 640,
  .loop [⟨255, 0, [⟨4, 1, false⟩, ⟨6, 4, false⟩]⟩, ⟨255, 1, [⟨13, 1, false⟩]⟩, ⟨255, 2, [⟨8, 1, false⟩]⟩, ⟨255, 3, [⟨10, 1, false⟩]⟩, ⟨183, 0, [⟨1, 2, false⟩, ⟨5, 1, false⟩]⟩, ⟨183, 1, [⟨2, 1, false⟩]⟩, ⟨183, 2, [⟨3, 1, false⟩]⟩, ⟨183, 3, [⟨3, 1, false⟩]⟩, ⟨52, 0, [⟨0, 1, false⟩]⟩, ⟨52, 1, [⟨1, 1, false⟩]⟩, ⟨52, 2, [⟨2, 1, false⟩]⟩, ⟨52, 3, [⟨3, 1, false⟩]⟩, ⟨199, 0, [⟨8, 1, false⟩]⟩, ⟨199, 1, [⟨9, 1, false⟩]⟩, ⟨199, 2, [⟨10, 1, false⟩]⟩, ⟨199, 3, [⟨11, 1, false⟩]⟩, ⟨60, 0, [⟨16, 1, false⟩]⟩, ⟨60, 1, [⟨17, 1, false⟩]⟩, ⟨60, 2, [⟨18, 1, false⟩]⟩, ⟨60, 3, [⟨19, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [159, 183, 199, 52] [⟨255, [[⟨0, 0, 1, false⟩, ⟨0, 2, 4, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨183, [[⟨3, 1, 2, false⟩, ⟨0, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [159, 183, 199, 52] [⟨255, [[⟨0, 0, 1, false⟩, ⟨0, 2, 4, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨183, [[⟨3, 1, 2, false⟩, ⟨0, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [159, 183, 199, 52] [⟨255, [[⟨0, 0, 1, false⟩, ⟨0, 2, 4, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨183, [[⟨3, 1, 2, false⟩, ⟨0, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩]),
  .lin [⟨255, 0, [⟨0, 1, false⟩]⟩, ⟨255, 1, [⟨1, 1, false⟩]⟩, ⟨255, 2, [⟨2, 1, false⟩]⟩, ⟨255, 3, [⟨3, 1, false⟩]⟩, ⟨183, 0, [⟨4, 1, false⟩]⟩, ⟨183, 1, [⟨5, 1, false⟩]⟩, ⟨183, 2, [⟨6, 1, false⟩]⟩, ⟨183, 3, [⟨7, 1, false⟩]⟩, ⟨52, 0, [⟨8, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩, ⟨52, 2, [⟨10, 1, false⟩]⟩, ⟨52, 3, [⟨11, 1, false⟩]⟩, ⟨199, 0, [⟨12, 1, false⟩]⟩, ⟨199, 1, [⟨13, 1, false⟩]⟩, ⟨199, 2, [⟨14, 1, false⟩]⟩, ⟨199, 3, [⟨15, 1, false⟩]⟩, ⟨60, 0, [⟨16, 1, false⟩]⟩, ⟨60, 1, [⟨17, 1, false⟩]⟩, ⟨60, 2, [⟨18, 1, false⟩]⟩, ⟨60, 3, [⟨19, 1, false⟩]⟩] 16 16 [],
  .prod false 7136 4832 4832,
  .loop [⟨199, 0, [⟨10, 1, false⟩]⟩, ⟨199, 1, [⟨11, 1, false⟩]⟩, ⟨199, 2, [⟨10, 1, false⟩]⟩, ⟨199, 3, [⟨11, 1, false⟩]⟩, ⟨52, 0, [⟨4, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩, ⟨52, 2, [⟨6, 1, false⟩]⟩, ⟨52, 3, [⟨7, 1, false⟩]⟩, ⟨183, 0, [⟨0, 1, false⟩]⟩, ⟨183, 1, [⟨1, 1, false⟩]⟩, ⟨183, 2, [⟨2, 1, false⟩]⟩, ⟨183, 3, [⟨3, 1, false⟩]⟩, ⟨60, 0, [⟨12, 1, false⟩]⟩, ⟨60, 1, [⟨13, 1, false⟩]⟩, ⟨60, 2, [⟨14, 1, false⟩]⟩, ⟨60, 3, [⟨15, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [52, 199] [⟨52, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨199, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [52, 199] [⟨52, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨199, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [52, 199] [⟨52, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨199, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩])]

def chIds : List Nat := [4, 5, 6, 7, 8]

def chS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩], [⟨6, 1, false⟩], [⟨7, 1, false⟩], [⟨8, 1, false⟩], [⟨9, 1, false⟩], [⟨10, 1, false⟩], [⟨11, 1, false⟩], [⟨12, 1, false⟩], [⟨13, 1, false⟩], [⟨14, 1, false⟩], [⟨15, 1, false⟩]]

def chS1 : List (List Tm) := [[⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨28, 1, false⟩], [⟨1, 1, false⟩], [⟨30, 1, false⟩], [⟨31, 1, false⟩], [⟨32, 1, false⟩], [⟨33, 1, false⟩], [⟨34, 1, false⟩], [⟨35, 1, false⟩], [⟨12, 1, false⟩], [⟨13, 1, false⟩], [⟨14, 1, false⟩], [⟨15, 1, false⟩]]

def chO : List (Nat × List Tm × List Tm) := [(16, [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨13, 1, false⟩], [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨13, 1, false⟩]),
  (17, [⟨1, 1, false⟩], [⟨9, 1, false⟩]),
  (18, [⟨5, 1, false⟩], [⟨9, 1, false⟩]),
  (19, [], []),
  (20, [⟨17, 1, false⟩, ⟨8, 2, true⟩, ⟨18, 1, false⟩, ⟨12, 2, false⟩], [⟨17, 1, false⟩, ⟨8, 2, true⟩, ⟨18, 1, false⟩, ⟨12, 2, false⟩]),
  (21, [⟨16, 1, false⟩], [⟨11, 1, false⟩, ⟨10, 2, false⟩, ⟨4, 8, false⟩]),
  (22, [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨13, 1, false⟩], [⟨8, 2, false⟩, ⟨18, 1, true⟩, ⟨12, 1, false⟩]),
  (23, [], []),
  (24, [⟨17, 1, false⟩, ⟨8, 2, true⟩, ⟨18, 1, false⟩, ⟨12, 2, false⟩], [⟨20, 1, false⟩, ⟨21, 4, true⟩, ⟨13, 1, false⟩]),
  (25, [⟨20, 1, false⟩, ⟨21, 4, true⟩, ⟨13, 1, false⟩], [⟨20, 1, false⟩, ⟨21, 4, true⟩, ⟨13, 1, false⟩]),
  (26, [⟨22, 1, false⟩], [⟨16, 1, false⟩]),
  (27, [], []),
  (28, [⟨22, 1, false⟩], [⟨24, 1, false⟩, ⟨26, 4, false⟩]),
  (29, [⟨8, 2, false⟩, ⟨18, 1, true⟩, ⟨12, 1, false⟩], [⟨24, 1, false⟩, ⟨26, 8, false⟩]),
  (30, [⟨25, 1, false⟩], [⟨20, 1, false⟩, ⟨21, 4, true⟩, ⟨13, 1, false⟩]),
  (31, [⟨7, 1, false⟩], [⟨25, 1, false⟩]),
  (32, [⟨24, 1, false⟩, ⟨26, 4, false⟩], [⟨29, 2, false⟩, ⟨25, 1, false⟩]),
  (33, [⟨9, 1, false⟩], [⟨30, 1, false⟩]),
  (34, [⟨0, 1, false⟩], [⟨31, 1, false⟩]),
  (35, [⟨2, 1, false⟩], [⟨31, 1, false⟩])]

theorem ch_eq : (steps bodySteps).inlineAll = seqCL sqrNI mulNI chL := by kernel_rfl

theorem ch_run : RunL parCh 8 7 14 0 64 zN chK chL chK :=
  .of_fast (by decide) (by decide +kernel)

theorem ch_num : numbered (chL.map BlkL.blk) chIds = true := by decide +kernel

theorem ch_sym : symRun chS0 (chL.map BlkL.blk) chIds = chS1 := by decide +kernel

theorem ch_obl : oblig chS0 (chL.map BlkL.blk) chIds = chO := by decide +kernel

/-- A column, run: from the elements `chK` with the atoms' values to the same elements with the column's values. -/
theorem ch_ok (env : Nat → Fin Spec.P384.p) (hok : ∀ q ∈ chO, env q.1 = evF env q.2.1 * evF env q.2.2) {s : State}
    (hc : Ctx parCh s) (hk : KOk kFix s) (hH : HoldsS U 0 8 s chK fun i => evF env (chS0.getD i [])) :
    WP isa (seqCL sqrNI mulNI chL) s fun t => VsL parCh s t ∧ Ctx parCh t ∧ KOk kFix t ∧
      HoldsS U 0 8 t chK fun i => evF env (chS1.getD i []) :=
  WP.mono (run_okL parL_Ch (by decide) (by decide) prodsCh ch_run hc hk hH fun i _ => by
    rw [seqX_sym env (chL.map BlkL.blk) chS0 chIds ch_num (by rw [ch_obl]; exact hok), ch_sym])
    fun _ ⟨v, c, k, H⟩ => ⟨v, c, k, H⟩

end VG.Proof.Fe48.X86_64.P384C6
