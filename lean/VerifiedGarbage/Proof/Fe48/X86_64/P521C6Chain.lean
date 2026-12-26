module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Proof.Fe48.X86_64.FldW
public import VerifiedGarbage.Proof.Fe48.X86_64.FldSym
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's chain step is a program of checked blocks

One column of the chain (`P521C6.bodySteps`), from the elements `chK` (the table entry `T`, `R`'s lanes `R5` and
`R4`, the constants) back to the same elements: its blocks (`chL`) are checked (`ch_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64
open VG.Spec.P521 (p)

deriving instance DecidableEq for Tm

/-- What a column writes: its slots and the products' own part. -/
def zCh : List (Nat × Nat) := [(4736, 800), (6592, 352), (6944, 352), (9408, 352), (10464, 352), (11168, 352), (12224, 352),
  (15040, 352)]

noncomputable def parCh : Par := { parW with zs := zCh }

theorem parCh_sub : SubZ zCh zK := by decide

theorem prodsCh : ProdsW parCh p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parCh_sub

theorem parL_Ch : ParL parCh := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def chK : List EntS := [⟨414, 0, 16777217, 0⟩, ⟨414, 1, 134217728, 0⟩, ⟨414, 2, 16777217, 0⟩, ⟨414, 3, 134217728, 0⟩, ⟨238, 0, 16777217, 0⟩, ⟨238, 1, 134217728, 0⟩, ⟨238, 2, 16777217, 0⟩, ⟨238, 3, 16777217, 0⟩, ⟨326, 0, 16777217, 0⟩, ⟨326, 1, 16777217, 0⟩, ⟨326, 2, 16777217, 0⟩, ⟨326, 3, 16777217, 0⟩, ⟨147, 0, 16777216, -16777215⟩, ⟨147, 1, 134217728, -134217727⟩, ⟨147, 2, 1073741824, -1073741823⟩, ⟨147, 3, 1, 0⟩]

def chL : List BlkW := [
  .loop [⟨249, 0, [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨12, 6, false⟩]⟩, ⟨249, 1, [⟨1, 1, false⟩]⟩, ⟨249, 2, [⟨5, 1, false⟩]⟩, ⟨249, 3, []⟩, ⟨502, 0, [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨12, 6, false⟩]⟩, ⟨502, 1, [⟨9, 1, false⟩]⟩, ⟨502, 2, [⟨9, 1, false⟩]⟩, ⟨502, 3, []⟩, ⟨414, 0, [⟨0, 1, false⟩]⟩, ⟨414, 1, [⟨1, 1, false⟩]⟩, ⟨414, 2, [⟨2, 1, false⟩]⟩, ⟨414, 3, [⟨3, 1, false⟩]⟩, ⟨238, 0, [⟨4, 1, false⟩]⟩, ⟨238, 1, [⟨5, 1, false⟩]⟩, ⟨238, 2, [⟨6, 1, false⟩]⟩, ⟨238, 3, [⟨7, 1, false⟩]⟩, ⟨326, 0, [⟨8, 1, false⟩]⟩, ⟨326, 1, [⟨9, 1, false⟩]⟩, ⟨326, 2, [⟨10, 1, false⟩]⟩, ⟨326, 3, [⟨11, 1, false⟩]⟩, ⟨147, 0, [⟨12, 1, false⟩]⟩, ⟨147, 1, [⟨13, 1, false⟩]⟩, ⟨147, 2, [⟨14, 1, false⟩]⟩, ⟨147, 3, [⟨15, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [326, 238, 147, 414] [⟨249, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 0, 6, false⟩], [⟨3, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩,
    ⟨502, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 0, 6, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [326, 238, 147, 414] [⟨249, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 0, 6, false⟩], [⟨3, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩,
    ⟨502, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 0, 6, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [326, 238, 147, 414] [⟨249, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 0, 6, false⟩], [⟨3, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩,
    ⟨502, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 0, 6, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩]),
  .lin [⟨502, 0, [⟨4, 1, false⟩]⟩, ⟨502, 1, [⟨5, 1, false⟩]⟩, ⟨502, 2, [⟨6, 1, false⟩]⟩, ⟨502, 3, [⟨7, 1, false⟩]⟩, ⟨249, 0, [⟨0, 1, false⟩]⟩, ⟨249, 1, [⟨1, 1, false⟩]⟩, ⟨249, 2, [⟨2, 1, false⟩]⟩, ⟨249, 3, [⟨3, 1, false⟩]⟩, ⟨414, 0, [⟨8, 1, false⟩]⟩, ⟨414, 1, [⟨9, 1, false⟩]⟩, ⟨414, 2, [⟨10, 1, false⟩]⟩, ⟨414, 3, [⟨11, 1, false⟩]⟩, ⟨238, 0, [⟨12, 1, false⟩]⟩, ⟨238, 1, [⟨13, 1, false⟩]⟩, ⟨238, 2, [⟨14, 1, false⟩]⟩, ⟨238, 3, [⟨15, 1, false⟩]⟩, ⟨326, 0, [⟨16, 1, false⟩]⟩, ⟨326, 1, [⟨17, 1, false⟩]⟩, ⟨326, 2, [⟨18, 1, false⟩]⟩, ⟨326, 3, [⟨19, 1, false⟩]⟩, ⟨147, 0, [⟨20, 1, false⟩]⟩, ⟨147, 1, [⟨21, 1, false⟩]⟩, ⟨147, 2, [⟨22, 1, false⟩]⟩, ⟨147, 3, [⟨23, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 15040 6944 15040,
  .loop [⟨249, 0, [⟨1, 1, false⟩, ⟨12, 2, true⟩, ⟨2, 1, false⟩, ⟨16, 3, false⟩]⟩, ⟨249, 1, [⟨0, 1, false⟩]⟩, ⟨249, 2, [⟨15, 1, false⟩, ⟨14, 1, true⟩, ⟨8, 4, true⟩, ⟨16, 6, false⟩]⟩, ⟨249, 3, []⟩, ⟨381, 0, [⟨1, 1, false⟩, ⟨12, 2, true⟩, ⟨2, 1, false⟩, ⟨16, 3, false⟩]⟩, ⟨381, 1, [⟨15, 1, false⟩, ⟨14, 2, false⟩, ⟨8, 8, false⟩]⟩, ⟨381, 2, [⟨12, 2, false⟩, ⟨2, 1, true⟩, ⟨16, 2, false⟩]⟩, ⟨381, 3, []⟩, ⟨502, 0, [⟨0, 1, false⟩]⟩, ⟨502, 1, [⟨1, 1, false⟩]⟩, ⟨502, 2, [⟨2, 1, false⟩]⟩, ⟨502, 3, [⟨3, 1, false⟩]⟩, ⟨414, 0, [⟨4, 1, false⟩]⟩, ⟨414, 1, [⟨5, 1, false⟩]⟩, ⟨414, 2, [⟨6, 1, false⟩]⟩, ⟨414, 3, [⟨7, 1, false⟩]⟩, ⟨238, 0, [⟨8, 1, false⟩]⟩, ⟨238, 1, [⟨9, 1, false⟩]⟩, ⟨238, 2, [⟨10, 1, false⟩]⟩, ⟨238, 3, [⟨11, 1, false⟩]⟩, ⟨326, 0, [⟨12, 1, false⟩]⟩, ⟨326, 1, [⟨13, 1, false⟩]⟩, ⟨326, 2, [⟨14, 1, false⟩]⟩, ⟨326, 3, [⟨15, 1, false⟩]⟩, ⟨147, 0, [⟨16, 1, false⟩]⟩, ⟨147, 1, [⟨17, 1, false⟩]⟩, ⟨147, 2, [⟨18, 1, false⟩]⟩, ⟨147, 3, [⟨19, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [502, 326, 147, 238] [⟨249, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨3, 0, 4, true⟩, ⟨2, 0, 6, false⟩], []]⟩,
    ⟨381, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 2, false⟩, ⟨3, 0, 8, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 2, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [502, 326, 147, 238] [⟨249, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨3, 0, 4, true⟩, ⟨2, 0, 6, false⟩], []]⟩,
    ⟨381, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 2, false⟩, ⟨3, 0, 8, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 2, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [502, 326, 147, 238] [⟨249, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨3, 0, 4, true⟩, ⟨2, 0, 6, false⟩], []]⟩,
    ⟨381, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 2, false⟩, ⟨3, 0, 8, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 2, false⟩], []]⟩]),
  .lin [⟨249, 0, [⟨0, 1, false⟩]⟩, ⟨249, 1, [⟨1, 1, false⟩]⟩, ⟨249, 2, [⟨2, 1, false⟩]⟩, ⟨249, 3, [⟨3, 1, false⟩]⟩, ⟨381, 0, [⟨4, 1, false⟩]⟩, ⟨381, 1, [⟨5, 1, false⟩]⟩, ⟨381, 2, [⟨6, 1, false⟩]⟩, ⟨381, 3, [⟨7, 1, false⟩]⟩, ⟨502, 0, [⟨8, 1, false⟩]⟩, ⟨502, 1, [⟨9, 1, false⟩]⟩, ⟨502, 2, [⟨10, 1, false⟩]⟩, ⟨502, 3, [⟨11, 1, false⟩]⟩, ⟨414, 0, [⟨12, 1, false⟩]⟩, ⟨414, 1, [⟨13, 1, false⟩]⟩, ⟨414, 2, [⟨14, 1, false⟩]⟩, ⟨414, 3, [⟨15, 1, false⟩]⟩, ⟨238, 0, [⟨16, 1, false⟩]⟩, ⟨238, 1, [⟨17, 1, false⟩]⟩, ⟨238, 2, [⟨18, 1, false⟩]⟩, ⟨238, 3, [⟨19, 1, false⟩]⟩, ⟨326, 0, [⟨20, 1, false⟩]⟩, ⟨326, 1, [⟨21, 1, false⟩]⟩, ⟨326, 2, [⟨22, 1, false⟩]⟩, ⟨326, 3, [⟨23, 1, false⟩]⟩, ⟨147, 0, [⟨24, 1, false⟩]⟩, ⟨147, 1, [⟨25, 1, false⟩]⟩, ⟨147, 2, [⟨26, 1, false⟩]⟩, ⟨147, 3, [⟨27, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 6944 11168 11168,
  .loop [⟨249, 0, [⟨5, 1, false⟩, ⟨16, 2, true⟩, ⟨6, 1, false⟩, ⟨20, 3, false⟩]⟩, ⟨249, 1, [⟨0, 1, false⟩, ⟨1, 4, true⟩, ⟨20, 5, false⟩]⟩, ⟨249, 2, [⟨2, 1, false⟩]⟩, ⟨249, 3, []⟩, ⟨359, 0, [⟨0, 1, false⟩, ⟨1, 4, true⟩, ⟨20, 5, false⟩]⟩, ⟨359, 1, [⟨0, 1, false⟩, ⟨1, 4, true⟩, ⟨20, 5, false⟩]⟩, ⟨359, 2, [⟨4, 1, false⟩]⟩, ⟨359, 3, []⟩, ⟨381, 0, [⟨0, 1, false⟩]⟩, ⟨381, 1, [⟨1, 1, false⟩]⟩, ⟨381, 2, [⟨2, 1, false⟩]⟩, ⟨381, 3, [⟨3, 1, false⟩]⟩, ⟨502, 0, [⟨4, 1, false⟩]⟩, ⟨502, 1, [⟨5, 1, false⟩]⟩, ⟨502, 2, [⟨6, 1, false⟩]⟩, ⟨502, 3, [⟨7, 1, false⟩]⟩, ⟨414, 0, [⟨8, 1, false⟩]⟩, ⟨414, 1, [⟨9, 1, false⟩]⟩, ⟨414, 2, [⟨10, 1, false⟩]⟩, ⟨414, 3, [⟨11, 1, false⟩]⟩, ⟨238, 0, [⟨12, 1, false⟩]⟩, ⟨238, 1, [⟨13, 1, false⟩]⟩, ⟨238, 2, [⟨14, 1, false⟩]⟩, ⟨238, 3, [⟨15, 1, false⟩]⟩, ⟨326, 0, [⟨16, 1, false⟩]⟩, ⟨326, 1, [⟨17, 1, false⟩]⟩, ⟨326, 2, [⟨18, 1, false⟩]⟩, ⟨326, 3, [⟨19, 1, false⟩]⟩, ⟨147, 0, [⟨20, 1, false⟩]⟩, ⟨147, 1, [⟨21, 1, false⟩]⟩, ⟨147, 2, [⟨22, 1, false⟩]⟩, ⟨147, 3, [⟨23, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [502, 326, 147, 381] [⟨249, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 2, 1, false⟩], []]⟩,
    ⟨359, [[⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨0, 0, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [502, 326, 147, 381] [⟨249, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 2, 1, false⟩], []]⟩,
    ⟨359, [[⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨0, 0, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [502, 326, 147, 381] [⟨249, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 2, 1, false⟩], []]⟩,
    ⟨359, [[⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨0, 0, 1, false⟩], []]⟩]),
  .lin [⟨249, 0, [⟨0, 1, false⟩]⟩, ⟨249, 1, [⟨1, 1, false⟩]⟩, ⟨249, 2, [⟨2, 1, false⟩]⟩, ⟨249, 3, [⟨3, 1, false⟩]⟩, ⟨359, 0, [⟨4, 1, false⟩]⟩, ⟨359, 1, [⟨5, 1, false⟩]⟩, ⟨359, 2, [⟨6, 1, false⟩]⟩, ⟨359, 3, [⟨7, 1, false⟩]⟩, ⟨381, 0, [⟨8, 1, false⟩]⟩, ⟨381, 1, [⟨9, 1, false⟩]⟩, ⟨381, 2, [⟨10, 1, false⟩]⟩, ⟨381, 3, [⟨11, 1, false⟩]⟩, ⟨502, 0, [⟨12, 1, false⟩]⟩, ⟨502, 1, [⟨13, 1, false⟩]⟩, ⟨502, 2, [⟨14, 1, false⟩]⟩, ⟨502, 3, [⟨15, 1, false⟩]⟩, ⟨414, 0, [⟨16, 1, false⟩]⟩, ⟨414, 1, [⟨17, 1, false⟩]⟩, ⟨414, 2, [⟨18, 1, false⟩]⟩, ⟨414, 3, [⟨19, 1, false⟩]⟩, ⟨238, 0, [⟨20, 1, false⟩]⟩, ⟨238, 1, [⟨21, 1, false⟩]⟩, ⟨238, 2, [⟨22, 1, false⟩]⟩, ⟨238, 3, [⟨23, 1, false⟩]⟩, ⟨326, 0, [⟨24, 1, false⟩]⟩, ⟨326, 1, [⟨25, 1, false⟩]⟩, ⟨326, 2, [⟨26, 1, false⟩]⟩, ⟨326, 3, [⟨27, 1, false⟩]⟩, ⟨147, 0, [⟨28, 1, false⟩]⟩, ⟨147, 1, [⟨29, 1, false⟩]⟩, ⟨147, 2, [⟨30, 1, false⟩]⟩, ⟨147, 3, [⟨31, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 6944 10464 10464,
  .loop [⟨249, 0, [⟨6, 1, false⟩]⟩, ⟨249, 1, [⟨20, 2, false⟩, ⟨10, 1, true⟩, ⟨24, 2, false⟩]⟩, ⟨249, 2, [⟨1, 1, false⟩]⟩, ⟨249, 3, [⟨19, 1, false⟩]⟩, ⟨238, 0, [⟨0, 1, false⟩, ⟨2, 4, false⟩]⟩, ⟨238, 1, [⟨0, 1, false⟩, ⟨2, 8, false⟩]⟩, ⟨238, 2, [⟨4, 1, false⟩, ⟨5, 4, true⟩, ⟨24, 5, false⟩]⟩, ⟨238, 3, [⟨1, 1, false⟩]⟩, ⟨359, 0, [⟨0, 1, false⟩]⟩, ⟨359, 1, [⟨1, 1, false⟩]⟩, ⟨359, 2, [⟨2, 1, false⟩]⟩, ⟨359, 3, [⟨3, 1, false⟩]⟩, ⟨414, 0, [⟨12, 1, false⟩]⟩, ⟨414, 1, [⟨13, 1, false⟩]⟩, ⟨414, 2, [⟨14, 1, false⟩]⟩, ⟨414, 3, [⟨15, 1, false⟩]⟩, ⟨326, 0, [⟨20, 1, false⟩]⟩, ⟨326, 1, [⟨21, 1, false⟩]⟩, ⟨326, 2, [⟨22, 1, false⟩]⟩, ⟨326, 3, [⟨23, 1, false⟩]⟩, ⟨147, 0, [⟨24, 1, false⟩]⟩, ⟨147, 1, [⟨25, 1, false⟩]⟩, ⟨147, 2, [⟨26, 1, false⟩]⟩, ⟨147, 3, [⟨27, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [381, 326, 502, 147, 359, 238] [⟨249, [[⟨0, 2, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨4, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
    ⟨238, [[⟨4, 0, 1, false⟩, ⟨4, 2, 4, false⟩], [⟨4, 0, 1, false⟩, ⟨4, 2, 8, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 4, true⟩, ⟨3, 0, 5, false⟩], [⟨4, 1, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [381, 326, 502, 147, 359, 238] [⟨249, [[⟨0, 2, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨4, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
    ⟨238, [[⟨4, 0, 1, false⟩, ⟨4, 2, 4, false⟩], [⟨4, 0, 1, false⟩, ⟨4, 2, 8, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 4, true⟩, ⟨3, 0, 5, false⟩], [⟨4, 1, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [381, 326, 502, 147, 359, 238] [⟨249, [[⟨0, 2, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨4, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
    ⟨238, [[⟨4, 0, 1, false⟩, ⟨4, 2, 4, false⟩], [⟨4, 0, 1, false⟩, ⟨4, 2, 8, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 4, true⟩, ⟨3, 0, 5, false⟩], [⟨4, 1, 1, false⟩]]⟩]),
  .lin [⟨249, 0, [⟨0, 1, false⟩]⟩, ⟨249, 1, [⟨1, 1, false⟩]⟩, ⟨249, 2, [⟨2, 1, false⟩]⟩, ⟨249, 3, [⟨3, 1, false⟩]⟩, ⟨238, 0, [⟨4, 1, false⟩]⟩, ⟨238, 1, [⟨5, 1, false⟩]⟩, ⟨238, 2, [⟨6, 1, false⟩]⟩, ⟨238, 3, [⟨7, 1, false⟩]⟩, ⟨359, 0, [⟨8, 1, false⟩]⟩, ⟨359, 1, [⟨9, 1, false⟩]⟩, ⟨359, 2, [⟨10, 1, false⟩]⟩, ⟨359, 3, [⟨11, 1, false⟩]⟩, ⟨414, 0, [⟨12, 1, false⟩]⟩, ⟨414, 1, [⟨13, 1, false⟩]⟩, ⟨414, 2, [⟨14, 1, false⟩]⟩, ⟨414, 3, [⟨15, 1, false⟩]⟩, ⟨326, 0, [⟨16, 1, false⟩]⟩, ⟨326, 1, [⟨17, 1, false⟩]⟩, ⟨326, 2, [⟨18, 1, false⟩]⟩, ⟨326, 3, [⟨19, 1, false⟩]⟩, ⟨147, 0, [⟨20, 1, false⟩]⟩, ⟨147, 1, [⟨21, 1, false⟩]⟩, ⟨147, 2, [⟨22, 1, false⟩]⟩, ⟨147, 3, [⟨23, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 6944 6592 6592,
  .loop [⟨249, 0, [⟨4, 1, false⟩, ⟨6, 4, false⟩]⟩, ⟨249, 1, [⟨13, 1, false⟩]⟩, ⟨249, 2, [⟨8, 1, false⟩]⟩, ⟨249, 3, [⟨10, 1, false⟩]⟩, ⟨326, 0, [⟨1, 2, false⟩, ⟨5, 1, false⟩]⟩, ⟨326, 1, [⟨2, 1, false⟩]⟩, ⟨326, 2, [⟨3, 1, false⟩]⟩, ⟨326, 3, [⟨3, 1, false⟩]⟩, ⟨238, 0, [⟨0, 1, false⟩]⟩, ⟨238, 1, [⟨1, 1, false⟩]⟩, ⟨238, 2, [⟨2, 1, false⟩]⟩, ⟨238, 3, [⟨3, 1, false⟩]⟩, ⟨414, 0, [⟨8, 1, false⟩]⟩, ⟨414, 1, [⟨9, 1, false⟩]⟩, ⟨414, 2, [⟨10, 1, false⟩]⟩, ⟨414, 3, [⟨11, 1, false⟩]⟩, ⟨147, 0, [⟨16, 1, false⟩]⟩, ⟨147, 1, [⟨17, 1, false⟩]⟩, ⟨147, 2, [⟨18, 1, false⟩]⟩, ⟨147, 3, [⟨19, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [359, 326, 414, 238] [⟨249, [[⟨0, 0, 1, false⟩, ⟨0, 2, 4, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨326, [[⟨3, 1, 2, false⟩, ⟨0, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [359, 326, 414, 238] [⟨249, [[⟨0, 0, 1, false⟩, ⟨0, 2, 4, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨326, [[⟨3, 1, 2, false⟩, ⟨0, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [359, 326, 414, 238] [⟨249, [[⟨0, 0, 1, false⟩, ⟨0, 2, 4, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨326, [[⟨3, 1, 2, false⟩, ⟨0, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩]),
  .lin [⟨326, 0, [⟨4, 1, false⟩]⟩, ⟨326, 1, [⟨5, 1, false⟩]⟩, ⟨326, 2, [⟨6, 1, false⟩]⟩, ⟨326, 3, [⟨7, 1, false⟩]⟩, ⟨249, 0, [⟨0, 1, false⟩]⟩, ⟨249, 1, [⟨1, 1, false⟩]⟩, ⟨249, 2, [⟨2, 1, false⟩]⟩, ⟨249, 3, [⟨3, 1, false⟩]⟩, ⟨238, 0, [⟨8, 1, false⟩]⟩, ⟨238, 1, [⟨9, 1, false⟩]⟩, ⟨238, 2, [⟨10, 1, false⟩]⟩, ⟨238, 3, [⟨11, 1, false⟩]⟩, ⟨414, 0, [⟨12, 1, false⟩]⟩, ⟨414, 1, [⟨13, 1, false⟩]⟩, ⟨414, 2, [⟨14, 1, false⟩]⟩, ⟨414, 3, [⟨15, 1, false⟩]⟩, ⟨147, 0, [⟨16, 1, false⟩]⟩, ⟨147, 1, [⟨17, 1, false⟩]⟩, ⟨147, 2, [⟨18, 1, false⟩]⟩, ⟨147, 3, [⟨19, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 9408 6944 9408,
  .loop [⟨414, 0, [⟨10, 1, false⟩]⟩, ⟨414, 1, [⟨11, 1, false⟩]⟩, ⟨414, 2, [⟨10, 1, false⟩]⟩, ⟨414, 3, [⟨11, 1, false⟩]⟩, ⟨238, 0, [⟨4, 1, false⟩]⟩, ⟨238, 1, [⟨9, 1, false⟩]⟩, ⟨238, 2, [⟨6, 1, false⟩]⟩, ⟨238, 3, [⟨7, 1, false⟩]⟩, ⟨326, 0, [⟨0, 1, false⟩]⟩, ⟨326, 1, [⟨1, 1, false⟩]⟩, ⟨326, 2, [⟨2, 1, false⟩]⟩, ⟨326, 3, [⟨3, 1, false⟩]⟩, ⟨147, 0, [⟨12, 1, false⟩]⟩, ⟨147, 1, [⟨13, 1, false⟩]⟩, ⟨147, 2, [⟨14, 1, false⟩]⟩, ⟨147, 3, [⟨15, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [238, 414] [⟨238, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨414, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [238, 414] [⟨238, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨414, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [238, 414] [⟨238, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨414, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩])]

def chIds : List Nat := [4, 5, 6, 7, 8]

def chS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩], [⟨6, 1, false⟩], [⟨7, 1, false⟩], [⟨8, 1, false⟩], [⟨9, 1, false⟩], [⟨10, 1, false⟩], [⟨11, 1, false⟩], [⟨12, 1, false⟩], [⟨13, 1, false⟩], [⟨14, 1, false⟩], [⟨15, 1, false⟩]]

theorem ch_eq : (steps bodySteps).inlineAll = seqCW (.block carA) mlW chL := by kernel_rfl

theorem ch_run : RunW parCh Ya Yb Yc Yo (2 ^ 39 - 1) zK chK chL chK := by decide +kernel

theorem ch_num : numbered (chL.flatMap BlkW.blks) chIds = true := by decide +kernel

def chS1 : List (List Tm) := [[⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨28, 1, false⟩], [⟨1, 1, false⟩], [⟨30, 1, false⟩], [⟨31, 1, false⟩], [⟨32, 1, false⟩], [⟨33, 1, false⟩], [⟨34, 1, false⟩], [⟨35, 1, false⟩], [⟨12, 1, false⟩], [⟨13, 1, false⟩], [⟨14, 1, false⟩], [⟨15, 1, false⟩]]

def chO : List (Nat × List Tm × List Tm) := [(16, [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨12, 6, false⟩], [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨12, 6, false⟩]),
  (17, [⟨9, 1, false⟩], [⟨1, 1, false⟩]),
  (18, [⟨9, 1, false⟩], [⟨5, 1, false⟩]),
  (19, [], []),
  (20, [⟨17, 1, false⟩, ⟨8, 2, true⟩, ⟨18, 1, false⟩, ⟨12, 3, false⟩], [⟨17, 1, false⟩, ⟨8, 2, true⟩, ⟨18, 1, false⟩, ⟨12, 3, false⟩]),
  (21, [⟨16, 1, false⟩], [⟨11, 1, false⟩, ⟨10, 2, false⟩, ⟨4, 8, false⟩]),
  (22, [⟨11, 1, false⟩, ⟨10, 1, true⟩, ⟨4, 4, true⟩, ⟨12, 6, false⟩], [⟨8, 2, false⟩, ⟨18, 1, true⟩, ⟨12, 2, false⟩]),
  (23, [], []),
  (24, [⟨17, 1, false⟩, ⟨8, 2, true⟩, ⟨18, 1, false⟩, ⟨12, 3, false⟩], [⟨20, 1, false⟩, ⟨21, 4, true⟩, ⟨12, 5, false⟩]),
  (25, [⟨20, 1, false⟩, ⟨21, 4, true⟩, ⟨12, 5, false⟩], [⟨20, 1, false⟩, ⟨21, 4, true⟩, ⟨12, 5, false⟩]),
  (26, [⟨22, 1, false⟩], [⟨16, 1, false⟩]),
  (27, [], []),
  (28, [⟨22, 1, false⟩], [⟨24, 1, false⟩, ⟨26, 4, false⟩]),
  (29, [⟨8, 2, false⟩, ⟨18, 1, true⟩, ⟨12, 2, false⟩], [⟨24, 1, false⟩, ⟨26, 8, false⟩]),
  (30, [⟨25, 1, false⟩], [⟨20, 1, false⟩, ⟨21, 4, true⟩, ⟨12, 5, false⟩]),
  (31, [⟨7, 1, false⟩], [⟨25, 1, false⟩]),
  (32, [⟨29, 2, false⟩, ⟨25, 1, false⟩], [⟨24, 1, false⟩, ⟨26, 4, false⟩]),
  (33, [⟨30, 1, false⟩], [⟨9, 1, false⟩]),
  (34, [⟨31, 1, false⟩], [⟨0, 1, false⟩]),
  (35, [⟨31, 1, false⟩], [⟨2, 1, false⟩])]

theorem ch_sym : symRun chS0 (chL.flatMap BlkW.blks) chIds = chS1 := by decide +kernel

theorem ch_obl : oblig chS0 (chL.flatMap BlkW.blks) chIds = chO := by decide +kernel

theorem hX39 : ∀ j < 11, (2 ^ 39 - 1) * UW j < 2 ^ 63 := by decide +kernel

/-- A column, run: from the elements `chK` with the atoms' values to the same elements with the column's values. -/
theorem ch_ok (env : Nat → Fin p) (hok : ∀ q ∈ chO, env q.1 = evF env q.2.1 * evF env q.2.2) {s : State}
    (hc : Ctx parCh s) (hk : KOk kFix s) (hH : HoldsW UW 0 11 s chK fun i => evF env (chS0.getD i [])) :
    WP isa (seqCW (.block carA) mlW chL) s fun t => VsL parCh s t ∧ Ctx parCh t ∧ KOk kFix t ∧
      HoldsW UW 0 11 t chK fun i => evF env (chS1.getD i []) :=
  run_okW parL_Ch hX39 (by decide) prodsCh ch_run hc hk hH fun i _ => by
    rw [seqX_sym env (chL.flatMap BlkW.blks) chS0 chIds ch_num (by rw [ch_obl]; exact hok), ch_sym]

end VG.Proof.Fe48.X86_64.P521C6
