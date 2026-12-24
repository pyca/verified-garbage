module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainInit
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Chain
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the chain's proof is split in a chain of modules, so that a change rebuilds only the modules after it

/-!
# P-384 on x86-64 with AVX512_IFMA: the chain's start is a program of checked blocks

`iniCode` (`Impl/Fe48/X86_64/P384ChainInit.lean`) is checked (`ini_run0`) from the column (`iK0`) to the elements a
window starts with (`P384Chain.wK0`); its values are linear combinations of atoms (`FldSym.lean`), the inputs and the
products, which `iVal` names.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384ChainInit

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Proof.Fe48.X86_64.P384Chain (parW)
open VG.Impl.Fe48.X86_64.P384ChainInit VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

/-- The chain's start's inputs: the column, and the other lanes of the tables' scale. -/
structure IniIn (m : Nat) where
  xc : Fin m
  nc : Fin m
  zc : Fin m
  U0 : Fin m
  U2 : Fin m
  U3 : Fin m

def io0 : List Out := [⟨0, 0, [⟨2, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, []⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨2, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩]⟩, ⟨8, 2, []⟩, ⟨8, 3, []⟩, ⟨68, 3, [⟨0, 1, false⟩]⟩, ⟨84, 3, [⟨1, 1, false⟩]⟩, ⟨92, 3, [⟨2, 1, false⟩]⟩, ⟨60, 0, [⟨3, 1, false⟩]⟩, ⟨60, 2, [⟨4, 1, false⟩]⟩, ⟨60, 3, [⟨5, 1, false⟩]⟩, ⟨52, 0, [⟨6, 1, false⟩]⟩, ⟨52, 1, [⟨7, 1, false⟩]⟩, ⟨52, 2, [⟨8, 1, false⟩]⟩, ⟨52, 3, [⟨9, 1, false⟩]⟩]

def io1 : List Out := [⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨4, 1, false⟩, ⟨0, 1, true⟩, ⟨12, 1, false⟩]⟩, ⟨0, 3, [⟨0, 1, false⟩]⟩, ⟨8, 0, [⟨0, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩]⟩, ⟨8, 2, [⟨4, 1, false⟩, ⟨0, 1, false⟩]⟩, ⟨8, 3, [⟨0, 1, false⟩]⟩, ⟨68, 3, [⟨4, 1, false⟩]⟩, ⟨84, 3, [⟨5, 1, false⟩]⟩, ⟨92, 3, [⟨6, 1, false⟩]⟩, ⟨60, 0, [⟨7, 1, false⟩]⟩, ⟨60, 2, [⟨8, 1, false⟩]⟩, ⟨60, 3, [⟨9, 1, false⟩]⟩, ⟨52, 0, [⟨10, 1, false⟩]⟩, ⟨52, 1, [⟨11, 1, false⟩]⟩, ⟨52, 2, [⟨12, 1, false⟩]⟩, ⟨52, 3, [⟨13, 1, false⟩]⟩]

def io2 : List Out := [⟨0, 0, [⟨3, 1, false⟩]⟩, ⟨0, 1, []⟩, ⟨0, 2, []⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨2, 1, false⟩]⟩, ⟨8, 1, []⟩, ⟨8, 2, []⟩, ⟨8, 3, []⟩, ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩, ⟨68, 3, [⟨4, 1, false⟩]⟩, ⟨84, 3, [⟨5, 1, false⟩]⟩, ⟨92, 3, [⟨6, 1, false⟩]⟩, ⟨60, 0, [⟨7, 1, false⟩]⟩, ⟨60, 2, [⟨8, 1, false⟩]⟩, ⟨60, 3, [⟨9, 1, false⟩]⟩, ⟨52, 0, [⟨10, 1, false⟩]⟩, ⟨52, 1, [⟨11, 1, false⟩]⟩, ⟨52, 2, [⟨12, 1, false⟩]⟩, ⟨52, 3, [⟨13, 1, false⟩]⟩]

def io3 : List Out := [⟨150, 0, [⟨4, 1, false⟩]⟩, ⟨150, 1, [⟨5, 1, false⟩]⟩, ⟨150, 2, [⟨10, 1, false⟩]⟩, ⟨150, 3, [⟨0, 3, false⟩]⟩, ⟨68, 3, [⟨8, 1, false⟩]⟩, ⟨84, 3, [⟨9, 1, false⟩]⟩, ⟨92, 3, [⟨10, 1, false⟩]⟩, ⟨60, 0, [⟨11, 1, false⟩]⟩, ⟨60, 1, [⟨10, 1, false⟩]⟩, ⟨60, 2, [⟨12, 1, false⟩]⟩, ⟨60, 3, [⟨13, 1, false⟩]⟩, ⟨52, 0, [⟨14, 1, false⟩]⟩, ⟨52, 1, [⟨15, 1, false⟩]⟩, ⟨52, 2, [⟨16, 1, false⟩]⟩, ⟨52, 3, [⟨17, 1, false⟩]⟩]

def iL0 : List BlkL := [.gen io0 iIn0 iOut0,
  .prod false 0 0 0,
  .gen io1 iIn1 iOut1,
  .prod false 0 0 0,
  .gen io2 iIn2 iOut2,
  .prod false 0 0 0,
  .gen io3 iIn3 iOut3]

def iIds0 : List Nat := [10, 11, 12]

def iK0 : List EntS := [⟨68, 3, 3, 0⟩, ⟨84, 3, 2, 0⟩, ⟨92, 3, 1, 0⟩, ⟨60, 0, 1, 0⟩, ⟨60, 2, 1, 0⟩, ⟨60, 3, 1, 0⟩, ⟨52, 0, 8, -7⟩, ⟨52, 1, 8, -7⟩, ⟨52, 2, 8, -7⟩, ⟨52, 3, 8, -7⟩]

def iS0 : List (List Tm) := [[⟨3, 1, false⟩], [⟨7, 1, false⟩], [⟨11, 1, false⟩], [⟨12, 1, false⟩], [⟨18, 1, false⟩], [⟨23, 1, false⟩], [⟨24, 1, false⟩], [⟨29, 1, false⟩], [⟨34, 1, false⟩], [⟨39, 1, false⟩]]

def iS1 : List (List Tm) := [[⟨44, 1, false⟩], [⟨45, 1, false⟩], [⟨11, 1, false⟩], [⟨48, 3, false⟩], [⟨3, 1, false⟩], [⟨7, 1, false⟩], [⟨11, 1, false⟩], [⟨12, 1, false⟩], [⟨11, 1, false⟩], [⟨18, 1, false⟩], [⟨23, 1, false⟩], [⟨24, 1, false⟩], [⟨29, 1, false⟩], [⟨34, 1, false⟩], [⟨39, 1, false⟩]]

section
variable {m : Nat} [NeZero m]

def iL_Ho (I : IniIn m) : Fin m := (I.zc)

def iL_Co (I : IniIn m) : Fin m := (I.zc)

def iP_ZZ0 (I : IniIn m) : Fin m := (I.zc) * (I.zc)

def iP_a (I : IniIn m) : Fin m := (I.nc) * (I.zc)

def iP_Xp (I : IniIn m) : Fin m := (I.xc) * (iP_ZZ0 I)

def iP_Np (I : IniIn m) : Fin m := (iP_a I) * (iP_ZZ0 I)

def iP_Lr (I : IniIn m) : Fin m := (I.xc - iP_ZZ0 I) * (I.xc + iP_ZZ0 I)

def iP_Z4 (I : IniIn m) : Fin m := (iP_ZZ0 I) * (iP_ZZ0 I)

def iL_Xo (I : IniIn m) : Fin m := (iP_Xp I)

def iL_No (I : IniIn m) : Fin m := (iP_Np I)

def iP_Lp (I : IniIn m) : Fin m := (iP_Z4 I) * (iP_Lr I)

def iL_Lo (I : IniIn m) : Fin m := (Fin.ofNat m 3 * iP_Lp I)

/-- The atoms' values: inputs and biases (`0`), then the products of each round. -/
def iVal (I : IniIn m) : Nat → Nat → Fin m
  | 0, _ => I.xc
  | 1, _ => I.nc
  | 2, _ => I.zc
  | 3, _ => I.U0
  | 4, _ => I.U2
  | 5, _ => I.U3
  | 10, 0 => iP_ZZ0 I
  | 10, 1 => iP_a I
  | 11, 0 => iP_Xp I
  | 11, 1 => iP_Np I
  | 11, 2 => iP_Lr I
  | 11, 3 => iP_Z4 I
  | 12, 0 => iP_Lp I
  | _, _ => 0

/-- The values of the atoms, by number: atom `4a + p` is `a`\'s in lane `p`. -/
def iEnv (I : IniIn m) (a : Nat) : Fin m := iVal I (a / 4) (a % 4)

def iO0 : List (Nat × List Tm × List Tm) := [(40, [⟨11, 1, false⟩], [⟨11, 1, false⟩]), (41, [⟨7, 1, false⟩], [⟨11, 1, false⟩]), (42, [], []), (43, [], []), (44, [⟨3, 1, false⟩], [⟨40, 1, false⟩]), (45, [⟨41, 1, false⟩], [⟨40, 1, false⟩]), (46, [⟨3, 1, false⟩, ⟨40, 1, true⟩, ⟨34, 1, false⟩], [⟨3, 1, false⟩, ⟨40, 1, false⟩]), (47, [⟨40, 1, false⟩], [⟨40, 1, false⟩]), (48, [⟨47, 1, false⟩], [⟨46, 1, false⟩]), (49, [], []), (50, [], []), (51, [], [])]

theorem iob_ZZ0 (I : IniIn m) : iEnv I 40 = evF (iEnv I) [⟨11, 1, false⟩] * evF (iEnv I) [⟨11, 1, false⟩] := by
  simp only [iEnv, iVal, evF, iP_ZZ0, Bool.cond_false, fin1]
  grind

theorem iob_a (I : IniIn m) : iEnv I 41 = evF (iEnv I) [⟨7, 1, false⟩] * evF (iEnv I) [⟨11, 1, false⟩] := by
  simp only [iEnv, iVal, evF, iP_a, Bool.cond_false, fin1]
  grind

theorem iob_dummy0_2 (I : IniIn m) : iEnv I 42 = evF (iEnv I) [] * evF (iEnv I) [] := by
  simp only [iEnv, iVal, evF]
  grind

theorem iob_dummy0_3 (I : IniIn m) : iEnv I 43 = evF (iEnv I) [] * evF (iEnv I) [] := by
  simp only [iEnv, iVal, evF]
  grind

theorem iob_Xp (I : IniIn m) : iEnv I 44 = evF (iEnv I) [⟨3, 1, false⟩] * evF (iEnv I) [⟨40, 1, false⟩] := by
  simp only [iEnv, iVal, evF, iP_Xp, Bool.cond_false, fin1]
  grind

theorem iob_Np (I : IniIn m) : iEnv I 45 = evF (iEnv I) [⟨41, 1, false⟩] * evF (iEnv I) [⟨40, 1, false⟩] := by
  simp only [iEnv, iVal, evF, iP_Np, Bool.cond_false, fin1]
  grind

theorem iob_Lr (I : IniIn m) : iEnv I 46 = evF (iEnv I) [⟨3, 1, false⟩, ⟨40, 1, true⟩, ⟨34, 1, false⟩] * evF (iEnv I) [⟨3, 1, false⟩, ⟨40, 1, false⟩] := by
  simp only [iEnv, iVal, evF, iP_Lr, Bool.cond_true, Bool.cond_false, fin1]
  grind

theorem iob_Z4 (I : IniIn m) : iEnv I 47 = evF (iEnv I) [⟨40, 1, false⟩] * evF (iEnv I) [⟨40, 1, false⟩] := by
  simp only [iEnv, iVal, evF, iP_Z4, Bool.cond_false, fin1]
  grind

theorem iob_Lp (I : IniIn m) : iEnv I 48 = evF (iEnv I) [⟨47, 1, false⟩] * evF (iEnv I) [⟨46, 1, false⟩] := by
  simp only [iEnv, iVal, evF, iP_Lp, Bool.cond_false, fin1]
  grind

theorem iob_dummy2_1 (I : IniIn m) : iEnv I 49 = evF (iEnv I) [] * evF (iEnv I) [] := by
  simp only [iEnv, iVal, evF]
  grind

theorem iob_dummy2_2 (I : IniIn m) : iEnv I 50 = evF (iEnv I) [] * evF (iEnv I) [] := by
  simp only [iEnv, iVal, evF]
  grind

theorem iob_dummy2_3 (I : IniIn m) : iEnv I 51 = evF (iEnv I) [] * evF (iEnv I) [] := by
  simp only [iEnv, iVal, evF]
  grind

theorem ini_ok0 (I : IniIn m) : ∀ q ∈ iO0, iEnv I q.1 = evF (iEnv I) q.2.1 * evF (iEnv I) q.2.2 := by
  intro q hq
  simp only [iO0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iob_ZZ0 I, iob_a I, iob_dummy0_2 I, iob_dummy0_3 I, iob_Xp I, iob_Np I, iob_Lr I, iob_Z4 I, iob_Lp I, iob_dummy2_1 I, iob_dummy2_2 I, iob_dummy2_3 I]

end

theorem ini_run0 : RunL parW 8 7 14 0 16 zN iK0 iL0 P384Chain.wK0 := by decide +kernel

theorem ini_num0 : numbered (iL0.map BlkL.blk) iIds0 = true := by decide +kernel

theorem ini_sym0 : symRun iS0 (iL0.map BlkL.blk) iIds0 = iS1 := by decide +kernel

theorem ini_obl0 : oblig iS0 (iL0.map BlkL.blk) iIds0 = iO0 := by decide +kernel

end VG.Proof.Fe48.X86_64.P384ChainInit
