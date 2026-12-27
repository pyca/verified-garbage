module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeData
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: kernel checks of a third of the parts, which build in parallel with the others

/-!
# The P-521 comb of four lanes: its parts' checks (3 of 3)

Each part's blocks run from its elements to the next part's (`tr_run…`), number its products (`tr_num…`), and give
the next part's combinations (`tr_sym…`) and its products' atoms (`tr_obl…`). Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tree

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W

theorem tr_runB8 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB8 trLB8 trKB9 := by decide +kernel

theorem tr_numB8 : numbered (trLB8.flatMap BlkW.blks) trIB8 = true := by decide +kernel

theorem tr_symB8 : symRun trSB8 (trLB8.flatMap BlkW.blks) trIB8 = trSB9 := by decide +kernel

theorem tr_oblB8 : oblig trSB8 (trLB8.flatMap BlkW.blks) trIB8 = trOB8 := by decide +kernel

theorem tr_runB9 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB9 trLB9 trKB10 := by decide +kernel

theorem tr_numB9 : numbered (trLB9.flatMap BlkW.blks) trIB9 = true := by decide +kernel

theorem tr_symB9 : symRun trSB9 (trLB9.flatMap BlkW.blks) trIB9 = trSB10 := by decide +kernel

theorem tr_oblB9 : oblig trSB9 (trLB9.flatMap BlkW.blks) trIB9 = trOB9 := by decide +kernel

theorem tr_runB10 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB10 trLB10 trKB11 := by decide +kernel

theorem tr_numB10 : numbered (trLB10.flatMap BlkW.blks) trIB10 = true := by decide +kernel

theorem tr_symB10 : symRun trSB10 (trLB10.flatMap BlkW.blks) trIB10 = trSB11 := by decide +kernel

theorem tr_oblB10 : oblig trSB10 (trLB10.flatMap BlkW.blks) trIB10 = trOB10 := by decide +kernel

theorem tr_runB11 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB11 trLB11 trKB12 := by decide +kernel

theorem tr_numB11 : numbered (trLB11.flatMap BlkW.blks) trIB11 = true := by decide +kernel

theorem tr_symB11 : symRun trSB11 (trLB11.flatMap BlkW.blks) trIB11 = trSB12 := by decide +kernel

theorem tr_oblB11 : oblig trSB11 (trLB11.flatMap BlkW.blks) trIB11 = trOB11 := by decide +kernel

theorem tr_runB12 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB12 trLB12 trKB13 := by decide +kernel

theorem tr_numB12 : numbered (trLB12.flatMap BlkW.blks) trIB12 = true := by decide +kernel

theorem tr_symB12 : symRun trSB12 (trLB12.flatMap BlkW.blks) trIB12 = trSB13 := by decide +kernel

theorem tr_oblB12 : oblig trSB12 (trLB12.flatMap BlkW.blks) trIB12 = trOB12 := by decide +kernel

theorem tr_runB13 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB13 trLB13 trKB14 := by decide +kernel

theorem tr_numB13 : numbered (trLB13.flatMap BlkW.blks) trIB13 = true := by decide +kernel

theorem tr_symB13 : symRun trSB13 (trLB13.flatMap BlkW.blks) trIB13 = trSB14 := by decide +kernel

theorem tr_oblB13 : oblig trSB13 (trLB13.flatMap BlkW.blks) trIB13 = trOB13 := by decide +kernel

theorem tr_runB14 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB14 trLB14 trKB15 := by decide +kernel

theorem tr_numB14 : numbered (trLB14.flatMap BlkW.blks) trIB14 = true := by decide +kernel

theorem tr_symB14 : symRun trSB14 (trLB14.flatMap BlkW.blks) trIB14 = trSB15 := by decide +kernel

theorem tr_oblB14 : oblig trSB14 (trLB14.flatMap BlkW.blks) trIB14 = trOB14 := by decide +kernel

theorem tr_runB15 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB15 trLB15 trKB16 := by decide +kernel

theorem tr_numB15 : numbered (trLB15.flatMap BlkW.blks) trIB15 = true := by decide +kernel

theorem tr_symB15 : symRun trSB15 (trLB15.flatMap BlkW.blks) trIB15 = trSB16 := by decide +kernel

theorem tr_oblB15 : oblig trSB15 (trLB15.flatMap BlkW.blks) trIB15 = trOB15 := by decide +kernel

theorem tr_runB16 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB16 trLB16 trKBe := by decide +kernel

theorem tr_numB16 : numbered (trLB16.flatMap BlkW.blks) trIB16 = true := by decide +kernel

theorem tr_symB16 : symRun trSB16 (trLB16.flatMap BlkW.blks) trIB16 = trSBe := by decide +kernel

theorem tr_oblB16 : oblig trSB16 (trLB16.flatMap BlkW.blks) trIB16 = trOB16 := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Tree
