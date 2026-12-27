module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeData
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: kernel checks of a third of the parts, which build in parallel with the others

/-!
# The P-521 comb of four lanes: its parts' checks (2 of 3)

Each part's blocks run from its elements to the next part's (`tr_run…`), number its products (`tr_num…`), and give
the next part's combinations (`tr_sym…`) and its products' atoms (`tr_obl…`). Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tree

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W

theorem tr_runA9 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA9 trLA9 trKAe := by decide +kernel

theorem tr_numA9 : numbered (trLA9.flatMap BlkW.blks) trIA9 = true := by decide +kernel

theorem tr_symA9 : symRun trSA9 (trLA9.flatMap BlkW.blks) trIA9 = trSAe := by decide +kernel

theorem tr_oblA9 : oblig trSA9 (trLA9.flatMap BlkW.blks) trIA9 = trOA9 := by decide +kernel

theorem tr_runB0 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB0 trLB0 trKB1 := by decide +kernel

theorem tr_numB0 : numbered (trLB0.flatMap BlkW.blks) trIB0 = true := by decide +kernel

theorem tr_symB0 : symRun trSB0 (trLB0.flatMap BlkW.blks) trIB0 = trSB1 := by decide +kernel

theorem tr_oblB0 : oblig trSB0 (trLB0.flatMap BlkW.blks) trIB0 = trOB0 := by decide +kernel

theorem tr_runB1 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB1 trLB1 trKB2 := by decide +kernel

theorem tr_numB1 : numbered (trLB1.flatMap BlkW.blks) trIB1 = true := by decide +kernel

theorem tr_symB1 : symRun trSB1 (trLB1.flatMap BlkW.blks) trIB1 = trSB2 := by decide +kernel

theorem tr_oblB1 : oblig trSB1 (trLB1.flatMap BlkW.blks) trIB1 = trOB1 := by decide +kernel

theorem tr_runB2 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB2 trLB2 trKB3 := by decide +kernel

theorem tr_numB2 : numbered (trLB2.flatMap BlkW.blks) trIB2 = true := by decide +kernel

theorem tr_symB2 : symRun trSB2 (trLB2.flatMap BlkW.blks) trIB2 = trSB3 := by decide +kernel

theorem tr_oblB2 : oblig trSB2 (trLB2.flatMap BlkW.blks) trIB2 = trOB2 := by decide +kernel

theorem tr_runB3 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB3 trLB3 trKB4 := by decide +kernel

theorem tr_numB3 : numbered (trLB3.flatMap BlkW.blks) trIB3 = true := by decide +kernel

theorem tr_symB3 : symRun trSB3 (trLB3.flatMap BlkW.blks) trIB3 = trSB4 := by decide +kernel

theorem tr_oblB3 : oblig trSB3 (trLB3.flatMap BlkW.blks) trIB3 = trOB3 := by decide +kernel

theorem tr_runB4 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB4 trLB4 trKB5 := by decide +kernel

theorem tr_numB4 : numbered (trLB4.flatMap BlkW.blks) trIB4 = true := by decide +kernel

theorem tr_symB4 : symRun trSB4 (trLB4.flatMap BlkW.blks) trIB4 = trSB5 := by decide +kernel

theorem tr_oblB4 : oblig trSB4 (trLB4.flatMap BlkW.blks) trIB4 = trOB4 := by decide +kernel

theorem tr_runB5 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB5 trLB5 trKB6 := by decide +kernel

theorem tr_numB5 : numbered (trLB5.flatMap BlkW.blks) trIB5 = true := by decide +kernel

theorem tr_symB5 : symRun trSB5 (trLB5.flatMap BlkW.blks) trIB5 = trSB6 := by decide +kernel

theorem tr_oblB5 : oblig trSB5 (trLB5.flatMap BlkW.blks) trIB5 = trOB5 := by decide +kernel

theorem tr_runB6 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB6 trLB6 trKB7 := by decide +kernel

theorem tr_numB6 : numbered (trLB6.flatMap BlkW.blks) trIB6 = true := by decide +kernel

theorem tr_symB6 : symRun trSB6 (trLB6.flatMap BlkW.blks) trIB6 = trSB7 := by decide +kernel

theorem tr_oblB6 : oblig trSB6 (trLB6.flatMap BlkW.blks) trIB6 = trOB6 := by decide +kernel

theorem tr_runB7 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKB7 trLB7 trKB8 := by decide +kernel

theorem tr_numB7 : numbered (trLB7.flatMap BlkW.blks) trIB7 = true := by decide +kernel

theorem tr_symB7 : symRun trSB7 (trLB7.flatMap BlkW.blks) trIB7 = trSB8 := by decide +kernel

theorem tr_oblB7 : oblig trSB7 (trLB7.flatMap BlkW.blks) trIB7 = trOB7 := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Tree
