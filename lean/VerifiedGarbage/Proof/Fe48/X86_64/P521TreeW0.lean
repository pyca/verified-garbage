module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeData
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: kernel checks of a third of the parts, which build in parallel with the others

/-!
# The P-521 comb of four lanes: its parts' checks (1 of 3)

Each part's blocks run from its elements to the next part's (`tr_run…`), number its products (`tr_num…`), and give
the next part's combinations (`tr_sym…`) and its products' atoms (`tr_obl…`). Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tree

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W

theorem tr_runA0 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA0 trLA0 trKA1 := by decide +kernel

theorem tr_numA0 : numbered (trLA0.flatMap BlkW.blks) trIA0 = true := by decide +kernel

theorem tr_symA0 : symRun trSA0 (trLA0.flatMap BlkW.blks) trIA0 = trSA1 := by decide +kernel

theorem tr_oblA0 : oblig trSA0 (trLA0.flatMap BlkW.blks) trIA0 = trOA0 := by decide +kernel

theorem tr_runA1 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA1 trLA1 trKA2 := by decide +kernel

theorem tr_numA1 : numbered (trLA1.flatMap BlkW.blks) trIA1 = true := by decide +kernel

theorem tr_symA1 : symRun trSA1 (trLA1.flatMap BlkW.blks) trIA1 = trSA2 := by decide +kernel

theorem tr_oblA1 : oblig trSA1 (trLA1.flatMap BlkW.blks) trIA1 = trOA1 := by decide +kernel

theorem tr_runA2 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA2 trLA2 trKA3 := by decide +kernel

theorem tr_numA2 : numbered (trLA2.flatMap BlkW.blks) trIA2 = true := by decide +kernel

theorem tr_symA2 : symRun trSA2 (trLA2.flatMap BlkW.blks) trIA2 = trSA3 := by decide +kernel

theorem tr_oblA2 : oblig trSA2 (trLA2.flatMap BlkW.blks) trIA2 = trOA2 := by decide +kernel

theorem tr_runA3 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA3 trLA3 trKA4 := by decide +kernel

theorem tr_numA3 : numbered (trLA3.flatMap BlkW.blks) trIA3 = true := by decide +kernel

theorem tr_symA3 : symRun trSA3 (trLA3.flatMap BlkW.blks) trIA3 = trSA4 := by decide +kernel

theorem tr_oblA3 : oblig trSA3 (trLA3.flatMap BlkW.blks) trIA3 = trOA3 := by decide +kernel

theorem tr_runA4 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA4 trLA4 trKA5 := by decide +kernel

theorem tr_numA4 : numbered (trLA4.flatMap BlkW.blks) trIA4 = true := by decide +kernel

theorem tr_symA4 : symRun trSA4 (trLA4.flatMap BlkW.blks) trIA4 = trSA5 := by decide +kernel

theorem tr_oblA4 : oblig trSA4 (trLA4.flatMap BlkW.blks) trIA4 = trOA4 := by decide +kernel

theorem tr_runA5 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA5 trLA5 trKA6 := by decide +kernel

theorem tr_numA5 : numbered (trLA5.flatMap BlkW.blks) trIA5 = true := by decide +kernel

theorem tr_symA5 : symRun trSA5 (trLA5.flatMap BlkW.blks) trIA5 = trSA6 := by decide +kernel

theorem tr_oblA5 : oblig trSA5 (trLA5.flatMap BlkW.blks) trIA5 = trOA5 := by decide +kernel

theorem tr_runA6 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA6 trLA6 trKA7 := by decide +kernel

theorem tr_numA6 : numbered (trLA6.flatMap BlkW.blks) trIA6 = true := by decide +kernel

theorem tr_symA6 : symRun trSA6 (trLA6.flatMap BlkW.blks) trIA6 = trSA7 := by decide +kernel

theorem tr_oblA6 : oblig trSA6 (trLA6.flatMap BlkW.blks) trIA6 = trOA6 := by decide +kernel

theorem tr_runA7 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA7 trLA7 trKA8 := by decide +kernel

theorem tr_numA7 : numbered (trLA7.flatMap BlkW.blks) trIA7 = true := by decide +kernel

theorem tr_symA7 : symRun trSA7 (trLA7.flatMap BlkW.blks) trIA7 = trSA8 := by decide +kernel

theorem tr_oblA7 : oblig trSA7 (trLA7.flatMap BlkW.blks) trIA7 = trOA7 := by decide +kernel

theorem tr_runA8 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK trKA8 trLA8 trKA9 := by decide +kernel

theorem tr_numA8 : numbered (trLA8.flatMap BlkW.blks) trIA8 = true := by decide +kernel

theorem tr_symA8 : symRun trSA8 (trLA8.flatMap BlkW.blks) trIA8 = trSA9 := by decide +kernel

theorem tr_oblA8 : oblig trSA8 (trLA8.flatMap BlkW.blks) trIA8 = trOA8 := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Tree
