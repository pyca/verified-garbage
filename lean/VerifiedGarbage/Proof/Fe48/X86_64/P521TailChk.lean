module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TailData
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: kernel checks of the parts, which build in parallel with the comb's other checks

/-!
# The P-521 comb's last four-lane statements: their parts' checks

Each part's blocks run from its elements to the next part's (`h_run…`), number its products (`h_num…`), and give
the next part's combinations (`h_sym…`) and its products' atoms (`h_obl…`). Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tail

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Proof.Fe48.X86_64.P521Tree (parTr)

theorem h_run0 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK0 hL0 hK1 := by decide +kernel

theorem h_num0 : numbered (hL0.flatMap BlkW.blks) hI0 = true := by decide +kernel

theorem h_sym0 : symRun hS0 (hL0.flatMap BlkW.blks) hI0 = hS1 := by decide +kernel

theorem h_obl0 : oblig hS0 (hL0.flatMap BlkW.blks) hI0 = hO0 := by decide +kernel

theorem h_run1 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK1 hL1 hK2 := by decide +kernel

theorem h_num1 : numbered (hL1.flatMap BlkW.blks) hI1 = true := by decide +kernel

theorem h_sym1 : symRun hS1 (hL1.flatMap BlkW.blks) hI1 = hS2 := by decide +kernel

theorem h_obl1 : oblig hS1 (hL1.flatMap BlkW.blks) hI1 = hO1 := by decide +kernel

theorem h_run2 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK2 hL2 hK3 := by decide +kernel

theorem h_num2 : numbered (hL2.flatMap BlkW.blks) hI2 = true := by decide +kernel

theorem h_sym2 : symRun hS2 (hL2.flatMap BlkW.blks) hI2 = hS3 := by decide +kernel

theorem h_obl2 : oblig hS2 (hL2.flatMap BlkW.blks) hI2 = hO2 := by decide +kernel

theorem h_run3 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK3 hL3 hK4 := by decide +kernel

theorem h_num3 : numbered (hL3.flatMap BlkW.blks) hI3 = true := by decide +kernel

theorem h_sym3 : symRun hS3 (hL3.flatMap BlkW.blks) hI3 = hS4 := by decide +kernel

theorem h_obl3 : oblig hS3 (hL3.flatMap BlkW.blks) hI3 = hO3 := by decide +kernel

theorem h_run4 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK4 hL4 hK5 := by decide +kernel

theorem h_num4 : numbered (hL4.flatMap BlkW.blks) hI4 = true := by decide +kernel

theorem h_sym4 : symRun hS4 (hL4.flatMap BlkW.blks) hI4 = hS5 := by decide +kernel

theorem h_obl4 : oblig hS4 (hL4.flatMap BlkW.blks) hI4 = hO4 := by decide +kernel

theorem h_run5 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK5 hL5 hK6 := by decide +kernel

theorem h_num5 : numbered (hL5.flatMap BlkW.blks) hI5 = true := by decide +kernel

theorem h_sym5 : symRun hS5 (hL5.flatMap BlkW.blks) hI5 = hS6 := by decide +kernel

theorem h_obl5 : oblig hS5 (hL5.flatMap BlkW.blks) hI5 = hO5 := by decide +kernel

theorem h_run6 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK6 hL6 hK7 := by decide +kernel

theorem h_num6 : numbered (hL6.flatMap BlkW.blks) hI6 = true := by decide +kernel

theorem h_sym6 : symRun hS6 (hL6.flatMap BlkW.blks) hI6 = hS7 := by decide +kernel

theorem h_obl6 : oblig hS6 (hL6.flatMap BlkW.blks) hI6 = hO6 := by decide +kernel

theorem h_run7 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK7 hL7 hK8 := by decide +kernel

theorem h_num7 : numbered (hL7.flatMap BlkW.blks) hI7 = true := by decide +kernel

theorem h_sym7 : symRun hS7 (hL7.flatMap BlkW.blks) hI7 = hS8 := by decide +kernel

theorem h_obl7 : oblig hS7 (hL7.flatMap BlkW.blks) hI7 = hO7 := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Tail
