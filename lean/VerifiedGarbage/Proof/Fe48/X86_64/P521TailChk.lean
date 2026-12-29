module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TailData
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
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

kernel_fn hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9

theorem h_run0 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK0 hL0 hK1 := runBW_iff.1 (by lit_decide)

theorem h_sym0 : symOk hS1 (hL0.flatMap BlkW.blks) hS0 hI0 hO0 = true := by decide +kernel

theorem h_run1 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK1 hL1 hK2 := runBW_iff.1 (by lit_decide)

theorem h_sym1 : symOk hS2 (hL1.flatMap BlkW.blks) hS1 hI1 hO1 = true := by decide +kernel

theorem h_run2 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK2 hL2 hK3 := runBW_iff.1 (by lit_decide)

theorem h_sym2 : symOk hS3 (hL2.flatMap BlkW.blks) hS2 hI2 hO2 = true := by decide +kernel

theorem h_run3 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK3 hL3 hK4 := runBW_iff.1 (by lit_decide)

theorem h_sym3 : symOk hS4 (hL3.flatMap BlkW.blks) hS3 hI3 hO3 = true := by decide +kernel

theorem h_run4 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK4 hL4 hK5 := runBW_iff.1 (by lit_decide)

theorem h_sym4 : symOk hS5 (hL4.flatMap BlkW.blks) hS4 hI4 hO4 = true := by decide +kernel

theorem h_run5 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK5 hL5 hK6 := runBW_iff.1 (by lit_decide)

theorem h_sym5 : symOk hS6 (hL5.flatMap BlkW.blks) hS5 hI5 hO5 = true := by decide +kernel

theorem h_run6 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK6 hL6 hK7 := runBW_iff.1 (by lit_decide)

theorem h_sym6 : symOk hS7 (hL6.flatMap BlkW.blks) hS6 hI6 hO6 = true := by decide +kernel

theorem h_run7 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK7 hL7 hK8 := runBW_iff.1 (by lit_decide)

theorem h_sym7 : symOk hS8 (hL7.flatMap BlkW.blks) hS7 hI7 hO7 = true := by decide +kernel

theorem h_run8 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK8 hL8 hK9 := runBW_iff.1 (by lit_decide)

theorem h_sym8 : symOk hS9 (hL8.flatMap BlkW.blks) hS8 hI8 hO8 = true := by decide +kernel

theorem h_run9 : RunW parTr Ya Yb Yc Yo (2 ^ 39 - 1) zK hK9 hL9 hK10 := runBW_iff.1 (by lit_decide)

theorem h_sym9 : symOk hS10 (hL9.flatMap BlkW.blks) hS9 hI9 hO9 = true := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Tail
