module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfData
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: kernel checks of half of the parts, which build in parallel with the others

/-!
# The P-521 comb's tree in a half of eight lanes: its parts' checks (1 of 2)

Each part's blocks run from its elements to the next part's (`h_run…`), number its products (`h_num…`), and give
the next part's combinations (`h_sym…`) and its products' atoms (`h_obl…`). Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Half

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W VG.Proof.Fe48.X86_64.P521HalfW

theorem h_run0 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK0 hL0 hK1 := by decide +kernel

theorem h_num0 : numbered (hL0.flatMap BlkW.blks) hI0 = true := by decide +kernel

theorem h_sym0 : symRun hS0 (hL0.flatMap BlkW.blks) hI0 = hS1 := by decide +kernel

theorem h_obl0 : oblig hS0 (hL0.flatMap BlkW.blks) hI0 = hO0 := by decide +kernel

theorem h_run1 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK1 hL1 hK2 := by decide +kernel

theorem h_num1 : numbered (hL1.flatMap BlkW.blks) hI1 = true := by decide +kernel

theorem h_sym1 : symRun hS1 (hL1.flatMap BlkW.blks) hI1 = hS2 := by decide +kernel

theorem h_obl1 : oblig hS1 (hL1.flatMap BlkW.blks) hI1 = hO1 := by decide +kernel

theorem h_run2 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK2 hL2 hE2 := by decide +kernel

theorem h_num2 : numbered (hL2.flatMap BlkW.blks) hI2 = true := by decide +kernel

theorem h_sym2 : symRun hS2 (hL2.flatMap BlkW.blks) hI2 = hT2 := by decide +kernel

theorem h_obl2 : oblig hS2 (hL2.flatMap BlkW.blks) hI2 = hO2 := by decide +kernel

theorem h_run3 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK3 hL3 hK4 := by decide +kernel

theorem h_num3 : numbered (hL3.flatMap BlkW.blks) hI3 = true := by decide +kernel

theorem h_sym3 : symRun hS3 (hL3.flatMap BlkW.blks) hI3 = hS4 := by decide +kernel

theorem h_obl3 : oblig hS3 (hL3.flatMap BlkW.blks) hI3 = hO3 := by decide +kernel

theorem h_run4 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK4 hL4 hE4 := by decide +kernel

theorem h_num4 : numbered (hL4.flatMap BlkW.blks) hI4 = true := by decide +kernel

theorem h_sym4 : symRun hS4 (hL4.flatMap BlkW.blks) hI4 = hT4 := by decide +kernel

theorem h_obl4 : oblig hS4 (hL4.flatMap BlkW.blks) hI4 = hO4 := by decide +kernel

theorem h_run5 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK5 hL5 hK6 := by decide +kernel

theorem h_num5 : numbered (hL5.flatMap BlkW.blks) hI5 = true := by decide +kernel

theorem h_sym5 : symRun hS5 (hL5.flatMap BlkW.blks) hI5 = hS6 := by decide +kernel

theorem h_obl5 : oblig hS5 (hL5.flatMap BlkW.blks) hI5 = hO5 := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Half
