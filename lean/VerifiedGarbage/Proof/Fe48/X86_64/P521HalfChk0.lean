module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfData
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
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

kernel_fn hL0, hL1, hL2, hL3, hL4, hL5

theorem h_run0 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK0 hL0 hK1 := runBW_iff.1 (by lit_decide)

theorem h_sym0 : symOk hS1 (hL0.flatMap BlkW.blks) hS0 hI0 hO0 = true := by decide +kernel

theorem h_run1 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK1 hL1 hK2 := runBW_iff.1 (by lit_decide)

theorem h_sym1 : symOk hS2 (hL1.flatMap BlkW.blks) hS1 hI1 hO1 = true := by decide +kernel

theorem h_run2 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK2 hL2 hE2 := runBW_iff.1 (by lit_decide)

theorem h_sym2 : symOk hT2 (hL2.flatMap BlkW.blks) hS2 hI2 hO2 = true := by decide +kernel

theorem h_run3 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK3 hL3 hK4 := runBW_iff.1 (by lit_decide)

theorem h_sym3 : symOk hS4 (hL3.flatMap BlkW.blks) hS3 hI3 hO3 = true := by decide +kernel

theorem h_run4 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK4 hL4 hE4 := runBW_iff.1 (by lit_decide)

theorem h_sym4 : symOk hT4 (hL4.flatMap BlkW.blks) hS4 hI4 hO4 = true := by decide +kernel

theorem h_run5 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK5 hL5 hK6 := runBW_iff.1 (by lit_decide)

theorem h_sym5 : symOk hS6 (hL5.flatMap BlkW.blks) hS5 hI5 hO5 = true := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Half
