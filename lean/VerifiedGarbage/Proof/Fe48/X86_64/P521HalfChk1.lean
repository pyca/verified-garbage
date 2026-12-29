module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfData
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import all Init.Data.Nat.Bitwise.Basic

-- separate module: kernel checks of half of the parts, which build in parallel with the others

/-!
# The P-521 comb's tree in a half of eight lanes: its parts' checks (2 of 2)

Each part's blocks run from its elements to the next part's (`h_run…`), number its products (`h_num…`), and give
the next part's combinations (`h_sym…`) and its products' atoms (`h_obl…`). Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Half

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W VG.Proof.Fe48.X86_64.P521HalfW

kernel_fn hL6, hL7, hL8, hL9, hL10, hL11

theorem h_run6 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK6 hL6 hK7 := runBW_iff.1 (by lit_decide)

theorem h_sym6 : symOk hS7 (hL6.flatMap BlkW.blks) hS6 hI6 hO6 = true := by decide +kernel

theorem h_run7 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK7 hL7 hK8 := runBW_iff.1 (by lit_decide)

theorem h_sym7 : symOk hS8 (hL7.flatMap BlkW.blks) hS7 hI7 hO7 = true := by decide +kernel

theorem h_run8 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK8 hL8 hK9 := runBW_iff.1 (by lit_decide)

theorem h_sym8 : symOk hS9 (hL8.flatMap BlkW.blks) hS8 hI8 hO8 = true := by decide +kernel

theorem h_run9 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK9 hL9 hK10 := runBW_iff.1 (by lit_decide)

theorem h_sym9 : symOk hS10 (hL9.flatMap BlkW.blks) hS9 hI9 hO9 = true := by decide +kernel

theorem h_run10 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK10 hL10 hK11 := runBW_iff.1 (by lit_decide)

theorem h_sym10 : symOk hS11 (hL10.flatMap BlkW.blks) hS10 hI10 hO10 = true := by decide +kernel

theorem h_run11 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK11 hL11 hK12 := runBW_iff.1 (by lit_decide)

theorem h_sym11 : symOk hS12 (hL11.flatMap BlkW.blks) hS11 hI11 hO11 = true := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Half
