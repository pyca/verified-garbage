module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfData
import VerifiedGarbage.Proof.Framework.KernelRfl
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

theorem h_run5 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK5 hL5 hK6 := by decide +kernel

theorem h_num5 : numbered (hL5.flatMap BlkW.blks) hI5 = true := by decide +kernel

theorem h_sym5 : symRun hS5 (hL5.flatMap BlkW.blks) hI5 = hS6 := by decide +kernel

theorem h_obl5 : oblig hS5 (hL5.flatMap BlkW.blks) hI5 = hO5 := by decide +kernel

theorem h_run6 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK6 hL6 hK7 := by decide +kernel

theorem h_num6 : numbered (hL6.flatMap BlkW.blks) hI6 = true := by decide +kernel

theorem h_sym6 : symRun hS6 (hL6.flatMap BlkW.blks) hI6 = hS7 := by decide +kernel

theorem h_obl6 : oblig hS6 (hL6.flatMap BlkW.blks) hI6 = hO6 := by decide +kernel

theorem h_run7 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK7 hL7 hK8 := by decide +kernel

theorem h_num7 : numbered (hL7.flatMap BlkW.blks) hI7 = true := by decide +kernel

theorem h_sym7 : symRun hS7 (hL7.flatMap BlkW.blks) hI7 = hS8 := by decide +kernel

theorem h_obl7 : oblig hS7 (hL7.flatMap BlkW.blks) hI7 = hO7 := by decide +kernel

theorem h_run8 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK8 hL8 hK9 := by decide +kernel

theorem h_num8 : numbered (hL8.flatMap BlkW.blks) hI8 = true := by decide +kernel

theorem h_sym8 : symRun hS8 (hL8.flatMap BlkW.blks) hI8 = hS9 := by decide +kernel

theorem h_obl8 : oblig hS8 (hL8.flatMap BlkW.blks) hI8 = hO8 := by decide +kernel

theorem h_run9 : RunW parH Ya Yb Yc Yo (2 ^ 39 - 1) zKH hK9 hL9 hK10 := by decide +kernel

theorem h_num9 : numbered (hL9.flatMap BlkW.blks) hI9 = true := by decide +kernel

theorem h_sym9 : symRun hS9 (hL9.flatMap BlkW.blks) hI9 = hS10 := by decide +kernel

theorem h_obl9 : oblig hS9 (hL9.flatMap BlkW.blks) hI9 = hO9 := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Half
