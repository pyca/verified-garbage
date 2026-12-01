module

public import VerifiedGarbage.Impl.CmacAes.AArch64
public import VerifiedGarbage.Impl.Sha3.AArch64.ViaD8

/-!
# `vg_cmac_aes_update` on AArch64, calling counter mode by its address

`updateD c` is `update c`, which calls `c` by the address in the low half of
`v8` (`Impl.Sha3.AArch64.callDV`), where the function that calls it leaves it:
one function, `vg_cmac_aes_update_core`, for every such implementation.
-/

@[expose] public section

namespace VG.Impl.CmacAes.AArch64

open VG.AArch64
open VG.Impl.Aes.AArch64 (Ctr32)

/-- The call of `c` by the address in `d8`. -/
def ctrD (c : Ctr32) : Prog isa := VG.Impl.Sha3.AArch64.callDV .v8 c.name c.code

/-- One block. -/
def bodyD (c : Ctr32) : Prog isa :=
  .seq (.block (chainIn ++ updArgs)) (.seq (ctrD c) (.block advance))

def updateD (c : Ctr32) : Prog isa :=
  .seq (.block (save ++ setup))
    (.seq (.ite (.zero .x .x23) (.block []) (.loop (bodyD c) (.nonzero .x .x23))) (.block restore))

/-- Its name, for every implementation of `vg_aes_ctr32`. -/
def updateCore : String := "vg_cmac_aes_update_core"

/-- The call of `updateD`. -/
def callUpdateD (c : Ctr32) : Prog isa := .call updateCore (updateD c)

/-- The function called by its address, and the register of the address. -/
def fnsD (c : Ctr32) : List (String × VReg) := [(c.name, .v8)]

end VG.Impl.CmacAes.AArch64
