module

public import VerifiedGarbage.Impl.Ffdh.Arm.Domain
public import VerifiedGarbage.Impl.Ffdh.Arm.SharedPrepare
public import VerifiedGarbage.Impl.Ffdh.Arm.PublicScan
public import VerifiedGarbage.Impl.Bignum.Arm.WindowCall

/-! Public-key validation through the shared RSA Montgomery helper.

Each function takes the Montgomery product `op` and the window exponentiation
`pow` (`WindowCall.call`, `vg_rsa_window_exp` over that product) its powers
call, or the one of them it uses. -/

@[expose] public section
namespace VG.Impl.Ffdh.Arm.SharedCheckPublic
open VG VG.Arm VG.Impl.Bignum.Arm VG.Impl.Ffdh.Arm.Domain

def powerAt (pow : Prog isa) (bs es ec : Nat) : Prog isa :=
  .seq (.block (powerArgs bs es ec))
    (.seq VG.Impl.Ffdh.Arm.powerImport pow)

/-- Skip public leading zero bytes while retaining at least one byte. -/
def publicPowerAt (pow : Prog isa) (bs es ec : Nat) : Prog isa :=
  .seq (.block (powerArgs bs es ec))
    (.seq VG.Impl.Ffdh.Arm.PublicScan.code
      (.seq VG.Impl.Ffdh.Arm.powerImport pow))

def subgroup (pow : Prog isa) (bs : Nat) : Prog isa :=
  .seq (publicPowerAt pow bs 60 32) (VG.Impl.Ffdh.Arm.isOne 6)

def tail (pow : Prog isa) : Prog isa :=
  withQ (.seq (subgroup pow 36) finishFlag) (ret 1)

def main (op : Nat → Nat → Nat → Prog isa) (pow dbl : Prog isa) : Prog isa :=
  .seq (VG.Impl.Ffdh.Arm.SharedPrepare.prepareAt op dbl 24)
    (.seq (importAt 1 36 32) (.seq (inRange 1) (ifFlag (tail pow) (ret 0))))

def code (op : Nat → Nat → Nat → Prog isa) (pow dbl : Prog isa) : Prog isa :=
  VG.Impl.Ffdh.Arm.framed (.seq (.block CheckPublic.entry) (head (main op pow dbl)))

end VG.Impl.Ffdh.Arm.SharedCheckPublic
