module

public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb8
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HalfComb

/-! # ECDSA over P-384 on x86-64 with AVX512_IFMA: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64

/-- P-384 with AVX512_IFMA: `p384` with `[k]G` by the comb of eight lanes
(`Fe48.X86_64.P384Half`, its tables `VG_P384_HCOMB64`), multiplying with BMI2 and ADX,
inverting with `vg_inv6_ifma`. -/
def p384xs : Cfg :=
  { p384 with
    comb := none
    xtabs := [("VG_P384_HCOMB64", Impl.Fe48.X86_64.P384.Comb8.words), ("VG_P384_COMB_IFMA", Impl.Fe48.X86_64.P384Half.cwords)]
    adx := true, avx2 := true,
    invIfma := true }

/-- Where `vg_p384_mul_base_ifma` keeps the callee-saved registers: `EXPP`'s slot. -/
def mulBaseSavedP384Ifma : List (Reg × Nat) := Cfg.saved.map fun (r, d) => (r, p384xs.sl EXPP + d)

/-- The slots among the comb's that its callers keep (`K`, `D` and `E` in a row, and `FLAG`), copied to where the comb
writes nothing (`DY`'s and the two after it, and `EXPN`'s). -/
def stashP384Ifma : List Instr := copy 18 (p384xs.sl DY) (p384xs.sl K) ++ copy 6 (p384xs.sl EXPN) (p384xs.sl FLAG)

/-- `stashP384Ifma` undone. -/
def unstashP384Ifma : List Instr := copy 18 (p384xs.sl K) (p384xs.sl DY) ++ copy 6 (p384xs.sl FLAG) (p384xs.sl EXPN)

/-- `vg_p384_mul_base_ifma`: the comb of eight lanes (`Fe48.X86_64.P384Half`), between saving the callee-saved
registers, `out` in `rsi` (`Fe48.X86_64.vzOut`) and its callers' slots (`stashP384Ifma`), and restoring them. -/
def mulBaseP384Ifma : Prog isa :=
  .seq (.block (mulBaseSavedP384Ifma.map (fun p => .store { base := .rdi, disp := p.2 } p.1) ++ [.movqR .rsi .xmm10])) <|
  .seq (.block stashP384Ifma) <|
  .seq (Impl.Fe48.X86_64.P384Half.comb p384xs.MP') <|
  .seq (.block unstashP384Ifma) <|
  .block (mulBaseSavedP384Ifma.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p384_mul_base_ifma`. -/
def callMulBaseP384Ifma : Prog isa := .call "vg_p384_mul_base_ifma" mulBaseP384Ifma

/-- `vg_ecdsa_p384_sign_ifma`. -/
def signP384Ifma : Prog isa :=
  signByP384 p384xs.divs callMulBaseP384Ifma (middleP384 p384xs) (scalarP384 p384xs)

/-- `signP384Ifma`, its repeated code shared. -/
def signP384IfmaS : Prog isa := signP384Ifma.shareP384 "vg_ecdsa_p384_sign_k_ifma"

end VG.Impl.Ecdsa.X86_64
