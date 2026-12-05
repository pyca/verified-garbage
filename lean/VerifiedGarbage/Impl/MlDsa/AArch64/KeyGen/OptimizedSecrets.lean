module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.KeyGen
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.EtaPack
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.EtaParse
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MaskThree

/-!
# ML-DSA key generation on AArch64: the secrets, three polynomials at a time

`ρ′` is copied once to where three SHAKE256 states absorb it (`secretInit`): the
two seeds at 1408, 66 bytes apart, and the third state's message at 2048, the
padded seed and zeros (`MaskThree`). A group of three polynomials then sets only
their numbers. Two blocks of each stream are nearly always enough; if not, the
group starts again with four. The sampler leaves the half-bytes it accepted at 2736,
where the third state was, and the group's part of `sk` is packed from them.

If `k + ℓ` is no multiple of 3, the last group samples one or two polynomials of
the group before again, which gives what it gave.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlKem.AArch64 (copy32)
open VG.Impl.MlDsa.AArch64.Optimized

/-- Where seed `j` is. -/
def secretSlot (j : Nat) : Nat := if j<2 then 1408+66*j else 2048

/-- `ρ′`, to seed `j`. -/
def secretCopy (j : Nat) : List Instr :=
  lea .x10 .x28 (secretSlot j) ++ copy32 .x28 oSB .x10 0 ++ copy32 .x28 (oSB+32) .x10 32

/-- All of the three seeds but the polynomials' numbers. -/
def secretInit : List Instr :=
  MaskThree.zeroMessage 2048 ++ (MaskThree.padSeed 2048 ++ (setB (sc 1473) 0 ++ (setB (sc 1539) 0 ++
    (List.range 3).flatMap secretCopy)))

/-- The numbers `r`, `r + 1` and `r + 2`. -/
def secretNumbers (r : Nat) : List Instr :=
  (List.range 3).flatMap fun j => setB (sc (secretSlot j+64)) (r+j)

/-- The name of the sampler. -/
def secretParse : String := "vg_mldsa_rej_bounded_parse3"

/-- The name of the function that packs them. -/
def secretPack (η : Nat) : String := if η=2 then "vg_mldsa_eta2_pack3" else "vg_mldsa_eta4_pack3"

/-- Polynomials `r` to `r + 2`, from `n` blocks of each stream. -/
def secretTry (c : Impl.Sha3.AArch64.Callee) (p : Params) (r n : Nat) (via : Bool := false) : Prog isa :=
  .seq (callAt (MaskThree.name c.pairedSha3) (MaskThree.code c.pairedSha3)
      [(.x0,.ptr (sc 1408)),(.x1,.ptr (sc 2048)),(.x2,.ptr (sc (oR4 p))),(.x3,.ptr (sc 2736)),(.x4,.imm n)] via 0)
    (callAt secretParse EtaParse.code
      [(.x0,.ptr (sc (oR4 p))),(.x1,.ptr (sP p r)),(.x2,.ptr (sc 2736)),(.x3,.imm (n*136/16)),(.x4,.imm (p.η-2))])

def secretGroup (c : Impl.Sha3.AArch64.Callee) (p : Params) (r : Nat) (via : Bool := false) : Prog isa :=
  .seq (.block (secretNumbers r)) (.seq (secretTry c p r 2 via)
    (.seq (.ite (.zero .x .x0) (secretTry c p r 4 via) (.block []))
      (.seq (.block and24) (callAt (secretPack p.η) (EtaPack.code p.η) [(.x0,.ptr (sc 2736)),(.x1,.ptr (.x27,128+lenS p*r))]))))

/-- The first polynomial of group `g`. -/
def secretFirst (p : Params) (g : Nat) : Nat := min (3*g) (p.ℓ+p.k-3)

def secretsWith (c : Impl.Sha3.AArch64.Callee) (p : Params) (via : Bool := false) : Prog isa :=
  .seq (.block secretInit) (seqR (fun g => secretGroup c p (secretFirst p g) via) 0 ((p.ℓ+p.k+2)/3))

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
