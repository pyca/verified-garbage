module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64
public import VerifiedGarbage.Impl.Weierstrass.Rcb0
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Window
public import VerifiedGarbage.Spec.Secp256k1
public import VerifiedGarbage.Spec.BrainpoolP224r1
public import VerifiedGarbage.Spec.BrainpoolP256r1
public import VerifiedGarbage.Spec.BrainpoolP384r1
public import VerifiedGarbage.Spec.BrainpoolP512r1
public import VerifiedGarbage.Spec.P192

/-! General complete addition for the public joint verification loops, which
share this large kernel across table setup, both doublings and the addition,
and for the signature's fixed-base comb, Hamburg's signed comb (`hcomb`).
For `a = -3`, the comb's additions are calls of the curve's complete
additions' function instead: a mixed addition for its entries and Algorithm 4
for its doubling (`hcombM3`). -/

@[expose] public section
namespace VG.Impl.Ecdsa.Verify.AArch64.GeneralSum
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- General complete addition uses `a` and `3b`. -/
def slots (c : Ecdsa.AArch64.Cfg) : RcbSlots := { c.rcbSlots with b3 := c.sl EXPP }

/-- The addition's formula: Algorithm 7 of Renes, Costello and Batina for `a = 0`, else
Algorithm 1. -/
def formula (c : Ecdsa.AArch64.Cfg) : List FOp :=
  if c.C.a = 0 then rcb0 (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ)
  else rcb (slots c) (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ)

/-- `R = R + T`, through `D`. The field operations preserve the link, and
products of four words are calls, the link in the lane above those its callers keep theirs in. -/
def inlineSum (c : Ecdsa.AArch64.Cfg) : Prog isa :=
  .seq (match Mont.regsName c.n c.C.p with
    | some f => fprogL (some f) c.MP' (formula c) .v31 1
    | none => fprogB c.MP' (formula c) true)
    (.block (copy c.n (c.sl RX) (c.sl DX) ++
      (copy c.n (c.sl RY) (c.sl DY) ++ copy c.n (c.sl RZ) (c.sl DZ))))

/-- The measured kernels large enough to share across the public loop. -/
def sharedName (c : Ecdsa.AArch64.Cfg) : Option String :=
  if c.n = 5 then some "vg_brainpoolp320r1_verify_add"
  else if c.C.p = Spec.Secp256k1.p then some "vg_secp256k1_verify_add"
  else if c.C.p = Spec.BrainpoolP256r1.p then some "vg_brainpoolp256r1_verify_add"
  else if c.C.p = Spec.BrainpoolP224r1.p then some "vg_brainpoolp224r1_verify_add"
  else if c.C.p = Spec.BrainpoolP384r1.p then some "vg_brainpoolp384r1_verify_add"
  else if c.C.p = Spec.BrainpoolP512r1.p then some "vg_brainpoolp512r1_verify_add"
  else if c.C.p = Spec.P192.p then some "vg_p192_verify_add"
  else none

/-- Share the selected kernels across table setup and the joint loop. -/
def sum (c : Ecdsa.AArch64.Cfg) : Prog isa :=
  match sharedName c with
  | some name => .call name (inlineSum c)
  | none => inlineSum c

/-- The signature's comb, its negation scratch where `sum` reads `3b`. -/
def combCfg (c : Ecdsa.AArch64.Cfg) : TCombCfg := { c.combCfg with neg := c.sl EXPP }

/-! ## Hamburg's signed comb -/

/-- The signed comb's configuration (`TCombCfg.combH`): `nc` combs of 7
teeth 2 bits apart (`J = 2 nc` entries, `N = 14 nc` bits), its tables the
curve's (`c.tbl`), from the bits of `k + c₀` at the first table of bits. -/
def hcombCfg (c : Ecdsa.AArch64.Cfg) (nc : Nat) : TCombCfg :=
  { combCfg c with w := 7, J := 2 * nc, kbytes := 14 * nc }

/-- `c₀ = (2^N - 1 - n) / 2` for `N = 14 nc`, which makes the bits of
`k + c₀` the signed teeth of `k`. -/
def hcombC0 (c : Ecdsa.AArch64.Cfg) (nc : Nat) : Nat := (2 ^ (14 * nc) - 1 - c.C.n) / 2

/-- The comb's selection: by a loop over the entries (`selectL`), or, for a
public scalar (`pub`), the entry's direct load (`selectPublic`). -/
def hsel (c : Ecdsa.AArch64.Cfg) (nc : Nat) (pub : Bool) : Prog isa :=
  if pub then .block (hcombCfg c nc).selectPublic else (hcombCfg c nc).selectL

/-- `[k]G` by Hamburg's signed comb (`TCombCfg.combH`, 2 rounds), for `k` at
slot `src`, its entries selected by `hsel pub`, its additions of entries
`add` and its doubling `dbl`: `k + c₀` (`n + 1` words) into `T0`'s and
`T1`'s slots, which the additions use after, its bits to the first table of
bits, then the comb. -/
def hcombWith (c : Ecdsa.AArch64.Cfg) (nc src : Nat) (pub : Bool) (add dbl : Prog isa) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n (c.sl src) (c.sl T0) (hcombC0 c nc))) <|
  .seq (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) <|
  TCombCfg.combH (hcombCfg c nc) (hsel c nc pub) 2 add dbl

/-- The general complete addition `sum`, after `3b` put where it reads it. -/
def hgen (c : Ecdsa.AArch64.Cfg) (nc : Nat) : Prog isa :=
  TCombCfg.generalSum (hcombCfg c nc) (c.mont (3 * c.C.b)) (sum c)

/-- `hcombWith` whose additions, and doubling, are the general complete
addition `sum`. -/
def hcomb (c : Ecdsa.AArch64.Cfg) (nc : Nat) : Prog isa := hcombWith c nc K false (hgen c nc) (hgen c nc)

/-! ## For `a = -3`: mixed additions -/

/-- `A = A + E` for an affine entry `E`, by a call of `f`'s mixed addition
(Algorithm 5, `addPM`), then `A = D`. -/
def hm3Add (c : Ecdsa.AArch64.Cfg) (nc : Nat) (f : AddFn) : Prog isa :=
  let K := hcombCfg c nc
  .seq (addPM K.M K.S K.A K.E K.D f) (.block (copyPt K.M.n K.A K.D))

/-- `A = A + E` by a call of `f` (Algorithm 4, `addP`), then `A = D`: the doubling, for `E = A`. -/
def hm3Dbl (c : Ecdsa.AArch64.Cfg) (nc : Nat) (f : AddFn) : Prog isa :=
  let K := hcombCfg c nc
  .seq (addP K.M K.S K.A K.E K.D (some f)) (.block (copyPt K.M.n K.A K.D))

/-- The mixed addition's function beside `f`: `<f>_affine`, which reads `b`
where `f` does. -/
def affFn (f : AddFn) : AddFn := { f with name := f.name ++ "_affine" }

/-- Hamburg's signed comb for `a = -3` (`hcombWith`), for `k` at slot `src`:
`b` copied to where the functions read it (`f.bAt`), its entries, affine,
added by Algorithm 5 (13 products, a call of `affFn f`), and `A` doubled by
Algorithm 4 (14, a call of `f`). -/
def hcombM3 (c : Ecdsa.AArch64.Cfg) (nc src : Nat) (pub : Bool) (f : AddFn) : Prog isa :=
  .seq (.block (copy c.n f.bAt (c.sl BM))) (hcombWith c nc src pub (hm3Add c nc (affFn f)) (hm3Dbl c nc f))

end VG.Impl.Ecdsa.Verify.AArch64.GeneralSum
