import VerifiedGarbage.TCB.Emit
import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Impl.Ecdsa.AArch64.CombZ
import VerifiedGarbage.Impl.P256.HComb7Table
import VerifiedGarbage.Impl.Weierstrass.AArch64.Forward
import VerifiedGarbage.Artifacts.EcP256.AArch64
import VerifiedGarbage.Artifacts.EcdsaP256.AArch64

set_option compiler.extract_closed false

/-! Bench-only prototype: `vg_p256_comb` as the XYZZ comb of 18×7+2 over `hcomb7`, each full
comb's mixed addition (forwarded) woven with the next comb's selection (as the Booth comb's
`stepJP`), then the `[2731]G` fix. Unverified; never merged. -/

namespace VG.BenchEmit
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Mont.AArch64

def p256z : Cfg := { p256 with tbl := VG.Impl.P256.hcomb7, start := (0, 0) }

def fwdL (M : VG.Impl.Mont.Mod) (ops : List FOp) : List Instr := Forward.optimize (fprog M ops)
def fwd (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa := .block (fwdL M ops)

section
variable (K : TCombCfg)

/-- `r` = table `x19`'s address, through `x17`. -/
def selSetupAt (r : Reg) : List Instr :=
  [.adrSym r K.tsym, .movz .x .x17 (BitVec.ofNat 16 K.tblBytes) 0, .mul .x .x17 .x19 .x17, .add .x r r .x17]

/-- With comb `x19`'s entry in `E`: `x19 -= 1`, comb `x19`'s digit and selection woven with
`A += E`, then its entry stored to `E` and negated. -/
def callL (name : String) (body : Prog isa) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30)]) <| .seq (.call name body) (.block [.umov .x .x30 .v29 0])

def stepP (s i : Nat) (mc : List Instr) : Prog isa :=
  .seq (.block ([.subImm .x .x19 .x19 1] ++ K.hdigit s i ++ selSetupAt K .x21 ++ [.movz .x .x5 1 0] ++
    selBcast)) <|
  .seq (callL "vg_p256_comb_maddw" (.block (Impl.Weave.weave mc (K.selPass 0 K.M.n .x21)))) <|
  .block (selStore K.M.n 0 (K.M.n / 2) K.E.x ++ selStore K.M.n (K.M.n / 2) (K.M.n / 2) K.E.y ++
    K.hnegY s i)

/-- Round `i`'s full combs, pipelined: the last's entry, then each step, then comb 0's addition. -/
def fullP (s i : Nat) (mc : List Instr) : Prog isa :=
  .seq (.block (.movz .x .x19 (BitVec.ofNat 16 (K.J / s - 1)) 0 :: K.hdigit s i)) <|
  .seq K.selectL <| .seq (.block (K.hnegY s i)) <|
  .seq (.loop (stepP K s i mc) (.nonzero .x .x19)) (callL "vg_p256_comb_madd" (.block mc))

def roundsP (s t : Nat) (mc : List Instr) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (fwd K.M (dblZAIP K.S K.A K.zzz)) <| .seq (K.topEntry s t i) <|
      .seq (callL "vg_p256_comb_madd" (.block mc)) <| .seq (fullP K s i mc) (roundsP s t mc i)

def combP (s t : Nat) : Prog isa :=
  let mc := fwdL K.M (maddZIP K.S K.A K.E K.zzz)
  .seq (K.topEntry s t (s - 1)) <|
  .seq (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.zzz K.E.z)) <|
  .seq (fullP K s (s - 1) mc) <|
  .seq (roundsP K s t mc (s - 1)) <|
  .seq (fwd K.M (ztohIP K.A K.zzz)) (.block K.outFix)

/-- `A = (x R : y R : R)` where the scalar at `kAt` is `e`. -/
def fixOne (kAt e x y : Nat) : List Instr :=
  let p := Spec.P256.curve.p
  let R := 2 ^ 256
  (List.range K.M.n).flatMap (fun i =>
    [ld .x1 (kAt + 8 * i)] ++ const64 .x2 (BitVec.ofNat 64 (e >>> (64 * i))) ++
      [.logic .eor .x .x1 .x1 .x2, st .x1 (K.neg + 8 * i)]) ++
  nzMask K.M.n K.neg ++ [.subImm .x .x4 .x7 1, .logic .eor .x .x3 .x3 .x4] ++
  (List.range K.M.n).flatMap (fun i =>
    const64 .x1 (BitVec.ofNat 64 ((x * R % p) >>> (64 * i))) ++ [st .x1 (K.E.x + 8 * i)] ++
    const64 .x1 (BitVec.ofNat 64 ((y * R % p) >>> (64 * i))) ++ [st .x1 (K.E.y + 8 * i)] ++
    const64 .x1 (BitVec.ofNat 64 ((R % p) >>> (64 * i))) ++ [st .x1 (K.E.z + 8 * i)]) ++
  selPt K.M.n K.A K.A K.E
end

def cfg7 (c : Cfg) (nf : Nat) : TCombCfg :=
  { Impl.Ecdsa.Verify.AArch64.GeneralSum.combCfg c with w := 7, J := 2 * nf, kbytes := 14 * nf }

def combZ7 (c : Cfg) (nf t : Nat) : Prog isa :=
  let K := cfg7 c nf
  let g := VG.Impl.P256.hcomb7G2731
  let n := Spec.P256.curve.n
  let p := Spec.P256.curve.p
  .seq (.block (WinCfg.addConst c.n (c.sl Impl.Ecdsa.AArch64.K) (c.sl T0) ((2 ^ (2 * (nf * 7 + t)) - 1 - c.C.n) / 2))) <|
  .seq (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) <|
  .seq (combP K 2 t) <|
  .block (fixOne K (c.sl Impl.Ecdsa.AArch64.K) 2731 g.1 g.2 ++
    fixOne K (c.sl Impl.Ecdsa.AArch64.K) (n - 2731) g.1 (p - g.2))

def newBody : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 1 .x30)]) <| .seq (combZ7 p256z 18 2) (.block [.umov .x .x30 .v29 1])

def subst : Prog isa → Prog isa
  | .call f b => if f == "vg_p256_comb" then .call f newBody else .call f (subst b)
  | .seq a b => .seq (subst a) (subst b)
  | .loop b c => .loop (subst b) c
  | .ite c a b => .ite c (subst a) (subst b)
  | .frame u b o => .frame u (subst b) o
  | p => p

def hasComb : Prog isa → Bool
  | .call f b => f == "vg_p256_comb" || hasComb b
  | .seq a b => hasComb a || hasComb b
  | .loop b _ => hasComb b
  | .ite _ a b => hasComb a || hasComb b
  | .frame _ b _ => hasComb b
  | _ => false

def newConsts (cs : List (String × List (BitVec 64))) : List (String × List (BitVec 64)) :=
  cs.map fun (n, ws) => if n == "VG_P256_COMB" then (n, p256z.combWords) else (n, ws)

def patch (a : Artifact AArch64.target) : Artifact AArch64.target :=
  if hasComb a.code then
    { a with
      code := subst a.code
      consts := newConsts a.consts
      verified := sorry
      ofSig := sorry
      ofApi := sorry
      spSafe := sorry
      writtenOk := sorry
      modeOk := sorry
      publicOutOk := sorry }
  else a

end VG.BenchEmit

def main (args : List String) : IO UInt32 := do
  let mods : List (String × List (VG.Artifact VG.AArch64.target)) := [
    ("VerifiedGarbage.Artifacts.EcP256.AArch64", VG.Artifacts.EcP256.AArch64.artifacts),
    ("VerifiedGarbage.Artifacts.EcdsaP256.AArch64", VG.Artifacts.EcdsaP256.AArch64.artifacts)]
  for (_, as) in mods do
    for a in as do
      IO.eprintln s!"{a.api.name}{a.suffix}: comb {VG.BenchEmit.hasComb a.code}"
  let mods := mods.map fun (m, as) => (m, as.map VG.BenchEmit.patch)
  VG.Emit.run [VG.TargetArtifacts.of VG.AArch64.target VG.AArch64.emitter mods] [] args
