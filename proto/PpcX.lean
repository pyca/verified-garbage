import VerifiedGarbage.TCB.Rust
import VerifiedGarbage.TCB.PPC64LE.Print
import VerifiedGarbage.Impl.Ecdsa.P384.PPC64LEComb
import VerifiedGarbage.Impl.Ecdsa.P521.PPC64LEComb

namespace VG.Impl.Weierstrass.PPC64LE.TCombCfg
open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Mont.PPC64LE
open Point

variable (K : TCombCfg)

/-- `hwin`, plus the round `r30 - 1` (with `hb - 1` for `hb`). -/
def hwinR (s : Nat) : List Instr := K.hwin s ++ [.add .r4 .r4 .r30]

def hdigitR (hb s : Nat) : List Instr :=
  K.hwinR s ++ hhorner s (hb - 1) (K.w - 1) ++
  [.lbz .r10 .r4 (hb - 1 + (K.w - 1) * s), .subi .r10 .r10 1, .lsr .d .r10 .r10 (65 - K.w),
    .logic .xor .r9 .r9 .r10, .addi .r9 .r9 1]

def hsignMaskR (hb s : Nat) : List Instr :=
  K.hwinR s ++ [.lbz .r4 .r4 (hb - 1 + (K.w - 1) * s), .subi .r10 .r4 1]

def hentryR (hb s : Nat) : Prog isa :=
  .seq (.block (K.hdigitR hb s)) <| .seq K.select <|
  .seq (subCall K.F K.neg K.zero K.Q.y) <|
  .seq (.block (K.hsignMaskR hb s)) (.block (sel K.L.M.n K.Q.y K.Q.y K.neg))

/-- Comb `r31 - 1` of round `r30 - 1`: loaded if it is the first (`r30 = s`, `r31 = J`), else added. -/
def stepZL (hb s : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentryR hb s) <|
  .seq (.block [.subi .r6 .r30 s, .subi .r7 .r31 (K.J - 1), .logic .or .r6 .r6 .r7]) <|
  .ite (.zero .d .r6) (.block (copyPt K.L.M.n K.L.R K.Q ++ copy K.L.M.n K.L.S.t5 K.Q.z))
    (.seq (fprog K.F (maddZ K.SZ K.L.R K.EZ K.L.D)) (.block K.copyZ))

def roundZL (hb s : Nat) : Prog isa :=
  .seq (.block [.subi .r6 .r30 s]) <|
  .seq (.ite (.zero .d .r6) (.block []) K.dblZP) <|
  .seq (.block [.li .r31 K.J]) <|
  .seq (.loop (K.stepZL hb s) more) <|
  .block [.subi .r30 .r30 1]

def combZL (hb s : Nat) : Prog isa :=
  .seq (.block [.li .r30 s]) (.loop (K.roundZL hb s) (.nonzero .d .r30))

end VG.Impl.Weierstrass.PPC64LE.TCombCfg

namespace VG.Impl.Ecdsa.PPC64LE.Cfg
open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
variable (c : Cfg)
def gFnR (m : Prog isa) : Prog isa :=
  .seq (.block [.store .d .r31 wb c.gAt, .mflr .r0, .store .d .r0 wb (c.gAt + 8), .store .d .r30 wb (c.gAt + 16)]) <|
  .seq m (.block [.load .d .r0 wb (c.gAt + 8), .mtlr .r0, .load .d .r31 wb c.gAt, .load .d .r30 wb (c.gAt + 16)])
def hGenZGSL (K : TCombCfg) (s src : Nat) (ms : List Nat) (fix : List (Nat × Nat × Nat)) : Prog isa :=
  .call s!"vg_{c.SP.curve}_mul_g" (c.gFnR (.seq (.block (c.hRedZ src ms)) <| .seq (c.hPrepW (K.w * s * K.J) PT) <|
    .seq (K.combZL c.hbW s) <| .seq (fprog K.F K.outOpsZ) (.block (c.hTailZ src fix))))
def hGenZGPL (K : TCombCfg) (s : Nat) (ms : List Nat) : Prog isa :=
  .call s!"vg_{c.SP.curve}_mul_g" (c.gFnR (.seq (.block (c.hRedZ PT ms)) <| .seq (c.hPrepW (K.w * s * K.J) PT) <|
    .seq (K.combZL c.hbW s) <| .seq (fprog K.F K.outOpsZ) (.block (c.hTailZ PT []))))
end VG.Impl.Ecdsa.PPC64LE.Cfg

open VG VG.Rust VG.Impl.Ecdsa.PPC64LE VG.Impl.Weierstrass.PPC64LE

def T : EmitTarget := EmitTarget.of VG.PPC64LE.target VG.PPC64LE.emitter

partial def findCall : Prog VG.PPC64LE.isa → Option (String × Prog VG.PPC64LE.isa)
  | .call n b => some (n, b)
  | .seq a b => (findCall a).orElse fun _ => findCall b
  | _ => none

def dump (p : Prog VG.PPC64LE.isa) (out : String) : IO Unit := do
  match findCall p with
  | some (n, b) =>
    let lines := bodyLines T (T.printer.function b)
    IO.FS.writeFile (out ++ ".tmpl") (template T.printer.call lines)
    IO.FS.writeFile (out ++ ".s") (String.intercalate "\n" ((n ++ ":") :: assembly T.printer.call lines))
  | none => throw (IO.userError "no call")

def main (args : List String) : IO Unit := do
  let d := args.headD "."
  dump mulGeneratorVP384 (d ++ "/p384o")
  dump (p384.hGenZGSL p384Comb 2 XM [] p384CombFix) (d ++ "/p384")
  dump mulGeneratorVP521 (d ++ "/p521o")
  dump (p521.hGenZGPL p521Comb 2 p521CombRed) (d ++ "/p521")
