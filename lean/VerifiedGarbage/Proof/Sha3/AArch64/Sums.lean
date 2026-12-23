module

public import VerifiedGarbage.Proof.Framework.AArch64.TaintMono
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintMono
meta import VerifiedGarbage.Impl.MlKem.AArch64.Decaps
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.TCB.AArch64.Target
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Impl.MlKem.AArch64.VecCodec
meta import VerifiedGarbage.Impl.MlKem.AArch64.VecCodec
public import VerifiedGarbage.Impl.MlKem.AArch64.Decaps

/-!
# Summaries for the constant-time checks of the sponge's callers

The constant-time check of each caller of the sponge (ML-KEM, ML-DSA) with
each Keccak backend (`Permutation`) analyses, at every call, the permutation
and the sponge's functions, and the ML-KEM functions it calls. Here those
calls are summarized once (`taint_summary`), and the checks use the summaries
(`taint_decide_sum`).

Each summary applies to a call from its arguments public, and keeps public
the callee-saved registers the function does not write (`keeping`).
-/

@[expose] public section

namespace VG.Proof.Sha3.AArch64.MlKemSums

open VG VG.AArch64

/-- The callee-saved registers. -/
def callee : List Reg := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]

/-! ## ML-KEM's functions -/

taint_summary addCompress4 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1, .x2])
  (.call "vg_mlkem_add_compress4" (Impl.MlKem.AArch64.VecCodec.addCompress 4).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary addCompress5 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1, .x2])
  (.call "vg_mlkem_add_compress5" (Impl.MlKem.AArch64.VecCodec.addCompress 5).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary addCompress10 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1, .x2])
  (.call "vg_mlkem_add_compress10" (Impl.MlKem.AArch64.VecCodec.addCompress 10).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary addCompress11 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1, .x2])
  (.call "vg_mlkem_add_compress11" (Impl.MlKem.AArch64.VecCodec.addCompress 11).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary subCompress1 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1, .x2])
  (.call "vg_mlkem_sub_compress1" Impl.MlKem.AArch64.VecCodec.subCompress1.code)
  keeping (VectorTaint.ofRegs callee)

taint_summary decompress1 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1])
  (.call "vg_mlkem_decompress1" (Impl.MlKem.AArch64.VecCodec.decompress 1).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary decompress4 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1])
  (.call "vg_mlkem_decompress4" (Impl.MlKem.AArch64.VecCodec.decompress 4).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary decompress5 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1])
  (.call "vg_mlkem_decompress5" (Impl.MlKem.AArch64.VecCodec.decompress 5).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary decompress10 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1])
  (.call "vg_mlkem_decompress10" (Impl.MlKem.AArch64.VecCodec.decompress 10).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary decompress11 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1])
  (.call "vg_mlkem_decompress11" (Impl.MlKem.AArch64.VecCodec.decompress 11).code)
  keeping (VectorTaint.ofRegs callee)

taint_summary decode12 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1])
  (.call "vg_mlkem_decode12" Impl.MlKem.AArch64.VecCodec.decode12.code)
  keeping (VectorTaint.ofRegs callee)

taint_summary encode12 : VectorTaint.taint (VectorTaint.ofRegs [.x0, .x1])
  (.call "vg_mlkem_encode12" Impl.MlKem.AArch64.VecCodec.encode12.code)
  keeping (VectorTaint.ofRegs callee)

end VG.Proof.Sha3.AArch64.MlKemSums

namespace VG.Proof.Sha3.AArch64

open Lean Elab Command

/-- The sets of callee-saved registers, besides `x19`–`x24` (which the
sponge's functions use), public at the calls of the sponge's functions. -/
private meta def spongeSaved : List (String × String) :=
  [("28", ".x25, .x26, .x27, .x28"), ("27", ".x25, .x26, .x27"), ("26", ".x25, .x26")]

/-- The summaries `sponge_taint_summaries` may define in `ns`, in the order
`taint_decide_sum` tries them. -/
meta def spongeSumNames : List String :=
  ["absorb23", "absorb24", "absorb28", "absorb27", "absorb24_26"] ++
  (spongeSaved.map fun (n, _) => s!"pad{n}") ++ (spongeSaved.map fun (n, _) => s!"squeeze{n}") ++
  (spongeSaved.map fun (n, _) => s!"perm{n}s") ++ ["permS"] ++
  (spongeSaved.map fun (n, _) => s!"perm{n}") ++ ["absorb", "pad", "squeeze", "perm"]

/-- The ML-KEM functions' summaries (`MlKemSums`). -/
meta def mlkemSumNames : List String :=
  ["addCompress4", "addCompress5", "addCompress10", "addCompress11", "subCompress1", "decompress1",
    "decompress4", "decompress5", "decompress10", "decompress11", "decode12", "encode12"].map ("VG.Proof.Sha3.AArch64.MlKemSums." ++ ·)

/-- The commands of `sponge_taint_summaries ns callee`, with the summaries of
the permutation and of `pad` and `squeeze` those of `base`, if given (for a
callee that differs only in its absorb). The permutation and `pad` keep the
callee-saved registers; `absorb` and `squeeze` restore `x19`–`x24` from
memory, and keep `x25`–`x28`. -/
meta def spongeSumCmds (ns c : String) (base : Option String) :
    List String × List (String × String) := Id.run do
  let fn (f n : String) :=
    s!"(.call (\"vg_keccak_{f}_scratch\" ++ {c}.suffix) (Impl.Sha3.AArch64.Stream.{n}With {c}))"
  let ofRegs (rs : String) := s!"(VectorTaint.ofRegs [{rs}])"
  let all := "(VectorTaint.ofRegs VG.Proof.Sha3.AArch64.MlKemSums.callee)"
  let high := ofRegs ".x25, .x26, .x27, .x28"
  let pns := base.getD ns
  let args := ".x0, .x1, .x2, .x3, .x4, .x5"
  let absorb := s!"taint_summary {ns}.absorb : VectorTaint.taint {ofRegs args} " ++
    s!"{fn "absorb" "absorb"} keeping {high} using {pns}.perm"
  if let some b := base then
    return ([absorb], ["pad", "squeeze", "perm"].map fun n => (s!"{ns}.{n}", s!"{b}.{n}"))
  return ([s!"taint_summary {ns}.perm : VectorTaint.taint {ofRegs ".x0, .x1"} " ++
      s!"(.call {c}.name {c}.code) keeping {all}", absorb,
    s!"taint_summary {ns}.pad : VectorTaint.taint {ofRegs ".x0, .x1, .x2, .x4"} " ++
      s!"{fn "pad" "pad"} keeping {all} using {ns}.perm",
    s!"taint_summary {ns}.squeeze : VectorTaint.taint {ofRegs args} " ++
      s!"{fn "squeeze" "squeeze"} keeping {high} using {ns}.perm"], [])

/-- The commands of `sponge_taint_summaries ns callee saving`, for a
permutation that writes the callee-saved registers but `x28` (restoring
them): no summary keeps anything but `x28`, which none of them writes, so
each function has a summary for each set of callee-saved registers public at
some call (the larger first). The
summaries `permUsing` (e.g. of the permutation's rounds) are used in those of
the permutation and of `absorb`, which may absorb blocks with them too. -/
meta def spongeSumSavingCmds (ns c : String) (permUsing : List String := []) : List String := Id.run do
  let perm := s!"(.call {c}.name {c}.code)"
  let fn (f n : String) :=
    s!"(.call (\"vg_keccak_{f}_scratch\" ++ {c}.suffix) (Impl.Sha3.AArch64.Stream.{n}With {c}))"
  let ofRegs (rs : String) := s!"(VectorTaint.ofRegs [{rs}])"
  let s := ".x19, .x20, .x21, .x22, .x23, .x24"
  let perms := (spongeSaved.map fun (n, rs) => (s!"perm{n}s", s!".x0, .x1, {s}, {rs}")) ++
    [("permS", s!".x0, .x1, {s}")] ++
    (spongeSaved.map fun (n, rs) => (s!"perm{n}", s!".x0, .x1, {rs}")) ++ [("perm", ".x0, .x1")]
  let usingS := " ".intercalate (perms.map fun (n, _) => s!"{ns}.{n}")
  let args := ".x0, .x1, .x2, .x3, .x4, .x5"
  let absorbs := [("absorb23", ".x23, .x25, .x26, .x27, .x28"),
    ("absorb24", ".x24, .x25, .x26, .x27, .x28"), ("absorb28", ".x25, .x26, .x27, .x28"),
    ("absorb27", ".x25, .x26, .x27"), ("absorb24_26", ".x24, .x25, .x26")]
  let permUsingS := if permUsing.isEmpty then "" else " using " ++ " ".intercalate permUsing
  let keep := " keeping (VectorTaint.ofRegs [.x28])"
  return (perms.map fun (n, rs) =>
      s!"taint_summary {ns}.{n} : VectorTaint.taint {ofRegs rs} {perm}{keep}{permUsingS}") ++
    (absorbs.map fun (n, rs) =>
      s!"taint_summary {ns}.{n} : VectorTaint.taint {ofRegs (args ++ ", " ++ rs)} " ++
        s!"{fn "absorb" "absorb"}{keep} using {" ".intercalate (usingS :: permUsing)}") ++
    (spongeSaved.map fun (n, rs) =>
      s!"taint_summary {ns}.pad{n} : VectorTaint.taint {ofRegs (".x0, .x1, .x2, .x4, " ++ rs)} " ++
        s!"{fn "pad" "pad"}{keep} using {usingS}") ++
    (spongeSaved.map fun (n, rs) =>
      s!"taint_summary {ns}.squeeze{n} : VectorTaint.taint {ofRegs (args ++ ", " ++ rs)} " ++
        s!"{fn "squeeze" "squeeze"}{keep} using {usingS}")

/-- `sponge_taint_summaries ns callee` defines, in the namespace `ns`, the
summaries of the permutation `callee` and of the sponge's functions over it
(the absorb, pad and squeeze calls of `Impl.Sha3.AArch64.Stream`), for
`sponge_taint_decide ns`; `sponge_taint_summaries ns callee from base` only
that of absorb, and takes the others from `base` (for a callee that differs
from `base`'s only in its absorb); `sponge_taint_summaries ns callee saving`
those of a permutation that writes (and restores) the callee-saved
registers (`spongeSumSavingCmds`), and `… saving using l₁ …` proves those
of the permutation with the summaries `lᵢ` (e.g. of its rounds, so that the
summaries of the permutation for each set of callee-saved registers do not
each analyse them again). -/
syntax "sponge_taint_summaries " ident ident (" from " ident)? (&" saving")?
  (" using " ident+)? : command

elab_rules : command
  | `(sponge_taint_summaries $ns $callee $[from $base]? $[saving%$sv]? $[using $ls*]?) => do
    let permUsing := (ls.getD #[]).toList.map (·.getId.toString)
    unless permUsing.isEmpty || sv.isSome do
      throwError "sponge_taint_summaries: `using` needs `saving`"
    let (cmds, aliases) := if sv.isSome then
        (spongeSumSavingCmds ns.getId.toString callee.getId.toString permUsing, [])
      else spongeSumCmds ns.getId.toString callee.getId.toString (base.map (·.getId.toString))
    for cmd in cmds do
      match Parser.runParserCategory (← getEnv) `command cmd with
      | .ok stx => elabCommand stx
      | .error e => throwError "sponge_taint_summaries: {e}"
    -- The summaries of `base`, under the names of `ns`.
    liftTermElabM do
      for (a, b) in aliases do
        let b ← realizeGlobalConstNoOverload (mkIdent b.toName)
        let name := (← getCurrNamespace) ++ a.toName
        let type := (← getConstInfo b).type
        addDecl <| .thmDecl { name, levelParams := [], type, value := mkConst b }

/-- `taint_decide_sum` with the summaries of `sponge_taint_summaries ns` and
of ML-KEM's functions. -/
elab "sponge_taint_decide " ns:ident : tactic => do
  let ns := ns.getId.toString
  let mut names := #[]
  for n in (spongeSumNames.map fun n => s!"{ns}.{n}") ++ mlkemSumNames do
    if !(← resolveGlobalName n.toName).isEmpty then names := names.push n
  let tac := s!"taint_decide_sum [{", ".intercalate names.toList}]"
  match Parser.runParserCategory (← getEnv) `tactic tac with
  | .ok stx => Tactic.evalTactic stx
  | .error e => throwError "sponge_taint_decide: {e}"

end VG.Proof.Sha3.AArch64
