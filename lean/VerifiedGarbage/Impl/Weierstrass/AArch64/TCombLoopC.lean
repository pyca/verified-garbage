module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoopW

/-!
# Hamburg's signed comb as one loop of rounds, its products woven with the selections, on AArch64

`TCombLoopW.lean`'s comb for the curves whose mixed addition is a sequence of calls of the field's
product (`fprogShared`): the pass over the table that selects the next entry (`selEntryL`) is cut in
eight chunks, and the first eight products of the addition are calls of one function (`prodSelBody`)
that is the product woven with a chunk. The chunk's offset in the row is the function's argument
`x1`, and the row is the one of the comb in `x19` (`packR`), so that no register has to hold the
table's address between the calls: the function keeps it in `x26`, which it saves in lane 0 of `v18`.
The comb calls the whole addition too.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.TCombCfg

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- The product's instructions (`prodBody`). -/
def prodCode (P : ProdField) : List Instr := match prodBody P with
  | .block is => is
  | _ => []

/-- The entries of a chunk of the table's row. -/
def chunk : Nat := K.H / 8

/-- `x26` = the address of byte `x1` of the table's row of the comb in the low 12 bits of `x19`. -/
def chunkAddr : List Instr :=
  [.ubfx .x2 .x19 0 12, .movz .x .x17 (BitVec.ofNat 16 K.tblBytes) 0, .mul .x .x17 .x2 .x17,
    .adrSym .x26 K.tsym, .add .x .x26 .x26 .x17, .add .x .x26 .x26 .x1]

/-- The selection from `k` entries at `x26`. -/
def chunkSel (k : Nat) : List Instr := (List.range k).flatMap fun e => K.selEntryL (16 * K.M.n * e) .x26

/-- `vg_<curve>_prod_select`: the product, woven with the selection from a chunk of the row. -/
def prodSelBody (P : ProdField) : Prog isa :=
  .block (.vop (.ins .d2 .v18 0 .x26) :: K.chunkAddr ++
    (Impl.Weave.weave (prodCode P) (K.chunkSel K.chunk) ++ [.umov .x .x26 .v18 0]))

/-- A call of the product woven with chunk `j`. -/
def prodSelCall (P : ProdField) (o a b j : Nat) : Prog isa :=
  .seq (.block [.movz .x .x1 (BitVec.ofNat 16 (16 * K.M.n * (K.chunk * j))) 0]) <|
  .seq (.block [.addImm .x (prodO P.n) .x0 o, .addImm .x (prodA P.n) .x0 a, .addImm .x (prodB P.n) .x0 b])
    (.call (P.name ++ "_select") (K.prodSelBody P))

/-- The codes of the operations, the products woven with the chunks from `j` on while there are any. -/
def opsSel (P : ProdField) : List FOp → Nat → List (Prog isa)
  | [], _ => []
  | .mul o a b :: ops, j =>
    if j < 8 then K.prodSelCall P o a b j :: opsSel P ops (j + 1) else prodCall P o a b :: opsSel P ops j
  | op :: ops, j => opShared P K.M op :: opsSel P ops j

/-- `A = A + E` (`maddZIP`), its products woven with the selection (`fprogShared`). -/
def maddSel (P : ProdField) : Prog isa :=
  .seq (.block (((prodKept P.n).map fun k => .vop (.ins .d2 k.2.1 k.2.2 k.1)) ++ prodLoad P)) <|
  .seq (progs (K.opsSel P (maddZIP K.S K.A K.E K.zzz) 0))
    (.block ((prodKept P.n).map fun k => .umov .x k.1 k.2.1 k.2.2))

/-- The selection's index at zero, and its accumulators as `selHeadL` starts them. -/
def selZeroL : List Instr :=
  .vop (.movi0 (selL K.M.n).idx) :: (List.range K.M.n).flatMap (selInit (K.one <<< (64 * K.M.n)) K.M.n)

/-- `prepR`, for the selection in chunks. -/
def prepC (s : Nat) : List Instr :=
  K.hdigitR s ++ ([.addImm .x .x3 .x21 0] ++ ([.movz .x .x5 1 0] ++ (selBcast ++ (packX3 ++ K.selZeroL))))

/-- `finR`, for the selection in chunks. -/
def finC (s : Nat) : List Instr :=
  (List.range K.M.n).map (fun i => .strq ((selL K.M.n).acc.getD i .v0) .x0 (K.E.x + 16 * i)) ++
    (unpackR ++ K.negYBy (K.hsignMaskR s))

/-- `weaveR`, with the products of the addition woven with the selection. -/
def weaveC (P : ProdField) (s : Nat) : Prog isa :=
  .seq (.block (K.prepC s)) <| .seq (K.maddSel P) (.block (K.finC s))

/-- The comb of `s` rounds, its additions calls of the function `name`, their products woven with the
selections, for a field with a shared product. The link is the comb's caller's to keep. -/
def combLC (name : String) (s : Nat) : Prog isa := match prodField? K.M with
  | some P => K.combLWith (fun M ops => fprogB M ops true) (.call name (K.weaveC P s)) s
  | none => K.combL s

end VG.Impl.Weierstrass.AArch64.TCombCfg
