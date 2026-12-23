module

public import VerifiedGarbage.Impl.Fe48.X86_64.Pts

/-!
# Programs of vectors of four field elements, written as blocks

A program here is a list of statements on vectors of four field elements (`St`): linear combinations of vectors whose
lanes may be permuted or chosen from two (`VE`), and products of four elements. `gen` writes it as the blocks of
`Pts.lean`: between two products, a linear block that leaves the next product's factors in the registers and every
vector that is needed later in a slot of the working space, then the product. It also gives what the proofs check:
each linear block's elements as linear combinations of those before (`OOut`), and a label for every element, which
is a node of the graph of the values the program computes (`GNd`, `Proof/Fe48/X86_64/Ssa.lean`).

Nothing here is trusted or proved: the kernel checks the blocks' code against the elements (`linChk`), and the
labels against the nodes (`LabOk`).

A vector is in a slot or a place of registers with all four lanes in their own lanes. A linear combination's terms are
vectors computed before the block it is in, and in the program each vector is computed once.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.Lanes

open VG VG.X86_64
open VG.Impl.Fe48.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-- A vector: a variable's, its lanes permuted (lane `k` from lane `i_k`), or the lanes of the mask `m` from `b` and
the others from `a`. -/
inductive VE where
  | var (v : Nat)
  | perm (e : VE) (i0 i1 i2 i3 : Nat)
  | sel (a b : VE) (m : Nat)
  | zero
  deriving Repr, Inhabited

/-- A statement: a linear combination, a product, or a square, into the variable `dst`. -/
inductive St where
  | lin (dst : Nat) (ts : List (VE × Int))
  | mul (dst : Nat) (a b : VE)
  | sqr (dst : Nat) (a : VE)
  /-- Lane `k` of `dst` is the sum of `c` times lane `j` of `v`, over the triples `(v, j, c)` of the `k`-th list. -/
  | lanes (dst : Nat) (ls : List (List (Nat × Nat × Int)))
  deriving Repr, Inhabited

/-- A term of a linear combination of elements (`Tm`): element `i`, `c` times, subtracted if `s`. -/
structure OTm where
  i : Nat
  c : Nat
  s : Bool
  deriving Repr, Inhabited, BEq

/-- An element a linear block leaves (`Out`): its place and lane, and what it is of the elements before. -/
structure OOut where
  b : Nat
  k : Nat
  l : List OTm
  deriving Repr, Inhabited

/-- A node of the values: an input, a product, or a linear combination of nodes. -/
inductive GNd where
  | inp (k : Nat)
  | mul (a b : Nat)
  | lin (l : List OTm)
  deriving Repr, Inhabited

inductive GK where
  | sqr
  | mul
  | lin (code : List Instr) (outs : List OOut)
  deriving Inhabited

/-- A block, and the labels of the elements it makes. -/
structure GBlk where
  kind : GK
  labs : List Nat
  deriving Inhabited

/-- Lane `k` of `e`: a variable and its lane. -/
def VE.lane : VE → Nat → Option (Nat × Nat)
  | .var v, k => some (v, k)
  | .perm e i0 i1 i2 i3, k => e.lane ([i0, i1, i2, i3].getD k 0)
  | .sel a b m, k => if m.testBit k then b.lane k else a.lane k
  | .zero, _ => none

/-- The variables of `e`. -/
def VE.vars : VE → List Nat
  | .var v => [v]
  | .perm e .. => e.vars
  | .sel a b _ => a.vars ++ b.vars
  | .zero => []

def St.dst : St → Nat
  | .lin d _ | .mul d .. | .sqr d _ | .lanes d _ => d

def St.uses : St → List Nat
  | .lin _ ts => ts.flatMap fun t => t.1.vars
  | .mul _ a b => a.vars ++ b.vars
  | .sqr _ a => a.vars
  | .lanes _ ls => ls.flatMap fun l => l.map (·.1)

def St.isProd : St → Bool
  | .lin .. | .lanes .. => false
  | _ => true

/-- An element: a variable's lane, in a place. -/
structure Elt where
  v : Nat
  k : Nat
  b : Nat
  deriving Repr, Inhabited, BEq

structure GS where
  nodes : Array GNd := #[]
  /-- Each variable's nodes. -/
  vn : Array (Array Nat) := #[]
  /-- Where each variable is, if in a place. -/
  loc : Array (Option Nat) := #[]
  /-- The elements. -/
  K : List Elt := []
  blks : Array GBlk := #[]
  deriving Inhabited

/-- The geometry: `n` limbs, slots of `n` places from place `p0` on, `ns` of them; masks at `r10 + mo`. -/
structure Geo where
  n : Nat
  p0 : Nat
  ns : Nat
  /-- The registers for temporaries. -/
  tmps : List Nat := (List.range 16).map (16 + ·)
  deriving Inhabited

abbrev M := StateT GS (Except String)

def setA {α : Type} [Inhabited α] (a : Array α) (i : Nat) (x : α) : Array α :=
  if i < a.size then a.set! i x else (a ++ Array.replicate (i - a.size) default).push x

def getA {α : Type} [Inhabited α] (a : Array α) (i : Nat) : α := a[i]?.getD default

def nodesOf (v : Nat) : M (Array Nat) := do
  let s ← get
  let ns := getA s.vn v
  if ns.size = 4 then return ns else throw s!"variable {v} has no value"

def eltIdx (K : List Elt) (v k : Nat) : Option Nat := K.findIdx? fun e => e.v == v && e.k == k

/-- The last statement that uses each variable (outputs at `fin`). -/
def lastUses (body : List St) (outs : List Nat) (fin : Nat) : Array Nat := Id.run do
  let mut a : Array Nat := #[]
  for (st, i) in body.zipIdx do
    for v in st.uses do a := setA a v (max (getA a v) i)
  for v in outs do a := setA a v fin
  return a

/-! ## The code of a linear block, a limb at a time -/

/-- Temporaries: registers 16 to 31. -/
structure CS where
  code : Array Instr := #[]
  free : List Nat := (List.range 16).map (16 + ·)

abbrev CM := StateT CS (Except String)

def emit (i : Instr) : CM Unit := modify fun s => { s with code := s.code.push i }

def tmp : CM Nat := do
  let s ← get
  match s.free with
  | r :: rs => set { s with free := rs }; return r
  | [] => throw "out of temporaries"

def rel (r : Nat) : CM Unit := if 16 ≤ r then modify fun s => { s with free := r :: s.free } else pure ()

/-- The masks there are, as lanes. -/
def masks : List Nat := [1, 2, 4, 8, 12, 6, 3]

/-- The mask `m` as masks there are. -/
def maskParts (m : Nat) : List Nat :=
  if masks.contains m then [m] else
  if m == 15 then [12, 3] else
  if m == 14 then [12, 2] else if m == 13 then [12, 1] else if m == 11 then [8, 3] else if m == 7 then [6, 1] else
  if m == 5 then [4, 1] else if m == 9 then [8, 1] else if m == 10 then [8, 2] else []

/-- Where the variables' limb `i` are: `.inr r`, a register holding it, or `.inl b`, the place of the vector. -/
def limbOf (g : Geo) (i : Nat) (cache : List (Nat × Nat)) (loc : Nat → Option Nat) (v : Nat) : Except String (Sum Nat Nat) :=
  match cache.lookup v with
  | some r => .ok (.inr r)
  | none => match loc v with
    | some b => if b < 32 then .ok (.inr (b + i)) else .ok (.inl (b + i))
    | none => .error s!"variable {v} is nowhere ({g.n})"

/-- Limb `i` of `e` into a register; `true` if it is a temporary of its own. -/
def evalVE (g : Geo) (al i : Nat) (cache : List (Nat × Nat)) (loc : Nat → Option Nat) : VE → CM (Nat × Bool)
  | .var v => do
    match limbOf g i cache loc v with
    | .error e => throw e
    | .ok (.inr r) => return (r, false)
    | .ok (.inl p) => do
      let t ← tmp
      emit (.evLoad (VG.Impl.Fe48.X86_64.v t) (at_ .rdi (al + 32 * (p - 32))))
      return (t, true)
  | .perm e i0 i1 i2 i3 => do
    let (r, own) ← evalVE g al i cache loc e
    if [i0, i1, i2, i3] == [0, 1, 2, 3] then return (r, own) else
    let t ← if own then pure r else tmp
    emit (prm t r i0 i1 i2 i3)
    return (t, true)
  | .sel a b m => do
    let (ra, owna) ← evalVE g al i cache loc a
    let ta ← if owna then pure ra else do let t ← tmp; emit (mov t ra); pure t
    let (rb, ownb) ← evalVE g al i cache loc b
    let parts := maskParts m
    if parts.isEmpty then throw s!"mask {m}" else
    for q in parts do
      let mr ← tmp
      emit (mk mr q)
      emit (bl ta rb mr)
      rel mr
    if ownb then rel rb
    return (ta, true)
  | .zero => do
    let t ← tmp
    emit (pxr t)
    return (t, true)

/-- `c` times the register `r` added to `acc`, or subtracted for `neg`, or into `acc` if it is empty. -/
def addScaled (acc : Option Nat) (r : Nat) (own : Bool) (c : Nat) (neg : Bool) : CM Nat := do
  -- c · r into a register
  let (x, xown) ← if c == 1 then pure (r, own) else do
    let bits := (List.range 8).filter fun k => c.testBit k
    let t ← tmp
    match bits with
    | [] => throw "a coefficient of zero"
    | k :: ks =>
      if k == 0 then emit (mov t r) else emit (psl t r k)
      for k' in ks do
        let u ← tmp
        emit (psl u r k')
        emit (pad t t u)
        rel u
    if own then rel r
    pure (t, true)
  match acc with
  | none =>
    if neg then
      let t ← tmp
      emit (pxr t)
      emit (psb t t x)
      if xown then rel x
      return t
    else if xown then return x else
      let t ← tmp
      emit (mov t x)
      return t
  | some a =>
    emit (if neg then psb a a x else pad a a x)
    if xown then rel x
    return a

/-- Limb `i` of a linear combination into a temporary. -/
def evalLin (g : Geo) (al i : Nat) (cache : List (Nat × Nat)) (loc : Nat → Option Nat) (ts : List (VE × Int)) : CM Nat := do
  let mut acc : Option Nat := none
  -- terms added before those subtracted
  let ts := ts.filter (fun t => 0 < t.2) ++ ts.filter (fun t => t.2 < 0)
  for (e, c) in ts do
    let (r, own) ← evalVE g al i cache loc e
    acc ← some <$> addScaled acc r own c.natAbs (c < 0)
  match acc with
  | some a => return a
  | none => throw "an empty linear combination"

/-! ## Blocks -/

/-- The pending linear combinations of a block. -/
structure Pend where
  v : Nat
  /-- Each lane's terms: a variable, its lane, and a coefficient. -/
  pl : List (List (Nat × Nat × Int))
  deriving Inhabited

/-- Terms with like terms collected, in the order they first appear. -/
def collect (ts : List (Nat × Nat × Int)) : List (Nat × Nat × Int) :=
  let ks := ts.foldl (fun acc (v, j, _) => if acc.contains (v, j) then acc else acc ++ [(v, j)]) []
  (ks.map fun (v, j) => (v, j, (ts.filter fun t => t.1 == v && t.2.1 == j).foldl (fun a t => a + t.2.2) 0)).filter
    (·.2.2 != 0)

/-- The lanes of a vector combination. -/
def perLane (ts : List (VE × Int)) : List (List (Nat × Nat × Int)) :=
  [0, 1, 2, 3].map fun k => collect (ts.filterMap fun (e, c) => (e.lane k).map fun (v, j) => (v, j, c))

/-- Terms with the pending combinations substituted. -/
def subst (pend : List Pend) (ts : List (Nat × Nat × Int)) : List (Nat × Nat × Int) :=
  collect (ts.flatMap fun (v, j, c) => match pend.find? (·.v == v) with
    | some p => (p.pl.getD j []).map fun (v', j', c') => (v', j', c * c')
    | none => [(v, j, c)])

/-- The mask of a set of lanes. -/
def maskOf (S : List Nat) : Nat := S.foldl (fun m k => m ||| (1 <<< k)) 0

/-- One vector with each lane's pick (variable and lane), or zero where there is none. -/
def pickVE (picks : List (Option (Nat × Nat))) : VE := Id.run do
  let vs := picks.foldl (fun acc p => match p with
    | some (v, _) => if acc.contains v then acc else acc ++ [v]
    | none => acc) []
  let full := picks.all (·.isSome)
  let mut acc : Option VE := if full then none else some .zero
  for v in vs do
    let S := (List.range 4).filter fun k => match picks.getD k none with | some (v', _) => v' == v | none => false
    let lane (k : Nat) : Nat := match picks.getD k none with | some (v', j) => if v' == v then j else k | none => k
    let e : VE := .perm (.var v) (lane 0) (lane 1) (lane 2) (lane 3)
    acc := some (match acc with | none => e | some a => .sel a e (maskOf S))
  return acc.getD .zero

/-- Each lane's terms as vectors and coefficients: a layer for each coefficient, as many as a lane needs. -/
def layers (pl : List (List (Nat × Nat × Int))) : List (VE × Int) := Id.run do
  let cs := pl.foldl (fun acc l => l.foldl (fun acc t => if acc.contains t.2.2 then acc else acc ++ [t.2.2]) acc) []
  let mut out : List (VE × Int) := []
  for c in cs do
    let mut rest := pl.map fun l => l.filter (·.2.2 == c)
    for _ in List.range (rest.foldl (fun m l => max m l.length) 0) do
      let picks := rest.map fun l => l.head?.map fun (v, j, _) => (v, j)
      out := out ++ [(pickVE picks, c)]
      rest := rest.map (·.drop 1)
  return out

/-- A variable's lane `k`, as a term of the elements `K` (for a vector in `K`) or as its node's terms (pending). -/
def termsOf (K : List Elt) (pend : List Pend) (v k : Nat) : Except String (List OTm) :=
  match pend.find? (·.v == v) with
  | some p => (p.pl.getD k []).foldlM (init := []) fun acc (v', k', c) =>
      match eltIdx K v' k' with
      | some j => .ok (acc ++ [⟨j, c.natAbs, c < 0⟩])
      | none => .error s!"term {v'}.{k'} of {v} is not an element"
  | none => match eltIdx K v k with
    | some j => .ok [⟨j, 1, false⟩]
    | none => .error s!"{v}.{k} is not an element"

/-- A free slot's place, other than those `used`. -/
def freeSlot (g : Geo) (used : List Nat) : Except String Nat :=
  match (List.range g.ns).find? (fun f => !used.contains (g.p0 + g.n * f)) with
  | some f => .ok (g.p0 + g.n * f)
  | none => .error "out of slots"

/-- The linear block before a product of `a` and `b` (`b` none for a square, both none for the end), after the
pending linear combinations `pend`: the elements it leaves are the factors, then every variable used after
statement `e`. `outs` places variables at the end. -/
def linBlock (g : Geo) (al : Nat) (lu : Array Nat) (e : Nat) (pend : List Pend) (a b : Option VE)
    (outs : List (Nat × Nat)) : M Unit := do
  let s ← get
  let K := s.K
  -- new nodes of the pending combinations
  for p in pend do
    if (getA s.vn p.v).size = 4 then throw s!"variable {p.v} computed twice"
    let mut ns : Array Nat := #[]
    for k in [0, 1, 2, 3] do
      match p.pl.getD k [] with
      | [(v', k', 1)] =>
        -- a copy: the node of the lane
        let nv ← nodesOf v'
        ns := ns.push (getA nv k')
      | ts =>
        let mut l : List OTm := []
        for (v', k', c) in ts do
          if pend.any (·.v == v') then throw s!"{p.v} uses {v'} of its own block"
          let nv ← nodesOf v'
          l := l ++ [⟨getA nv k', c.natAbs, c < 0⟩]
        let s ← get
        ns := ns.push s.nodes.size
        set { s with nodes := s.nodes.push (.lin l) }
    modify fun s => { s with vn := setA s.vn p.v ns }
  let s ← get
  -- what is live after statement `e`
  let live : List Nat := ((List.range s.vn.size).filter fun v =>
    (getA s.vn v).size = 4 && e < getA lu v && outs.all (·.1 != v))
  -- places: vectors that stay, and new slots for the others
  let mut used : List Nat := K.map (·.b)
  let mut place : List (Nat × Nat) := []
  let mut stores : List Nat := []
  for v in live do
    match getA s.loc v with
    | some b => if 32 ≤ b then place := place ++ [(v, b)] else
        let b' ← liftM (freeSlot g used); used := b' :: used; place := place ++ [(v, b')]; stores := stores ++ [v]
    | none => let b' ← liftM (freeSlot g used); used := b' :: used; place := place ++ [(v, b')]; stores := stores ++ [v]
  for (v, b') in outs do
    match getA s.loc v with
    | some b => if b == b' then place := place ++ [(v, b')] else
        if 32 ≤ b' && used.contains b' then throw s!"output place {b'} is in use" else place := place ++ [(v, b')]; stores := stores ++ [v]
    | none => if 32 ≤ b' && used.contains b' then throw s!"output place {b'} is in use" else place := place ++ [(v, b')]; stores := stores ++ [v]
  -- the elements after the block
  let factor (e : VE) (b : Nat) : Except String (List (OOut × Nat)) :=
    [0, 1, 2, 3].mapM fun k => do
      let (v, k') ← match e.lane k with | some x => pure x | none => throw "a factor with a zero lane"
      let l ← termsOf K pend v k'
      let nv := getA s.vn v
      pure (⟨b, k, l⟩, getA nv k')
  let fa ← match a with | some e => liftM (factor e 0) | none => pure []
  let fb ← match b with | some e => liftM (factor e 8) | none => pure []
  let rest ← place.flatMapM fun (v, b) => [0, 1, 2, 3].mapM fun k => do
    let l ← liftM (termsOf K pend v k)
    pure ((⟨b, k, l⟩ : OOut), getA (getA s.vn v) k)
  let all := fa ++ fb ++ rest
  -- the code, a limb at a time
  let loc (v : Nat) : Option Nat := getA s.loc v
  let mut code : Array Instr := #[]
  for i in List.range g.n do
    let mut cs : CS := { free := g.tmps }
    -- pending combinations that are stored or are factors, into temporaries
    let need := pend.filter fun p => stores.contains p.v || (a.map (·.vars.contains p.v)).getD false ||
      (b.map (·.vars.contains p.v)).getD false
    let mut cache : List (Nat × Nat) := []
    for p in need do
      let (r, cs') ← liftM ((evalLin g al i cache loc (layers p.pl)).run cs)
      cs := cs'; cache := cache ++ [(p.v, r)]
    -- stores
    for v in stores do
      let b := (place.lookup v).getD 0
      let (r, own, cs') ← liftM ((do let (r, own) ← evalVE g al i cache loc (.var v); pure (r, own)).run cs) >>= fun x => pure (x.1.1, x.1.2, x.2)
      cs := cs'
      cs := { cs with code := cs.code.push (if b < 32 then mov (b + i) r else
        .evStore (at_ .rdi (al + 32 * (b + i - 32))) (VG.Impl.Fe48.X86_64.v r)) }
      if own then cs := { cs with free := r :: cs.free }
    -- the first factor into a temporary (or left in place), the second into its registers, then the first: both
    -- may read the registers of the product before
    -- a factor that is a variable in a slot is loaded straight into its register, after the other factor
    let slotOf (e : Option VE) : Option Nat := match e with
      | some (.var v) => if cache.lookup v |>.isSome then none else match loc v with
        | some p => if 32 ≤ p then some (p + i) else none
        | none => none
      | _ => none
    let stepA : CM Nat := match a with
      | none => pure i
      | some e => if (slotOf a).isSome then pure i else do
        let (r, own) ← evalVE g al i cache loc e
        if r == i then pure i else if own then pure r else do let t ← tmp; emit (mov t r); pure t
    let (ra, cs1) ← liftM (stepA.run cs)
    let stepB : CM Unit := match b with
      | none => pure ()
      | some e => match slotOf b with
        | some p => emit (.evLoad (VG.Impl.Fe48.X86_64.v (8 + i)) (at_ .rdi (al + 32 * (p - 32))))
        | none => do
          let (r, own) ← evalVE g al i cache loc e
          emit (mov (8 + i) r)
          if own then rel r
    let ((), cs2) ← liftM (stepB.run cs1)
    let cs3 := match slotOf a with
      | some p => { cs2 with code := cs2.code.push (.evLoad (VG.Impl.Fe48.X86_64.v i) (at_ .rdi (al + 32 * (p - 32)))) }
      | none => if ra == i then cs2 else { cs2 with code := cs2.code.push (mov i ra) }
    code := code ++ cs3.code
  -- the block, and the elements as variables' lanes (the factors as no variable's)
  let outsO := all.map (·.1)
  let labs := all.map (·.2)
  let newK : List Elt := (fa ++ fb).map (fun (o, _) => (⟨1000000, o.k, o.b⟩ : Elt)) ++
    place.flatMap fun (v, b) => [0, 1, 2, 3].map fun k => (⟨v, k, b⟩ : Elt)
  let mut loc' := s.loc
  for v in List.range s.vn.size do
    loc' := setA loc' v none
  for (v, b) in place do loc' := setA loc' v (some b)
  set { s with K := newK, loc := loc', blks := s.blks.push ⟨.lin code.toList outsO, labs⟩ }

/-- A product of the factors in the registers into `dst`. -/
def prodBlock (sq : Bool) (dst : Nat) : M Unit := do
  let s ← get
  let K := s.K
  let labA := (List.range 4).map fun k => (s.blks.back?.map (·.labs.getD k 0)).getD 0
  let labB := (List.range 4).map fun k => (s.blks.back?.map (·.labs.getD (if sq then k else 4 + k) 0)).getD 0
  let mut ns : Array Nat := #[]
  let mut nodes := s.nodes
  for k in List.range 4 do
    ns := ns.push nodes.size
    nodes := nodes.push (.mul (labA.getD k 0) (labB.getD k 0))
  let K' : List Elt := ((List.range 4).map fun k => ⟨dst, k, 0⟩) ++ K.drop (if sq then 4 else 8)
  let lab' := ns.toList
  let b : GBlk := ⟨if sq then .sqr else .mul, lab'⟩
  set ({ s with nodes := nodes, vn := setA s.vn dst ns, loc := setA s.loc dst (some 0) } : GS)
  modify fun s => { s with K := K' }
  modify fun s => { s with blks := s.blks.push b }

/-- The program's blocks, from the inputs (variables in slots, in that order), with the outputs at their places. -/
def gen (g : Geo) (al : Nat) (inputs : List (Nat × Nat)) (body : List St) (outs : List (Nat × Nat)) : Except String GS := do
  let lu := lastUses body (outs.map (·.1)) body.length
  let s0 : GS := Id.run do
    let mut s : GS := {}
    for ((v, b), j) in inputs.zipIdx do
      let mut ns : Array Nat := #[]
      for k in List.range 4 do
        ns := ns.push s.nodes.size
        s := { s with nodes := s.nodes.push (.inp (4 * j + k)) }
      let es : List Elt := (List.range 4).map fun k => ⟨v, k, b⟩
      s := { s with vn := setA s.vn v ns, loc := setA s.loc v (some b) }
      s := { s with K := s.K ++ es }
    return s
  let go : M Unit := do
    let mut pend : List Pend := []
    for (st, e) in body.zipIdx do
      match st with
      | .lin d ts => pend := pend ++ [⟨d, (perLane ts).map (subst pend)⟩]
      | .lanes d ls => pend := pend ++ [⟨d, ls.map (subst pend)⟩]
      | .mul d a b =>
        linBlock g al lu e pend (some a) (some b) []
        pend := []
        prodBlock false d
      | .sqr d a =>
        linBlock g al lu e pend (some a) none []
        pend := []
        prodBlock true d
    linBlock g al lu body.length pend none none outs
  let ((), s) ← go.run s0
  return s

end VG.Impl.Fe48.X86_64.Lanes
