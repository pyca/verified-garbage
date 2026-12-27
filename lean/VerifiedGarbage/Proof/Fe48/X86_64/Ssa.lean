module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts

-- separate module: facts about programs in single assignment, generic, apart from the checker that uses them

/-!
# Programs of blocks as graphs of values

A long program of blocks (`Pts.lean`) is easier to reason about as the values it computes: a list of nodes
(`Nd`), each an input, a product of two earlier nodes, or a linear combination of earlier nodes (`evF`'s
shape). `vals` computes the nodes' values in order, for a list in which every
node refers only to earlier ones (`Back`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64

/-- A node: input `k`, the product of nodes `a` and `b`, or a linear combination of nodes. -/
inductive Nd where
  | inp (k : Nat)
  | mul (a b : Nat)
  | lin (l : List Tm)

section
variable {m : Nat} [NeZero m]

/-- A node's value, from those of the others. -/
def Nd.val (env : Nat → Fin m) (V : Nat → Fin m) : Nd → Fin m
  | .inp k => env k
  | .mul a b => V a * V b
  | .lin l => evF V l

/-- The values of the nodes `ds` after the values `v`, each from those before it. -/
def vals (env : Nat → Fin m) : List Nd → List (Fin m) → List (Fin m)
  | [], v => v
  | d :: ds, v => vals env ds (v ++ [d.val env fun a => v.getD a 0])

end

/-- Every node refers only to nodes before it, the first after `o` others. -/
def Nd.back (t : Nat) : Nd → Bool
  | .inp _ => true
  | .mul a b => a < t && b < t
  | .lin l => l.all fun x => x.i < t

def Back (ns : List Nd) : Prop := ∀ t < ns.length, (ns.getD t (.inp 0)).back t = true

instance (ns : List Nd) : Decidable (Back ns) := inferInstanceAs (Decidable (∀ t < ns.length, _))

end VG.Proof.Fe48.X86_64
