module
public import VerifiedGarbage.Impl.Ed25519.AArch64.Field
public import VerifiedGarbage.Impl.Ed25519.AArch64.PointTable
public import VerifiedGarbage.Impl.Ed25519.AArch64.Power
public import VerifiedGarbage.Spec.Ed25519


/-!
# Cached points

A cached point `[Y - X, Y + X, 2dT, 2Z]` is added with eight
multiplications (`pointAddCached`): all but the last, which gives `T`, are a function,
`vg_ed25519_add_cached`, which its callers share.
-/

@[expose] public section

namespace VG.Impl.Ed25519.AArch64

open VG.AArch64

/-- Add the cached point in slots 4–7 (`[Y - X, Y + X, 2dT, 2Z]` of `q`) to
the point in slots 0–3: the specification's `pointAdd p q`, in place.
Slots 8–15 are temporary. -/
def pointAddCachedOps : List FieldOp := [
  .sub 8 1 0, .mul 8 8 4,
  .add 9 1 0, .mul 9 9 5,
  .mul 10 3 6, .mul 11 2 7,
  .sub 12 9 8, .sub 13 11 10, .add 14 11 10, .add 15 9 8,
  .mul 0 12 13, .mul 1 14 15, .mul 2 13 14, .mul 3 12 15]

/-- `vg_ed25519_add_cached`: the cached point in slots 4–7 added to the one in slots 0–3, but for
the sum's `T`, which is slot 12 times slot 15. -/
def addCachedFn : Prog isa := .block (fieldCode pointAddCachedOps.dropLast)

def addCachedCall : Prog isa := .call "vg_ed25519_add_cached" addCachedFn

/-- `pointAddCachedOps` but for `T`, when a doubling follows, which does not read it. -/
def pointAddCachedP : Prog isa := linked addCachedCall

/-- `pointAddCachedOps`. -/
def pointAddCached : Prog isa := linked (.seq addCachedCall (mulC (offset 3) (offset 12) (offset 15)))

/-- The table entry addressed by `x8` to slots 4–7. -/
def pointFromTableQ : List Instr :=
  (List.range 4).flatMap fun j => fromTableWords (32 * j) ++ stores (192 + 32 * j) .x4 .x5 .x6 .x7

end VG.Impl.Ed25519.AArch64
