module

public import VerifiedGarbage.Impl.Frame.X86_64

/-!
# Frame records in the functions a function calls, by name (x86-64)

`recordNamed names d c` gives each function `c` calls that is in `names` and
is `plain` a frame record (`framedP`), whether or not it calls another. So the
frame pointer leads a profiler that stops in such a function, a leaf too, to
the function that called it, where `recordCalls` leaves a leaf's caller out.
The functions not in `names` are the code they were, but for the functions
they call, as code that shares them needs.
-/

@[expose] public section

namespace VG.Impl.Frame.X86_64

open VG.X86_64

/-- `c`, in which each function called that is in `names` and `plain` saves a
frame record. `f` does the same to the functions such a function calls. -/
def recordNamedWith (f : Prog isa → Prog isa) (names : List String) : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => .seq (recordNamedWith f names a) (recordNamedWith f names b)
  | .ite c t e => .ite c (recordNamedWith f names t) (recordNamedWith f names e)
  | .loop b c => .loop (recordNamedWith f names b) c
  | .call n b => .call n (if names.contains n && plain b then framedP (f b) else recordNamedWith f names b)
  | .frame i b k => .frame i (recordNamedWith f names b) k
  | .icall i n b nx => .icall i n (if names.contains n && plain b then framedP (f b)
      else recordNamedWith f names b) (recordNamedWith f names nx)

/-- `recordNamedWith`, up to `d` functions that save a record nested in one
another. -/
def recordNamed (names : List String) : Nat → Prog isa → Prog isa
  | 0, c => c
  | d + 1, c => recordNamedWith (recordNamed names d) names c

end VG.Impl.Frame.X86_64
