module

/-! # Whose dispatchers a list of implementations is for (x86-64) -/

-- separate module: registration files name `Dispatchers` in their lists' types, and import no other
-- module of `Impl/` publicly.

@[expose] public section

namespace VG.Impl.Frame.X86_64

/-- Whose dispatchers choose among a function's implementations: Rust's, which also
choose by microarchitecture (`Artifact.notWith`), or Go's, which choose by CPU
features alone, so that an implementation that only follows one vetoed on some
cores would run on every other CPU with its features. -/
inductive Dispatchers where
  | rust
  | go
  deriving DecidableEq, Repr

end VG.Impl.Frame.X86_64
