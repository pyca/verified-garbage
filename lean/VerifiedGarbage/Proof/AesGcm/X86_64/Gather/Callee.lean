module
public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
public import VerifiedGarbage.Impl.AesGcm.X86_64
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract


/-!
# AES-GCM on x86-64: a function called, by its contract

Untrusted: everything here is checked by Lean. An implementation of a
function that meets the contract `k` in constant time, with what a caller's
proof needs of its code besides (`CallFn`): its stack depth, that it writes
`rsp` only in its frames, and that it loads no `mxcsr`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64
open VG.Impl.AesGcm.X86_64 (Fn)

/-- An implementation of a function, by the contract `k`, that writes `rsp`
only in its frames, uses at most `d` bytes of stack and loads no `mxcsr`. -/
structure CallFn (k : Contract isa) (d : Nat) where
  fn : Fn
  ok : ∀ s, k.pre s → ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ k.post s s'
  ct : ConstantTime isa k.pre k.pub fn.code
  sp : SpSafe fn.code
  xd : fn.code.x86_64Depth ≤ d
  mx : fn.code.allInstrs (fun i => !loadsMxcsr i) = true
  fp : fn.code.allInstrs (fun i => !Taint.clobbers i .rbp) = true
  spAll : fn.code.all (fun i => !X86_64.isa.writesSp i) = true

end VG.Proof.AesGcm.X86_64.Gather
