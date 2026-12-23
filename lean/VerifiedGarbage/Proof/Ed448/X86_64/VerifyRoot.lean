module

import VerifiedGarbage.Proof.Ed448.X86_64.FieldVariant
public import VerifiedGarbage.Proof.X448.X86_64.SqnMul
public import VerifiedGarbage.Proof.Ed448.Root
public import VerifiedGarbage.Impl.Ed448.X86_64.VerifyEquation
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.X448.X86_64.Inv
import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Lit
import VerifiedGarbage.Proof.X448.X86_64.Lit

/-!
# Ed448 verification's equation on x86-64: the square root's power

`rootCallFor`, inlined, writes only the temporaries of X448's inversion (slots
14–21), the product's words and the bytes between, and the counter `rbx`
(`rootCallFor_ok`); slot 21 ends as `rootPow` of slot 12. Decoding takes any
power with that effect on the slots (`RootOk`).
-/

@[expose] public section

namespace VG.Proof.Ed448.X86_64

open VG VG.X86_64 VG.Impl.Ed448.X86_64
open VG.Proof.X448.X86_64 (Env WKeep Scr E powEnv stepsEnv opStep powCall_ok rootChain_stepOk stepsEnv_keep)
open VG.Impl.X448.X86_64 (rootChain)

/-- The slots after the power. -/
def rootEnv (e : Env) : Env := powEnv 12 (rootChain 12) e

/-- What decoding needs of the square root's power `rt`: its effect on the slots,
keeping what `WKeep` says. -/
def RootOk (rt : Prog isa) : Prop :=
  ∀ {s : State} {base : Addr}, Scr s base →
    WP isa rt s fun s' => WKeep base s s' ∧ E s'.mem base = rootEnv (E s.mem base)

/-- The power by calls of `vg_gf448_r64_sqn_mul`, inlined. -/
theorem rootCallFor_ok (v : Impl.Ed448.X86_64.FieldVariant) : RootOk (rootCallFor v).inline := fun hs =>
  powCall_ok (FieldVariant.field_ok v) (FieldVariant.field_keepsX v) v.powName 12 (rootChain 12) (rootChain_stepOk 12) [PPK, CNT]
    (by simp [PPK, CNT]) hs

theorem rootEnv_eval (e : Env) : rootEnv e 21 = rootPow (e 12) := by
  simp only [↓reduceIte, rootEnv, powEnv, rootChain, stepsEnv, opStep,
    Fun.update_apply]
  rfl

theorem rootEnv_keep (e : Env) (i : Proof.X448.X86_64.Index) (hi : i.val < 14) : rootEnv e i = e i := by
  rw [rootEnv, powEnv, stepsEnv_keep hi (rootChain 12) (rootChain_stepOk 12),
    Fun.update_of_ne fun h => absurd hi (by rw [h]; decide)]

end VG.Proof.Ed448.X86_64
