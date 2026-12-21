module

public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Absorb
public import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Sha3.AArch64.Variant
meta import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Absorb
meta import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Lit

/-! # Keccak-f[1600] on AArch64, in general registers: the backend of the sponge -/

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Scalar

open VG VG.AArch64
open VG.Impl.Sha3.AArch64.Scalar

-- The rounds spill to their own frame, at the stack pointer, and keep `x28` and every vector
-- register but the two they use.
taint_summary Sums.rounds : VectorTaint.taint (Taint.ofRegs [], RegSet.ofList []) Impl.Sha3.AArch64.Scalar.core
  keeping ((VectorTaint.ofRegs [.x28]).1,
    RegSet.ofList [VReg.v0, .v1, .v2, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v29, .v30])

sponge_taint_summaries Sums Impl.Sha3.AArch64.Scalar.callee saving using Sums.rounds

theorem callerSums : Taint.AllOk VectorTaint.taint (Callers.sums Impl.Sha3.AArch64.Scalar.callee) :=
  Callers.sums_ok (by
    exact
      .cons (Sums.absorb23.restrict (by decide) (by decide)) <|
      .cons (Sums.absorb24.restrict (by decide) (by decide)) <|
      .cons (Sums.absorb28.restrict (by decide) (by decide)) <|
      .cons (Sums.absorb27.restrict (by decide) (by decide)) <|
      .cons (Sums.absorb24_26.restrict (by decide) (by decide)) <|
      .cons (Sums.pad28.restrict (by decide) (by decide)) <|
      .cons (Sums.pad27.restrict (by decide) (by decide)) <|
      .cons (Sums.pad26.restrict (by decide) (by decide)) <|
      .cons (Sums.squeeze28.restrict (by decide) (by decide)) <|
      .cons (Sums.squeeze27.restrict (by decide) (by decide)) <|
      .cons (Sums.squeeze26.restrict (by decide) (by decide)) <|
      .cons (Sums.perm28s.restrict (by decide) (by decide)) <|
      .cons (Sums.perm27s.restrict (by decide) (by decide)) <|
      .cons (Sums.perm26s.restrict (by decide) (by decide)) <|
      .cons (Sums.permS.restrict (by decide) (by decide)) <|
      .cons (Sums.perm28.restrict (by decide) (by decide)) <|
      .cons (Sums.perm27.restrict (by decide) (by decide)) <|
      .cons (Sums.perm26.restrict (by decide) (by decide)) <|
      .cons (Sums.perm.restrict (by decide) (by decide)) <|
      .nil)

/-- The backend in general registers. -/
def backend : Permutation where
  callee := Impl.Sha3.AArch64.Scalar.callee
  features := []
  scrub := by lit_decide
  blocksScrub := by intro _ _ h; cases h; lit_decide
  ok := fun s h => permute_ok false s h
  depthOf := by lit_decide
  plain := by lit_decide
  notLeaf := by lit_decide
  noDit := by lit_decide
  callerSums := callerSums
  blocksOk := by intro _ _ h s hp; cases h; exact absorbBlocks_ok false s hp
  blocksDepthOf := by intro _ _ h; cases h; lit_decide
  blocksNoDit := by intro _ _ h; cases h; lit_decide
  absorbTaint := by sponge_taint_decide Sums
  padTaint := by sponge_taint_decide Sums
  squeezeTaint := by sponge_taint_decide Sums
  mldsaNttTaint := Callers.mldsaNttTaint _ callerSums
  mldsaBallTaint := Callers.mldsaBallTaint _ callerSums
  mldsaBallNextTaint := Callers.mldsaBallNextTaint _ callerSums
  mldsaMaskTaint := Callers.mldsaMaskTaint _ callerSums
  mldsaSeedsTaint := Callers.mldsaSeedsTaint _ callerSums
  mldsaTrHashTaint := Callers.mldsaTrHashTaint _ callerSums
  mldsaVerifyHashTaint := Callers.mldsaVerifyHashTaint _ callerSums
  mldsaSignDecodeTaint := Callers.mldsaSignDecodeTaint _ callerSums
  mldsaSignCommitTaint := Callers.mldsaSignCommitTaint _ callerSums

/-! ## For Go's functions, whose frames differ -/

sponge_taint_summaries SumsGo Impl.Sha3.AArch64.Scalar.calleeGo saving using Sums.rounds

theorem callerSumsGo : Taint.AllOk VectorTaint.taint (Callers.sums Impl.Sha3.AArch64.Scalar.calleeGo) :=
  Callers.sums_ok (by
    exact
      .cons (SumsGo.absorb23.restrict (by decide) (by decide)) <|
      .cons (SumsGo.absorb24.restrict (by decide) (by decide)) <|
      .cons (SumsGo.absorb28.restrict (by decide) (by decide)) <|
      .cons (SumsGo.absorb27.restrict (by decide) (by decide)) <|
      .cons (SumsGo.absorb24_26.restrict (by decide) (by decide)) <|
      .cons (SumsGo.pad28.restrict (by decide) (by decide)) <|
      .cons (SumsGo.pad27.restrict (by decide) (by decide)) <|
      .cons (SumsGo.pad26.restrict (by decide) (by decide)) <|
      .cons (SumsGo.squeeze28.restrict (by decide) (by decide)) <|
      .cons (SumsGo.squeeze27.restrict (by decide) (by decide)) <|
      .cons (SumsGo.squeeze26.restrict (by decide) (by decide)) <|
      .cons (SumsGo.perm28s.restrict (by decide) (by decide)) <|
      .cons (SumsGo.perm27s.restrict (by decide) (by decide)) <|
      .cons (SumsGo.perm26s.restrict (by decide) (by decide)) <|
      .cons (SumsGo.permS.restrict (by decide) (by decide)) <|
      .cons (SumsGo.perm28.restrict (by decide) (by decide)) <|
      .cons (SumsGo.perm27.restrict (by decide) (by decide)) <|
      .cons (SumsGo.perm26.restrict (by decide) (by decide)) <|
      .cons (SumsGo.perm.restrict (by decide) (by decide)) <|
      .nil)

/-- `backend`, for Go's functions. -/
def backendGo : Permutation :=
  { backend with
    callee := Impl.Sha3.AArch64.Scalar.calleeGo
    scrub := by lit_decide
    blocksScrub := by intro _ _ h; cases h; lit_decide
    ok := fun s h => permute_ok true s h
    depthOf := by lit_decide
    plain := by lit_decide
    notLeaf := by lit_decide
    noDit := by lit_decide
    blocksOk := by intro _ _ h s hp; cases h; exact absorbBlocks_ok true s hp
    blocksDepthOf := by intro _ _ h; cases h; lit_decide
    blocksNoDit := by intro _ _ h; cases h; lit_decide
    callerSums := callerSumsGo
    absorbTaint := by sponge_taint_decide SumsGo
    padTaint := by sponge_taint_decide SumsGo
    squeezeTaint := by sponge_taint_decide SumsGo
    mldsaNttTaint := Callers.mldsaNttTaint _ callerSumsGo
    mldsaBallTaint := Callers.mldsaBallTaint _ callerSumsGo
    mldsaBallNextTaint := Callers.mldsaBallNextTaint _ callerSumsGo
    mldsaMaskTaint := Callers.mldsaMaskTaint _ callerSumsGo
    mldsaSeedsTaint := Callers.mldsaSeedsTaint _ callerSumsGo
    mldsaTrHashTaint := Callers.mldsaTrHashTaint _ callerSumsGo
    mldsaVerifyHashTaint := Callers.mldsaVerifyHashTaint _ callerSumsGo
    mldsaSignDecodeTaint := Callers.mldsaSignDecodeTaint _ callerSumsGo
    mldsaSignCommitTaint := Callers.mldsaSignCommitTaint _ callerSumsGo }

/-- The backend in general registers, with FEAT_SHA3 for paired states. -/
def pairs : Permutation :=
  { backend with callee := Impl.Sha3.AArch64.Scalar.pairs }

/-- `pairs`, for Go's functions. -/
def pairsGo : Permutation :=
  { backendGo with callee := Impl.Sha3.AArch64.Scalar.pairsGo }

end VG.Proof.Sha3.AArch64.Scalar
