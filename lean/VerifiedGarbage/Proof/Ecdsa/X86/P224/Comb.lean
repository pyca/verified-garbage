module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Ecdsa.X86.SCombWCT
import VerifiedGarbage.Proof.Ecdsa.X86.GMul
import VerifiedGarbage.Proof.Ecdsa.X86.SComb
public import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
public import VerifiedGarbage.Proof.Ecdsa.X86.P224.Verified
public import VerifiedGarbage.Impl.Ecdsa.P224.X86Comb
public import VerifiedGarbage.Proof.P224.HComb2
import VerifiedGarbage.Proof.P224.Prime
import VerifiedGarbage.Proof.Weierstrass.HambShortS
import VerifiedGarbage.Proof.Ecdsa.X86.P224.CombLit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Ecdsa.X86.SCombWCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.CombFunctionCT
meta import VerifiedGarbage.Proof.Ecdsa.X86.P224.Verified
meta import VerifiedGarbage.Impl.Ecdsa.P224.X86Comb
meta import VerifiedGarbage.Proof.Ecdsa.X86.P224.CombLit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData

/-!
# ECDSA over P-224 on x86 (32-bit): the comb

P-224 with the comb of one accumulator, its additions woven with the next
comb's selection (`TCombCfg.combSW`: 18 combs of six teeth and a top comb of
4, `p224Comb`), whose last addition fails only for `k = 1235` and `n - 1235`
(`comb_last`), which `Cfg.sFix` sets after it (`FixOk`, from
`Proof/P224/HComb2.lean`): the comb's shape and tables, the taint checks of
its code and of the stages of the signature around it, and the stack the
signature uses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86.P224

open VG VG.X86 VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

theorem p224Comb_ok : CfgOk p224Comb :=
  (((((p224_ok).withComb p224d).withShort _).withFix _).withWoven _).withSelFn _

theorem p224Comb_shape : CombOk p224Comb p224d :=
  ⟨by decide, by decide, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun _ _ => by decide, fun _ _ _ => by decide⟩

theorem comb_spec : Proof.P224.hcomb2Spec = sSpec 6 18 4 := by decide

/-- Only `k = 1235` and `k = n - 1235` below `n` make the comb's last addition
exceptional. -/
theorem comb_last :
    evCheckX Spec.P224.curve.n ((2 ^ (2 * (6 * 18 + 4)) - 1 - Spec.P224.curve.n) / 2) 6
      (fun b => 2 * evDig 6 0 b) ((Spec.P224.curve.n + 1) / 2 : Nat) 1235 = true := by
  decide +kernel

/-- The field's functions. -/
def mulCode : Prog isa := Impl.Weierstrass.X86.Mont.mulFn (p224Comb.scombCfg p224d 18 4).F.k
  (p224Comb.scombCfg p224d 18 4).F.m
def addCode : Prog isa := Impl.Weierstrass.X86.Mont.addFn (p224Comb.scombCfg p224d 18 4).F.k
  (p224Comb.scombCfg p224d 18 4).F.m
def subCode : Prog isa := Impl.Weierstrass.X86.Mont.subFn (p224Comb.scombCfg p224d 18 4).F.k
  (p224Comb.scombCfg p224d 18 4).F.m
materialize_code mulCode
materialize_code addCode
materialize_code subCode

/-- The field's functions write no XMM register. -/
theorem fns_scalar : ∀ op, NoXmm.scalarP (Impl.Weierstrass.X86.opCode (p224Comb.scombCfg p224d 18 4).F op) = true :=
  TCombSW.scalarP_opCode (F := (p224Comb.scombCfg p224d 18 4).F) (show NoXmm.scalarP mulCode = true by lit_decide)
    (show NoXmm.scalarP addCode = true by lit_decide) (show NoXmm.scalarP subCode = true by lit_decide)

theorem comb_facts (hL : Law p224Comb.C) : SFacts p224Comb p224d 18 4 := by
  have hR : GRows Spec.P224.curve (ptN Spec.P224.curve Proof.P224.hcomb2P) (sSpec 6 18 4) Impl.P224.hcomb2 := by
    rw [← comb_spec]; exact Proof.P224.hcomb2Rows hL
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, hR⟩,
    SSafe.of_prime hL hR.onP hR.dbl hR.ord Proof.P224.n_prime (by decide) (by decide),
    fun _ hk hx => lastSafeX_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk
      (hx _ _ _ rfl).1 (hx _ _ _ rfl).2,
    fun _ _ _ h => by
      cases h
      exact ⟨by decide, by decide, by decide, ⟨by decide, by decide⟩, Proof.P224.mul1235 hL,
        Proof.P224.mulN1235 hL⟩,
    fun _ => ⟨by decide, by decide, fun op _ => fns_scalar op⟩, fun h => by cases h⟩

theorem p224Comb_tables (hL : Law p224Comb.C) : CombTbls p224Comb := by
  intro d hd
  have he : p224d = d := Option.some.inj hd
  subst d
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun h => absurd h (by decide), fun J w' h => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (18, 4) = some (J, w') from h))
  exact comb_facts hL

abbrev p224W : List (BitVec 64) := p224Comb.combWords p224d

theorem p224Comb_consts : p224Comb.combConsts = [("VG_P224_COMB", p224W)] := rfl

theorem p224W_length : p224W.length = 4672 :=
  (tcombWords_length_sum _ _ _ _).trans (by decide)

/-- The comb's code, and its pieces. -/
def sprepCode : Prog isa := p224Comb.sPrep (Cfg.sN 6 18 4)
def scombCode : Prog isa := p224Comb.scomb p224d 18 4
def initCode : Prog isa := .block ((p224Comb.scombCfg p224d 18 4).topPtr 18 p224Comb.sPtr ++
  [.mov .esi (.imm (BitVec.ofNat 32 (Impl.Weierstrass.X86.TCombCfg.hctr 18 1)))])
def topCode : Prog isa := (p224Comb.scombCfg p224d 18 4).lTop 18 4 p224Comb.sPtr
def entCode : Prog isa := (p224Comb.scombCfg p224d 18 4).hentry 2
def headCode : Prog isa := .block ([Impl.Weierstrass.X86.decCounter] ++ (p224Comb.scombCfg p224d 18 4).hdigit 2 ++ (p224Comb.scombCfg p224d 18 4).selSetupR ++
  [.store (Impl.X25519.X86.sc (p224Comb.sPtr + 4)) .edx])
def restCode : Prog isa :=
  .seq (.block (p224Comb.scombCfg p224d 18 4).selOne) <|
    .seq (Impl.Weierstrass.X86.Mont.subCall (p224Comb.scombCfg p224d 18 4).F (p224Comb.scombCfg p224d 18 4).neg (p224Comb.scombCfg p224d 18 4).zero (p224Comb.scombCfg p224d 18 4).E.y) <|
    .seq (.block ((p224Comb.scombCfg p224d 18 4).hsignMask 2)) <|
    .seq (.block (Impl.Weierstrass.X86.sel (2 * p224Comb.n) (p224Comb.scombCfg p224d 18 4).E.y (p224Comb.scombCfg p224d 18 4).E.y (p224Comb.scombCfg p224d 18 4).neg))
      (.block Impl.Weierstrass.X86.TCombCfg.hlast)
def maddCode : Prog isa := (p224Comb.scombCfg p224d 18 4).maddS
def rtailCode : Prog isa :=
  .seq (.block [Impl.Weierstrass.X86.testCounter]) <| .ite .e (.block []) <|
    .seq (Impl.Weierstrass.X86.fprog (p224Comb.scombCfg p224d 18 4).F (Impl.Weierstrass.dblZAIP (p224Comb.scombCfg p224d 18 4).S (p224Comb.scombCfg p224d 18 4).A (p224Comb.scombCfg p224d 18 4).D.x)) <|
    .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 18)),
      Impl.Weierstrass.X86.testCounter]
def tailCode : Prog isa :=
  .seq (Impl.Weierstrass.X86.fprog (p224Comb.scombCfg p224d 18 4).F (Impl.Weierstrass.ztohIP (p224Comb.scombCfg p224d 18 4).A (p224Comb.scombCfg p224d 18 4).D.x)) (.block (p224Comb.scombCfg p224d 18 4).outFix)
def fixCode : Prog isa := .block (p224Comb.sFix (Cfg.sN 6 18 4) 1235 Impl.P224.hcomb2G1235.1 Impl.P224.hcomb2G1235.2)
/-- The selection's pieces, which the additions are woven with. -/
def chunksCode : List (List Instr) := (p224Comb.scombCfg p224d 18 4).selChunks (p224Comb.sPtr + 4) 17
/-- The field operations of the additions. -/
def opsCode : List (Prog isa) :=
  (Impl.Weierstrass.maddZIP (p224Comb.scombCfg p224d 18 4).S (p224Comb.scombCfg p224d 18 4).A
    (p224Comb.scombCfg p224d 18 4).E (p224Comb.scombCfg p224d 18 4).D.x).map (Impl.Weierstrass.X86.opCode (p224Comb.scombCfg p224d 18 4).F)
materialize_code sprepCode
materialize_code scombCode
materialize_code initCode
materialize_code topCode
materialize_code entCode
materialize_code headCode
materialize_code restCode
materialize_code maddCode
materialize_code rtailCode
materialize_code tailCode
materialize_code fixCode
materialize_value chunksCode
materialize_value opsCode

/-- The taint checks of the comb's code. -/
theorem combCT : CombSWCT p224Comb p224d 18 4 where
  prep := RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  sprep := by
    change RelCT isa _ sprepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  init := fun b => by
    change RelCT isa _ initCode _
    cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  top := fun b => by
    change RelCT isa _ topCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  adv := fun b => by
    cases b <;> exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  ent := fun b => by
    change RelCT isa _ entCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  head := fun b => by
    change RelCT isa _ headCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  ops := fun b op hop => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hop
    rw [show Impl.Weierstrass.X86.opCode (p224Comb.scombCfg p224d 18 4).F _ = opsCode.getD k (.block []) by
      rw [opsCode, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl]
    replace hk : k < 17 := hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  chunks := fun b k hk => by
    have e : (((p224Comb.scombCfg p224d 18 4).selChunks (p224Comb.sPtr + 4) 17)[k]'hk) = chunksCode.getD k [] := by
      rw [chunksCode]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [e]
    rw [VG.Proof.Weierstrass.X86.TCombSW.selChunks_length] at hk
    clear e
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  stores := fun b => by
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  rest := fun b => by
    change RelCT isa _ restCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  madd := fun b => by
    change RelCT isa _ maddCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  rtail := fun b => by
    change RelCT isa _ rtailCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := fun b => by
    change RelCT isa _ tailCode _
    cases b <;> exact RelCT.taint (A := sseTaint) _ (fun _ _ h => h) (by native_taint_decide)
  sp := by
    change SpOk scombCode (20 + _)
    exact ⟨NoSp.of_all (by lit_decide), by lit_decide⟩
  short := rfl
  woven := rfl
  fix := fun _ _ _ h => by
    cases h
    change RelCT isa _ fixCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- The constant time of the comb, as the stages take it. -/
theorem p224Comb_gMul (hL : Law p224Comb.C) {scratchSecond : Bool} :
    GMulRel p224Comb p224d scratchSecond :=
  GMulRel.of_body (d := p224d) p224Comb_ok rfl
    (gMulSW_rel p224Comb_ok hL (p224Comb_tables hL) rfl rfl combCT)

def signPrepCode : Prog isa := p224Comb.signPrep
def signTailCode : Prog isa := p224Comb.signTail
materialize_code signPrepCode
materialize_code signTailCode

/-- The taint checks of the stages of the signature around the comb. -/
theorem signCT : SignStagesCT p224Comb where
  prep := by
    change RelCT isa _ signPrepCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)
  tail := by
    change RelCT isa _ signTailCode _
    exact RelCT.taint (A := taint) _ (fun _ _ h => h) (by native_taint_decide)

/-- No instruction of the signature writes `esp`, and its calls use 24 bytes of stack. -/
theorem signComb_sp : SpOk signP224Comb p224Comb.stk := ⟨NoSp.of_all (by lit_decide), by lit_decide⟩

/-- No instruction writes `ebp`. -/
theorem signComb_fp : noFp signP224Comb = true := by lit_decide

end VG.Proof.Ecdsa.X86.P224
