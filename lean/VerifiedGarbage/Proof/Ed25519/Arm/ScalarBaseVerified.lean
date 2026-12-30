module

public import VerifiedGarbage.Proof.Ed25519.Arm.CombCall

public import VerifiedGarbage.Impl.Ed25519.Arm.ScalarBase
import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
meta import VerifiedGarbage.Impl.Ed25519.Arm.ScalarBase
meta import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
public import VerifiedGarbage.Proof.Ed25519.Arm.ScalarBaseCTMul
meta import VerifiedGarbage.Proof.Ed25519.Arm.ScalarBaseCTMul
import VerifiedGarbage.Proof.Framework.Arm.TaintSym
meta import VerifiedGarbage.Proof.Framework.Arm.TaintSym
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Arm.Syms
meta import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Ed25519.CombDigits
import VerifiedGarbage.Proof.Ed25519.Arm.PointEncode
meta import VerifiedGarbage.Proof.Ed25519.Arm.PointEncode
import VerifiedGarbage.Proof.Ed25519.Arm.InitFields
meta import VerifiedGarbage.Proof.Ed25519.Arm.InitFields
public import VerifiedGarbage.TCB.Arm.Target
meta import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Ed25519.Arm.ScalarABI
meta import VerifiedGarbage.Proof.Ed25519.Arm.ScalarABI
import VerifiedGarbage.Proof.Ed25519.Arm.ScalarCodec
meta import VerifiedGarbage.Proof.Ed25519.Arm.ScalarCodec
public import VerifiedGarbage.Proof.Ed25519.Arm.ScalarBaseCTLit
meta import VerifiedGarbage.Proof.Ed25519.Arm.ScalarBaseCTLit
public import VerifiedGarbage.Proof.Framework.Arm.Contract
public import VerifiedGarbage.Proof.Framework.Arm.Scrub
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Ed25519.Arm.Points
meta import VerifiedGarbage.Proof.Ed25519.Arm.Points
import VerifiedGarbage.Proof.Ed25519.Arm.PackField
meta import VerifiedGarbage.Proof.Ed25519.Arm.PackField
import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Ed25519.Arm.FieldMemory
import VerifiedGarbage.Proof.Ed25519.Arm.FnCall
import VerifiedGarbage.Proof.Ed25519.Arm.FieldProg
import VerifiedGarbage.Proof.Ed25519.Arm.PointAffine
import VerifiedGarbage.Proof.Ed25519.Bytes
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.X25519.Arm.Mul
import VerifiedGarbage.Proof.X25519.Arm.Invert
meta import VerifiedGarbage.Proof.Ed25519.Arm.FieldMemory
meta import VerifiedGarbage.Proof.Ed25519.Arm.FnCall
meta import VerifiedGarbage.Proof.Ed25519.Arm.FieldProg
meta import VerifiedGarbage.Proof.Ed25519.Arm.PointAffine
meta import VerifiedGarbage.Proof.Ed25519.Bytes
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Arm.Call
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.NativeTaint
meta import VerifiedGarbage.Proof.Framework.Arm.RegUpd
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.X25519.Arm.Mul
meta import VerifiedGarbage.Proof.X25519.Arm.Invert
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.Ed25519.Contract
import VerifiedGarbage.Proof.Framework.Arm.Align
meta import VerifiedGarbage.Spec.Ed25519.Contract

/-! ### `Ed25519.Arm.ScalarBaseCTFrom`, which this module and modules that import it used -/

section

/-! Public scalar pointers remain public across point preparation. -/

@[expose] public section

namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

def pointFromPrepareCT : Prog isa :=
  .seq (.block [.str .r12 .r0 52]) (fieldCode false [.const 16 Spec.Ed25519.d])

end VG.Proof.Ed25519.Arm

end

end

/-! Merged from `Proof.Ed25519.Arm.ScalarBaseEngine`. -/

@[expose] public section

section
/-! All input scalar bits, exact point multiplication, and canonical encoding compose. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

variable {umaal : Bool}

def encodedValue (p : Spec.Ed25519.Point) : Nat :=
  (p.Y * Spec.X25519.pow p.Z (Spec.X25519.P - 2)).val +
    ((p.X * Spec.X25519.pow p.Z (Spec.X25519.P - 2)).val % 2) * 2 ^ 255

theorem encodedValue_spec (p : Spec.Ed25519.Point) :
    Spec.Ed25519.encodePoint p = Spec.Ed25519.encodeLE 32 (encodedValue p) := rfl

theorem scalarBaseEngine_ok {s : State} {base ptr T : BitVec 32} (hc : Ctx base s)
    (hp : s.gpr .r12 = ptr) (hfit : ptr.toNat + 32 ≤ 2 ^ 32)
    (hr : ∀ i < 32, InRegions (s.rd ++ s.wr) (State.addr ptr + BitVec.ofNat 64 i) 1)
    (hsep : (⟨State.addr ptr, 32⟩ : Region).Disjoint ⟨State.addr base, 8192⟩)
    (hT : TblAt s T) (hsym : s.syms combSym = T) (apart : (TBL T).Disjoint ⟨State.addr base, 8192⟩) :
    WP isa (scalarBaseEngine umaal) s fun t => CombKeep base s t ∧ Lim t.mem (State.addr base) FR ∧
      V t.mem (State.addr base) FR = encodedValue
        (Spec.Ed25519.pointMul (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem (State.addr ptr) 32)) Spec.Ed25519.basePoint) := by
  have fa : (FA base).Sub ⟨State.addr base, 8192⟩ := Offset.sub_base _ (by decide)
  refine WP.seq (WP.mono_syms (initFields_rest hc) fun a ⟨ak, ar, al, _⟩ sya => ?_)
  have hca := ak.ctx hc
  have up : a.gpr .r12 = ptr := (ar.gpr _ (by decide)).trans hp
  have ur : ∀ i < 32, InRegions (a.rd ++ a.wr) (State.addr ptr + BitVec.ofNat 64 i) 1 := by
    rw [ak.rest.rd, ak.rest.wr]; exact hr
  have uv : Spec.Ed25519.bytesAt a.mem (State.addr ptr) 32 = Spec.Ed25519.bytesAt s.mem (State.addr ptr) 32 := by
    unfold Spec.Ed25519.bytesAt
    exact List.map_congr_left fun n hn => ak.frame.bytes (R := ⟨State.addr ptr, 32⟩)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hsep.sub_right fa)
      (show (32 : Nat) ≤ 2 ^ 64 by decide) (List.mem_range.mp hn)
  have hTa : TblAt a T := hT.of_frame (by rw [ak.rest.rd, ak.rest.wr]) ak.frame fun r hr => by
    rw [List.mem_singleton.mp hr]; exact apart.sub_right fa
  rw [WP.seq_iff]
  refine WP.mono (combMultiply_ok hca al up hfit ur (.inl hsep) hTa (by rw [sya]; exact hsym) apart)
    fun v ⟨vk, vl, vrep⟩ => ?_
  refine WP.mono (pointEncode_ok (vk.ctx hca) vl) fun t ⟨tk, tl, tv⟩ => ?_
  refine ⟨(PointKeep.of_keep ak).toCombKeep.trans (vk.trans (PointKeep.of_ikeep tk).toCombKeep), tl, ?_⟩
  change V t.mem (State.addr base) FR = encodedValue (point (env v.mem base) 0 1 2 3) at tv
  rw [tv, ← uv]
  have hm := pointMul_rep (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt a.mem (State.addr ptr) 32))
    basePoint_rep
  unfold encodedValue
  rw [vrep.affine_x, vrep.affine_y, hm.affine_x, hm.affine_y]

end VG.Proof.Ed25519.Arm
end

/-! Merged from `Proof.Ed25519.Arm.ScalarBaseCTEngine`. -/
section
/-! Initialization, secret scalar multiplication, and encoding have public traces. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

variable {umaal : Bool}

def BaseCTPre (b p T : BitVec 32) (s : State) : Prop :=
  Ctx b s ∧ s.gpr .r12 = p ∧ p.toNat + 32 ≤ 2 ^ 32 ∧
    (∀ i < 32, InRegions (s.rd ++ s.wr) (State.addr p + BitVec.ofNat 64 i) 1) ∧
    (⟨State.addr p, 32⟩ : Region).Disjoint ⟨State.addr b, 8192⟩ ∧
    TblAt s T ∧ s.syms combSym = T ∧ (TBL T).Disjoint ⟨State.addr b, 8192⟩

/-- What the comb needs, in each run. -/
def CombCTPre (b p T : BitVec 32) (s : State) : Prop :=
  (Ctx b s ∧ s.gpr .r12 = p ∧ p.toNat + 32 ≤ 2 ^ 32 ∧
    (∀ i < 32, InRegions (s.rd ++ s.wr) (State.addr p + BitVec.ofNat 64 i) 1) ∧
    CombInputOk b p ∧ TblAt s T ∧ s.syms combSym = T ∧
    (TBL T).Disjoint ⟨State.addr b, 8192⟩) ∧ AllLim s.mem b

/-- Each run's step state, from its own start. -/
def CombRun (b T : BitVec 32) (i : Nat) (s : State) : Prop :=
  ∃ s₀ S v, CombEnv s₀ b T ∧ StepInv s₀ b T S i v s

/-- A step's result, in each run. -/
def StepPost (b T : BitVec 32) (i : Nat) (t : State) : Prop :=
  isa.eval .ne t = some (stepMore i) ∧ CombRun b T (i + 2) t

def initFieldsCT : Prog isa := initFields

materialize_code initFieldsCT
materialize_code combPrepare
materialize_code combStepPlain := combStep false
materialize_code combStepUmaal := combStep true
materialize_code passEndPlain := passEnd false
materialize_code passEndUmaal := passEnd true

/-- A step from public `r0`, counter `r10` and table address: the digits only reach masks. -/
theorem combStep_ct (b T : BitVec 32) (i : Nat) :
    CT (fun x y => CombRun b T i x ∧ CombRun b T i y) (combStep umaal) (fun _ _ => True) := by
  cases umaal <;>
    [apply RelCT.taint (A := taintSym [combSym]) (Taint.ofRegs [.r0, .r10]) _ (by native_taint_decide);
      apply RelCT.taint (A := taintSymU [combSym]) (Taint.ofRegs [.r0, .r10]) _ (by taint_decide)]
  all_goals
    rintro x y ⟨⟨_, _, _, _, hx⟩, ⟨_, _, _, _, hy⟩⟩
    refine ⟨Taint.agree_ofRegs fun r hr => ?_, fun n hn => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hx.ctx.r0.trans hy.ctx.r0.symm
      · exact hx.r10.trans hy.r10.symm
    · rw [List.mem_singleton.mp hn, hx.syms, hy.syms]

/-- A pass's end from public `r0` and counter `r10`: the doublings and the counter. -/
theorem passEnd_ct (b T : BitVec 32) :
    CT (fun x y => ∃ i, CombRun b T i x ∧ CombRun b T i y) (passEnd umaal) (fun _ _ => True) := by
  cases umaal <;>
    [apply ctRegsS [.r0, .r10] _ (by taint_decide_sum [doubleSum]); apply ctRegsU [.r0, .r10] _ (by taint_decide)]
  all_goals
    rintro x y ⟨_, ⟨_, _, _, _, hx⟩, ⟨_, _, _, _, hy⟩⟩ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hx.ctx.r0.trans hy.ctx.r0.symm
    · exact hx.r10.trans hy.r10.symm

private theorem stepMore_fact : ∀ i < 51, (stepMore i = false → i + 2 = 52 - i % 2) ∧
    (stepMore i = true → i + 2 < 51 ∧ (52 - (i + 2)) / 2 < (52 - i) / 2) := by decide

/-- A pass of the steps of the chunks of parity `r`, to its last. -/
theorem combPass_ct (b T : BitVec 32) (r : Nat) :
    CT (fun x y => ∃ i, i < 51 ∧ i % 2 = r ∧ CombRun b T i x ∧ CombRun b T i y) (.loop (combStep umaal) .ne)
      (fun x y => CombRun b T (52 - r) x ∧ CombRun b T (52 - r) y) := by
  refine RelCT.exists_ fun i₀ => ?_
  refine (RelCT.loop (M := isa) (Q := fun x y => CombRun b T (52 - r) x ∧ CombRun b T (52 - r) y)
    (fun n x y => ∃ i, i < 51 ∧ i % 2 = r ∧ (52 - i) / 2 = n ∧ CombRun b T i x ∧ CombRun b T i y)
    (fun n => ?_) ((52 - i₀) / 2)).mono (fun x y ⟨h1, h2, h3, h4⟩ => ⟨i₀, h1, h2, rfl, h3, h4⟩) fun _ _ h => h
  refine RelCT.exists_ fun i => ?_
  by_cases hi : i < 51 ∧ i % 2 = r ∧ (52 - i) / 2 = n
  · obtain ⟨hf, ht⟩ := stepMore_fact i hi.1
    have step : ∀ x, CombRun b T i x → WP isa (combStep umaal) x (StepPost b T i) :=
      fun x ⟨s₀, S, v, E, h⟩ => WP.mono (combStep_ok E h hi.1) fun t ⟨e, h'⟩ => ⟨e, s₀, S, _, E, h'⟩
    refine ((combStep_ct b T i).wp (F₁ := StepPost b T i) (F₂ := StepPost b T i)
      (fun x y h => ⟨step x h.1, step y h.2⟩)).mono
      (fun x y h => ⟨h.2.2.2.1, h.2.2.2.2⟩) fun u v h => ?_
    obtain ⟨-, ⟨eu, ru⟩, ⟨ev, rv⟩⟩ := h
    refine ⟨by rw [eu, ev], fun e => ?_, fun e => ?_⟩
    · rw [eu] at e
      obtain e2 := hf (Option.some.inj e)
      rw [e2, hi.2.1] at ru rv
      exact ⟨ru, rv⟩
    · rw [eu] at e
      obtain ⟨h1, h2⟩ := ht (Option.some.inj e)
      exact ⟨_, by rw [← hi.2.2]; exact h2, i + 2, h1, by omega_using [hi], rfl, ru, rv⟩
  · exact RelCT.of_false fun x y h => hi ⟨h.1, h.2.1, h.2.2.1⟩

/-- The two passes, from the odd chunks' first step. -/
theorem combPasses_ct (b T : BitVec 32) :
    CT (fun x y => CombRun b T 1 x ∧ CombRun b T 1 y) (combPasses umaal) (fun x y => Ctx b x ∧ Ctx b y) := by
  rw [combPasses]
  refine (RelCT.loop (M := isa) (Q := fun x y => Ctx b x ∧ Ctx b y)
    (fun n x y => (n = 2 ∧ CombRun b T 1 x ∧ CombRun b T 1 y) ∨ (n = 1 ∧ CombRun b T 0 x ∧ CombRun b T 0 y))
    (fun n => ?_) 2).mono (fun x y h => .inl ⟨rfl, h⟩) fun _ _ h => h
  refine RelCT.or ?_ ?_
  · by_cases hn : n = 2
    · subst hn
      have inner := (combPass_ct (umaal := umaal) b T 1).mono (P' := fun x y => 2 = 2 ∧ CombRun b T 1 x ∧
        CombRun b T 1 y) (fun x y h => ⟨1, by decide, rfl, h.2⟩) fun _ _ h => h
      have fin : ∀ x, CombRun b T 51 x → WP isa (passEnd umaal) x fun t =>
          isa.eval .ne t = some true ∧ CombRun b T 0 t := fun x ⟨s₀, S, v, E, h⟩ => by
        refine WP.mono (passEndOdd_ok (v₀ := v - Comb26.oddSumZ S 25) (by
          show StepInv s₀ b T S 51 (v - Comb26.oddSumZ S 25 + Comb26.oddSumZ S 25) x
          rw [sub_add_cancel]; exact h)) fun t ⟨e, h'⟩ => ⟨e, s₀, S, _, E, h'⟩
      refine RelCT.seq inner (((passEnd_ct b T).mono (P' := fun x y => CombRun b T 51 x ∧ CombRun b T 51 y)
        (fun x y h => ⟨51, h⟩) fun _ _ h => h).wp (fun x y h => ⟨fin x h.1, fin y h.2⟩) |>.mono
        (fun _ _ h => h) fun u v ⟨_, ⟨eu, ru⟩, ⟨ev, rv⟩⟩ => ⟨by rw [eu, ev], (fun e => by rw [eu] at e; cases e),
          fun _ => ⟨1, by decide, .inr ⟨rfl, ru, rv⟩⟩⟩)
    · exact RelCT.of_false fun x y h => hn h.1
  · by_cases hn : n = 1
    · subst hn
      have inner := (combPass_ct (umaal := umaal) b T 0).mono (P' := fun x y => 1 = 1 ∧ CombRun b T 0 x ∧
        CombRun b T 0 y) (fun x y h => ⟨0, by decide, rfl, h.2⟩) fun _ _ h => h
      have fin : ∀ x, CombRun b T 52 x → WP isa (passEnd umaal) x fun t =>
          isa.eval .ne t = some false ∧ Ctx b t := fun x ⟨s₀, S, v, E, h⟩ =>
        WP.mono (passEndEven_ok (s₀ := s₀) (T := T) (S := S) (w := v - Comb26.evenSumZ S 26) (by
          show StepInv s₀ b T S 52 (v - Comb26.evenSumZ S 26 + Comb26.evenSumZ S 26) x
          rw [sub_add_cancel]; exact h)) fun t ⟨e, h'⟩ => ⟨e, h'.ctx⟩
      refine RelCT.seq inner (((passEnd_ct b T).mono (P' := fun x y => CombRun b T 52 x ∧ CombRun b T 52 y)
        (fun x y h => ⟨52, h⟩) fun _ _ h => h).wp (fun x y h => ⟨fin x h.1, fin y h.2⟩) |>.mono
        (fun _ _ h => h) fun u v ⟨_, ⟨eu, cu⟩, ⟨ev, cv⟩⟩ => ⟨by rw [eu, ev], fun _ => ⟨cu, cv⟩,
          (fun e => by rw [eu] at e; cases e)⟩)
    · exact RelCT.of_false fun x y h => hn h.1

theorem combMultiplyInline_ct (b p T : BitVec 32) :
    CT (fun x y => CombCTPre b p T x ∧ CombCTPre b p T y) (combMultiplyInline umaal)
      (fun x y => Ctx b x ∧ Ctx b y) := by
  have hp : CT (fun x y => CombCTPre b p T x ∧ CombCTPre b p T y) combPrepare
      (fun x y => CombRun b T 1 x ∧ CombRun b T 1 y) := by
    apply ctBoth
    · apply ctRegs [.r0, .r12] _ (by native_taint_decide)
      intro x y h r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h.1.1.1.r0.trans h.2.1.1.r0.symm
      · exact h.1.1.2.1.trans h.2.1.2.1.symm
    · intro s ⟨⟨hc, hp, hf, hr, hsep, hT, hsym, apart⟩, hl⟩
      exact WP.mono (combPrepare_ok hc hl hp hf hr hsep hT hsym apart) fun w ⟨_, E, I⟩ =>
        ⟨w, _, _, E, I⟩
  rw [combMultiplyInline]
  exact RelCT.seq hp (combPasses_ct b T)

/-- Public inputs while the call's veneer has replaced `r12`. -/
def CombFnCTPre (b p T : BitVec 32) (s : State) : Prop :=
  Ctx b s ∧ s.mem.readW (State.addr b + BitVec.ofNat 64 combInput) 32 = p ∧ p.toNat + 32 ≤ 2 ^ 32 ∧
    (∀ i < 32, InRegions (s.rd ++ s.wr) (State.addr p + BitVec.ofNat 64 i) 1) ∧
    CombInputOk b p ∧
    TblAt s T ∧ s.syms combSym = T ∧ (TBL T).Disjoint ⟨State.addr b, 8192⟩ ∧ AllLim s.mem b

def combEnterCT : Prog isa :=
  .block (scratchAddr combReturn ++ [.str .lr .r12 0, .ldr .r12 .r0 combInput])
def combLeaveCT : Prog isa := .block (scratchAddr combReturn ++ [.ldr .lr .r12 0])
materialize_code combEnterCT
materialize_code combLeaveCT

theorem combMultiplyFn_ct (b p T : BitVec 32) :
    CT (fun x y => CombFnCTPre b p T x ∧ CombFnCTPre b p T y) (combMultiplyFn umaal)
      (fun x y => Ctx b x ∧ Ctx b y) := by
  have enter : CT (fun x y => CombFnCTPre b p T x ∧ CombFnCTPre b p T y) combEnterCT
      (fun x y => CombCTPre b p T x ∧ CombCTPre b p T y) := by
    apply ctBoth
    · apply ctRegs [.r0] _ (by native_taint_decide)
      intro x y h r hr
      rw [List.mem_singleton.mp hr]; exact h.1.1.r0.trans h.2.1.r0.symm
    · intro s ⟨hc, hp, hf, hr, hs, ht, hy, ha, hl⟩
      refine WP.mono_syms (combEnter_ok hc hp) fun u ⟨ur, uf, _, up⟩ syu => ?_
      have sub : ∀ r ∈ [combReturnRegion b], r.Sub ⟨State.addr b, 8192⟩ := by
        intro r hr; rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by decide)
      refine ⟨⟨hc.of_rest ur (by decide), up, hf, ?_, hs, ?_, by rw [syu]; exact hy, ha⟩,
        combTemp_lim (.inr rfl) uf hl⟩
      · rw [ur.rd, ur.wr]; exact hr
      · exact ht.of_frame (by rw [ur.rd, ur.wr]) uf fun r hr => ha.sub_right (sub r hr)
  have leave : CT (fun x y => Ctx b x ∧ Ctx b y) combLeaveCT (fun x y => Ctx b x ∧ Ctx b y) := by
    apply ctBoth
    · apply ctRegs [.r0] _ (by native_taint_decide)
      intro x y h r hr
      rw [List.mem_singleton.mp hr]; exact h.1.r0.trans h.2.r0.symm
    · intro s hc
      exact WP.mono (combLeave_ok hc) fun _ ⟨hr, _, _⟩ => hc.of_rest hr (by decide)
  exact RelCT.seq enter (RelCT.seq (combMultiplyInline_ct b p T) leave)

theorem combMultiply_ct (b p T : BitVec 32) :
    CT (fun x y => CombCTPre b p T x ∧ CombCTPre b p T y) (combMultiply umaal)
      (fun x y => Ctx b x ∧ Ctx b y) := by
  have spill : CT (fun x y => CombCTPre b p T x ∧ CombCTPre b p T y) (.block [.str .r12 .r0 combInput])
      (fun x y => CombFnCTPre b p T x.callEntry ∧ CombFnCTPre b p T y.callEntry) := by
    apply ctBoth
    · apply ctRegs [.r0] _ (by native_taint_decide)
      intro x y h r hr
      rw [List.mem_singleton.mp hr]; exact h.1.1.1.r0.trans h.2.1.1.r0.symm
    · intro s ⟨⟨hc, hp, hf, hr, hs, ht, hy, ha⟩, hl⟩
      refine WP.mono_syms (combStore_ok hc .r12 combInput (by decide) (by decide)) fun u ⟨ur, uf, um⟩ syu => ?_
      have sub : ∀ r ∈ [(⟨State.addr b + BitVec.ofNat 64 combInput, 4⟩ : Region)], r.Sub ⟨State.addr b, 8192⟩ := by
        intro r hr; rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by decide)
      have ce : Rest powersClob u u.callEntry := ⟨fun r hr => State.callEntry_gpr _ (by
        revert hr; cases r <;> decide), rfl, rfl, rfl⟩
      have hcu := hc.of_rest ur (by decide)
      have tu : TblAt u T := ht.of_frame (by rw [ur.rd, ur.wr]) uf fun r hr => ha.sub_right (sub r hr)
      refine ⟨hcu.of_rest ce (by decide), ?_, hf, ?_, hs, ⟨tu.fit, tu.rd, tu.words⟩, ?_, ha,
        combTemp_lim (.inl rfl) uf hl⟩
      · rw [State.callEntry_mem, um, Mem.readW_writeW_self32, hp]
      · rw [State.callEntry_rd, State.callEntry_wr, ur.rd, ur.wr]; exact hr
      · change u.syms combSym = T; rw [syu]; exact hy
  have retState {a b c : State} (h : isa.ret a b = some c) : b = c := by
    change (if b.gpr .lr = a.gpr .lr then some b else none) = some c at h
    split at h
    · exact Option.some.inj h
    · cases h
  refine RelCT.seq spill ?_
  intro x y tx ty u v hp ex ey
  cases ex with
  | call cx ex rx =>
    cases ey with
    | call cy ey ry =>
      rw [call_callEntry, Option.some.injEq] at cx cy
      subst cx; subst cy
      obtain ⟨ht, hq⟩ := combMultiplyFn_ct b p T _ _ _ _ _ _ hp ex ey
      obtain rfl := retState rx
      obtain rfl := retState ry
      exact ⟨by simpa only [isa, List.map_nil, List.nil_append, List.append_nil] using ht, hq⟩

theorem scalarBaseEngine_ct (base ptr T : BitVec 32) :
    CT (fun x y => BaseCTPre base ptr T x ∧ BaseCTPre base ptr T y)
      (scalarBaseEngine umaal) (fun _ _ => True) := by
  have hi : CT (fun x y => BaseCTPre base ptr T x ∧ BaseCTPre base ptr T y) initFieldsCT
      (fun x y => CombCTPre base ptr T x ∧ CombCTPre base ptr T y) := by
    apply ctBoth
    · apply ctRegs [.r0] _ (by native_taint_decide)
      intro x y h r hr
      rw [List.mem_singleton] at hr
      subst r
      exact h.1.1.r0.trans h.2.1.r0.symm
    · intro s ⟨hc, hp, hfit, hr, hsep, hT, hsym, apart⟩
      have fa : (FA base).Sub ⟨State.addr base, 8192⟩ := Offset.sub_base _ (by decide)
      refine WP.mono_syms (initFields_rest hc) fun a ⟨ak, ar, al, _⟩ sya => ⟨⟨ak.ctx hc,
        (ar.gpr _ (by decide)).trans hp, hfit, by rw [ak.rest.rd, ak.rest.wr]; exact hr, .inl hsep, ?_,
        by rw [sya]; exact hsym, apart⟩, al⟩
      exact hT.of_frame (by rw [ak.rest.rd, ak.rest.wr]) ak.frame fun r hr => by
        rw [List.mem_singleton.mp hr]; exact apart.sub_right fa
  have he : CT (fun x y => Ctx base x ∧ Ctx base y) (pointEncode umaal) (fun _ _ => True) := by
    cases umaal <;> [apply ctRegs [.r0] _ (by native_taint_decide); apply ctRegsU [.r0] _ (by taint_decide)]
    all_goals
      intro x y h r hr
      rw [List.mem_singleton] at hr
      subst r
      exact h.1.r0.trans h.2.r0.symm
  exact RelCT.seq hi (RelCT.seq (combMultiply_ct base ptr T) he)

end VG.Proof.Ed25519.Arm
end

/-! Merged from `Proof.Ed25519.Arm.ScalarBaseSetup`. -/
section
/-! The base-point multiplication wrapper's local contract and scratch setup. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

def scalarBaseLocal : Contract Arm.isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 32⟩
    let scalar : Region := ⟨State.addr (s.gpr .r1), 32⟩
    let ws : Region := ⟨State.addr (s.gpr .r2), 8192⟩
    s.rd = [scalar, TBL (s.syms combSym)] ∧ s.wr = [out, ws] ∧ out.Disjoint scalar ∧ out.Disjoint ws ∧
      scalar.Disjoint ws ∧ (s.gpr .r0).toNat + 32 ≤ 2 ^ 32 ∧
      (s.gpr .r1).toNat + 32 ≤ 2 ^ 32 ∧ (s.gpr .r2).toNat + 8192 ≤ 2 ^ 32 ∧
      (s.syms combSym).toNat + 39936 ≤ 2 ^ 32 ∧
      (∀ j < 26 * 192, s.mem.readW (State.addr (s.syms combSym) + BitVec.ofNat 64 (8 * j)) 64 = combWord j) ∧
      (TBL (s.syms combSym)).Disjoint out ∧ (TBL (s.syms combSym)).Disjoint ws
  post s t := Spec.Ed25519.bytesAt t.mem (State.addr (s.gpr .r0)) 32 =
    Spec.Ed25519.scalarBase (Spec.Ed25519.bytesAt s.mem (State.addr (s.gpr .r1)) 32)
  pub s t := s.sp = t.sp ∧ s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1 ∧ s.gpr .r2 = t.gpr .r2 ∧
    s.syms combSym = t.syms combSym

structure ScalarBasePre (s : State) : Prop where
  rd : s.rd = [⟨State.addr (s.gpr .r1), 32⟩, TBL (s.syms combSym)]
  wr : s.wr = [⟨State.addr (s.gpr .r0), 32⟩, ⟨State.addr (s.gpr .r2), 8192⟩]
  out_scalar : (⟨State.addr (s.gpr .r0), 32⟩ : Region).Disjoint ⟨State.addr (s.gpr .r1), 32⟩
  out_ws : (⟨State.addr (s.gpr .r0), 32⟩ : Region).Disjoint ⟨State.addr (s.gpr .r2), 8192⟩
  scalar_ws : (⟨State.addr (s.gpr .r1), 32⟩ : Region).Disjoint ⟨State.addr (s.gpr .r2), 8192⟩
  f0 : (s.gpr .r0).toNat + 32 ≤ 2 ^ 32
  f1 : (s.gpr .r1).toNat + 32 ≤ 2 ^ 32
  f2 : (s.gpr .r2).toNat + 8192 ≤ 2 ^ 32
  tfit : (s.syms combSym).toNat + 39936 ≤ 2 ^ 32
  words : ∀ j < 26 * 192, s.mem.readW (State.addr (s.syms combSym) + BitVec.ofNat 64 (8 * j)) 64 = combWord j
  tbl_out : (TBL (s.syms combSym)).Disjoint ⟨State.addr (s.gpr .r0), 32⟩
  tbl_ws : (TBL (s.syms combSym)).Disjoint ⟨State.addr (s.gpr .r2), 8192⟩

theorem ScalarBasePre.of {s : State} (h : scalarBaseLocal.pre s) : ScalarBasePre s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

theorem ScalarBasePre.tbl {s : State} (h : ScalarBasePre s) : TblAt s (s.syms combSym) :=
  ⟨h.tfit, ⟨_, by rw [h.rd]; simp, Region.contains_self _ _⟩, h.words⟩

/-- The table after code that writes only the workspace. -/
theorem ScalarBasePre.tbl_of {s t : State} (h : ScalarBasePre s) (hr : t.rd ++ t.wr = s.rd ++ s.wr)
    (hf : Frame [⟨State.addr (s.gpr .r2), 8192⟩] s.mem t.mem) : TblAt t (s.syms combSym) :=
  h.tbl.of_frame hr hf fun r hr => by rw [List.mem_singleton.mp hr]; exact h.tbl_ws

theorem scalarBaseSetup_ok {s : State} (h : ScalarBasePre s) :
    WP isa (.block scalarBaseSetup) s fun t =>
      Ctx (s.gpr .r2) t ∧ t.gpr .r12 = s.gpr .r1 ∧
      ScalarSaved (State.addr (s.gpr .r2)) s.gpr t.mem ∧
      t.mem.readW (State.addr (s.gpr .r2) + BitVec.ofNat 64 48) 32 = s.gpr .r0 ∧
      Rest [.r0, .r12] s t ∧ Frame [⟨State.addr (s.gpr .r2), 8192⟩] s.mem t.mem := by
  have hw : (⟨State.addr (s.gpr .r2), 8192⟩ : Region) ∈ s.wr := by rw [h.wr]; simp
  rw [scalarBaseSetup]
  refine WP.append (scalarSave_ok rfl h.f2 hw) fun u ⟨su, fu, gu, ku⟩ => ?_
  refine wp_str (a := State.addr (s.gpr .r2) + BitVec.ofNat 64 48) (by decide)
    (by rw [gu]; exact addr_add (by have := h.f2; omega_using [this]))
    (by rw [ku.wr]; exact in_base hw (by decide) (by decide)) fun v hv => ?_
  refine wp_mov (op2_reg _ _) fun w hw' => wp_mov (op2_reg _ _) fun t ht => WP.block_nil ?_
  have kt : Rest [.r0, .r12] s t := (ku.mono (by decide)).trans ((hv.rest _).trans
    ((hw'.rest (by decide)).trans (ht.rest (by decide))))
  have mt : t.mem = u.mem.writeW (State.addr (s.gpr .r2) + BitVec.ofNat 64 48) (s.gpr .r0) := by
    rw [ht.mem, hw'.mem, hv.mem, gu]
  refine ⟨⟨?_, h.f2, by rw [kt.wr]; exact hw⟩, ?_, ?_, ?_, kt, ?_⟩
  · rw [ht.other _ (by decide), hw'.gpr, hv.gpr, gu]
  · rw [ht.gpr, hw'.other _ (by decide), hv.gpr, gu]
  · intro i hi
    rw [mt, Mem.readW_writeW_sep (Offset.sep _ (d := 4 * i) (e := 48) (n := 4) (k := 4)
      (by omega_using [hi]) (by omega_using [hi]) (by omega_using [])) (by decide)]
    exact su i hi
  · rw [mt, Mem.readW_writeW_self32]
  · rw [mt]
    exact (fu.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by decide)⟩).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))

end VG.Proof.Ed25519.Arm
end

/-! Merged from `Proof.Ed25519.Arm.ScalarBaseCT`. -/
section
/-! The public ABI pointers survive the secret base-point computation. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

variable {umaal : Bool}

def BaseWrapCTPre (b p out T : BitVec 32) (s : State) : Prop :=
  scalarBaseLocal.pre s ∧ s.gpr .r0 = out ∧ s.gpr .r1 = p ∧ s.gpr .r2 = b ∧ s.syms combSym = T

def BaseWorkCTPre (b p out T : BitVec 32) (s : State) : Prop :=
  BaseCTPre b p T s ∧ s.mem.readW (State.addr b + BitVec.ofNat 64 48) 32 = out

def BaseFinishCTPre (b out : BitVec 32) (s : State) : Prop :=
  Ctx b s ∧ s.mem.readW (State.addr b + BitVec.ofNat 64 48) 32 = out

theorem scalarBaseSetup_ct (b p out T : BitVec 32) :
    CT (fun x y => BaseWrapCTPre b p out T x ∧ BaseWrapCTPre b p out T y)
      (.block scalarBaseSetup) (fun x y => BaseWorkCTPre b p out T x ∧ BaseWorkCTPre b p out T y) := by
  apply ctBoth
  · apply ctRegs [.r0, .r1, .r2] _ (by native_taint_decide)
    intro x y h r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h.1.2.1.trans h.2.2.1.symm
    · exact h.1.2.2.1.trans h.2.2.2.1.symm
    · exact h.1.2.2.2.1.trans h.2.2.2.2.1.symm
  · intro s ⟨h, ho, hp, hb, hT⟩
    have hs := ScalarBasePre.of h
    refine WP.mono_syms (scalarBaseSetup_ok hs) fun t ⟨hc, hptr, _, hout, hr, hf⟩ syt => ?_
    have hi : (⟨State.addr (s.gpr .r1), 32⟩ : Region) ∈ s.rd ++ s.wr := by rw [hs.rd]; simp
    have ht : BaseWorkCTPre (s.gpr .r2) (s.gpr .r1) (s.gpr .r0) (s.syms combSym) t := by
      refine ⟨⟨hc, hptr, hs.f1, ?_, hs.scalar_ws, hs.tbl_of (by rw [hr.rd, hr.wr]) hf, by rw [syt],
        hs.tbl_ws⟩, hout⟩
      intro i hib
      rw [hr.rd, hr.wr]
      exact in_base hi (by omega_using [hib]) (by omega_using [hib])
    rw [ho, hp, hb, hT] at ht
    exact ht

theorem scalarBaseWork_ct (b p out T : BitVec 32) :
    CT (fun x y => BaseWorkCTPre b p out T x ∧ BaseWorkCTPre b p out T y)
      (scalarBaseEngine umaal) (fun x y => BaseFinishCTPre b out x ∧ BaseFinishCTPre b out y) := by
  apply ctBoth
  · exact (scalarBaseEngine_ct b p T).mono (fun _ _ h => ⟨h.1.1, h.2.1⟩) (fun _ _ h => h)
  · intro s ⟨⟨hc, hp, hf, hr, hsep, hT, hsym, apart⟩, ho⟩
    refine WP.mono (scalarBaseEngine_ok hc hp hf hr hsep hT hsym apart) fun t ⟨tk, _, _⟩ => ?_
    exact ⟨tk.ctx hc, (tk.word 48 (.inl rfl) (by decide)).trans ho⟩

theorem scalarBaseFinish_ct (b out : BitVec 32) :
    CT (fun x y => BaseFinishCTPre b out x ∧ BaseFinishCTPre b out y)
      (.block scalarBaseFinish) (fun _ _ => True) := by
  have hh : CT (fun x y => BaseFinishCTPre b out x ∧ BaseFinishCTPre b out y)
      (.block [.ldr .r12 .r0 48])
      (fun x y => (x.gpr .r0 = b ∧ x.gpr .r12 = out) ∧ (y.gpr .r0 = b ∧ y.gpr .r12 = out)) := by
    apply ctBoth
    · apply ctRegs [.r0] _ (by native_taint_decide)
      intro x y h r hr
      rw [List.mem_singleton] at hr
      subst r
      exact h.1.1.r0.trans h.2.1.r0.symm
    · intro s ⟨hc, ho⟩
      refine ldr0_ok hc (by decide) fun t ht => WP.block_nil ?_
      exact ⟨(ht.other _ (by decide)).trans hc.r0, ht.gpr.trans ho⟩
  change CT _ (.block (([.ldr .r12 .r0 48] : List Instr) ++ (packField FR 0 ++ scalarRestore))) _
  refine ctBlockAppend hh ?_
  apply ctRegs [.r0, .r12] _ (by native_taint_decide)
  intro x y h r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h.1.1.trans h.2.1.symm
  · exact h.1.2.trans h.2.2.symm

theorem scalarBase_ct : ConstantTime isa scalarBaseLocal.pre scalarBaseLocal.pub (scalarBase umaal) := by
  have hct (b p out T : BitVec 32) :
      CT (fun x y => BaseWrapCTPre b p out T x ∧ BaseWrapCTPre b p out T y) (scalarBase umaal) (fun _ _ => True) :=
    VG.Arm.relCT_align.mpr <| RelCT.seq (scalarBaseSetup_ct b p out T)
      (RelCT.seq (scalarBaseWork_ct b p out T) (scalarBaseFinish_ct b out))
  intro s t tx ty a v hs ht ⟨_, h0, h1, h2, hT⟩ ex ey
  exact (hct (s.gpr .r2) (s.gpr .r1) (s.gpr .r0) (s.syms combSym) _ _ _ _ _ _
    ⟨⟨hs, rfl, rfl, rfl, rfl⟩, ⟨ht, h0.symm, h1.symm, h2.symm, hT.symm⟩⟩ ex ey).1

end VG.Proof.Ed25519.Arm
end

/-! Merged from `Proof.Ed25519.Arm.ScalarBaseMain`. -/
section
/-! Merged from `Proof.Ed25519.Arm.ScalarBaseFinish`. -/
section
/-! Canonical point output and restoration of the saved registers. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

abbrev scalarFinishClob : List Reg := [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r12, .lr]

theorem scalarBaseFinish_ok {b p : BitVec 32} {s : State} (hc : Ctx b s)
    (hl : Lim s.mem (State.addr b) FR) (hp : s.mem.readW (State.addr b + BitVec.ofNat 64 48) 32 = p)
    (hfit : p.toNat + 32 ≤ 2 ^ 32) (hw : (⟨State.addr p, 32⟩ : Region) ∈ s.wr)
    (hsep : (⟨State.addr p, 32⟩ : Region).Disjoint ⟨State.addr b, 8192⟩)
    {g : Reg → BitVec 32} (hs : ScalarSaved (State.addr b) g s.mem) :
    WP isa (.block scalarBaseFinish) s fun t =>
      (∀ i < 8, t.gpr (scalarSavedReg i) = g (scalarSavedReg i)) ∧ Rest scalarFinishClob s t ∧
      Frame [⟨State.addr p, 32⟩] s.mem t.mem ∧
      Spec.Ed25519.bytesAt t.mem (State.addr p) 32 = Spec.Ed25519.encodeLE 32 (V s.mem (State.addr b) FR) := by
  change WP isa (.block (.ldr .r12 .r0 48 :: (packField FR 0 ++ scalarRestore))) s _
  refine ldr0_ok hc (by decide) fun u hu => ?_
  have hcu := hc.of_rest (hu.rest (ws := [.r12]) (by decide)) (by decide)
  refine WP.append (packField_ok (p := p) (a := FR) (dst := 0) hcu (by decide) (hu.mem ▸ hl) (by decide)
    (hu.gpr.trans hp) (by omega_using [hfit])
    (fun i hi => by rw [hu.wr]; simpa only [Nat.zero_add] using in_base hw (by omega_using [hi]) (by omega_using [hi]))
    (by simpa only [BitVec.add_zero] using
      hsep.symm.sub_left (Offset.sub_base _ (by decide : FR + 64 ≤ 8192))))
    fun v ⟨kv, fv, vv⟩ => ?_
  have hcv := hcu.of_rest kv (by decide)
  have hs' : ScalarSaved (State.addr b) g v.mem :=
    (hu.mem ▸ hs).frame fv fun r hr i hi => by
      rw [List.mem_singleton.mp hr, BitVec.add_zero]
      exact hsep.symm.sub_left (Offset.sub_base _ (by omega_using [hi]))
  refine WP.mono (scalarRestore_ok hcv hs') fun t ⟨saved, kt, mt⟩ => ?_
  refine ⟨saved, (hu.rest (by decide)).trans ((kv.mono (by decide)).trans (kt.mono (by decide))), ?_, ?_⟩
  · rw [mt, ← hu.mem]; simpa only [BitVec.add_zero] using fv
  · rw [mt, scalar_packed_encode, ← hu.mem]
    have e : packedV v.mem (State.addr p) = V u.mem (State.addr b) FR := by
      simpa only [BitVec.add_zero] using vv
    exact congrArg (Spec.Ed25519.encodeLE 32) e

end VG.Proof.Ed25519.Arm
end

/-! Base-point multiplication, output encoding, and the complete ARM ABI. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

variable {umaal : Bool}

theorem scalarBase_correct {s : State} (h : ScalarBasePre s) :
    WP isa (scalarBase umaal) s fun t => abiPreserved s t ∧ scalarBaseLocal.post s t := by
  refine VG.Arm.wp_align.mpr ?_
  refine WP.seq (WP.mono_syms (scalarBaseSetup_ok h) fun u ⟨hcu, pu, su, ou, ku, fu⟩ syu => ?_)
  have input : (⟨State.addr (s.gpr .r1), 32⟩ : Region) ∈ s.rd ++ s.wr := by rw [h.rd]; simp
  refine WP.seq (WP.mono (scalarBaseEngine_ok hcu pu h.f1
    (fun n hn => by rw [ku.rd, ku.wr]; exact in_base input (by omega_using [hn]) (by omega_using [hn])) h.scalar_ws
    (h.tbl_of (by rw [ku.rd, ku.wr]) fu) (by rw [syu]) h.tbl_ws)
    fun v ⟨kv, lv, vv⟩ => ?_)
  have sv : ScalarSaved (State.addr (s.gpr .r2)) s.gpr v.mem :=
    su.frame kv.frame fun r hr i hi => by
      simp only [combRegions, combReturnRegion, combReturn, pointRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact Offset.disjoint _ (.inl (by omega_using [hi])) (by omega_using [hi]) (by decide)
  have ov : v.mem.readW (State.addr (s.gpr .r2) + BitVec.ofNat 64 48) 32 = s.gpr .r0 :=
    (kv.word 48 (.inl rfl) (by decide)).trans ou
  refine WP.mono (scalarBaseFinish_ok (kv.ctx hcu) lv ov h.f0
    (by rw [kv.rest.wr, ku.wr, h.wr]; simp) h.out_ws sv) fun t ⟨gt, kt, _, bt⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [kt.sp, kv.rest.sp, ku.sp]⟩, ?_⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact gt 0 (by decide)
    · exact gt 1 (by decide)
    · exact gt 2 (by decide)
    · exact gt 3 (by decide)
    · exact gt 4 (by decide)
    · exact gt 5 (by decide)
    · exact gt 6 (by decide)
    · rw [kt.gpr _ (by decide), kv.rest.gpr _ (by decide), ku.gpr _ (by decide)]
    · exact gt 7 (by decide)
  · have hb : Spec.Ed25519.bytesAt u.mem (State.addr (s.gpr .r1)) 32 =
        Spec.Ed25519.bytesAt s.mem (State.addr (s.gpr .r1)) 32 := by
      unfold Spec.Ed25519.bytesAt
      refine List.map_congr_left fun n hn => fu.bytes (R := ⟨State.addr (s.gpr .r1), 32⟩)
        (fun r hr => ?_) (by decide : 32 ≤ 2 ^ 64) (List.mem_range.mp hn)
      rw [List.mem_singleton.mp hr]
      exact h.scalar_ws.sub_right (Region.sub_prefix (by decide))
    change Spec.Ed25519.bytesAt t.mem _ 32 = Spec.Ed25519.scalarBase _
    rw [bt, vv, hb, Spec.Ed25519.scalarBase, encodedValue_spec]

end VG.Proof.Ed25519.Arm
end

/-! Merged from `Proof.Ed25519.Arm.ScalarBaseLit`. -/
section
namespace VG.Impl.Ed25519.Arm
materialize_code scalarBasePlain := scalarBase false
materialize_code scalarBaseUmaal := scalarBase true
end VG.Impl.Ed25519.Arm
end

/-! The complete base-point multiplier meets the merged specification,
preserves the ABI, and keeps all scalar bytes secret. -/
namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm

variable {umaal : Bool}

theorem combWords_length : combWords.length = 26 * 192 := by simp [combWords]

theorem combWords_getD {j : Nat} (hj : j < 26 * 192) : combWords.getD j 0 = combWord j := by
  simp [combWords, List.getD_eq_getElem?_getD, hj]

theorem combConsts_eq : combConsts = [(combSym, combWords)] := rfl

theorem combConsts_regs (s : State) : constRegs combConsts s = [TBL (s.syms combSym)] := by
  simp only [constRegs, Abi.constRegions, combConsts_eq, List.map_cons, List.map_nil, combWords_length]
  rfl

/-- The tables at `0x100000`, zero elsewhere (irreducible: unfolding it in a definitional check
would evaluate the tables). -/
@[irreducible] def baseSatMem : Mem := constMem 0x100000 combWords

theorem baseSatMem_held : ∀ i < combWords.length,
    baseSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = combWords.getD i 0 := by
  unfold baseSatMem
  exact constMem_held _ _ (by rw [combWords_length]; decide)

def baseSatState : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem := baseSatMem
  rd := [⟨0x2000, 32⟩, ⟨0x100000, 39936⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x3000, 8192⟩]
  syms _ := 0x100000

theorem scalarBase_ok (s : State) (hs : scalarBaseLocal.pre s) :
    ∃ t s', Exec isa (scalarBase umaal) s t s' ∧ abiPreserved s s' ∧ scalarBaseLocal.post s s' :=
  scalarBase_correct (ScalarBasePre.of hs)

end VG.Proof.Ed25519.Arm

/-! ## The shape of the field's code

What the cleanup of a function that multiplies in the field needs of its code
(`Code.noFrames`, `armStack`, `calleeOk`) depends only on its shape, which is
the same with either product (`umaal`) but where the flag chooses the product,
or a call instead of inlined code (`mulIn`, `mulFn`, `addIn`, `subIn`,
`fieldFn`, `sqrCall`): so these lemmas state it once for both, and each caller
proves its own shape for any `umaal` from them, rather than evaluating each
variant's code again. -/

@[expose] public section

namespace VG.Proof.Ed25519.Arm.Shape

open VG VG.Arm VG.Arm.FrameStack VG.Impl.Ed25519.Arm

theorem mulIn (umaal : Bool) (o a b : Nat) : (mulIn umaal o a b).noFrames = true ∧
    armStack (mulIn umaal o a b) = 0 ∧ calleeOk (mulIn umaal o a b) = true := by
  cases umaal <;> exact ⟨rfl, rfl, rfl⟩

theorem mulFn (umaal : Bool) : (mulFn umaal).noFrames = true ∧
    armStack (mulFn umaal) = 0 ∧ calleeOk (mulFn umaal) = true := by
  cases umaal <;> exact ⟨rfl, rfl, rfl⟩

theorem addIn (umaal : Bool) (o a b : Nat) : (addIn umaal o a b).noFrames = true ∧
    armStack (addIn umaal o a b) = 0 ∧ calleeOk (addIn umaal o a b) = true := by
  cases umaal <;> exact ⟨rfl, rfl, rfl⟩

theorem subIn (umaal : Bool) (o a b : Nat) : (subIn umaal o a b).noFrames = true ∧
    armStack (subIn umaal o a b) = 0 ∧ calleeOk (subIn umaal o a b) = true := by
  cases umaal <;> exact ⟨rfl, rfl, rfl⟩

theorem fieldCode (umaal : Bool) (ops : List FieldOp) : (fieldCode umaal ops).noFrames = true ∧
    armStack (fieldCode umaal ops) = 0 ∧ calleeOk (fieldCode umaal ops) = true := by
  induction ops with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons op ops ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨m1, m2, m3⟩ := mulFn umaal
    have hmu (o a b : Nat) : fpOk (.block (mulArgs o a b)) = true := rfl
    have hcp (o a : Slot) : fpOk (.block (copyField o a)) = true := rfl
    have hco (o : Slot) (v : Spec.X25519.Fe) : fpOk (.block (constField o v)) = true := rfl
    cases op <;> simp only [hmu, hcp, hco, Impl.Ed25519.Arm.fieldCode, FieldOp.code, mulCall, Code.noFrames, armStack,
      calleeOk, h1, h2, h3, m1, m2, m3, (mulIn umaal _ _ _).1, (mulIn umaal _ _ _).2.1, (mulIn umaal _ _ _).2.2,
      (addIn umaal _ _ _).1, (addIn umaal _ _ _).2.1, (addIn umaal _ _ _).2.2,
      (subIn umaal _ _ _).1, (subIn umaal _ _ _).2.1, (subIn umaal _ _ _).2.2,
      Bool.and_self, Nat.max_self, and_self]

theorem fieldFn (umaal : Bool) (ops : List FieldOp) : (fieldFn umaal ops).noFrames = true ∧
    armStack (fieldFn umaal ops) = 0 ∧ calleeOk (fieldFn umaal ops) = true := by
  cases umaal
  · obtain ⟨h1, h2, h3⟩ := fieldCode false ops
    show (linkFn (Impl.Ed25519.Arm.fieldCode false ops)).noFrames = true ∧ armStack (linkFn (Impl.Ed25519.Arm.fieldCode false ops)) = 0 ∧
      calleeOk (linkFn (Impl.Ed25519.Arm.fieldCode false ops)) = true
    simp only [linkFn, Code.noFrames, armStack, calleeOk, h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := fieldCode true ops
    show (asFn false (Impl.Ed25519.Arm.fieldCode true ops)).noFrames = true ∧ armStack (asFn false (Impl.Ed25519.Arm.fieldCode true ops)) = 0 ∧
      calleeOk (asFn false (Impl.Ed25519.Arm.fieldCode true ops)) = true
    simp only [asFn, savedFn, Code.noFrames, armStack, calleeOk, h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩

/-- The run of squarings, whichever way its loop is run. -/
theorem sqrCall (umaal : Bool) (o : Slot) (n : Nat) : (sqrCall umaal o n).noFrames = true ∧
    armStack (sqrCall umaal o n) = 0 ∧ calleeOk (sqrCall umaal o n) = true := by
  cases umaal <;> exact ⟨rfl, rfl, rfl⟩

end VG.Proof.Ed25519.Arm.Shape

end
