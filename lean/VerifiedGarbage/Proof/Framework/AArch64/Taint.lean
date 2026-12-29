module

public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.EveryInstr
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-!
# Taint tracking for AArch64

The abstract state is the set of registers known to be public; the stack
pointer is always public. Memory is always secret: a loaded value is secret,
and an address must be computed from public registers or the stack pointer.
The vector registers are always secret too: a value moved from one to a
general-purpose register (`umov`) is secret. The flags are not tracked: an
instruction that reads them (`adcs`, `csel`, `csneg`, …) writes a secret
value, and branches never read them.
-/

@[expose] public section

/-- `isa`, for the compiler to leave by name (`Taint.compiled`). -/
@[noinline] def VG.AArch64.isaC : VG.ISA := VG.AArch64.isa

namespace VG.AArch64.Taint

deriving instance Lean.ToExpr for Reg

instance : RegIdx Reg := ⟨Reg.ctorIdx, fun {a b} h => by rw [← Reg.ofNat_ctorIdx a, h, Reg.ofNat_ctorIdx]⟩

abbrev T := RegSet Reg

def pub (τ : T) (r : Reg) : Bool := τ.mem r

/-- Exactly the registers `rs` are public. -/
def ofRegs (rs : List Reg) : T := RegSet.ofList rs

@[simp] theorem mem_ofRegs {rs : List Reg} {r : Reg} : r ∈ ofRegs rs ↔ r ∈ rs := RegSet.mem_ofList

def Agree (τ : T) (s₁ s₂ : State) : Prop := s₁.sp = s₂.sp ∧ ∀ r ∈ τ, s₁.gpr r = s₂.gpr r

/-- The public registers after writing `r`, with a public value iff `p`. -/
def set (τ : T) (r : Reg) (p : Bool) : T :=
  if p then τ.insert r else τ.erase r

/-- An instruction transfer function, independent of the incoming taint. -/
structure Step where
  run : T → Option T

/-- Classify the instruction before substituting its incoming taint. The kernel
can share this result between checks of the instruction from different taints. -/
def stepFn : Instr → Step
  | .add _ d n m | .sub _ d n m | .adds _ d n m | .subs _ d n m
  | .logic _ _ d n m | .logicRor _ _ d n m _ | .bicRor _ d n m _ | .extr _ d n m _
  | .mul _ d n m | .umulh d n m | .smulh d n m | .umull d n m | .addShift _ _ d n m _ | .subShift _ _ d n m _ | .addsShift _ _ d n m _ | .subsShift _ _ d n m _
  | .logicShift _ _ _ d n m _ | .bic _ d n m | .shiftv _ _ d n m => ⟨fun τ =>
    some (set τ d (pub τ n && pub τ m))⟩
  -- This register-only domain conservatively treats the carry as secret.
  | .adcs _ d _ _ | .sbcs _ d _ _ | .adc _ d _ _ | .sbc _ d _ _ | .csel _ d _ _
  | .cselc _ d _ _ _ | .csinc _ d _ _ _ | .csneg _ d _ _ _ | .csinv _ d _ _ _ | .cset d _ | .cselz d _ _ | .cselZr d _ _ => ⟨fun τ =>
    some (set τ d false)⟩
  -- Writing only the flags.
  | .tst .. | .tstImm .. | .cmp .. | .cmpImm .. | .cmnImm .. | .ccmp .. | .ccmpR .. | .cmp32 .. | .cmpImm32 .. | .cmpImm12 ..
  | .cmpShift .. => ⟨fun τ => some τ⟩
  -- Nor does it track the addresses of statics.
  | .adrSym d _ => ⟨fun τ => some (set τ d false)⟩
  | .madd _ d n m a => ⟨fun τ => some (set τ d (pub τ n && pub τ m && pub τ a))⟩
  | .umaddl d n m a => ⟨fun τ => some (set τ d (pub τ n && pub τ m && pub τ a))⟩
  | .addImm _ d n _ | .subImm _ d n _ | .andImm d n _ _ _ | .ror _ d n _ | .lsr _ d n _ | .lsl _ d n _ | .rev32 d n
  | .rev d n | .clz _ d n | .rbit _ d n | .subsImm d n _ | .mov d n | .addZr d n | .subZr d n
  | .addImm12 _ d n _ | .subImm12 _ d n _ | .subsImm32 d n _ | .subsImm12 _ d n _ | .andImm32 d n _ _ | .orrImm32 d n _ _ | .eorImm32 d n _ _ | .andsImm d n _ _ _
  | .orrImm d n _ _ _ | .eorImm d n _ _ _ | .mov32 d n | .neg d n | .neg32 d n | .asr _ d n _ | .ubfx d n _ _ => ⟨fun τ => some (set τ d (pub τ n))⟩
  | .bfxil d n _ _ => ⟨fun τ => some (set τ d (pub τ d && pub τ n))⟩
  | .addSp d _ | .subSp d _ | .movz _ d _ _ | .movn _ d _ _ | .movBitmask d _ _ _ | .movZr d => ⟨fun τ => some (set τ d true)⟩
  | .movk _ d _ _ => ⟨fun τ => some (set τ d (pub τ d))⟩
  | .ldr _ t n _ | .ldrb t n _ | .ldrh t n _ | .ldrsh t n _ | .ldurh t n _ | .ldur _ t n _ => ⟨fun τ => if pub τ n then some (set τ t false) else none⟩
  | .ldrR _ t n m _ | .ldrshR t n m => ⟨fun τ => if pub τ n && pub τ m then some (set τ t false) else none⟩
  | .strR _ _ n m _ | .ldrdR _ n m _ | .strdR _ n m _ => ⟨fun τ => if pub τ n && pub τ m then some τ else none⟩
  -- A public base stays public: a public offset is added to it.
  | .ldrPost _ t n _ => ⟨fun τ => if pub τ n then some (set (set τ t false) n true) else none⟩
  | .ldpPost t1 t2 n _ => ⟨fun τ => if pub τ n then some (set (set (set τ t1 false) t2 false) n true) else none⟩
  | .ld1PostR _ n m | .st1PostR _ n m => ⟨fun τ => if pub τ n then some (set τ n (pub τ m)) else none⟩
  | .ldpqPost _ _ n _ | .stpqPost _ _ n _ | .ld1Post _ n
  | .strPost _ _ n _ | .ldrdPost _ n _ | .ld1x4Post _ n | .ld1rPost _ n | .st1Post _ n | .st1x4Post _ n => ⟨fun τ => if pub τ n then some (set τ n true) else none⟩
  -- The stack pointer is public, and memory secret.
  | .ldrSp t _ | .ldrbSp t _ | .ldrSp32 t _ => ⟨fun τ => some (set τ t false)⟩
  | .ldpSp t1 t2 _ => ⟨fun τ => some (set (set τ t1 false) t2 false)⟩
  | .strSp _ _ | .strbSp _ _ | .strSp32 _ _ => ⟨fun τ => some τ⟩
  | .str _ _ n _ | .strb _ n _ | .strh _ n _ | .strz n _ | .stur _ _ n _ => ⟨fun τ => if pub τ n then some τ else none⟩
  | .ldp t1 t2 n _ | .ldp32 t1 t2 n _ => ⟨fun τ => if pub τ n then some (set (set τ t1 false) t2 false) else none⟩
  | .stp _ _ n _ | .stp32 _ _ n _ | .stpz n _ | .ldpq _ _ n _ | .stpq _ _ n _ => ⟨fun τ => if pub τ n then some τ else none⟩
  -- Only as the instruction of an indirect call (`Code.icall`).
  | .blr _ => ⟨fun _ => none⟩
  | .vop _ => ⟨fun τ => some τ⟩
  | .ldrq _ n _ | .strq _ n _ | .ldurq _ n _ | .sturq _ n _ | .ldrd _ n _
  | .strdZr _ n | .ld1 _ n | .ld1x4 _ n | .st1 _ n | .st1x4 _ n => ⟨fun τ => if pub τ n then some τ else none⟩
  -- They leak their operand: `n` must be public, and no vector register is.
  | .fmovDX _ n | .fmovSW _ n => ⟨fun τ => if pub τ n then some τ else none⟩
  | .fmovXD .. | .fmovWS .. => ⟨fun _ => none⟩
  -- Words of a table of constants, into a vector register, which this
  -- domain does not track; its offset in the table, an immediate, is observed.
  | .ldrqTbl .. => ⟨fun τ => some τ⟩
  -- A word of a table of constants: public, as an immediate is (`movz`),
  -- and so is its offset in the table, which is observed.
  | .ldrTbl _ t .. => ⟨fun τ => some (set τ t true)⟩
  | .umov _ d _ _ | .umovH d _ _ | .umovB d _ _ => ⟨fun τ => some (set τ d false)⟩
  | .align _ => ⟨fun τ => some τ⟩
  -- PSTATE.DIT is not tracked, as the flags are not: a value read from it is
  -- secret, and writing it changes no register.
  | .mrsDit t => ⟨fun τ => some (set τ t false)⟩
  | .msrDitImm _ => ⟨fun τ => some τ⟩
  | .barrier _ => ⟨fun τ => some τ⟩
  -- Frames are analysed by the `push` and `pop` hooks (`Taint.push`,
  -- `Taint.pop`), not here.
  | .push .. | .pop .. | .pushPair .. | .popPair .. | .strLrPre _ | .ldrLrPost _ | .sturFp | .ldurFp | .alloc _ | .free _ | .allocDyn .. | .freeDyn _ =>
    ⟨fun _ => none⟩

/-- Apply the preclassified instruction to the incoming taint. -/
def step (τ : T) (i : Instr) : Option T := (stepFn i).run τ

/-! ## The step the kernel evaluates

`step` gives a set that is a term in the set before (`if p then τ.insert d
else τ.erase d`), so no two sets of a check are the same term, and the kernel,
which remembers the value of every term it has evaluated, by the term,
evaluates every instruction of the code. `stepK` is `step` (`stepK_eq`) giving
a set that is evaluated (`RegSet.force`): the kernel then finds again every
step it has made of the same instruction from the same set, and code repeats
itself (inlined field arithmetic). It matches on the instruction with the
cases of the match closed (`inline_match%`). The analyses (`taint`, and
`taintS`, `VectorTaint.taint` and `LaneTaint.taint` with steps of their own
built the same way) take it for their step; `step` stays the function the
soundness proofs are about. A hint's set is written with `OfNat.ofNat`
(`RegSet`'s `ToExpr`), another term than the one a step leaves: only the first
step from a hint is not found again, which was not worth an instance of its
own (8 to 18 steps of 3,000 to 9,600 in the checks measured). See "An analysis
the kernel finds again" in the `proof-performance` skill. -/

/-- `stepFn`, with its cases closed (`inline_match%`). -/
def stepFnK : Instr → Step := inline_match% stepFn

theorem stepFnK_eq (i : Instr) : stepFnK i = stepFn i := by cases i <;> rfl

/-- `k` of the result of a step, with the set evaluated. -/
def forceO {α : Type} (o : Option T) (k : T → Option α) : Option α :=
  match o with
  | some τ => τ.force k
  | none => none

theorem forceO_eq {α : Type} (o : Option T) (k : T → Option α) : forceO o k = o.bind k := by
  cases o <;> rfl

/-- `step`, giving a set that is evaluated. -/
def stepK (τ : T) (i : Instr) : Option T := forceO ((stepFnK i).run τ) some

theorem stepK_eq : stepK = step := by
  funext τ i
  rw [stepK, stepFnK_eq, forceO_eq]
  show ((stepFn i).run τ).bind some = (stepFn i).run τ
  cases (stepFn i).run τ <;> rfl

/-- The flags are not tracked, so a branch on them is on a secret. -/
def condPub (τ : T) : Cond → Bool
  | .zero _ r | .nonzero _ r | .bitClear r _ | .bitSet r _ => pub τ r
  | .eq | .ne | .hs | .lo | .mi | .pl | .hi | .ls | .ge | .lt | .gt | .le => false

theorem pub_iff {τ : T} {r : Reg} : pub τ r = true ↔ r ∈ τ := Iff.rfl

theorem Agree.reg {τ : T} {s₁ s₂ : State} (h : Agree τ s₁ s₂) {r : Reg} (hr : pub τ r = true) :
    s₁.gpr r = s₂.gpr r := h.2 r (pub_iff.mp hr)

theorem Agree.read {τ : T} {s₁ s₂ : State} (h : Agree τ s₁ s₂) {r : Reg} (hr : pub τ r = true)
    (sz : Size) : s₁.read sz r = s₂.read sz r := by
  simp [State.read, h.reg hr]

theorem Agree.write {τ : T} {s₁ s₂ : State} (h : Agree τ s₁ s₂) (sz : Size) (d : Reg) {p : Bool}
    {v₁ v₂ : BitVec sz.bits} (hv : p = true → v₁ = v₂) :
    Agree (set τ d p) (s₁.write sz d v₁) (s₂.write sz d v₂) := by
  refine ⟨h.1, fun r hr => ?_⟩
  simp only [State.write]
  unfold set at hr
  by_cases hp : p = true
  · simp only [hp, ite_true, RegSet.mem_insert] at hr
    by_cases hrd : r = d
    · simp [hrd, hv hp]
    · simp [hrd, h.2 r (hr.resolve_left hrd)]
  · simp only [hp, Bool.false_eq_true, ite_false, RegSet.mem_erase] at hr
    simp [hr.1, h.2 r hr.2]

theorem step_sound {τ τ' : T} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : Agree τ s₁ s₂)
    (hs : step τ i = some τ') (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    addrs i s₁ = addrs i s₂ ∧ Agree τ' s₁' s₂' := by
  cases i with
  | push | pop | pushPair | popPair | strLrPre | ldrLrPost | sturFp | ldurFp | alloc | free | allocDyn | freeDyn | blr =>
    cases hs
  | add sz d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write sz d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1, ha.read hp.2]
  | sub sz d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write sz d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1, ha.read hp.2]
  | adds sz d n m | subs sz d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write sz d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1, ha.read hp.2]
  | adcs sz d n m | sbcs sz d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d (p := false) (fun h => absurd h Bool.false_ne_true)⟩
  | adc sz d n m | sbc sz d n m | csel sz d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d (p := false) (fun h => absurd h Bool.false_ne_true)⟩
  | cselc sz d n m cond | csinc sz d n m cond | csneg sz d n m cond | csinv sz d n m cond =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d (p := false) (fun h => absurd h Bool.false_ne_true)⟩
  | tst sz n m | cmp n m | cmp32 n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.1, ha.2⟩
  | tstImm n bitN immr imms | cmpImm n imm | cmnImm n imm | cmpImm32 n imm | cmpImm12 sz n imm | cmpShift st sz n m sh =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.1, ha.2⟩
  | ccmp sz n imm nzcv cond =>
    obtain rfl := Option.some.inj hs
    by_cases h : imm < 32 ∧ nzcv < 16
    · simp only [reduceExec, h, and_self, ↓reduceIte, Option.some.injEq] at e₁ e₂; subst e₁ e₂
      refine ⟨rfl, ?_, fun r hr => ?_⟩
      · split <;> split <;> exact ha.1
      · split <;> split <;> exact ha.2 r hr
    · simp only [reduceExec, h, ↓reduceIte, reduceCtorEq] at e₁
  | ccmpR sz n m nzcv cond =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ?_, fun r hr => ?_⟩
    · split <;> split <;> exact ha.1
    · split <;> split <;> exact ha.2 r hr
  | adrSym d name | cset d cond | cselz d n cond | cselZr d m cond =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .x d (p := false) (fun h => absurd h Bool.false_ne_true)⟩
  | umulh d n m | smulh d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write .x d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.reg hp.1, ha.reg hp.2]
  | umull d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write .x d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1, ha.read hp.2]
  | umaddl d n m a =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write .x d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.reg hp.2, ha.read hp.1.1, ha.read hp.1.2]
  | logic op sz d n m | bic sz d n m | shiftv st sz d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write sz d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1, ha.read hp.2]
  | logicRor op sz d n m sh | bicRor sz d n m sh | extr sz d n m sh | addShift st sz d n m sh | subShift st sz d n m sh | addsShift st sz d n m sh | subsShift st sz d n m sh
  | logicShift op st sz d n m sh =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write sz d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1, ha.read hp.2]
  | addSp d imm | subSp d imm =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .x d fun _ => by rw [ha.1]⟩
  | addImm sz d n imm | addImm12 sz d n imm | subImm12 sz d n imm | subsImm12 sz d n imm | asr sz d n sh =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun hp => by rw [ha.read hp]⟩
  | andImm d n bitN immr imms | subsImm d n imm | andsImm d n bitN immr imms | orrImm d n bitN immr imms | eorImm d n bitN immr imms | ubfx d n lsb width =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .x d fun hp => by rw [ha.read hp]⟩
  | andImm32 d n immr imms | orrImm32 d n immr imms | eorImm32 d n immr imms | subsImm32 d n imm =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .w d fun hp => by rw [ha.read hp]⟩
  | bfxil d n lsb width =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write .x d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1, ha.read hp.2]
  | subImm sz d n imm =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun hp => by rw [ha.read hp]⟩
  | ror sz d n sh =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun hp => by rw [ha.read hp]⟩
  | lsr sz d n sh =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun hp => by rw [ha.read hp]⟩
  | lsl sz d n sh =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun hp => by rw [ha.read hp]⟩
  | madd sz d n m a =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write sz d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1.1, ha.read hp.1.2, ha.read hp.2]
  | mul sz d n m =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    refine ⟨rfl, ha.write sz d fun hp => ?_⟩
    simp only [Bool.and_eq_true] at hp
    rw [ha.read hp.1, ha.read hp.2]
  | clz sz d n =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun hp => by rw [ha.read hp]⟩
  | rbit sz d n =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun hp => by rw [ha.read hp]⟩
  | rev32 d n | mov32 d n | neg32 d n =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .w d fun hp => by rw [ha.read hp]⟩
  | rev d n | mov d n | neg d n | addZr d n | subZr d n =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .x d fun hp => by rw [ha.read hp]⟩
  | movZr d =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .x d fun _ => rfl⟩
  | movBitmask d bitN immr imms =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .x d fun _ => rfl⟩
  | movz sz d imm hw | movn sz d imm hw =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun _ => rfl⟩
  | movk sz d imm hw =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun hp => by rw [ha.read hp]⟩
  | ldr sz t n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e₁ e₂
    obtain ⟨a₁, -, v₁, -, rfl⟩ := e₁; obtain ⟨a₂, -, v₂, -, rfl⟩ := e₂
    exact ha.write sz t fun h => by cases h
  | str sz t n off | strz n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    simp only [reduceExec, Option.bind_eq_some_iff, State.store] at e₁ e₂
    obtain ⟨a₁, -, e₁⟩ := e₁; obtain ⟨a₂, -, e₂⟩ := e₂
    split at e₁ <;> [cases e₁; cases e₁]
    split at e₂ <;> [cases e₂; cases e₂]
    exact ha
  | ldrdR t n m sc =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    simp only [Bool.and_eq_true] at hn
    refine ⟨by unfold_step addrs; simp [addrR, ha.reg hn.1, ha.reg hn.2], ?_⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₁; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₂
    exact ⟨ha.1, ha.2⟩
  | strSp t off | strbSp t off | strSp32 t off =>
    obtain rfl := Option.some.inj hs
    refine ⟨by unfold_step addrs; simp [ha.1], ?_⟩
    simp only [reduceExec] at e₁ e₂
    split at e₁ <;> [skip; cases e₁]
    rename_i h; simp only [h, and_self, ite_true, State.store] at e₁ e₂
    split at e₁ <;> [cases e₁; cases e₁]
    split at e₂ <;> [cases e₂; cases e₂]
    exact ha
  | ldurh t n imm9 =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₁; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₂
    exact ha.write .w t fun h => by cases h
  | ldur ms t n imm9 =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₁; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₂
    exact ha.write .x t fun h => by cases h
  | ldrR ms t n m sc | ldrshR t n m =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    simp only [Bool.and_eq_true] at hn
    refine ⟨by unfold_step addrs; simp [addrR, ha.reg hn.1, ha.reg hn.2], ?_⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₁; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₂
    exact ha.write .x t fun h => by cases h
  | strR ms t n m sc | strdR t n m sc =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    simp only [Bool.and_eq_true] at hn
    refine ⟨by unfold_step addrs; simp [addrR, ha.reg hn.1, ha.reg hn.2], ?_⟩
    simp only [reduceExec, State.store] at e₁ e₂
    split at e₁ <;> [cases e₁; cases e₁]
    split at e₂ <;> [cases e₂; cases e₂]
    exact ha
  | stur ms t n imm9 | sturq t n imm9 | strdZr t n | st1 t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    simp only [reduceExec, State.store] at e₁ e₂
    split at e₁ <;> [cases e₁; cases e₁]
    split at e₂ <;> [cases e₂; cases e₂]
    exact ha
  | ldrPost ms t n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq e₁; obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq e₂
    exact (ha.write .x t fun h => by cases h).write .x n fun _ => by rw [ha.reg hn]
  | ldpPost t1 t2 n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, _, rfl⟩ := exec_ldpPost_eq e₁; obtain ⟨_, _, rfl⟩ := exec_ldpPost_eq e₂
    exact ((ha.write .x t1 fun h => by cases h).write .x t2 fun h => by cases h).write .x n fun _ => by rw [ha.reg hn]
  | ldpSp t1 t2 off =>
    obtain rfl := Option.some.inj hs
    refine ⟨by unfold_step addrs; simp [ha.1], ?_⟩
    obtain ⟨_, _, rfl⟩ := exec_ldpSp_eq e₁; obtain ⟨_, _, rfl⟩ := exec_ldpSp_eq e₂
    exact (ha.write .x t1 fun h => by cases h).write .x t2 fun h => by cases h
  | ldpqPost t1 t2 n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq e₁; obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq e₂
    exact Agree.write (s₁ := (s₁.setV _ _).setV _ _) (s₂ := (s₂.setV _ _).setV _ _) ha .x n fun _ => by rw [ha.reg hn]
  | stpqPost t1 t2 n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_stpqPost_eq e₁; obtain ⟨_, rfl⟩ := exec_stpqPost_eq e₂
    exact Agree.write (s₁ := { s₁ with mem := _ }) (s₂ := { s₂ with mem := _ }) ha .x n fun _ => by rw [ha.reg hn]
  | strPost ms t n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_strPost_eq e₁; obtain ⟨_, rfl⟩ := exec_strPost_eq e₂
    exact Agree.write (s₁ := { s₁ with mem := _ }) (s₂ := { s₂ with mem := _ }) ha .x n fun _ => by rw [ha.reg hn]
  | ldrdPost t n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_ldrdPost_eq e₁; obtain ⟨_, rfl⟩ := exec_ldrdPost_eq e₂
    exact Agree.write (s₁ := s₁.setV _ _) (s₂ := s₂.setV _ _) ha .x n fun _ => by rw [ha.reg hn]
  | ld1PostR t n m =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_ld1PostR_eq e₁; obtain ⟨_, rfl⟩ := exec_ld1PostR_eq e₂
    exact Agree.write (s₁ := s₁.setV _ _) (s₂ := s₂.setV _ _) ha .x n fun hp => by rw [ha.reg hn, ha.reg hp]
  | ld1rPost t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_ld1rPost_eq e₁; obtain ⟨_, rfl⟩ := exec_ld1rPost_eq e₂
    exact Agree.write (s₁ := s₁.setV _ _) (s₂ := s₂.setV _ _) ha .x n fun _ => by rw [ha.reg hn]
  | ld1x4 t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq e₁; obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq e₂
    exact ⟨ha.1, ha.2⟩
  | ld1x4Post t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq e₁; obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq e₂
    exact Agree.write (s₁ := (((s₁.setV _ _).setV _ _).setV _ _).setV _ _) (s₂ := (((s₂.setV _ _).setV _ _).setV _ _).setV _ _) ha .x n fun _ => by rw [ha.reg hn]
  | st1Post t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_st1Post_eq e₁; obtain ⟨_, rfl⟩ := exec_st1Post_eq e₂
    exact Agree.write (s₁ := { s₁ with mem := _ }) (s₂ := { s₂ with mem := _ }) ha .x n fun _ => by rw [ha.reg hn]
  | st1PostR t n m =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_st1PostR_eq e₁; obtain ⟨_, rfl⟩ := exec_st1PostR_eq e₂
    exact Agree.write (s₁ := { s₁ with mem := _ }) (s₂ := { s₂ with mem := _ }) ha .x n fun hp => by rw [ha.reg hn, ha.reg hp]
  | st1x4 t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_st1x4_eq e₁; obtain ⟨_, rfl⟩ := exec_st1x4_eq e₂
    exact ⟨ha.1, ha.2⟩
  | st1x4Post t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_st1x4Post_eq e₁; obtain ⟨_, rfl⟩ := exec_st1x4Post_eq e₂
    exact Agree.write (s₁ := { s₁ with mem := _ }) (s₂ := { s₂ with mem := _ }) ha .x n fun _ => by rw [ha.reg hn]
  | ld1Post t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, rfl⟩ := exec_ld1Post_eq e₁; obtain ⟨_, rfl⟩ := exec_ld1Post_eq e₂
    exact Agree.write (s₁ := s₁.setV _ _) (s₂ := s₂.setV _ _) ha .x n fun _ => by rw [ha.reg hn]
  | ldurq t n imm9 | ld1 t n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₁; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e₂
    exact ⟨ha.1, ha.2⟩
  | ldrb t n off | ldrh t n off | ldrsh t n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e₁ e₂
    obtain ⟨a₁, -, v₁, -, rfl⟩ := e₁; obtain ⟨a₂, -, v₂, -, rfl⟩ := e₂
    exact ha.write _ t fun h => by cases h
  | ldrSp t off | ldrbSp t off | ldrSp32 t off =>
    obtain rfl := Option.some.inj hs
    refine ⟨by unfold_step addrs; simp [ha.1], ?_⟩
    simp only [reduceExec] at e₁ e₂
    split at e₁ <;> [skip; cases e₁]
    rename_i h; simp only [h, and_self, ite_true, Option.map_eq_some_iff] at e₁ e₂
    obtain ⟨v₁, -, rfl⟩ := e₁; obtain ⟨v₂, -, rfl⟩ := e₂
    exact ha.write .x t fun h => by cases h
  | strb t n off | strh t n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    simp only [reduceExec, Option.bind_eq_some_iff, State.store] at e₁ e₂
    obtain ⟨a₁, -, e₁⟩ := e₁; obtain ⟨a₂, -, e₂⟩ := e₂
    split at e₁ <;> [cases e₁; cases e₁]
    split at e₂ <;> [cases e₂; cases e₂]
    exact ha
  | ldp t1 t2 n off | ldp32 t1 t2 n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e₁ e₂
    obtain ⟨_, -, _, -, rfl⟩ := e₁; obtain ⟨_, -, _, -, rfl⟩ := e₂
    exact (ha.write .x t1 fun h => by cases h).write .x t2 fun h => by cases h
  | ldpq t1 t2 n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e₁ e₂
    obtain ⟨_, -, _, -, rfl⟩ := e₁; obtain ⟨_, -, _, -, rfl⟩ := e₂
    exact ha
  | stp t1 t2 n off | stp32 t1 t2 n off | stpq t1 t2 n off | stpz n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    simp only [Option.bind_eq_some_iff, State.store] at e₁ e₂
    obtain ⟨_, e₁, e₁'⟩ := e₁; obtain ⟨_, e₂, e₂'⟩ := e₂
    split at e₁ <;> cases e₁; split at e₁' <;> cases e₁'
    split at e₂ <;> cases e₂; split at e₂' <;> cases e₂'
    exact ha
  | vop op =>
    obtain rfl := Option.some.inj hs
    simp only [reduceExec, Option.map_eq_some_iff] at e₁ e₂
    obtain ⟨⟨_, _⟩, -, rfl⟩ := e₁; obtain ⟨⟨_, _⟩, -, rfl⟩ := e₂
    exact ⟨rfl, ha.1, ha.2⟩
  | ldrq t n off | ldrd t n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e₁ e₂
    obtain ⟨a₁, -, v₁, -, rfl⟩ := e₁; obtain ⟨a₂, -, v₂, -, rfl⟩ := e₂
    exact ⟨ha.1, ha.2⟩
  | fmovDX d n | fmovSW d n =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨by (unfold_step addrs; simp only [State.read, ha.reg hn]), ha.1, ha.2⟩
  | fmovXD d n | fmovWS d n => cases hs
  | ldrqTbl t n off name ws =>
    obtain rfl := Option.some.inj hs
    refine ⟨rfl, ?_⟩
    simp only [reduceExec] at e₁ e₂
    split at e₁ <;> [skip; cases e₁]
    split at e₂ <;> [skip; cases e₂]
    cases e₁; cases e₂
    exact ⟨ha.1, ha.2⟩
  | ldrTbl sz t n off name ws =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz t fun _ => rfl⟩
  | strq t n off =>
    unfold_step step stepFn at hs; dsimp only at hs
    split at hs <;> [skip; cases hs]
    rename_i hn; cases hs
    refine ⟨by unfold_step addrs; simp [ha.reg hn], ?_⟩
    simp only [reduceExec, Option.bind_eq_some_iff, State.store] at e₁ e₂
    obtain ⟨a₁, -, e₁⟩ := e₁; obtain ⟨a₂, -, e₂⟩ := e₂
    split at e₁ <;> [cases e₁; cases e₁]
    split at e₂ <;> [cases e₂; cases e₂]
    exact ha
  | umov sz d n i =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write sz d fun h => by cases h⟩
  | umovH d n i | umovB d n i =>
    obtain rfl := Option.some.inj hs
    obtain ⟨-, e₁⟩ := Option.ite_none_right_eq_some.mp e₁
    obtain ⟨-, e₂⟩ := Option.ite_none_right_eq_some.mp e₂
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .w d fun h => by cases h⟩
  | align k =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha⟩
  | mrsDit t =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.write .x t fun h => by cases h⟩
  | msrDitImm on =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha.1, ha.2⟩
  | barrier _ =>
    obtain rfl := Option.some.inj hs
    obtain rfl := Option.some.inj e₁; obtain rfl := Option.some.inj e₂
    exact ⟨rfl, ha⟩

theorem cond_sound {τ : T} {c : Cond} {s₁ s₂ : State} (ha : Agree τ s₁ s₂)
    (hc : condPub τ c = true) : eval c s₁ = eval c s₂ := by
  cases c <;> first | (cases hc; done) | simp [eval, ha.read hc]

/-- A frame's push stores to memory, which is secret. -/
def push (τ : T) : Instr → Option T
  | .push _ | .pushPair .. | .alloc _ => some τ
  | _ => none

/-- A frame's pop loads a secret. -/
def pop (τ : T) : Instr → Option T
  | .pop r => some (τ.erase r)
  | .popPair t1 t2 _ => some ((τ.erase t1).erase t2)
  | .free _ => some τ
  | _ => none

theorem push_sound {τ τ' : T} {i : Instr} {s₁ s₂ s₁' s₂' : State} (h : Agree τ s₁ s₂)
    (hs : push τ i = some τ') (e₁ : isa.push i s₁ = some s₁') (e₂ : isa.push i s₂ = some s₂') :
    isa.addrs i s₁ = isa.addrs i s₂ ∧ Agree τ' s₁' s₂' := by
  cases i <;> (unfold_step push at hs; try simp only [reduceCtorEq] at hs)
  all_goals
    cases hs
    (simp only [isa] at e₁ e₂; unfold_step AArch64.push at e₁ e₂)
    split at e₁ <;> [skip; cases e₁]
    split at e₂ <;> [skip; cases e₂]
    cases e₁; cases e₂
  case push => exact ⟨by dsimp only; unfold_step addrs; simp [h.1], by simp [h.1], h.2⟩
  case pushPair => exact ⟨by dsimp only; unfold_step addrs; simp [h.1], by simp [h.1], h.2⟩
  case alloc => exact ⟨rfl, by simp [h.1], h.2⟩

theorem pop_sound {τ τ' : T} {j : Instr} {a₁ a₂ b₁ b₂ c₁ c₂ : State} (h : Agree τ b₁ b₂)
    (hs : pop τ j = some τ') (e₁ : isa.pop j a₁ b₁ = some c₁) (e₂ : isa.pop j a₂ b₂ = some c₂) :
    isa.addrs j b₁ = isa.addrs j b₂ ∧ Agree τ' c₁ c₂ := by
  cases j <;> (unfold_step pop at hs; try simp only [reduceCtorEq] at hs)
  all_goals
    cases hs
    (simp only [isa] at e₁ e₂; unfold_step AArch64.pop at e₁ e₂)
    split at e₁ <;> [skip; cases e₁]
    split at e₂ <;> [skip; cases e₂]
    cases e₁; cases e₂
  case pop r =>
    refine ⟨by dsimp only; unfold_step addrs; simp [h.1], by simp [h.1], fun r' hr' => ?_⟩
    simp only [RegSet.mem_erase] at hr'
    simp [State.write, hr'.1, h.2 r' hr'.2]
  case popPair t1 t2 bytes =>
    refine ⟨by dsimp only; unfold_step addrs; simp [h.1], by simp [h.1], fun r' hr' => ?_⟩
    simp only [RegSet.mem_erase] at hr'
    simp [State.write, hr'.1, hr'.2.1, h.2 r' hr'.2.2]
  case free bytes => exact ⟨rfl, by simp [h.1], h.2⟩

end VG.AArch64.Taint

namespace VG.AArch64

/-- Taint tracking for AArch64. -/
def taint : VG.Taint isa where
  T := Taint.T
  Agree := Taint.Agree
  step := Taint.stepK
  step_sound h hs := Taint.step_sound h ((congrFun (congrFun Taint.stepK_eq _) _).symm.trans hs)
  condPub := Taint.condPub
  cond_sound := Taint.cond_sound
  meet τ₁ τ₂ := τ₁.inter τ₂
  meet_left h := ⟨h.1, fun r hr => h.2 r (RegSet.mem_inter.mp hr).1⟩
  meet_right h := ⟨h.1, fun r hr => h.2 r (RegSet.mem_inter.mp hr).2⟩
  le τ σ := τ.subset σ
  le_sound hle h := ⟨h.1, fun r hr => h.2 r (RegSet.mem_of_subset hle hr)⟩
  -- A call leaves unknown values in `x16`, `x17` and `x30`; a return changes nothing.
  call τ := some ((τ.erase .x16).erase .x17 |>.erase .x30)
  call_sound h hs e₁ e₂ := by
    cases hs
    simp only [isa, call, Option.some.injEq] at e₁ e₂
    subst e₁ e₂
    refine ⟨rfl, h.1, fun r hr => ?_⟩
    simp only [RegSet.mem_erase] at hr
    obtain ⟨h30, h17, h16, hr⟩ := hr
    simp only [h16, h17, h30, ite_false]
    exact h.2 r hr
  ret τ := some τ
  ret_sound h hs e₁ e₂ := by
    cases hs
    simp only [isa, ret] at e₁ e₂
    split at e₁ <;> [skip; cases e₁]
    split at e₂ <;> [skip; cases e₂]
    cases e₁; cases e₂
    exact ⟨rfl, h⟩
  -- A frame's push stores to memory, which is secret; its pop loads a secret.
  push := Taint.push
  push_sound := Taint.push_sound
  pop := Taint.pop
  pop_sound := Taint.pop_sound

kernel_fn VG.Taint.check taint

/-- The step of `taint` is `Taint.step`, for the proofs about it: the kernel
evaluates `Taint.stepK`. -/
theorem taint_step (τ : Taint.T) (i : Instr) : taint.step τ i = Taint.step τ i :=
  congrFun (congrFun Taint.stepK_eq τ) i

end VG.AArch64
