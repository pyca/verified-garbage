module

-- separate module: the register shuffle's proof for any code verified against the hedged contract, which keeps it out of the large `Scrub.lean`

public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.MlDsa.AArch64.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.AArch64.StackScratchConsts
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-DSA on AArch64, deterministic message signing: the core

`.seq (.block setup) c` (`Impl/MlDsa/AArch64/Deterministic.lean`) runs `c`
with the arguments of the hedged signature (`Det.hedSig`): its own
(`Det.detSig`), with the address of the table of 32 zero bytes
(`Det.zeroRnd`) inserted as `rnd`. It changes no memory and moves no stack
pointer: `c` runs from the state after `setup`, its permissions narrowed to
its contract's, where the zero bytes are one of its read-only buffers.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Det

open VG VG.AArch64 VG.Proof.MlDsa.Det
open VG.Impl.MlDsa.AArch64.Deterministic (setup)

theorem hed_words (k : KeyArr) (L W : Nat) : ((hedSig k L W).words abi.ptrBits).length = 8 := rfl
theorem det_words (k : KeyArr) (L W : Nat) : ((detSig k L W).words abi.ptrBits).length = 7 := rfl
theorem hed_hk (k : KeyArr) (L W : Nat) : ((hedSig k L W).words abi.ptrBits).length ≤ 8 := Nat.le_of_ble_eq_true rfl
theorem det_hk (k : KeyArr) (L W : Nat) : ((detSig k L W).words abi.ptrBits).length ≤ 8 := Nat.le_of_ble_eq_true rfl

/-! ## `setup` -/

/-- The state after `setup`. -/
def setupSt (s : State) : State := ((execBlock isa setup s).map Prod.fst).getD s

theorem setup_run (s : State) : execBlock isa setup s = some (setupSt s, []) := by
  simp [setupSt, setup, execBlock, isa, reduceExec, addrs]

theorem setup_facts (s : State) :
    (setupSt s).gpr .x5 = s.syms "VG_MLDSA_ZERO_RND" ∧ (setupSt s).gpr .x6 = s.gpr .x5 ∧
      (setupSt s).gpr .x7 = s.gpr .x6 ∧
      (∀ q, q ≠ .x5 → q ≠ .x6 → q ≠ .x7 → (setupSt s).gpr q = s.gpr q) ∧
      (setupSt s).sp = s.sp ∧ (setupSt s).mem = s.mem ∧ (setupSt s).rd = s.rd ∧ (setupSt s).wr = s.wr ∧
      (setupSt s).syms = s.syms ∧ (setupSt s).v = s.v ∧ (setupSt s).dit = s.dit ∧
      (setupSt s).unknowns = s.unknowns := by
  simp only [setupSt, setup, execBlock, isa, reduceExec, State.write, State.read, addrs]
  refine ⟨by simp, by simp, by simp, fun q h5 h6 h7 => by simp [h5, h6, h7], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The arguments and regions -/

theorem det_regRegions (k : KeyArr) (L W : Nat) (s : State) :
    regRegions (detSig k L W) s =
      [(⟨s.gpr .x0, k.n * k.elem.size⟩, false), (⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩, false), (⟨s.gpr .x5, L * Elem.size .u8⟩, true),
        (⟨s.gpr .x6, W * Elem.size .u64⟩, true)] := rfl

theorem hed_regRegions (k : KeyArr) (L W : Nat) (s : State) :
    regRegions (hedSig k L W) s =
      [(⟨s.gpr .x0, k.n * k.elem.size⟩, false), (⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩, false), (⟨s.gpr .x5, 32 * Elem.size .u8⟩, false),
        (⟨s.gpr .x6, L * Elem.size .u8⟩, true), (⟨s.gpr .x7, W * Elem.size .u64⟩, true)] := rfl

theorem det_regArgs (k : KeyArr) (L W : Nat) (s : State) :
    regArgs (detSig k L W) s = [s.gpr .x0, s.gpr .x1, s.gpr .x2, s.gpr .x3, s.gpr .x4, s.gpr .x5, s.gpr .x6] := rfl

theorem hed_regArgs (k : KeyArr) (L W : Nat) (s : State) :
    regArgs (hedSig k L W) s =
      [s.gpr .x0, s.gpr .x1, s.gpr .x2, s.gpr .x3, s.gpr .x4, s.gpr .x5, s.gpr .x6, s.gpr .x7] := rfl

/-- The callee's arguments: the wrapper's, with the zero bytes' address inserted. -/
theorem setup_args (k : KeyArr) (L W : Nat) (s : State) :
    regArgs (hedSig k L W) (setupSt s) = ins (regArgs (detSig k L W) s) (s.syms "VG_MLDSA_ZERO_RND") := by
  obtain ⟨h5, h6, h7, hg, -⟩ := setup_facts s
  rw [hed_regArgs, det_regArgs, h5, h6, h7, hg .x0 (by decide) (by decide) (by decide),
    hg .x1 (by decide) (by decide) (by decide), hg .x2 (by decide) (by decide) (by decide),
    hg .x3 (by decide) (by decide) (by decide), hg .x4 (by decide) (by decide) (by decide)]
  rfl

/-- The zero bytes' region. -/
abbrev zReg (s : State) : Region := ⟨s.syms "VG_MLDSA_ZERO_RND", 8 * zeroRnd.2.length⟩

/-! ## Satisfiable -/

/-- The state in which the deterministic contract's precondition holds, from
one in which the hedged one's does: `sig` and `scratch` moved down a
register, and the hedged `rnd` buffer zeroed and named as the table of zero
bytes. -/
def detOf (k : KeyArr) (K : List (String × List (BitVec 64))) (s : State) : State :=
  { s with
    gpr := fun r => if r = .x5 then s.gpr .x6 else if r = .x6 then s.gpr .x7 else s.gpr r
    mem := zeroed s.mem (s.gpr .x5)
    syms := fun n => if n = "VG_MLDSA_ZERO_RND" then s.gpr .x5 else s.syms n
    rd := [⟨s.gpr .x0, k.n * k.elem.size⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩,
      ⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩, ⟨s.gpr .x5, 8 * zeroRnd.2.length⟩] ++ constRegs K s }

section
variable {k : KeyArr} {L W st : Nat} {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
  {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)} {post : (detSig k L W).Post abi.ptrBits}
  {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The wrapper's precondition, spelled out. -/
theorem det_pre {s : State}
    (hs : ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st leak).pre s) :
    (st = 0 ∨ st ≤ s.sp.toNat) ∧
      s.rd = [⟨s.gpr .x0, k.n * k.elem.size⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩,
        ⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩] ++ constRegs (zeroRnd :: c₀ :: cs) s ∧
      s.wr = [⟨s.gpr .x5, L * Elem.size .u8⟩, ⟨s.gpr .x6, W * Elem.size .u64⟩] ∧
      (regRegions (detSig k L W) s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ stackBelow s.sp st, ∀ a ∈ regRegions (detSig k L W) s, r.Disjoint a.1) ∧
      (∀ a ∈ regRegions (detSig k L W) s, a.1.base.toNat + a.1.len ≤ 2 ^ 64) ∧
      Curry.apply ((detSig k L W).words abi.ptrBits) pre (regArgs (detSig k L W) s) s.mem ∧
      ConstsOk (zeroRnd :: c₀ :: cs) st s := by
  obtain ⟨hs, hk⟩ := pre_consts.mp hs
  obtain ⟨hsp, hrd, hwr, hpw, hres, hb, hp⟩ := (pre_regs (det_hk k L W)).mp hs
  refine ⟨hsp, ?_, hwr.trans (by rw [det_regRegions]; rfl), hpw, hres, hb, hp, hk⟩
  rw [← List.take_append_drop (s.rd.length - (zeroRnd :: c₀ :: cs).length) s.rd, hk.1]
  have h1 : s.rd.take (s.rd.length - (zeroRnd :: c₀ :: cs).length) = (stripConsts (zeroRnd :: c₀ :: cs) s).rd := rfl
  rw [h1, hrd, det_regRegions]
  rfl

/-- The callee's state, with the permissions of its contract. -/
def narrowZ (k : KeyArr) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64))) (s : State) :
    State :=
  (setupSt s).withRegions
    ([⟨s.gpr .x0, k.n * k.elem.size⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩,
      ⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩, ⟨s.syms "VG_MLDSA_ZERO_RND", 32 * Elem.size .u8⟩] ++
      constRegs (c₀ :: cs) s) s.wr

theorem narrowZ_gpr (s : State) : (narrowZ k c₀ cs s).gpr = (setupSt s).gpr := rfl
theorem narrowZ_mem (s : State) : (narrowZ k c₀ cs s).mem = s.mem := (setup_facts s).2.2.2.2.2.1
theorem narrowZ_sp (s : State) : (narrowZ k c₀ cs s).sp = s.sp := (setup_facts s).2.2.2.2.1
theorem narrowZ_syms (s : State) : (narrowZ k c₀ cs s).syms = s.syms := (setup_facts s).2.2.2.2.2.2.2.2.1
theorem narrowZ_dit (s : State) : (narrowZ k c₀ cs s).dit = s.dit := (setup_facts s).2.2.2.2.2.2.2.2.2.2.1

theorem narrowZ_args (s : State) :
    regArgs (hedSig k L W) (narrowZ k c₀ cs s) =
      ins (regArgs (detSig k L W) s) (s.syms "VG_MLDSA_ZERO_RND") :=
  setup_args k L W s

/-- The zero bytes hold zero. -/
theorem zero_held {s : State} (hk : ConstsOk (zeroRnd :: c₀ :: cs) st s) :
    ∀ i < 32, s.mem (s.syms "VG_MLDSA_ZERO_RND" + BitVec.ofNat 64 i) = 0 :=
  zero_of_words fun i hi => by
    refine (hk.2.1 zeroRnd (List.mem_cons_self ..) i hi).trans ?_
    rcases i with _ | _ | _ | _ | i
    all_goals first | rfl | omega_using [hi]

/-- The wrapper's precondition gives the callee's, in `narrowZ`. -/
theorem narrowZ_pre {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Option (Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs z m, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m)
    {s : State} (hs : ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st leak).pre s) :
    ((hedSig k L W).contract (abi.withConsts (c₀ :: cs)) pre8 post8 true st leak8).pre (narrowZ k c₀ cs s) := by
  obtain ⟨hsp, hrd, hwr, hpw, hres, hb, hp, hk⟩ := det_pre hs
  obtain ⟨h5, h6, h7, hg, hsp', hm, -, -, hsy, -⟩ := setup_facts s
  obtain ⟨hk1, hheld, ht, hal⟩ := hk
  have hz := ht (zReg s) (List.mem_cons_self ..)
  have hlen : (constRegs (c₀ :: cs) s).length = (c₀ :: cs).length := by simp [Abi.constRegions]
  refine pre_consts.mpr ⟨(pre_regs (hed_hk k L W)).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show st = 0 ∨ st ≤ (narrowZ k c₀ cs s).sp.toNat
    rw [narrowZ_sp]; exact hsp
  · show (stripConsts (c₀ :: cs) (narrowZ k c₀ cs s)).rd = _
    simp only [stripConsts, narrowZ, State.withRegions_rd, State.withRegions_withRegions]
    rw [List.length_append, hlen, Nat.add_sub_cancel, List.take_left' rfl]
    show _ = ((regRegions (hedSig k L W) (setupSt s)).filter (!·.2)).map (·.1)
    rw [hed_regRegions, h5, h6, h7, hg .x0 (by decide) (by decide) (by decide),
      hg .x1 (by decide) (by decide) (by decide), hg .x2 (by decide) (by decide) (by decide),
      hg .x3 (by decide) (by decide) (by decide), hg .x4 (by decide) (by decide) (by decide)]
    rfl
  · show s.wr = ((regRegions (hedSig k L W) (setupSt s)).filter (·.2)).map (·.1)
    rw [hwr, hed_regRegions, h6, h7]
    rfl
  · show (regRegions (hedSig k L W) (setupSt s)).Pairwise _
    rw [det_regRegions] at hpw
    rw [hed_regRegions, h5, h6, h7, hg .x0 (by decide) (by decide) (by decide),
      hg .x1 (by decide) (by decide) (by decide), hg .x2 (by decide) (by decide) (by decide),
      hg .x3 (by decide) (by decide) (by decide), hg .x4 (by decide) (by decide) (by decide)]
    have hzw := hz.2.1
    rw [hwr] at hzw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hzw
    simp only [List.pairwise_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
      false_implies, true_implies, true_and, List.mem_cons] at hpw ⊢
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, -⟩ := hpw
    exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨hzw.1, hzw.2⟩, d1, fun _ => trivial⟩
  · show ∀ r ∈ stackBelow (narrowZ k c₀ cs s).sp st, ∀ a ∈ regRegions (hedSig k L W) (setupSt s), _
    rw [narrowZ_sp]
    intro r hr a ha
    rw [hed_regRegions, h5, h6, h7, hg .x0 (by decide) (by decide) (by decide),
      hg .x1 (by decide) (by decide) (by decide), hg .x2 (by decide) (by decide) (by decide),
      hg .x3 (by decide) (by decide) (by decide), hg .x4 (by decide) (by decide) (by decide)] at ha
    have hd := hres r hr
    rw [det_regRegions] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact (hz.2.2 r hr).symm
    · exact hd _ (by simp)
    · exact hd _ (by simp)
  · show ∀ a ∈ regRegions (hedSig k L W) (setupSt s), _
    intro a ha
    rw [hed_regRegions, h5, h6, h7, hg .x0 (by decide) (by decide) (by decide),
      hg .x1 (by decide) (by decide) (by decide), hg .x2 (by decide) (by decide) (by decide),
      hg .x3 (by decide) (by decide) (by decide), hg .x4 (by decide) (by decide) (by decide)] at ha
    rw [det_regRegions] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hz.1
    · exact hb _ (by simp)
    · exact hb _ (by simp)
  · show Curry.apply _ pre8 (regArgs (hedSig k L W) (narrowZ k c₀ cs s)) (narrowZ k c₀ cs s).mem
    rw [narrowZ_args, narrowZ_mem]
    exact hpre _ _ _ rfl (zero_held ⟨hk1, hheld, ht, hal⟩) hp
  · show (narrowZ k c₀ cs s).rd.drop ((narrowZ k c₀ cs s).rd.length - (c₀ :: cs).length) =
      constRegs (c₀ :: cs) (narrowZ k c₀ cs s)
    simp only [narrowZ, State.withRegions_rd]
    rw [List.length_append, hlen, Nat.add_sub_cancel, List.drop_left' rfl]
    simp only [constRegs, State.withRegions, hsy]
  · intro c hc i hi
    rw [narrowZ_mem, narrowZ_syms]
    exact hheld c (List.mem_cons_of_mem _ hc) i hi
  · intro t htc
    have htc' : t ∈ constRegs (zeroRnd :: c₀ :: cs) s := by
      simp only [constRegs, narrowZ, State.withRegions, hsy] at htc
      exact List.mem_cons_of_mem _ htc
    obtain ⟨h1, h2, h3⟩ := ht t htc'
    refine ⟨h1, h2, fun r hr => h3 r ?_⟩
    have hr' : r ∈ stackBelow (narrowZ k c₀ cs s).sp st := hr
    rw [narrowZ_sp] at hr'
    exact hr'
  · intro t htc
    have htc' : t ∈ constRegs (zeroRnd :: c₀ :: cs) s := by
      simp only [constRegs, narrowZ, State.withRegions, hsy] at htc
      exact List.mem_cons_of_mem _ htc
    exact hal t htc'

theorem det_args_eq {s₁ s₂ : State}
    (hp : ((detSig k L W).contract abi pre post true st leak).pub s₁ s₂) :
    regArgs (detSig k L W) s₁ = regArgs (detSig k L W) s₂ := by
  obtain ⟨-, ha, -⟩ := (pub_regs (det_hk k L W)).mp hp
  have e : ∀ i < 7, (regArgs (detSig k L W) s₁).getD i 0 = (regArgs (detSig k L W) s₂).getD i 0 := by
    intro i hi
    have := ha i (by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi])
    have hw : ((((detSig k L W).words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64) = 64 := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi]
    rw [hw, BitVec.setWidth_eq, BitVec.setWidth_eq] at this
    exact this
  rw [det_regArgs, det_regArgs] at e ⊢
  simp only [List.getD_eq_getElem?_getD] at e
  rw [show s₁.gpr .x0 = s₂.gpr .x0 from e 0 (by decide), show s₁.gpr .x1 = s₂.gpr .x1 from e 1 (by decide),
    show s₁.gpr .x2 = s₂.gpr .x2 from e 2 (by decide), show s₁.gpr .x3 = s₂.gpr .x3 from e 3 (by decide),
    show s₁.gpr .x4 = s₂.gpr .x4 from e 4 (by decide), show s₁.gpr .x5 = s₂.gpr .x5 from e 5 (by decide),
    show s₁.gpr .x6 = s₂.gpr .x6 from e 6 (by decide)]

/-- Code verified against the hedged contract `hedSig`'s, with the tables
`c₀ :: cs`, is verified against the deterministic one `detSig`'s, with the
table of zero bytes too, when `setup` runs before it, if the callee's
precondition, postcondition and leak of the wrapper's arguments with the
zero bytes' address inserted as `rnd` give the wrapper's. -/
theorem verified {c : Prog isa}
    {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}
    {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
    (h : Verified target c ((hedSig k L W).contract (abi.withConsts (c₀ :: cs)) pre8 post8 true st (some leak8)))
    (hpre : ∀ vs z m, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m)
    (hpost : ∀ vs z m m' r, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m m' r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m' r)
    (hleak : ∀ vs z m, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).pre s) :
    Verified target (.seq (.block setup) c)
      ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hrun : ∀ s, ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).pre s →
      ∃ t s₃, Exec isa c (narrowZ k c₀ cs s) t s₃ ∧ abiPreserved (narrowZ k c₀ cs s) s₃ ∧
        ((hedSig k L W).contract (abi.withConsts (c₀ :: cs)) pre8 post8 true st (some leak8)).post
          (narrowZ k c₀ cs s) s₃ ∧
        Exec isa (.seq (.block setup) c) s t (s₃.withRegions s.rd s.wr) := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowZ_pre (post8 := post8) (leak8 := some leak8) hpre hs)
    obtain ⟨-, hrd, hwr, -⟩ := det_pre hs
    obtain ⟨-, -, -, -, -, -, hrd', hwr', -⟩ := setup_facts s
    have hc : Covers ((narrowZ k c₀ cs s).rd ++ (narrowZ k c₀ cs s).wr) (s.rd ++ s.wr) := by
      refine Covers.append_left (Covers.left (Covers.of_mem fun r hr => ?_)) (Covers.right (Covers.refl _))
      rw [hrd]
      simp only [narrowZ, State.withRegions_rd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl) | hr
      · exact List.mem_append_left _ (List.mem_cons_self ..)
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    have he' := Exec.widen he (rd := s.rd) (wr := s.wr) hc (Covers.refl _)
    have e₀ : (narrowZ k c₀ cs s).withRegions s.rd s.wr = setupSt s := by
      rw [narrowZ, State.withRegions_withRegions, ← hrd', ← hwr', State.withRegions_self]
    rw [e₀] at he'
    exact ⟨t, s₃, he, ha, hq, by simpa using Exec.seq (Exec.block (setup_run s)) he'⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, ha, hq, hex⟩ := hrun s hs
    obtain ⟨h5, h6, h7, hg, hsp, hm, -, -, -, hv, -⟩ := setup_facts s
    refine ⟨_, _, hex, ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, ?_⟩
    · have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        revert hr; revert r; decide
      show s₃.gpr r = s.gpr r
      rw [ha.1 r hr, narrowZ_gpr, hg r hne.1 hne.2.1 hne.2.2]
    · show s₃.sp = s.sp
      rw [ha.2.1, narrowZ_sp]
    · show (s₃.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64
      rw [ha.2.2 r hr]
      show ((setupSt s).v r).extractLsb' 0 64 = _
      rw [hv]
    · refine post_consts.mpr ((post_regs (det_hk k L W)).mpr ?_)
      replace hq := (post_regs (hed_hk k L W)).mp (post_consts.mp hq)
      rw [narrowZ_args, narrowZ_mem] at hq
      exact hpost _ _ _ _ _ rfl (zero_held (det_pre hs).2.2.2.2.2.2.2) hq
  · obtain ⟨u₁, r₁, f₁, -, -, x₁⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, -, x₂⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]
    obtain ⟨hp, hsy⟩ := pub_consts.mp hp
    have hargs := det_args_eq hp
    obtain ⟨⟨⟨hsp, hdit⟩, hlk⟩, -, -⟩ := (pub_regs (det_hk k L W)).mp hp
    have hz : s₁.syms "VG_MLDSA_ZERO_RND" = s₂.syms "VG_MLDSA_ZERO_RND" := hsy zeroRnd (List.mem_cons_self ..)
    have ha : regArgs (hedSig k L W) (narrowZ k c₀ cs s₁) = regArgs (hedSig k L W) (narrowZ k c₀ cs s₂) := by
      rw [narrowZ_args, narrowZ_args, hargs, hz]
    refine hct _ _ _ _ _ _ (narrowZ_pre hpre h₁) (narrowZ_pre hpre h₂) (pub_consts.mpr ⟨?_, fun c hc => ?_⟩) f₁ f₂
    · refine (pub_regs (hed_hk k L W)).mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, fun i _ => by rw [ha], fun r hr => ?_⟩
      · rw [narrowZ_sp, narrowZ_sp, hsp]
      · rw [narrowZ_dit, narrowZ_dit, hdit]
      · show Curry.apply _ leak8 _ _ = Curry.apply _ leak8 _ _
        rw [narrowZ_args, narrowZ_args, narrowZ_mem, narrowZ_mem,
          hleak _ _ _ rfl (zero_held (det_pre h₁).2.2.2.2.2.2.2),
          hleak _ _ _ rfl (zero_held (det_pre h₂).2.2.2.2.2.2.2)]
        exact hlk
      · rw [hed_regArgs] at hr
        simp [hedSig, Sig.descs] at hr
    · rw [narrowZ_syms, narrowZ_syms]
      exact hsy c (List.mem_cons_of_mem _ hc)

/-- Code verified against the hedged contract `hedSig`'s, with the tables
`c₀ :: cs`, is verified against the deterministic one `detSig`'s, with the
table of zero bytes too, when `setup` runs before it, if the callee's
precondition, postcondition and leak of the wrapper's arguments with the
zero bytes' address inserted as `rnd` give the wrapper's. -/
theorem verifiedF {f : String} {fs : List String} {c : Prog isa}
    {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}
    {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
    (h : Verified target c ((hedSig k L W).contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre8 post8 true st
      (some leak8)))
    (hpre : ∀ vs z m, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m)
    (hpost : ∀ vs z m m' r, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m m' r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m' r)
    (hleak : ∀ vs z m, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).pre s) :
    Verified target (.seq (.block setup) c)
      ((detSig k L W).contract ((abi.withConsts (zeroRnd :: c₀ :: cs)).withFns (f :: fs)) pre post true st
        (some leak7)) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hrun : ∀ s, ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).pre s →
      ∃ t s₃, Exec isa c (narrowZ k c₀ cs s) t s₃ ∧ abiPreserved (narrowZ k c₀ cs s) s₃ ∧
        ((hedSig k L W).contract (abi.withConsts (c₀ :: cs)) pre8 post8 true st (some leak8)).post
          (narrowZ k c₀ cs s) s₃ ∧
        Exec isa (.seq (.block setup) c) s t (s₃.withRegions s.rd s.wr) := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowZ_pre (post8 := post8) (leak8 := some leak8) hpre hs :
      ((hedSig k L W).contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre8 post8 true st (some leak8)).pre _)
    obtain ⟨-, hrd, hwr, -⟩ := det_pre hs
    obtain ⟨-, -, -, -, -, -, hrd', hwr', -⟩ := setup_facts s
    have hc : Covers ((narrowZ k c₀ cs s).rd ++ (narrowZ k c₀ cs s).wr) (s.rd ++ s.wr) := by
      refine Covers.append_left (Covers.left (Covers.of_mem fun r hr => ?_)) (Covers.right (Covers.refl _))
      rw [hrd]
      simp only [narrowZ, State.withRegions_rd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl) | hr
      · exact List.mem_append_left _ (List.mem_cons_self ..)
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    have he' := Exec.widen he (rd := s.rd) (wr := s.wr) hc (Covers.refl _)
    have e₀ : (narrowZ k c₀ cs s).withRegions s.rd s.wr = setupSt s := by
      rw [narrowZ, State.withRegions_withRegions, ← hrd', ← hwr', State.withRegions_self]
    rw [e₀] at he'
    exact ⟨t, s₃, he, ha, hq, by simpa using Exec.seq (Exec.block (setup_run s)) he'⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · replace hs : ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).pre s := hs
    obtain ⟨t, s₃, -, ha, hq, hex⟩ := hrun s hs
    obtain ⟨h5, h6, h7, hg, hsp, hm, -, -, -, hv, -⟩ := setup_facts s
    refine ⟨_, _, hex, ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, ?_⟩
    · have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        revert hr; revert r; decide
      show s₃.gpr r = s.gpr r
      rw [ha.1 r hr, narrowZ_gpr, hg r hne.1 hne.2.1 hne.2.2]
    · show s₃.sp = s.sp
      rw [ha.2.1, narrowZ_sp]
    · show (s₃.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64
      rw [ha.2.2 r hr]
      show ((setupSt s).v r).extractLsb' 0 64 = _
      rw [hv]
    · show ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).post s _
      refine post_consts.mpr ((post_regs (det_hk k L W)).mpr ?_)
      replace hq : ((hedSig k L W).contract (abi.withConsts (c₀ :: cs)) pre8 post8 true st (some leak8)).post _ _ := hq
      replace hq := (post_regs (hed_hk k L W)).mp (post_consts.mp hq)
      rw [narrowZ_args, narrowZ_mem] at hq
      exact hpost _ _ _ _ _ rfl (zero_held (det_pre hs).2.2.2.2.2.2.2) hq
  · replace h₁ : ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).pre s₁ := h₁
    replace h₂ : ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).pre s₂ := h₂
    obtain ⟨hp, hfn⟩ : ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st (some leak7)).pub
        s₁ s₂ ∧ ∀ g ∈ f :: fs, s₁.syms g = s₂.syms g := by
      revert hp
      simp only [Sig.contract, Abi.withFns]
      split
      · exact False.elim
      · exact fun ⟨⟨⟨a, fa⟩, l⟩, b, c⟩ => ⟨⟨⟨a, l⟩, b, c⟩, fa⟩
    obtain ⟨u₁, r₁, f₁, -, -, x₁⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, -, x₂⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]
    obtain ⟨hp, hsy⟩ := pub_consts.mp hp
    have hargs := det_args_eq hp
    obtain ⟨⟨⟨hsp, hdit⟩, hlk⟩, -, -⟩ := (pub_regs (det_hk k L W)).mp hp
    have hz : s₁.syms "VG_MLDSA_ZERO_RND" = s₂.syms "VG_MLDSA_ZERO_RND" := hsy zeroRnd (List.mem_cons_self ..)
    have ha : regArgs (hedSig k L W) (narrowZ k c₀ cs s₁) = regArgs (hedSig k L W) (narrowZ k c₀ cs s₂) := by
      rw [narrowZ_args, narrowZ_args, hargs, hz]
    have hpc : ((hedSig k L W).contract (abi.withConsts (c₀ :: cs)) pre8 post8 true st (some leak8)).pub
        (narrowZ k c₀ cs s₁) (narrowZ k c₀ cs s₂) := pub_consts.mpr ⟨?_, fun c hc => ?_⟩
    · refine hct _ _ _ _ _ _ (narrowZ_pre (post8 := post8) (leak8 := some leak8) hpre h₁)
        (narrowZ_pre (post8 := post8) (leak8 := some leak8) hpre h₂) ?_ f₁ f₂
      revert hpc
      simp only [Sig.contract, Abi.withFns]
      split
      · exact False.elim
      · exact fun ⟨⟨a, l⟩, b, c⟩ => ⟨⟨⟨a, fun g hg => by rw [narrowZ_syms, narrowZ_syms]; exact hfn g hg⟩, l⟩, b, c⟩
    · refine (pub_regs (hed_hk k L W)).mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, fun i _ => by rw [ha], fun r hr => ?_⟩
      · rw [narrowZ_sp, narrowZ_sp, hsp]
      · rw [narrowZ_dit, narrowZ_dit, hdit]
      · show Curry.apply _ leak8 _ _ = Curry.apply _ leak8 _ _
        rw [narrowZ_args, narrowZ_args, narrowZ_mem, narrowZ_mem,
          hleak _ _ _ rfl (zero_held (det_pre h₁).2.2.2.2.2.2.2),
          hleak _ _ _ rfl (zero_held (det_pre h₂).2.2.2.2.2.2.2)]
        exact hlk
      · rw [hed_regArgs] at hr
        simp [hedSig, Sig.descs] at hr
    · rw [narrowZ_syms, narrowZ_syms]
      exact hsy c (List.mem_cons_of_mem _ hc)

/-- The deterministic contract's precondition holds where the hedged one's
does, if its `rnd` buffer is aligned and apart from the other readable
memory, the table of zero bytes is not one of the hedged contract's, and its
precondition gives the deterministic one's where only `rnd` changes. -/
theorem sat_of_hed {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Option (Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat))}
    {s : State} (hs : ((hedSig k L W).contract (abi.withConsts (c₀ :: cs)) pre8 post8 true st leak8).pre s)
    (hfresh : ∀ c ∈ c₀ :: cs, c.1 ≠ "VG_MLDSA_ZERO_RND") (hal : (s.gpr .x5).toNat % 64 = 0)
    (hdisj : ∀ R ∈ ([⟨s.gpr .x0, k.n * k.elem.size⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩,
        ⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩] ++ constRegs (c₀ :: cs) s : List Region),
        R.Disjoint ⟨s.gpr .x5, 32⟩)
    (hpre : ∀ m' : Mem, (∀ R ∈ ([⟨s.gpr .x0, k.n * k.elem.size⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩,
        ⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩] : List Region), ∀ a, R.Contains a 1 → m' a = s.mem a) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (regArgs (hedSig k L W) s) s.mem →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre
        [s.gpr .x0, s.gpr .x1, s.gpr .x2, s.gpr .x3, s.gpr .x4, s.gpr .x6, s.gpr .x7] m') :
    ∃ d, ((detSig k L W).contract (abi.withConsts (zeroRnd :: c₀ :: cs)) pre post true st leak).pre d := by
  obtain ⟨hs, hk⟩ := pre_consts.mp hs
  obtain ⟨hsp, -, hwr, hpw, hres, hb, hp⟩ := (pre_regs (hed_hk k L W)).mp hs
  obtain ⟨-, hheld, ht, hkal⟩ := hk
  rw [hed_regRegions] at hpw hres hb hwr
  let d := detOf k (c₀ :: cs) s
  have hsy : ∀ c ∈ c₀ :: cs, d.syms c.1 = s.syms c.1 := fun c hc => by
    show (if c.1 = "VG_MLDSA_ZERO_RND" then _ else _) = _
    simp only [hfresh c hc, ↓reduceIte]
  have hK : constRegs (c₀ :: cs) d = constRegs (c₀ :: cs) s := by
    simp only [constRegs, Abi.constRegions]
    exact List.map_congr_left fun c hc => by rw [hsy c hc]
  have hZ : (s.gpr .x5).toNat + 32 * Elem.size .u8 ≤ 2 ^ 64 := hb (⟨s.gpr .x5, 32 * Elem.size .u8⟩, false) (by simp)
  have hlen : (constRegs (zeroRnd :: c₀ :: cs) d).length = (zeroRnd :: c₀ :: cs).length := by
    simp [Abi.constRegions]
  have hzd : d.syms "VG_MLDSA_ZERO_RND" = s.gpr .x5 := by
    simp [d, detOf]
  have hcK : constRegs (zeroRnd :: c₀ :: cs) d = ⟨s.gpr .x5, 8 * zeroRnd.2.length⟩ :: constRegs (c₀ :: cs) s := by
    rw [← hK]
    simp only [constRegs, Abi.constRegions, List.map_cons]
    rw [show d.syms zeroRnd.1 = s.gpr .x5 from hzd]
  have hrdD : d.rd = [⟨s.gpr .x0, k.n * k.elem.size⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩,
      ⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩] ++ constRegs (zeroRnd :: c₀ :: cs) d := by
    rw [hcK]; rfl
  have hwrD : d.wr = s.wr := rfl
  have hspD : d.sp = s.sp := rfl
  have hreg : regRegions (detSig k L W) d =
      [(⟨s.gpr .x0, k.n * k.elem.size⟩, false), (⟨s.gpr .x1, (s.gpr .x2).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .x3, (s.gpr .x4).toNat * Elem.size .u8⟩, false), (⟨s.gpr .x6, L * Elem.size .u8⟩, true),
        (⟨s.gpr .x7, W * Elem.size .u64⟩, true)] := rfl
  simp only [List.pairwise_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
    false_implies, true_implies, true_and, List.mem_cons] at hpw
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨z1, z2⟩, e1, -⟩ := hpw
  refine ⟨d, pre_consts.mpr ⟨(pre_regs (det_hk k L W)).mpr ⟨hsp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · show d.rd.take (d.rd.length - (zeroRnd :: c₀ :: cs).length) =
      ((regRegions (detSig k L W) d).filter (!·.2)).map (·.1)
    rw [hrdD, List.length_append, hlen, Nat.add_sub_cancel, List.take_left' rfl, hreg]
    rfl
  · show s.wr = _
    have hwr' : s.wr = [⟨s.gpr .x6, L * Elem.size .u8⟩, ⟨s.gpr .x7, W * Elem.size .u64⟩] := hwr
    rw [hwr']
    rfl
  · show (regRegions (detSig k L W) d).Pairwise _
    rw [hreg]
    simp only [List.pairwise_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
      false_implies, true_implies, true_and, List.mem_cons]
    exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, e1, fun _ => trivial⟩
  · show ∀ r ∈ stackBelow d.sp st, ∀ a ∈ regRegions (detSig k L W) d, _
    intro r hr a ha
    rw [hreg] at ha
    have hd := hres r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd (⟨s.gpr .x6, L * Elem.size .u8⟩, true) (by simp)
    · exact hd (⟨s.gpr .x7, W * Elem.size .u64⟩, true) (by simp)
  · show ∀ a ∈ regRegions (detSig k L W) d, _
    intro a ha
    rw [hreg] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb (⟨s.gpr .x6, L * Elem.size .u8⟩, true) (by simp)
    · exact hb (⟨s.gpr .x7, W * Elem.size .u64⟩, true) (by simp)
  · show Curry.apply _ pre (regArgs (detSig k L W) d) (zeroed s.mem (s.gpr .x5))
    exact hpre _ (fun R hR a ha => zeroed_out (hdisj R (List.mem_append_left _ hR)) ha) hp
  · show d.rd.drop (d.rd.length - (zeroRnd :: c₀ :: cs).length) = _
    rw [hrdD, List.length_append, hlen, Nat.add_sub_cancel, List.drop_left' rfl]
  · intro c hc i hi
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · show (zeroed s.mem (s.gpr .x5)).readW (d.syms "VG_MLDSA_ZERO_RND" + _) 64 = _
      rw [hzd, zeroed_readW _ _ hi]
      rcases i with _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi]
    · have hc' : c ∈ c₀ :: cs := by simpa using hc
      show (zeroed s.mem (s.gpr .x5)).readW (d.syms c.1 + _) 64 = _
      have hR : (⟨s.syms c.1, 8 * c.2.length⟩ : Region) ∈ constRegs (c₀ :: cs) s :=
        List.mem_map.mpr ⟨c, hc', rfl⟩
      have hbd : (s.syms c.1).toNat + 8 * c.2.length ≤ 2 ^ 64 := (ht _ hR).1
      have hcont : ∀ j < 64 / 8, (⟨s.syms c.1, 8 * c.2.length⟩ : Region).Contains
          (s.syms c.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) 1 := by
        intro j hj
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact Offset.contains_base _ (by omega) (by omega)
      rw [hsy c hc', Mem.readW_congr (m' := s.mem) fun j hj =>
        zeroed_out (hdisj _ (List.mem_append_right _ hR)) (hcont j hj)]
      exact hheld c hc' i hi
  · intro t htc
    rw [hcK] at htc
    rcases List.mem_cons.mp htc with rfl | htc
    · refine ⟨hZ, fun r hr => ?_, fun r hr => ?_⟩
      · have hwr' : s.wr = [⟨s.gpr .x6, L * Elem.size .u8⟩, ⟨s.gpr .x7, W * Elem.size .u64⟩] := hwr
        rw [hwrD, hwr'] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact z1
        · exact z2
      · exact (hres r hr (⟨s.gpr .x5, 32 * Elem.size .u8⟩, false) (by simp)).symm
    · exact ht t htc
  · intro t htc
    rw [hcK] at htc
    rcases List.mem_cons.mp htc with rfl | htc
    · exact hal
    · exact hkal t htc

end

end VG.Proof.MlDsa.AArch64.Det
