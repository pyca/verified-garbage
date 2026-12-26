module

-- separate module: the register shuffle's proof for any code verified against the hedged contract, which keeps it out of the large `Scrub.lean`

public import VerifiedGarbage.Impl.MlDsa.RISCV64.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.RISCV64.Consts
public import VerifiedGarbage.Proof.Framework.RISCV64.StackScratch
import VerifiedGarbage.Proof.Framework.RISCV64.Inline
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-DSA on RISC-V, deterministic message signing: the code before the hedged code

`.seq (.block setup) c` (`Impl/MlDsa/RISCV64/Deterministic.lean`) runs `c`
with the arguments of the hedged signature (`Det.hedSig`): its own
(`Det.detSig`), with the address of the table of 32 zero bytes
(`Det.zeroRnd`) inserted as `rnd`. It changes no memory and moves no stack
pointer: `c` runs from the state after `setup`, its permissions narrowed to
its contract's, where the zero bytes are one of its read-only buffers.
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Det

open VG VG.RISCV64 VG.Proof.MlDsa.Det
open VG.Impl.MlDsa.RISCV64.Deterministic (setup)

theorem hed_hk (k : KeyArr) (L W : Nat) : ((hedSig k L W).words abi.ptrBits).length ≤ 8 := Nat.le_of_ble_eq_true rfl
theorem det_hk (k : KeyArr) (L W : Nat) : ((detSig k L W).words abi.ptrBits).length ≤ 8 := Nat.le_of_ble_eq_true rfl
theorem hed_hl (k : KeyArr) (L W : Nat) : Sig.noLists (hedSig k L W).params = true := rfl
theorem det_hl (k : KeyArr) (L W : Nat) : Sig.noLists (detSig k L W).params = true := rfl

/-! ## `setup` -/

/-- The state after `setup`. -/
def setupSt (s : State) : State := ((execBlock isa setup s).map Prod.fst).getD s

theorem setup_run (s : State) : execBlock isa setup s = some (setupSt s, []) := by
  simp [setupSt, setup, execBlock, isa, exec, addrs, imm12]

theorem setup_facts (s : State) :
    (setupSt s).gpr .a5 = s.syms "VG_MLDSA_ZERO_RND" ∧ (setupSt s).gpr .a6 = s.gpr .a5 ∧
      (setupSt s).gpr .a7 = s.gpr .a6 ∧
      (∀ q, q ≠ .a5 → q ≠ .a6 → q ≠ .a7 → (setupSt s).gpr q = s.gpr q) ∧
      (setupSt s).sp = s.sp ∧ (setupSt s).mem = s.mem ∧ (setupSt s).rd = s.rd ∧ (setupSt s).wr = s.wr ∧
      (setupSt s).syms = s.syms ∧ (setupSt s).unknowns = s.unknowns := by
  simp only [setupSt, setup, execBlock, isa, exec, State.write, addrs, imm12]
  refine ⟨by simp, by simp, by simp, fun q h5 h6 h7 => by simp [h5, h6, h7], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-! ## The arguments and regions -/

theorem det_bufs (k : KeyArr) (L W : Nat) (s : State) :
    Sig.bufs (detSig k L W).params (regArgs (detSig k L W) s) =
      [(⟨s.gpr .a0, k.n * k.elem.size⟩, false), (⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩, false), (⟨s.gpr .a5, L * Elem.size .u8⟩, true),
        (⟨s.gpr .a6, W * Elem.size .u64⟩, true)] := rfl

theorem hed_bufs (k : KeyArr) (L W : Nat) (s : State) :
    Sig.bufs (hedSig k L W).params (regArgs (hedSig k L W) s) =
      [(⟨s.gpr .a0, k.n * k.elem.size⟩, false), (⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩, false), (⟨s.gpr .a5, 32 * Elem.size .u8⟩, false),
        (⟨s.gpr .a6, L * Elem.size .u8⟩, true), (⟨s.gpr .a7, W * Elem.size .u64⟩, true)] := rfl

theorem align_pos (e : Elem) : 0 < e.align := by
  induction e <;> simp_all [Elem.align]

theorem det_aligned (k : KeyArr) (L W : Nat) (s : State) :
    (∀ q ∈ Sig.alignedBufs (detSig k L W).params (regArgs (detSig k L W) s), q.1.toNat % q.2 = 0) ↔
      (s.gpr .a0).toNat % k.elem.align = 0 ∧ (s.gpr .a6).toNat % 8 = 0 := by
  obtain ⟨e, n⟩ := k
  show (∀ q ∈ (if 1 < e.align then (s.gpr .a0, e.align) :: [(s.gpr .a6, 8)] else [(s.gpr .a6, 8)]), _) ↔ _
  by_cases h : 1 < e.align
  · simp [h]
  · have h1 : e.align = 1 := Nat.le_antisymm (Nat.le_of_not_lt h) (align_pos e)
    simp [h1, Nat.mod_one]

theorem hed_aligned (k : KeyArr) (L W : Nat) (s : State) :
    (∀ q ∈ Sig.alignedBufs (hedSig k L W).params (regArgs (hedSig k L W) s), q.1.toNat % q.2 = 0) ↔
      (s.gpr .a0).toNat % k.elem.align = 0 ∧ (s.gpr .a7).toNat % 8 = 0 := by
  obtain ⟨e, n⟩ := k
  show (∀ q ∈ (if 1 < e.align then (s.gpr .a0, e.align) :: [(s.gpr .a7, 8)] else [(s.gpr .a7, 8)]), _) ↔ _
  by_cases h : 1 < e.align
  · simp [h]
  · have h1 : e.align = 1 := Nat.le_antisymm (Nat.le_of_not_lt h) (align_pos e)
    simp [h1, Nat.mod_one]

theorem det_regArgs (k : KeyArr) (L W : Nat) (s : State) :
    regArgs (detSig k L W) s = [s.gpr .a0, s.gpr .a1, s.gpr .a2, s.gpr .a3, s.gpr .a4, s.gpr .a5, s.gpr .a6] := rfl

theorem hed_regArgs (k : KeyArr) (L W : Nat) (s : State) :
    regArgs (hedSig k L W) s =
      [s.gpr .a0, s.gpr .a1, s.gpr .a2, s.gpr .a3, s.gpr .a4, s.gpr .a5, s.gpr .a6, s.gpr .a7] := rfl

theorem setup_args (k : KeyArr) (L W : Nat) (s : State) :
    regArgs (hedSig k L W) (setupSt s) = ins (regArgs (detSig k L W) s) (s.syms "VG_MLDSA_ZERO_RND") := by
  obtain ⟨h5, h6, h7, hg, -⟩ := setup_facts s
  rw [hed_regArgs, det_regArgs, h5, h6, h7, hg .a0 (by decide) (by decide) (by decide),
    hg .a1 (by decide) (by decide) (by decide), hg .a2 (by decide) (by decide) (by decide),
    hg .a3 (by decide) (by decide) (by decide), hg .a4 (by decide) (by decide) (by decide)]
  rfl

section
variable {k : KeyArr} {L W st : Nat} {sig : Sig}

theorem pre_leak {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s : State} :
    (sig.contract abi pre post wa st leak).pre s ↔ (sig.contract abi pre post wa st).pre s := Iff.rfl

theorem post_leak {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s s' : State} :
    (sig.contract abi pre post wa st leak).post s s' ↔ (sig.contract abi pre post wa st).post s s' := Iff.rfl

end

section
variable {k : KeyArr} {L W st : Nat}
  {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)} {post : (detSig k L W).Post abi.ptrBits}
  {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The wrapper's precondition, spelled out. -/
theorem det_pre {s : State}
    (hs : ((detSig k L W).contract (abi.withConsts [zeroRnd]) pre post true st leak).pre s) :
    (s.sp.toNat % 16 = 0 ∧ (st = 0 ∨ st ≤ s.sp.toNat)) ∧
      s.rd = [⟨s.gpr .a0, k.n * k.elem.size⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩,
        ⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩] ++ constRegs [zeroRnd] s ∧
      s.wr = [⟨s.gpr .a5, L * Elem.size .u8⟩, ⟨s.gpr .a6, W * Elem.size .u64⟩] ∧
      (Sig.bufs (detSig k L W).params (regArgs (detSig k L W) s)).Pairwise
        (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ stackBelow s.sp st, ∀ a ∈ Sig.bufs (detSig k L W).params (regArgs (detSig k L W) s), r.Disjoint a.1) ∧
      (∀ a ∈ Sig.bufs (detSig k L W).params (regArgs (detSig k L W) s), a.1.base.toNat + a.1.len ≤ 2 ^ 64) ∧
      Curry.apply ((detSig k L W).words abi.ptrBits) pre (regArgs (detSig k L W) s) s.mem ∧
      ((s.gpr .a0).toNat % k.elem.align = 0 ∧ (s.gpr .a6).toNat % 8 = 0) ∧
      ConstsOk [zeroRnd] st s := by
  obtain ⟨hs, hk⟩ := pre_consts.mp hs
  obtain ⟨hsp, hrd, hwr, hpw, hres, hb, hp, hal⟩ := (pre_regs (det_hk k L W) (det_hl k L W)).mp (pre_leak.mp hs)
  refine ⟨hsp, ?_, hwr.trans (by rw [det_bufs]; rfl), hpw, hres, hb, hp, ?_, hk⟩
  · rw [← List.take_append_drop (s.rd.length - [zeroRnd].length) s.rd, hk.1]
    have h1 : s.rd.take (s.rd.length - [zeroRnd].length) = (stripConsts [zeroRnd] s).rd := rfl
    rw [h1, hrd, det_bufs]
    rfl
  · exact (det_aligned k L W s).mp hal

/-- The callee's state, with the permissions of its contract. -/
def narrowZ (k : KeyArr) (s : State) : State :=
  (setupSt s).withRegions
    [⟨s.gpr .a0, k.n * k.elem.size⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩,
      ⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩, ⟨s.syms "VG_MLDSA_ZERO_RND", 32 * Elem.size .u8⟩] s.wr

theorem narrowZ_gpr (s : State) : (narrowZ k s).gpr = (setupSt s).gpr := rfl
theorem narrowZ_mem (s : State) : (narrowZ k s).mem = s.mem := (setup_facts s).2.2.2.2.2.1
theorem narrowZ_sp (s : State) : (narrowZ k s).sp = s.sp := (setup_facts s).2.2.2.2.1

theorem narrowZ_args (s : State) :
    regArgs (hedSig k L W) (narrowZ k s) = ins (regArgs (detSig k L W) s) (s.syms "VG_MLDSA_ZERO_RND") :=
  setup_args k L W s

/-- The zero bytes hold zero. -/
theorem zero_held {s : State} (hk : ConstsOk [zeroRnd] st s) :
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
    {s : State} (hs : ((detSig k L W).contract (abi.withConsts [zeroRnd]) pre post true st leak).pre s) :
    ((hedSig k L W).contract abi pre8 post8 true st leak8).pre (narrowZ k s) := by
  obtain ⟨hsp, hrd, hwr, hpw, hres, hb, hp, hal, hk⟩ := det_pre hs
  obtain ⟨h5, h6, h7, hg, hsp', hm, -, -, hsy, -⟩ := setup_facts s
  obtain ⟨hk1, hheld, ht, hkal⟩ := hk
  have hz := ht (⟨s.syms "VG_MLDSA_ZERO_RND", 8 * zeroRnd.2.length⟩) (List.mem_cons_self ..)
  have hbufs : Sig.bufs (hedSig k L W).params (regArgs (hedSig k L W) (narrowZ k s)) =
      [(⟨s.gpr .a0, k.n * k.elem.size⟩, false), (⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩, false),
        (⟨s.syms "VG_MLDSA_ZERO_RND", 32 * Elem.size .u8⟩, false),
        (⟨s.gpr .a5, L * Elem.size .u8⟩, true), (⟨s.gpr .a6, W * Elem.size .u64⟩, true)] := by
    show Sig.bufs (hedSig k L W).params (regArgs (hedSig k L W) (setupSt s)) = _
    rw [hed_bufs, h5, h6, h7, hg .a0 (by decide) (by decide) (by decide),
      hg .a1 (by decide) (by decide) (by decide), hg .a2 (by decide) (by decide) (by decide),
      hg .a3 (by decide) (by decide) (by decide), hg .a4 (by decide) (by decide) (by decide)]
  rw [det_bufs] at hpw hres hb
  refine pre_leak.mpr ((pre_regs (hed_hk k L W) (hed_hl k L W)).mpr ⟨by rw [narrowZ_sp]; exact hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [hbufs]; rfl
  · rw [hbufs]; exact hwr.trans rfl
  · rw [hbufs]
    have hzw := hz.2.1
    rw [hwr] at hzw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hzw
    simp only [List.pairwise_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
      false_implies, true_implies, true_and, List.mem_cons] at hpw ⊢
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, -⟩ := hpw
    exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨hzw.1, hzw.2⟩, d1, fun _ => trivial⟩
  · rw [hbufs, narrowZ_sp]
    intro r hr a ha
    have hd := hres r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact (hz.2.2 r hr).symm
    · exact hd _ (by simp)
    · exact hd _ (by simp)
  · rw [hbufs]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hz.1
    · exact hb _ (by simp)
    · exact hb _ (by simp)
  · rw [narrowZ_args, narrowZ_mem]
    exact hpre _ _ _ rfl (zero_held ⟨hk1, hheld, ht, hkal⟩) hp
  · refine (hed_aligned k L W _).mpr ?_
    rw [narrowZ_gpr, h7, hg .a0 (by decide) (by decide) (by decide)]
    exact hal

theorem det_args_eq {s₁ s₂ : State}
    (hp : ((detSig k L W).contract abi pre post true st leak).pub s₁ s₂) :
    regArgs (detSig k L W) s₁ = regArgs (detSig k L W) s₂ := by
  obtain ⟨-, ha⟩ := (pub_regsL (det_hk k L W) (det_hl k L W)).mp hp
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
  rw [show s₁.gpr .a0 = s₂.gpr .a0 from e 0 (by decide), show s₁.gpr .a1 = s₂.gpr .a1 from e 1 (by decide),
    show s₁.gpr .a2 = s₂.gpr .a2 from e 2 (by decide), show s₁.gpr .a3 = s₂.gpr .a3 from e 3 (by decide),
    show s₁.gpr .a4 = s₂.gpr .a4 from e 4 (by decide), show s₁.gpr .a5 = s₂.gpr .a5 from e 5 (by decide),
    show s₁.gpr .a6 = s₂.gpr .a6 from e 6 (by decide)]

/-- Code verified against the hedged contract `hedSig`'s is verified against
the deterministic one `detSig`'s, with the table of zero bytes, when `setup`
runs before it, if the callee's precondition, postcondition and leak of the
wrapper's arguments with the zero bytes' address inserted as `rnd` give the
wrapper's. -/
theorem verified {c : Prog isa}
    {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}
    {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
    (h : Verified target c ((hedSig k L W).contract abi pre8 post8 true st (some leak8)))
    (hpre : ∀ vs z m, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m)
    (hpost : ∀ vs z m m' r, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m m' r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m' r)
    (hleak : ∀ vs z m, vs.length = 7 → (∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, ((detSig k L W).contract (abi.withConsts [zeroRnd]) pre post true st (some leak7)).pre s) :
    Verified target (.seq (.block setup) c)
      ((detSig k L W).contract (abi.withConsts [zeroRnd]) pre post true st (some leak7)) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hrun : ∀ s, ((detSig k L W).contract (abi.withConsts [zeroRnd]) pre post true st (some leak7)).pre s →
      ∃ t s₃, Exec isa c (narrowZ k s) t s₃ ∧ abiPreserved (narrowZ k s) s₃ ∧
        ((hedSig k L W).contract abi pre8 post8 true st (some leak8)).post (narrowZ k s) s₃ ∧
        Exec isa (.seq (.block setup) c) s t (s₃.withRegions s.rd s.wr) := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowZ_pre (post8 := post8) (leak8 := some leak8) hpre hs)
    obtain ⟨-, hrd, -⟩ := det_pre hs
    obtain ⟨-, -, -, -, -, -, hrd', hwr', -⟩ := setup_facts s
    have hc : Covers ((narrowZ k s).rd ++ (narrowZ k s).wr) (s.rd ++ s.wr) := by
      intro a n ⟨r, hr, hcr⟩
      refine ⟨r, ?_, hcr⟩
      rw [hrd]
      simp only [narrowZ, State.withRegions_rd, State.withRegions_wr, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr ⊢
      rcases hr with (rfl | rfl | rfl | rfl) | hr
      · exact .inl (.inl (.inl rfl))
      · exact .inl (.inl (.inr (.inl rfl)))
      · exact .inl (.inl (.inr (.inr rfl)))
      · exact .inl (.inr (by simp [Abi.constRegions, zeroRnd, Elem.size]))
      · exact .inr hr
    have he' := Exec.widen he (rd := s.rd) (wr := s.wr) hc (fun _ _ h => h)
    have e₀ : (narrowZ k s).withRegions s.rd s.wr = setupSt s := by
      rw [narrowZ, State.withRegions_withRegions, ← hrd', ← hwr', State.withRegions_self]
    rw [e₀] at he'
    exact ⟨t, s₃, he, ha, hq, by simpa using Exec.seq (Exec.block (setup_run s)) he'⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, ha, hq, hex⟩ := hrun s hs
    obtain ⟨h5, h6, h7, hg, hsp, hm, -⟩ := setup_facts s
    refine ⟨_, _, hex, ⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
    · have hne : r ≠ .a5 ∧ r ≠ .a6 ∧ r ≠ .a7 := by
        revert hr; revert r; decide
      show s₃.gpr r = s.gpr r
      rw [ha.1 r hr, narrowZ_gpr, hg r hne.1 hne.2.1 hne.2.2]
    · show s₃.sp = s.sp
      rw [ha.2.1, narrowZ_sp]
    · show s₃.gpr .ra = s.gpr .ra
      rw [ha.2.2, narrowZ_gpr, hg .ra (by decide) (by decide) (by decide)]
    · refine post_consts.mpr (post_leak.mpr ((post_regs (det_hk k L W)).mpr ?_))
      replace hq := (post_regs (hed_hk k L W)).mp (post_leak.mp hq)
      rw [narrowZ_args, narrowZ_mem] at hq
      exact hpost _ _ _ _ _ rfl (zero_held (det_pre hs).2.2.2.2.2.2.2.2) hq
  · obtain ⟨u₁, r₁, f₁, -, -, x₁⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, -, x₂⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]
    obtain ⟨hp, hsy⟩ := pub_consts.mp hp
    have hargs := det_args_eq hp
    obtain ⟨⟨hsp, hlk⟩, -⟩ := (pub_regsL (det_hk k L W) (det_hl k L W)).mp hp
    have hz : s₁.syms "VG_MLDSA_ZERO_RND" = s₂.syms "VG_MLDSA_ZERO_RND" := hsy zeroRnd (List.mem_cons_self ..)
    have ha : regArgs (hedSig k L W) (narrowZ k s₁) = regArgs (hedSig k L W) (narrowZ k s₂) := by
      rw [narrowZ_args, narrowZ_args, hargs, hz]
    refine hct _ _ _ _ _ _ (narrowZ_pre hpre h₁) (narrowZ_pre hpre h₂)
      ((pub_regsL (hed_hk k L W) (hed_hl k L W)).mpr ⟨⟨?_, ?_⟩, fun i _ => by rw [ha]⟩) f₁ f₂
    · rw [narrowZ_sp, narrowZ_sp, hsp]
    · show Curry.apply _ leak8 _ _ = Curry.apply _ leak8 _ _
      rw [narrowZ_args, narrowZ_args, narrowZ_mem, narrowZ_mem,
        hleak _ _ _ rfl (zero_held (det_pre h₁).2.2.2.2.2.2.2.2),
        hleak _ _ _ rfl (zero_held (det_pre h₂).2.2.2.2.2.2.2.2)]
      exact hlk

/-! ## Satisfiable -/

/-- The state in which the deterministic contract's precondition holds, from
one in which the hedged one's does: `sig` and `scratch` moved down a
register, and the hedged `rnd` buffer zeroed and named as the table of zero
bytes. -/
def detOf (k : KeyArr) (s : State) : State :=
  { s with
    gpr := fun r => if r = .a5 then s.gpr .a6 else if r = .a6 then s.gpr .a7 else s.gpr r
    mem := zeroed s.mem (s.gpr .a5)
    syms := fun n => if n = "VG_MLDSA_ZERO_RND" then s.gpr .a5 else s.syms n
    rd := [⟨s.gpr .a0, k.n * k.elem.size⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩,
      ⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩, ⟨s.gpr .a5, 8 * zeroRnd.2.length⟩] }

/-- The deterministic contract's precondition holds where the hedged one's
does, if its `rnd` buffer is aligned and apart from the other readable
memory, and its precondition gives the deterministic one's where only `rnd`
changes. -/
theorem sat_of_hed {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Option (Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat))}
    {s : State} (hs : ((hedSig k L W).contract abi pre8 post8 true st leak8).pre s)
    (hal : (s.gpr .a5).toNat % 64 = 0)
    (hdisj : ∀ R ∈ ([⟨s.gpr .a0, k.n * k.elem.size⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩,
        ⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩] : List Region), R.Disjoint ⟨s.gpr .a5, 32⟩)
    (hpre : ∀ m' : Mem, (∀ R ∈ ([⟨s.gpr .a0, k.n * k.elem.size⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩,
        ⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩] : List Region), ∀ a, R.Contains a 1 → m' a = s.mem a) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (regArgs (hedSig k L W) s) s.mem →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre
        [s.gpr .a0, s.gpr .a1, s.gpr .a2, s.gpr .a3, s.gpr .a4, s.gpr .a6, s.gpr .a7] m') :
    ∃ d, ((detSig k L W).contract (abi.withConsts [zeroRnd]) pre post true st leak).pre d := by
  obtain ⟨hsp, -, hwr, hpw, hres, hb, hp, hali⟩ := (pre_regs (hed_hk k L W) (hed_hl k L W)).mp (pre_leak.mp hs)
  rw [hed_bufs] at hpw hres hb hwr
  rw [hed_aligned] at hali
  let d := detOf k s
  have hZ : (s.gpr .a5).toNat + 32 * Elem.size .u8 ≤ 2 ^ 64 := hb (⟨s.gpr .a5, 32 * Elem.size .u8⟩, false) (by simp)
  have hzd : d.syms "VG_MLDSA_ZERO_RND" = s.gpr .a5 := by simp [d, detOf]
  have hcK : constRegs [zeroRnd] d = [⟨s.gpr .a5, 8 * zeroRnd.2.length⟩] := by
    simp only [constRegs, Abi.constRegions, List.map_cons, List.map_nil]
    rw [show d.syms zeroRnd.1 = s.gpr .a5 from hzd]
  have hrdD : d.rd = [⟨s.gpr .a0, k.n * k.elem.size⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩,
      ⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩] ++ constRegs [zeroRnd] d := by
    rw [hcK]; rfl
  have hwr' : s.wr = [⟨s.gpr .a6, L * Elem.size .u8⟩, ⟨s.gpr .a7, W * Elem.size .u64⟩] := hwr
  have hreg : Sig.bufs (detSig k L W).params (regArgs (detSig k L W) d) =
      [(⟨s.gpr .a0, k.n * k.elem.size⟩, false), (⟨s.gpr .a1, (s.gpr .a2).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .a3, (s.gpr .a4).toNat * Elem.size .u8⟩, false), (⟨s.gpr .a6, L * Elem.size .u8⟩, true),
        (⟨s.gpr .a7, W * Elem.size .u64⟩, true)] := rfl
  simp only [List.pairwise_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
    false_implies, true_implies, true_and, List.mem_cons] at hpw
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨z1, z2⟩, e1, -⟩ := hpw
  refine ⟨d, pre_consts.mpr ⟨pre_leak.mpr ((pre_regs (det_hk k L W) (det_hl k L W)).mpr
    ⟨hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩), ?_, ?_, ?_, ?_⟩⟩
  · show d.rd.take (d.rd.length - [zeroRnd].length) =
      ((Sig.bufs (detSig k L W).params (regArgs (detSig k L W) d)).filter (!·.2)).map (·.1)
    rw [hrdD, hcK, hreg]
    rfl
  · show s.wr = _
    rw [hwr']
    rfl
  · show (Sig.bufs (detSig k L W).params (regArgs (detSig k L W) d)).Pairwise _
    rw [hreg]
    simp only [List.pairwise_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
      false_implies, true_implies, true_and, List.mem_cons]
    exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, e1, fun _ => trivial⟩
  · show ∀ r ∈ stackBelow d.sp st, ∀ a ∈ Sig.bufs (detSig k L W).params (regArgs (detSig k L W) d), _
    intro r hr a ha
    rw [hreg] at ha
    have hd := hres r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd _ (by simp)
    · exact hd (⟨s.gpr .a6, L * Elem.size .u8⟩, true) (by simp)
    · exact hd (⟨s.gpr .a7, W * Elem.size .u64⟩, true) (by simp)
  · show ∀ a ∈ Sig.bufs (detSig k L W).params (regArgs (detSig k L W) d), _
    intro a ha
    rw [hreg] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb (⟨s.gpr .a6, L * Elem.size .u8⟩, true) (by simp)
    · exact hb (⟨s.gpr .a7, W * Elem.size .u64⟩, true) (by simp)
  · show Curry.apply _ pre (regArgs (detSig k L W) d) (zeroed s.mem (s.gpr .a5))
    exact hpre _ (fun R hR a ha => zeroed_out (hdisj R hR) ha) hp
  · exact (det_aligned k L W _).mpr hali
  · show d.rd.drop (d.rd.length - [zeroRnd].length) = _
    rw [hrdD, hcK]
    rfl
  · intro c hc i hi
    simp only [List.mem_singleton] at hc
    subst hc
    show (zeroed s.mem (s.gpr .a5)).readW (d.syms "VG_MLDSA_ZERO_RND" + _) 64 = _
    rw [hzd, zeroed_readW _ _ hi]
    rcases i with _ | _ | _ | _ | i
    all_goals first | rfl | omega_using [hi]
  · intro t htc
    rw [hcK] at htc
    simp only [List.mem_singleton] at htc
    subst htc
    refine ⟨hZ, fun r hr => ?_, fun r hr => ?_⟩
    · have hr' : r ∈ s.wr := hr
      rw [hwr'] at hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact z1
      · exact z2
    · exact (hres r hr (⟨s.gpr .a5, 32 * Elem.size .u8⟩, false) (by simp)).symm
  · intro t htc
    rw [hcK] at htc
    simp only [List.mem_singleton] at htc
    subst htc
    exact hal

end

end VG.Proof.MlDsa.RISCV64.Det
