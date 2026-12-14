module

public import VerifiedGarbage.Proof.Framework.X86.Taint
import VerifiedGarbage.Proof.Framework.X86.SseTaint
public import VerifiedGarbage.Spec.Rc2.Contract
public import VerifiedGarbage.Proof.Rc2.Contract
import VerifiedGarbage.Proof.Rc2.X86.KeyLit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.Framework.X86.Taint
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Spec.Rc2.Contract
meta import VerifiedGarbage.Proof.Rc2.Contract
meta import VerifiedGarbage.Proof.Rc2.X86.KeyLit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Rc2.X86.KeyIO
public import VerifiedGarbage.Proof.Rc2.X86.KeySteps
public import VerifiedGarbage.TCB.X86.Target
public import VerifiedGarbage.Proof.Framework.X86.CallWith
meta import VerifiedGarbage.Proof.Rc2.X86.KeyIO
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.X86.Wp
meta import VerifiedGarbage.Proof.Framework.X86.CallBody
meta import VerifiedGarbage.Proof.Framework.X86.Call
meta import VerifiedGarbage.Proof.Framework.X86.Wp
meta import VerifiedGarbage.Proof.Rc2.X86.KeySteps
meta import VerifiedGarbage.TCB.X86.Target

/-! ### `Rc2.X86.KeyCorrect`, which this module and modules that import it used -/

section

/-! # Verified RC2 key expansion -/

@[expose] public section

namespace VG.Proof.Rc2.X86

open VG VG.X86 VG.Impl.Rc2.X86

def keyContract : Contract isa where
  pre s :=
    let key : Region := ⟨addr32 (arg s 0), (arg s 1).toNat⟩
    let out : Region := ⟨addr32 (arg s 3), 128⟩
    let scratch : Region := ⟨addr32 (arg s 4), 512⟩
    let args : Region := ⟨argAddr s 0, 20⟩
    s.rd = [key, args] ∧ s.wr = [out, scratch] ∧ key.Disjoint out ∧ key.Disjoint scratch ∧
      out.Disjoint scratch ∧ args.Disjoint out ∧ args.Disjoint scratch ∧
      (Region.mk (addr32 (s.gpr .esp)) 4).Disjoint out ∧
      (Region.mk (addr32 (s.gpr .esp)) 4).Disjoint scratch ∧
      (arg s 0).toNat + (arg s 1).toNat ≤ 2 ^ 32 ∧
      (arg s 3).toNat + 128 ≤ 2 ^ 32 ∧
      (arg s 4).toNat + 512 ≤ 2 ^ 32 ∧ (s.gpr .esp).toNat + 24 ≤ 2 ^ 32 ∧
      Spec.Rc2.validKey (arg s 1).toNat (arg s 2).toNat
  post s s' := Spec.Rc2.scheduleAt s'.mem (addr32 (arg s 3)) =
    Spec.Rc2.expandKey (Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat) (arg s 2).toNat
  pub s₁ s₂ := s₁.gpr .esp = s₂.gpr .esp ∧ ∀ i < 5, arg s₁ i = arg s₂ i

/-- `keyContract`, for code that uses the `n` bytes of stack below `esp`,
which are apart from the buffers it writes. -/
def keyContractS (n : Nat) : Contract isa :=
  { keyContract with
    pre := fun s => keyContract.pre s ∧ n ≤ (s.gpr .esp).toNat ∧
      (below (s.gpr .esp) n).Disjoint ⟨addr32 (arg s 3), 128⟩ ∧
      (below (s.gpr .esp) n).Disjoint ⟨addr32 (arg s 4), 512⟩ }

/-- What the baseline's look-up needs: the 16 bytes at EDI writable, and
`esp` the key expansion's, with the four bytes below it for the return
address. -/
def PiPre (sp : BitVec 32) (s : State) : Prop :=
  InRegions s.wr (addr32 (s.gpr .edi)) 16 ∧ s.gpr .esp = sp ∧ 4 ≤ sp.toNat

/-- The baseline's look-up, a call of `piLookup` (`piLookup_ok`), whose
return address is in the four bytes below `esp`. -/
theorem piCall_lookOk (sp : BitVec 32) : LookOk piCall (PiPre sp) [below sp 4] where
  run s h := by
    obtain ⟨lanes, esp, hsp⟩ := h
    obtain cm : s.callEntry.mem = s.mem.writeW ((s.gpr .esp - BitVec.ofNat 32 4).setWidth 64) (s.unknowns 0) :=
      State.callEntry_mem s
    obtain edi : s.callEntry.gpr .edi = s.gpr .edi := State.callEntry_gpr s (by decide)
    refine WP.callBody (WP.mono (piLookup_ok s.callEntry (by rw [State.callEntry_wr, edi]; exact lanes))
      fun u ⟨heax, k⟩ => ⟨(k.reg .esp (by decide)).trans (State.callEntry_esp s), ?_, ?_⟩)
    · rw [k.mem, cm, show (s.gpr .esp - 4) = s.gpr .esp - BitVec.ofNat 32 4 from rfl]
      exact Mem.readW_writeW_self32 _ _ _
    · obtain U := VG.X86.Wp.Upd.setReg u .esp (s.gpr .esp)
      refine ⟨by rw [U.other _ (by decide), heax, State.callEntry_gpr s (by decide)], fun r hr => ?_, ?_, ?_, ?_⟩
      · by_cases h : r = .esp
        · subst h; exact U.gpr
        · rw [U.other r h, k.reg r hr, State.callEntry_gpr s h]
      · rw [U.mem, k.mem, cm, ← esp]
        exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
          (below_top (Nat.le_refl 4) (by rw [esp]; exact hsp) (by decide))
      · rw [U.rd, k.rd]; rfl
      · rw [U.wr, k.wr]; rfl
  keep s s' h wr edi _ esp _ := ⟨by rw [wr, edi]; exact h.1, by rw [esp]; exact h.2.1, h.2.2⟩

theorem key_body_correct (s : State) (hs : (keyContractS 4).pre s) :
    WP isa expandKey s (fun s' => abiPreserved s s' ∧ keyContract.post s s') := by
  obtain ⟨⟨hrd, hwr, keyOut, keyScratch, outScratch, argsOut, argsScratch, retOut, retScratch, keyFit, outFit,
    scratchFit, spFit, ht, ht', hb, hb'⟩, spLo, stkOut, stkScratch⟩ := hs
  obtain writes : ∀ i < 4, InRegions s.wr (addr32 (arg s 4) + BitVec.ofNat 64 (4 * i)) 4 := by
    intro i hi
    rw [hwr]
    exact ⟨⟨addr32 (arg s 4), 512⟩, by simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  have argRead (st : State) (rd : st.rd = s.rd) (wr : st.wr = s.wr)
      (sp : st.gpr .esp = s.gpr .esp) : ∀ i < 5, InRegions (st.rd ++ st.wr) (argAddr st i) 4 := by
    intro i hi
    obtain fit : (st.gpr .esp).toNat + 24 ≤ 2 ^ 32 := by rw [sp]; exact spFit
    rw [argAddr_eq st i (by omega_using [hi, fit]), sp, rd, wr, hrd, hwr]
    exact ⟨⟨argAddr s 0, 20⟩, by simp, argContains s spFit i hi⟩
  -- The stack the look-ups' calls use is apart from the arguments and the return address.
  obtain stkEq : below (s.gpr .esp) 4 = ⟨addr32 (s.gpr .esp) - BitVec.ofNat 64 4, 4⟩ := by
    show (⟨(s.gpr .esp - BitVec.ofNat 32 4).setWidth 64, 4⟩ : Region) = _
    rw [Taint.sub_setWidth spLo]; rfl
  obtain argsStk : (Region.mk (argAddr s 0) 20).Disjoint (below (s.gpr .esp) 4) := by
    rw [stkEq, argAddr_eq s 0 (by omega_using [spFit])]
    exact Offset.disjoint_below _ (by decide)
  obtain retStk : (Region.mk (addr32 (s.gpr .esp)) 4).Disjoint (below (s.gpr .esp) 4) := by
    rw [stkEq]; exact Offset.base_disjoint_below _ (by decide)
  rw [expandKey]
  apply WP.seq
  obtain ⟨s₀, run₀, scratch₀, keep₀⟩ := loadArg_ok s .eax 4 (argRead s rfl rfl rfl 4 (by decide))
  refine WP.of_runBlock ⟨s₀, run₀, ?_⟩
  have gpr₀ (r : Reg) (hr : r ≠ .eax) : s₀.gpr r = s.gpr r := keep₀.reg r (by simpa using hr)
  apply WP.seq
  rw [WP.block_append_iff, keySave_eq]
  apply WP.mono (saveCode_ok s₀ .eax savedReg 4 (by decide)
    (by rw [scratch₀]; omega_using [scratchFit]) (by rw [keep₀.wr, scratch₀]; exact writes))
  intro s₁ h₁
  obtain sp₁ : s₁.gpr .esp = s.gpr .esp := by rw [h₁.1]; exact gpr₀ .esp (by decide)
  obtain savedFrame : Frame [⟨addr32 (arg s 4), 512⟩] s.mem s₁.mem := by
    rw [h₁.2.2.2, keep₀.mem, scratch₀]
    apply (saveMem_frame_le _ _ _ 4 64 (by decide) (by decide)).sub
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨⟨addr32 (arg s 4), 512⟩, List.mem_cons_self, Region.sub_prefix (by decide)⟩
  obtain args₁ : ∀ i < 5, arg s₁ i = arg s i :=
    args_frame savedFrame sp₁ spFit (by simpa using argsScratch)
  apply WP.mono (pinKey_ok s₁ (argRead s₁ (h₁.2.1.trans keep₀.rd) (h₁.2.2.1.trans keep₀.wr) sp₁))
  intro s₂ ⟨key₂, len₂, ptr₂, zero₂, keep₂⟩
  rw [args₁ 0 (by decide)] at key₂
  rw [args₁ 1 (by decide)] at len₂
  rw [args₁ 3 (by decide)] at ptr₂
  obtain scratchFrame : Frame [⟨addr32 (arg s 4), 512⟩] s.mem s₂.mem := by
    rw [keep₂.mem]; exact savedFrame
  obtain sp₂ : s₂.gpr .esp = s.gpr .esp := (keep₂.reg .esp (by decide)).trans sp₁
  obtain rd₂ : s₂.rd = s.rd := keep₂.rd.trans (h₁.2.1.trans keep₀.rd)
  obtain wr₂ : s₂.wr = s.wr := keep₂.wr.trans (h₁.2.2.1.trans keep₀.wr)
  obtain source₂ : Spec.Rc2.bytesAt s₂.mem (addr32 (s₂.gpr .ebp)) (arg s 1).toNat =
      Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat := by
    rw [key₂]
    exact bytesAt_frame scratchFrame (by simpa using keyScratch) (by omega_using [])
  obtain read₂ : ∀ i < (arg s 1).toNat,
      InRegions (s₂.rd ++ s₂.wr) (addr32 (s₂.gpr .ebp) + BitVec.ofNat 64 i) 1 := by
    intro i hi
    rw [rd₂, wr₂, key₂, hrd, hwr]
    exact ⟨⟨addr32 (arg s 0), (arg s 1).toNat⟩, by simp,
      Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  obtain write₂ : ∀ i < 128, InRegions s₂.wr (addr32 (s₂.gpr .edi) + BitVec.ofNat 64 i) 1 := by
    intro i hi
    rw [wr₂, ptr₂, hwr]
    exact ⟨⟨addr32 (arg s 3), 128⟩, by simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  obtain lanes₂ : InRegions s₂.wr (addr32 (s₂.gpr .edi)) 16 := by
    rw [wr₂, ptr₂, hwr]
    exact ⟨⟨addr32 (arg s 3), 128⟩, by simp, by simp [Region.Contains]⟩
  apply WP.seq
  apply WP.mono (expandCopyFill_ok (piCall_lookOk (s.gpr .esp)) s₂ (arg s 1).toNat ht ht' (by rw [key₂]; exact keyFit)
    (by rw [ptr₂]; exact outFit) (by simpa using len₂) zero₂ read₂ write₂ ⟨lanes₂, sp₂, spLo⟩
    (by rw [ptr₂]; simpa using stkOut.symm) (by rw [key₂, ptr₂]; exact keyOut))
  intro s₃ h₃
  apply WP.seq
  obtain write₃ : ∀ i < 128, InRegions s₃.wr (addr32 (s₃.gpr .edi) + BitVec.ofNat 64 i) 1 := by
    rw [h₃.1.wr, h₃.1.reg .edi (by decide)]; exact write₂
  obtain sp₃ : s₃.gpr .esp = s.gpr .esp := (h₃.1.reg .esp (by decide)).trans sp₂
  obtain argFrame₃ : Frame [⟨addr32 (arg s 4), 512⟩, ⟨addr32 (arg s 3), 128⟩, below (s.gpr .esp) 4]
      s.mem s₃.mem := by
    have outFrame₃ := h₃.1.mem
    rw [ptr₂] at outFrame₃
    exact (scratchFrame.mono (by simp)).trans (outFrame₃.mono (by simp))
  obtain args₃ := args_frame argFrame₃ sp₃ spFit (by simpa using ⟨argsScratch, argsOut, argsStk⟩)
  apply WP.mono (expandReduce_ok (piCall_lookOk (s.gpr .esp)) s₃ _ (arg s 2).toNat hb hb'
    (by rw [h₃.1.reg .edi (by decide), ptr₂]; exact outFit)
    (by rw [h₃.1.reg .edi (by decide), ptr₂]; simpa using stkOut.symm)
    (argRead s₃ (h₃.1.rd.trans rd₂) (h₃.1.wr.trans wr₂) sp₃ 2 (by decide))
    (by simpa only [arg, argAddr, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq, addr32, BitVec.ofNat_eq_ofNat] using args₃ 2 (by decide))
    write₃ ⟨show InRegions s₃.wr (addr32 (s₃.gpr .edi)) 16 by rw [h₃.1.wr, h₃.1.reg .edi (by decide)]; exact lanes₂,
      sp₃, spLo⟩
    (by rw [h₃.1.reg .edi (by decide)]; exact h₃.2))
  intro s₄ h₄
  obtain core := (CoreFrame.of_key h₃.1).trans h₄.1
  obtain outFrame : Frame [⟨addr32 (arg s 3), 128⟩, below (s.gpr .esp) 4] s₂.mem s₄.mem := by
    have h := core.mem
    rw [ptr₂] at h; exact h
  obtain sp₄ : s₄.gpr .esp = s.gpr .esp := (core.reg .esp (by decide)).trans sp₂
  obtain rd₄ := core.rd.trans rd₂
  obtain wr₄ := core.wr.trans wr₂
  obtain expanded : BytesPrefix s₄.mem (addr32 (arg s 3))
      (Spec.Rc2.expandBytes (Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat) (arg s 2).toNat) 128 := by
    have h := h₄.2
    rw [h₃.1.reg .edi (by decide), ptr₂, source₂] at h
    rw [expandBytes_eq]
    obtain length : (Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat).length = (arg s 1).toNat := by
      simp [Spec.Rc2.bytesAt]
    rw [length]; exact h
  rw [WP.block_append_iff]
  obtain frame₄ : Frame [⟨addr32 (arg s 4), 512⟩, ⟨addr32 (arg s 3), 128⟩, below (s.gpr .esp) 4] s.mem s₄.mem :=
    (scratchFrame.mono (by simp)).trans (outFrame.mono (by simp))
  obtain args₄ := args_frame frame₄ sp₄ spFit (by simpa using ⟨argsScratch, argsOut, argsStk⟩)
  obtain ⟨s₅, run₅, base₅, keep₅⟩ := loadArg_ok s₄ .eax 4 (argRead s₄ rd₄ wr₄ sp₄ 4 (by decide))
  refine WP.of_runBlock ⟨s₅, run₅, ?_⟩
  rw [args₄ 4 (by decide)] at base₅
  obtain rd₅ := keep₅.rd.trans rd₄
  obtain wr₅ := keep₅.wr.trans wr₄
  obtain scratchRead : ∀ i ∈ List.range 4,
      InRegions (s₅.rd ++ s₅.wr) (addr32 (s₅.gpr .eax) + BitVec.ofNat 64 (4 * i)) 4 := by
    intro i hi
    rw [rd₅, wr₅, base₅, hrd, hwr]
    obtain bound := List.mem_range.mp hi
    exact ⟨⟨addr32 (arg s 4), 512⟩, by simp, Offset.contains_base _ (by omega_using [bound]) (by omega_using [bound])⟩
  obtain stored : ∀ i ∈ List.range 4,
      s₅.mem.readW (addr32 (s₅.gpr .eax) + BitVec.ofNat 64 (4 * i)) 32 = s.gpr (savedReg i) := by
    intro i hi
    obtain bound := List.mem_range.mp hi
    rw [keep₅.mem, base₅, outFrame.readW (r := ⟨addr32 (arg s 4), 512⟩)
      (Offset.contains_base _ (by omega_using [bound]) (by omega_using [bound]))
      (by simpa using ⟨outScratch.symm, stkScratch.symm⟩) (by decide),
      keep₂.mem, h₁.2.2.2, scratch₀]
    rw [saveMem_read _ _ _ 4 (by decide) i bound]
    exact gpr₀ _ (by
      obtain sep : ∀ i ∈ List.range 4, savedReg i ≠ .eax := by decide
      exact sep i hi)
  rw [keyRestore_eq]
  apply WP.mono (restoreCode_ok s₅ .eax savedReg (List.range 4) s.gpr (by rw [base₅]; omega_using [scratchFit])
    (by decide) (by decide) scratchRead stored)
  intro s₆ h₆
  constructor
  · constructor
    · intro r hr
      by_cases he : r = .esp
      · subst r
        exact (h₆.2.reg .esp (by decide)).trans ((keep₅.reg .esp (by decide)).trans sp₄)
      · exact h₆.1 r (by
          obtain covered : ∀ r ∈ calleeSaved, r ≠ .esp → r ∈ (List.range 4).map savedReg := by decide
          exact covered r hr he)
    · rw [h₆.2.mem, keep₅.mem]
      exact frame₄.readW (Region.contains_self _ _) (by simpa [addr32] using ⟨retScratch, retOut, retStk⟩) (by decide)
  · change Spec.Rc2.scheduleAt s₆.mem (addr32 (arg s 3)) = _
    rw [h₆.2.mem, keep₅.mem]
    exact scheduleAt_expanded expanded


end VG.Proof.Rc2.X86

end

end

/-! # RC2 key expansion against the shared API contract -/

@[expose] public section

namespace VG.Proof.Rc2.X86

open VG VG.X86 VG.Impl.Rc2.X86

/-- Only `esp` and the arguments are public; the four bytes below `esp` take
the return address of a call of the look-up (the baseline's) or the frame in
which the function takes the table's address (`pshufb`'s). -/
def keyTaint : VG.X86.Taint.T :=
  { regs := .ofList [.esp], flags := false, lens := [128, 512], argLen := 24, room := 4 }

theorem keyTaint_wf {s : State} (h : (keyContractS 4).pre s) : VG.X86.Taint.Wf keyTaint s := by
  obtain ⟨⟨_, wr, _, _, osc, ao, asc, ro, rsc, _, ofit, sfit, spfit, _⟩, spLo, so, ssc⟩ := h
  refine Taint.Wf.entryRoom rfl ⟨fun _ => ⟨?_, ?_, ?_⟩, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ => ⟨spfit, ?_⟩,
    fun _ h => (List.not_mem_nil h).elim⟩ fun _ => ⟨spLo, ?_⟩
  · rw [wr]
    exact .cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)
  · simp only [wr, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil,
      and_true]
    exact ⟨osc, fun _ h => h.elim⟩
  · simp only [wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · have := (arg s 3).isLt
      simp only [addr32, BitVec.toNat_setWidth]; omega_using [ofit, this]
    · have := (arg s 4).isLt
      simp only [addr32, BitVec.toNat_setWidth]; omega_using [sfit, this]
  · simp only [keyTaint, wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact Taint.frame_disjoint (n := 20) (by omega_using [spfit]) ro ao
    · exact Taint.frame_disjoint (n := 20) (by omega_using [spfit]) rsc asc
  · show ∀ r ∈ s.wr, Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 4, 4⟩ r
    rw [← Taint.sub_setWidth spLo, wr]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact so
    · exact ssc

theorem keyTaint_agree {s₁ s₂ : State} (h₁ : (keyContractS 4).pre s₁) (h₂ : (keyContractS 4).pre s₂)
    (hp : keyContract.pub s₁ s₂) : VG.X86.Taint.Agree keyTaint s₁ s₂ := by
  obtain ⟨sp, args⟩ := hp
  have fit : ∀ s, (keyContractS 4).pre s → (s.gpr .esp).toNat + 24 ≤ 2 ^ 32 := by
    intro s hs; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_,
    keyTaint_wf h₁, keyTaint_wf h₂, VG.X86.Taint.slotsOk_empty,
    VG.X86.Taint.slotsAgree_empty, fun _ => sp, fun k h4 hk => ?_⟩
  · simp only [keyTaint, RegSet.mem_ofList, List.mem_singleton] at hr
    subst r; exact sp
  · rw [h₁.1.2.1, h₂.1.2.1, args 3 (by decide), args 4 (by decide)]
  · simp only [keyTaint] at hk
    rw [show Taint.depth keyTaint.stk = 0 from rfl, Nat.zero_add]
    rw [Taint.argByte_eq (fit _ h₁) h4 hk, Taint.argByte_eq (fit _ h₂) h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by decide)),
      Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by decide))]
    exact congrArg _ (args ((k - 4) / 4) (by omega_using [hk]))

theorem expandKey_constantTime : ConstantTime isa (keyContractS 4).pre keyContract.pub expandKey := by
  exact VG.Taint.constantTime (A := VG.X86.sseTaint) keyTaint (fun _ _ h₁ h₂ hp => keyTaint_agree h₁ h₂ hp)
    (by taint_decide)

/-! ## Key expansions that use the stack -/

/-- A key expansion for `init` to call, `name`, which uses `n` bytes of stack. -/
structure KeyFn (n : Nat) where
  name : String
  code : Prog isa
  correct : ∀ s, (keyContractS n).pre s → WP isa code s (fun s' => abiPreserved s s' ∧ keyContract.post s s')
  ct : ConstantTime isa (keyContractS n).pre keyContract.pub code
  nosp : NoSp code
  stack : stackUse code = n

end VG.Proof.Rc2.X86
