module

public import VerifiedGarbage.Proof.Sm4.X86_64.SharedLit
meta import VerifiedGarbage.Proof.Sm4.X86_64.SharedLit
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
public import VerifiedGarbage.Impl.Sm4.X86_64.Prepared
public import VerifiedGarbage.Proof.Sm4.X86_64.Ecb
import VerifiedGarbage.Proof.Sm4.X86_64.PreparedVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.FlagBranch
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Sm4.Scratch
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Sm4.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Sm4.X86_64.LayersLit
meta import VerifiedGarbage.Proof.Sm4.X86_64.Ecb
meta import VerifiedGarbage.Proof.Sm4.Scratch
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Impl.StackScratch.X86_64
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Sm4.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.Sm4.X86_64.LayersLit

/-!
# SM4 ECB on x86-64 meets its contracts

`ecb_verified`: `ecb dir` is correct (`ecb_wp`) and constant time, by the
taint analysis: the pointers, `n` and the stack pointer are public, and so
is everything the code computes from them. `ecb_framed` runs it with its
working space on the stack, zeroed on return: 3144 bytes, the 390 words of
the scratch buffer and 24 more, below the 16 bytes its calls of the S-box
use. `ecbShared_framed`, ECB through `vg_sm4_crypt_prepared`, has a frame of
3128 bytes, below the 16 bytes that call and its own calls use.
-/

@[expose] public section

namespace VG.Proof.Sm4.X86_64

open VG VG.X86_64 VG.X86_64.Straight VG.Impl.Sm4.X86_64
open VG.Impl.Aes.X86_64 (sb)
open VG.Proof.Sm4 (specDir ecbX86_64)

/-- Resaving the values already in the save slots leaves memory unchanged. -/
private theorem saved_frame_eq {sRef : State} {b : Addr} {m m' : Mem}
    (h : Saved sRef b m) (h' : Saved sRef b m')
    (hf : Frame [⟨wordAddr b savedSlot, 48⟩] m m') : m' = m := by
  funext x
  by_cases hx : (⟨wordAddr b savedSlot, 48⟩ : Region).Contains x 1
  · let o := (x - wordAddr b savedSlot).toNat
    have ho : o < 48 := by simp only [Region.Contains] at hx; omega_using [hx]
    have hx' : x = wordAddr b savedSlot + BitVec.ofNat 64 o := by
      rw [show BitVec.ofNat 64 o = x - wordAddr b savedSlot from (BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)]
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have ha : wordAddr b savedSlot + BitVec.ofNat 64 o =
        wordAddr b (savedSlot + o / 8) + BitVec.ofNat 64 (o % 8) := by
      simp only [wordAddr, VG.Offset.add_add]
      congr 2; omega_arith
    rw [hx', ha, byte_of_readW m' _ (by omega_arith), byte_of_readW m _ (by omega_arith),
      h _ (by omega_using [ho]), h' _ (by omega_using [ho])]
  · exact hf x (by simpa only [List.mem_singleton, forall_eq] using hx)

private theorem blockAt_frame' {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 16⟩ r) : Spec.Sm4.blockAt m' p = Spec.Sm4.blockAt m p := by
  simp only [Spec.Sm4.blockAt]
  congr 1
  funext j
  exact hf.bytes (R := ⟨p, 16⟩) hd (by show 16 ≤ 2 ^ 64; omega_using []) j.isLt

/-- The shared transform, with the save slots carried by ECB: the call of
`vg_sm4_crypt_prepared` stores its return address in the eight bytes below
`rsp`, and the rounds' calls theirs in the eight below those. -/
private theorem cryptShared_wp : CryptCorrect cryptShared := by
  intro s sRef E hs hp hst hm hrdi
  let b := s.gpr sb
  have hw := hp.scr
  obtain ⟨s₁, e₁, v₁, o₁, m₁, rd₁, wr₁⟩ := restore_loads hw rfl hs
  obtain ⟨s₂, e₂, v₂, o₂, m₂, rd₂, wr₂⟩ := movR_ok s₁ .rdi sb
  obtain ⟨s₃, e₃, v₃, o₃, m₃, rd₃, wr₃⟩ := movImm_ok s₂ .rsi (BitVec.ofNat 64 slots)
  have mem₃ : s₃.mem = s.mem := by rw [m₃, m₂, m₁]
  have rsp₃ : s₃.gpr .rsp = s.gpr .rsp := by
    rw [o₃ _ (by decide), o₂ _ (by decide), o₁ .rsp (fun i _ => by unfold sreg; split <;> decide)]
  -- The call's entry: its return address in the eight bytes below `rsp`.
  let c₃ := s₃.callEntry
  have hce : Frame [below (s.gpr .rsp) 16] s.mem c₃.mem := by
    show Frame _ s.mem s₃.callEntry.mem
    rw [State.callEntry_mem, rsp₃, mem₃]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide))
  have hceR : ∀ {d n : Nat}, d + n ≤ 8 * slots →
      ∀ r ∈ [below (s.gpr .rsp) 16], Region.Disjoint ⟨b + BitVec.ofNat 64 d, n⟩ r := fun h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (hst.sub_right (VG.Offset.sub_base _ h)).symm
  have hsC : Saved sRef b c₃.mem := fun i hi => by
    rw [← hs i hi]
    exact hce.readW (Region.contains_self _ _) (hceR (by rw [savedSlot_eq, slots_eq]; omega_using [hi])) (by decide)
  have hrsp_sreg : ∀ i, sreg i ≠ .rsp := fun i => by unfold sreg; split <;> decide
  unfold cryptShared cryptCall cryptPrepared
  refine WP.seq (WP.of_runBlock ⟨s₁, e₁, ?_⟩)
  refine WP.seq (WP.seq (WP.of_runBlock ⟨s₃, by
    rw [show ([VG.Impl.Aes.X86_64.movR .rdi sb, .movImm64 .rsi (BitVec.ofNat 64 slots)] : List Instr) =
      [VG.Impl.Aes.X86_64.movR .rdi sb] ++ [.movImm64 .rsi (BitVec.ofNat 64 slots)] from rfl,
      runBlock_app, e₂, Option.bind_some, e₃], ?_⟩))
  refine WP.callBody ?_
  obtain ⟨s₄, e₄, v₄, o₄, m₄, rd₄, wr₄⟩ := movR_ok c₃ sb .rdi
  have b₄ : s₄.gpr sb = b := by
    rw [v₄, State.callEntry_gpr _ (by decide), o₃ _ (by decide), v₂, o₁ sb (fun i _ => (sreg_ne i).1.symm)]
  obtain ⟨s₅, e₅, sv₅, g₅, rd₅, wr₅, f₅⟩ := save_saved (b := b)
    (by rw [wr₄, State.callEntry_wr, wr₃, wr₂, wr₁]; exact hw) b₄
  have orig₄ : ∀ i < 6, s₄.gpr (sreg i) = sRef.gpr (sreg i) := fun i hi => by
    rw [o₄ _ (sreg_ne i).1, State.callEntry_gpr _ (hrsp_sreg i), o₃ _ (by unfold sreg; split <;> decide),
      o₂ _ (by unfold sreg; split <;> decide), v₁ i hi]
  have mem₄ : s₄.mem = c₃.mem := m₄
  have mem₅ : s₅.mem = c₃.mem := by
    apply saved_frame_eq hsC
    · intro i hi; rw [← orig₄ i hi]; exact sv₅ i hi
    · rw [← mem₄]; exact f₅
  obtain ⟨s₆, e₆, v₆, o₆, m₆, rd₆, wr₆⟩ := slotAddr_ok s₅ .rdi tableEnd (by decide)
  have b₆ : s₆.gpr sb = b := by rw [o₆ _ (by decide), g₅, b₄]
  have mem₆ : s₆.mem = c₃.mem := m₆.trans mem₅
  have rsp₆ : s₆.gpr .rsp = s.gpr .rsp - 8 := by
    rw [o₆ _ (by decide), g₅, o₄ _ (by decide), State.callEntry_rsp, rsp₃]
  have pre₆ : KeyCtx s₆ E :=
    { scr := by rw [b₆, wr₆, wr₅, wr₄, State.callEntry_wr, wr₃, wr₂, wr₁]; exact hw
      fit := by rw [b₆]; exact hp.fit
      keys := fun i hi => by
        rw [mem₆, b₆]
        refine (hp.keys i hi).congr fun j hj => ?_
        simp only [entryW]
        exact hce.readW (Region.contains_self _ _)
          (hceR (by rw [tableSlot_eq, slots_eq]; omega_using [hi, hj])) (by decide) }
  have mask₆ : MasksOk s₆ := by
    intro kv hkv; show s₆.mem.readW (wordAddr (s₆.gpr sb) kv.1) 64 = kv.2
    rw [mem₆, b₆, ← hm kv hkv]
    have := mask_lt hkv
    exact hce.readW (Region.contains_self _ _) (hceR (by rw [slots_eq]; omega_using [this])) (by decide)
  have stk₆ : Stk s₆ := by
    unfold Stk; rw [rsp₆, b₆]; exact hst.sub_left (below_callee _ 8)
  refine WP.seq (WP.of_runBlock ⟨s₆, by
    rw [runBlock_app, runBlock_app, e₄, Option.bind_some, e₅, Option.bind_some, e₆], ?_⟩)
  refine WP.seq (WP.mono (crypt16_wp pre₆ stk₆ mask₆ (by rw [v₆, b₆, g₅, b₄])) fun s₇ ⟨c₇, out₇⟩ => ?_)
  have b₇ : s₇.gpr sb = b := c₇.base.trans b₆
  have f₇ : Frame [⟨b, 8 * tableSlot⟩, below (s.gpr .rsp - 8) 8] c₃.mem s₇.mem := by
    have := c₇.frame; rw [b₆, rsp₆, mem₆] at this; exact this
  have sv₇ : Saved sRef b s₇.mem := fun i hi => by
    rw [← hsC i hi]
    refine f₇.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact VG.Offset.disjoint_base b (d := 8 * (savedSlot + i))
        (by rw [tableSlot_eq, savedSlot_eq]; omega_arith) (by rw [savedSlot_eq]; omega_arith)
    · exact ((hst.sub_left (below_callee _ 8)).sub_right
        (VG.Offset.sub_base b (by rw [savedSlot_eq, slots_eq]; omega_using [hi]))).symm
  obtain ⟨s₈, e₈, -, o₈, m₈, rd₈, wr₈⟩ := restore_loads (b := b)
    (by rw [c₇.wr, wr₆, wr₅, wr₄, State.callEntry_wr, wr₃, wr₂, wr₁]; exact hw) b₇ sv₇
  have noSaved : ∀ r, r ∉ sboxWrites → ∀ i < 6, r ≠ sreg i := by
    intro r hr i _ he; subst r
    exact hr (by unfold sreg; split <;> decide)
  have rsp₈ : s₈.gpr .rsp = s.gpr .rsp - 8 := by
    rw [o₈ _ (fun i _ => (hrsp_sreg i).symm), c₇.esp, rsp₆]
  have b₈ : s₈.gpr sb = b := (o₈ _ (fun i _ => (sreg_ne i).1.symm)).trans b₇
  refine WP.of_runBlock ⟨s₈, e₈, rsp₈.trans (by rw [rsp₃]), ?_, ?_⟩
  · -- The return address is untouched.
    rw [m₈, rsp₃]
    refine (f₇.readW (r := ⟨s.gpr .rsp - 8, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)).trans ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hst.sub_left (below_sub (sp := s.gpr .rsp) (a := 8) (b := 16) (by decide) (by decide))).sub_right
          (Region.sub_prefix (by rw [tableSlot_eq, slots_eq]; omega_using []))
      · exact VG.Offset.base_disjoint_below _ (by decide)
    · show s₃.callEntry.mem.readW _ 64 = _
      rw [State.callEntry_mem, rsp₃, Mem.readW_writeW_self64]
  let u := s₈.setReg .rsp (s₃.gpr .rsp)
  obtain ⟨s₉, e₉, v₉, o₉, m₉, rd₉, wr₉⟩ := slotAddr_ok u .rdi tableEnd (by decide)
  have bu : u.gpr sb = b := by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), b₈]
  have b₉ : s₉.gpr sb = b := (o₉ _ (by decide)).trans bu
  have mem₉ : s₉.mem = s₇.mem := by rw [m₉, RegUpd.mem_setReg, m₈]
  refine WP.of_runBlock ⟨s₉, e₉, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · rw [rd₉, RegUpd.rd_setReg, rd₈, c₇.rd, rd₆, rd₅, rd₄, State.callEntry_rd, rd₃, rd₂, rd₁]
  · rw [wr₉, RegUpd.wr_setReg, wr₈, c₇.wr, wr₆, wr₅, wr₄, State.callEntry_wr, wr₃, wr₂, wr₁]
  · intro r hnot hkp
    by_cases hdi : r = .rdi
    · subst r; rw [v₉, bu]; exact hrdi.symm
    · by_cases hsb : r = sb
      · subst r; exact b₉
      · by_cases hsp : r = .rsp
        · subst r; rw [o₉ _ (by decide), RegUpd.gpr_setReg_self, rsp₃]
        · rw [o₉ _ hdi, RegUpd.gpr_setReg_of_ne _ _ hsp, o₈ _ (noSaved r hnot), c₇.keep r hnot hkp, o₆ _ hdi, g₅,
            o₄ _ hsb, State.callEntry_gpr _ hsp, o₃ _ hkp, o₂ _ hdi, o₁ _ (noSaved r hnot)]
  · rw [mem₉]
    refine (hce.mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_of_mem _ List.mem_cons_self).trans
      (f₇.sub fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, below_callee _ 8⟩
  · intro kv hkv
    show s₉.mem.readW (wordAddr (s₉.gpr sb) kv.1) 64 = kv.2
    rw [mem₉, b₉, ← b₇]; exact c₇.masks kv hkv
  · intro j hj
    have := out₇ j hj
    simp only [tailBlock] at this ⊢
    rw [mem₉, b₉, ← b₇, this, mem₆, b₆,
      blockAt_frame' hce (hceR (d := 8 * tailSlot + 16 * j) (n := 16) (by rw [tailSlot_eq, slots_eq]; omega_using [hj]))]

/-- The initial taint: the registers of the arguments and the stack pointer are
public. It knows nothing of the writable regions: the code never reads a public
value back from them, and tracking them would cost the kernel at every store. -/
def ecbTaint : X86_64.Taint.T := Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]

theorem ecbTaint_agree (dir : Dir) (s t : State) (_ : (ecbX86_64 dir).pre s) (_ : (ecbX86_64 dir).pre t)
    (hp : (ecbX86_64 dir).pub s t) : X86_64.Taint.Agree ecbTaint s t := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [p1, p2, p3, p4, p5]

theorem ecb_ct (dir : Dir) : ConstantTime isa (ecbX86_64 dir).pre (ecbX86_64 dir).pub (ecb dir) := by
  cases dir
  · exact VG.Taint.constantTime (A := taint) ecbTaint (ecbTaint_agree .encrypt) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) ecbTaint (ecbTaint_agree .decrypt) (by taint_decide)

theorem ecb_correct (dir : Dir) (s : State) (hs : (ecbX86_64 dir).pre s) :
    ∃ t s', Exec isa (ecb dir) s t s' ∧ abiPreserved s s' ∧ (ecbX86_64 dir).post s s' := by
  obtain ⟨t, s', he, hg, hpost⟩ := ecb_wp dir hs
  refine ⟨t, s', he, abiPreserved_of_exec (c := ecb dir) ?_ he hg, hpost⟩
  cases dir <;> lit_decide

/-- A state satisfying the precondition (one block). -/
def ecbSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x3000 | .rdx => 1 | .rcx => 0x4000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x3000, 16⟩, ⟨0x4000, 8 * 390⟩]

theorem ecb_verified (dir : Dir) :
    Verified X86_64.target (ecb dir) (Proof.Sm4.ecbScratchContract X86_64.abi (specDir dir) slots 16) :=
  Verified.of_correct (ecb_correct dir) (ecb_ct dir) (by
    cases dir <;>
    sig_implies [Proof.Sm4.ecbScratchContract, Proof.Sm4.ecbScratchSig, Spec.Sm4.ecbPost, ecbX86_64, specDir,
      X86_64.abi, X86_64.argRegs, slots, savedSlot, tableEnd, tableSlot] [ecbSat] using ecbSat)

/-- ECB in the direction `dir`, with its working space on the stack. -/
theorem ecb_framed (dir : Dir) :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 3144 .rcx (ecb dir))
      (Spec.Sm4.ecbContract X86_64.abi (specDir dir) 3160) :=
  X86_64.Verified.stackScratch (sig := Spec.Sm4.ecbSig) (nm := "scratch") (e := .u64)
    (n := 390) (post := Spec.Sm4.ecbPost (specDir dir) X86_64.abi.ptrBits) (wa := true) (stack := 16)
    (bytes := 3144) (ecb_verified dir) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by cases dir <;> lit_decide)) (by cases dir <;> lit_decide)
    (Proof.Sm4.ecbPostOut_local _ _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

private theorem ecbShared_correct (dir : Dir) (s : State) (hs : (ecbX86_64 dir).pre s) :
    ∃ t s', Exec isa (ecbShared dir) s t s' ∧ abiPreserved s s' ∧ (ecbX86_64 dir).post s s' := by
  obtain ⟨t, s', he, hg, hp⟩ := ecbWith_wp cryptShared cryptShared_wp dir hs
  exact ⟨t, s', he, abiPreserved_of_exec (by cases dir <;> lit_decide) he hg, hp⟩

private theorem ecbShared_ct (dir : Dir) :
    ConstantTime isa (ecbX86_64 dir).pre (ecbX86_64 dir).pub (ecbShared dir) := by
  cases dir
  · exact VG.Taint.constantTime (A := taint) ecbTaint (ecbTaint_agree .encrypt) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) ecbTaint (ecbTaint_agree .decrypt) (by taint_decide)

private theorem ecbShared_implies (dir : Dir) :
    (ecbX86_64 dir).Implies (Proof.Sm4.ecbScratchContract X86_64.abi (specDir dir) slots 16) := by
  cases dir <;>
    sig_implies [Proof.Sm4.ecbScratchContract, Proof.Sm4.ecbScratchSig, Spec.Sm4.ecbPost, ecbX86_64, specDir,
      X86_64.abi, X86_64.argRegs, slots, savedSlot, tableEnd, tableSlot] [ecbSat] using ecbSat

/-- ECB through the shared transform. -/
theorem ecbShared_verified (dir : Dir) :
    Verified X86_64.target (ecbShared dir) (Proof.Sm4.ecbScratchContract X86_64.abi (specDir dir) slots 16) :=
  Verified.of_correct (ecbShared_correct dir) (ecbShared_ct dir) (ecbShared_implies dir)

/-- The smaller frame leaves room for the return address within the existing
3144-byte public stack contract. -/
theorem ecbShared_framed (dir : Dir) :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 3128 .rcx (Shared.ecb dir))
      (Spec.Sm4.ecbContract X86_64.abi (specDir dir) 3144) := by
  apply X86_64.Verified.stack_mono (n := 3144) (by decide)
  · exact X86_64.Verified.stackScratchRecut (sig := Spec.Sm4.ecbSig) (nm := "scratch") (e := .u64)
      (n := 390) (post := Spec.Sm4.ecbPost (specDir dir) X86_64.abi.ptrBits) (wa := true) (stack := 16)
      (bytes := 3128) (old := ecbShared dir) (d := 1)
      (by cases dir <;> lit_decide) (by cases dir <;> lit_decide) (Shared.ecb_inlineAll dir) (ecbShared_verified dir)
      (by decide) (by decide) (by decide) (by decide)
      (Code.all_of_spTest (by cases dir <;> lit_decide)) (by cases dir <;> lit_decide)
      (Proof.Sm4.ecbPostOut_local _ _)
      (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))
  · exact X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial)

end VG.Proof.Sm4.X86_64
