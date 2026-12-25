module

public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Impl.Sm4.X86_64.Fn
public import VerifiedGarbage.Impl.Sm4.X86_64.Prepared
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Sm4.Scratch
public import VerifiedGarbage.Proof.Sm4.X86_64.CbcVerified
public import VerifiedGarbage.Proof.Sm4.X86_64.CtrFinal
public import VerifiedGarbage.Proof.Sm4.X86_64.CtrVerified
public import VerifiedGarbage.Proof.Sm4.X86_64.Ecb
public import VerifiedGarbage.Proof.Sm4.X86_64.FbFinalVerified
public import VerifiedGarbage.Proof.Sm4.X86_64.KeyVerified
public import VerifiedGarbage.Proof.Sm4.X86_64.SharedLit
public import VerifiedGarbage.Spec.Sm4.Cbc
public import VerifiedGarbage.Spec.Sm4.Cfb
public import VerifiedGarbage.Spec.Sm4.CfbFinal
public import VerifiedGarbage.Spec.Sm4.Contract
public import VerifiedGarbage.Spec.Sm4.Ctr
public import VerifiedGarbage.Spec.Sm4.CtrFinal
public import VerifiedGarbage.Spec.Sm4.Ofb
public import VerifiedGarbage.Spec.Sm4.OfbFinal
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
import VerifiedGarbage.Proof.Framework.X86_64.Parked
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
import VerifiedGarbage.Proof.Framework.X86_64.FlagBranch
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Modes.CfbFinalScratch
import VerifiedGarbage.Proof.Sm4.CbcScratch
import VerifiedGarbage.Proof.Sm4.FbScratch
import VerifiedGarbage.Proof.Sm4.X86_64.FbFinalLit
import VerifiedGarbage.Proof.Sm4.X86_64.KeyCall
import VerifiedGarbage.Proof.Sm4.X86_64.LayersLit
import VerifiedGarbage.Proof.Sm4.X86_64.Lit
import VerifiedGarbage.Proof.Sm4.X86_64.ModesLit
import VerifiedGarbage.Proof.Sm4.X86_64.PreparedVerified
meta import VerifiedGarbage.Impl.StackScratch.X86_64
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.X86_64.Scrub
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Proof.Sm4.CbcScratch
meta import VerifiedGarbage.Proof.Sm4.FbScratch
meta import VerifiedGarbage.Proof.Sm4.Scratch
meta import VerifiedGarbage.Proof.Sm4.X86_64.CbcVerified
meta import VerifiedGarbage.Proof.Sm4.X86_64.CtrFinal
meta import VerifiedGarbage.Proof.Sm4.X86_64.CtrVerified
meta import VerifiedGarbage.Proof.Sm4.X86_64.Ecb
meta import VerifiedGarbage.Proof.Sm4.X86_64.FbFinalLit
meta import VerifiedGarbage.Proof.Sm4.X86_64.FbFinalVerified
meta import VerifiedGarbage.Proof.Sm4.X86_64.KeyVerified
meta import VerifiedGarbage.Proof.Sm4.X86_64.LayersLit
meta import VerifiedGarbage.Proof.Sm4.X86_64.Lit
meta import VerifiedGarbage.Proof.Sm4.X86_64.ModesLit
meta import VerifiedGarbage.Proof.Sm4.X86_64.SharedLit
meta import VerifiedGarbage.Spec.Sm4.Cbc
meta import VerifiedGarbage.Spec.Sm4.Cfb
meta import VerifiedGarbage.Spec.Sm4.CfbFinal
meta import VerifiedGarbage.Spec.Sm4.Contract
meta import VerifiedGarbage.Spec.Sm4.Ctr
meta import VerifiedGarbage.Spec.Sm4.CtrFinal
meta import VerifiedGarbage.Spec.Sm4.Ofb
meta import VerifiedGarbage.Spec.Sm4.OfbFinal
public meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll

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
    (hf : Frame [⟨wordAddr b savedSlot, 40⟩] m m') : m' = m := by
  funext x
  by_cases hx : (⟨wordAddr b savedSlot, 40⟩ : Region).Contains x 1
  · let o := (x - wordAddr b savedSlot).toNat
    have ho : o < 40 := by simp only [Region.Contains] at hx; omega_using [hx]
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
  have orig₄ : ∀ i < 5, s₄.gpr (sreg i) = sRef.gpr (sreg i) := fun i hi => by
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
  have noSaved : ∀ r, r ∉ sboxWrites → ∀ i < 5, r ≠ sreg i := by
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
  obtain ⟨t, s', he, hg, hp⟩ := ecbWith_wp cryptShared cryptShared_wp (by lit_decide) (by cases dir <;> lit_decide) hs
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

end

/-!
# SM4 on x86-64, without secret residue

Key expansion and the ECB, CBC, CFB128, OFB and CTR functions, each followed by
`Impl.Scrub.X86_64.scrubAll` (`X86_64.Scrub.verifiedScrubbedAll`), which clears every
caller-saved register and every granule of its stack, the working space
among them. Their postconditions read the
memory on return only within the buffers (`X86_64.Scrub.PostOut`), as the
frames that keep their working space on the stack already show
(`X86_64.Verified.stackScratch`'s `hpost`).

`vg_sm4_ctr_final` calls `vg_sm4_ctr`'s code as the internal
`vg_sm4_ctr_core` (`Impl.Sm4.X86_64.ctrFramed`), without a cleanup of its
own.
The key expansion and SM4-GCM share the internal `vg_sm4_expand_key_core`
(`Impl.Sm4.X86_64.Fn.keyCore`): the key expansion clears its whole stack
after the call.
-/

@[expose] public section

namespace VG.Proof.Sm4.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub

/-! ## Postconditions -/

theorem expandKeyOut : PostOut (Spec.Sm4.expandKeyContract X86_64.abi 3168) (Spec.Sm4.expandKeySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.expandKeyPostOut_local _)

theorem ecbEncryptOut : PostOut (Spec.Sm4.ecbContract X86_64.abi .encrypt 3144) (Spec.Sm4.ecbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ecbPostOut_local _ .encrypt)

theorem ecbDecryptOut : PostOut (Spec.Sm4.ecbContract X86_64.abi .decrypt 3144) (Spec.Sm4.ecbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ecbPostOut_local _ .decrypt)

theorem cbcEncryptOut : PostOut (Spec.Sm4.cbcEncryptChainedContract X86_64.abi 3224) (Spec.Sm4.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.cbcEncChainedPostOut_local _)

theorem cbcDecryptOut : PostOut (Spec.Sm4.cbcDecryptChainedContract X86_64.abi 3224) (Spec.Sm4.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.cbcDecChainedPostOut_local _)

theorem cfbEncryptOut : PostOut (Spec.Sm4.cfbEncryptContract X86_64.abi 3224) (Spec.Sm4.cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.cfbEncPostOut_local _)

theorem cfbEncryptFinalOut : PostOut (Spec.Sm4.cfbEncryptFinalContract X86_64.abi 3224) (Spec.Sm4.cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.encFinalPost_local _)

theorem cfbDecryptOut : PostOut (Spec.Sm4.cfbDecryptContract X86_64.abi 3224) (Spec.Sm4.cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.cfbDecPostOut_local _)

theorem cfbDecryptFinalOut : PostOut (Spec.Sm4.cfbDecryptFinalContract X86_64.abi 3224) (Spec.Sm4.cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.decFinalPost_local _)

theorem ofbOut : PostOut (Spec.Sm4.ofbContract X86_64.abi 3224) (Spec.Sm4.ofbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ofbPostOut_local _)

theorem ofbFinalOut : PostOut (Spec.Sm4.ofbFinalContract X86_64.abi 3224) (Spec.Sm4.ofbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.ofbFinalPost_local _)

theorem ctrOut : PostOut (Spec.Sm4.ctrContract X86_64.abi 3224) (Spec.Sm4.ctrSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ctrPostOut_local _)

theorem ctrFinalOut : PostOut (Spec.Sm4.ctrFinalContract X86_64.abi 3304) (Spec.Sm4.ctrFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ctrFinalPostOut_local _)

/-! ## The registrations -/

/-- `vg_sm4_expand_key`'s shared-core call. -/
abbrev expandKeyCode : Prog isa := Impl.Sm4.X86_64.Fn.keyCall

/-- `vg_sm4_ecb_encrypt`'s code. -/
abbrev ecbEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3128 .rcx (Impl.Sm4.X86_64.Shared.ecb .encrypt)

/-- `vg_sm4_ecb_decrypt`'s code. -/
abbrev ecbDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3128 .rcx (Impl.Sm4.X86_64.Shared.ecb .decrypt)

/-- `vg_sm4_cbc_encrypt_chained`'s code. -/
abbrev cbcEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cbcEncryptChained

/-- `vg_sm4_cbc_decrypt_chained`'s code. -/
abbrev cbcDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cbcDecryptChained

/-- `vg_sm4_cfb128_encrypt`'s code. -/
abbrev cfbEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbEncrypt

/-- `vg_sm4_cfb128_encrypt_final`'s code. -/
abbrev cfbEncryptFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbEncryptFinal

/-- `vg_sm4_cfb128_decrypt`'s code. -/
abbrev cfbDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbDecrypt

/-- `vg_sm4_cfb128_decrypt_final`'s code. -/
abbrev cfbDecryptFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbDecryptFinal

/-- `vg_sm4_ofb`'s code. -/
abbrev ofbCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ofb

/-- `vg_sm4_ofb_final`'s code. -/
abbrev ofbFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ofbFinal

/-- `vg_sm4_ctr`'s code. -/
abbrev ctrCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ctr

/-! ## The functions as emitted -/

/-- The key expansion calls SM4-GCM's core and clears all of its stack. -/
theorem expandKey_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.expandKey.body (Spec.Sm4.expandKeyApi.contract X86_64.abi 3168) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.expandKeyApi)
    { code := expandKeyCode
      stack := 3168
      verified := keyCall_verified
      spSafe := keyCall_spSafe }
    .sse expandKeyOut

/-- `expandKey_scrubbed.body` in a frame with a record. -/
theorem expandKey_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.expandKey (Spec.Sm4.expandKeyApi.contract X86_64.abi 3184) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := expandKeyCode) (n := 3168) expandKey_scrubbed.body expandKeyOut
    keyCall_spSafe (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem expandKey_spSafe : Impl.Sm4.X86_64.Fn.expandKey.all (fun i => !isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe keyCall_spSafe)

theorem ecbEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3128 .rcx (Impl.Sm4.X86_64.Shared.ecb .encrypt)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.ecbEncryptApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.ecbEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem ecbEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ecbEncrypt.body (Spec.Sm4.ecbEncryptApi.contract X86_64.abi 3144) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.ecbEncryptApi)
    { code := ecbEncryptCode
      stack := 3144
      verified := Proof.Sm4.X86_64.ecbShared_framed .encrypt
      spSafe := ecbEncrypt_codeSp }
    .sse ecbEncryptOut

/-- `ecbEncrypt_scrubbed.body` in a frame with a record. -/
theorem ecbEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ecbEncrypt (Spec.Sm4.ecbEncryptApi.contract X86_64.abi 3160) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ecbEncryptCode) (n := 3144) ecbEncrypt_scrubbed.body ecbEncryptOut
    ecbEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ecbEncrypt_spSafe : Impl.Sm4.X86_64.Fn.ecbEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ecbEncrypt_codeSp)

theorem ecbDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3128 .rcx (Impl.Sm4.X86_64.Shared.ecb .decrypt)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.ecbDecryptApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.ecbDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem ecbDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ecbDecrypt.body (Spec.Sm4.ecbDecryptApi.contract X86_64.abi 3144) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.ecbDecryptApi)
    { code := ecbDecryptCode
      stack := 3144
      verified := Proof.Sm4.X86_64.ecbShared_framed .decrypt
      spSafe := ecbDecrypt_codeSp }
    .sse ecbDecryptOut

/-- `ecbDecrypt_scrubbed.body` in a frame with a record. -/
theorem ecbDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ecbDecrypt (Spec.Sm4.ecbDecryptApi.contract X86_64.abi 3160) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ecbDecryptCode) (n := 3144) ecbDecrypt_scrubbed.body ecbDecryptOut
    ecbDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ecbDecrypt_spSafe : Impl.Sm4.X86_64.Fn.ecbDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ecbDecrypt_codeSp)

theorem cbcEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cbcEncryptChained).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.cbcEncryptChainedApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.cbcEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cbcEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cbcEncrypt.body (Spec.Sm4.cbcEncryptChainedApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.cbcEncryptChainedApi)
    { code := cbcEncryptCode
      stack := 3224
      verified := Proof.Sm4.X86_64.cbcEncryptChained_framed
      spSafe := cbcEncrypt_codeSp }
    .sse cbcEncryptOut

/-- `cbcEncrypt_scrubbed.body` in a frame with a record. -/
theorem cbcEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cbcEncrypt (Spec.Sm4.cbcEncryptChainedApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cbcEncryptCode) (n := 3224) cbcEncrypt_scrubbed.body cbcEncryptOut
    cbcEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cbcEncrypt_spSafe : Impl.Sm4.X86_64.Fn.cbcEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cbcEncrypt_codeSp)

theorem cbcDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cbcDecryptChained).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.cbcDecryptChainedApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.cbcDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cbcDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cbcDecrypt.body (Spec.Sm4.cbcDecryptChainedApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.cbcDecryptChainedApi)
    { code := cbcDecryptCode
      stack := 3224
      verified := Proof.Sm4.X86_64.cbcDecryptChained_framed
      spSafe := cbcDecrypt_codeSp }
    .sse cbcDecryptOut

/-- `cbcDecrypt_scrubbed.body` in a frame with a record. -/
theorem cbcDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cbcDecrypt (Spec.Sm4.cbcDecryptChainedApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cbcDecryptCode) (n := 3224) cbcDecrypt_scrubbed.body cbcDecryptOut
    cbcDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cbcDecrypt_spSafe : Impl.Sm4.X86_64.Fn.cbcDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cbcDecrypt_codeSp)

theorem cfbEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbEncrypt).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.cfbEncryptApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.cfbEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cfbEncrypt.body (Spec.Sm4.cfbEncryptApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.cfbEncryptApi)
    { code := cfbEncryptCode
      stack := 3224
      verified := Proof.Sm4.X86_64.cfbEncrypt_framed
      spSafe := cfbEncrypt_codeSp }
    .sse cfbEncryptOut

/-- `cfbEncrypt_scrubbed.body` in a frame with a record. -/
theorem cfbEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cfbEncrypt (Spec.Sm4.cfbEncryptApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbEncryptCode) (n := 3224) cfbEncrypt_scrubbed.body cfbEncryptOut
    cfbEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbEncrypt_spSafe : Impl.Sm4.X86_64.Fn.cfbEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbEncrypt_codeSp)

theorem cfbEncryptFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbEncryptFinal).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.cfbEncryptFinalApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.cfbEncryptFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbEncryptFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cfbEncryptFinal.body (Spec.Sm4.cfbEncryptFinalApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.cfbEncryptFinalApi)
    { code := cfbEncryptFinalCode
      stack := 3224
      verified := Proof.Sm4.X86_64.cfbEncryptFinal_framed
      spSafe := cfbEncryptFinal_codeSp }
    .sse cfbEncryptFinalOut

/-- `cfbEncryptFinal_scrubbed.body` in a frame with a record. -/
theorem cfbEncryptFinal_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cfbEncryptFinal (Spec.Sm4.cfbEncryptFinalApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbEncryptFinalCode) (n := 3224) cfbEncryptFinal_scrubbed.body cfbEncryptFinalOut
    cfbEncryptFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbEncryptFinal_spSafe : Impl.Sm4.X86_64.Fn.cfbEncryptFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbEncryptFinal_codeSp)

theorem cfbDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbDecrypt).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.cfbDecryptApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.cfbDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cfbDecrypt.body (Spec.Sm4.cfbDecryptApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.cfbDecryptApi)
    { code := cfbDecryptCode
      stack := 3224
      verified := Proof.Sm4.X86_64.cfbDecrypt_framed
      spSafe := cfbDecrypt_codeSp }
    .sse cfbDecryptOut

/-- `cfbDecrypt_scrubbed.body` in a frame with a record. -/
theorem cfbDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cfbDecrypt (Spec.Sm4.cfbDecryptApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbDecryptCode) (n := 3224) cfbDecrypt_scrubbed.body cfbDecryptOut
    cfbDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbDecrypt_spSafe : Impl.Sm4.X86_64.Fn.cfbDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbDecrypt_codeSp)

theorem cfbDecryptFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbDecryptFinal).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.cfbDecryptFinalApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.cfbDecryptFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbDecryptFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cfbDecryptFinal.body (Spec.Sm4.cfbDecryptFinalApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.cfbDecryptFinalApi)
    { code := cfbDecryptFinalCode
      stack := 3224
      verified := Proof.Sm4.X86_64.cfbDecryptFinal_framed
      spSafe := cfbDecryptFinal_codeSp }
    .sse cfbDecryptFinalOut

/-- `cfbDecryptFinal_scrubbed.body` in a frame with a record. -/
theorem cfbDecryptFinal_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.cfbDecryptFinal (Spec.Sm4.cfbDecryptFinalApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbDecryptFinalCode) (n := 3224) cfbDecryptFinal_scrubbed.body cfbDecryptFinalOut
    cfbDecryptFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbDecryptFinal_spSafe : Impl.Sm4.X86_64.Fn.cfbDecryptFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbDecryptFinal_codeSp)

theorem ofb_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ofb).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.ofbApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.ofb`) meets its contract in
constant time and returns without secret residue. -/
theorem ofb_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ofb.body (Spec.Sm4.ofbApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.ofbApi)
    { code := ofbCode
      stack := 3224
      verified := Proof.Sm4.X86_64.ofb_framed
      spSafe := ofb_codeSp }
    .sse ofbOut

/-- `ofb_scrubbed.body` in a frame with a record. -/
theorem ofb_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ofb (Spec.Sm4.ofbApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ofbCode) (n := 3224) ofb_scrubbed.body ofbOut
    ofb_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ofb_spSafe : Impl.Sm4.X86_64.Fn.ofb.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ofb_codeSp)

theorem ofbFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ofbFinal).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.ofbFinalApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.ofbFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem ofbFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ofbFinal.body (Spec.Sm4.ofbFinalApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.ofbFinalApi)
    { code := ofbFinalCode
      stack := 3224
      verified := Proof.Sm4.X86_64.ofbFinal_framed
      spSafe := ofbFinal_codeSp }
    .sse ofbFinalOut

/-- `ofbFinal_scrubbed.body` in a frame with a record. -/
theorem ofbFinal_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ofbFinal (Spec.Sm4.ofbFinalApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ofbFinalCode) (n := 3224) ofbFinal_scrubbed.body ofbFinalOut
    ofbFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ofbFinal_spSafe : Impl.Sm4.X86_64.Fn.ofbFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ofbFinal_codeSp)

theorem ctr_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ctr).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.ctrApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.ctr`) meets its contract in
constant time and returns without secret residue. -/
theorem ctr_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ctr.body (Spec.Sm4.ctrApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.ctrApi)
    { code := ctrCode
      stack := 3224
      verified := Proof.Sm4.X86_64.ctr_framed
      spSafe := ctr_codeSp }
    .sse ctrOut

/-- `ctr_scrubbed.body` in a frame with a record. -/
theorem ctr_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ctr (Spec.Sm4.ctrApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ctrCode) (n := 3224) ctr_scrubbed.body ctrOut
    ctr_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ctr_spSafe : Impl.Sm4.X86_64.Fn.ctr.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ctr_codeSp)

theorem ctrFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 72 .r8 Impl.Sm4.X86_64.ctrFinal).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Sm4.ctrFinalApi`'s function as emitted (`Impl.Sm4.X86_64.Fn.ctrFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem ctrFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ctrFinal.body (Spec.Sm4.ctrFinalApi.contract X86_64.abi 3304) 0 :=
  verifiedScrubbedAll (api := Spec.Sm4.ctrFinalApi)
    { code := Impl.StackScratch.X86_64.withStackScratch 72 .r8 Impl.Sm4.X86_64.ctrFinal
      stack := 3304
      verified := Proof.Sm4.X86_64.ctrFinal_framed
      spSafe := ctrFinal_codeSp }
    .sse ctrFinalOut

/-- `ctrFinal_scrubbed.body` in a frame with a record. -/
theorem ctrFinal_scrubbed :
    VerifiedScrubbed target Impl.Sm4.X86_64.Fn.ctrFinal (Spec.Sm4.ctrFinalApi.contract X86_64.abi 3320) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := (Impl.StackScratch.X86_64.withStackScratch 72 .r8 Impl.Sm4.X86_64.ctrFinal)) (n := 3304) ctrFinal_scrubbed.body ctrFinalOut
    ctrFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ctrFinal_spSafe : Impl.Sm4.X86_64.Fn.ctrFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ctrFinal_codeSp)
end VG.Proof.Sm4.X86_64.Scrub
