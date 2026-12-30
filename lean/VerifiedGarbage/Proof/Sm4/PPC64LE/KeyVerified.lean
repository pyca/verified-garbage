module

public import VerifiedGarbage.Proof.Sm4.Scratch
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchWipe
import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Sm4.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Sm4.Scratch
meta import VerifiedGarbage.Impl.StackScratch.PPC64LE
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Sm4.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.Impl.Sm4.PPC64LE.ExpandKey
public import VerifiedGarbage.Proof.Sm4.PPC64LE.Ecb
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Sm4.Common
import VerifiedGarbage.Proof.Sm4.Layout
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaintMono
public import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Sm4.PPC64LE.Blocks
meta import VerifiedGarbage.Impl.Sm4.PPC64LE.ExpandKey
meta import VerifiedGarbage.Proof.Sm4.PPC64LE.Ecb
meta import VerifiedGarbage.Proof.Framework.Bswap
meta import VerifiedGarbage.Proof.Sm4.Common
meta import VerifiedGarbage.Proof.Sm4.Layout
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Call
meta import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaintMono
meta import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Sm4.PPC64LE.Blocks

/-!
# SM4's key schedule on PPC64LE

`expandKey_wp`: the state's words start as `MK ⊕ FK` (`keyHead_run`), in
every block of group 0, and after `m` times four rounds with `L'` are
`quads .key` (`KInv`), whose words are the next four round keys.
-/

@[expose] public section

namespace VG.Proof.Sm4

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE

/-- The key schedule on PPC64LE with its working space at `r5`. -/
def expandKeyPPC64LE : Contract PPC64LE.isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, 16⟩
    let sched : Region := ⟨s.gpr .r4, 128⟩
    let scratch : Region := ⟨s.gpr .r5, 8 * slots⟩
    s.rd = [key] ∧ s.wr = [sched, scratch] ∧ key.Disjoint sched ∧ key.Disjoint scratch ∧
      sched.Disjoint scratch ∧
      (s.gpr .r3).toNat + 16 ≤ 2 ^ 64 ∧ (s.gpr .r4).toNat + 128 ≤ 2 ^ 64 ∧
      (s.gpr .r5).toNat + 8 * slots ≤ 2 ^ 64
  post s s' :=
    Spec.Sm4.scheduleAt s'.mem (s.gpr .r4) = Spec.Sm4.expandKey (Spec.Sm4.blockAt s.mem (s.gpr .r3))
  pub s₁ s₂ :=
    s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧ s₁.sp = s₂.sp

end VG.Proof.Sm4

namespace VG.Proof.Sm4.PPC64LE

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd VG.Impl.Sm4.PPC64LE
open VG.Proof.Sm4 (expandKeyPPC64LE keyInit rkOf quads)

/-- Vector `k` of `keyWords`. -/
abbrev kval (k : Nat) : BitVec 128 := keyWords.getD (2 * k) 0 ++ keyWords.getD (2 * k + 1) 0

theorem kval_word : ∀ k < 9, ∀ i < 4, vword (kval k) i = keyConst (4 * k + i) := by decide

theorem keyConst_ck {m i : Nat} : keyConst (4 * (m + 1) + i) = Spec.Sm4.ck (4 * m + i) := by
  rw [keyConst, ite_eq_right (by omega), show 4 * (m + 1) + i - 4 = 4 * m + i by omega]

/-- The registers the key schedule writes. -/
def keyGs : List Reg := [.r0, .r4, .r9, .r10, .r11, .r12]
def keyXs : List VSR := consts ++ bch ++ xs 1

theorem keyAddr_run (s : State) :
    ∃ t, runBlock isa keyAddr s = some t ∧ Same keyGs [] s t ∧ t.gpr .r4 = s.gpr .r4 ∧ t.mem = s.mem ∧
      t.gpr .r10 = t.syms tableSym ∧ t.gpr .r12 = t.syms keySym := by
  let a := s.write .r0 s.lr
  let b : State := { a.write .r10 (a.syms tableSym) with lr := a.unknowns 0, unknowns := fun n => a.unknowns (n + 1) }
  let c : State := { b.write .r12 (b.syms keySym) with lr := b.unknowns 0, unknowns := fun n => b.unknowns (n + 1) }
  have h : ∀ r, r ≠ .r0 → r ≠ .r10 → r ≠ .r12 → c.gpr r = s.gpr r := fun r h0 h1 h2 =>
    (gpr_write_of_ne b _ h2).trans ((gpr_write_of_ne a _ h1).trans (gpr_write_of_ne s _ h0))
  refine ⟨{ c with lr := c.gpr .r0 }, by rw [keyAddr, runBlock_cons, exec_mflr, runStep_some, runBlock_cons,
    exec_adrSym (by decide), runStep_some, runBlock_cons, exec_adrSym (by decide), runStep_some, runBlock_cons, exec_mtlr,
    runStep_some, runBlock_nil], ⟨fun r hr => ?_, fun x _ => ?_, rfl, rfl, rfl, ?_, rfl⟩, h .r4 (by decide) (by decide) (by decide),
    rfl, ?_, gpr_write_self b .r12 _⟩
  · exact h r (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide))
  · cases x <;> rfl
  · exact (gpr_write_of_ne b (r := .r12) (r' := .r0) (b.syms keySym) (by decide)).trans
      ((gpr_write_of_ne a (r := .r10) (r' := .r0) (a.syms tableSym) (by decide)).trans (gpr_write_self s .r0 _))
  · exact (gpr_write_of_ne b (r := .r12) (r' := .r10) (b.syms keySym) (by decide)).trans (gpr_write_self a .r10 _)

/-- `FK` added to the first `n` words. -/
theorem addFk_run {s : State} : ∀ n ≤ 4,
    VRun ((List.range n).flatMap fun w => [.vop (.splat true .v17 .v16 w), vxor (xr w) (xr w) (.v .v17)]) s
      (.v .v17 :: xs 1) fun t => ∀ e < 4, ∀ w < 4,
        lane t.readX 0 e w = if w < n then lane s.readX 0 e w ^^^ vword (s.readX (.v .v16)) w else lane s.readX 0 e w := by
  intro n
  induction n with
  | zero => exact fun _ => .nil fun _ _ _ _ => rfl
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine .append ((ih (by omega)).imp (fun _ h => h) fun t _ f p => And.intro f p) fun t _ _ ⟨f, p⟩ => ?_
    have hx := xr_tmps n (by omega)
    refine .one (exec_splat (by omega)) List.mem_cons_self (.one exec_xor (List.mem_cons_of_mem _ (xs_mem (by omega)))
      (.nil fun e he w hw => ?_))
    have e16 : t.readX (.v .v16) = s.readX (.v .v16) := f _ (by decide)
    have q := p e he w hw
    simp only [lane, Nat.mul_zero, Nat.zero_add] at q ⊢
    by_cases hwn : w = n
    · subst hwn
      have es : vword (splatV (s.readX (.v .v16)) w) e = vword (s.readX (.v .v16)) w := vword_ofVWords _ he
      rw [ite_eq_right (Nat.lt_irrefl _)] at q
      rw [readX_writeX_self, vword_xor, readX_writeX_self, readX_writeX_of_ne _ _ hx.2.2.2, e16, es, q,
        ite_eq_left (Nat.lt_succ_self _)]
    · rw [readX_writeX_of_ne _ _ fun h => hwn (xr_inj w (by omega) n (by omega) h),
        readX_writeX_of_ne _ _ (xr_tmps w (by omega)).2.2.2, q]
      simp only [show (w < n + 1) = (w < n) from propext ⟨fun h => by omega, fun h => by omega⟩]

/-- A vector of `keyWords`, at the offset in `r11`. -/
theorem keyLoad_run (s : State) (h12 : s.gpr .r12 = s.syms keySym) {k : Nat} (hk : k < 9)
    (h11 : s.gpr .r11 = BitVec.ofNat 64 (16 * k)) :
    exec (.lxvd2xTbl .v16 .r12 .r11 keySym keyWords) s = some (s.writeX (.v .v16) (kval k)) :=
  lxvd2xTbl_ok (by decide) h12 (by rw [h11, BitVec.toNat_ofNat]; omega) (by show _ ≤ 18; omega)

theorem keyHead_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) (h12 : s.gpr .r12 = s.syms keySym)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .r3) 16) :
    ∃ t, runBlock isa keyHead s = some t ∧ Same keyGs keyXs s t ∧ t.gpr .r4 = s.gpr .r4 ∧ t.gpr .r12 = t.syms keySym ∧
      t.mem = s.mem ∧ Regs .key t.readX ∧ t.gpr .r11 = BitVec.ofNat 64 16 ∧ t.gpr .r9 = BitVec.ofNat 64 8 ∧
      ∀ e < 4, ∀ w < 4, lane t.readX 0 e w = keyInit (Spec.Sm4.blockAt s.mem (s.gpr .r3)) w := by
  have z : ∀ a : Addr, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  obtain ⟨a, ea, sa, ma, ra, ca⟩ := setup_run .key s h10
  have a3 : a.gpr .r3 = s.gpr .r3 := sa.gpr _ (by decide)
  obtain ⟨b, eb, sb, mb, lb⟩ := loadGroup_run (base := .r3) (by decide) (fun _ => 0) (j := 0) (by decide) a ca
    (fun _ _ => by decide) (fun _ _ => by rw [z, a3, sa.rd, sa.wr]; exact hr)
  have b12 : b.gpr .r12 = b.syms keySym := by rw [sb.gpr _ (by decide), sa.gpr _ (by decide), h12, sb.syms, sa.syms]
  let c := b.write .r11 (BitVec.ofNat 64 0)
  have ed := keyLoad_run c ((gpr_write_of_ne b _ (by decide)).trans b12) (k := 0) (by decide) (gpr_write_self b _ _)
  let d := c.writeX (.v .v16) (kval 0)
  have sd : Same keyGs keyXs s d := (sa.imp (by decide) (by decide)).trans ((sb.imp (by decide) (by decide)).trans
    (((Same.write b _ _).imp (by decide) nil_sub).trans ((Same.writeX c _ _).imp nil_sub (by decide))))
  obtain ⟨e, ee, se, me, le⟩ := (addFk_run (s := d) 4 (by decide)).same
  let f := e.write .r11 (BitVec.ofNat 64 16)
  let g := f.write .r9 (BitVec.ofNat 64 8)
  have xg : ∀ x, g.readX x = e.readX x := fun x => (readX_write f _ _ x).trans (readX_write e _ _ x)
  have xd : ∀ x, x ≠ .v .v16 → d.readX x = b.readX x := fun x hx =>
    (readX_writeX_of_ne c _ hx).trans (readX_write b _ _ x)
  have sg : Same keyGs keyXs s g := sd.trans ((se.imp nil_sub (by decide)).trans
    (((Same.write e _ _).imp (by decide) nil_sub).trans ((Same.write f _ _).imp (by decide) nil_sub)))
  have gg : ∀ r, r ≠ .r9 → r ≠ .r11 → g.gpr r = s.gpr r := fun r h9 h11 => by
    rw [gpr_write_of_ne f _ h9, gpr_write_of_ne e _ h11, se.gpr _ List.not_mem_nil, congrFun (OnlyX.writeX c _ _).gpr r,
      gpr_write_of_ne b _ h11, sb.gpr _ (by simpa using h11), sa.gpr _ (by simpa using h11)]
  refine ⟨g, ?_, sg, gg _ (by decide) (by decide), ?_, me.trans ((OnlyX.writeX c _ _).mem.trans (mb.trans ma)),
    ra.congr fun x hx => ?_, (gpr_write_of_ne f _ (by decide)).trans (gpr_write_self e _ _), gpr_write_self f _ _,
    fun i hi w hw => ?_⟩
  · refine run_append (run_append (run_append (u := d) (run_append ea eb) ?_) ee) ?_
    · rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, ed, runStep_some, runBlock_nil]
    · rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil]
  · rw [gg _ (by decide) (by decide), sg.syms, h12]
  · have n16 : x ≠ .v .v16 := fun h => by subst h; exact absurd hx (by decide)
    rw [xg, se.vec x ((show ∀ x ∈ consts, x ∉ VSR.v .v17 :: xs 1 by decide) x hx), xd x n16,
      sb.vec x ((show ∀ x ∈ consts, x ∉ gregs 0 ++ bch by decide) x hx)]
  · rw [lane, xg]
    refine (le i hi w hw).trans ?_
    rw [ite_eq_left hw, lane, xd _ (xr_tmps _ (by omega)).2.2.1, readX_writeX_self, kval_word 0 (by decide) w hw]
    have := lb i hi w hw
    rw [lane] at this
    rw [this, z, ma, a3, keyInit, Nat.mul_zero, Nat.zero_add, keyConst, ite_eq_left hw]
    rfl

/-! ## The loop -/

/-- After `m` times four rounds: `8 - m` are left. -/
structure KInv (s : State) (S : Addr) (key : Spec.Sm4.Block) (m : Nat) (t : State) : Prop where
  same : Same keyGs keyXs s t
  frame : Frame [⟨S, 128⟩] s.mem t.mem
  regs : Regs .key t.readX
  r12 : t.gpr .r12 = t.syms keySym
  r4 : t.gpr .r4 = S + BitVec.ofNat 64 (16 * m)
  r11 : t.gpr .r11 = BitVec.ofNat 64 (16 * (m + 1))
  r9 : t.gpr .r9 = BitVec.ofNat 64 (8 - m)
  lanes : ∀ e < 4, ∀ w < 4, lane t.readX 0 e w = quads .key Spec.Sm4.ck m (keyInit key) w
  sched : ∀ i < 4 * m, t.mem.readW (S + BitVec.ofNat 64 (4 * i)) 32 = rkOf key i

theorem extract_run {s : State} {S : Addr} {m : Nat} (hm : m < 8) (h4 : s.gpr .r4 = S + BitVec.ofNat 64 (16 * m))
    (hw : (⟨S, 128⟩ : Region) ∈ s.wr) : ∀ n ≤ 4,
    ∃ t, runBlock isa ((List.range n).flatMap fun w => [vmov (.v .v0) (xr w), .mfvsrd .r10 .v0, .store .w .r10 .r4 (4 * w)]) s =
        some t ∧ Same [.r10] [.v .v0] s t ∧ Frame [⟨S + BitVec.ofNat 64 (16 * m), 16⟩] s.mem t.mem ∧
      ∀ w < n, t.mem.readW (S + BitVec.ofNat 64 (16 * m + 4 * w)) 32 = lane s.readX 0 1 w := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, rfl, .refl _ _ s, .refl _ _, fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, ea, sa, fa, va⟩ := ih (by omega)
    let b := a.writeX (.v .v0) (a.readX (xr n))
    let c := b.write .r10 (vdword (b.vpr .v0) 0)
    have c4 : c.gpr .r4 + BitVec.ofNat 64 (4 * n) = S + BitVec.ofNat 64 (16 * m + 4 * n) := by
      rw [gpr_write_of_ne b _ (by decide), congrFun (OnlyX.writeX a _ _).gpr _, sa.gpr _ (by decide), h4, VG.Offset.add_add]
    have ed := exec_store_w (s := c) (t := .r10) (n := .r4) (off := 4 * n) (by decide) (by omega) (by
      rw [c4]; show InRegions a.wr _ _; rw [sa.wr]; exact ⟨_, hw, VG.Offset.contains_base _ (by omega) (by omega)⟩)
    rw [c4] at ed
    have ev : (c.gpr .r10).setWidth 32 = lane s.readX 0 1 n := by
      rw [gpr_write_self, show b.vpr .v0 = a.readX (xr n) from readX_writeX_self a (.v .v0) _,
        sa.vec _ (fun h => (xr_tmps n (by omega)).1 (by rw [List.mem_singleton.mp h]; decide)), lane, Nat.mul_zero, Nat.zero_add]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, vdword, vword, BitVec.getLsbD_extractLsb', hi, show i < 64 by omega, decide_true,
        Bool.true_and]
    rw [ev] at ed
    refine ⟨{ c with mem := c.mem.writeW (S + BitVec.ofNat 64 (16 * m + 4 * n)) (lane s.readX 0 1 n) }, ?_,
      (sa.trans (((Same.writeX a _ _).imp nil_sub fun _ h => h).trans
      ((Same.write b _ _).imp (fun _ h => h) nil_sub))).mem _, ?_, fun w hw => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine run_append ea ?_
      rw [runBlock_cons, exec_mov, runStep_some, runBlock_cons, exec_mfvsrd, runStep_some, runBlock_cons, ed, runStep_some,
        runBlock_nil]
    · refine fa.writeW List.mem_cons_self _ ?_
      exact VG.Offset.contains _ (by omega) (by omega) (by omega)
    · by_cases e : w = n
      · subst e; exact Mem.readW_writeW_self32 _ _ _
      · rw [← va w (by omega)]
        exact (Frame.refl [⟨S + BitVec.ofNat 64 (16 * m + 4 * n), 4⟩] a.mem |>.writeW List.mem_cons_self _
          (Region.contains_self _ _)).readW (Region.contains_self _ _) (fun r hr => by
            rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide)

theorem rkOf_eq (key : Spec.Sm4.Block) (m : Nat) {w : Nat} (hw : w < 4) :
    rkOf key (4 * m + w) = quads .key Spec.Sm4.ck (m + 1) (keyInit key) w := by
  rw [rkOf, show (4 * m + w) / 4 = m by omega, show (4 * m + w) % 4 = w by omega]

theorem keyBody_run {s t : State} {S : Addr} {key : Spec.Sm4.Block} (hw : (⟨S, 128⟩ : Region) ∈ s.wr) {m : Nat} (hm : m < 8)
    (h : KInv s S key m t) : ∃ u, runBlock isa keyBody t = some u ∧ KInv s S key (m + 1) u := by
  have ea := keyLoad_run t h.r12 (k := m + 1) (by omega) h.r11
  let a := t.writeX (.v .v16) (kval (m + 1))
  have ga : a.gpr = t.gpr := (OnlyX.writeX t _ _).gpr
  have ca : ∀ x ∈ consts, a.readX x = t.readX x := fun x hx =>
    readX_writeX_of_ne _ _ fun h => by subst h; exact absurd hx (by decide)
  obtain ⟨b, eb, sb, mb, lb⟩ := (rounds4_run (l := .key) (n := 1) (by decide) (s := a) (h.regs.congr ca) (e := id)
    (fun i hi => hi) (K := Spec.Sm4.ck) (m := m) fun i hi => by
      rw [readX_writeX_self, id, kval_word (m + 1) (by omega) i hi, keyConst_ck]).same
  have cb : ∀ x ∈ consts, b.readX x = t.readX x := fun x hx =>
    (sb.vec x (rch_consts (by decide) (.inl hx))).trans (ca x hx)
  have sab : Same keyGs keyXs s b := h.same.trans (((Same.writeX t _ _).imp nil_sub (by decide)).trans
    (sb.imp nil_sub (by decide)))
  have b4 : b.gpr .r4 = S + BitVec.ofNat 64 (16 * m) := by rw [sb.gpr _ (by decide), ga, h.r4]
  obtain ⟨c, ec, sc, fc, vc⟩ := extract_run hm b4 (by rw [sab.wr]; exact hw) 4 (by decide)
  have gc : ∀ r, r ≠ .r10 → c.gpr r = t.gpr r := fun r hr => by
    rw [sc.gpr _ (by simpa using hr), sb.gpr _ List.not_mem_nil, ga]
  have xc : ∀ x, x ≠ .v .v0 → c.readX x = b.readX x := fun x hx => sc.vec x (by simpa using hx)
  let d := c.write .r4 (c.gpr .r4 + BitVec.ofNat 64 16)
  let e := d.write .r11 (d.gpr .r11 + BitVec.ofNat 64 16)
  let f := e.write .r9 (e.gpr .r9 - BitVec.ofNat 64 1)
  have xf : ∀ x, f.readX x = c.readX x := fun x =>
    (readX_write e _ _ x).trans ((readX_write d _ _ x).trans (readX_write c _ _ x))
  have mbt : b.mem = t.mem := mb.trans (OnlyX.writeX t _ _).mem
  have lf : ∀ i < 4, ∀ w < 4, lane b.readX 0 i w = quads .key Spec.Sm4.ck (m + 1) (keyInit key) w := fun i hi w hw => by
    refine (lb 0 (by decide) i hi w hw).trans (quad_congr _ _ _ (fun w hw => ?_) w hw)
    rw [lane, readX_writeX_of_ne _ _ (xr_tmps _ (by omega)).2.2.1]
    exact h.lanes i hi w hw
  have sf : Same keyGs keyXs s f := sab.trans ((sc.imp (by decide) (by decide)).trans (((Same.write c _ _).imp (by decide) nil_sub).trans
    (((Same.write d _ _).imp (by decide) nil_sub).trans ((Same.write e _ _).imp (by decide) nil_sub))))
  rw [mbt] at fc
  refine ⟨f, ?_, sf, h.frame.trans (fc.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩), h.regs.congr fun x hx => ?_, ?_, ?_, ?_, ?_,
    fun i hi w hw => ?_, fun i hi => ?_⟩
  · refine run_append (run_append (run_append (t := a) ?_ eb) ec) ?_
    · rw [runBlock_cons, ea, runStep_some, runBlock_nil]
    · rw [runBlock_cons, exec_addi (by decide) (by decide), runStep_some, runBlock_cons, exec_addi (by decide) (by decide),
        runStep_some, runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  · rw [List.mem_singleton.mp hr]; exact VG.Offset.sub_base _ (by omega)
  · rw [xf, xc x fun h => by subst h; exact absurd hx (by decide), cb x hx]
  · rw [gpr_write_of_ne e _ (by decide), gpr_write_of_ne d _ (by decide), gpr_write_of_ne c _ (by decide), gc _ (by decide), h.r12,
      sf.syms, h.same.syms]
  · rw [gpr_write_of_ne e _ (by decide), gpr_write_of_ne d _ (by decide), gpr_write_self, gc _ (by decide), h.r4, VG.Offset.add_add,
      show 16 * m + 16 = 16 * (m + 1) by omega]
  · rw [gpr_write_of_ne e _ (by decide), gpr_write_self, gpr_write_of_ne c _ (by decide), gc _ (by decide), h.r11,
      ← BitVec.ofNat_add, show 16 * (m + 1) + 16 = 16 * (m + 1 + 1) by omega]
  · rw [gpr_write_self, gpr_write_of_ne d _ (by decide), gpr_write_of_ne c _ (by decide), gc _ (by decide), h.r9,
      VG.Offset.ofNat_sub_ofNat (by omega), show 8 - m - 1 = 8 - (m + 1) by omega]
  · rw [lane, xf, xc _ fun h => (xr_tmps (4 * 0 + w) (by omega)).1 (by rw [h]; decide)]
    exact lf i hi w hw
  · by_cases h4 : i < 4 * m
    · rw [← h.sched i h4]
      refine fc.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
      rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (by omega) (by omega) (by omega)
    · obtain ⟨w, hw4, rfl⟩ : ∃ w < 4, i = 4 * m + w := ⟨i - 4 * m, by omega, by omega⟩
      rw [rkOf_eq key m hw4, ← lf 1 (by decide) w hw4, ← vc w hw4, show 4 * (4 * m + w) = 16 * m + 4 * w by omega]
      rfl

theorem expandKey_wp {s : State} (hp : expandKeyPPC64LE.pre s) :
    WP isa expandKey s fun t => abiPreserved s t ∧ expandKeyPPC64LE.post s t := by
  obtain ⟨hrd, hwr, -, -, -, -, -, -⟩ := hp
  have hw : (⟨s.gpr .r4, 128⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_self
  obtain ⟨a, ea, sa, a4, ma, a10, a12⟩ := keyAddr_run s
  have a3 : a.gpr .r3 = s.gpr .r3 := sa.gpr _ (by decide)
  obtain ⟨b, eb, sb, b4, b12, mb, rb, b11, b9, lb⟩ := keyHead_run a a10 a12 (by
    rw [a3, sa.rd, hrd]; exact ⟨_, List.mem_append_left _ List.mem_cons_self, Region.contains_self _ _⟩)
  rw [ma, a3] at lb
  have sab : Same keyGs keyXs s b := (sa.imp (fun _ h => h) nil_sub).trans sb
  refine WP.seq (WP.of_runBlock ⟨a, ea, WP.seq (WP.of_runBlock ⟨b, eb, ?_⟩)⟩)
  refine WP.mono (Q := KInv s (s.gpr .r4) (Spec.Sm4.blockAt s.mem (s.gpr .r3)) 8) ?_ fun t h =>
    ⟨⟨fun r hr => h.same.gpr r ((show ∀ r ∈ preserved, r ∉ keyGs by decide) r hr), h.same.sp, h.same.lr⟩, ?_⟩
  · refine WP.loop (M := isa) (fun n t => ∃ m, n = 8 - m ∧ m < 8 ∧ KInv s (s.gpr .r4) (Spec.Sm4.blockAt s.mem (s.gpr .r3)) m t)
      (fun n t hs => ?_) 8 b ⟨0, rfl, by decide, sab, by rw [mb, ma]; exact .refl _ _, rb, b12,
        by rw [b4, a4]; exact (BitVec.add_zero _).symm, b11, b9, lb, fun i hi => absurd hi (by omega)⟩
    obtain ⟨m, rfl, hm, hi⟩ := hs
    obtain ⟨u, eu, hu⟩ := keyBody_run hw hm hi
    refine WP.of_runBlock ⟨u, eu, ?_⟩
    have ev : isa.eval (.nonzero .d .r9) u = some !(BitVec.ofNat 64 (8 - (m + 1)) == 0) := by rw [eval_nonzero_beq, hu.r9]
    by_cases h8 : m + 1 = 8
    · rw [h8] at ev hu; exact .inl ⟨ev, hu⟩
    · refine .inr ⟨ev.trans ?_, 8 - (m + 1), by omega, m + 1, rfl, by omega, hu⟩
      have : BitVec.ofNat 64 (8 - (m + 1)) ≠ 0 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this; omega
      rw [beq_eq_false_iff_ne.mpr this]; rfl
  · show Spec.Sm4.scheduleAt t.mem _ = _
    rw [Proof.Sm4.expandKey_eq]
    refine Vector.ext fun i hi => ?_
    rw [Vector.getElem_ofFn, ← h.sched i (by omega), schedule_readW _ _ _ hi, Proof.Aes.getD_eq _ hi]

end VG.Proof.Sm4.PPC64LE

end

/-!
# SM4 key expansion on PPC64LE meets its contracts

`expandKey_correct` and `expandKey_ct`: `expandKey`, the code of
`vg_sm4_expand_key_core`, is correct (`expandKey_wp`) and constant time, by
the taint analysis with the pointers and the stack pointer public.
`expandKeyCall_verified`: `vg_sm4_expand_key`'s body, a call of it with the
return address kept in the working space past its 48 slots, from its
contract (`WP.call`), and constant time by the analysis with public slots.
`expandKey_framed` runs it with its working space on the stack, zeroed on
return, as `ecb_framed` does.
-/

@[expose] public section

namespace VG.Proof.Sm4.PPC64LE

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE
open VG.Proof.Sm4 (expandKeyPPC64LE)

theorem expandKeyTaint_agree (s₁ s₂ : State) (_ : expandKeyPPC64LE.pre s₁) (_ : expandKeyPPC64LE.pre s₂)
    (hp : expandKeyPPC64LE.pub s₁ s₂) : taint.Agree (Taint.ofRegs [.r3, .r4, .r5]) s₁ s₂ := by
  obtain ⟨h1, h2, h3, hsp⟩ := hp
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> with_reducible assumption

theorem expandKey_ct : ConstantTime isa expandKeyPPC64LE.pre expandKeyPPC64LE.pub expandKey :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5]) expandKeyTaint_agree (by taint_decide)

theorem expandKey_correct (s : State) (hs : expandKeyPPC64LE.pre s) :
    ∃ t s', Exec isa expandKey s t s' ∧ abiPreserved s s' ∧ expandKeyPPC64LE.post s s' := expandKey_wp hs

/-! ## `vg_sm4_expand_key`: a call of `vg_sm4_expand_key_core` -/

end VG.Proof.Sm4.PPC64LE

namespace VG.Proof.Sm4

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE

/-- `expandKeyCall` on PPC64LE: `expandKeyPPC64LE` with the working space's
slot `keyLr` and one more. -/
def expandKeyCallPPC64LE : Contract PPC64LE.isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, 16⟩
    let sched : Region := ⟨s.gpr .r4, 128⟩
    let scratch : Region := ⟨s.gpr .r5, 8 * (slots + 2)⟩
    s.rd = [key] ∧ s.wr = [sched, scratch] ∧ key.Disjoint sched ∧ key.Disjoint scratch ∧
      sched.Disjoint scratch ∧
      (s.gpr .r3).toNat + 16 ≤ 2 ^ 64 ∧ (s.gpr .r4).toNat + 128 ≤ 2 ^ 64 ∧
      (s.gpr .r5).toNat + 8 * (slots + 2) ≤ 2 ^ 64
  post := expandKeyPPC64LE.post
  pub := expandKeyPPC64LE.pub

end VG.Proof.Sm4

namespace VG.Proof.Sm4.PPC64LE

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE
open VG.Proof.Sm4 (expandKeyPPC64LE expandKeyCallPPC64LE)

/-- `vg_sm4_expand_key_core` writes no `r5`. -/
theorem key_keeps : ∀ i ∈ instrs expandKey, dstOf i ≠ some .r5 := by
  have h : (instrs expandKey).all (fun i => dstOf i != some .r5) = true := by
    rw [← Code.allInstrs_eq]; lit_decide
  intro i hi
  have := List.all_eq_true.mp h i hi
  simpa using this

theorem expandKeyCall_wp {s₀ : State} (hp : expandKeyCallPPC64LE.pre s₀) :
    WP isa expandKeyCall s₀ fun s' => (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ s'.lr = s₀.lr ∧
      expandKeyCallPPC64LE.post s₀ s' := by
  obtain ⟨hrd, hwr, dKS, dKB, dSB, fK, fS, fB⟩ := hp
  let K := s₀.gpr .r3
  let S := s₀.gpr .r4
  let b := s₀.gpr .r5
  obtain hwB : (⟨b, 8 * (slots + 2)⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp [b]
  obtain hwS : (⟨S, 128⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp [S]
  obtain hrK : (⟨K, 16⟩ : Region) ∈ s₀.rd := by rw [hrd]; simp [K]
  -- The return address's slot: apart from the code's slots and the schedule.
  let L : Region := ⟨b + BitVec.ofNat 64 (8 * keyLr), 8⟩
  obtain lB : Region.Sub L ⟨b, 8 * (slots + 2)⟩ := VG.Offset.sub_base b (by simp only [keyLr]; omega_arith)
  obtain lF : Region.Disjoint L ⟨b, 8 * slots⟩ :=
    VG.Offset.disjoint_base b (by simp only [keyLr]; omega_arith) (by simp only [keyLr]; rw [slots_eq]; omega_arith)
  obtain lS : Region.Disjoint L ⟨S, 128⟩ := (dSB.sub_right lB).symm
  obtain lK : Region.Disjoint ⟨K, 16⟩ L := dKB.sub_right lB
  obtain aL : InRegions s₀.wr (b + BitVec.ofNat 64 (8 * keyLr)) 8 :=
    ⟨_, hwB, VG.Offset.contains_base b (by simp only [keyLr]; omega_arith)
      (by simp only [keyLr]; rw [slots_eq]; omega_arith)⟩
  obtain u₁ := Upd.write s₀ .r0 s₀.lr
  unfold expandKeyCall
  refine WP.seq (WP.cons exec_mflr (wp_std (a := b + BitVec.ofNat 64 (8 * keyLr)) (by decide) (by decide)
    (by rw [u₁.other _ (by decide)]) (by rw [u₁.wr]; exact aL) fun s₂ u₂ => wp_nil ?_))
  obtain g₂ : ∀ r, r ≠ .r0 → s₂.gpr r = s₀.gpr r := fun r h => by rw [u₂.gpr, u₁.other r h]
  obtain m₂ : s₂.mem = s₀.mem.writeW (b + BitVec.ofNat 64 (8 * keyLr)) s₀.lr := by rw [u₂.mem, u₁.gpr, u₁.mem]
  obtain rd₂ : s₂.rd = s₀.rd := by rw [u₂.rd, u₁.rd]
  obtain wr₂ : s₂.wr = s₀.wr := by rw [u₂.wr, u₁.wr]
  obtain f₂ : Frame [L] s₀.mem s₂.mem := by
    rw [m₂]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain e3 : (s₂.callEntry.withRegions [⟨K, 16⟩] [⟨S, 128⟩, ⟨b, 8 * slots⟩]).gpr .r3 = K := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g₂ _ (by decide)]
  obtain e4 : (s₂.callEntry.withRegions [⟨K, 16⟩] [⟨S, 128⟩, ⟨b, 8 * slots⟩]).gpr .r4 = S := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g₂ _ (by decide)]
  obtain e5 : (s₂.callEntry.withRegions [⟨K, 16⟩] [⟨S, 128⟩, ⟨b, 8 * slots⟩]).gpr .r5 = b := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g₂ _ (by decide)]
  obtain sub0 : ∀ {R R' : Region}, R.base = R'.base → R.len ≤ R'.len →
      ∃ off, R.base = R'.base + BitVec.ofNat 64 off ∧ off + R.len ≤ R'.len := fun hb hl =>
    ⟨0, by rw [BitVec.add_zero, hb], by omega_arith⟩
  refine WP.seq (WP.call (k := expandKeyPPC64LE) expandKey_correct (rd := [⟨K, 16⟩])
    (wr := [⟨S, 128⟩, ⟨b, 8 * slots⟩]) ?_ (Covers.of_sub fun r hr => ?_) (Covers.of_sub fun r hr => ?_)
    (fun s' hrd' hwr' _ hf hpres hnw hpost => ?_) (by lit_decide))
  · refine ⟨by rw [State.withRegions_rd, e3], by rw [State.withRegions_wr, e4, e5], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e3, e4]; exact dKS
    · rw [e3, e5]; exact dKB.sub_right (Region.sub_prefix (by omega_arith))
    · rw [e4, e5]; exact dSB.sub_right (Region.sub_prefix (by omega_arith))
    · rw [e3]; exact fK
    · rw [e4]; exact fS
    · rw [e5]; show (s₀.gpr .r5).toNat + 8 * slots ≤ 2 ^ 64; omega_arith
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, by rw [rd₂]; exact List.mem_append_left _ hrK, sub0 rfl (Nat.le_refl _)⟩
    · exact ⟨_, by rw [rd₂, wr₂]; exact List.mem_append_right _ hwS, sub0 rfl (Nat.le_refl _)⟩
    · exact ⟨⟨b, 8 * (slots + 2)⟩, by rw [rd₂, wr₂]; exact List.mem_append_right _ hwB, ⟨0, by rw [BitVec.add_zero], show 0 + 8 * slots ≤ 8 * (slots + 2) by omega_arith⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, by rw [wr₂]; exact hwS, sub0 rfl (Nat.le_refl _)⟩
    · exact ⟨⟨b, 8 * (slots + 2)⟩, by rw [wr₂]; exact hwB, ⟨0, by rw [BitVec.add_zero], show 0 + 8 * slots ≤ 8 * (slots + 2) by omega_arith⟩⟩
  obtain r5' : s'.gpr .r5 = b := by
    rw [hnw .r5 (by decide) key_keeps, g₂ _ (by decide)]
  obtain lr' : s'.mem.readW (b + BitVec.ofNat 64 (8 * keyLr)) 64 = s₀.lr := by
    rw [hf.readW (r := L) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact lS
        · exact lF) (by decide), m₂, Mem.readW_writeW_self64]
  obtain hin : InRegions (s'.rd ++ s'.wr) (s'.gpr .r5 + BitVec.ofNat 64 (8 * keyLr)) 8 := by
    rw [hrd', hwr', rd₂, wr₂, r5']
    obtain ⟨R, hR, hc⟩ := aL
    exact ⟨R, List.mem_append_right _ hR, hc⟩
  refine wp_ld (a := b + BitVec.ofNat 64 (8 * keyLr)) (by decide) (by decide) (by rw [r5'])
    (by rw [← r5']; exact hin) fun s₃ u₃ => WP.cons exec_mtlr (wp_nil ⟨fun r hr => ?_, ?_, ?_⟩)
  · have h0 : r ≠ .r0 := (by decide : ∀ r ∈ preserved, r ≠ .r0) r hr
    show s₃.gpr r = _
    rw [u₃.other r h0, hpres r hr, g₂ r h0]
  · show s₃.gpr .r0 = s₀.lr
    rw [u₃.gpr, lr']
  · obtain hb : Spec.Sm4.blockAt s₂.mem K = Spec.Sm4.blockAt s₀.mem K := by
      apply Vector.ext; intro i hi
      simp only [Spec.Sm4.blockAt, Vector.getElem_ofFn]
      exact f₂.bytes (R := ⟨K, 16⟩) (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact lK)
        (show 16 ≤ 2 ^ 64 by decide) hi
    have hp' := hpost
    simp only [expandKeyPPC64LE, State.withRegions_mem, State.callEntry_mem, e3, e4] at hp'
    show Spec.Sm4.scheduleAt s₃.mem S = _
    rw [u₃.mem, hp', hb]

/-- The taint on entry: the arguments public, the schedule and the working
space the writable regions at `r4` and `r5`, their whole lengths known. -/
def expandKeyCallTaint : SlotTaint.T := SlotTaint.mk' [.r3, .r4, .r5] [128, 8 * (slots + 2)] [(.r4, 0), (.r5, 1)]

theorem expandKeyCallTaint_agree (s₁ s₂ : State) (h₁ : expandKeyCallPPC64LE.pre s₁) (h₂ : expandKeyCallPPC64LE.pre s₂)
    (hp : expandKeyCallPPC64LE.pub s₁ s₂) : SlotTaint.Agree expandKeyCallTaint s₁ s₂ := by
  obtain ⟨-, hw₁, -, -, dSB, -, fS, fB⟩ := h₁
  obtain ⟨-, hw₂, -⟩ := h₂
  obtain ⟨r3, r4, r5, hsp⟩ := hp
  refine SlotTaint.agree_mk' hsp (fun r h => ?_) (by rw [hw₁, hw₂, r4, r5]) ?_ ?_ ?_ ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> with_reducible assumption
  · rw [hw₁]
    exact .cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)
  · rw [hw₁]
    exact .cons (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dSB)
      (.cons (fun r hr => absurd hr List.not_mem_nil) .nil)
  · rw [hw₁]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> omega_arith
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [SlotTaint.region, hw₁]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [SlotTaint.region, hw₂]

theorem expandKeyCall_ct : ConstantTime isa expandKeyCallPPC64LE.pre expandKeyCallPPC64LE.pub expandKeyCall :=
  VG.Taint.constantTime_of_exists (A := slotTaint) expandKeyCallTaint expandKeyCallTaint_agree
    (by taint_decide_sum [])

theorem expandKeyCall_correct (s : State) (hs : expandKeyCallPPC64LE.pre s) :
    ∃ t s', Exec isa expandKeyCall s t s' ∧ abiPreserved s s' ∧ expandKeyCallPPC64LE.post s s' := by
  obtain ⟨t, s', he, hpres, hlr, hpost⟩ := expandKeyCall_wp hs
  exact ⟨t, s', he, ⟨hpres, Exec.sp he, hlr⟩, hpost⟩

/-- A state satisfying `expandKeyCall`'s precondition. -/
def expandKeyCallSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x3000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 128⟩, ⟨0x3000, 8 * 50⟩]

theorem expandKeyCall_verified :
    Verified target expandKeyCall (Proof.Sm4.expandKeyScratchContract abi (slots + 2)) :=
  Verified.of_correct expandKeyCall_correct expandKeyCall_ct (by
    sig_implies [Proof.Sm4.expandKeyScratchContract, Proof.Sm4.expandKeyScratchSig, Proof.Sm4.expandKeyPost,
      expandKeyCallPPC64LE, expandKeyPPC64LE, abi, argRegs, slots]
      [expandKeyCallSat] using expandKeyCallSat)

/-- A state satisfying the key schedule's precondition: the key at
`0x1000`, the schedule at `0x2000`. -/
def expandKeyFrameSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 128⟩]

theorem expandKeyFrameSat_pre : ∃ s, (Spec.Sm4.expandKeyContract abi 432).pre s := by
  implies_sat [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, abi, argRegs]
    [expandKeyFrameSat] using expandKeyFrameSat

/-- `vg_sm4_expand_key`, with its working space on the stack. -/
theorem expandKey_framed :
    Verified target (Impl.StackScratch.PPC64LE.withStackScratchWiped 432 .r5 50 expandKeyCall)
      (Spec.Sm4.expandKeyContract abi 432) :=
  Verified.stackScratchWiped (sig := Spec.Sm4.expandKeySig) (nm := "scratch") (e := .u64)
    (n := 50) (post := Proof.Sm4.expandKeyPost abi.ptrBits) (wa := false) (stack := 0)
    (bytes := 432) (words := 50) expandKeyCall_verified (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sm4.expandKeyPost_local _)
    (Proof.Sm4.expandKeyPostOut_local _) expandKeyFrameSat_pre

end VG.Proof.Sm4.PPC64LE
