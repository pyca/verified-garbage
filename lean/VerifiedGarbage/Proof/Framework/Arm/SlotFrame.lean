module

public import VerifiedGarbage.Impl.ICall.ArmFrame
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubFns
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.Framework.Arm.ViaSlot
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd

/-!
# One body for every implementation of the functions it calls meets its contract (32-bit ARM)

`Verified.slotFrame`: code that meets a contract, in constant time, still does as
`Impl.Arm.slotFrame` runs it: made to call the functions `ns` by their addresses in stack slots, below a frame that
holds those and copies of its stack arguments. The contract gets the frame's bytes of stack more, and has to make the
functions' addresses public (`Abi.withFns`, under which `Verified.withFns` takes the code's own theorem). Which
functions `ns` are is a parameter, so that this is all that sharing one body between variants takes.
`framedSlots` is the theorem that the registration of such a function binds.

`Verified.renameCalls`: code with the functions it calls renamed meets the contracts it met.
-/

@[expose] public section

namespace VG.Arm.Rec

open VG.Impl.Arm VG.Proof.Arm
open VG.Impl.Frame.Arm VG.Impl.Scrub.Arm
open VG.Impl.StackScratch.Arm (copyArg)
open VG.Arm.FrameStack

/-! ## Names -/

/-- The names of the functions code calls do not change what it does. -/
theorem _root_.VG.Proof.Arm.Exec.renameCalls (f : String → String) {c : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa c s t s') : Exec isa (Code.renameCalls f c) s t s' := by
  induction e with
  | block h => exact .block h
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂
  | iteT h _ ih => exact .iteT h ih
  | iteF h _ ih => exact .iteF h ih
  | loopExit _ h ih => exact .loopExit ih h
  | loopNext _ h _ ih₁ ih₂ => exact .loopNext ih₁ h ih₂
  | call h₁ e h₂ ih => exact .call h₁ (by split; exacts [e, ih]) h₂
  | frame h₁ _ h₂ ih => exact .frame h₁ ih h₂
  | icall h₁ h₂ e h₃ _ => exact .icall h₁ h₂ e h₃
  | icallNext h₁ h₂ e _ => exact .icallNext h₁ h₂ e

theorem _root_.VG.Verified.renameCalls (f : String → String) {c : Prog isa} {k : Contract isa}
    (h : Verified target c k) : Verified target (Code.renameCalls f c) k := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ v₁ v₂ hs₁ hs₂ hp x₁ x₂ => ?_, h.2.2⟩
  · obtain ⟨t, s', e, ha, hq⟩ := h.1 s hs
    exact ⟨t, s', Exec.renameCalls f e, ha, hq⟩
  · obtain ⟨_, _, e₁, -⟩ := h.1 _ hs₁
    obtain ⟨_, _, e₂, -⟩ := h.1 _ hs₂
    rw [(Exec.det x₁ (Exec.renameCalls f e₁)).1, (Exec.det x₂ (Exec.renameCalls f e₂)).1]
    exact h.2.1 _ _ _ _ _ _ hs₁ hs₂ hp e₁ e₂

theorem icallFree_renameCalls (f : String → String) (c : Prog isa) :
    VG.Proof.Arm.Code.icallFree (Code.renameCalls f c) = VG.Proof.Arm.Code.icallFree c := by
  induction c <;> simp only [Code.renameCalls, VG.Proof.Arm.Code.icallFree, *]
  split <;> simp only [*]

theorem armStack_renameCalls (f : String → String) (c : Prog isa) : armStack (Code.renameCalls f c) = armStack c := by
  induction c with
  | frame i _ _ ih => cases i <;> simp only [Code.renameCalls, armStack, ih]
  | call _ _ ih => simp only [Code.renameCalls, armStack]; split <;> simp only [ih]
  | _ => simp only [Code.renameCalls, armStack, *]

/-! ## The contract lifted for slots -/

/-- The slots of `ns` as readable regions, in the order `Contract.slots` has them. -/
def slotRegs (ns : List (String × Nat)) (s : State) : List Region := (ns.map fun p => slotReg p.2 s).reverse

theorem slotRegs_cons (p : String × Nat) (ns : List (String × Nat)) (s : State) (rd : List Region) :
    rd ++ slotRegs (p :: ns) s = (rd ++ slotRegs ns s) ++ [slotReg p.2 s] := by
  simp only [slotRegs, List.map_cons, List.reverse_cons, List.append_assoc]

theorem slots_pre {k : Contract isa} {s : State} {rd wr : List Region} (hp : k.pre (s.withRegions rd wr)) :
    ∀ ns : List (String × Nat), (∀ p ∈ ns, s.mem.readW (slotAddr p.2 s) 32 = s.syms p.1 ∧
      ∀ w ∈ wr, (slotReg p.2 s).Disjoint w) → (Contract.slots ns k).pre (s.withRegions (rd ++ slotRegs ns s) wr)
  | [], _ => by rw [show rd ++ slotRegs [] s = rd from List.append_nil _]; exact hp
  | p :: ns, h => by
    rw [slotRegs_cons]
    exact Contract.slot_pre (slots_pre hp ns fun q hq => h q (List.mem_cons_of_mem _ hq))
      (h p (List.mem_cons_self ..)).1 (h p (List.mem_cons_self ..)).2

theorem slots_post {k : Contract isa} {s s' σ : State} {rd wr : List Region} :
    ∀ ns : List (String × Nat), (Contract.slots ns k).post (s.withRegions (rd ++ slotRegs ns σ) wr)
      (s'.withRegions (rd ++ slotRegs ns σ) wr) → k.post (s.withRegions rd wr) (s'.withRegions rd wr)
  | [], h => by rw [show rd ++ slotRegs [] σ = rd from List.append_nil _] at h; exact h
  | p :: ns, h => by
    rw [slotRegs_cons] at h
    exact slots_post ns (Contract.slot_post h)

theorem slots_pub' {k : Contract isa} {s t : State} {rd wr rd' wr' : List Region}
    (hp : k.pub (s.withRegions rd wr) (t.withRegions rd' wr')) :
    ∀ ns : List (String × Nat), (∀ p ∈ ns, s.syms p.1 = t.syms p.1) →
      (Contract.slots ns k).pub (s.withRegions (rd ++ slotRegs ns s) wr) (t.withRegions (rd' ++ slotRegs ns t) wr')
  | [], _ => by
    rw [show rd ++ slotRegs [] s = rd from List.append_nil _, show rd' ++ slotRegs [] t = rd' from List.append_nil _]
    exact hp
  | p :: ns, h => by
    rw [slotRegs_cons, slotRegs_cons]
    exact Contract.slot_pub (slots_pub' hp ns fun q hq => h q (List.mem_cons_of_mem _ hq)) (h p (List.mem_cons_self ..))

/-! ## The setup -/

theorem mem_slotsFrom : ∀ {names : List String} {off : Nat} {p : String × Nat}, p ∈ slotsFrom off names →
    off ≤ p.2 ∧ p.2 + 4 ≤ off + 4 * names.length ∧ p.1 ∈ names
  | [], _, _, h => nomatch h
  | n :: ns, off, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.le_refl _, by simp only [List.length_cons]; omega, List.mem_cons_self ..⟩
    · obtain ⟨h1, h2, h3⟩ := mem_slotsFrom h
      exact ⟨by omega, by simp only [List.length_cons]; omega, List.mem_cons_of_mem _ h3⟩

/-- What storing the addresses in the slots leaks. -/
def storeTrace (e : BitVec 32) : Nat → List String → List Leak
  | _, [] => []
  | off, _ :: ns => .addr (sa e off) :: storeTrace e (off + 4) ns

/-- `w` with `adrSym lr, n; str lr, [r12, #off]` run. -/
def stored (w : State) (n : String) (off : Nat) : State :=
  { w.setReg .lr (w.syms n) with mem := w.mem.writeW (sa w.sp off) (w.syms n) }

theorem stored_gpr (w : State) (n : String) (off : Nat) {r : Reg} (hr : r ≠ .lr) : (stored w n off).gpr r = w.gpr r := by
  simp [stored, State.setReg, hr]

theorem store_run {F : Nat} (hF : F ≤ 4096) : ∀ (names : List String) (off : Nat) (w : State), w.gpr .r12 = w.sp →
    off + 4 * names.length ≤ F → w.sp.toNat + F ≤ 2 ^ 32 → ⟨State.addr w.sp, F⟩ ∈ w.wr →
    ∃ w', execBlock isa (storeSlots (slotsFrom off names)) w = some (w', storeTrace w.sp off names) ∧
      w'.sp = w.sp ∧ w'.rd = w.rd ∧ w'.wr = w.wr ∧ w'.syms = w.syms ∧ (∀ r, r ≠ .lr → w'.gpr r = w.gpr r) ∧
      Frame [⟨State.addr w.sp, F⟩] w.mem w'.mem ∧
      (∀ d, d + 4 ≤ off ∨ off + 4 * names.length ≤ d → d + 4 ≤ F →
        w'.mem.readW (sa w.sp d) 32 = w.mem.readW (sa w.sp d) 32) ∧
      ∀ p ∈ slotsFrom off names, w'.mem.readW (sa w.sp p.2) 32 = w.syms p.1
  | [], off, w, _, _, _, _ => ⟨w, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun _ _ _ => rfl,
      fun _ h => nomatch h⟩
  | n :: ns, off, w, h12, hoff, hfit, hw => by
    simp only [List.length_cons] at hoff
    have hA : ∀ d, d + 4 ≤ F → sa w.sp d = State.addr w.sp + BitVec.ofNat 64 d := fun d hd =>
      sa_eq (by omega_using [hfit, hd])
    have hin : InRegions w.wr (sa w.sp off) 4 := ⟨_, hw, by
      rw [hA off (by omega_using [hoff])]; exact Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hF,
          hoff])⟩
    have hsep : ∀ d e, d + 4 ≤ e ∨ e + 4 ≤ d → d + 4 ≤ F → e + 4 ≤ F →
        Mem.Sep (sa w.sp d) (32 / 8) (sa w.sp e) (32 / 8) := fun d e h hd he => by
      rw [hA d hd, hA e he]; exact Offset.sep _ h (by omega_using [hd, hF]) (by omega_using [he, hF])
    have h1 : execBlock isa [.adrSym .lr n, .str .lr .r12 off] w = some (stored w n off, [.addr (sa w.sp off)]) := by
      have ho : off < 4096 := by omega_using [hoff, hF]
      simp only [execBlock, isa, exec, ho, ite_true, Option.map_some, addrs, State.store32]
      simp [State.setReg, h12, hin, stored]
    obtain ⟨w', e, hsp, hrd, hwr, hsy, hg, hf, hk, hv⟩ := store_run hF ns (off + 4) (stored w n off)
      ((stored_gpr w n off (by decide)).trans h12)
      (by omega_using [hoff]) hfit hw
    change w'.sp = w.sp at hsp
    change Frame [⟨State.addr w.sp, F⟩] (w.mem.writeW (sa w.sp off) (w.syms n)) w'.mem at hf
    change ∀ d, d + 4 ≤ off + 4 ∨ off + 4 + 4 * ns.length ≤ d → d + 4 ≤ F → w'.mem.readW (sa w.sp d) 32 =
      (w.mem.writeW (sa w.sp off) (w.syms n)).readW (sa w.sp d) 32 at hk
    refine ⟨w', ?_, hsp, hrd, hwr, hsy, fun r hr => (hg r hr).trans (stored_gpr w n off hr), ?_, fun d hd hdF => ?_,
      fun p hp => ?_⟩
    · show execBlock isa ([.adrSym .lr n, .str .lr .r12 off] ++ storeSlots (slotsFrom (off + 4) ns)) w = _
      rw [execBlock_append, h1]
      simp only [Option.bind_some, e, Option.map_some]
      rfl
    · refine ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_).trans hf
      rw [hA off (by omega_using [hoff])]
      exact Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hF, hoff])
    · simp only [List.length_cons] at hd
      rw [hk d (by omega_using [hd]) hdF]
      exact Mem.readW_writeW_sep (hsep _ _ (by omega_using [hd]) hdF (by omega_using [hoff])) (by decide)
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [hk off (.inl (Nat.le_refl _)) (by omega_using [hoff])]
        exact Mem.readW_writeW_self32 _ _ _
      · exact hv p hp

/-- What the setup leaks: addresses in the frame, and those of the stack arguments. -/
def setupTrace (F m : Nat) (off : Nat) (names : List String) (e : BitVec 32) : List Leak :=
  .addr (sa e (F - 4)) :: (copyTrace F e m ++ storeTrace e off names)

/-- The frame's setup from `s`, whose `m` stack argument slots are readable: `w` has them at its stack pointer, the
functions' addresses in their slots and the return address at the top. -/
structure Entered (F m off : Nat) (names : List String) (s w : State) : Prop where
  moved : Moved F m s w
  rd : w.rd = s.rd
  wr : w.wr = ⟨State.addr w.sp, F⟩ :: s.wr
  gpr : ∀ r, r ≠ .r12 → r ≠ .lr → w.gpr r = s.gpr r
  slots : ∀ p ∈ slotsFrom off names, w.mem.readW (sa w.sp p.2) 32 = w.syms p.1
  link : w.mem.readW (sa w.sp (F - 4)) 32 = s.gpr .lr

theorem setup_run {F m off : Nat} {names : List String} {s : State} (hF : F + 4 * m ≤ 4096)
    (hm : 4 * m ≤ off) (hoff : off + 4 * names.length + 4 ≤ F) (h8 : F % 8 = 0)
    (hd : F ≤ s.sp.toNat) (hf : s.sp.toNat + 4 * m ≤ 2 ^ 32) (hargs : m ≠ 0 → argsAt s.sp m ∈ s.rd) :
    ∃ w, execBlock isa (slotSetup F m (slotsFrom off names)) (allocated F s) =
        some (w, setupTrace F m off names (s.sp - BitVec.ofNat 32 F)) ∧ Entered F m off names s w := by
  have hl := s.sp.isLt
  obtain ⟨q, rfl⟩ : ∃ q, F = 4 * q + 8 := ⟨F / 4 - 2, by omega⟩
  generalize hB : 4 * q + 8 = F at *
  have hB4 : F - 4 = 4 * q + 4 := by omega_using [hB]
  have hn := sub_toNat' hd
  generalize he : s.sp - BitVec.ofNat 32 F = e at *
  have hA : ∀ d, d + 4 ≤ F → sa e d = State.addr e + BitVec.ofNat 64 d := fun d hd' =>
    sa_eq (by omega_using [hn, hd, hl, hd'])
  have hsp : (allocated F s).sp = e := he
  have hwr : (allocated F s).wr = ⟨State.addr e, F⟩ :: s.wr := by rw [← he]; rfl
  have hin : ∀ d, d + 4 ≤ F → InRegions (allocated F s).wr (sa e d) 4 := fun d hd' => ⟨⟨State.addr e, F⟩, by
    rw [hwr]; exact List.mem_cons_self .., by
    rw [hA d hd']; exact Offset.contains_base _ hd' (by omega_using [hF, hd'])⟩
  have hsep : ∀ d e', d + 4 ≤ e' ∨ e' + 4 ≤ d → d + 4 ≤ F → e' + 4 ≤ F →
      Mem.Sep (sa e d) (32 / 8) (sa e e') (32 / 8) := fun d e' h hd' he' => by
    rw [hA d hd', hA e' he']; exact Offset.sep _ h (by omega_using [hd', hF]) (by omega_using [he', hF])
  -- `lr`.
  have h1 := head_run (u := allocated F s) (m := q) (by omega_using [hB, hF])
    (by rw [hsp]; exact hin _ (by omega_using [hB]))
  rw [hsp] at h1
  generalize hw₁ : savedState q (allocated F s) = w₁ at *
  have s1 : w₁.sp = e := by rw [← hw₁]; exact hsp
  have r1 : w₁.rd = s.rd := by rw [← hw₁]; rfl
  have p1 : w₁.wr = ⟨State.addr e, F⟩ :: s.wr := by rw [← hw₁]; exact hwr
  have y1 : w₁.syms = s.syms := by rw [← hw₁]; rfl
  have g1 : ∀ r, r ≠ .r12 → w₁.gpr r = s.gpr r := fun r hr => by
    rw [← hw₁, savedState_gpr _ _ hr, allocated_gpr _ _ hr]
  have t1 : w₁.gpr .r12 = e := by rw [← hw₁, savedState_r12]; exact hsp
  have m1 : w₁.mem = s.mem.writeW (sa e (F - 4)) (s.gpr .lr) := by
    rw [← hw₁, hB4, ← hsp]
    show s.mem.writeW _ ((allocated F s).gpr .lr) = _
    rw [allocated_gpr _ _ (by decide)]
  have f1 : Frame [⟨State.addr e, F⟩] s.mem w₁.mem := by
    rw [m1]
    refine (Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_
    rw [hA _ (by omega_using [hB])]; exact Offset.contains_base _ (by omega_using [hB]) (by omega_using [hF, hB])
  -- The copies.
  have hsrc : ∀ i, i < m → sa e (F + 4 * i) = stackArgAddr s i := fun i _ => by
    rw [stackArgAddr, sa, ← he, drop_add]
  have hco := copies_run (bytes := F) (w := w₁) (t1.trans s1.symm) m hF
    (fun j hj => ⟨argsAt s.sp m, List.mem_append_left _ (by rw [r1]; exact hargs (by omega_using [hj])), by
      rw [s1, hsrc j hj, stackArgAddr, addr_add (by omega_using [hf, hj]), argsAt]
      exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hF, hj])⟩)
    (fun j hj => by rw [s1, p1, ← hwr]; exact hin _ (by omega_using [hj, hm, hoff]))
  obtain ⟨f2, v2⟩ := copiedState_mem (bytes := F) (w := w₁) m (by rw [s1, hn]; omega_using [hd, hf])
    (by omega_using [hm, hoff])
  rw [s1] at hco f2 v2
  generalize hw₂ : copiedState F w₁ m = w₂ at *
  have s2 : w₂.sp = e := by rw [← hw₂, copiedState_sp, s1]
  have r2 : w₂.rd = s.rd := by rw [← hw₂, copiedState_rd, r1]
  have p2 : w₂.wr = ⟨State.addr e, F⟩ :: s.wr := by rw [← hw₂, copiedState_wr, p1]
  have y2 : w₂.syms = s.syms := by rw [← hw₂, (copiedState_keep F w₁ m).1, y1]
  have g2 : ∀ r, r ≠ .lr → w₂.gpr r = w₁.gpr r := fun r hr => by rw [← hw₂, copiedState_gpr _ _ hr]
  have f2' : Frame [⟨State.addr e, F⟩] w₁.mem w₂.mem := Frame.sub f2 fun r hr =>
    ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega_using [hm, hoff])⟩
  -- The addresses.
  obtain ⟨w, e3, s3, r3, p3, y3, g3, f3, k3, v3⟩ := store_run (F := F) (by omega_using [hF]) names off w₂
    (by rw [g2 _ (by decide), t1, s2]) (by omega_using [hoff]) (by rw [s2, hn]; omega_using [hd, hl])
    (by rw [s2, p2]; exact List.mem_cons_self ..)
  rw [s2] at e3 s3 f3 k3 v3
  have hfr := (f1.trans f2').trans f3
  refine ⟨w, ?_, ⟨by rw [s3, he], hd, fun r hr => ?_, fun i hi => ?_, fun x hx => ?_, y3.trans y2⟩, r3.trans r2,
    by rw [p3, p2, s3], fun r h h' => by rw [g3 r h', g2 r h', g1 r h], fun p hp => by rw [s3, v3 p hp, y3], ?_⟩
  · rw [slotSetup, execBlock_append, hB4, h1]
    simp only [Option.bind_some]
    rw [execBlock_append, hco]
    simp only [Option.bind_some, e3, Option.map_some, setupTrace, hB4]
    rfl
  · have h : r ≠ .lr := by rintro rfl; revert hr; decide
    have h' : r ≠ .r12 := by rintro rfl; revert hr; decide
    rw [g3 r h, g2 r h, g1 r h']
  · have h4 := k3 (4 * i) (.inl (by omega_using [hi, hm])) (by omega_using [hi, hm, hoff])
    rw [stackArg, stackArgAddr, s3]
    refine h4.trans ((v2 i hi).trans ?_)
    rw [hsrc i hi, stackArg]
    refine f1.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rw [List.mem_singleton.mp hr, stackArgAddr, addr_add (by omega_using [hf, hi]), ← he, addr_sub' hd]
    exact Offset.disjoint_below _ (by omega_using [hf, hi, hd])
  · refine hfr x fun r hr hc => hx ?_
    rw [List.mem_singleton.mp hr, ← he] at hc; exact hc
  · rw [s3, k3 (F - 4) (.inr (by omega_using [hoff, hB])) (by omega_using [hB])]
    refine (f2.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)).trans
      (by rw [m1]; exact Mem.readW_writeW_self32 _ _ _)
    rw [List.mem_singleton.mp hr, hA _ (by omega_using [hB])]
    exact Offset.disjoint_base _ (by omega_using [hm, hoff]) (by omega_using [hF])

/-! ## The run -/

/-- What the frame needs: room for the copies of `m` stack argument slots below `off`, for a slot for each of `names`
from there and for the return address on top. -/
def slotFrameOk (F m off : Nat) (names : List String) : Bool :=
  decide (F < 256) && decide (4 * m ≤ off) && decide (off + 4 * names.length + 4 ≤ F) && decide (F % 8 = 0) &&
    decide (F + 4 * m ≤ 4096)

theorem slotFrameOk_iff {F m off : Nat} {names : List String} : slotFrameOk F m off names = true ↔
    F < 256 ∧ 4 * m ≤ off ∧ off + 4 * names.length + 4 ≤ F ∧ F % 8 = 0 ∧ F + 4 * m ≤ 4096 := by
  simp only [slotFrameOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

section
variable {A : Abi isa} {sig : Sig} {j m : Nat} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
  {F off : Nat} {names : List String}

local notation "K" => fun n => sig.contract A pre post wa n leak

/-- The state the shared body runs from: the callee's of `w`, with the permissions of its contract and the slots. -/
def slotSt (F m j off : Nat) (names : List String) (s w : State) : State :=
  w.callEntry.withRegions (movedRd j m F s ++ slotRegs (slotsFrom off names) w.callEntry) s.wr

/-- `k` from states that have room for each slot of `ns` where `c` runs. -/
def roomy (c : Prog isa) (ns : List (String × Nat)) (k : Contract isa) : Contract isa :=
  { k with pre := fun s => k.pre s ∧ ∀ p ∈ ns, SlotRoom c p.2 s }

theorem slotFrame_run (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak) {c : Prog isa}
    {name : String} {n : Nat} (hv : Verified target c (K n)) (hc : armStack c ≤ n) (hnF : n + F ≤ 4096)
    (hF : slotFrameOk F m off names = true) {s : State} (hs : (K (n + F)).pre s) :
    ∃ w t u, Entered F m off names s w ∧ MovedTo j F m s (w.callEntry.withRegions (movedRd j m F s) s.wr) ∧
      (Contract.slots (slotsFrom off names) (roomy c (slotsFrom off names) (K n))).pre (slotSt F m j off names s w) ∧
      (∃ σ', Exec isa (Code.viaSlotsAt (slotsFrom off names) c) (slotSt F m j off names s w) t σ') ∧
      Exec isa (slotFrame F m (slotsFrom off names) name c) s
        (setupTrace F m off names (s.sp - BitVec.ofNat 32 F) ++ (t ++ ([.addr (sa (s.sp - BitVec.ofNat 32 F) (F -
            4))] : List Leak))) u ∧
      abiPreserved s u ∧ (K (n + F)).post s u := by
  obtain ⟨hF1, hm, hoff, h8, hF2⟩ := slotFrameOk_iff.mp hF
  have hF0 : 0 < F := by omega_using [hoff]
  obtain ⟨hd, hf⟩ := h.room hs
  have hl := s.sp.isLt
  have hn := sub_toNat' (k := F) (sp := s.sp) (by omega_using [hd])
  have hdF : F ≤ s.sp.toNat := by omega_using [hd]
  have hbel := below_reserved (s := s) (n := n + F) (by omega_using [hF0]) hd
  obtain ⟨w, hset, E⟩ := setup_run hF2 hm hoff h8 hdF hf (args_mem h hs)
  have hsp := E.moved.sp
  have hA : ∀ d, d + 4 ≤ F → sa w.sp d = State.addr w.sp + BitVec.ofNat 64 d := fun d hd' =>
    sa_eq (by rw [hsp, hn]; omega_using [hd, hl, hd'])
  have hbase : (⟨State.addr w.sp, F⟩ : Region) = belowA s.sp F := by rw [hsp]
  have hsub : ∀ d, d + 4 ≤ F → Region.Sub ⟨sa w.sp d, 4⟩ (belowA s.sp F) := fun d hd' => by
    rw [← hbase, hA d hd']; exact Offset.sub_base _ hd'
  have hdis : ∀ d, d + 4 ≤ F → ∀ r ∈ s.wr, (⟨sa w.sp d, 4⟩ : Region).Disjoint r := fun d hd' r hr =>
    (wr_out h hs r hr _ hbel).sub_left fun x hx => belowA_sub (by omega_using []) hd x (hsub d hd' x hx)
  -- The body's state.
  have hM : MovedTo j F m s (w.callEntry.withRegions (movedRd j m F s) s.wr) :=
    ⟨⟨hsp, hdF, fun r hr => (State.callEntry_gpr w (by revert hr; revert r; decide)).trans (E.moved.regs r hr),
        E.moved.args,
      E.moved.mem, E.moved.syms⟩, rfl, rfl⟩
  have hp0 := contract_pre_moved (n := n) h hloc hF0 (by omega_using [hm, hoff]) hs hM
  have hsl : ∀ p ∈ slotsFrom off names, p.2 + 4 ≤ F := fun p hp => by
    have := (mem_slotsFrom hp).2.1; omega_using [this, hoff]
  have hroom : ∀ p ∈ slotsFrom off names, SlotRoom c p.2 (w.callEntry.withRegions (movedRd j m F s) s.wr) := fun p hp => by
    have hq := hsl p hp
    refine ⟨by omega_using [hq, hc, hnF], .inr ?_⟩
    show armStack c ≤ w.sp.toNat ∧ w.sp.toNat + p.2 + 4 ≤ 2 ^ 32
    rw [hsp, hn]
    omega_using [hq, hc, hd, hl]
  have hpre := slots_pre (k := roomy c (slotsFrom off names) (K n)) (s := w.callEntry) ⟨hp0, hroom⟩
    (slotsFrom off names) fun p hp => ⟨E.slots p hp, fun r hr => hdis _ (hsl p hp) r hr⟩
  obtain ⟨t, σ', he, habi, hpost⟩ := Exec.viaSlotsAt_ok (k := roomy c (slotsFrom off names) (K n)) (r := .r12) (fun p hp s hs => hs.2 p hp)
    (fun s hs => hv.1 s hs.1) (by decide) _ hpre
  -- The call.
  have hcovW : Covers s.wr w.callEntry.wr := Covers.of_mem fun r hr => by
    rw [State.callEntry_wr, E.wr]; exact List.mem_cons_of_mem _ hr
  have hfr : (⟨State.addr w.sp, F⟩ : Region) ∈ w.callEntry.rd ++ w.callEntry.wr :=
    List.mem_append_right _ (by rw [State.callEntry_wr, E.wr]; exact List.mem_cons_self ..)
  have hcovR : Covers (movedRd j m F s ++ slotRegs (slotsFrom off names) w.callEntry) (w.callEntry.rd ++
      w.callEntry.wr) := by
    refine Covers.of_sub fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · rcases mem_movedRd hr with hr | ⟨-, rfl⟩
      · exact ⟨r, List.mem_append_left _ (by rw [State.callEntry_rd, E.rd]; exact hr), 0, (BitVec.add_zero _).symm, by
          rw [Nat.zero_add]⟩
      · exact ⟨_, hfr, 0, by rw [hsp]; exact (BitVec.add_zero _).symm, by
          show 0 + 4 * m ≤ F; omega_using [hm, hoff]⟩
    · simp only [slotRegs, List.mem_reverse, List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      exact ⟨_, hfr, p.2, hA _ (hsl p hp), hsl p hp⟩
  have he' := Exec.widen he (Covers.append_left hcovR (Covers.right hcovW)) hcovW
  rw [State.withRegions_withRegions, State.withRegions_self] at he'
  generalize hσ : σ'.withRegions w.callEntry.rd w.callEntry.wr = v at he'
  obtain ⟨vrd, vwr, vsp⟩ := Exec.rdwr he'
  have hret : isa.ret w.callEntry v = some v := by
    have h := habi.1 .lr (by decide)
    rw [show σ'.gpr = v.gpr by rw [← hσ]; rfl] at h
    exact ite_eq_left h
  have hcall := Exec.call (name := name) (call_callEntry w) he' hret
  -- The body changes memory only within the caller's buffers and below its stack pointer.
  have hda : armStack c ≤ w.sp.toNat := by rw [hsp, hn]; omega_using [hc, hd]
  have hmem : Frame (s.wr ++ [belowA w.sp (armStack c)]) w.mem v.mem := by
    have f := Exec.frameSp he (by rw [Scrub.armStack_viaSlotsAt]; exact hda)
    rw [Scrub.armStack_viaSlotsAt] at f
    rw [← hσ]; exact f
  have hlr : v.mem.readW (sa v.sp (F - 4)) 32 = s.gpr .lr := by
    rw [vsp]
    refine (hmem.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)).trans E.link
    rcases List.mem_append.mp hr with hr | hr
    · exact hdis (F - 4) (by omega_using [hoff]) r hr
    · rw [List.mem_singleton.mp hr, State.callEntry_sp, hA _ (by omega_using [hoff]), belowA, addr_sub' hda]
      exact Offset.disjoint_below _ (by omega_using [hda, hF1, w.sp.isLt])
  have hin : InRegions (v.rd ++ v.wr) (sa v.sp (F - 4)) 4 := ⟨⟨State.addr w.sp, F⟩, by rw [vrd, vwr]; exact hfr, by
    rw [vsp, State.callEntry_sp, hA _ (by omega_using [hoff])]
    exact Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hF1])⟩
  have hld : execBlock isa [Instr.ldrSp .lr (F - 4)] v =
      some (v.setReg .lr (s.gpr .lr), [.addr (sa (s.sp - BitVec.ofNat 32 F) (F - 4))]) := by
    simp only [execBlock, isa, exec, show F - 4 < 4096 by omega_using [hF1], ite_true, State.load32, hin,
      Option.map_some, addrs, List.map_cons, List.map_nil, List.append_nil, hlr]
    rw [vsp, State.callEntry_sp, hsp]
  -- The frame.
  have henc : encodable (BitVec.ofNat 32 F) = true := encodable_lt256 _ hF1
  have hpush : isa.push (.alloc F) s = some (allocated F s) := by
    simp only [isa, push, hF0, show F ≤ frameMax by unfold frameMax; omega_using [hF1], h8, henc, hdF, and_self, ite_true]
    rfl
  have hwr : v.wr = (allocated F s).wr := by
    rw [vwr, State.callEntry_wr, E.wr, hsp]; rfl
  have hpop : isa.pop (.free F) (allocated F s) (v.setReg .lr (s.gpr .lr)) =
      some (unframed F (v.setReg .lr (s.gpr .lr))) := by
    simp only [isa, pop]
    exact ite_eq_left ⟨hF0, by unfold frameMax; omega_using [hF1], h8, henc, vsp.trans hsp, hwr, rfl⟩
  have hex := Exec.frame hpush (Exec.seq (Exec.block hset) (Exec.seq hcall (Exec.block hld))) hpop
  have hus : (unframed F (v.setReg .lr (s.gpr .lr))).sp = s.sp := by
    show v.sp + BitVec.ofNat 32 F = s.sp
    rw [vsp, State.callEntry_sp, hsp, BitVec.sub_add_cancel]
  refine ⟨w, t, _, E, hM, hpre, ⟨σ', he⟩, ?_, ⟨fun r hr => ?_, hus⟩, ?_⟩
  · refine cast (congrArg (fun T => Exec isa _ s T _) ?_) hex
    show ([] ++ (_ ++ (([] ++ t ++ []) ++ _))) ++ [] = _
    simp only [List.nil_append, List.append_nil]
  · show (v.setReg .lr (s.gpr .lr)).gpr r = s.gpr r
    by_cases hlr' : r = .lr
    · rw [hlr', RegUpd.gpr_setReg_self]
    · have h12 := ne_r12_of_preserved hr
      rw [RegUpd.gpr_setReg_of_ne _ _ hlr', ← hσ]
      refine (habi.1 r hr).trans ((State.callEntry_gpr w ?_).trans (E.gpr r h12 hlr'))
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h12, hlr'⟩
  · have hσ' : σ' = v.withRegions (movedRd j m F s ++ slotRegs (slotsFrom off names) w.callEntry) s.wr := by
      obtain ⟨a, b, -⟩ := Exec.rdwr he
      rw [← hσ, State.withRegions_withRegions]
      change σ'.rd = movedRd j m F s ++ slotRegs (slotsFrom off names) w.callEntry at a
      change σ'.wr = s.wr at b
      rw [← a, ← b]; rfl
    rw [hσ'] at hpost
    have hq := slots_post _ hpost
    have := contract_post_moved (n := n) (s' := unframed F (v.setReg .lr (s.gpr .lr))) h hloc hF0
      (by omega_using [hm, hoff]) hs hM hq
      (show (v.setReg .lr (s.gpr .lr)).gpr .r0 = v.gpr .r0 from RegUpd.gpr_setReg_of_ne _ _ (by decide))
      (show (v.setReg .lr (s.gpr .lr)).gpr .r1 = v.gpr .r1 from RegUpd.gpr_setReg_of_ne _ _ (by decide))
      fun b hb x hx => by
        show lose v.mem (State.addr v.sp) F v.unknowns x = v.mem x
        refine lose_frame _ _ _ _ x fun r hr hc => ?_
        rw [List.mem_singleton.mp hr, vsp, State.callEntry_sp, hbase] at hc
        exact h.out (n := n) (d := F) hs hF0 b hb x (belowA_sub (by omega_using []) hd x hc) hx
    exact this

/-- **Code that meets a contract does so called from a frame that holds the addresses of functions
it calls** (`Impl.Arm.slotFrame`), with the frame's `F` bytes of stack more, if those addresses are public. -/
theorem _root_.VG.Verified.slotFrame {fns : List String} (hA : FrameAbi A sig j m fns)
    (hloc : EntryLocal A.ptrBits sig pre post leak) {c : Prog isa} {name : String} {n : Nat}
    (hv : Verified target c (K n)) (hc : armStack c ≤ n) (hnF : n + F ≤ 4096)
    (hi : VG.Proof.Arm.Code.icallFree c = true) (hF : slotFrameOk F m off names = true)
    (hn : ∀ n ∈ names, n ∈ fns) (hsat : ∃ s, (K (n + F)).pre s) :
    Verified target (slotFrame F m (slotsFrom off names) name c) (K (n + F)) := by
  have h := hA.move
  refine ⟨fun s hs => ?_, fun s₁ s₂ T₁ T₂ v₁ v₂ hs₁ hs₂ hpub x₁ x₂ => ?_, hsat⟩
  · obtain ⟨w, t, u, -, -, -, -, hu, ha, hq⟩ := slotFrame_run h hloc (name := name) hv hc hnF hF hs
    exact ⟨_, u, hu, ha, hq⟩
  · obtain ⟨hF1, hm, hoff, -, -⟩ := slotFrameOk_iff.mp hF
    have hF0 : 0 < F := by omega_using [hoff]
    obtain ⟨w₁, t₁, u₁, E₁, m₁, p₁, ⟨_, e₁⟩, y₁, -⟩ := slotFrame_run h hloc (name := name) hv hc hnF hF hs₁
    obtain ⟨w₂, t₂, u₂, E₂, m₂, p₂, ⟨_, e₂⟩, y₂, -⟩ := slotFrame_run h hloc (name := name) hv hc hnF hF hs₂
    have hA' := (h.pub_iff.mp hpub).1.1
    have hp0 := contract_pub_moved (n := n) h hloc hF0 hs₁ hs₂ m₁.st m₂.st hpub
    have hsy : ∀ p ∈ slotsFrom off names, w₁.callEntry.syms p.1 = w₂.callEntry.syms p.1 := fun p hp => by
      have := hA.fns _ _ hA' p.1 (hn _ (mem_slotsFrom hp).2.2)
      have e : s₁.syms p.1 = s₂.syms p.1 := by
        have := congrArg (BitVec.setWidth 32) this
        simpa only [isa, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq] using this
      exact E₁.moved.syms ▸ E₂.moved.syms ▸ e
    have hsp : s₁.sp = s₂.sp := h.scr.pub _ _ hA'
    have ht := ConstantTime.viaSlotsAt (k := roomy c (slotsFrom off names) (K n)) (r := .r12)
      (Code.singleICalls_of_icallFree hi) (fun p hp s hs => hs.2 p hp) (fun s hs => hv.1 s hs.1)
      (fun _ _ _ _ _ _ a b => hv.2.1 _ _ _ _ _ _ a.1 b.1) (fun a b hab => h.scr.pub _ _ (h.pub_iff.mp (show ((K) n).pub a b from hab)).1.1) (by decide)
      _ _ _ _ _ _ p₁ p₂ (slots_pub' (k := roomy c (slotsFrom off names) (K n)) hp0 _ hsy) e₁ e₂
    rw [(Exec.det x₁ y₁).1, (Exec.det x₂ y₂).1, ht, hsp]

/-- Code that meets a contract meets it with functions' addresses public. -/
theorem _root_.VG.Verified.withFns {n : Nat} (f : String) (fs : List String) {c : Prog isa}
    (hv : Verified target c (K n)) : Verified target c (sig.contract (A.withFns (f :: fs)) pre post wa n leak) := by
  refine ⟨hv.1, fun s₁ s₂ T₁ T₂ v₁ v₂ hs₁ hs₂ hp => hv.2.1 _ _ _ _ _ _ hs₁ hs₂ ?_, hv.2.2⟩
  simp only [Sig.contract, Abi.withFns] at hp ⊢
  split at hp
  · exact hp
  · cases leak with
    | none => exact ⟨hp.1.1, hp.2⟩
    | some g => exact ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩

/-- `Verified.slotFrame` of code without frames. -/
theorem _root_.VG.Verified.slotFrameFlat {fns : List String} (hA : FrameAbi A sig j m fns)
    (hloc : EntryLocal A.ptrBits sig pre post leak) {c : Prog isa} {name : String} (hv : Verified target c (K 0))
    (hc : c.noFrames = true) (hi : VG.Proof.Arm.Code.icallFree c = true) (hF : slotFrameOk F m off names = true)
    (hn : ∀ n ∈ names, n ∈ fns) (hsat : ∃ s, (K F).pre s) :
    Verified target (slotFrame F m (slotsFrom off names) name c) (K F) := by
  have h := hv.slotFrame (name := name) hA hloc (Nat.le_of_eq (armStack_noFrames hc))
    (by have := (slotFrameOk_iff.mp hF).1; omega) hi hF hn (by rwa [Nat.zero_add])
  rwa [Nat.zero_add] at h

end

/-! ## What the cleanup and the frame record need of the code -/

theorem armStack_slotFrame {F m : Nat} {ns : List (String × Nat)} {name : String} {c : Prog isa} :
    armStack (slotFrame F m ns name c) = armStack c + F := by
  simp only [slotFrame, armStack, Scrub.armStack_viaSlotsAt, Nat.zero_max, Nat.max_zero]

theorem inames_slotFrame {F m off : Nat} {names : List String} {name : String} {c : Prog isa} (hc : inames c = []) :
    ∀ n ∈ inames (slotFrame F m (slotsFrom off names) name c), n ∈ names := by
  intro n hn
  simp only [slotFrame, inames, List.nil_append, List.append_nil] at hn
  rcases Scrub.inames_viaSlotsAt_sub n hn with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact (mem_slotsFrom hp).2.2
  · rw [hc] at h; cases h

theorem fpOk_ite {cd : Cond} {a b : Prog isa} : fpOk (.ite cd a b) = (fpOk a && fpOk b) := rfl

theorem fpOk_viaSlotAt {n : String} {off : Nat} {c : Prog isa} (h : fpOk c = true) :
    fpOk (Code.viaSlotAt n off c) = true := by
  induction c generalizing off with
  | call m b ih =>
    simp only [Code.viaSlotAt]
    split
    · have hb : fpOk (.icall (.blx .r12) n (Code.viaSlotAt n off b) (.block [])) =
        (true && fpOk (Code.viaSlotAt n off b) && true) := rfl
      rw [callSlot, fpOk_seq, callReg, Code.icalls, Code.icalls, hb, ih h]; rfl
    · exact ih h
  | seq _ _ h₁ h₂ =>
    rw [fpOk_seq, Bool.and_eq_true] at h
    rw [Code.viaSlotAt, fpOk_seq, h₁ h.1, h₂ h.2]; rfl
  | ite _ _ _ h₁ h₂ =>
    rw [fpOk_ite, Bool.and_eq_true] at h
    rw [Code.viaSlotAt, fpOk_ite, h₁ h.1, h₂ h.2]; rfl
  | loop _ _ ih => exact ih h
  | frame _ _ _ ih =>
    rw [fpOk_frame, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Code.viaSlotAt, fpOk_frame, h.1.1, h.2]
    split
    · rw [ih h.1.2]; rfl
    · rw [h.1.2]; rfl
  | _ => exact h

theorem fpOk_viaSlotsAt {c : Prog isa} (h : fpOk c = true) :
    ∀ ns : List (String × Nat), fpOk (Code.viaSlotsAt ns c) = true
  | [] => h
  | _ :: ns => fpOk_viaSlotAt (fpOk_viaSlotsAt h ns)

theorem fpOk_renameCalls (f : String → String) {c : Prog isa} (h : fpOk c = true) :
    fpOk (Code.renameCalls f c) = true := by
  induction c with
  | loop _ _ ih => exact ih h
  | call _ _ ih =>
    simp only [Code.renameCalls]; split
    · exact h
    · exact ih h
  | seq _ _ h₁ h₂ =>
    rw [fpOk_seq, Bool.and_eq_true] at h
    rw [Code.renameCalls, fpOk_seq, h₁ h.1, h₂ h.2]; rfl
  | ite _ _ _ h₁ h₂ =>
    rw [fpOk_ite, Bool.and_eq_true] at h
    rw [Code.renameCalls, fpOk_ite, h₁ h.1, h₂ h.2]; rfl
  | frame _ _ _ ih =>
    rw [fpOk_frame, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Code.renameCalls, fpOk_frame, h.1.1, h.2, ih h.1.2]; rfl
  | _ => exact h

theorem storeSlots_fpOk : ∀ (ns : List (String × Nat)), ∀ i ∈ storeSlots ns, i.leavesFpK = true
  | [], _, h => nomatch h
  | (n, off) :: ns, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact storeSlots_fpOk ns i h

theorem fpOk_slotFrame {F m : Nat} {ns : List (String × Nat)} {name : String} {c : Prog isa} (h : fpOk c = true) :
    fpOk (slotFrame F m ns name c) = true := by
  have hs : fpOk (.block (slotSetup F m ns)) = true := fpOk_block fun i hi => by
    simp only [slotSetup, copyArg, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) | ⟨_, -, rfl | rfl⟩ | hi
    · rfl
    · rfl
    · rfl
    · rfl
    · exact storeSlots_fpOk ns i hi
  have hc := fpOk_viaSlotsAt h ns
  rw [slotFrame, fpOk_frame, fpOk_seq, fpOk_seq, hs, show fpOk (.call name _) = true from hc]
  rfl

theorem flat_renameCalls (f : String → String) {c : Prog isa} (h : flat c = true) :
    flat (Code.renameCalls f c) = true := by
  induction c with
  | loop _ _ ih => exact ih h
  | call _ _ ih =>
    simp only [Code.renameCalls]; split
    · exact h
    · exact ih h
  | seq _ _ h₁ h₂ | ite _ _ _ h₁ h₂ =>
    simp only [Code.renameCalls, flat, Bool.and_eq_true] at h ⊢
    exact ⟨h₁ h.1, h₂ h.2⟩
  | _ => exact h

/-- What the frame of slots needs of flat code. -/
theorem flat_icallFree {c : Prog isa} (h : flat c = true) : VG.Proof.Arm.Code.icallFree c = true := by
  induction c with
  | block _ => rfl
  | call _ _ ih | loop _ _ ih => exact ih h
  | seq _ _ h₁ h₂ | ite _ _ _ h₁ h₂ =>
    simp only [flat, VG.Proof.Arm.Code.icallFree, Bool.and_eq_true] at h ⊢
    exact ⟨h₁ h.1, h₂ h.2⟩
  | _ => cases h

theorem flat_fpOk {c : Prog isa} (h : flat c = true) : fpOk c = true := by
  rw [flat_eq, Bool.and_eq_true] at h; exact fpOk_of_calleeOk h.2

/-! ## The theorem a registration binds -/

/-- Making functions' addresses public does not change which stack a state has room for. -/
theorem GrowAbi.fns {A : Abi isa} (h : GrowAbi A) (fns : List String) : GrowAbi (A.withFns fns) := by
  cases fns with
  | nil => exact h
  | cons f fs => exact ⟨h.scr.withFns _, h.wf⟩

theorem postOut_of_entryLocal {A : Abi isa} {sig : Sig} {j m n : Nat} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak) :
    Scrub.PostOut (sig.contract A pre post wa n leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hq hm hr
  obtain ⟨-, hrd, hwr, -, -, -, hp⟩ := h.pre_iff.mp hs
  rw [h.post_iff] at hq ⊢
  rw [show (u'.gpr .r1 ++ u'.gpr .r0).setWidth (sig.retBits A.ptrBits) = _ from hr]
  refine hloc.onExit _ _ _ _ _ (h.args_len s) (fun b hb x hx => (hm x ⟨b.1, ?_, hx⟩).symm) hp hq
  have hb' : b ∈ allRegionsL sig s := List.mem_append_left _ (List.mem_append_left _ hb)
  cases hw : b.2
  · exact List.mem_append_left _ (List.mem_of_mem_take (hrd ▸ List.mem_map.mpr
      ⟨b, List.mem_filter.mpr ⟨hb', by rw [hw]; rfl⟩, rfl⟩))
  · exact List.mem_append_right _ (hwr ▸ List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb', hw⟩, rfl⟩)

/-- `Impl.Arm.shared`: code `c`, whose frames use at most `n` bytes of stack, called as the one body of its variants
from a frame of `F` bytes that holds the addresses of the functions `fns` and copies of its `m` stack argument slots,
with its cleanup and in a frame with a frame record, meets the contract `K` of `F + argDrop m` bytes of stack more,
without secret residue. -/
theorem framedShared {sig : Sig} {A : Abi isa} {j m F n off N rb : Nat} {fns : List String} {c : Prog isa}
    {name : String} {K : Nat → Contract isa} (hl : LocalContract A sig K) (hv : Verified target c (K n))
    (hc : Scrub.CodeOk c n) (hsat : ∃ s, (K N).pre s)
    (hA : FrameAbi A sig j m fns := by arm_frame_abi)
    (hF : slotFrameOk F m off fns = true := by first | decide | rfl)
    (hnF : n + F ≤ 4096 := by decide) (hN : N = n + F + argDrop m := by decide) (hn : Scrub.FrameOk (n + F) := by decide)
    (hM : argFrame m < 256 := by decide)
    (hp : slotsPublic sig m = true := by decide) (hb : sig.retBits A.ptrBits = rb := by rfl) :
    VerifiedScrubbed target (framed m (scrubAll rb (n + F) (shared F m fns name c off))) (K N) rb := by
  subst hb
  obtain ⟨pre, post, wa, leak, hk, hloc⟩ := hl
  have hc' : armStack (Code.renameCalls (sharedName fns) c) ≤ n := by rw [armStack_renameCalls]; exact hc.1
  have hz := inames_of_calleeOk hc.2
  have hi' : VG.Proof.Arm.Code.icallFree (Code.renameCalls (sharedName fns) c) = true := by
    rw [icallFree_renameCalls]; exact Scrub.icallFree_of_inames hz
  have hd : armStack (shared F m fns name c off) ≤ n + F := by
    rw [shared, armStack_slotFrame]; exact Nat.add_le_add_right hc' F
  have hin := inames_slotFrame (F := F) (m := m) (off := off) (names := fns) (name := name)
    (Scrub.inames_icallFree hi')
  refine framedOf ⟨pre, post, wa, leak, hk, hloc⟩ hsat (W := n + F) ?_ hA (Frameable.scrubAll ⟨hd, hin⟩ _) hN hM hp
  rw [hk] at hv hsat ⊢
  have hsat' : ∃ s, (sig.contract A pre post wa (n + F) leak).pre s := by
    obtain ⟨s, hs⟩ := hsat
    rw [hN] at hs
    obtain ⟨h1, -, -, h4⟩ := argFrame_ok m
    exact ⟨_, contract_pre_moved hA.move hloc (by omega) (by omega) hs (movedTo_st hs hA.move)⟩
  have hv' := (hv.renameCalls (sharedName fns)).slotFrame (name := name) hA hloc hc' hnF hi' hF (fun _ h => h) hsat'
  obtain ⟨r1, r2⟩ := Scrub.Verified.scrubAllS hA.move.scr hv' hd
    (fun s₁ s₂ hp n hn => hA.fns _ _ (hA.move.pub_iff.mp hp).1.1 n (hin n hn)) hn rfl
    (postOut_of_entryLocal hA.move hloc)
  exact ⟨r1, r2, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_verified r1 (fpSafe_of_fpOk (Scrub.scrubAll_fpOk _ _
      (fpOk_slotFrame (fpOk_renameCalls _ (fpOk_of_calleeOk hc.2)))))⟩

/-- Flat code `c`, whose shared body `name` is `c` with the functions `names` called by their addresses and the
others renamed by `ρ`: called from a frame that holds the addresses (`slotFrame`), with its cleanup and in a frame with a frame
record, it meets the contract `K` of `argDrop 0` bytes of stack more than the `F` of that frame, without secret
residue. -/
theorem framedSlots {sig : Sig} {A : Abi isa} {j F off N rb : Nat} {names : List String} {c : Prog isa} {name : String}
    {ρ : String → String} {K : Nat → Contract isa} (hl : LocalContract A sig K) (hv : Verified target c (K 0))
    (hs : flat c = true) (hsat : ∃ s, (K N).pre s) (hsat' : ∃ s, (K F).pre s)
    (hA : FrameAbi A sig j 0 names := by arm_frame_abi) (hF : slotFrameOk F 0 off names = true := by decide)
    (hN : N = F + argDrop 0 := by decide) (hn : Scrub.FrameOk F := by decide)
    (hp : slotsPublic sig 0 = true := by decide) (hb : sig.retBits A.ptrBits = rb := by rfl) :
    VerifiedScrubbed target
      (framed 0 (scrubAll rb F (slotFrame F 0 (slotsFrom off names) name (Code.renameCalls ρ c)))) (K N) rb := by
  subst hb
  obtain ⟨pre, post, wa, leak, hk, hloc⟩ := hl
  have hs' := flat_renameCalls ρ hs
  obtain ⟨h1, h2, h3⟩ := flat_facts hs'
  have hd : armStack (slotFrame F 0 (slotsFrom off names) name (Code.renameCalls ρ c)) ≤ F := by
    rw [armStack_slotFrame, h2, Nat.zero_add]
  have hi := inames_slotFrame (F := F) (m := 0) (off := off) (names := names) (name := name) h3
  refine framedOf ⟨pre, post, wa, leak, hk, hloc⟩ hsat (W := F) ?_ hA (Frameable.scrubAll ⟨hd, hi⟩ _) hN (by decide) hp
  rw [hk] at hv hsat' ⊢
  have hv' := (hv.renameCalls ρ).slotFrameFlat (name := name) hA hloc h1 (flat_icallFree hs') hF (fun _ h => h) hsat'
  obtain ⟨r1, r2⟩ := Scrub.Verified.scrubAllS hA.move.scr hv' hd
    (fun s₁ s₂ hp n hn => hA.fns _ _ (hA.move.pub_iff.mp hp).1.1 n (hi n hn)) hn rfl (postOut_of_entryLocal hA.move hloc)
  exact ⟨r1, r2, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_verified r1 (fpSafe_of_fpOk (Scrub.scrubAll_fpOk _ _ (fpOk_slotFrame (flat_fpOk hs'))))⟩

end VG.Arm.Rec
