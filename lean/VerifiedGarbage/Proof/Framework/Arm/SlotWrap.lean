module

public import VerifiedGarbage.Proof.Framework.Arm.SigWrap
public import VerifiedGarbage.Proof.Framework.Arm.ViaSlots
public import VerifiedGarbage.Impl.ICall.ArmSlots
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Arm.CallWipeStack
import VerifiedGarbage.Proof.Rsa.Arm.PrivSetupCT
import VerifiedGarbage.Proof.Bignum.Arm.StackCT

/-!
# A wrapper that leaves its body the addresses of functions in stack slots, on ARMv7

`slotWrap k ns bodyN body` (`Impl/ICall/ArmSlots.lean`) is `sigWrap`
(`SigWrap.lean`) leaving its body the addresses of the functions `ns` in
stack slots, above the `k` words of stack arguments it copies, rather than
one address in `r10`: a body that calls each of them by its slot
(`Code.viaSlotsAt (wrapSlots k ns)`, `ViaSlots.lean`) is the same code for
every implementation of them. If `body` meets a contract that
`Sig.contract` derives, with `stack` bytes of stack, from states that may
also read the slots (`Contract.slots`), then the wrapper meets the same
contract with `stack + 8 + wrapBytes k + slotBytes ns` bytes
(`slotWrap_verified`), as `sigWrap` does, by the same steps: the body's
entry state, without the slots, is the wrapper's moved down the stack
(`moved_of_setupS`).
-/

@[expose] public section

namespace VG.Proof.Arm.SlotWrap

open VG VG.Arm VG.Arm.FrameStack VG.Impl.Arm VG.Proof.Arm.SigWrap

/-! ## The stores of the functions' addresses -/

/-- What the stores of the addresses of `ns` at `sp + j`, … leave: the
registers but `r10`, the regions, `sp` and statics as they were; memory but
those words, which hold the addresses. -/
structure Stored (j : Nat) (ns : List String) (t t' : State) : Prop where
  sp : t'.sp = t.sp
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  syms : t'.syms = t.syms
  gpr : ∀ r, r ≠ .r10 → t'.gpr r = t.gpr r
  frame : Frame [⟨State.addr t.sp + BitVec.ofNat 64 j, 4 * ns.length⟩] t.mem t'.mem
  words : ∀ i (h : i < ns.length),
    t'.mem.readW (State.addr t.sp + BitVec.ofNat 64 (j + 4 * i)) 32 = t.syms ns[i]

/-- The stores of the addresses of `ns` at `sp + j`, …, with `r12 = sp`. -/
theorem store_wp : ∀ (ns : List String) (j : Nat) {t : State} {Q : State → Prop},
    j + 4 * ns.length < 4096 → t.sp.toNat + j + 4 * ns.length ≤ 2 ^ 32 → t.gpr .r12 = t.sp →
    (∀ i, i < ns.length → InRegions t.wr (State.addr t.sp + BitVec.ofNat 64 (j + 4 * i)) 4) →
    (∀ t', Stored j ns t t' → Q t') → WP isa (.block (storeAddrs j ns)) t Q
  | [], j, t, Q, _, _, _, _, hk =>
    WP.block_nil (hk t ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun i h => absurd h (by simp)⟩)
  | n :: ns, j, t, Q, ho, hn, h12, hw, hk => by
    have hsp := t.sp.isLt
    simp only [List.length_cons] at ho hn
    have aD : State.addr ((t.setReg .r10 (t.syms n)).gpr .r12 + BitVec.ofNat 32 j) =
        State.addr t.sp + BitVec.ofNat 64 j := by
      rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), h12]; exact addr_add (by omega)
    refine Steps.WP.cons (s' := t.setReg .r10 (t.syms n)) rfl ?_
    refine Steps.wp_str (by omega) aD (by
      rw [RegUpd.wr_setReg]
      have := hw 0 (by simp)
      rwa [Nat.mul_zero, Nat.add_zero] at this) fun t₁ m₁ => ?_
    rw [RegUpd.gpr_setReg_self, RegUpd.mem_setReg] at m₁
    have hsp₁ : t₁.sp = t.sp := by rw [m₁.sp, RegUpd.sp_setReg]
    refine store_wp ns (j + 4) (t := t₁) (by omega) (by rw [hsp₁]; omega)
      (by rw [m₁.gpr, RegUpd.gpr_setReg_of_ne _ _ (by decide), h12, hsp₁])
      (fun i hi => by
        rw [m₁.wr, RegUpd.wr_setReg, hsp₁, show j + 4 + 4 * i = j + 4 * (i + 1) by omega]
        exact hw (i + 1) (by simp; omega)) fun t' hs => hk t' ?_
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := hs
    rw [hsp₁] at c₆ c₇
    refine ⟨c₁.trans hsp₁, by rw [c₂, m₁.rd, RegUpd.rd_setReg], by rw [c₃, m₁.wr, RegUpd.wr_setReg],
      by rw [c₄, m₁.syms, RegUpd.syms_setReg], fun r hr => ?_, ?_, fun i hi => ?_⟩
    · rw [c₅ r hr, m₁.gpr, RegUpd.gpr_setReg_of_ne _ _ hr]
    · have f₁ : Frame [⟨State.addr t.sp + BitVec.ofNat 64 j, 4 * (ns.length + 1)⟩] t.mem t₁.mem := by
        rw [m₁.mem]
        exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
          have := Offset.contains (State.addr t.sp) (d := j) (n := 32 / 8) (e := j) (k := 4 * (ns.length + 1))
            (Nat.le_refl _) (by omega) (by omega)
          exact this)
      simp only [List.length_cons]
      refine f₁.trans (c₆.sub fun r hr => ?_)
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega) (by omega)⟩
    · cases i with
      | zero =>
        rw [Nat.mul_zero, Nat.add_zero, c₆.readW (r := ⟨State.addr t.sp + BitVec.ofNat 64 j, 4⟩)
          (Region.contains_self _ _) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide),
          m₁.mem, Mem.readW_writeW_self32]
        rfl
      | succ i =>
        simp only [List.length_cons] at hi
        rw [show j + 4 * (i + 1) = j + 4 + 4 * i by omega, c₇ i (by omega), m₁.syms, RegUpd.syms_setReg]
        rfl

/-- The copy keeps `r12`, and leaks only addresses from `sp` and `r12`. -/
private theorem copy_ok (src : Nat) : ∀ (k j : Nat), ∀ i ∈ copyArgs src j k,
    clobbers i .r12 = false ∧ ∀ s t : State, VG.Proof.Rsa.Arm.StackBaseEq s t → addrs i s = addrs i t
  | 0, _, i, hi => by simp [copyArgs] at hi
  | k + 1, j, i, hi => by
    simp only [copyArgs, List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact ⟨rfl, fun s t h => by simp only [addrs, h.1]⟩
    · exact ⟨rfl, fun s t h => by simp only [addrs, h.2]⟩
    · exact copy_ok src k (j + 1) i hi

/-- The stores keep `r12`, and leak only addresses from `r12`. -/
private theorem store_ok : ∀ (ns : List String) (j : Nat), ∀ i ∈ storeAddrs j ns,
    clobbers i .r12 = false ∧ ∀ s t : State, VG.Proof.Rsa.Arm.StackBaseEq s t → addrs i s = addrs i t
  | [], _, i, hi => by simp [storeAddrs] at hi
  | n :: ns, j, i, hi => by
    simp only [storeAddrs, List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact ⟨rfl, fun _ _ _ => rfl⟩
    · exact ⟨rfl, fun s t h => by simp only [addrs, h.2]⟩
    · exact store_ok ns (j + 4) i hi

private theorem setup_ok (k : Nat) (ns : List String) : ∀ i ∈ copyArgs (wrapBytes k + slotBytes ns + 8) 0 k ++
    storeAddrs (wrapBytes k) ns,
    clobbers i .r12 = false ∧ ∀ s t : State, VG.Proof.Rsa.Arm.StackBaseEq s t → addrs i s = addrs i t := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact copy_ok _ k 0 i hi
  · exact store_ok ns _ i hi

/-! ## The wrapper's frames and the body's arguments -/

/-- The bytes of the wrapper's second frame: the stack arguments, then the slots. -/
abbrev wB (k : Nat) (ns : List String) : Nat := wrapBytes k + slotBytes ns

/-- The state after the wrapper's frames, as the code leaves them. -/
abbrev framedS (k : Nat) (ns : List String) (s : State) : State := allocated (wB k ns) (pushed [.r10, .lr] s)

/-- The base of the wrapper's frames, `8 + wB k ns` bytes below `sp`. -/
abbrev baseS (k : Nat) (ns : List String) (s : State) : Addr := State.addr s.sp - BitVec.ofNat 64 (8 + wB k ns)

theorem slotBytes_ge (ns : List String) : 4 * ns.length ≤ slotBytes ns := by unfold slotBytes; omega
theorem slotBytes_mod (ns : List String) : slotBytes ns % 8 = 0 := by unfold slotBytes; omega

/-- What the wrapper leaves for the call of the body, from its entry state
`s`: its frames, the `k` words of stack arguments copied to the stack
pointer, the addresses of `ns` above them, and the registers but `r10`,
`r12` and `lr` as they were. -/
structure SetupS (k : Nat) (ns : List String) (s c : State) : Prop where
  sp : c.sp = (framedS k ns s).sp
  rd : c.rd = s.rd
  wr : c.wr = (framedS k ns s).wr
  syms : c.syms = s.syms
  gpr : ∀ r, r ≠ .r10 → r ≠ .r12 → r ≠ .lr → c.gpr r = s.gpr r
  frame : Frame [belowA s.sp (8 + wB k ns)] s.mem c.mem
  args : ∀ i, i < k → c.mem.readW (State.addr c.sp + BitVec.ofNat 64 (4 * i)) 32 = stackArg s i
  slots : ∀ i (h : i < ns.length),
    c.mem.readW (State.addr c.sp + BitVec.ofNat 64 (wrapBytes k + 4 * i)) 32 = s.syms ns[i]
  slot0 : c.mem.readW (State.addr s.sp - BitVec.ofNat 64 8) 32 = s.gpr .r10
  slot4 : c.mem.readW (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 32 = s.gpr .lr

theorem framedS_sp {k : Nat} {ns : List String} {s : State} :
    (framedS k ns s).sp = s.sp - BitVec.ofNat 32 (8 + wB k ns) := by
  show s.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 (wB k ns) = _
  rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat]

theorem framedS_addr {k : Nat} {ns : List String} {s : State} (h : 8 + wB k ns ≤ s.sp.toNat) :
    State.addr (framedS k ns s).sp = baseS k ns s := by
  rw [framedS_sp, addr_sub' h]

theorem pushS_addr {k : Nat} {ns : List String} {s : State} :
    State.addr s.sp - BitVec.ofNat 64 8 = baseS k ns s + BitVec.ofNat 64 (wB k ns) := by
  rw [Offset.sub_ofNat_eq _ (show 8 ≤ 8 + wB k ns by omega), show 8 + wB k ns - 8 = wB k ns by omega]

theorem argS_addr {k : Nat} {ns : List String} {s : State} (x : Nat) :
    State.addr s.sp + BitVec.ofNat 64 x = baseS k ns s + BitVec.ofNat 64 (8 + wB k ns + x) := by
  rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem framedS_wr_mem {k : Nat} {ns : List String} {s : State} :
    (⟨State.addr (framedS k ns s).sp, wB k ns⟩ : Region) ∈ (framedS k ns s).wr := List.mem_cons_self ..

/-- **The wrapper's setup of the call**: from its frames, the copy of the
stack arguments and the stores of the functions' addresses. -/
theorem setupS_wp {k : Nat} {ns : List String} {s : State} {Q : State → Prop}
    (hroom : 8 + wB k ns ≤ s.sp.toNat) (hT : s.sp.toNat + 4 * k ≤ 2 ^ 32) (hk : wB k ns + 8 + 4 * k < 4096)
    (hin : (⟨State.addr s.sp, 4 * k⟩ : Region) ∈ s.rd) (hq : ∀ c, SetupS k ns s c → Q c) :
    WP isa (.block (slotWrapArgs k ns)) (framedS k ns s) Q := by
  have hW := wrapBytes_ge k
  have hWB : wB k ns = wrapBytes k + slotBytes ns := rfl
  have hSb' := slotBytes_ge ns
  have hW' := wrapBytes_le k
  have hS := slotBytes_ge ns
  have hsp := s.sp.isLt
  have hA := framedS_addr hroom
  have hfs : (framedS k ns s).sp.toNat = s.sp.toNat - (8 + wB k ns) := by rw [framedS_sp, sub_toNat' hroom]
  unfold slotWrapArgs
  refine Steps.wp_addSp (by decide) fun t₀ u₀ => ?_
  rw [BitVec.add_zero] at u₀
  refine copy_wp (src := wrapBytes k + slotBytes ns + 8) k 0 (t := t₀) (is := storeAddrs (wrapBytes k) ns)
    (by omega) (by omega) (by rw [u₀.sp, hfs]; omega) (by rw [u₀.gpr, u₀.sp])
    (fun i _ hi => ⟨_, by rw [u₀.wr]; exact framedS_wr_mem, by
      rw [u₀.sp, hA]; exact Offset.contains_base _ (by omega) (by omega)⟩)
    (fun i _ hi => ⟨_, List.mem_append_left _ (by rw [u₀.rd]; exact hin), by
      rw [u₀.sp, hA, show wrapBytes k + slotBytes ns + 8 + 4 * i = 8 + wB k ns + 4 * i by omega, ← argS_addr]
      exact Offset.contains_base _ (by omega) (by omega)⟩) fun t₁ c₁ => ?_
  obtain ⟨c₁sp, c₁rd, c₁wr, c₁sy, c₁g, c₁f, c₁w⟩ := c₁
  have ht₁ : t₁.sp = (framedS k ns s).sp := by rw [c₁sp, u₀.sp]
  have ht₁A : State.addr t₁.sp = baseS k ns s := by rw [ht₁, hA]
  refine store_wp ns (wrapBytes k) (t := t₁) (by omega) (by rw [ht₁, hfs]; omega)
    (by rw [c₁g .r12 (by decide), u₀.gpr, ← u₀.sp, c₁sp])
    (fun i hi => ⟨_, by rw [c₁wr, u₀.wr]; exact framedS_wr_mem, by
      rw [ht₁]; exact Offset.contains_base _ (by omega) (by omega)⟩) fun t₂ st => hq _ ?_
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ := st
  rw [ht₁A] at d₆ d₇
  rw [u₀.sp, hA] at c₁f c₁w
  have hpf : Frame [belowA s.sp 8] s.mem (framedS k ns s).mem :=
    pushed_frameA (rs := [.r10, .lr]) (s := s) (by show 8 ≤ _; omega)
  have hcf : Frame [⟨baseS k ns s, 4 * k⟩] (framedS k ns s).mem t₁.mem := by
    rw [← u₀.mem]; simpa only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add] using c₁f
  have hsub8 : Region.Sub (belowA s.sp 8) (belowA s.sp (8 + wB k ns)) := by
    rw [belowA_eq (by omega), belowA_eq hroom]; exact Offset.sub_below _ (by omega) (by omega)
  have hsubC : Region.Sub ⟨baseS k ns s, 4 * k⟩ (belowA s.sp (8 + wB k ns)) := by
    rw [belowA_eq hroom]; exact Offset.sub_below _ (Nat.le_refl _) (by omega)
  have hsubS : Region.Sub ⟨baseS k ns s + BitVec.ofNat 64 (wrapBytes k), 4 * ns.length⟩
      (belowA s.sp (8 + wB k ns)) := by
    rw [belowA_eq hroom]; exact Offset.sub_base _ (by omega)
  have hdC : Region.Disjoint ⟨State.addr s.sp - BitVec.ofNat 64 8, 4⟩ ⟨baseS k ns s, 4 * k⟩ := by
    rw [pushS_addr]; exact Offset.disjoint_base _ (by omega) (by omega)
  have hdC4 : Region.Disjoint ⟨State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4, 4⟩ ⟨baseS k ns s, 4 * k⟩ := by
    rw [pushS_addr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact Offset.disjoint_base _ (by omega) (by omega)
  have hdS : Region.Disjoint ⟨State.addr s.sp - BitVec.ofNat 64 8, 4⟩
      ⟨baseS k ns s + BitVec.ofNat 64 (wrapBytes k), 4 * ns.length⟩ := by
    rw [pushS_addr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  have hdS4 : Region.Disjoint ⟨State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4, 4⟩
      ⟨baseS k ns s + BitVec.ofNat 64 (wrapBytes k), 4 * ns.length⟩ := by
    rw [pushS_addr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact Offset.disjoint _ (by omega) (by omega) (by omega)
  have one : ∀ {r : Region} {q : Region}, Region.Disjoint r q → ∀ x ∈ [q], r.Disjoint x := fun h x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact h
  refine ⟨?_, ?_, ?_, ?_, fun r h10 h12 hlr => ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [d₁, ht₁]
  · rw [d₂, c₁rd, u₀.rd]; rfl
  · rw [d₃, c₁wr, u₀.wr]
  · rw [d₄, c₁sy, u₀.syms]; rfl
  · rw [d₅ r h10, c₁g r hlr, u₀.other r h12]; rfl
  · exact (hpf.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, hsub8⟩).trans
      ((hcf.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, hsubC⟩).trans
        (d₆.sub fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, hsubS⟩))
  · rw [d₁, ht₁A, d₆.readW (r := ⟨baseS k ns s + BitVec.ofNat 64 (4 * i), 4⟩) (Region.contains_self _ _)
      (one (Offset.disjoint _ (by omega) (by omega) (by omega))) (by decide),
      c₁w i (Nat.zero_le _) (by omega), u₀.mem,
      show wrapBytes k + slotBytes ns + 8 + 4 * i = 8 + wB k ns + 4 * i by omega, ← argS_addr,
      stackArg_eq (by omega)]
    refine hpf.readW (r := ⟨State.addr s.sp + BitVec.ofNat 64 (4 * i), 4⟩) (Region.contains_self _ _)
      (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    rw [belowA_eq (by omega)]; exact Offset.disjoint_below _ (by omega)
  · rw [d₁, ht₁A, d₇ i hi, c₁sy, u₀.syms]; rfl
  · rw [d₆.readW (Region.contains_self _ _) (one hdS) (by decide),
      hcf.readW (Region.contains_self _ _) (one hdC) (by decide)]
    exact pushed_slot0 s (by omega)
  · rw [d₆.readW (Region.contains_self _ _) (one hdS4) (by decide),
      hcf.readW (Region.contains_self _ _) (one hdC4) (by decide)]
    exact pushed_slot4 s (by omega)

/-- The body's entry state, without the slots, is the wrapper's moved down the stack. -/
theorem moved_of_setupS {k : Nat} {ns : List String} {s c : State} {T : Nat} (hroom : 8 + wB k ns ≤ s.sp.toNat)
    (hT : T = 4 * k) (h : SetupS k ns s c) (rd wr : List Region) :
    Moved (8 + wB k ns) T s (c.callEntry.withRegions rd wr) := by
  have hsp := s.sp.isLt
  have hW := wrapBytes_ge k
  have hWB : wB k ns = wrapBytes k + slotBytes ns := rfl
  have hSb' := slotBytes_ge ns
  have hcs : c.sp.toNat = s.sp.toNat - (8 + wB k ns) := by rw [h.sp, framedS_sp, sub_toNat' hroom]
  refine ⟨hroom, by rw [State.withRegions_sp, State.callEntry_sp, h.sp, framedS_sp], fun r hr => ?_,
    fun i hi => ?_, h.syms, by rw [State.withRegions_mem, State.callEntry_mem]; exact h.frame⟩
  · simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide)]
    exact h.gpr r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
  · rw [stackArg_eq (by rw [State.withRegions_sp, State.callEntry_sp, hcs]; omega), State.withRegions_mem,
      State.callEntry_mem, State.withRegions_sp, State.callEntry_sp]
    exact h.args i (by omega)

/-! ## The slots -/

/-- The slots' regions, from the body's stack pointer `sp`. -/
def slotRegs (k : Nat) (ns : List String) (sp : BitVec 32) : List Region :=
  (wrapSlots k ns).map fun p => ⟨State.addr (sp + BitVec.ofNat 32 p.2), 4⟩

theorem slotRegs_length (k : Nat) (ns : List String) (sp : BitVec 32) :
    (slotRegs k ns sp).length = (wrapSlots k ns).length := List.length_map ..

theorem mem_wrapSlots {k : Nat} {ns : List String} {p : String × Nat} (h : p ∈ wrapSlots k ns) :
    ∃ i, ∃ hi : i < ns.length, p = (ns[i], wrapBytes k + 4 * i) := by
  obtain ⟨⟨x, i⟩, hq, rfl⟩ := List.mem_map.mp h
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' hq
  exact ⟨i, hi, Prod.ext hx rfl⟩

/-- The names of the slots are the functions'. -/
theorem wrapSlots_fst {k : Nat} {ns : List String} {p : String × Nat} (h : p ∈ wrapSlots k ns) : p.1 ∈ ns := by
  obtain ⟨i, hi, rfl⟩ := mem_wrapSlots h
  exact List.getElem_mem hi

/-- The body's entry state: the wrapper's regions for its arguments, then the slots. -/
abbrev bodyState (pb : Nat) (sig : Sig) (k : Nat) (ns : List String) (s c : State) : State :=
  c.callEntry.withRegions (bodyRd pb sig s c.sp ++ slotRegs k ns c.sp) (bodyWr pb sig s)

theorem narrow_bodyState (pb : Nat) (sig : Sig) (k : Nat) (ns : List String) (s c : State) :
    narrowN (wrapSlots k ns).length (bodyState pb sig k ns s c) =
      c.callEntry.withRegions (bodyRd pb sig s c.sp) (bodyWr pb sig s) := by
  rw [← slotRegs_length k ns c.sp, narrowN_append]

theorem narrow_after (pb : Nat) (sig : Sig) (k : Nat) (ns : List String) (s c s' : State) :
    narrowN (wrapSlots k ns).length (s'.withRegions (bodyRd pb sig s c.sp ++ slotRegs k ns c.sp) (bodyWr pb sig s)) =
      s'.withRegions (bodyRd pb sig s c.sp) (bodyWr pb sig s) := by
  rw [← slotRegs_length k ns c.sp, narrowN_append]

variable {A : Abi isa} {sig : Sig} {n : String} {ns : List String}
  {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- What the wrapper needs: `WrapOk`'s, for the frame of the stack
arguments and the slots, and public data that make the functions'
addresses public. -/
structure WrapOkS (A : Abi isa) (sig : Sig) (n : String) (ns : List String)
    (pre : Curry (sig.words A.ptrBits) (Mem → Prop)) (post : sig.Post A.ptrBits)
    (leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))) (k stack : Nat) : Prop where
  abi : WrapAbi A sig n
  loc : SigLocal A.ptrBits sig pre post leak
  all : (widthsOf A.ptrBits sig).all (fun w => w = 32 ∨ w = 64) = true
  tk : total (widthsOf A.ptrBits sig) = 4 * k
  k0 : 0 < k
  kb : wB k ns + 8 + 4 * k < 4096
  enc : encodable (BitVec.ofNat 32 (wB k ns)) = true
  st0 : 0 < stack
  core : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ m ∈ ns, s₁.syms m = s₂.syms m

section
variable {k stack : Nat} (hw : WrapOkS A sig n ns pre post leak k stack)
include hw

theorem entry_factsS {s : State} (h : (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre s) :
    PreW A sig pre (stack + (8 + wB k ns)) s ∧ stack + (8 + wB k ns) ≤ s.sp.toNat ∧
      s.sp.toNat + 4 * k ≤ 2 ^ 32 := by
  have hp := (preW_iff hw.abi hw.all (by omega) (by rw [hw.tk]; exact Nat.mul_pos (by decide) hw.k0) s).mp h
  obtain ⟨hK, hna⟩ := abi_room (hw.abi.base _ _ _ hp.wf) (by omega)
  exact ⟨hp, hK, by rw [← hw.tk]; exact hna⟩

/-- The body's entry: its precondition, and its regions within the wrapper's. -/
theorem body_entryS {s c : State} (h : (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre s)
    (hS : SetupS k ns s c) :
    (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pre
      (bodyState A.ptrBits sig k ns s c) ∧
    Covers ((bodyRd A.ptrBits sig s c.sp ++ slotRegs k ns c.sp) ++ bodyWr A.ptrBits sig s) (c.rd ++ c.wr) ∧
    Covers (bodyWr A.ptrBits sig s) c.wr := by
  have hW := wrapBytes_ge k
  have hWB : wB k ns = wrapBytes k + slotBytes ns := rfl
  have hSb' := slotBytes_ge ns
  have hW' := wrapBytes_le k
  have hSb := slotBytes_ge ns
  obtain ⟨hp, hK, hna⟩ := entry_factsS hw h
  have hsp := s.sp.isLt
  have hroom : 8 + wB k ns ≤ s.sp.toNat := by omega
  obtain ⟨hrd, hwr⟩ := rdwr_split hp
  have hm := moved_of_setupS hroom hw.tk hS (bodyRd A.ptrBits sig s c.sp) (bodyWr A.ptrBits sig s)
  have hcs : c.sp.toNat = s.sp.toNat - (8 + wB k ns) := by rw [hS.sp, framedS_sp, sub_toNat' hroom]
  have hcA : State.addr c.sp = baseS k ns s := by rw [hS.sp]; exact framedS_addr hroom
  have hBK := bufs_apart hp
  have aS : ∀ off, off + 4 ≤ wB k ns → State.addr (c.sp + BitVec.ofNat 32 off) = baseS k ns s + BitVec.ofNat 64 off :=
    fun off ho => by rw [addr_add (by omega), hcA]
  refine ⟨⟨?_, fun p hp' => ?_⟩, ?_, ?_⟩
  · show (sig.contract A pre post wa stack leak).pre (narrowN (wrapSlots k ns).length (bodyState A.ptrBits sig k ns s c))
    rw [narrow_bodyState]
    exact (preW_iff hw.abi hw.all hw.st0 (by rw [hw.tk]; exact Nat.mul_pos (by decide) hw.k0) _).mpr
      (pre_moved hw.abi hw.loc hw.all (by rw [hw.tk]; omega) (by omega) hp hm rfl rfl)
  · obtain ⟨i, hi, rfl⟩ := mem_wrapSlots hp'
    have ho : wrapBytes k + 4 * i + 4 ≤ wB k ns := by omega
    have hmem : (⟨State.addr (c.sp + BitVec.ofNat 32 (wrapBytes k + 4 * i)), 4⟩ : Region) ∈
        slotRegs k ns c.sp := List.mem_map.mpr ⟨_, hp', rfl⟩
    refine ⟨⟨?_, fun r hr => ?_⟩, ?_⟩
    · show State.load32 _ (State.addr (c.sp + BitVec.ofNat 32 (wrapBytes k + 4 * i))) = some (c.syms ns[i])
      unfold State.load32
      have hin : InRegions ((bodyState A.ptrBits sig k ns s c).rd ++ (bodyState A.ptrBits sig k ns s c).wr)
          (State.addr (c.sp + BitVec.ofNat 32 (wrapBytes k + 4 * i))) 4 :=
        ⟨_, List.mem_append_left _ (List.mem_append_right _ hmem), Region.contains_self _ _⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hin)]
      show some (c.mem.readW _ 32) = _
      rw [addr_add (by omega), hS.slots i hi, hS.syms]
    · have hsub : Region.Sub ⟨State.addr (c.sp + BitVec.ofNat 32 (wrapBytes k + 4 * i)), 4⟩
          (resR (stack + (8 + wB k ns)) s) := by
        rw [aS _ ho]
        exact fun a ha => Offset.sub_below (State.addr s.sp) (a := 8 + wB k ns) (b := stack + (8 + wB k ns))
          (n := 8 + wB k ns) (m := stack + (8 + wB k ns)) (by omega) (by omega) a
          (Offset.sub_base _ (by omega) a ha)
      exact (hBK _ (wrOf_mem hr)).sub_left hsub
    · show c.sp.toNat + (wrapBytes k + 4 * i) + 4 ≤ 2 ^ 32
      omega
  · refine Covers.of_sub fun r hr => ?_
    rw [bodyRd, bodyWr, List.mem_append, List.mem_append, List.mem_append] at hr
    rw [hS.rd, hS.wr, hrd]
    rcases hr with ((hr | hr) | hr) | hr
    · exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), 0, (BitVec.add_zero _).symm, by omega⟩
    · rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ framedS_wr_mem, 0, by rw [BitVec.add_zero]; exact congrArg State.addr hS.sp, by
        simp only; rw [hw.tk]; omega⟩
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hr
      obtain ⟨i, hi, rfl⟩ := mem_wrapSlots hp'
      exact ⟨_, List.mem_append_right _ framedS_wr_mem, wrapBytes k + 4 * i, by
        simp only; rw [addr_add (by omega), hS.sp], by simp only; omega⟩
    · exact ⟨r, List.mem_append_right _ (.tail _ (.tail _ (by rw [hwr]; exact hr))), 0, (BitVec.add_zero _).symm,
        by omega⟩
  · rw [hS.wr]; exact Covers.of_mem fun r hr => .tail _ (.tail _ (by rw [hwr]; exact hr))

/-- **The wrapper is correct**, from its body's correctness. -/
theorem slotWrap_wp {bodyN : String} {body : Prog isa}
    (hv : ∀ s, (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pre s →
      ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
        (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).post s s')
    (hst : armStack body ≤ stack) {s : State}
    (h : (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre s) :
    WP isa (slotWrap k ns bodyN body) s fun s' =>
      abiPreserved s s' ∧ (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).post s s' := by
  have hA := hw.abi
  have hl := hw.loc
  have hall := hw.all
  have hTk := hw.tk
  have hW := wrapBytes_ge k
  have hWB : wB k ns = wrapBytes k + slotBytes ns := rfl
  have hSb' := slotBytes_ge ns
  have hW' := wrapBytes_le k
  have hSb := slotBytes_ge ns
  obtain ⟨hp, hK, hna⟩ := entry_factsS hw h
  have hsp := s.sp.isLt
  have hroom : 8 + wB k ns ≤ s.sp.toNat := by omega
  obtain ⟨hrd, hwr⟩ := rdwr_split hp
  have hin : (⟨State.addr s.sp, 4 * k⟩ : Region) ∈ s.rd := by
    rw [hrd, ← hTk]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hBK := bufs_apart hp
  have sPush : Region.Sub ⟨State.addr s.sp - BitVec.ofNat 64 8, 8⟩ (resR (stack + (8 + wB k ns)) s) :=
    Offset.sub_below _ (by omega) (by omega)
  have sAlloc : Region.Sub ⟨baseS k ns s, wB k ns⟩ (resR (stack + (8 + wB k ns)) s) :=
    Offset.sub_below _ (by omega) (by omega)
  unfold slotWrap
  refine WP.frame (rs := [.r10, .lr]) (r := .r10) (by decide) (by show 8 ≤ _; omega) (by decide) ?_
  refine WP.seq_iff.mpr ?_
  have hps : (pushed [.r10, .lr] s).sp.toNat = s.sp.toNat - 8 := by
    show (s.sp - BitVec.ofNat 32 8).toNat = _; exact sub_toNat' (by omega)
  refine WP.alloc (s := pushed [.r10, .lr] s) ⟨by have := hw.k0; omega, by have := hw.kb; omega,
    by have := wrapBytes_mod k; have := slotBytes_mod ns; omega, hw.enc⟩ (by rw [hps]; omega) ?_
  refine WP.seq_iff.mpr (setupS_wp hroom hna hw.kb hin fun c hS => ?_)
  have hm := moved_of_setupS hroom hTk hS (bodyRd A.ptrBits sig s c.sp) (bodyWr A.ptrBits sig s)
  have hcs : c.sp.toNat = s.sp.toNat - (8 + wB k ns) := by rw [hS.sp, framedS_sp, sub_toNat' hroom]
  have hcA : State.addr c.sp = baseS k ns s := by rw [hS.sp]; exact framedS_addr hroom
  obtain ⟨hpre, hc₁, hc₂⟩ := body_entryS hw h hS
  refine WP.callF hv hpre hc₁ hc₂ (by rw [hcs]; omega) fun s' hrd' hwr' hsp' hf' hpres' hpost' => ?_
  intro m u hfm
  have hL0 : State.addr s.sp - BitVec.ofNat 64 8 = baseS k ns s + BitVec.ofNat 64 (wB k ns) := pushS_addr
  have hL4 : State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = baseS k ns s + BitVec.ofNat 64 (wB k ns + 4) := by
    rw [hL0, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hSlot : ∀ x, x + 4 ≤ 8 → ∀ m₁ m₂ : Mem, Frame [⟨baseS k ns s, wB k ns⟩] m₁ m₂ →
      m₂.readW (baseS k ns s + BitVec.ofNat 64 (wB k ns + x)) 32 =
        m₁.readW (baseS k ns s + BitVec.ofNat 64 (wB k ns + x)) 32 := fun x hx m₁ m₂ hf =>
    hf.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint_base _ (by omega) (by omega)) (by decide)
  have hSub : ∀ x, x + 4 ≤ 8 → Region.Sub ⟨baseS k ns s + BitVec.ofNat 64 (wB k ns + x), 4⟩
      (resR (stack + (8 + wB k ns)) s) := fun x hx => by
    rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, ← hL0]
    exact fun a ha => sPush a (Offset.sub_base _ (by omega) a ha)
  have hCall : ∀ x, x + 4 ≤ 8 → s'.mem.readW (baseS k ns s + BitVec.ofNat 64 (wB k ns + x)) 32 =
      c.mem.readW (baseS k ns s + BitVec.ofNat 64 (wB k ns + x)) 32 := fun x hx =>
    hf'.readW (Region.contains_self _ _) (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact ((hBK _ (wrOf_mem hr)).sub_left (hSub x hx))
      · rw [List.mem_singleton] at hr; subst hr
        rw [belowA_eq (by omega), hcA]; exact Offset.disjoint_below _ (by omega)) (by decide)
  have hAl : (⟨State.addr ((pushed [.r10, .lr] s).sp - BitVec.ofNat 32 (wB k ns)), wB k ns⟩ : Region) =
      ⟨baseS k ns s, wB k ns⟩ := by rw [← framedS_addr hroom]; rfl
  rw [hAl] at hfm
  have v4 : m.readW (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 32 = s.gpr .lr := by
    rw [hL4, hSlot 4 (by decide) _ _ hfm, hCall 4 (by decide), ← hL4]; exact hS.slot4
  have v0 : m.readW (State.addr s.sp - BitVec.ofNat 64 8) 32 = s.gpr .r10 := by
    rw [hL0, show wB k ns = wB k ns + 0 from rfl, hSlot 0 (by decide) _ _ hfm, hCall 0 (by decide),
      ← show wB k ns = wB k ns + 0 from rfl, ← hL0]; exact hS.slot0
  have hfsp : s'.sp + BitVec.ofNat 32 (wB k ns) = s.sp - BitVec.ofNat 32 8 := by
    rw [hsp', hS.sp]; exact BitVec.sub_add_cancel _ _
  have a84 : State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 4) =
      State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4 := by
    rw [addr_add (by rw [sub_toNat' (by omega)]; omega), addr_sub' (by omega)]
  have hpw : (⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ : Region) ∈ s'.wr.tail := by
    rw [hwr', hS.wr]; exact List.mem_cons_self ..
  have hpc : (⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ : Region).Contains
      (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 4 := by
    rw [addr_sub' (show 8 ≤ s.sp.toNat by omega)]; exact Offset.contains_base _ (by decide) (by decide)
  refine Steps.WP.cons (exec_ldrSp' _ (t := .lr) (a := State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4)
    (by decide) (by
      show State.addr (s'.sp + BitVec.ofNat 32 (wB k ns) + BitVec.ofNat 32 4) = _
      rw [hfsp]; exact a84)
    ⟨_, List.mem_append_right _ hpw, hpc⟩) (WP.block_nil ?_)
  intro m' u' hfm'
  have hLen : ∀ s₀ : State, (argsOf (widthsOf A.ptrBits sig) s₀).length = (sig.words A.ptrBits).length :=
    argsOf_len hall
  have hargs : argsOf (widthsOf A.ptrBits sig) (c.callEntry.withRegions (bodyRd A.ptrBits sig s c.sp)
      (bodyWr A.ptrBits sig s)) = argsOf (widthsOf A.ptrBits sig) s := by
    rw [argsOf_val hall, argsOf_val hall]; exact args_eq (args_some hall) hm.regs hm.args
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · dsimp only
    have h12 : r ≠ .r12 := fun e => by subst e; exact absurd hr (by decide)
    by_cases h10 : r = .r10
    · subst h10
      rw [popped_gpr_self, RegUpd.mem_setReg, RegUpd.sp_setReg]
      show m.readW (State.addr (s'.sp + BitVec.ofNat 32 (wB k ns))) 32 = _
      rw [hfsp, addr_sub' (by omega)]; exact v0
    · rw [popped_gpr h10]
      by_cases hl : r = .lr
      · subst hl; rw [RegUpd.gpr_setReg_self]; exact v4
      · rw [RegUpd.gpr_setReg_of_ne _ _ hl]
        show s'.gpr r = s.gpr r
        rw [hpres' r hr hl, hS.gpr r h10 h12 hl]
  · show s'.sp + BitVec.ofNat 32 (wB k ns) + BitVec.ofNat 32 8 = s.sp
    rw [hfsp]; exact BitVec.sub_add_cancel _ _
  · have hq : (sig.contract A pre post wa stack leak).post
        (narrowN (wrapSlots k ns).length (bodyState A.ptrBits sig k ns s c))
        (narrowN (wrapSlots k ns).length (s'.withRegions (bodyRd A.ptrBits sig s c.sp ++ slotRegs k ns c.sp)
          (bodyWr A.ptrBits sig s))) := hpost'
    rw [narrow_bodyState, narrow_after] at hq
    rw [post_eq hA hall, hargs] at hq
    rw [post_eq hA hall]
    have hret : abi.ret { popped .r10 (4 * [Reg.r10, Reg.lr].length)
        ({ freed (wB k ns) s' with mem := m, unknowns := u }.setReg .lr
          (m.readW (State.addr s.sp - BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 32)) with mem := m', unknowns := u' } =
        abi.ret (s'.withRegions (bodyRd A.ptrBits sig s c.sp) (bodyWr A.ptrBits sig s)) := by
      show _ ++ _ = _ ++ _
      rw [popped_gpr (by decide), popped_gpr (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide),
        RegUpd.gpr_setReg_of_ne _ _ (by decide)]
      rfl
    rw [hret]
    have hdB : ∀ r ∈ regionsOf A.ptrBits sig s.mem (argsOf (widthsOf A.ptrBits sig) s),
        ∀ q ∈ [belowA s.sp (8 + wB k ns)], r.Disjoint q := fun r hr q hq => by
      rw [List.mem_singleton] at hq; subst hq
      obtain ⟨a, ha, rfl⟩ := regionsOf_mem hr
      exact (hBK a ha).symm.sub_right (below_sub (by omega) hroom)
    have hq₁ := hl.postIn _ _ s.mem _ _ (hLen s) (by
      unfold regionsOf; rw [hl.lists _ s.mem]; exact (agree_of_frame hm.mem hdB).symm) hp.pre hq
    refine hl.postOut _ _ _ _ _ (hLen s) hp.pre ?_ hq₁
    have hpushR : (⟨State.addr (s.sp - BitVec.ofNat 32 (4 * [Reg.r10, Reg.lr].length)),
        4 * [Reg.r10, Reg.lr].length⟩ : Region) = ⟨State.addr s.sp - BitVec.ofNat 64 8, 8⟩ := by
      show (⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ : Region) = _
      rw [addr_sub' (by omega)]
    rw [hpushR] at hfm'
    refine agree_of_frame (rs := [⟨baseS k ns s, wB k ns⟩, ⟨State.addr s.sp - BitVec.ofNat 64 8, 8⟩])
      ((hfm.mono fun r hr => by simp at hr; simp [hr]).trans (hfm'.mono fun r hr => by simp at hr; simp [hr]))
      fun r hr q hq => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have ha' : a ∈ bufsAll A.ptrBits sig s := List.mem_append_left _ ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (hBK a ha').symm.sub_right sAlloc
    · exact (hBK a ha').symm.sub_right sPush

/-- The wrapper's public data includes the calling convention's. -/
theorem pub_abiS {K : Nat} {s₁ s₂ : State} (hp : (sig.contract A pre post wa K leak).pub s₁ s₂) : A.pub s₁ s₂ := by
  have hv : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) =
      some fun s => (classify (widthsOf A.ptrBits sig) 0 0).1.map (Loc.val s) := by
    rw [hw.abi.args]; exact args_some hw.all
  simp only [Sig.contract, hv] at hp
  cases leak with
  | none => exact hp.1
  | some f => exact hp.1.1

/-- **The body's public data**, in two runs entered from wrapper's states
whose public data agree. -/
theorem pub_bodyS {s₁ s₂ c₁ c₂ : State}
    (h₁ : (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre s₁)
    (h₂ : (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre s₂)
    (hp : (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pub s₁ s₂)
    (hS₁ : SetupS k ns s₁ c₁) (hS₂ : SetupS k ns s₂ c₂) :
    (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pub
      (bodyState A.ptrBits sig k ns s₁ c₁) (bodyState A.ptrBits sig k ns s₂ c₂) := by
  have hA := hw.abi
  have hl := hw.loc
  have hall := hw.all
  have hW := wrapBytes_ge k
  have hWB : wB k ns = wrapBytes k + slotBytes ns := rfl
  have hSb' := slotBytes_ge ns
  obtain ⟨hp₁, hK₁, -⟩ := entry_factsS hw h₁
  obtain ⟨hp₂, hK₂, -⟩ := entry_factsS hw h₂
  have hm₁ := moved_of_setupS (by omega) hw.tk hS₁ (bodyRd A.ptrBits sig s₁ c₁.sp) (bodyWr A.ptrBits sig s₁)
  have hm₂ := moved_of_setupS (by omega) hw.tk hS₂ (bodyRd A.ptrBits sig s₂ c₂.sp) (bodyWr A.ptrBits sig s₂)
  have hApub := pub_abiS hw hp
  refine ⟨?_, fun p hp' => by
    show c₁.syms p.1 = c₂.syms p.1
    rw [hS₁.syms, hS₂.syms]; exact hw.core _ _ hApub _ (wrapSlots_fst hp')⟩
  show (sig.contract A pre post wa stack leak).pub (narrowN (wrapSlots k ns).length (bodyState A.ptrBits sig k ns s₁ c₁))
    (narrowN (wrapSlots k ns).length (bodyState A.ptrBits sig k ns s₂ c₂))
  rw [narrow_bodyState, narrow_bodyState]
  generalize hb₁ : c₁.callEntry.withRegions (bodyRd A.ptrBits sig s₁ c₁.sp) (bodyWr A.ptrBits sig s₁) = b₁ at hm₁
  generalize hb₂ : c₂.callEntry.withRegions (bodyRd A.ptrBits sig s₂ c₂.sp) (bodyWr A.ptrBits sig s₂) = b₂ at hm₂
  have ha₁ : argsOf (widthsOf A.ptrBits sig) b₁ = argsOf (widthsOf A.ptrBits sig) s₁ := by
    rw [argsOf_val hall, argsOf_val hall]; exact args_eq (args_some hall) hm₁.regs hm₁.args
  have ha₂ : argsOf (widthsOf A.ptrBits sig) b₂ = argsOf (widthsOf A.ptrBits sig) s₂ := by
    rw [argsOf_val hall, argsOf_val hall]; exact args_eq (args_some hall) hm₂.regs hm₂.args
  have hag : ∀ {s b : State}, PreW A sig pre (stack + (8 + wB k ns)) s → Moved (8 + wB k ns)
      (total (widthsOf A.ptrBits sig)) s b →
      Agree (regionsOf A.ptrBits sig b.mem (argsOf (widthsOf A.ptrBits sig) s)) b.mem s.mem := by
    intro s b hp hm
    unfold regionsOf; rw [hl.lists _ s.mem]
    exact (agree_of_frame hm.mem fun r hr q hq => by
      rw [List.mem_singleton] at hq; subst hq
      obtain ⟨a, ha, rfl⟩ := regionsOf_mem hr
      exact (bufs_apart hp a ha).symm.sub_right (below_sub (by omega) hm.room)).symm
  have hv : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) =
      some fun s => (classify (widthsOf A.ptrBits sig) 0 0).1.map (Loc.val s) := by
    rw [hA.args]; exact args_some hall
  have hp' := hp
  simp only [Sig.contract, hv, hA.mem] at hp' ⊢
  simp only [← argsOf_val hall] at hp' ⊢
  rw [ha₁, ha₂]
  obtain ⟨p₁, p₂, -⟩ := hp'
  refine ⟨?_, p₂, fun r hr => by rw [hl.descs] at hr; exact absurd hr List.not_mem_nil⟩
  have hAb := hA.pub _ _ _ _ _ hm₁ hm₂ (lists_apart hp₁ (by omega) hm₁.room) (lists_apart hp₂ (by omega) hm₂.room)
    hApub
  cases leak with
  | none => exact hAb
  | some f =>
    refine ⟨hAb, ?_⟩
    rw [hl.leak f rfl _ b₁.mem s₁.mem (argsOf_len hall s₁) (hag hp₁ hm₁) hp₁.pre,
      hl.leak f rfl _ b₂.mem s₂.mem (argsOf_len hall s₂) (hag hp₂ hm₂) hp₂.pre]
    exact p₁.2

/-- **The wrapper is constant time**, from its body's correctness and constant time. -/
theorem slotWrap_ct {bodyN : String} {body : Prog isa}
    (hv : ∀ s, (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pre s →
      ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
        (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).post s s')
    (hct : ConstantTime isa (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pre
      (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pub body) :
    ConstantTime isa (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre
      (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pub (slotWrap k ns bodyN body) := by
  have hpsp : ∀ {s₁ s₂ : State}, (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pub s₁ s₂ →
      s₁.sp = s₂.sp := fun hp => hw.abi.pubSp _ _ (pub_abiS hw hp)
  have inner : ∀ σ₁ σ₂, (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre σ₁ →
      (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre σ₂ →
      (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pub σ₁ σ₂ →
      RelCT isa (fun a b => a = framedS k ns σ₁ ∧ b = framedS k ns σ₂)
        (.seq (.block (slotWrapArgs k ns)) (.call bodyN body)) fun _ _ => True := by
    intro σ₁ σ₂ h₁ h₂ hp
    obtain ⟨hp₁, hK₁, hn₁⟩ := entry_factsS hw h₁
    obtain ⟨hp₂, hK₂, hn₂⟩ := entry_factsS hw h₂
    have hW := wrapBytes_ge k
    have hWB : wB k ns = wrapBytes k + slotBytes ns := rfl
    have hSb' := slotBytes_ge ns
    have hin : ∀ {s : State}, PreW A sig pre (stack + (8 + wB k ns)) s →
        (⟨State.addr s.sp, 4 * k⟩ : Region) ∈ s.rd := fun hp => by
      rw [(rdwr_split hp).1, ← hw.tk]; exact List.mem_append_right _ (List.mem_singleton_self _)
    refine RelCT.seq (R := fun c₁ c₂ : State => c₁.sp = c₂.sp ∧ SetupS k ns σ₁ c₁ ∧ SetupS k ns σ₂ c₂) ?_ ?_
    · refine ((Proof.Rsa.Arm.setupBlock_ct _ (fun i hi => (setup_ok k ns i hi).1)
        (fun i hi => (setup_ok k ns i hi).2)).mono (P' := fun a b => a = framedS k ns σ₁ ∧ b = framedS k ns σ₂)
        (fun a b h => by rw [h.1, h.2, framedS_sp, framedS_sp, hpsp hp])
        fun _ _ h => h).wp (F₁ := SetupS k ns σ₁) (F₂ := SetupS k ns σ₂) fun a b h => ⟨?_, ?_⟩
      · rw [h.1]; exact setupS_wp (by omega) hn₁ hw.kb (hin hp₁) fun _ h => h
      · rw [h.2]; exact setupS_wp (by omega) hn₂ hw.kb (hin hp₂) fun _ h => h
    · refine RelCT.callEx hv hct fun c₁ c₂ h => ⟨_, _, _, _, (body_entryS hw h₁ h.2.1).1,
        (body_entryS hw h₂ h.2.2).1, pub_bodyS hw h₁ h₂ hp h.2.1 h.2.2, (body_entryS hw h₁ h.2.1).2.1,
        (body_entryS hw h₁ h.2.1).2.2, (body_entryS hw h₂ h.2.2).2.1, (body_entryS hw h₂ h.2.2).2.2⟩
  unfold slotWrap
  refine RelCT.constantTime (Q := fun _ _ => True) (RelCT.frame (fun s₁ s₂ h => hpsp h.2.2) ?_)
  refine RelCT.seq (R := fun a b : State => a.sp = b.sp) ?_ ((VG.Proof.Bignum.Arm.stackLoads_ct [(.lr, 4)]).mono
    (fun _ _ h => h) fun _ _ _ => trivial)
  refine RelCT.keepSp (RelCT.allocFrame ?_) fun a b ⟨s₁, s₂, hp, pa, pb⟩ => by
    rw [push_r10 pa, push_r10 pb, pushed_sp, pushed_sp, hpsp hp.2.2]
  intro a b t₁ t₂ a' b' ⟨p₁, p₂, ⟨σ₁, σ₂, ⟨h₁, h₂, hp⟩, e₁, e₂⟩, ha, hb⟩ x₁ x₂
  rw [push_r10 e₁] at ha
  rw [push_r10 e₂] at hb
  exact inner σ₁ σ₂ h₁ h₂ hp _ _ _ _ _ _ ⟨ha, hb⟩ x₁ x₂

/-- The wrapper meets the body's contract, with its own frames' bytes more of
stack, from the body's (`hv`, `hct`) and a state that meets it (`sat`). -/
theorem slotWrap_verified {bodyN : String} {body : Prog isa}
    (hv : ∀ s, (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pre s →
      ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
        (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).post s s')
    (hct : ConstantTime isa (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pre
      (Contract.slots (wrapSlots k ns) (sig.contract A pre post wa stack leak)).pub body)
    (hst : armStack body ≤ stack)
    (sat : ∃ s, (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre s) :
    Verified target (slotWrap k ns bodyN body) (sig.contract A pre post wa (stack + (8 + wB k ns)) leak) :=
  ⟨fun _ h => let ⟨t, s', e, ha, hq⟩ := slotWrap_wp hw hv hst h; ⟨t, s', e, ha, hq⟩, slotWrap_ct hw hv hct, sat⟩

/-- **Code that calls the functions `ns`, made to call them by their slots,
in the wrapper**, from the code's contract with `stack` bytes of stack: the
wrapper meets the same contract with its frames' bytes more. -/
theorem slotsWrap_verified {bodyN : String} {c : Prog isa}
    (hv : Verified target c (sig.contract A pre post wa stack leak))
    (hc : Code.icallFree c = true) (hst : armStack c ≤ stack) (hfit : wB k ns + stack < 4096)
    (sat : ∃ s, (sig.contract A pre post wa (stack + (8 + wB k ns)) leak).pre s) :
    Verified target (slotWrap k ns bodyN (Code.viaSlotsAt (wrapSlots k ns) c))
      (sig.contract A pre post wa (stack + (8 + wB k ns)) leak) := by
  have hroom : ∀ s, (sig.contract A pre post wa stack leak).pre s → armStack c ≤ s.sp.toNat := fun s h => by
    have hp := (preW_iff hw.abi hw.all hw.st0 (by rw [hw.tk]; exact Nat.mul_pos (by decide) hw.k0) s).mp h
    exact Nat.le_trans hst (abi_room (hw.abi.base _ _ _ hp.wf) hw.st0).1
  have hb : SlotsFit (wrapSlots k ns) c := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := mem_wrapSlots hp
    have := slotBytes_ge ns
    have hWB : wB k ns = wrapBytes k + slotBytes ns := rfl
    show wrapBytes k + 4 * i + armStack c < 4096
    omega
  have hok : ∀ s, (sig.contract A pre post wa stack leak).pre s → ∃ t s', Exec isa c s t s' ∧
      abiPreserved s s' ∧ (sig.contract A pre post wa stack leak).post s s' :=
    fun s h => let ⟨t, s', e, ha, hq⟩ := hv.1 s h; ⟨t, s', e, ha, hq⟩
  exact slotWrap_verified hw (Exec.viaSlotsAt_ok hb hroom hok)
    (ConstantTime.viaSlotsAt hc hb hroom hok hv.2.1 fun s t h => hw.abi.pubSp _ _ (pub_abiS hw h))
    (by rw [armStack_viaSlotsAt]; exact hst) sat

end

/-- The wrapper's stack: the body's, its frame's and its own two words. -/
theorem armStack_slotWrap (k : Nat) (ns : List String) (bodyN : String) (body : Prog isa) :
    armStack (slotWrap k ns bodyN body) = armStack body + wB k ns + 8 := by
  simp only [slotWrap, armStack, Nat.max_zero, Nat.zero_max, List.length_cons, List.length_nil]

/-- The functions of `fns` are public in `abi.withFns fns`. -/
theorem core_withFns {fns ns : List String} (h : ∀ m ∈ ns, m ∈ fns) :
    ∀ s₁ s₂, (abi.withFns fns).pub s₁ s₂ → ∀ m ∈ ns, s₁.syms m = s₂.syms m :=
  match fns, h with
  | [], h => fun _ _ _ m hm => absurd (h m hm) List.not_mem_nil
  | _ :: _, h => fun _ _ hp m hm => syms_of_fnAddr (hp.2 m (h m hm))

end VG.Proof.Arm.SlotWrap
