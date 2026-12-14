module

public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
public import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Proof.Framework.X86_64.UpperLock
public import VerifiedGarbage.TCB.X86_64.Residue
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.Scratch
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.X86_64.Unwind
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch

/-!
# Saving the caller's registers in a frame (x86-64)

The code `withSave rs c` runs `c` inside a frame whose push saves `rs`
(`Impl/Save/X86_64.lean`). `c` runs from the state after the push, with the
regions of the state before it (`saveIn`): the push adds a region of no bytes
at the head of the writable regions, which permits nothing, and the run from
there is the run with it (`Exec.widen`). The slots are below the stack
pointer on entry, outside every region `c` may write and above the stack its
calls and frames use, so `c` keeps them (`Exec.stackFrame`), and the frame's
pop loads into `rs` the values they had on entry (`save_restore`).
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Save.X86_64

/-- The registers a frame of `withSave` saves: some of `saved`, each once. -/
def SaveRegs (rs : List Reg) : Prop := rs ≠ [] ∧ rs.Nodup ∧ ∀ r ∈ rs, r ∈ saved

theorem SaveRegs.not_mem {rs : List Reg} (h : SaveRegs rs) {r : Reg} (hr : r ∉ saved) : r ∉ rs :=
  fun hm => hr (h.2.2 r hm)

theorem SaveRegs.rsp {rs : List Reg} (h : SaveRegs rs) : .rsp ∉ rs := h.not_mem (by decide)

theorem SaveRegs.rax {rs : List Reg} (h : SaveRegs rs) : .rax ∉ rs := h.not_mem (by decide)

/-- The pushes of the registers change only the registers and the memory. -/
theorem pushRegs_shape (s : State) (rs : List Reg) :
    pushRegs s rs = { s with gpr := (pushRegs s rs).gpr, mem := (pushRegs s rs).mem } := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [pushRegs]; rw [ih]; rfl

/-- So do their pops. -/
theorem popRegs_shape (s : State) (rs : List Reg) :
    popRegs s rs = { s with gpr := (popRegs s rs).gpr, mem := (popRegs s rs).mem } := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [popRegs]; rw [ih]; rfl

/-- The state after the push of a frame that saves `rs`. -/
def saveOut (rs : List Reg) (s : State) : State :=
  { pushRegs s rs with wr := ⟨s.gpr .rsp, 0⟩ :: s.wr }

/-- The state `c` runs from: after the push, with the regions before it. -/
def saveIn (rs : List Reg) (s : State) : State := pushRegs s rs

theorem saveOut_eq (rs : List Reg) (s : State) :
    saveOut rs s = (saveIn rs s).withRegions s.rd (⟨s.gpr .rsp, 0⟩ :: s.wr) := by
  simp only [saveOut, saveIn, State.withRegions]
  rw [(pushRegs_eq s rs).1]

theorem push_save {rs : List Reg} (h : SaveRegs rs) {s : State} (hn : 8 * rs.length ≤ (s.gpr .rsp).toNat) :
    isa.push (.save rs) s = some (saveOut rs s) := by
  simp only [isa, push, saveOut]
  exact ite_eq_left ⟨h.1, h.2.1, h.rsp, hn⟩

theorem saveIn_gpr {rs : List Reg} (s : State) {r : Reg} (hr : r ≠ .rsp) :
    (saveIn rs s).gpr r = s.gpr r := (pushRegs_eq s rs).2.2.2 r hr

theorem saveIn_rsp (rs : List Reg) (s : State) :
    (saveIn rs s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) := (pushRegs_eq s rs).2.2.1

theorem saveIn_rd (rs : List Reg) (s : State) : (saveIn rs s).rd = s.rd := (pushRegs_eq s rs).1

theorem saveIn_wr (rs : List Reg) (s : State) : (saveIn rs s).wr = s.wr := (pushRegs_eq s rs).2.1

/-- The state after the frame's pop, from the state `s₂` the code leaves. -/
def saveRes (rs : List Reg) (s s₂ : State) : State :=
  { popRegs s₂ rs.reverse with
    rd := s.rd
    wr := s.wr
    mem := lose s₂.mem (s₂.gpr .rsp) (8 * rs.length) s₂.unknowns
    unknowns := fun m => s₂.unknowns (m + 2 * rs.length) }

/-- A run of `c` from `saveIn rs s` is a run of `withSave rs c` from `s`,
which loads back into `rs` their values on entry, and leaves the rest as `c`
does but the stack pointer, which it restores, and the frame's bytes, which
it releases. -/
theorem withSave_run {rs : List Reg} (h : SaveRegs rs) {c : Prog isa} (hsp : SpSafe c)
    {s : State} {D : Nat} (hn : D + 8 * rs.length ≤ (s.gpr .rsp).toNat) (hd : c.x86_64Depth ≤ D)
    (hwr : ∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)))
    {t : List Leak} {s₂ : State} (he : Exec isa c (saveIn rs s) t s₂) :
    Exec isa (withSave rs c) s
        ((isa.addrs (.save rs) s).map .addr ++ t ++ (isa.addrs (.restore rs) s₂).map .addr)
        (saveRes rs s s₂) ∧
      (∀ r ∈ rs, (saveRes rs s s₂).gpr r = s.gpr r) ∧
      (∀ r, r ∉ rs → r ≠ .rsp → (saveRes rs s s₂).gpr r = s₂.gpr r) ∧
      (saveRes rs s s₂).gpr .rsp = s.gpr .rsp ∧
      s₂.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) := by
  have hlt := (s.gpr .rsp).isLt
  have hp := push_save h (s := s) (by omega_using [hn])
  have hrs := (saveIn_rsp rs s)
  have h₂sp : s₂.gpr .rsp = (saveIn rs s).gpr .rsp := Exec.rsp hsp he
  obtain ⟨hrd, hwr₂⟩ := Exec.rdwr he
  -- The run from the state after the push, with its region of no bytes.
  have he' : Exec isa c (saveOut rs s) t (s₂.withRegions s.rd (⟨s.gpr .rsp, 0⟩ :: s.wr)) := by
    rw [saveOut_eq]
    refine Exec.widen he ?_ ?_
    · rw [saveIn_rd, saveIn_wr]
      exact Covers.append (Covers.refl _) (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
    · rw [saveIn_wr]; exact Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr
  have hpop : isa.pop (.restore rs) (saveOut rs s) (s₂.withRegions s.rd (⟨s.gpr .rsp, 0⟩ :: s.wr)) =
      some (saveRes rs s s₂) := by
    have e₁ : (saveOut rs s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) := hrs
    have hb : ((saveOut rs s).gpr .rsp).toNat + 8 * rs.length ≤ 2 ^ 64 := by
      rw [e₁, toNat_sub_ofNat (by omega_using [hn])]; omega_using [hn, hlt]
    have hs : (s₂.withRegions s.rd (⟨s.gpr .rsp, 0⟩ :: s.wr)).gpr .rsp = (saveOut rs s).gpr .rsp := by
      rw [State.withRegions_gpr, h₂sp]; rfl
    have hh : (saveOut rs s).wr.head? =
        some ⟨(saveOut rs s).gpr .rsp + BitVec.ofNat 64 (8 * rs.length), 0⟩ := by
      rw [e₁, BitVec.sub_add_cancel]; rfl
    simp only [isa, pop]
    refine (ite_eq_left ⟨h.1, h.rsp, hb, hs, rfl, hh⟩).trans ?_
    rw [popRegs_withRegions]
    rfl
  have hD : D < 2 ^ 64 := by omega_using [hn, hlt]
  have hf : Frame ((saveOut rs s).wr ++ [below ((saveOut rs s).gpr .rsp) D]) (saveOut rs s).mem
      (s₂.withRegions s.rd (⟨s.gpr .rsp, 0⟩ :: s.wr)).mem :=
    Frame.below_mono (Exec.stackFrame hsp he' (by omega_using [hd, hD])) hd hD
  have hm := fun k (hk : k < rs.length) => save_slot hp hn hwr hf hk
  have hrev : ∀ r, r ∉ rs → r ∉ rs.reverse := fun r hr hm => hr (List.mem_reverse.mp hm)
  obtain ⟨r₀, rs', hcons⟩ := List.exists_cons_of_ne_nil h.1
  refine ⟨?_, fun r hr => ?_, fun r hr hsp' => ?_, ?_, h₂sp.trans hrs⟩
  · have hw : withSave rs c = .frame (.save rs) c (.restore rs) := by subst hcons; rfl
    rw [hw]
    have hx := Exec.frame hp he' hpop
    exact hx
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    exact save_restore hp hpop hm hk
  · show (popRegs s₂ rs.reverse).gpr r = s₂.gpr r
    exact (popRegs_eq s₂ rs.reverse).2.2.2 r hsp' (hrev r hr)
  · show (popRegs s₂ rs.reverse).gpr .rsp = s.gpr .rsp
    rw [(popRegs_eq s₂ rs.reverse).2.2.1, h₂sp, hrs, List.length_reverse, BitVec.sub_add_cancel]

/-- The stack `D` bytes below the frame of `n` bytes lies in the `D + n`
bytes below the stack pointer on entry. -/
theorem below_below_sub (sp : Addr) (n D : Nat) :
    Region.Sub (below (sp - BitVec.ofNat 64 n) D) (below sp (n + D)) := by
  show Region.Sub ⟨sp - BitVec.ofNat 64 n - BitVec.ofNat 64 D, D⟩ _
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]
  exact Offset.sub_below _ (Nat.le_refl _) (by omega_using [])

/-- `withSave rs c` changes memory only where `c` may write and in the
`D + 8 * rs.length` bytes below the stack pointer on entry. -/
theorem withSave_frame {rs : List Reg} (h : SaveRegs rs) {c : Prog isa} (hsp : SpSafe c)
    {s : State} {D : Nat} (hn : D + 8 * rs.length ≤ (s.gpr .rsp).toNat) (hd : c.x86_64Depth ≤ D)
    {t : List Leak} {s₂ : State} (he : Exec isa c (saveIn rs s) t s₂) :
    Frame (s.wr ++ [below (s.gpr .rsp) (8 * rs.length + D)]) s.mem (saveRes rs s s₂).mem := by
  have hlt := (s.gpr .rsp).isLt
  have hrs := saveIn_rsp rs s
  have hsub : ∀ r ∈ [below (s.gpr .rsp) (8 * rs.length)],
      ∃ r' ∈ s.wr ++ [below (s.gpr .rsp) (8 * rs.length + D)], Region.Sub r r' := by
    intro r hr
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
      Offset.sub_below _ (Nat.le_add_right _ _) (by omega_using [])⟩
  -- The pushes.
  have f₁ : Frame _ s.mem (saveIn rs s).mem :=
    ((pushRegs_mem s rs h.rsp (by omega_using [hn])).1.sub hsub)
  -- The code.
  have f₂ : Frame (s.wr ++ [below (s.gpr .rsp) (8 * rs.length + D)]) (saveIn rs s).mem s₂.mem := by
    refine (Exec.stackFrame hsp he (by omega_using [hd, hn, hlt])).sub fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · rw [saveIn_wr] at hr; exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
    · rw [List.mem_singleton] at hr; subst hr
      refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      rw [hrs]
      exact fun x hx => below_below_sub _ _ _ x (Offset.sub_below _ hd (by omega_using [hd]) x hx)
  -- The pop.
  have f₃ : Frame (s.wr ++ [below (s.gpr .rsp) (8 * rs.length + D)]) s₂.mem (saveRes rs s s₂).mem := by
    refine (lose_frame s₂.mem (s₂.gpr .rsp) (8 * rs.length) s₂.unknowns).sub fun r hr => ?_
    rw [List.mem_singleton] at hr; subst hr
    rw [Exec.rsp hsp he, hrs]
    exact hsub _ (List.mem_singleton_self _)
  exact (f₁.trans f₂).trans f₃

/-- The addresses the push of a frame that saves `rs` accesses depend only on
the stack pointer. -/
theorem addrs_save (rs : List Reg) (s : State) :
    isa.addrs (.save rs) s =
      (List.range rs.length).map fun i => s.gpr .rsp - BitVec.ofNat 64 (8 * (i + 1)) := rfl

/-- So do its pop's. -/
theorem addrs_restore (rs : List Reg) (s : State) :
    isa.addrs (.restore rs) s = (List.range rs.length).map fun i => s.gpr .rsp + BitVec.ofNat 64 (8 * i) := rfl

theorem saveIn_unknowns (rs : List Reg) (s : State) : (saveIn rs s).unknowns = s.unknowns := by
  rw [saveIn, pushRegs_shape]

theorem saveIn_syms (rs : List Reg) (s : State) : (saveIn rs s).syms = s.syms := by
  rw [saveIn, pushRegs_shape]

/-- The pushes of registers but `rax` keep two states agreeing outside the
buffers. -/
theorem pushRegs_outside {rs : List Reg} (hr : .rax ∉ rs) {s₁ s₂ : State} (h : Outside 0 s₁ s₂) :
    Outside 0 (pushRegs s₁ rs) (pushRegs s₂ rs) := by
  induction rs generalizing s₁ s₂ with
  | nil => exact h
  | cons r rs ih =>
    simp only [List.mem_cons, not_or] at hr
    refine ih hr.2 ?_
    obtain ⟨hrd, hwr, hg, hax, hcf, hzf, hsf, hof, hx, hy, hz, hyH, hzH, hmx, hk, hm⟩ := h
    have hsp : s₁.gpr .rsp = s₂.gpr .rsp := hg .rsp (by decide)
    have hv : s₁.gpr r = s₂.gpr r := hg r (Ne.symm hr.1)
    refine ⟨hrd, hwr, fun q hq => ?_, ?_, hcf, hzf, hsf, hof, hx, hy, hz, hyH, hzH, hmx, hk, fun x hx' => ?_⟩
    · simp only [State.setReg]; split
      · rw [hsp]
      · exact hg q hq
    · simp only [State.setReg, show (Reg.rax = Reg.rsp) = False by decide, ite_false]; exact hax
    · simp only [Mem.writeW, Mem.write, hsp, hv]
      split
      · rfl
      · exact hm x hx'

/-! ## Memory the code does not reach

A run from a state whose memory differs only in bytes `H` that no region of
the state covers and that lie above the stack the code uses is the same
run, with the same difference at the end (`Exec.ov`): the code neither reads
nor writes them. -/

/-- `s`, but the bytes of `H` from `hv`. -/
def State.ov (H : Region) (hv : Mem) (s : State) : State := { s with mem := overlay H hv s.mem }

/-- The `n` bytes at `a` are none of `H`'s. -/
def Miss (H : Region) (a : Addr) (n : Nat) : Prop := ∀ x, (x - a).toNat < n → ¬ H.Contains x 1

theorem Miss.sub {H : Region} {a : Addr} {n : Nat} (h : Miss H a n) {k m : Nat} (hk : k + m ≤ n)
    (hn : n ≤ 2 ^ 64) : Miss H (a + BitVec.ofNat 64 k) m := by
  intro x hx
  refine h x ?_
  have he : x - a = (x - (a + BitVec.ofNat 64 k)) + BitVec.ofNat 64 k := by
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [he, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega_using [hk, hn, hx]),
    Nat.mod_eq_of_lt (by omega_using [hk, hn, hx])]
  omega_using [hk, hx]

theorem Miss.of_disjoint {H : Region} {a : Addr} {n : Nat} (h : H.Disjoint ⟨a, n⟩) : Miss H a n :=
  fun x hx hH => h x hH (by simp only [Region.Contains]; omega_using [hx])

theorem State.ov_eq_patch (H : Region) (hv : Mem) (s : State) : s.ov H hv = s.patch H hv s.unknowns := rfl

theorem exec_ov {H : Region} {hv : Mem} {s : State} (hc : Clear H s) (i : Instr) :
    exec i (s.ov H hv) = (exec i s).map (State.ov H hv) := by
  rw [State.ov_eq_patch, exec_patch hc]
  cases hx : exec i s with
  | none => rfl
  | some s' => simp only [Option.map_some]; rw [State.ov_eq_patch, exec_unknowns hx]

theorem lose_ov {H : Region} {hv m : Mem} {a : Addr} {n : Nat} (u : Nat → BitVec 64) (h : Miss H a n) :
    lose (overlay H hv m) a n u = overlay H hv (lose m a n u) := by
  funext x
  simp only [lose, overlay]
  by_cases hx : (x - a).toNat < n
  · simp only [hx, ite_true, h x hx, ite_false]
  · simp only [hx, ite_false]

theorem pushRegs_ov {H : Region} {hv : Mem} (rs : List Reg) :
    ∀ (s : State), 8 * rs.length ≤ (s.gpr .rsp).toNat →
      Miss H (s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length)) (8 * rs.length) →
      pushRegs (s.ov H hv) rs = (pushRegs s rs).ov H hv := by
  induction rs with
  | nil => intro s _ _; rfl
  | cons r rs ih =>
    intro s hn hm
    have hlt := (s.gpr .rsp).isLt
    simp only [List.length_cons] at hn hm
    have hb : s.gpr .rsp - BitVec.ofNat 64 (8 * (rs.length + 1)) + BitVec.ofNat 64 (8 * rs.length) =
        s.gpr .rsp - 8 := by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,
        Offset.sub_ofNat_eq (s.gpr .rsp) (show 8 ≤ 8 * (rs.length + 1) by omega_using [])]
      congr 2
    simp only [pushRegs]
    have hw : Miss H (s.gpr .rsp - 8) 8 := by
      rw [← hb]; exact hm.sub (by omega_using []) (by omega_using [hn, hlt])
    rw [show (s.ov H hv).gpr = s.gpr from rfl, show (s.ov H hv).mem = overlay H hv s.mem from rfl,
      overlay_writeW (w := 64) hw]
    let t : State := { s.setReg .rsp (s.gpr .rsp - 8) with mem := s.mem.writeW (s.gpr .rsp - 8) (s.gpr r) }
    have ht : t.gpr .rsp = s.gpr .rsp - 8 := by simp [t, State.setReg]
    have h8 : (8 : Addr) = BitVec.ofNat 64 8 := rfl
    have hT : (t.gpr .rsp).toNat = (s.gpr .rsp).toNat - 8 := by
      rw [ht, h8, toNat_sub_ofNat (by omega_using [hn])]
    have := ih t (by rw [hT]; omega_using [hn]) (by
      rw [ht, h8, BitVec.sub_sub, ← BitVec.ofNat_add,
        show 8 + 8 * rs.length = 8 * (rs.length + 1) by omega_using []]
      have := hm.sub (k := 0) (m := 8 * rs.length) (by omega_using []) (by omega_using [hn, hlt])
      rwa [BitVec.add_zero] at this)
    exact this

theorem popReg_ov {H : Region} {hv : Mem} (r : Reg) (k : Nat) :
    ∀ (s : State), 8 * k ≤ 2 ^ 64 → Miss H (s.gpr .rsp) (8 * k) →
      popReg (s.ov H hv) r k = (popReg s r k).ov H hv := by
  induction k with
  | zero => intro s _ _; rfl
  | succ k ih =>
    intro s hk hm
    simp only [popReg]
    have hr : Miss H (s.gpr .rsp) 8 := by
      have := hm.sub (k := 0) (m := 8) (by omega_using []) hk
      rwa [BitVec.add_zero] at this
    rw [show (s.ov H hv).gpr = s.gpr from rfl, show (s.ov H hv).mem = overlay H hv s.mem from rfl,
      overlay_readW (w := 64) (by decide) hr]
    let t : State := (s.setReg r (s.mem.readW (s.gpr .rsp) 64)).setReg .rsp (s.gpr .rsp + 8)
    have ht : t.gpr .rsp = s.gpr .rsp + 8 := by simp [t, State.setReg]
    have := ih t (by omega_using [hk]) (by
      rw [ht]; exact hm.sub (k := 8) (by omega_using []) hk)
    exact this

theorem popRegs_ov {H : Region} {hv : Mem} (rs : List Reg) :
    ∀ (s : State), 8 * rs.length ≤ 2 ^ 64 → Miss H (s.gpr .rsp) (8 * rs.length) →
      popRegs (s.ov H hv) rs = (popRegs s rs).ov H hv := by
  induction rs with
  | nil => intro s _ _; rfl
  | cons r rs ih =>
    intro s hk hm
    simp only [List.length_cons] at hk hm
    simp only [popRegs]
    have hr : Miss H (s.gpr .rsp) 8 := by
      have := hm.sub (k := 0) (m := 8) (by omega_using []) hk
      rwa [BitVec.add_zero] at this
    rw [show (s.ov H hv).gpr = s.gpr from rfl, show (s.ov H hv).mem = overlay H hv s.mem from rfl,
      overlay_readW (w := 64) (by decide) hr]
    let t : State := (s.setReg r (s.mem.readW (s.gpr .rsp) 64)).setReg .rsp (s.gpr .rsp + 8)
    have ht : t.gpr .rsp = s.gpr .rsp + 8 := by simp [t, State.setReg]
    have := ih t (by omega_using [hk]) (by
      rw [ht]; exact hm.sub (k := 8) (by omega_using []) hk)
    exact this

@[simp] theorem State.ov_gpr (H : Region) (hv : Mem) (s : State) : (s.ov H hv).gpr = s.gpr := rfl
@[simp] theorem State.ov_wr (H : Region) (hv : Mem) (s : State) : (s.ov H hv).wr = s.wr := rfl
@[simp] theorem State.ov_rd (H : Region) (hv : Mem) (s : State) : (s.ov H hv).rd = s.rd := rfl
@[simp] theorem State.ov_mem (H : Region) (hv : Mem) (s : State) : (s.ov H hv).mem = overlay H hv s.mem := rfl
@[simp] theorem State.ov_unknowns (H : Region) (hv : Mem) (s : State) :
    (s.ov H hv).unknowns = s.unknowns := rfl
@[simp] theorem State.ov_syms (H : Region) (hv : Mem) (s : State) : (s.ov H hv).syms = s.syms := rfl

/-- A frame's push stores only in the frame. -/
theorem push_ov {H : Region} {hv : Mem} (i : Instr) (s : State)
    (hm : Miss H (s.gpr .rsp - BitVec.ofNat 64 i.frameBytes) i.frameBytes) :
    isa.push i (s.ov H hv) = (isa.push i s).map (State.ov H hv) := by
  cases i <;> simp only [isa, push, Option.map_none]
  case subRsp bytes =>
    split <;> split <;> rename_i h₁ h₂
    · rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  case push rs =>
    split <;> split <;> rename_i h₁ h₂
    · rw [Option.map_some, pushRegs_ov rs s h₂.2.2 hm]; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  case save rs =>
    split <;> split <;> rename_i h₁ h₂
    · rw [Option.map_some, pushRegs_ov rs s h₂.2.2.2 hm]; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl

/-- The bytes a frame's pop releases. -/
def Instr.popBytes : Instr → Nat
  | .pop _ k => 8 * k
  | .addRsp bytes => bytes
  | .restore rs => 8 * rs.length
  | _ => 0

/-- A frame's pop loads only from the frame, which it releases. -/
theorem pop_ov {H : Region} {hv : Mem} (j : Instr) (s₁ s₂ : State) (hk : j.popBytes ≤ 2 ^ 64)
    (hm : Miss H (s₂.gpr .rsp) j.popBytes) :
    isa.pop j (s₁.ov H hv) (s₂.ov H hv) = (isa.pop j s₁ s₂).map (State.ov H hv) := by
  cases j <;> simp only [isa, pop, Option.map_none] <;> simp only [Instr.popBytes] at hk hm
  case addRsp bytes =>
    split <;> split <;> rename_i h₁ h₂
    · rw [Option.map_some]
      simp only [State.ov_mem, State.ov_gpr, State.ov_unknowns, lose_ov _ hm]; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  case pop r k =>
    split <;> split <;> rename_i h₁ h₂
    · rw [Option.map_some, popReg_ov r k s₂ hk hm]
      simp only [State.ov_mem, State.ov_gpr, State.ov_unknowns, lose_ov _ hm]; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  case restore rs =>
    split <;> split <;> rename_i h₁ h₂
    · rw [Option.map_some, popRegs_ov rs.reverse s₂ (by rw [List.length_reverse]; exact hk)
        (by rw [List.length_reverse]; exact hm)]
      simp only [State.ov_mem, State.ov_gpr, State.ov_unknowns, lose_ov _ hm]; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl

/-- A call stores only its return address, below the stack pointer. -/
theorem call_ov {H : Region} {hv : Mem} (s : State) (hm : Miss H (s.gpr .rsp - 8) 8) :
    isa.call (s.ov H hv) = (isa.call s).map (State.ov H hv) := by
  simp only [isa, call, Option.map_some, State.ov_gpr, State.ov_mem, State.ov_unknowns,
    overlay_writeW (w := 64) hm]
  rfl

/-- A return loads only the return address. -/
theorem ret_ov {H : Region} {hv : Mem} (s₁ s₂ : State) (h₁ : Miss H (s₁.gpr .rsp) 8)
    (h₂ : Miss H (s₂.gpr .rsp) 8) :
    isa.ret (s₁.ov H hv) (s₂.ov H hv) = (isa.ret s₁ s₂).map (State.ov H hv) := by
  simp only [isa, ret, State.ov_gpr, State.ov_mem, overlay_readW (w := 64) (by decide) h₁,
    overlay_readW (w := 64) (by decide) h₂]
  split
  · rfl
  · rfl

theorem frameWr_of_not_save {i : Instr} (hi : ∀ rs, i ≠ .save rs) (sp : Addr) :
    i.frameWr sp = ⟨sp - BitVec.ofNat 64 i.frameBytes, i.frameBytes⟩ := by
  cases i <;> first | rfl | exact absurd rfl (hi _)

/-- A frame's pop releases the bytes its push took. -/
theorem popBytes_frame {i j : Instr} {s s₁ s₂ s' : State} (hp : isa.push i s = some s₁)
    (hq : isa.pop j s₁ s₂ = some s') : j.popBytes = i.frameBytes := by
  obtain ⟨-, w₁, -, e₁, hpos, hle⟩ := push_eq hp
  have hlt := (s.gpr .rsp).isLt
  cases j <;> simp only [isa, pop, reduceCtorEq] at hq <;> split at hq <;> try cases hq
  all_goals rename_i hc
  case addRsp bytes =>
    obtain ⟨hb, -, -, -, -, hh⟩ := hc
    rw [w₁, List.head?_cons, Option.some.injEq] at hh
    by_cases hs : ∃ rs, i = .save rs
    · obtain ⟨rs, rfl⟩ := hs
      have := congrArg Region.len hh; simp [Instr.frameWr] at this; omega_using [hb, this]
    · rw [frameWr_of_not_save (fun rs h => hs ⟨rs, h⟩)] at hh
      exact (congrArg Region.len hh).symm
  case pop r k =>
    obtain ⟨hk, -, -, -, hh⟩ := hc
    rw [w₁, List.head?_cons, Option.some.injEq] at hh
    by_cases hs : ∃ rs, i = .save rs
    · obtain ⟨rs, rfl⟩ := hs
      have := congrArg Region.len hh; simp [Instr.frameWr] at this; omega_using [hk, this]
    · rw [frameWr_of_not_save (fun rs h => hs ⟨rs, h⟩)] at hh
      exact (congrArg Region.len hh).symm
  case restore rs =>
    obtain ⟨hne, -, hbd, -, -, hh⟩ := hc
    rw [w₁, List.head?_cons, Option.some.injEq] at hh
    by_cases hs : ∃ rs, i = .save rs
    · obtain ⟨rs', rfl⟩ := hs
      simp only [Instr.frameWr, Region.mk.injEq] at hh
      simp only [Instr.frameBytes, Instr.popBytes] at e₁ hle hpos ⊢
      have hb := congrArg BitVec.toNat hh.1
      rw [e₁] at hbd hb
      rw [toNat_sub_ofNat hle] at hbd
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, toNat_sub_ofNat hle, Nat.add_mod_mod] at hb
      by_cases hw : (s.gpr .rsp).toNat - 8 * rs'.length + 8 * rs.length < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hw] at hb; omega_using [hb, hle]
      · have : (s.gpr .rsp).toNat - 8 * rs'.length + 8 * rs.length = 2 ^ 64 := by omega_using [hw, hbd, hle]
        rw [this, Nat.mod_self] at hb; omega_using [hb, hle, hpos]
    · rw [frameWr_of_not_save (fun rs h => hs ⟨rs, h⟩)] at hh
      have := congrArg Region.len hh; simp only at this; omega_using [this, hpos]

theorem Miss.zero {H : Region} {a : Addr} {n : Nat} (h : Miss H a n) (hn : n ≤ 2 ^ 64) {m : Nat}
    (hm : m ≤ n) : Miss H a m := by
  have := h.sub (k := 0) (m := m) (by omega_using [hm]) hn
  rwa [BitVec.add_zero] at this

/-- The `b` bytes below `sp` are within the `a` bytes below it. -/
theorem Miss.below {H : Region} {sp : Addr} {a b : Nat} (h : Miss H (sp - BitVec.ofNat 64 a) a)
    (hb : b ≤ a) (ha : a ≤ 2 ^ 64) : Miss H (sp - BitVec.ofNat 64 b) b := by
  rw [Offset.sub_ofNat_eq sp hb]
  exact h.sub (by omega_using [hb]) ha

/-- The `d` bytes below `sp - f` are within the `d + f` bytes below `sp`. -/
theorem Miss.inner {H : Region} {sp : Addr} {d f : Nat} (h : Miss H (sp - BitVec.ofNat 64 (d + f)) (d + f))
    (ha : d + f ≤ 2 ^ 64) : Miss H (sp - BitVec.ofNat 64 f - BitVec.ofNat 64 d) d := by
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm f d]
  exact h.zero ha (Nat.le_add_right _ _)

theorem Miss.disjoint {H : Region} {a : Addr} {n : Nat} (h : Miss H a n) : Region.Disjoint ⟨a, n⟩ H :=
  fun x hx => h x (by simp only [Region.Contains] at hx; omega_using [hx])

theorem addrs_ov {H : Region} {hv : Mem} (i : Instr) (s : State) : isa.addrs i (s.ov H hv) = isa.addrs i s := by
  rw [State.ov_eq_patch]; exact addrs_patch i

theorem eval_ov {H : Region} {hv : Mem} (k : Cond) (s : State) : isa.eval k (s.ov H hv) = isa.eval k s := by
  rw [State.ov_eq_patch]; exact eval_patch k

theorem icall_ov {H : Region} {hv : Mem} {s : State} (hc : Clear H s) (i : Instr) :
    isa.icall i (s.ov H hv) = isa.icall i s := by
  cases i
  case callm m => rw [State.ov_eq_patch]; exact load64_patch hc _
  all_goals rfl

/-- A run from a state whose memory differs only in bytes that no region
covers and that lie above the stack the code uses is the same run, ending in
a state with the same difference. -/
theorem Exec.ov {H : Region} {hv : Mem} {c : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') (hsp : SpSafe c) (hd : c.x86_64Depth ≤ 2 ^ 64) (hc : Clear H s)
    (hm : Miss H (s.gpr .rsp - BitVec.ofNat 64 c.x86_64Depth) c.x86_64Depth) :
    Exec isa c (s.ov H hv) t (s'.ov H hv) := by
  induction h with
  | @block is _ _ _ h =>
    exact .block (by
      rw [execBlock_F (H := H) (F := State.ov H hv) (fun i _ s hc => ⟨exec_ov hc i, addrs_ov i s⟩) hc, h]; rfl)
  | @seq c₁ c₂ _ s₂ _ _ _ h₁ _ ih₁ ih₂ =>
    simp only [Code.x86_64Depth] at hd hm
    have hc₁ : SpSafe c₁ := fun i hi => hsp i (List.mem_append_left _ hi)
    have hc₂ : SpSafe c₂ := fun i hi => hsp i (List.mem_append_right _ hi)
    refine .seq (ih₁ hc₁ (by omega_using [hd]) hc (hm.below (Nat.le_max_left _ _) hd))
      (ih₂ hc₂ (by omega_using [hd]) (hc.of_exec h₁) ?_)
    rw [Exec.rsp hc₁ h₁]; exact hm.below (Nat.le_max_right _ _) hd
  | iteT hk _ ih =>
    simp only [Code.x86_64Depth] at hd hm
    exact .iteT ((eval_ov _ _).trans hk) (ih (fun i hi => hsp i (List.mem_append_left _ hi))
      (by omega_using [hd]) hc (hm.below (Nat.le_max_left _ _) hd))
  | iteF hk _ ih =>
    simp only [Code.x86_64Depth] at hd hm
    exact .iteF ((eval_ov _ _).trans hk) (ih (fun i hi => hsp i (List.mem_append_right _ hi))
      (by omega_using [hd]) hc (hm.below (Nat.le_max_right _ _) hd))
  | loopExit _ hk ih => exact .loopExit (ih hsp hd hc hm) ((eval_ov _ _).trans hk)
  | @loopNext body _ _ _ _ _ _ h₁ hk _ ih₁ ih₂ =>
    refine .loopNext (ih₁ hsp hd hc hm) ((eval_ov _ _).trans hk) (ih₂ hsp hd (hc.of_exec h₁) ?_)
    have hb : SpSafe body := hsp
    rw [Exec.rsp hb h₁]; exact hm
  | @frame i j b s₀ s₁ s₂ s₃ _ hp hx hq ih =>
    simp only [Code.x86_64Depth] at hd hm
    have hb : SpSafe b := fun x hx => hsp x (by simp [instrs, hx])
    obtain ⟨r₁, w₁, -, e₁, -, -⟩ := push_eq hp
    have hpm : Miss H (s₀.gpr .rsp - BitVec.ofNat 64 i.frameBytes) i.frameBytes :=
      hm.below (Nat.le_add_left _ _) hd
    have hc₁ : Clear H s₁ := by
      intro r hr
      rw [r₁, w₁] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hc r (List.mem_append_left _ hr)
      · rcases List.mem_cons.mp hr with rfl | hr
        · by_cases hs : ∃ rs, i = .save rs
          · obtain ⟨rs, rfl⟩ := hs
            intro x hx; simp only [Instr.frameWr, Region.Contains] at hx; omega_using [hx]
          · rw [frameWr_of_not_save (fun rs h => hs ⟨rs, h⟩)]; exact hpm.disjoint
        · exact hc r (List.mem_append_right _ hr)
    have hb₁ : Miss H (s₁.gpr .rsp - BitVec.ofNat 64 b.x86_64Depth) b.x86_64Depth := by
      rw [e₁]; exact hm.inner hd
    have hq' : Miss H (s₂.gpr .rsp) j.popBytes := by
      rw [popBytes_frame hp hq, Exec.rsp hb hx, e₁]; exact hpm
    have hp' : isa.push i (s₀.ov H hv) = some (s₁.ov H hv) := by rw [push_ov i s₀ hpm, hp]; rfl
    have hq'' : isa.pop j (s₁.ov H hv) (s₂.ov H hv) = some (s₃.ov H hv) := by
      rw [pop_ov j s₁ s₂ (by rw [popBytes_frame hp hq]; omega_using [hd]) hq', hq]; rfl
    have hx' := Exec.frame hp' (ih hb (by omega_using [hd]) hc₁ hb₁) hq''
    rw [addrs_ov, addrs_ov] at hx'
    exact hx'
  | @call nm b s₀ s₁ s₂ s₃ _ hc₁ hx hr ih =>
    simp only [Code.x86_64Depth] at hd hm
    have hb : SpSafe b := hsp
    have e₁ : s₁ = s₀.callEntry := (Option.some.inj ((call_callEntry s₀).symm.trans hc₁)).symm
    subst e₁
    have h8 : Miss H (s₀.gpr .rsp - 8) 8 := hm.below (Nat.le_add_left _ _) hd
    have hb₁ : Miss H (s₀.callEntry.gpr .rsp - BitVec.ofNat 64 b.x86_64Depth) b.x86_64Depth := by
      rw [State.callEntry_rsp]; exact hm.inner hd
    have hr₂ : Miss H (s₂.gpr .rsp) 8 := by rw [Exec.rsp hb hx, State.callEntry_rsp]; exact h8
    have hc' : isa.call (s₀.ov H hv) = some (s₀.callEntry.ov H hv) := by rw [call_ov s₀ h8]; rfl
    have hr' : isa.ret (s₀.callEntry.ov H hv) (s₂.ov H hv) = some (s₃.ov H hv) := by
      rw [ret_ov _ _ (by rw [State.callEntry_rsp]; exact h8) hr₂, hr]; rfl
    have hx' := Exec.call (name := nm) hc' (ih hb (by omega_using [hd]) hc hb₁) hr'
    exact hx'
  | @icall i _ b nx s₀ s₁ s₂ s₃ _ hi hc₁ hx hr ih =>
    simp only [Code.x86_64Depth] at hd hm
    have hb : SpSafe b := fun x hx => hsp x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    have hm' := hm.below (Nat.le_max_left _ _) hd
    have e₁ : s₁ = s₀.callEntry := (Option.some.inj ((call_callEntry s₀).symm.trans hc₁)).symm
    subst e₁
    have h8 : Miss H (s₀.gpr .rsp - 8) 8 := hm'.below (Nat.le_add_left _ _) (by omega_using [hd])
    have hb₁ : Miss H (s₀.callEntry.gpr .rsp - BitVec.ofNat 64 b.x86_64Depth) b.x86_64Depth := by
      rw [State.callEntry_rsp]; exact hm'.inner (by omega_using [hd])
    have hr₂ : Miss H (s₂.gpr .rsp) 8 := by rw [Exec.rsp hb hx, State.callEntry_rsp]; exact h8
    have hc' : isa.call (s₀.ov H hv) = some (s₀.callEntry.ov H hv) := by rw [call_ov s₀ h8]; rfl
    have hr' : isa.ret (s₀.callEntry.ov H hv) (s₂.ov H hv) = some (s₃.ov H hv) := by
      rw [ret_ov _ _ (by rw [State.callEntry_rsp]; exact h8) hr₂, hr]; rfl
    have hx' := Exec.icall (next := nx) ((icall_ov hc i).trans hi) hc' (ih hb (by omega_using [hd]) hc hb₁) hr'
    rw [addrs_ov] at hx'
    exact hx'
  | @icallNext i nm bd n' b' nn _ _ _ _ ha hne _ ih =>
    have hcn : SpSafe (.icall i n' b' nn) :=
      fun x hx => hsp x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    have hle : (Code.icall i n' b' nn).x86_64Depth ≤ (Code.icall i nm bd (.icall i n' b' nn)).x86_64Depth :=
      Nat.le_max_right _ _
    exact Exec.icallNext ((icall_ov hc i).trans ha) hne (ih hcn (by omega_using [hd, hle]) hc (hm.below hle hd))

/-! ## The code in a frame, from the caller's memory

The code in the frame runs from `saveIn0 rs s`: the registers after the push,
with the memory before it. Its contract then says nothing of the slots, which
it never reaches, and the run from the state after the push is that run with
the slots' bytes overlaid (`Exec.ov`). -/

/-- The slots of a frame that saves `rs`, below the stack pointer of `s`. -/
def slots (rs : List Reg) (s : State) : Region :=
  ⟨s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length), 8 * rs.length⟩

/-- The state the code in the frame runs from: after the push, with the
memory before it. -/
def saveIn0 (rs : List Reg) (s : State) : State := { saveIn rs s with mem := s.mem }

@[simp] theorem saveIn0_gpr (rs : List Reg) (s : State) : (saveIn0 rs s).gpr = (saveIn rs s).gpr := rfl
@[simp] theorem saveIn0_rd (rs : List Reg) (s : State) : (saveIn0 rs s).rd = s.rd := saveIn_rd rs s
@[simp] theorem saveIn0_wr (rs : List Reg) (s : State) : (saveIn0 rs s).wr = s.wr := saveIn_wr rs s
@[simp] theorem saveIn0_mem (rs : List Reg) (s : State) : (saveIn0 rs s).mem = s.mem := rfl
theorem saveIn0_mxcsr (rs : List Reg) (s : State) : (saveIn0 rs s).mxcsr = s.mxcsr := by
  show (pushRegs s rs).mxcsr = _; rw [pushRegs_mxcsr]
theorem saveIn0_unknowns (rs : List Reg) (s : State) : (saveIn0 rs s).unknowns = s.unknowns :=
  saveIn_unknowns rs s
theorem saveIn0_syms (rs : List Reg) (s : State) : (saveIn0 rs s).syms = s.syms := saveIn_syms rs s

theorem saveIn0_ov {rs : List Reg} (h : SaveRegs rs) {s : State} (hn : 8 * rs.length ≤ (s.gpr .rsp).toNat) :
    (saveIn0 rs s).ov (slots rs s) (saveIn rs s).mem = saveIn rs s := by
  have hf := (pushRegs_mem s rs h.rsp hn).1
  have hm : overlay (slots rs s) (saveIn rs s).mem s.mem = (saveIn rs s).mem := by
    funext x
    simp only [overlay]
    split
    · rfl
    · rename_i hx
      exact (hf x fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hx).symm
  show { saveIn rs s with mem := overlay (slots rs s) (saveIn rs s).mem s.mem } = saveIn rs s
  rw [hm]

/-- No byte of the stack the code uses is a slot. -/
theorem slots_miss {rs : List Reg} {s : State} {D : Nat} (hn : D + 8 * rs.length ≤ (s.gpr .rsp).toNat) :
    Miss (slots rs s) ((saveIn rs s).gpr .rsp - BitVec.ofNat 64 D) D := by
  have hlt := (s.gpr .rsp).isLt
  rw [saveIn_rsp]
  exact Miss.of_disjoint (Offset.base_disjoint_below _ (by omega_using [hn, hlt]))

/-- Disjoint from the `D + 8 * rs.length` bytes below the stack pointer,
a region is disjoint from the slots. -/
theorem slots_disjoint {rs : List Reg} {s : State} {D : Nat} {r : Region}
    (h : r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length))) : r.Disjoint (slots rs s) :=
  fun x h₁ h₂ => h x h₁ (Offset.sub_below _ (Nat.le_add_left _ _) (by omega_using []) x h₂)

/-- A run of the code from `saveIn0 rs s` is, with the slots overlaid, its
run from `saveIn rs s`. -/
theorem saveIn0_lift {rs : List Reg} (h : SaveRegs rs) {c : Prog isa} (hsp : SpSafe c)
    {s : State} {D : Nat} (hn : D + 8 * rs.length ≤ (s.gpr .rsp).toNat) (hd : c.x86_64Depth ≤ D)
    (hcl : ∀ r ∈ s.rd ++ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)))
    {t : List Leak} {r : State} (he : Exec isa c (saveIn0 rs s) t r) :
    Exec isa c (saveIn rs s) t (r.ov (slots rs s) (saveIn rs s).mem) := by
  have hlt := (s.gpr .rsp).isLt
  have hx := Exec.ov (H := slots rs s) (hv := (saveIn rs s).mem) he hsp (by omega_using [hd, hn, hlt])
    (fun q hq => by rw [saveIn0_rd, saveIn0_wr] at hq; exact slots_disjoint (hcl q hq))
    (by rw [saveIn0_gpr]; exact (slots_miss (D := D) hn).below hd (by omega_using [hn, hlt]))
  rw [saveIn0_ov h (s := s) (by omega_using [hn])] at hx
  exact hx

/-- The region a frame's contract keeps clear: the stack its code uses, the
slots, and the return address. -/
def SaveRoom (rs : List Reg) (D : Nat) (s : State) : Prop :=
  D + 8 * rs.length ≤ (s.gpr .rsp).toNat ∧
    ∀ r ∈ s.rd ++ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)) ∧ r.Disjoint ⟨s.gpr .rsp, 8⟩

/-- The state after the frame, from the state `r` its code leaves from
`saveIn0 rs s`. -/
def saveEnd (rs : List Reg) (s r : State) : State :=
  saveRes rs s (r.ov (slots rs s) (saveIn rs s).mem)

/-- Code verified with a contract `kin` is verified inside a frame that
saves `rs`, with a contract `kout`, if `kin` holds from the registers after
the push and the memory before it where `kout` holds before the push
(`hpre`), the postcondition of `kin` gives that of `kout` once the pop has
loaded `rs` back (`hpost`), what `kout` says is public `kin` does, the stack
pointer included (`hpub`), and the stack below the frame takes the code's
calls and frames, with no buffer in it (`hroom`). -/
theorem Verified.withSave {rs : List Reg} (hrs : SaveRegs rs) {c : Prog isa} {kin kout : Contract isa}
    {D : Nat} (h : Verified target c kin)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ D)
    (hD : 8 * rs.length + D + 8 ≤ 2 ^ 64)
    (hroom : ∀ s, kout.pre s → SaveRoom rs D s)
    (hpre : ∀ s, kout.pre s → kin.pre (saveIn0 rs s))
    (hpost : ∀ s r, kout.pre s → r.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) →
      kin.post (saveIn0 rs s) r → kout.post s (saveEnd rs s r))
    (hpub : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      s₁.gpr .rsp = s₂.gpr .rsp ∧ kin.pub (saveIn0 rs s₁) (saveIn0 rs s₂))
    (hsat : ∃ s, kout.pre s) :
    Verified target (withSave rs c) kout := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have lift : ∀ s, kout.pre s → ∀ t r, Exec isa c (saveIn0 rs s) t r →
      Exec isa (VG.Impl.Save.X86_64.withSave rs c) s
        ((isa.addrs (.save rs) s).map .addr ++ t ++
          (isa.addrs (.restore rs) (r.ov (slots rs s) (saveIn rs s).mem)).map .addr) (saveEnd rs s r) ∧
      (∀ q ∈ rs, (saveEnd rs s r).gpr q = s.gpr q) ∧
      (∀ q, q ∉ rs → q ≠ .rsp → (saveEnd rs s r).gpr q = r.gpr q) ∧
      (saveEnd rs s r).gpr .rsp = s.gpr .rsp ∧
      r.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) := by
    intro s hs t r he
    obtain ⟨hn, hw⟩ := hroom s hs
    exact withSave_run hrs hsafe hn hd (fun q hq => (hw q (List.mem_append_right _ hq)).1)
      (saveIn0_lift hrs hsafe hn hd (fun q hq => (hw q hq).1) he)
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨hn, hw⟩ := hroom s hs
    obtain ⟨t, r, he, ha, hq⟩ := hcor _ (hpre s hs)
    obtain ⟨hx, hin, hout, hsp', hr⟩ := lift s hs t r he
    refine ⟨_, _, hx, ⟨fun q hq => ?_, ?_, ?_⟩, hpost s r hs hr hq⟩
    · by_cases hr₁ : q = .rsp
      · subst hr₁; exact hsp'
      by_cases hr₂ : q ∈ rs
      · exact hin q hr₂
      · rw [hout q hr₂ hr₁, ha.1 q hq, saveIn0_gpr, saveIn_gpr s hr₁]
    · refine (withSave_frame hrs hsafe hn hd
        (saveIn0_lift hrs hsafe hn hd (fun q hq => (hw q hq).1) he)).readW
        (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r' hr' => ?_) (by decide)
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact ((hw r' (List.mem_append_right _ hr')).2).symm
      · rw [List.mem_singleton] at hr'; subst hr'
        exact Offset.base_disjoint_below _ (by omega_using [hD])
    · show (popRegs (r.ov _ _) rs.reverse).mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10
      rw [popRegs_mxcsr]
      show r.mxcsr.extractLsb' 6 10 = _
      rw [ha.2.2, saveIn0_mxcsr]
  · obtain ⟨u₁, r₁, f₁, -, -⟩ := hcor _ (hpre s₁ h₁)
    obtain ⟨u₂, r₂, f₂, -, -⟩ := hcor _ (hpre s₂ h₂)
    obtain ⟨x₁, -, -, -, sp₁⟩ := lift s₁ h₁ u₁ r₁ f₁
    obtain ⟨x₂, -, -, -, sp₂⟩ := lift s₂ h₂ u₂ r₂ f₂
    obtain ⟨hsp, hpi⟩ := hpub s₁ s₂ h₁ h₂ hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      hct _ _ _ _ _ _ (hpre s₁ h₁) (hpre s₂ h₂) hpi f₁ f₂,
      addrs_save, addrs_save, addrs_restore, addrs_restore, State.ov_gpr, State.ov_gpr, sp₁, sp₂, hsp]

/-- `saveIn0` keeps two states agreeing outside the buffers. -/
theorem saveIn0_outside {rs : List Reg} (hr : .rax ∉ rs) {s₁ s₂ : State} (h : Outside 0 s₁ s₂) :
    Outside 0 (saveIn0 rs s₁) (saveIn0 rs s₂) := by
  obtain ⟨hrd, hwr, hg, hax, hcf, hzf, hsf, hof, hx, hy, hz, hyH, hzH, hmx, hk, -⟩ :=
    pushRegs_outside hr h
  exact ⟨hrd, hwr, hg, hax, hcf, hzf, hsf, hof, hx, hy, hz, hyH, hzH, hmx, hk, fun x hx' => by
    rw [saveIn0_rd, saveIn0_wr] at hx'; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx'⟩

/-- A function in a frame that saves `rs` returns without secret residue if
the code inside it does, given what `Verified.withSave` needs and that the
functions it calls indirectly have the same addresses in two runs that agree
on what is public (`hsy`). -/
theorem NoResidue.withSave {rs : List Reg} (hrs : SaveRegs rs) {c : Prog isa} {kin kout : Contract isa}
    {D rb : Nat} (h : Verified target c kin) (hr : NoResidue c kin rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ D)
    (hroom : ∀ s, kout.pre s → SaveRoom rs D s)
    (hpre : ∀ s, kout.pre s → kin.pre (saveIn0 rs s))
    (hpub : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      s₁.gpr .rsp = s₂.gpr .rsp ∧ kin.pub (saveIn0 rs s₁) (saveIn0 rs s₂))
    (hsy : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) :
    NoResidue (withSave rs c) kout rb := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂
  obtain ⟨hn₁, hw₁⟩ := hroom s₁ h₁
  obtain ⟨hn₂, hw₂⟩ := hroom s₂ h₂
  obtain ⟨u₁, r₁, f₁, -, -⟩ := hcor _ (hpre s₁ h₁)
  obtain ⟨u₂, r₂, f₂, -, -⟩ := hcor _ (hpre s₂ h₂)
  have g₁ := saveIn0_lift hrs hsafe hn₁ hd (fun q hq => (hw₁ q hq).1) f₁
  have g₂ := saveIn0_lift hrs hsafe hn₂ hd (fun q hq => (hw₂ q hq).1) f₂
  obtain ⟨x₁, in₁, out₁, sp₁, rsp₁⟩ :=
    withSave_run hrs hsafe hn₁ hd (fun q hq => (hw₁ q (List.mem_append_right _ hq)).1) g₁
  obtain ⟨x₂, in₂, out₂, sp₂, rsp₂⟩ :=
    withSave_run hrs hsafe hn₂ hd (fun q hq => (hw₂ q (List.mem_append_right _ hq)).1) g₂
  obtain rfl := (Exec.det e₁ x₁).2
  obtain rfl := (Exec.det e₂ x₂).2
  obtain ⟨hsp', hpi⟩ := hpub s₁ s₂ h₁ h₂ hp
  have hin : Outside 0 (saveIn0 rs s₁) (saveIn0 rs s₂) := saveIn0_outside hrs.rax ho
  have hpo : Outside 0 (saveIn rs s₁) (saveIn rs s₂) := pushRegs_outside hrs.rax ho
  have hun : (saveIn0 rs s₁).unknowns = (saveIn0 rs s₂).unknowns := by
    rw [saveIn0_unknowns, saveIn0_unknowns]; exact hu
  obtain ⟨hor, hfl⟩ := hr _ _ _ _ _ _ (hpre s₁ h₁) (hpre s₂ h₂) hpi hin hun f₁ f₂
  obtain ⟨-, hU⟩ := Scrub.Exec.unknowns_agree f₁ [] [] f₂
    (by intro n hn; rw [saveIn0_syms, saveIn0_syms]; exact hsy s₁ s₂ h₁ h₂ hp n hn) hun
    (by rw [List.append_nil, List.append_nil]; exact hct _ _ _ _ _ _ (hpre s₁ h₁) (hpre s₂ h₂) hpi f₁ f₂)
  obtain ⟨hrd, hwr, hg, -⟩ := ho
  obtain ⟨-, -, hg', hax', hcf, hzf, hsf, hof, hx, hy, hz, hyH, hzH, hmx, hk, hm⟩ := hor
  have hpm := hpo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨rd₁, wr₁⟩ := Exec.rdwr f₁
  have hrsp : r₁.gpr .rsp = r₂.gpr .rsp := by
    rw [← State.ov_gpr (slots rs s₁) (saveIn rs s₁).mem r₁, ← State.ov_gpr (slots rs s₂) (saveIn rs s₂).mem r₂,
      rsp₁, rsp₂, hsp']
  have hsl : slots rs s₁ = slots rs s₂ := by simp only [slots, hsp']
  have sh₁ := popRegs_shape (r₁.ov (slots rs s₁) (saveIn rs s₁).mem) rs.reverse
  have sh₂ := popRegs_shape (r₂.ov (slots rs s₂) (saveIn rs s₂).mem) rs.reverse
  refine ⟨⟨hrd, hwr, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx' => ?_⟩, ?_⟩
  · by_cases hq₁ : q = .rsp
    · subst hq₁; rw [sp₁, sp₂, hsp']
    by_cases hq₂ : q ∈ rs
    · rw [in₁ q hq₂, in₂ q hq₂]; exact hg q hq
    · rw [out₁ q hq₂ hq₁, out₂ q hq₂ hq₁, State.ov_gpr, State.ov_gpr]; exact hg' q hq
  · rw [out₁ _ hrs.rax (by decide), out₂ _ hrs.rax (by decide), State.ov_gpr, State.ov_gpr]; exact hax'
  all_goals first
    | (show (popRegs (r₁.ov _ _) rs.reverse).cf = (popRegs (r₂.ov _ _) rs.reverse).cf
       rw [sh₁, sh₂]; exact hcf)
    | (show (popRegs (r₁.ov _ _) rs.reverse).zf = (popRegs (r₂.ov _ _) rs.reverse).zf
       rw [sh₁, sh₂]; exact hzf)
    | (show (popRegs (r₁.ov _ _) rs.reverse).sf = (popRegs (r₂.ov _ _) rs.reverse).sf
       rw [sh₁, sh₂]; exact hsf)
    | (show (popRegs (r₁.ov _ _) rs.reverse).of = (popRegs (r₂.ov _ _) rs.reverse).of
       rw [sh₁, sh₂]; exact hof)
    | (show (popRegs (r₁.ov _ _) rs.reverse).xmm = (popRegs (r₂.ov _ _) rs.reverse).xmm
       rw [sh₁, sh₂]; exact hx)
    | (show (popRegs (r₁.ov _ _) rs.reverse).ymmHi = (popRegs (r₂.ov _ _) rs.reverse).ymmHi
       rw [sh₁, sh₂]; exact hy)
    | (show (popRegs (r₁.ov _ _) rs.reverse).zmmHi = (popRegs (r₂.ov _ _) rs.reverse).zmmHi
       rw [sh₁, sh₂]; exact hz)
    | (show (popRegs (r₁.ov _ _) rs.reverse).ymmH = (popRegs (r₂.ov _ _) rs.reverse).ymmH
       rw [sh₁, sh₂]; exact hyH)
    | (show (popRegs (r₁.ov _ _) rs.reverse).zmmHiH = (popRegs (r₂.ov _ _) rs.reverse).zmmHiH
       rw [sh₁, sh₂]; exact hzH)
    | (show (popRegs (r₁.ov _ _) rs.reverse).mxcsr = (popRegs (r₂.ov _ _) rs.reverse).mxcsr
       rw [sh₁, sh₂]; exact hmx)
    | (show (popRegs (r₁.ov _ _) rs.reverse).kreg = (popRegs (r₂.ov _ _) rs.reverse).kreg
       rw [sh₁, sh₂]; exact hk)
    | skip
  · show lose (overlay (slots rs s₁) (saveIn rs s₁).mem r₁.mem) (r₁.gpr .rsp) _ r₁.unknowns x =
      lose (overlay (slots rs s₂) (saveIn rs s₂).mem r₂.mem) (r₂.gpr .rsp) _ r₂.unknowns x
    rw [hrsp, hU, hsl]
    refine lose_congr _ _ _ ?_
    simp only [overlay]
    split
    · exact hpm x (by rw [saveIn_rd, saveIn_wr]; exact hx')
    · exact hm x (by rw [rd₁, wr₁, saveIn0_rd, saveIn0_wr]; exact hx')
  · obtain ⟨c₁, z₁, s₁f, o₁⟩ := hfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (popRegs (r₁.ov _ _) rs.reverse).cf ≠ none; rw [sh₁]; exact c₁
    · show (popRegs (r₁.ov _ _) rs.reverse).zf ≠ none; rw [sh₁]; exact z₁
    · show (popRegs (r₁.ov _ _) rs.reverse).sf ≠ none; rw [sh₁]; exact s₁f
    · show (popRegs (r₁.ov _ _) rs.reverse).of ≠ none; rw [sh₁]; exact o₁

/-- On x86-64 no result type is extended (`abi.retExt`), so every code returns
its result as the calling convention requires. -/
theorem RetAbi.x86_64 (c : Prog isa) (k : Contract isa) : RetAbi target c k :=
  fun ty _ h => by cases ty <;> cases h

/-- `Verified.withSave` and `NoResidue.withSave` together. -/
theorem VerifiedScrubbed.withSave {rs : List Reg} (hrs : SaveRegs rs) {c : Prog isa}
    {kin kout : Contract isa} {D rb : Nat} (h : VerifiedScrubbed target c kin rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ D)
    (hD : 8 * rs.length + D + 8 ≤ 2 ^ 64)
    (hroom : ∀ s, kout.pre s → SaveRoom rs D s)
    (hpre : ∀ s, kout.pre s → kin.pre (saveIn0 rs s))
    (hpost : ∀ s r, kout.pre s → r.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) →
      kin.post (saveIn0 rs s) r → kout.post s (saveEnd rs s r))
    (hpub : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      s₁.gpr .rsp = s₂.gpr .rsp ∧ kin.pub (saveIn0 rs s₁) (saveIn0 rs s₂))
    (hsy : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, kout.pre s) :
    VerifiedScrubbed target (withSave rs c) kout rb :=
  ⟨Verified.withSave hrs h.verified hsp hd hD hroom hpre hpost hpub hsat,
    NoResidue.withSave hrs h.verified h.noResidue hsp hd hroom hpre hpub hsy,
    RetAbi.x86_64 _ _⟩

/-- `withSave` writes `rsp` only in its frame if its code does. -/
theorem withSave_spSafe (rs : List Reg) {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (VG.Impl.Save.X86_64.withSave rs c).all (fun i => !isa.writesSp i) = true := by
  cases rs with
  | nil => exact h
  | cons r rs =>
    show (!isa.writesSp (.save (r :: rs)) && c.all _ && !isa.writesSp (.restore (r :: rs))) = true
    rw [h]; rfl

theorem saveRegs_saved : SaveRegs saved := ⟨List.cons_ne_nil _ _, by decide, fun _ h => h⟩

/-- `rbp` alone: the frame a function called from outside needs, whatever else
it writes, so that a stack walk goes on to its caller (`TCB/Unwind.lean`). -/
theorem saveRegs_rbp : SaveRegs [.rbp] := ⟨List.cons_ne_nil _ _, by decide, by decide⟩


/-! ## Contracts of the calling convention -/

private theorem regArgs_saveIn0 (sig : Sig) (rs : List Reg) (s : State) :
    regArgs sig (saveIn0 rs s) = regArgs sig s := by
  have ha : ∀ q ∈ argRegs, q ≠ .rsp := by decide
  exact List.map_congr_left fun q hq => saveIn_gpr s (ha q (List.mem_of_mem_take hq))

theorem saveIn0_rsp_toNat {rs : List Reg} {s : State} (hn : 8 * rs.length ≤ (s.gpr .rsp).toNat) :
    ((saveIn0 rs s).gpr .rsp).toNat = (s.gpr .rsp).toNat - 8 * rs.length := by
  rw [saveIn0_gpr, saveIn_rsp, toNat_sub_ofNat hn]

/-- The bytes of the contract's reserved stack after the push lie in the
stack it reserved before. -/
theorem saveIn0_reserved {rs : List Reg} (hrs : SaveRegs rs) (s : State) (stack : Nat) :
    ∀ r ∈ (⟨(saveIn0 rs s).gpr .rsp, 8⟩ :: stackBelow ((saveIn0 rs s).gpr .rsp) stack : List Region),
      Region.Sub r (below (s.gpr .rsp) (stack + 8 * rs.length)) := by
  have hn : 1 ≤ rs.length := List.length_pos_iff.mpr hrs.1
  rw [saveIn0_gpr, saveIn_rsp]
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Offset.sub_below _ (by omega_using []) (by omega_using [hn])
  · cases stack with
    | zero => exact absurd hr List.not_mem_nil
    | succ m =>
      change r ∈ [_] at hr
      rw [List.mem_singleton] at hr; subst hr
      rw [Nat.add_comm (m + 1)]
      exact below_below_sub _ _ _

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat}

/-- Code verified for a function whose arguments are all in registers, with
`stack` bytes of stack, is verified, and returns without secret residue, in
a frame that saves `rs`, with `8 * rs.length` more bytes of stack, if its
postcondition reads the memory on return only within the function's buffers
(`hpostOut`, as its cleanup needs), and it calls no function indirectly
(`hi`). -/
theorem VerifiedScrubbed.withSaveRegs {rs : List Reg} (hrs : SaveRegs rs) {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract abi pre post wa stack) rb)
    (hk : (sig.words abi.ptrBits).length ≤ 6)
    (hst : 8 * rs.length + stack + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hi : UpperLock.inames c = [])
    {rb' : Nat} (hpostOut : Scrub.PostOut (sig.contract abi pre post wa (stack + 8 * rs.length)) rb')
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 8 * rs.length)).pre s)
    (hl : Sig.noLists sig.params = true := by decide) :
    VerifiedScrubbed target (VG.Impl.Save.X86_64.withSave rs c)
      (sig.contract abi pre post wa (stack + 8 * rs.length)) rb := by
  have hn : 1 ≤ rs.length := List.length_pos_iff.mpr hrs.1
  have hlen := regArgs_length sig
  -- What the precondition before the push says.
  have hpre0 : ∀ s, (sig.contract abi pre post wa (stack + 8 * rs.length)).pre s →
      stack + 8 * rs.length ≤ (s.gpr .rsp).toNat ∧
      s.rd = ((Sig.bufs sig.params (regArgs sig s)).filter (!·.2)).map (·.1) ∧
      s.wr = ((Sig.bufs sig.params (regArgs sig s)).filter (·.2)).map (·.1) ∧
      (Sig.bufs sig.params (regArgs sig s)).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ a ∈ Sig.bufs sig.params (regArgs sig s),
        a.1.Disjoint ⟨s.gpr .rsp, 8⟩ ∧ a.1.Disjoint (below (s.gpr .rsp) (stack + 8 * rs.length))) ∧
      (∀ a ∈ Sig.bufs sig.params (regArgs sig s), a.1.base.toNat + a.1.len ≤ 2 ^ 64) ∧
      Curry.apply (sig.words abi.ptrBits) pre (regArgs sig s) s.mem := by
    intro s hs
    rw [pre_regs hk hl] at hs
    obtain ⟨hwf, hrd, hwr, hpw, hres, hb, hp⟩ := hs
    refine ⟨by omega_using [hwf, hn], hrd, hwr, hpw, fun a ha => ⟨?_, ?_⟩, hb, hp⟩
    · exact (hres _ (List.mem_cons_self ..) a ha).symm
    · refine (hres _ (List.mem_cons_of_mem _ ?_) a ha).symm
      rw [stackBelow_pos _ (by omega_using [hn])]; exact List.mem_singleton_self _
  -- Buffers are the regions of the state.
  have hreg : ∀ s, (sig.contract abi pre post wa (stack + 8 * rs.length)).pre s →
      ∀ r ∈ s.rd ++ s.wr, ∃ a ∈ Sig.bufs sig.params (regArgs sig s), a.1 = r := by
    intro s hs r hr
    obtain ⟨-, hrd, hwr, -⟩ := hpre0 s hs
    rw [hrd, hwr] at hr
    rcases List.mem_append.mp hr with hr | hr <;>
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      exact ⟨a, (List.mem_filter.mp ha).1, rfl⟩
  have hroom : ∀ s, (sig.contract abi pre post wa (stack + 8 * rs.length)).pre s → SaveRoom rs stack s := by
    intro s hs
    obtain ⟨hwf, -, -, -, hres, -⟩ := hpre0 s hs
    refine ⟨by omega_using [hwf], fun r hr => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hreg s hs r hr
    exact ⟨(hres a ha).2, (hres a ha).1⟩
  have hpre : ∀ s, (sig.contract abi pre post wa (stack + 8 * rs.length)).pre s →
      (sig.contract abi pre post wa stack).pre (saveIn0 rs s) := by
    intro s hs
    obtain ⟨hwf, hrd, hwr, hpw, hres, hb, hp⟩ := hpre0 s hs
    rw [pre_regs hk hl, regArgs_saveIn0, saveIn0_rd, saveIn0_wr, saveIn0_mem,
      saveIn0_rsp_toNat (by omega_using [hwf])]
    refine ⟨Or.inr (by omega_using [hwf]), hrd, hwr, hpw, fun r hr a ha => ?_, hb, hp⟩
    exact ((hres a ha).2.symm.sub_left (saveIn0_reserved hrs s stack r hr))
  have hpost : ∀ s r, (sig.contract abi pre post wa (stack + 8 * rs.length)).pre s →
      r.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) →
      (sig.contract abi pre post wa stack).post (saveIn0 rs s) r →
      (sig.contract abi pre post wa (stack + 8 * rs.length)).post s (saveEnd rs s r) := by
    intro s r hs hr hq
    obtain ⟨-, hrd, hwr, -, hres, -⟩ := hpre0 s hs
    -- The postcondition holds of the state the code leaves, which the pop
    -- changes only outside the buffers and not in `rax`.
    have hq' : (sig.contract abi pre post wa (stack + 8 * rs.length)).post s r := by
      rw [post_regs hk, regArgs_saveIn0, saveIn0_mem] at hq
      rw [post_regs hk]; exact hq
    refine hpostOut s r (saveEnd rs s r) hs hq' (fun a ⟨q, hq₁, ha⟩ => ?_) ?_
    · obtain ⟨b, hb, rfl⟩ := hreg s hs q hq₁
      have hns : ¬ (slots rs s).Contains a 1 := slots_disjoint (hres b hb).2 a ha
      show lose (overlay (slots rs s) (saveIn rs s).mem r.mem) (r.gpr .rsp) _ _ a = r.mem a
      simp only [lose, overlay, hns, ite_false]
      rw [hr]
      have : ¬ (a - (s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length))).toNat < 8 * rs.length := fun h' =>
        hns (by simp only [slots, Region.Contains]; omega_using [h'])
      simp only [this, ite_false]
    · have hx : (saveEnd rs s r).gpr .rax = r.gpr .rax :=
        (popRegs_eq _ rs.reverse).2.2.2 .rax (by decide) fun hm => hrs.rax (List.mem_reverse.mp hm)
      rw [hx]
  have hpub : ∀ s₁ s₂, (sig.contract abi pre post wa (stack + 8 * rs.length)).pre s₁ →
      (sig.contract abi pre post wa (stack + 8 * rs.length)).pre s₂ →
      (sig.contract abi pre post wa (stack + 8 * rs.length)).pub s₁ s₂ →
      s₁.gpr .rsp = s₂.gpr .rsp ∧
        (sig.contract abi pre post wa stack).pub (saveIn0 rs s₁) (saveIn0 rs s₂) := by
    intro s₁ s₂ _ _ hp
    rw [pub_regs hk hl] at hp
    obtain ⟨⟨hsp', hmx⟩, ha⟩ := hp
    refine ⟨hsp', ?_⟩
    rw [pub_regs hk hl, regArgs_saveIn0, regArgs_saveIn0, saveIn0_mxcsr, saveIn0_mxcsr, saveIn0_gpr,
      saveIn0_gpr, saveIn_rsp, saveIn_rsp, hsp']
    exact ⟨⟨rfl, hmx⟩, ha⟩
  exact VerifiedScrubbed.withSave hrs h hsp hd (by omega_using [hst]) hroom hpre hpost hpub
    (fun _ _ _ _ _ n hn' => by rw [hi] at hn'; exact absurd hn' List.not_mem_nil) hsat

end

end VG.X86_64
