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
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch

/-!
# Saving the caller's registers in a frame (x86-64)

The code `withSave rs c` runs `c` inside a frame whose push saves `rs`
(`Impl/Save/X86_64.lean`). `c` runs from the state after the push, with the
regions of the state before it (`saveIn`): the push adds a region of no bytes
at the head of the writable regions, which permits nothing, and the run from
there is the run with it (`Exec.widen`). The saveSlots are below the stack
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
    have hb : ((saveOut rs s).gpr .rsp).toNat + 8 * rs.length < 2 ^ 64 := by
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

/-- A frame's push stores only in the frame. -/
theorem push_ov {H : Region} {hv : Mem} (i : Instr) (s : State) (hk : i.frameBytes ≤ 2 ^ 64)
    (hm : Miss H (s.gpr .rsp - BitVec.ofNat 64 i.frameBytes) i.frameBytes) :
    isa.push i (s.ov H hv) = (isa.push i s).map (State.ov H hv) := by
  cases i <;> simp only [isa, push, Option.map_none]
  case allocDyn r tmp max =>
    split <;> split <;> rename_i h₁ h₂
    · have hw : Miss H (s.gpr .rsp - BitVec.ofNat 64 ((s.gpr r).toNat + 8)) 8 :=
        (Miss.below (b := (s.gpr r).toNat + 8) hm (by simp only [Instr.frameBytes]; omega_using [h₂.2.1]) hk).zero
          (by omega_using [h₂.2.2.2.1, (s.gpr Reg.rsp).isLt]) (by omega_using [])
      rw [Option.map_some]
      simp only [State.ov_gpr, State.ov_mem, overlay_writeW (w := 64) hw]
      rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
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

/-- A frame's pop loads only from the frame, which it releases: the bytes from
`rsp` to the end of the region at the head of the push's writable regions. -/
theorem pop_ov {H : Region} {hv : Mem} (j : Instr) (s₁ s₂ : State)
    (hm : ∀ f : Region, s₁.wr.head? = some f →
      (f.base - s₁.gpr .rsp).toNat + f.len ≤ 2 ^ 64 ∧
        Miss H (s₂.gpr .rsp) ((f.base - s₁.gpr .rsp).toNat + f.len)) :
    isa.pop j (s₁.ov H hv) (s₂.ov H hv) = (isa.pop j s₁ s₂).map (State.ov H hv) := by
  cases j <;> simp only [isa, pop, Option.map_none]
  case addRsp bytes =>
    split <;> split <;> rename_i h₁ h₂
    · obtain ⟨-, hm'⟩ := hm _ h₂.2.2.2.2.2
      simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add] at hm'
      rw [Option.map_some]
      simp only [State.ov_mem, State.ov_gpr, State.ov_unknowns, lose_ov _ hm']; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  case pop r k =>
    split <;> split <;> rename_i h₁ h₂
    · obtain ⟨hk, hm'⟩ := hm _ h₂.2.2.2.2
      simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add] at hk hm'
      rw [Option.map_some, popReg_ov r k s₂ hk hm']
      simp only [State.ov_mem, State.ov_gpr, State.ov_unknowns, lose_ov _ hm']; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  case restore rs =>
    split <;> split <;> rename_i h₁ h₂
    · obtain ⟨hk, hm'⟩ := hm _ h₂.2.2.2.2.2
      rw [BitVec.add_comm (s₁.gpr .rsp), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega_using [h₂.2.2.1]), Nat.add_zero] at hk hm'
      rw [Option.map_some, popRegs_ov rs.reverse s₂ (by rw [List.length_reverse]; exact hk)
        (by rw [List.length_reverse]; exact hm')]
      simp only [State.ov_mem, State.ov_gpr, State.ov_unknowns, lose_ov _ hm']; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  case freeDyn =>
    simp only [State.ov_wr]
    cases hd : s₁.wr.head? with
    | none => rfl
    | some f =>
      obtain ⟨b, v⟩ := f
      obtain ⟨hk, hm'⟩ := hm _ hd
      simp only [State.ov_gpr, State.ov_mem, State.ov_unknowns, apply_ite (Option.map (State.ov H hv)),
        Option.map_some, Option.map_none]
      by_cases hb : b = s₁.gpr .rsp + 8
      · simp only at hm' hk
        rw [hb, BitVec.add_comm _ (8 : Addr), BitVec.add_sub_cancel,
          show ((8 : Addr)).toNat = 8 from rfl, Nat.add_comm 8] at hm' hk
        simp only [overlay_readW (w := 64) (by decide) (Miss.zero hm' hk (m := 8) (by omega_using []))]
        split
        · simp only [Option.some.injEq, lose_ov _ hm']; rfl
        · rfl
      · simp only [hb, false_and, ↓reduceIte]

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
    obtain ⟨_, r₁, -, -, -⟩ := push_eq hp
    obtain ⟨n, k, hn, hk, hns, e₁, w₁, -⟩ := push_frameD hp
    have hpm : Miss H (s₀.gpr .rsp - BitVec.ofNat 64 i.frameBytes) i.frameBytes :=
      hm.below (Nat.le_add_left _ _) hd
    have hnm : Miss H (s₀.gpr .rsp - BitVec.ofNat 64 n) n := hpm.below hn (by omega_using [hd])
    have hkn : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk, hns, (s₀.gpr Reg.rsp).isLt])]
    have hc₁ : Clear H s₁ := by
      intro r hr
      rw [r₁, w₁] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hc r (List.mem_append_left _ hr)
      · rcases List.mem_cons.mp hr with rfl | hr
        · rw [e₁]; exact (hnm.sub (k := k) (m := n - k) (by omega_using [hk]) (by omega_using [hn, hd])).disjoint
        · exact hc r (List.mem_append_right _ hr)
    have hb₁ : Miss H (s₁.gpr .rsp - BitVec.ofNat 64 b.x86_64Depth) b.x86_64Depth := by
      rw [e₁]; exact (hm.below (b := b.x86_64Depth + n) (by omega_using [hn]) hd).inner (by omega_using [hn, hd])
    have hq' : ∀ f : Region, s₁.wr.head? = some f →
        (f.base - s₁.gpr .rsp).toNat + f.len ≤ 2 ^ 64 ∧
          Miss H (s₂.gpr .rsp) ((f.base - s₁.gpr .rsp).toNat + f.len) := by
      intro f hf
      rw [w₁, List.head?_cons, Option.some.injEq] at hf
      subst hf
      simp only
      rw [BitVec.add_comm (s₁.gpr .rsp), BitVec.add_sub_cancel, hkn, Nat.add_sub_cancel' hk,
        Exec.rsp hb hx, e₁]
      exact ⟨by omega_using [hn, hd], hnm⟩
    have hp' : isa.push i (s₀.ov H hv) = some (s₁.ov H hv) := by
      rw [push_ov i s₀ (by omega_using [hd]) hpm, hp]; rfl
    have hq'' : isa.pop j (s₁.ov H hv) (s₂.ov H hv) = some (s₃.ov H hv) := by
      rw [pop_ov j s₁ s₂ hq', hq]; rfl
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
with the memory before it. Its contract then says nothing of the saveSlots, which
it never reaches, and the run from the state after the push is that run with
the saveSlots' bytes overlaid (`Exec.ov`). -/

/-- The saveSlots of a frame that saves `rs`, below the stack pointer of `s`. -/
def saveSlots (rs : List Reg) (s : State) : Region :=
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
    (saveIn0 rs s).ov (saveSlots rs s) (saveIn rs s).mem = saveIn rs s := by
  have hf := (pushRegs_mem s rs h.rsp hn).1
  have hm : overlay (saveSlots rs s) (saveIn rs s).mem s.mem = (saveIn rs s).mem := by
    funext x
    simp only [overlay]
    split
    · rfl
    · rename_i hx
      exact (hf x fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hx).symm
  show { saveIn rs s with mem := overlay (saveSlots rs s) (saveIn rs s).mem s.mem } = saveIn rs s
  rw [hm]

/-- No byte of the stack the code uses is a slot. -/
theorem slots_miss {rs : List Reg} {s : State} {D : Nat} (hn : D + 8 * rs.length ≤ (s.gpr .rsp).toNat) :
    Miss (saveSlots rs s) ((saveIn rs s).gpr .rsp - BitVec.ofNat 64 D) D := by
  have hlt := (s.gpr .rsp).isLt
  rw [saveIn_rsp]
  exact Miss.of_disjoint (Offset.base_disjoint_below _ (by omega_using [hn, hlt]))

/-- Disjoint from the `D + 8 * rs.length` bytes below the stack pointer,
a region is disjoint from the saveSlots. -/
theorem slots_disjoint {rs : List Reg} {s : State} {D : Nat} {r : Region}
    (h : r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length))) : r.Disjoint (saveSlots rs s) :=
  fun x h₁ h₂ => h x h₁ (Offset.sub_below _ (Nat.le_add_left _ _) (by omega_using []) x h₂)

/-- A run of the code from `saveIn0 rs s` is, with the saveSlots overlaid, its
run from `saveIn rs s`. -/
theorem saveIn0_lift {rs : List Reg} (h : SaveRegs rs) {c : Prog isa} (hsp : SpSafe c)
    {s : State} {D : Nat} (hn : D + 8 * rs.length ≤ (s.gpr .rsp).toNat) (hd : c.x86_64Depth ≤ D)
    (hcl : ∀ r ∈ s.rd ++ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)))
    {t : List Leak} {r : State} (he : Exec isa c (saveIn0 rs s) t r) :
    Exec isa c (saveIn rs s) t (r.ov (saveSlots rs s) (saveIn rs s).mem) := by
  have hlt := (s.gpr .rsp).isLt
  have hx := Exec.ov (H := saveSlots rs s) (hv := (saveIn rs s).mem) he hsp (by omega_using [hd, hn, hlt])
    (fun q hq => by rw [saveIn0_rd, saveIn0_wr] at hq; exact slots_disjoint (hcl q hq))
    (by rw [saveIn0_gpr]; exact (slots_miss (D := D) hn).below hd (by omega_using [hn, hlt]))
  rw [saveIn0_ov h (s := s) (by omega_using [hn])] at hx
  exact hx

/-- The region a frame's contract keeps clear: the stack its code uses, the
saveSlots, and the return address. -/
def SaveRoom (rs : List Reg) (D : Nat) (s : State) : Prop :=
  D + 8 * rs.length ≤ (s.gpr .rsp).toNat ∧
    ∀ r ∈ s.rd ++ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)) ∧ r.Disjoint ⟨s.gpr .rsp, 8⟩

/-- The state after the frame, from the state `r` its code leaves from
`saveIn0 rs s`. -/
def saveEnd (rs : List Reg) (s r : State) : State :=
  saveRes rs s (r.ov (saveSlots rs s) (saveIn rs s).mem)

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
          (isa.addrs (.restore rs) (r.ov (saveSlots rs s) (saveIn rs s).mem)).map .addr) (saveEnd rs s r) ∧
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
  obtain ⟨-, hU⟩ := Scrub.Exec.unknowns_agree f₁ [] [] f₂ (SpSafe.of_all hsp)
    (by intro n hn; rw [saveIn0_syms, saveIn0_syms]; exact hsy s₁ s₂ h₁ h₂ hp n hn)
    (by simp only [saveIn0_gpr, saveIn, (pushRegs_eq _ rs).2.2.1, hsp']) hun
    (by rw [List.append_nil, List.append_nil]; exact hct _ _ _ _ _ _ (hpre s₁ h₁) (hpre s₂ h₂) hpi f₁ f₂)
  obtain ⟨hrd, hwr, hg, -⟩ := ho
  obtain ⟨-, -, hg', hax', hcf, hzf, hsf, hof, hx, hy, hz, hyH, hzH, hmx, hk, hm⟩ := hor
  have hpm := hpo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨rd₁, wr₁⟩ := Exec.rdwr f₁
  have hrsp : r₁.gpr .rsp = r₂.gpr .rsp := by
    rw [← State.ov_gpr (saveSlots rs s₁) (saveIn rs s₁).mem r₁, ← State.ov_gpr (saveSlots rs s₂) (saveIn rs s₂).mem r₂,
      rsp₁, rsp₂, hsp']
  have hsl : saveSlots rs s₁ = saveSlots rs s₂ := by simp only [saveSlots, hsp']
  have sh₁ := popRegs_shape (r₁.ov (saveSlots rs s₁) (saveIn rs s₁).mem) rs.reverse
  have sh₂ := popRegs_shape (r₂.ov (saveSlots rs s₂) (saveIn rs s₂).mem) rs.reverse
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
  · show lose (overlay (saveSlots rs s₁) (saveIn rs s₁).mem r₁.mem) (r₁.gpr .rsp) _ r₁.unknowns x =
      lose (overlay (saveSlots rs s₂) (saveIn rs s₂).mem r₂.mem) (r₂.gpr .rsp) _ r₂.unknowns x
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
      have hns : ¬ (saveSlots rs s).Contains a 1 := slots_disjoint (hres b hb).2 a ha
      show lose (overlay (saveSlots rs s) (saveIn rs s).mem r.mem) (r.gpr .rsp) _ _ a = r.mem a
      simp only [lose, overlay, hns, ite_false]
      rw [hr]
      have : ¬ (a - (s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length))).toNat < 8 * rs.length := fun h' =>
        hns (by simp only [saveSlots, Region.Contains]; omega_using [h'])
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

/-! ## Every calling convention of an artifact

A contract under `(abi.withConsts cs).withTables sig ts`, the convention of
every x86-64 artifact (`Unscrubbed.ofSig`), sees the state through its
regions, memory, symbols and argument registers, which a push changes none
of, and through `rsp`, which only its reserved stack and its public data
mention: `SaveAbi` says what a save frame needs of it. -/

theorem argRegs_saveIn0 (rs : List Reg) (s : State) (k : Nat) :
    (argRegs.take k).map (saveIn0 rs s).gpr = (argRegs.take k).map s.gpr := by
  have ha : ∀ q ∈ argRegs, q ≠ .rsp := by decide
  exact List.map_congr_left fun q hq => saveIn_gpr s (ha q (List.mem_of_mem_take hq))

theorem fnAddr_saveIn0 (rs : List Reg) (s : State) (f : String) :
    isa.fnAddr (saveIn0 rs s) f = isa.fnAddr s f := by
  show (saveIn0 rs s).syms f = s.syms f
  rw [saveIn0_syms]

theorem tableWords_saveIn0 (rs : List Reg) (s : State) (T : FnTable) :
    T.words isa (saveIn0 rs s) = T.words isa s := by
  show List.map (isa.fnAddr (saveIn0 rs s)) T.fns ++ T.data = List.map (isa.fnAddr s) T.fns ++ T.data
  rw [show isa.fnAddr (saveIn0 rs s) = isa.fnAddr s from funext (fnAddr_saveIn0 rs s)]

/-- The values of at most six words of arguments, under a convention whose
arguments are `abi`'s. -/
theorem abi_args_regs {ws : List Nat} (hk : ws.length ≤ 6) :
    abi.args ws = some fun s => (argRegs.take ws.length).map s.gpr := by
  have hk' : ws.length ≤ argRegs.length := hk
  simp only [abi, hk', ite_true]

theorem abi_argArea_regs {ws : List Nat} (hk : ws.length ≤ 6) (s : State) : abi.argArea ws s = [] := by
  have h0 : ws.length - argRegs.length = 0 := by
    have : argRegs.length = 6 := rfl
    omega_using [hk, this]
  simp only [abi, h0, ite_true]

/-- What a save frame needs of a calling convention, for a function whose
arguments are all in registers: its readable regions are the state's, its
reserved stack after the push lies in the one before, and its public data
of two states is that of the states after the push. -/
structure SaveAbi (A : Abi isa) : Prop where
  rd : ∀ rs s, A.rd (saveIn0 rs s) = A.rd s
  wf : ∀ ws n rs s, SaveRegs rs → ws.length ≤ 6 → A.wf ws (n + 8 * rs.length) s →
    A.wf ws n (saveIn0 rs s)
  pub : ∀ rs s₁ s₂, A.pub s₁ s₂ → A.pub (saveIn0 rs s₁) (saveIn0 rs s₂)
  mono : ∀ ws n k s, A.wf ws (n + k) s → A.wf ws n s

theorem abi_wf_saveIn0 {ws : List Nat} {n : Nat} {rs : List Reg} {s : State} (hrs : SaveRegs rs)
    (hk : ws.length ≤ 6) (h : abi.wf ws (n + 8 * rs.length) s) :
    abi.wf ws n (saveIn0 rs s) ∧ n + 8 * rs.length ≤ (s.gpr .rsp).toNat := by
  have hn : 1 ≤ rs.length := List.length_pos_iff.mpr hrs.1
  have hle : n + 8 * rs.length ≤ (s.gpr .rsp).toNat := by
    rcases Scrub.abi_wf_stack h with h | h
    · omega_using [h, hn]
    · exact h
  refine ⟨?_, hle⟩
  have hk' : ws.length ≤ argRegs.length := hk
  simp only [abi, hk', ite_true]
  cases n with
  | zero => trivial
  | succ m =>
    show m + 1 ≤ ((saveIn0 rs s).gpr .rsp).toNat
    rw [saveIn0_rsp_toNat (by omega_using [hle])]
    omega_using [hle]

/-- `abi.wf` holds of less stack if it holds of more. -/
theorem abi_wf_iff {ws : List Nat} {n : Nat} {s : State} :
    abi.wf ws n s ↔ (n = 0 ∨ n ≤ (s.gpr .rsp).toNat) ∧
      (ws.length ≤ argRegs.length ∨ (s.gpr .rsp).toNat + 8 * (ws.length - argRegs.length + 1) ≤ 2 ^ 64) := by
  by_cases hc : ws.length ≤ argRegs.length <;> cases n <;> simp [abi, hc]

theorem abi_wf_mono {ws : List Nat} {n k : Nat} {s : State} (h : abi.wf ws (n + k) s) : abi.wf ws n s := by
  rw [abi_wf_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  rcases h1 with h1 | h1
  · exact .inl (by omega_using [h1])
  · by_cases h0 : n = 0
    · exact .inl h0
    · exact .inr (by omega_using [h1])

/-- The reserved stack of `abi` for `n` bytes lies in that for `n + k`. -/
theorem abi_reserved_mono {n k : Nat} {s : State} (hk : n + k < 2 ^ 64) {t : Region}
    (h : ∀ r ∈ abi.reserved (n + k) s, t.Disjoint r) : ∀ r ∈ abi.reserved n s, t.Disjoint r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h _ (List.mem_cons_self ..)
  · cases n with
    | zero => simp [stackBelow] at hr
    | succ m =>
      simp only [stackBelow, List.mem_singleton] at hr
      subst hr
      have hb := h (below (s.gpr .rsp) (m + 1 + k)) (List.mem_cons_of_mem _ (by
        show _ ∈ stackBelow _ _
        rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _))
      refine hb.sub_right fun x hx => ?_
      have := Offset.below_sub_below (s.gpr .rsp) (m := m + 1) (d := 0) (r := m + 1 + k) (by omega_using []) hk x hx
      simpa using this

theorem SaveAbi.plain : SaveAbi abi where
  rd rs s := saveIn0_rd rs s
  wf _ _ _ _ hrs hk h := (abi_wf_saveIn0 hrs hk h).1
  pub rs s₁ s₂ h := by
    obtain ⟨hsp, hmx⟩ := h
    refine ⟨?_, ?_⟩
    · rw [saveIn0_gpr, saveIn0_gpr, saveIn_rsp, saveIn_rsp, hsp]
    · rw [saveIn0_mxcsr, saveIn0_mxcsr]; exact hmx
  mono _ _ _ _ h := abi_wf_mono h

/-- The reserved stack after the push lies in the one before. -/
theorem abi_reserved_saveIn0 {rs : List Reg} (hrs : SaveRegs rs) (s : State) (n : Nat) {t : Region}
    (h : ∀ r ∈ abi.reserved (n + 8 * rs.length) s, t.Disjoint r) :
    ∀ r ∈ abi.reserved n (saveIn0 rs s), t.Disjoint r := by
  have hn : 1 ≤ rs.length := List.length_pos_iff.mpr hrs.1
  intro r hr
  have hb : t.Disjoint (below (s.gpr .rsp) (n + 8 * rs.length)) := by
    refine h _ (List.mem_cons_of_mem _ ?_)
    show _ ∈ stackBelow _ _
    rw [stackBelow_pos _ (by omega_using [hn])]; exact List.mem_singleton_self _
  exact (hb.symm.sub_left (saveIn0_reserved hrs s n r hr)).symm

theorem SaveAbi.consts (cs : List (String × List (BitVec 64))) : SaveAbi (abi.withConsts cs) := by
  cases cs with
  | nil => exact SaveAbi.plain
  | cons c cs =>
    refine ⟨fun rs s => ?_, fun ws n rs s hrs hk h => ?_, fun rs s₁ s₂ h => ?_, fun ws n k s h => ?_⟩
    · show (abi.rd (saveIn0 rs s)).take _ = (abi.rd s).take _
      rw [show abi.rd (saveIn0 rs s) = abi.rd s from saveIn0_rd rs s]
    · obtain ⟨hw, hdrop, hheld, hdis, hal⟩ := h
      have hrd : abi.rd (saveIn0 rs s) = abi.rd s := saveIn0_rd rs s
      have hsy : (fun name => (saveIn0 rs s).syms name) = fun name => s.syms name := by
        rw [saveIn0_syms]
      refine ⟨(abi_wf_saveIn0 hrs hk hw).1, ?_, ?_, fun t ht => ?_, ?_⟩
      · show (abi.rd (saveIn0 rs s)).drop _ = Abi.constRegions (fun name => (saveIn0 rs s).syms name) _
        rw [hrd, hsy]; exact hdrop
      · show Abi.constsHeld (saveIn0 rs s).mem (fun name => (saveIn0 rs s).syms name) _
        rw [saveIn0_mem, hsy]; exact hheld
      · change t ∈ Abi.constRegions (fun name => (saveIn0 rs s).syms name) _ at ht
        rw [hsy] at ht
        obtain ⟨hb, hwr, hres⟩ := hdis t ht
        refine ⟨hb, fun r hr => hwr r ?_, abi_reserved_saveIn0 hrs s n hres⟩
        change r ∈ (saveIn0 rs s).wr at hr
        rw [saveIn0_wr] at hr; exact hr
      · show ∀ t ∈ Abi.constRegions (fun name => (saveIn0 rs s).syms name) _, _
        rw [hsy]; exact hal
    · obtain ⟨hp, hc⟩ := h
      refine ⟨SaveAbi.plain.pub rs s₁ s₂ hp, fun x hx => ?_⟩
      show (saveIn0 rs s₁).syms x.1 = (saveIn0 rs s₂).syms x.1
      rw [saveIn0_syms, saveIn0_syms]; exact hc x hx
    · obtain ⟨hw, hdrop, hheld, hdis, hal⟩ := h
      have hlt : n + k < 2 ^ 64 := by
        rcases Scrub.abi_wf_stack hw with h0 | h0
        · omega_using [h0]
        · have := (s.gpr .rsp).isLt; omega_using [h0, this]
      exact ⟨abi_wf_mono hw, hdrop, hheld, fun t ht => ⟨(hdis t ht).1, (hdis t ht).2.1,
        abi_reserved_mono hlt (hdis t ht).2.2⟩, hal⟩

theorem SaveAbi.tables {A : Abi isa} (hA : Scrub.ScrubAbi A) (hS : SaveAbi A) {sig : Sig}
    (hk : (sig.words A.ptrBits).length ≤ 6) (ts : List (String × List FnTable)) :
    SaveAbi (A.withTables sig ts) := by
  cases ts with
  | nil => exact hS
  | cons t ts =>
    refine ⟨hS.rd, fun ws n rs s hrs hk' h => ?_, fun rs s₁ s₂ h => ?_,
      fun ws n k s h => ⟨hS.mono ws n k s h.1, h.2⟩⟩
    · obtain ⟨hw, ht, hf⟩ := h
      refine ⟨hS.wf ws n rs s hrs hk' hw, ?_, ?_⟩
      · rw [hA.args, abi_args_regs hk'] at ht ⊢
        simp only [argRegs_saveIn0, hA.mem, saveIn0_mem, tableWords_saveIn0]
        rw [hA.mem] at ht; exact ht
      · show List.Pairwise (fun f g => f ≠ g → isa.fnAddr (saveIn0 rs s) f ≠ isa.fnAddr (saveIn0 rs s) g) _
        rw [show isa.fnAddr (saveIn0 rs s) = isa.fnAddr s from funext (fnAddr_saveIn0 rs s)]; exact hf
    · obtain ⟨hp, hf, ht⟩ := h
      refine ⟨hS.pub rs s₁ s₂ hp, fun f hf' => ?_, ?_⟩
      · rw [fnAddr_saveIn0, fnAddr_saveIn0]; exact hf f hf'
      · have hk'' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by
          rw [List.length_map]; exact hk
        rw [hA.args, abi_args_regs hk''] at ht ⊢
        simp only [argRegs_saveIn0, hA.mem, saveIn0_mem, tableWords_saveIn0]
        rw [hA.mem, hA.mem] at ht; exact ht

/-- The calling convention of every x86-64 artifact whose arguments are all
in registers. -/
theorem SaveAbi.of (cs : List (String × List (BitVec 64))) {sig : Sig}
    (hk : (sig.words abi.ptrBits).length ≤ 6) (ts : List (String × List FnTable)) :
    SaveAbi ((abi.withConsts cs).withTables sig ts) :=
  (SaveAbi.consts cs).tables (Scrub.ScrubAbi.consts cs) (by
    have : (abi.withConsts cs).ptrBits = abi.ptrBits := by cases cs <;> rfl
    rw [this]; exact hk) ts

/-- `withSave` of a function whose arguments are all in registers, under any
calling convention of an artifact (`SaveAbi.of`): its contract is the one
`c` meets, with the `8 * rs.length` bytes of the frame added to its stack.
Its postcondition reads the memory on return only within its buffers, and
of the result only its `rb'` bits (`hpostOut`), and its code calls
indirectly only functions whose addresses are public (`hsy`,
`Scrub.tablesCall_syms`). -/
theorem VerifiedScrubbed.withSaveAbi {A : Abi isa} (hA : Scrub.ScrubAbi A) (hS : SaveAbi A)
    {rs : List Reg} (hrs : SaveRegs rs) {c : Prog isa} {rb : Nat} {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool}
    {stack : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hk : (sig.words A.ptrBits).length ≤ 6)
    (hst : 8 * rs.length + stack + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hsy : ∀ s₁ s₂, (sig.contract A pre post wa (stack + 8 * rs.length) leak).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    {rb' : Nat} (hpostOut : Scrub.PostOut (sig.contract A pre post wa (stack + 8 * rs.length) leak) rb')
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 8 * rs.length) leak).pre s) :
    VerifiedScrubbed target (VG.Impl.Save.X86_64.withSave rs c)
      (sig.contract A pre post wa (stack + 8 * rs.length) leak) rb := by
  have hn : 1 ≤ rs.length := List.length_pos_iff.mpr hrs.1
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by
    rw [List.length_map]; exact hk
  have hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some fun s =>
      (argRegs.take ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length).map s.gpr := by
    rw [hA.args, abi_args_regs hk']
  have harea : ∀ s, A.argArea ((sig.words A.ptrBits).map (·.bits A.ptrBits)) s = [] := fun s => by
    rw [hA.argArea, abi_argArea_regs hk']
  have hroom : ∀ s, (sig.contract A pre post wa (stack + 8 * rs.length) leak).pre s →
      SaveRoom rs stack s := by
    intro s hs
    obtain ⟨hst', hdis⟩ := Scrub.contract_pre_scrub hA hs
    refine ⟨?_, fun r hr => ⟨((hdis r hr).2 (by omega_using [hn])).symm, ((hdis r hr).1).symm⟩⟩
    rcases hst' with h0 | h0
    · omega_using [h0, hn]
    · exact h0
  have hpre : ∀ s, (sig.contract A pre post wa (stack + 8 * rs.length) leak).pre s →
      (sig.contract A pre post wa stack leak).pre (saveIn0 rs s) := by
    intro s hs
    simp only [Sig.contract, hargs, argRegs_saveIn0, hA.mem, saveIn0_mem, hS.rd, hA.wr, saveIn0_wr,
      harea] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hb, hp⟩ := hs
    refine ⟨hS.wf _ _ _ _ hrs hk' hwf, hrd, hwr, hpw, fun r hr a ha => ?_, hb, hp⟩
    rw [hA.reserved] at hres hr
    exact (abi_reserved_saveIn0 hrs s stack (t := a.1) (fun q hq => (hres q hq a ha).symm) r hr).symm
  have hpost : ∀ s r, (sig.contract A pre post wa (stack + 8 * rs.length) leak).pre s →
      r.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) →
      (sig.contract A pre post wa stack leak).post (saveIn0 rs s) r →
      (sig.contract A pre post wa (stack + 8 * rs.length) leak).post s (saveEnd rs s r) := by
    intro s r hs hr hq
    have hq' : (sig.contract A pre post wa (stack + 8 * rs.length) leak).post s r := by
      simp only [Sig.contract, hargs, argRegs_saveIn0, hA.mem, saveIn0_mem] at hq ⊢
      exact hq
    refine hpostOut s r (saveEnd rs s r) hs hq' (fun a ⟨q, hq₁, ha⟩ => ?_) ?_
    · have hns : ¬ (saveSlots rs s).Contains a 1 := slots_disjoint ((hroom s hs).2 q hq₁).1 a ha
      show lose (overlay (saveSlots rs s) (saveIn rs s).mem r.mem) (r.gpr .rsp) _ _ a = r.mem a
      simp only [lose, overlay, hns, ite_false]
      rw [hr]
      have : ¬ (a - (s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length))).toNat < 8 * rs.length := fun h' =>
        hns (by simp only [saveSlots, Region.Contains]; omega_using [h'])
      simp only [this, ite_false]
    · have hx : (saveEnd rs s r).gpr .rax = r.gpr .rax :=
        (popRegs_eq _ rs.reverse).2.2.2 .rax (by decide) fun hm => hrs.rax (List.mem_reverse.mp hm)
      rw [hx]
  have hpub : ∀ s₁ s₂, (sig.contract A pre post wa (stack + 8 * rs.length) leak).pre s₁ →
      (sig.contract A pre post wa (stack + 8 * rs.length) leak).pre s₂ →
      (sig.contract A pre post wa (stack + 8 * rs.length) leak).pub s₁ s₂ →
      s₁.gpr .rsp = s₂.gpr .rsp ∧
        (sig.contract A pre post wa stack leak).pub (saveIn0 rs s₁) (saveIn0 rs s₂) := by
    intro s₁ s₂ _ _ hp
    refine ⟨Scrub.contract_pub_rsp hA hp, ?_⟩
    simp only [Sig.contract, hargs, argRegs_saveIn0, hA.mem, saveIn0_mem] at hp ⊢
    obtain ⟨hl, hr⟩ := hp
    refine ⟨?_, hr⟩
    cases leak with
    | none => exact hS.pub rs s₁ s₂ hl
    | some f => exact ⟨hS.pub rs s₁ s₂ hl.1, hl.2⟩
  exact VerifiedScrubbed.withSave hrs h hsp hd (by omega_using [hst]) hroom hpre hpost hpub
    (fun s₁ s₂ _ _ hp => hsy s₁ s₂ hp) hsat

/-- A contract's precondition for `n + k` bytes of stack implies that for
`n`: it reserves more stack. -/
theorem contract_pre_mono {A : Abi isa} (hA : Scrub.ScrubAbi A) (hS : SaveAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {n k : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract A pre post wa (n + k) leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  have hlt : n + k < 2 ^ 64 := by
    rcases (Scrub.contract_pre_scrub hA h).1 with h0 | h0
    · omega_using [h0]
    · have := (s.gpr .rsp).isLt; omega_using [h0, this]
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · obtain ⟨hwf, hrd, hwr, hpw, hres, hb, hp⟩ := h
    refine ⟨hS.mono _ _ _ _ hwf, hrd, hwr, hpw, fun r hr a ha => ?_, hb, hp⟩
    rw [hA.reserved] at hres hr
    exact (abi_reserved_mono hlt (t := a.1) (fun q hq => (hres q hq a ha).symm) r hr).symm

/-- `PostOut` of a contract holds of it with more stack. -/
theorem postOut_mono {A : Abi isa} (hA : Scrub.ScrubAbi A) (hS : SaveAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {n k rb : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (h : Scrub.PostOut (sig.contract A pre post wa n leak) rb) :
    Scrub.PostOut (sig.contract A pre post wa (n + k) leak) rb :=
  fun s u u' hs hp hm hr => h s u u' (contract_pre_mono hA hS hs) hp hm hr

/-- A function called from outside, `c`, in a frame that saves `rbp`
(`saveRegs_rbp`), so that a walk of the stack goes on to its caller wherever
`c` and the functions it calls write `rbp` (`TCB/Unwind.lean`). Its contract
is `c`'s with 8 more bytes of stack, which must be satisfiable (`hsat`); the
other conditions are on `c`'s contract, the `PostOut` of its cleanup, and on
its code, evaluated. -/
theorem VerifiedScrubbed.saveRbp {A : Abi isa} (hA : Scrub.ScrubAbi A) (hS : SaveAbi A)
    {c : Prog isa} {rb : Nat} {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool}
    {stack : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    {rb' : Nat} (hpost : Scrub.PostOut (sig.contract A pre post wa stack leak) rb')
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 8) leak).pre s)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide)
    (hst : stack + 16 ≤ 2 ^ 64 := by decide)
    (hd : c.x86_64Depth ≤ stack := by lit_decide)
    (hsy : ∀ s₁ s₂, (sig.contract A pre post wa (stack + 8) leak).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n := by
      exact fun _ _ _ n hn => absurd hn (by rw [show UpperLock.inames _ = [] by lit_decide]; exact List.not_mem_nil)) :
    VerifiedScrubbed target (VG.Impl.Save.X86_64.withSave [.rbp] c)
      (sig.contract A pre post wa (stack + 8) leak) rb :=
  VerifiedScrubbed.withSaveAbi hA hS saveRegs_rbp h hk
    (by simp only [List.length_cons, List.length_nil]; omega_using [hst]) hsp hd hsy
    (postOut_mono hA hS hpost) hsat

/-- What `VerifiedScrubbed.saveRbp` needs of a function's `Api` on x86-64,
under the calling convention `A` of its artifact (`abi`, with its tables
of constants and of functions), for a function whose calls and frames use
`stack` bytes of stack: its contract is one `Sig.contract` for every stack
(`uniform`), its arguments are all in registers, the stack with the frame
does not wrap, and the contract with the frame's 8 bytes is satisfiable. -/
structure SaveFacts (A : Abi isa) (api : Api) (stack : Nat) : Prop where
  uniform : ∃ pre post leak, ∀ n,
    api.contract A n = api.sig.contract A pre post api.writeArgs n leak
  regs : (api.sig.words A.ptrBits).length ≤ 6
  room : stack + 16 ≤ 2 ^ 64
  sat : ∃ s, (api.contract A (stack + 8)).pre s

/-- An `Api` whose contracts are one `Sig.contract` for every calling
convention and stack (as `Spec/` writes them) has that contract. Stated of
`api.contracts`, which unification unfolds to the definitions the `Api`
names, so that `pre`, `post` and `leak` are found by unification. -/
theorem contract_eq_of {api : Api}
    {pre : {M : ISA} → (A : Abi M) → Curry (api.sig.words A.ptrBits) (Mem → Prop)}
    {post : {M : ISA} → (A : Abi M) → api.sig.Post A.ptrBits}
    {leak : {M : ISA} → (A : Abi M) → Option (Curry (api.sig.words A.ptrBits) (Mem → List Nat))}
    (hc : api.contracts = some (fun {M} (A : Abi M) n => api.sig.contract A (pre A) (post A) api.writeArgs n (leak A) : Contracts))
    {M : ISA} (A : Abi M) (n : Nat) :
    api.contract A n = api.sig.contract A (pre A) (post A) api.writeArgs n (leak A) := by
  unfold Api.contract; rw [hc]

/-- `satRegs` with the integer argument word `i` set to `ints[i]` (0 past
the list), for a precondition on the arguments' values (a key's length, a
number of rounds): each pointer `2⁴⁰ (i + 1)`, so that buffers of less than
`2⁴⁰` bytes are apart. -/
def satRegsV (sig : Sig) (ints : List Nat) : State :=
  let a : Nat → BitVec 64 := fun i => match (sig.words abi.ptrBits)[i]? with
    | some .addr => BitVec.ofNat 64 (2 ^ 40 * (i + 1))
    | _ => BitVec.ofNat 64 (ints.getD i 0)
  let g : Reg → BitVec 64 := fun r => match r with
    | .rdi => a 0 | .rsi => a 1 | .rdx => a 2
    | .rcx => a 3 | .r8 => a 4 | .r9 => a 5
    | .rsp => BitVec.ofNat 64 (2 ^ 63) | _ => 0
  let bufs := Sig.bufs sig.params ((argRegs.take (sig.words abi.ptrBits).length).map g)
  { gpr := g, cf := none, zf := none, sf := none, of := none, mem := fun _ => 0,
    rd := (bufs.filter (!·.2)).map (·.1), wr := (bufs.filter (·.2)).map (·.1) }

/-- `sat_regs` for `satRegsV`. -/
theorem sat_regsV {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat} {ints : List Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hs : stack ≤ 2 ^ 63)
    (hc : Sig.check abi sig wa stack (satRegsV sig ints) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsV sig ints)) (fun _ => 0)) :
    ∃ s, (sig.contract abi pre post wa stack leak).pre s := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 6 := hk
    simpa [argRegs] using this
  refine ⟨satRegsV sig ints, Sig.contract_pre_of_check hc ?_⟩
  simp only [Sig.wfPre, abi, List.length_map, hk', ite_true]
  refine ⟨?_, hp⟩
  cases stack with
  | zero => trivial
  | succ m => simp only [satRegsV, BitVec.toNat_ofNat]; omega_using [hs]

/-- `SaveFacts` under `abi` of an `Api` whose contracts are one
`Sig.contract` (`contract_eq_of`), whose precondition the witness
`satRegsV api.sig ints` meets. -/
theorem SaveFacts.of_contractsV {api : Api}
    {pre : {M : ISA} → (A : Abi M) → Curry (api.sig.words A.ptrBits) (Mem → Prop)}
    {post : {M : ISA} → (A : Abi M) → api.sig.Post A.ptrBits}
    {leak : {M : ISA} → (A : Abi M) → Option (Curry (api.sig.words A.ptrBits) (Mem → List Nat))}
    (hc : api.contracts = some (fun {M} (A : Abi M) n =>
      api.sig.contract A (pre A) (post A) api.writeArgs n (leak A) : Contracts))
    {stack : Nat} (ints : List Nat) (hk : (api.sig.words abi.ptrBits).length ≤ 6) (hr : stack + 16 ≤ 2 ^ 64)
    (hs : stack + 8 ≤ 2 ^ 63)
    (hch : Sig.check abi api.sig api.writeArgs (stack + 8) (satRegsV api.sig ints) = true)
    (hp : Curry.apply (api.sig.words abi.ptrBits) (pre abi) (regArgs api.sig (satRegsV api.sig ints))
      (fun _ => 0)) :
    SaveFacts abi api stack := by
  refine ⟨⟨_, _, _, contract_eq_of hc abi⟩, hk, hr, ?_⟩
  rw [contract_eq_of hc abi]
  exact sat_regsV hk hs hch hp

/-- `SaveFacts.of_contractsV` of contracts without `leak`, which unification
does not find as a function of the calling convention. -/
theorem SaveFacts.of_contractsV0 {api : Api}
    {pre : {M : ISA} → (A : Abi M) → Curry (api.sig.words A.ptrBits) (Mem → Prop)}
    {post : {M : ISA} → (A : Abi M) → api.sig.Post A.ptrBits}
    (hc : api.contracts = some (fun {M} (A : Abi M) n =>
      api.sig.contract A (pre A) (post A) api.writeArgs n none : Contracts))
    {stack : Nat} (ints : List Nat) (hk : (api.sig.words abi.ptrBits).length ≤ 6) (hr : stack + 16 ≤ 2 ^ 64)
    (hs : stack + 8 ≤ 2 ^ 63)
    (hch : Sig.check abi api.sig api.writeArgs (stack + 8) (satRegsV api.sig ints) = true)
    (hp : Curry.apply (api.sig.words abi.ptrBits) (pre abi) (regArgs api.sig (satRegsV api.sig ints))
      (fun _ => 0)) :
    SaveFacts abi api stack :=
  SaveFacts.of_contractsV (leak := fun _ => none) hc ints hk hr hs hch hp

/-- Proves `SaveFacts A api stack` under `abi` (an artifact's with no
tables, which `A` unfolds to), for an `api` whose contracts are one
`Sig.contract` (`SaveFacts.of_contractsV`): the contracts' equation by
unification, what `Sig.check` checks by evaluation, and the further
precondition of the witness `satRegsV api.sig ints` by `trivial` or
evaluation. -/
syntax "save_facts_with " term : tactic
macro_rules
  | `(tactic| save_facts_with $ints) => `(tactic| (
      show VG.X86_64.SaveFacts VG.X86_64.abi _ _
      first
        | exact VG.X86_64.SaveFacts.of_contractsV0 rfl $ints (by first | decide | (dsimp only; decide)) (by first | decide | (dsimp only; decide))
            (by first | decide | (dsimp only; decide)) (by first | decide | (dsimp only; decide))
            (by first | (rw [VG.Curry.apply_const]; trivial) | trivial | ((conv => whnf); first | trivial | decide | (simp only [Nat.le_eq, Nat.lt_eq]; decide)))
        | exact VG.X86_64.SaveFacts.of_contractsV rfl $ints (by first | decide | (dsimp only; decide)) (by first | decide | (dsimp only; decide))
            (by first | decide | (dsimp only; decide)) (by first | decide | (dsimp only; decide))
            (by first | (rw [VG.Curry.apply_const]; trivial) | trivial | ((conv => whnf); first | trivial | decide | (simp only [Nat.le_eq, Nat.lt_eq]; decide)))))

/-- `save_facts_with` for the first witness that satisfies the precondition:
every integer argument 0 (so that each slice is empty), or every one 16, 32,
24, 64, 1, 8 or 10 (a key or block length or a number of rounds the precondition may require). -/
syntax "save_facts_plain" : tactic
macro_rules
  | `(tactic| save_facts_plain) => `(tactic| first
      | save_facts_with []
      | save_facts_with [16, 16, 16, 16, 16, 16]
      | save_facts_with [32, 32, 32, 32, 32, 32]
      | save_facts_with [24, 24, 24, 24, 24, 24]
      | save_facts_with [64, 64, 64, 64, 64, 64]
      | save_facts_with [1, 1, 1, 1, 1, 1]
      | save_facts_with [8, 8, 8, 8, 8, 8]
      | save_facts_with [10, 10, 10, 10, 10, 10])

/-- `save_facts_plain`; `ScrubSaved.lean` extends it to artifacts with
tables and constants. -/
syntax "save_facts" : tactic
macro_rules
  | `(tactic| save_facts) => `(tactic| save_facts_plain)

end

end VG.X86_64
