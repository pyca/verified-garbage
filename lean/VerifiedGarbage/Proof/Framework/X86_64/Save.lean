module

public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
public import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Proof.Framework.X86_64.UpperLock
public import VerifiedGarbage.TCB.X86_64.Residue
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.X86_64.Unwind
import VerifiedGarbage.Proof.Framework.Offset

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

/-- Code verified with a contract `kin` is verified inside a frame that
saves `rs`, with a contract `kout`, if the state after the push satisfies
`kin` where the state before it satisfies `kout` (`hpre`), the postcondition
of `kin` gives that of `kout` once the pop has loaded `rs` back (`hpost`), what
`kout` says is public `kin` does once the push has run, the stack pointer
included (`hpub`), and the stack below the frame takes the code's calls and
frames (`hroom`). -/
theorem Verified.withSave {rs : List Reg} (hrs : SaveRegs rs) {c : Prog isa} {kin kout : Contract isa}
    {D : Nat} (h : Verified target c kin)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ D)
    (hD : 8 * rs.length + D + 8 ≤ 2 ^ 64)
    (hroom : ∀ s, kout.pre s → D + 8 * rs.length ≤ (s.gpr .rsp).toNat ∧
      ∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)) ∧ r.Disjoint ⟨s.gpr .rsp, 8⟩)
    (hpre : ∀ s, kout.pre s → kin.pre (saveIn rs s))
    (hpost : ∀ s s₂, kout.pre s → kin.post (saveIn rs s) s₂ → kout.post s (saveRes rs s s₂))
    (hpub : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      s₁.gpr .rsp = s₂.gpr .rsp ∧ kin.pub (saveIn rs s₁) (saveIn rs s₂))
    (hsat : ∃ s, kout.pre s) :
    Verified target (withSave rs c) kout := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨hn, hw⟩ := hroom s hs
    obtain ⟨t, s₂, he, ha, hq⟩ := hcor _ (hpre s hs)
    obtain ⟨hx, hin, hout, hsp', -⟩ := withSave_run hrs hsafe hn hd (fun r hr => (hw r hr).1) he
    refine ⟨_, _, hx, ⟨fun r hr => ?_, ?_, ?_⟩, hpost s s₂ hs hq⟩
    · by_cases hr₁ : r = .rsp
      · subst hr₁; exact hsp'
      by_cases hr₂ : r ∈ rs
      · exact hin r hr₂
      · rw [hout r hr₂ hr₁, ha.1 r hr, saveIn_gpr s hr₁]
    · refine (withSave_frame hrs hsafe hn hd he).readW (r := ⟨s.gpr .rsp, 8⟩)
        (Region.contains_self _ _) (fun r' hr' => ?_) (by decide)
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact ((hw r' hr').2).symm
      · rw [List.mem_singleton] at hr'; subst hr'
        exact Offset.base_disjoint_below _ (by omega_using [hD])
    · show (popRegs s₂ rs.reverse).mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10
      rw [popRegs_mxcsr, ha.2.2]
      show (pushRegs s rs).mxcsr.extractLsb' 6 10 = _
      rw [pushRegs_mxcsr]
  · obtain ⟨hn₁, hw₁⟩ := hroom s₁ h₁
    obtain ⟨hn₂, hw₂⟩ := hroom s₂ h₂
    obtain ⟨u₁, r₁, f₁, -, -⟩ := hcor _ (hpre s₁ h₁)
    obtain ⟨u₂, r₂, f₂, -, -⟩ := hcor _ (hpre s₂ h₂)
    obtain ⟨x₁, -, -, -, sp₁⟩ := withSave_run hrs hsafe hn₁ hd (fun r hr => (hw₁ r hr).1) f₁
    obtain ⟨x₂, -, -, -, sp₂⟩ := withSave_run hrs hsafe hn₂ hd (fun r hr => (hw₂ r hr).1) f₂
    obtain ⟨hsp, hpi⟩ := hpub s₁ s₂ h₁ h₂ hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      hct _ _ _ _ _ _ (hpre s₁ h₁) (hpre s₂ h₂) hpi f₁ f₂,
      addrs_save, addrs_save, addrs_restore, addrs_restore, sp₁, sp₂, hsp]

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

/-- A function in a frame that saves `rs` returns without secret residue if
the code inside it does, given what `Verified.withSave` needs and that the
functions it calls indirectly have the same addresses in two runs that agree
on what is public (`hsy`). -/
theorem NoResidue.withSave {rs : List Reg} (hrs : SaveRegs rs) {c : Prog isa} {kin kout : Contract isa}
    {D rb : Nat} (h : Verified target c kin) (hr : NoResidue c kin rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ D)
    (hroom : ∀ s, kout.pre s → D + 8 * rs.length ≤ (s.gpr .rsp).toNat ∧
      ∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)) ∧ r.Disjoint ⟨s.gpr .rsp, 8⟩)
    (hpre : ∀ s, kout.pre s → kin.pre (saveIn rs s))
    (hpub : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      s₁.gpr .rsp = s₂.gpr .rsp ∧ kin.pub (saveIn rs s₁) (saveIn rs s₂))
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
  obtain ⟨x₁, in₁, out₁, sp₁, rsp₁⟩ := withSave_run hrs hsafe hn₁ hd (fun r hr => (hw₁ r hr).1) f₁
  obtain ⟨x₂, in₂, out₂, sp₂, rsp₂⟩ := withSave_run hrs hsafe hn₂ hd (fun r hr => (hw₂ r hr).1) f₂
  obtain rfl := (Exec.det e₁ x₁).2
  obtain rfl := (Exec.det e₂ x₂).2
  obtain ⟨hsp', hpi⟩ := hpub s₁ s₂ h₁ h₂ hp
  have hin : Outside 0 (saveIn rs s₁) (saveIn rs s₂) := pushRegs_outside hrs.rax ho
  have hun : (saveIn rs s₁).unknowns = (saveIn rs s₂).unknowns := by
    rw [saveIn_unknowns, saveIn_unknowns]; exact hu
  obtain ⟨hor, hfl⟩ := hr _ _ _ _ _ _ (hpre s₁ h₁) (hpre s₂ h₂) hpi hin hun f₁ f₂
  obtain ⟨-, hU⟩ := Scrub.Exec.unknowns_agree f₁ [] [] f₂
    (by intro n hn; rw [saveIn_syms, saveIn_syms]; exact hsy s₁ s₂ h₁ h₂ hp n hn) hun
    (by rw [List.append_nil, List.append_nil]; exact hct _ _ _ _ _ _ (hpre s₁ h₁) (hpre s₂ h₂) hpi f₁ f₂)
  obtain ⟨hrd, hwr, hg, -⟩ := ho
  obtain ⟨-, -, hg', hax', hcf, hzf, hsf, hof, hx, hy, hz, hyH, hzH, hmx, hk, hm⟩ := hor
  obtain ⟨rd₁, wr₁⟩ := Exec.rdwr f₁
  have hrsp : r₁.gpr .rsp = r₂.gpr .rsp := by rw [rsp₁, rsp₂, hsp']
  have sh₁ := popRegs_shape r₁ rs.reverse
  have sh₂ := popRegs_shape r₂ rs.reverse
  refine ⟨⟨hrd, hwr, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx' => ?_⟩, ?_⟩
  · by_cases hq₁ : q = .rsp
    · subst hq₁; rw [sp₁, sp₂, hsp']
    by_cases hq₂ : q ∈ rs
    · rw [in₁ q hq₂, in₂ q hq₂]; exact hg q hq
    · rw [out₁ q hq₂ hq₁, out₂ q hq₂ hq₁]; exact hg' q hq
  · rw [out₁ _ hrs.rax (by decide), out₂ _ hrs.rax (by decide)]; exact hax'
  all_goals first
    | (show (popRegs r₁ rs.reverse).cf = (popRegs r₂ rs.reverse).cf; rw [sh₁, sh₂]; exact hcf)
    | (show (popRegs r₁ rs.reverse).zf = (popRegs r₂ rs.reverse).zf; rw [sh₁, sh₂]; exact hzf)
    | (show (popRegs r₁ rs.reverse).sf = (popRegs r₂ rs.reverse).sf; rw [sh₁, sh₂]; exact hsf)
    | (show (popRegs r₁ rs.reverse).of = (popRegs r₂ rs.reverse).of; rw [sh₁, sh₂]; exact hof)
    | (show (popRegs r₁ rs.reverse).xmm = (popRegs r₂ rs.reverse).xmm; rw [sh₁, sh₂]; exact hx)
    | (show (popRegs r₁ rs.reverse).ymmHi = (popRegs r₂ rs.reverse).ymmHi; rw [sh₁, sh₂]; exact hy)
    | (show (popRegs r₁ rs.reverse).zmmHi = (popRegs r₂ rs.reverse).zmmHi; rw [sh₁, sh₂]; exact hz)
    | (show (popRegs r₁ rs.reverse).ymmH = (popRegs r₂ rs.reverse).ymmH; rw [sh₁, sh₂]; exact hyH)
    | (show (popRegs r₁ rs.reverse).zmmHiH = (popRegs r₂ rs.reverse).zmmHiH; rw [sh₁, sh₂]; exact hzH)
    | (show (popRegs r₁ rs.reverse).mxcsr = (popRegs r₂ rs.reverse).mxcsr; rw [sh₁, sh₂]; exact hmx)
    | (show (popRegs r₁ rs.reverse).kreg = (popRegs r₂ rs.reverse).kreg; rw [sh₁, sh₂]; exact hk)
    | skip
  · show lose r₁.mem (r₁.gpr .rsp) _ r₁.unknowns x = lose r₂.mem (r₂.gpr .rsp) _ r₂.unknowns x
    rw [hrsp, hU]
    refine lose_congr _ _ _ (hm x ?_)
    rw [rd₁, wr₁, saveIn_rd, saveIn_wr]; exact hx'
  · obtain ⟨c₁, z₁, s₁f, o₁⟩ := hfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (popRegs r₁ rs.reverse).cf ≠ none; rw [sh₁]; exact c₁
    · show (popRegs r₁ rs.reverse).zf ≠ none; rw [sh₁]; exact z₁
    · show (popRegs r₁ rs.reverse).sf ≠ none; rw [sh₁]; exact s₁f
    · show (popRegs r₁ rs.reverse).of ≠ none; rw [sh₁]; exact o₁

/-- On x86-64 no result type is extended (`abi.retExt`), so every code returns
its result as the calling convention requires. -/
theorem RetAbi.x86_64 (c : Prog isa) (k : Contract isa) : RetAbi target c k :=
  fun ty _ h => by cases ty <;> cases h

/-- `Verified.withSave` and `NoResidue.withSave` together. -/
theorem VerifiedScrubbed.withSave {rs : List Reg} (hrs : SaveRegs rs) {c : Prog isa}
    {kin kout : Contract isa} {D rb : Nat} (h : VerifiedScrubbed target c kin rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ D)
    (hD : 8 * rs.length + D + 8 ≤ 2 ^ 64)
    (hroom : ∀ s, kout.pre s → D + 8 * rs.length ≤ (s.gpr .rsp).toNat ∧
      ∀ r ∈ s.wr, r.Disjoint (below (s.gpr .rsp) (D + 8 * rs.length)) ∧ r.Disjoint ⟨s.gpr .rsp, 8⟩)
    (hpre : ∀ s, kout.pre s → kin.pre (saveIn rs s))
    (hpost : ∀ s s₂, kout.pre s → kin.post (saveIn rs s) s₂ → kout.post s (saveRes rs s s₂))
    (hpub : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      s₁.gpr .rsp = s₂.gpr .rsp ∧ kin.pub (saveIn rs s₁) (saveIn rs s₂))
    (hsy : ∀ s₁ s₂, kout.pre s₁ → kout.pre s₂ → kout.pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, kout.pre s) :
    VerifiedScrubbed target (withSave rs c) kout rb :=
  ⟨Verified.withSave hrs h.verified hsp hd hD hroom hpre hpost hpub hsat,
    NoResidue.withSave hrs h.verified h.noResidue hsp hd hroom hpre hpub hsy,
    RetAbi.x86_64 _ _⟩

end VG.X86_64
