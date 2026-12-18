module

public import VerifiedGarbage.Proof.Framework.X86.CallWith
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Impl.CallTbl.X86
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.X86.RelCT
import VerifiedGarbage.Proof.Framework.X86.Inline
import VerifiedGarbage.Proof.Framework.AddrArith

/-! # A call that passes a table's address in `edx` (x86)

The proofs of `Impl.CallTbl.X86.callT`, a call whose caller takes the
address of the callee's table of constants into `edx` within the frame of the
call's arguments.

* `withTbl k tbl` is the callee's contract `k`, with `edx` holding the
  address of the table `t` on entry when `tbl = some t`.
* `symFrameTo_ok` runs the frame `symPush d name`, `pop ecx`, for any
  destination `d` (`SymFrame.lean` has the frame into `eax`).
* `WP.callWithT` is `WP.callWith` for such a call. The callee starts from a
  state that is not `(pushed rs s).callEntry` (the frame changed `ecx`,
  `edx`, the flags and the return address the call stores), but one that
  agrees with it on what a contract reads of its arguments (`EntryOf`): its
  caller proves the callee's precondition, and is given its postcondition,
  of any such state. -/

@[expose] public section

namespace VG.X86
open VG
open VG.Impl.CallTbl.X86 (callT)

/-- The contract `k`, with the address of the table `t` in `edx` on entry
when `tbl = some t`. -/
def withTbl (k : Contract isa) : Option String → Contract isa
  | none => k
  | some t => { k with pre := fun s => k.pre s ∧ s.gpr .edx = s.syms t }

@[simp] theorem withTbl_none (k : Contract isa) : withTbl k none = k := rfl

/-- A table changes neither the post- nor the public part of a contract. -/
@[simp] theorem withTbl_post (k : Contract isa) (tbl : Option String) : (withTbl k tbl).post = k.post := by
  cases tbl <;> rfl

@[simp] theorem withTbl_pub (k : Contract isa) (tbl : Option String) : (withTbl k tbl).pub = k.pub := by
  cases tbl <;> rfl

theorem withTbl_pre {k : Contract isa} {tbl : Option String} {s : State} (h : (withTbl k tbl).pre s) :
    k.pre s := by
  cases tbl with
  | none => exact h
  | some t => exact h.1

/-- Verified against `withTbl k (some t)`, from a state that satisfies `k`'s
precondition and has the table's address in `edx`. -/
theorem _root_.VG.Verified.withTbl_none {c : Prog isa} {k : Contract isa} (h : Verified X86.target c k) :
    Verified X86.target c (withTbl k none) := h

/-- What a function verified against `withTbl k tbl` gives a caller: a run
from the precondition to `k`'s postcondition, and `k`'s public part. -/
theorem _root_.VG.Verified.tblRun {c : Prog isa} {k : Contract isa} {tbl : Option String}
    (h : Verified X86.target c (withTbl k tbl)) :
    ∀ s, (withTbl k tbl).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s' := by
  cases tbl <;> exact h.1

theorem _root_.VG.Verified.tblCT {c : Prog isa} {k : Contract isa} {tbl : Option String}
    (h : Verified X86.target c (withTbl k tbl)) : ConstantTime isa (withTbl k tbl).pre k.pub c := by
  cases tbl <;> exact h.2.1

/-- The state after the frame's push into `d`. -/
def symPushedTo (d : Reg) (name : String) (s : State) : State :=
  let pc := s.unknowns 0
  let delta := s.syms name - pc
  let t := arithFlags s (s.syms name) (2^32 ≤ pc.toNat + delta.toNat)
    (addOverflow pc delta (s.syms name))
  { (t.setReg .esp (s.gpr .esp - 4)).setReg d (s.syms name) with
    mem := s.mem.writeW ((s.gpr .esp - 4).setWidth 64) (s.unknowns 0)
    unknowns := fun n => s.unknowns (n+1)
    wr := below (s.gpr .esp) 4 :: s.wr }

/-- The saved EIP is discarded into ECX, leaving the static's address in `d`;
the frame's word is then lost (`lose`). -/
def symPoppedTo (d : Reg) (name : String) (s : State) : State :=
  { popReg (symPushedTo d name s) .ecx 1 with
    wr := s.wr
    mem := lose (symPushedTo d name s).mem (((symPushedTo d name s).gpr .esp).setWidth 64) 4
      (symPushedTo d name s).unknowns
    unknowns := fun n => (symPushedTo d name s).unknowns (n + 2) }

/-- The address in `d`, the other registers but `ecx` kept, and the four
bytes below `esp` written. -/
structure SymAddrPostTo (d : Reg) (name : String) (s t : State) : Prop where
  addr : t.gpr d = s.syms name
  gpr : ∀ r, r ≠ d → r ≠ .ecx → t.gpr r = s.gpr r
  xmm : t.xmm = s.xmm
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [below (s.gpr .esp) 4] s.mem t.mem
  syms : t.syms = s.syms

theorem symFrameTo_ok (d : Reg) (hd : d ≠ .esp) (hc : d ≠ .ecx) (name : String) (s : State)
    (hsp : 4 ≤ (s.gpr .esp).toNat) :
    WP isa (.frame (.symPush d name) (.block []) (.pop .ecx 1)) s (SymAddrPostTo d name s) := by
  have hp : isa.push (.symPush d name) s = some (symPushedTo d name s) := by
    simp [isa, push, symPushedTo, hsp, hd, below]
  have hq : isa.pop (.pop .ecx 1) (symPushedTo d name s) (symPushedTo d name s) =
      some (symPoppedTo d name s) := by
    simp [isa, pop, symPushedTo, symPoppedTo, State.setReg, arithFlags, below, Ne.symm hd]
  refine ⟨_, _, Exec.frame hp (Exec.block rfl) hq, ⟨?_, ?_, ?_, rfl, rfl, ?_, rfl⟩⟩
  · simp [symPoppedTo, popReg, symPushedTo, State.setReg, arithFlags, hc, hd, Ne.symm hd]
  · intro r hr hr'
    by_cases h : r = .esp
    · subst r
      simp [symPoppedTo, popReg, symPushedTo, State.setReg, State.setFlags, arithFlags,
        BitVec.sub_add_cancel, Ne.symm hd]
    · simp [symPoppedTo, popReg, symPushedTo, State.setReg, State.setFlags, arithFlags, hr, hr', h]
  · simp [symPoppedTo, popReg, symPushedTo, State.setReg, State.setFlags, arithFlags]
  · have f₀ : Frame [below (s.gpr .esp) 4] s.mem (symPushedTo d name s).mem :=
      Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (below_top (Nat.le_refl 4) hsp (by decide))
    refine f₀.trans ?_
    have e : ((symPushedTo d name s).gpr .esp).setWidth 64 = (below (s.gpr .esp) 4).base := by
      simp [symPushedTo, State.setReg, arithFlags, below, Ne.symm hd]
    show Frame _ (symPushedTo d name s).mem (lose (symPushedTo d name s).mem _ 4 _)
    rw [e]
    exact lose_frame _ _ _ _


/-- Two runs of the frame `symPush d name`, `pop ecx` from states that agree
on `esp` leak the same trace: the addresses of its word. -/
theorem RelCT.symFrame {d : Reg} (hd : d ≠ .esp) {name : String} {P : State → State → Prop}
    (hsp : ∀ s₁ s₂, P s₁ s₂ → s₁.gpr .esp = s₂.gpr .esp ∧ 4 ≤ (s₁.gpr .esp).toNat) :
    RelCT isa P (.frame (.symPush d name) (.block []) (.pop .ecx 1)) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨e, h4⟩ := hsp _ _ hp
  have hpush : ∀ {s a : State}, 4 ≤ (s.gpr .esp).toNat → isa.push (.symPush d name) s = some a →
      a = symPushedTo d name s := by
    intro s a h4 h
    have : isa.push (.symPush d name) s = some (symPushedTo d name s) := by
      simp [isa, push, symPushedTo, h4, hd, below]
    rw [this] at h; exact (Option.some.inj h).symm
  cases e₁ with
  | frame p₁ b₁ q₁ =>
    cases e₂ with
    | frame p₂ b₂ q₂ =>
      cases b₁ with
      | block h₁ =>
        cases b₂ with
        | block h₂ =>
          simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
          obtain ⟨rfl, rfl⟩ := h₁
          obtain ⟨rfl, rfl⟩ := h₂
          have ea := hpush h4 p₁
          have eb := hpush (e ▸ h4) p₂
          subst ea eb
          refine ⟨?_, trivial⟩
          simp [addrs, symPushedTo, State.setReg, arithFlags, Ne.symm hd, e]

/-! ## The call -/

/-- `u` agrees with the state `(pushed rs s).callEntry` that a call of
verified code in a frame of the arguments `rs` starts from, as far as a
contract reads of its arguments: `esp`, the regions, the arguments, and its
memory differs from `s`'s only in the frame and the return address. -/
structure EntryOf (rs : List Reg) (s u : State) : Prop where
  esp : u.gpr .esp = (pushed rs s).callEntry.gpr .esp
  rd : u.rd = s.rd
  wr : u.wr = (pushed rs s).wr
  arg : ∀ i < rs.length, arg u i = arg (pushed rs s).callEntry i
  frame : Frame [below (s.gpr .esp) (4 * rs.length + 4)] s.mem u.mem

theorem EntryOf.self {rs : List Reg} {s : State} (hfit : 4 * rs.length + 4 ≤ (s.gpr .esp).toNat)
    (hrs : Reg.esp ∉ rs) : EntryOf rs s (pushed rs s).callEntry :=
  ⟨rfl, by rw [State.callEntry_rd, pushed_rd], rfl, fun _ _ => rfl, callEntry_frame hfit hrs⟩

theorem EntryOf.argAddr {rs : List Reg} {s u : State} (h : EntryOf rs s u) (i : Nat) :
    VG.X86.argAddr u i = VG.X86.argAddr (pushed rs s).callEntry i := by
  simp only [VG.X86.argAddr, h.esp]

/-- A word at `E + 4 j` survives a change of the four bytes below `E`. -/
theorem readW_above {m m' : Mem} {E : BitVec 32} {j : Nat} (hf : Frame [below E 4] m m')
    (h₁ : 4 ≤ E.toNat) (h₂ : E.toNat + 4 * j + 4 ≤ 2 ^ 32) :
    m'.readW ((E + BitVec.ofNat 32 (4 * j)).setWidth 64) 32 =
      m.readW ((E + BitVec.ofNat 32 (4 * j)).setWidth 64) 32 := by
  refine Frame.readW (r := ⟨E.setWidth 64 + BitVec.ofNat 64 (4 * j), 4⟩) hf ?_ ?_ (by decide)
  · simp only [Region.Contains, Nat.reduceDiv]
    rw [show (E + BitVec.ofNat 32 (4 * j)).setWidth 64 = _ from
      addr_eq (x := E) (k := 4 * j) (by omega_using [h₂])]
    simp
  · simp only [List.mem_singleton]
    rintro r rfl x hx hx'
    simp only [Region.Contains] at hx hx'
    rw [Taint.sub_setWidth h₁] at hx'
    exact Offset.disjoint_below_above _ (m := 4) (a := 4 * j) (l := 4) (by omega_using [h₂]) x hx' hx

theorem NoSp.callT {tbl : Option String} {n : String} {c : Prog isa} (h : NoSp c) : NoSp (callT tbl n c) := by
  cases tbl with
  | none => exact h
  | some t =>
    intro i hi
    change i ∈ instrs (.seq (.frame (.symPush .edx t) (.block []) (.pop .ecx 1)) (.call n c) : Prog isa) at hi
    obtain hi | hi | hi : i = .symPush .edx t ∨ i = .pop .ecx 1 ∨ i ∈ instrs c := by
      simpa [instrs] using hi
    · subst hi; rfl
    · subst hi; rfl
    · exact h i hi

theorem stackUse_callT (tbl : Option String) (n : String) (c : Prog isa) :
    stackUse (callT tbl n c) = stackUse c + 4 := by
  cases tbl with
  | none => rfl
  | some t => simp only [callT, stackUse, frameBytes]; omega

/-- The callee's entry after the table's frame agrees with the one without it. -/
theorem EntryOf.ofSym {rs : List Reg} {s t : State} {tb : String} (hrs : Reg.esp ∉ rs)
    (hfit : 4 * rs.length + 4 ≤ (s.gpr .esp).toNat) (a : SymAddrPostTo .edx tb (pushed rs s) t) :
    EntryOf rs s t.callEntry := by
  have hn : 4 * rs.length ≤ (s.gpr .esp).toNat := by omega_using [hfit]
  have e : ((pushed rs s).gpr .esp).toNat = (s.gpr .esp).toNat - 4 * rs.length := by
    rw [pushed_esp, sub_toNat hn]
  have tsp : t.gpr .esp = (pushed rs s).gpr .esp := a.gpr .esp (by decide) (by decide)
  have te : (t.gpr .esp).toNat = (s.gpr .esp).toNat - 4 * rs.length := by rw [tsp, e]
  refine ⟨by rw [State.callEntry_esp, State.callEntry_esp, tsp], by rw [State.callEntry_rd, a.rd, pushed_rd],
    by rw [State.callEntry_wr, a.wr], fun i hi => ?_, ?_⟩
  · have hi' : (t.gpr .esp).toNat + 4 * i + 4 ≤ 2 ^ 32 := by
      have := (s.gpr .esp).isLt; rw [te]; omega_using [hn, hi, hfit]
    rw [arg_callEntry (by rw [te]; omega_using [hfit]) hi',
      arg_callEntry (by rw [e]; omega_using [hfit]) (by rw [← tsp]; exact hi'), tsp]
    rw [tsp] at hi'
    exact readW_above a.frame (by rw [e]; omega_using [hfit]) hi'
  · rw [State.callEntry_mem]
    have f₁ : Frame [below (s.gpr .esp) (4 * rs.length + 4)] s.mem (pushed rs s).mem :=
      (pushed_frame hrs hn).sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, below_sub (by omega_using []) hfit⟩
    have bt : Region.Sub (below ((pushed rs s).gpr .esp) 4) (below (s.gpr .esp) (4 * rs.length + 4)) := by
      rw [pushed_esp]; exact below_inner (by omega_using []) hfit
    have f₂ : Frame [below (s.gpr .esp) (4 * rs.length + 4)] s.mem t.mem :=
      f₁.trans (a.frame.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, bt⟩)
    refine f₂.writeW (List.mem_singleton_self _) _ ?_
    rw [tsp, pushed_esp, show s.gpr .esp - BitVec.ofNat 32 (4 * rs.length) - 4 =
      s.gpr .esp - BitVec.ofNat 32 (4 * rs.length + 4) by rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl]
    exact below_top (Nat.le_refl _) hfit (by omega_using [])

/-- The callee's precondition with the table's address in `edx`, after the
table's frame. -/
theorem withTbl_pre_ofSym {k : Contract isa} {rs : List Reg} {s t : State} {tb : String}
    {rd wr : List Region} (a : SymAddrPostTo .edx tb (pushed rs s) t) (h : k.pre (t.callEntry.withRegions rd wr)) :
    (withTbl k (some tb)).pre (t.callEntry.withRegions rd wr) :=
  ⟨h, by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), a.addr, State.withRegions_syms]
    exact congrFun a.syms.symm tb⟩

/-- `WP.callWith`, for a call that passes a table's address in `edx`
(`callT`): the callee's precondition from any state that agrees with
`(pushed rs s).callEntry` (`EntryOf`), and its postcondition of one. -/
theorem WP.callWithT {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    {tbl : Option String}
    (hv : ∀ s, (withTbl k tbl).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hsp : NoSp c) (hne : rs ≠ []) (hrs : Reg.esp ∉ rs) {s : State}
    (hd : 4 * rs.length + stackUse c + 4 ≤ (s.gpr .esp).toNat) {rd wr : List Region}
    (hpre : ∀ u, EntryOf rs s u → k.pre (u.withRegions rd wr))
    (cov : Covers (rd ++ wr) (s.rd ++ below (s.gpr .esp) (4 * rs.length) :: s.wr))
    (covw : Covers wr (below (s.gpr .esp) (4 * rs.length) :: s.wr)) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame (wr ++ [below (s.gpr .esp) (4 * rs.length + stackUse c + 4)]) s.mem s'.mem →
      (∃ u s₂, EntryOf rs s u ∧ Frame [below (s.gpr .esp) (4 * rs.length)] s₂.mem s'.mem ∧
        k.post (u.withRegions rd wr) s₂) → Q s') :
    WP isa (.frame (.push rs) (callT tbl n c) (.pop .eax rs.length)) s Q := by
  have hfit : 4 * rs.length + 4 ≤ (s.gpr .esp).toNat := by omega_using [hd]
  cases tbl with
  | none =>
    exact WP.callWith (k := k) hv hsp hne hrs hd ⟨hpre _ (EntryOf.self hfit hrs), cov, covw⟩
      fun s' a b c' d ⟨s₂, m₂, p₂⟩ => hQ s' a b c' d ⟨_, s₂, EntryOf.self hfit hrs, m₂, p₂⟩
  | some tb =>
  have hn : 4 * rs.length ≤ (s.gpr .esp).toNat := by omega_using [hd]
  have e : ((pushed rs s).gpr .esp).toNat = (s.gpr .esp).toNat - 4 * rs.length := by
    rw [pushed_esp, sub_toNat hn]
  refine WP.frame hne hrs (by decide) hn (NoSp.callT (tbl := some tb) hsp) ?_
  refine WP.seq (WP.mono (symFrameTo_ok .edx (by decide) (by decide) tb (pushed rs s)
    (by rw [e]; omega_using [hd])) fun t a => ?_)
  have tsp : t.gpr .esp = (pushed rs s).gpr .esp := a.gpr .esp (by decide) (by decide)
  have te : (t.gpr .esp).toNat = (s.gpr .esp).toNat - 4 * rs.length := by rw [tsp, e]
  have ent : EntryOf rs s t.callEntry := EntryOf.ofSym hrs hfit a
  have hpre' : (withTbl k (some tb)).pre (t.callEntry.withRegions rd wr) :=
    withTbl_pre_ofSym a (hpre _ ent)
  refine WP.call (k := withTbl k (some tb)) hv hsp (by rw [te]; omega_using [hd]) hpre'
    (by rw [a.rd, a.wr, pushed_rd, pushed_wr]; exact cov) (by rw [a.wr, pushed_wr]; exact covw)
    fun s₂ rd₂ wr₂ cs₂ f₂ _ ⟨s₃, m₃, _, post₃⟩ m u fl => ?_
  refine hQ _ (by rw [popped_rd, rd₂, a.rd, pushed_rd]) (by rw [popped_wr, wr₂, a.wr, pushed_wr]; rfl)
    (fun r hr => ?_) ?_ ⟨t.callEntry, s₃, ent, by rw [m₃]; exact fl, post₃⟩
  · by_cases h : r = .esp
    · subst h
      rw [popped_esp, cs₂ .esp hr, tsp, pushed_esp]; exact BitVec.sub_add_cancel _ _
    · have hne' : r ≠ .eax := by rintro rfl; simp [calleeSaved] at hr
      have hdx : r ≠ .edx := by rintro rfl; simp [calleeSaved] at hr
      have hcx : r ≠ .ecx := by rintro rfl; simp [calleeSaved] at hr
      rw [popped_gpr _ _ _ h hne', cs₂ r hr, a.gpr r hdx hcx, pushed_gpr _ _ h]
  · have bt : Region.Sub (below ((pushed rs s).gpr .esp) 4)
        (below (s.gpr .esp) (4 * rs.length + stackUse c + 4)) := by
      rw [pushed_esp]; exact below_inner (by omega_using []) hd
    rw [tsp] at f₂
    refine ((((pushed_frame hrs hn).sub fun r hr => ?_).trans (a.frame.sub fun r hr => ?_)).trans
      (f₂.sub fun r hr => ?_)).trans (fl.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_sub (by omega_using []) hd⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), bt⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · simp only [List.mem_singleton] at hr; subst hr
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        rw [pushed_esp]
        exact below_inner (by omega_using []) hd
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_sub (by omega_using []) hd⟩

/-- `RelCT.callWith`, for a call that passes a table's address in `edx`
(`callT`): the callee's contract holds, and its public data agrees, in any
two states that agree with the two runs' `(pushed rs s).callEntry`
(`EntryOf`). -/
theorem RelCT.callWithT {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    {tbl : Option String}
    (hv : ∀ s, (withTbl k tbl).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa (withTbl k tbl).pre k.pub c) {P : State → State → Prop} (rd wr : List Region)
    (hrs : Reg.esp ∉ rs)
    (hP : ∀ s₁ s₂, P s₁ s₂ → 4 * rs.length + 4 ≤ (s₁.gpr .esp).toNat ∧ s₁.gpr .esp = s₂.gpr .esp ∧
      Covers (rd ++ wr) (s₁.rd ++ below (s₁.gpr .esp) (4 * rs.length) :: s₁.wr) ∧
      Covers wr (below (s₁.gpr .esp) (4 * rs.length) :: s₁.wr) ∧
      Covers (rd ++ wr) (s₂.rd ++ below (s₂.gpr .esp) (4 * rs.length) :: s₂.wr) ∧
      Covers wr (below (s₂.gpr .esp) (4 * rs.length) :: s₂.wr) ∧
      ∀ u₁ u₂, EntryOf rs s₁ u₁ → EntryOf rs s₂ u₂ →
        k.pre (u₁.withRegions rd wr) ∧ k.pre (u₂.withRegions rd wr) ∧
          k.pub (u₁.withRegions rd wr) (u₂.withRegions rd wr)) :
    RelCT isa P (.frame (.push rs) (callT tbl n c) (.pop .eax rs.length)) fun _ _ => True := by
  refine RelCT.frame (R := fun _ _ => True) (fun s₁ s₂ h => (hP _ _ h).2.1) ?_
  cases tbl with
  | none =>
    refine RelCT.call hv hct rd wr ?_
    rintro _ _ ⟨s₁, s₂, h, rfl, rfl⟩
    obtain ⟨hf, hsp, c₁, w₁, c₂, w₂, hk⟩ := hP _ _ h
    obtain ⟨p₁, p₂, hpub⟩ := hk _ _ (EntryOf.self hf hrs) (EntryOf.self (hsp ▸ hf) hrs)
    refine ⟨p₁, p₂, hpub, by rw [pushed_rd, pushed_wr]; exact c₁, by rw [pushed_wr]; exact w₁,
      by rw [pushed_rd, pushed_wr]; exact c₂, by rw [pushed_wr]; exact w₂, ?_⟩
    rw [pushed_esp, pushed_esp, hsp]
  | some tb =>
    have h4 : ∀ s, 4 * rs.length + 4 ≤ (s.gpr .esp).toNat → 4 ≤ ((pushed rs s).gpr .esp).toNat := by
      intro s hf; rw [pushed_esp, sub_toNat (by omega_using [hf])]; omega_using [hf]
    refine RelCT.seq (RelCT.wpDep (F := SymAddrPostTo .edx tb) (RelCT.symFrame (by decide) ?_) ?_)
      (RelCT.call hv hct rd wr ?_)
    · rintro _ _ ⟨s₁, s₂, h, rfl, rfl⟩
      obtain ⟨hf, hsp, -⟩ := hP _ _ h
      exact ⟨by rw [pushed_esp, pushed_esp, hsp], h4 _ hf⟩
    · rintro _ _ ⟨s₁, s₂, h, rfl, rfl⟩
      obtain ⟨hf, hsp, -⟩ := hP _ _ h
      exact ⟨symFrameTo_ok .edx (by decide) (by decide) tb _ (h4 _ hf),
        symFrameTo_ok .edx (by decide) (by decide) tb _ (h4 _ (hsp ▸ hf))⟩
    · rintro t₁ t₂ ⟨-, _, _, ⟨s₁, s₂, h, rfl, rfl⟩, a₁, a₂⟩
      obtain ⟨hf, hsp, c₁, w₁, c₂, w₂, hk⟩ := hP _ _ h
      obtain ⟨p₁, p₂, hpub⟩ := hk _ _ (EntryOf.ofSym hrs hf a₁) (EntryOf.ofSym hrs (hsp ▸ hf) a₂)
      refine ⟨withTbl_pre_ofSym a₁ p₁, withTbl_pre_ofSym a₂ p₂, hpub,
        by rw [a₁.rd, a₁.wr, pushed_rd, pushed_wr]; exact c₁, by rw [a₁.wr, pushed_wr]; exact w₁,
        by rw [a₂.rd, a₂.wr, pushed_rd, pushed_wr]; exact c₂, by rw [a₂.wr, pushed_wr]; exact w₂, ?_⟩
      rw [a₁.gpr .esp (by decide) (by decide), a₂.gpr .esp (by decide) (by decide), pushed_esp, pushed_esp, hsp]

end VG.X86
