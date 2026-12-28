module

public import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Proof.Framework.ICall
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.Syms

/-!
# Indirect calls whose target is loaded in their frame of arguments (x86, 32-bit)

A call through a table of functions with six arguments uses every register
but `esp` and the frame pointer: six for the arguments and one for the
function's address. It frees one by loading the address after the push of
the arguments, into one of the registers already pushed (`eax`), from the
table's address in an argument word of the caller (`[esp + 4·|rs| + o]`)
and the table's word `j`:

```
push rs; mov eax, [esp + 4·|rs| + o]; mov eax, [eax + 4j]; call eax; pop
```

The callee then starts with `eax` holding its own address rather than the
argument pushed from `eax`, which cdecl's callee never reads: the contracts
of 32-bit x86 functions read their entry state only through its memory,
`esp` and permissions (`ViewOnly`, which every contract of a signature has,
`ViewOnly.sig`). `CallBody k c rs body s` says that `body`, in a frame
pushing `rs` from `s`, runs as the call of `c` with the contract `k`, as
`WP.callWith` states for `call` itself (`CallBody.call`); `CallBody.load`
gives it for the loads and the indirect call, and `RelCT.callLoad` relates
two runs of it as `RelCT.callWith` does a call.
-/

@[expose] public section

namespace VG.X86

open VG.X86.Wp (cons readSrc_mem)

/-- Two states that a callee's contract cannot tell apart: the same memory,
`esp` and permissions. -/
structure SameView (e e' : State) : Prop where
  mem : e.mem = e'.mem
  esp : e.gpr .esp = e'.gpr .esp
  rd : e.rd = e'.rd
  wr : e.wr = e'.wr

theorem SameView.symm {e e' : State} (h : SameView e e') : SameView e' e :=
  ⟨h.mem.symm, h.esp.symm, h.rd.symm, h.wr.symm⟩

/-- A contract that reads its entry state only through its memory, `esp` and
permissions, where cdecl passes the arguments, never through the other
registers. -/
structure ViewOnly (k : Contract isa) : Prop where
  pre : ∀ {e e' : State}, SameView e e' → k.pre e → k.pre e'
  post : ∀ {e e' t : State}, SameView e e' → k.post e t → k.post e' t
  pub : ∀ {e₁ e₂ e₁' e₂' : State}, SameView e₁ e₁' → SameView e₂ e₂' → k.pub e₁ e₂ → k.pub e₁' e₂'

/-- What the ABI reads of a state, the same in two states with the same view. -/
theorem abi_view {e e' : State} (h : SameView e e') :
    abi.mem e = abi.mem e' ∧ abi.rd e = abi.rd e' ∧ abi.wr e = abi.wr e' ∧
      (∀ ws, abi.argArea ws e = abi.argArea ws e') ∧ (∀ n, abi.reserved n e = abi.reserved n e') ∧
      (∀ ws n, abi.wf ws n e = abi.wf ws n e') ∧
      (∀ ws vals, abi.args ws = some vals → vals e = vals e') := by
  refine ⟨h.mem, h.rd, h.wr, fun ws => ?_, fun n => ?_, fun ws n => ?_, fun ws vals hv => ?_⟩
  · simp only [abi, argAddr, h.esp]
  · simp only [abi, h.esp]
  · simp only [abi, h.esp]
  · simp only [abi] at hv
    split at hv
    · cases hv
      show List.map _ _ = List.map _ _
      refine List.map_congr_left fun p _ => ?_
      have e₁ : ∀ i, arg e i = arg e' i := fun i => by
        rw [arg, arg, argAddr, argAddr, h.mem, h.esp]
      rw [argVal, argVal, e₁, e₁]
    · cases hv

theorem abi_pub_view {e₁ e₂ e₁' e₂' : State} (h₁ : SameView e₁ e₁') (h₂ : SameView e₂ e₂') :
    abi.pub e₁ e₂ = abi.pub e₁' e₂' := by
  show (e₁.gpr .esp = e₂.gpr .esp) = (e₁'.gpr .esp = e₂'.gpr .esp)
  rw [h₁.esp, h₂.esp]

/-- Every contract of a signature reads only the arguments, `esp`, memory
and permissions. -/
theorem ViewOnly.sig {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} :
    ViewOnly (sig.contract abi pre post wa stack leak) := by
  refine ⟨fun {e e'} h hp => ?_, fun {e e' t} h hp => ?_, fun {e₁ e₂ e₁' e₂'} h₁ h₂ hp => ?_⟩
  · obtain ⟨hm, hrd, hwr, har, hre, hwf, hva⟩ := abi_view h
    revert hp
    simp only [Sig.contract]
    split
    · exact id
    · rename_i vals hv
      simp only [hva _ _ hv, hm, hrd, hwr, har, hre, hwf]; exact id
  · obtain ⟨hm, -, -, -, -, -, hva⟩ := abi_view h
    revert hp
    simp only [Sig.contract]
    split
    · exact id
    · rename_i vals hv
      simp only [hva _ _ hv, hm]; exact id
  · obtain ⟨hm₁, -, -, -, -, -, hva₁⟩ := abi_view h₁
    obtain ⟨hm₂, -, -, -, -, -, hva₂⟩ := abi_view h₂
    revert hp
    simp only [Sig.contract]
    split
    · exact id
    · rename_i vals hv
      simp only [hva₁ _ _ hv, hva₂ _ _ hv, hm₁, hm₂, abi_pub_view h₁ h₂]; exact id

/-- `body`, in a frame pushing `rs` from `s`, runs as the call of `c` with
the contract `k`: what `WP.callWith` gives of the call itself. -/
def CallBody (k : Contract isa) (c : Prog isa) (rs : List Reg) (body : Prog isa) (s : State) : Prop :=
  ∀ {rd wr : List Region}, 4 * rs.length + stackUse c + 4 ≤ (s.gpr .esp).toNat → CallPre k rs rd wr s →
    ∀ {Q : State → Prop},
    (∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame (wr ++ [below (s.gpr .esp) (4 * rs.length + stackUse c + 4)]) s.mem s'.mem →
      (∃ s₂ : State, Frame [below (s.gpr .esp) (4 * rs.length)] s₂.mem s'.mem ∧
        k.post ((pushed rs s).callEntry.withRegions rd wr) s₂) → Q s') →
    WP isa (.frame (.push rs) body (.pop .eax rs.length)) s Q

/-- The call of verified code. -/
theorem CallBody.call {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hsp : NoSp c) (hne : rs ≠ []) (hrs : Reg.esp ∉ rs) (s : State) : CallBody k c rs (.call n c) s :=
  fun hd hk _ hQ => WP.callWith hv hsp hne hrs hd hk hQ

/-- The body of a frame whose call's target is loaded after the push: the
table's address from `[esp + o]` (before the push), its word `j`, then the
indirect call of `ts`. -/
abbrev loadCall (rs : List Reg) (o j : Nat) (ts : List (String × Prog isa)) : Prog isa :=
  .seq (.block [.mov .eax (.mem ⟨.esp, 4 * rs.length + o⟩)])
    (.seq (.block [.mov .eax (.mem ⟨.eax, 4 * j⟩)]) (Code.icalls (.callr .eax) ts))

/-- What `loadCall rs o j ts` needs of the state `s` it is pushed from: the
table's address `tb` in the word at `esp + o` and the function's address `a`
in its word `j`, both readable and above the frame, and `a` the address of
`(n, c)` among `ts`. -/
structure LoadsTo (rs : List Reg) (o j : Nat) (ts : List (String × Prog isa)) (n : String) (c : Prog isa)
    (tb a : BitVec 32) (s : State) : Prop where
  n4 : 4 * rs.length ≤ (s.gpr .esp).toNat
  in₁ : InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) o) 4
  d₁ : Region.Disjoint ⟨addr (s.gpr .esp) o, 4⟩ (below (s.gpr .esp) (4 * rs.length))
  w₁ : s.mem.readW (addr (s.gpr .esp) o) 32 = tb
  in₂ : InRegions (s.rd ++ s.wr) (addr tb (4 * j)) 4
  d₂ : Region.Disjoint ⟨addr tb (4 * j), 4⟩ (below (s.gpr .esp) (4 * rs.length))
  w₂ : s.mem.readW (addr tb (4 * j)) 32 = a
  hf : icallTarget isa s (a.setWidth 64) ts = some (n, c)

/-- The state after the two loads. -/
abbrev loaded (rs : List Reg) (tb a : BitVec 32) (s : State) : State :=
  ((pushed rs s).setReg .eax tb).setReg .eax a

theorem loaded_gpr {rs : List Reg} {tb a : BitVec 32} {s : State} {r : Reg} (h : r ≠ .eax) :
    (loaded rs tb a s).gpr r = (pushed rs s).gpr r := by
  simp [State.setReg, h]

theorem loaded_view (rs : List Reg) (tb a : BitVec 32) (s : State) (rd wr : List Region) :
    SameView ((loaded rs tb a s).callEntry.withRegions rd wr) ((pushed rs s).callEntry.withRegions rd wr) :=
  ⟨rfl, by simp only [State.withRegions_gpr, State.callEntry_esp, loaded_gpr (r := .esp) (by decide)],
    rfl, rfl⟩

theorem inRegions_pushed {rs : List Reg} {s : State} {x : Addr} {n : Nat}
    (h : InRegions (s.rd ++ s.wr) x n) : InRegions ((pushed rs s).rd ++ (pushed rs s).wr) x n := by
  obtain ⟨q, hq, hc⟩ := h
  refine ⟨q, ?_, hc⟩
  rw [pushed_rd, pushed_wr]
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ hq
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)

theorem pushed_addr (rs : List Reg) (s : State) (o : Nat) :
    addr ((pushed rs s).gpr .esp) (4 * rs.length + o) = addr (s.gpr .esp) o := by
  simp only [addr, pushed_esp, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The table's address, read after the push. -/
theorem LoadsTo.read₁ {rs : List Reg} {o j : Nat} {ts : List (String × Prog isa)} {n : String} {c : Prog isa}
    {tb a : BitVec 32} {s : State} (h : LoadsTo rs o j ts n c tb a s) (hrs : Reg.esp ∉ rs) :
    (pushed rs s).mem.readW (addr ((pushed rs s).gpr .esp) (4 * rs.length + o)) 32 = tb := by
  rw [pushed_addr, (pushed_frame hrs h.n4).readW (Region.contains_self _ 4) (by simpa using h.d₁) (by decide),
    h.w₁]

/-- The function's address, read after the push. -/
theorem LoadsTo.read₂ {rs : List Reg} {o j : Nat} {ts : List (String × Prog isa)} {n : String} {c : Prog isa}
    {tb a : BitVec 32} {s : State} (h : LoadsTo rs o j ts n c tb a s) (hrs : Reg.esp ∉ rs) :
    (pushed rs s).mem.readW (addr tb (4 * j)) 32 = a := by
  rw [(pushed_frame hrs h.n4).readW (Region.contains_self _ 4) (by simpa using h.d₂) (by decide), h.w₂]

/-- The two loads run to `loaded`. -/
theorem LoadsTo.wp {rs : List Reg} {o j : Nat} {ts : List (String × Prog isa)} {n : String} {c : Prog isa}
    {tb a : BitVec 32} {s : State} (h : LoadsTo rs o j ts n c tb a s) (hrs : Reg.esp ∉ rs)
    {rest : Prog isa} {Q : State → Prop} (hq : WP isa rest (loaded rs tb a s) Q) :
    WP isa (.seq (.block [.mov .eax (.mem ⟨.esp, 4 * rs.length + o⟩)])
      (.seq (.block [.mov .eax (.mem ⟨.eax, 4 * j⟩)]) rest)) (pushed rs s) Q := by
  have r₁ := h.read₁ hrs
  have r₂ := h.read₂ hrs
  have hb : ((pushed rs s).setReg .eax tb).gpr .eax = tb := by simp [State.setReg]
  refine WP.seq (cons (s' := (pushed rs s).setReg .eax tb) ?_ (WP.block_nil_iff.mpr ?_))
  · rw [show exec (.mov .eax (.mem ⟨.esp, 4 * rs.length + o⟩)) (pushed rs s) =
      ((readSrc (pushed rs s) (.mem ⟨.esp, 4 * rs.length + o⟩)).map fun v => (pushed rs s).setReg .eax v) from rfl,
      readSrc_mem rfl (by rw [pushed_addr]; exact inRegions_pushed h.in₁), r₁]; rfl
  · refine WP.seq (cons (s' := loaded rs tb a s) ?_ (WP.block_nil_iff.mpr hq))
    rw [show exec (.mov .eax (.mem ⟨.eax, 4 * j⟩)) ((pushed rs s).setReg .eax tb) =
      ((readSrc ((pushed rs s).setReg .eax tb) (.mem ⟨.eax, 4 * j⟩)).map
        fun v => ((pushed rs s).setReg .eax tb).setReg .eax v) from rfl,
      readSrc_mem hb (inRegions_pushed (rs := rs) h.in₂)]
    show some (((pushed rs s).setReg .eax tb).setReg .eax ((pushed rs s).mem.readW (addr tb (4 * j)) 32)) = _
    rw [r₂]

/-- `WP.frame`, for a body that keeps `esp` by what it does rather than by
its instructions (an indirect call, whose callees' instructions are not
known). -/
theorem WP.frameEsp {rs : List Reg} {r : Reg} {body : Prog isa} {s : State} {Q : State → Prop}
    (hne : rs ≠ []) (hrs : .esp ∉ rs) (hr : r ≠ .esp) (hn : 4 * rs.length ≤ (s.gpr .esp).toNat)
    (hb : WP isa body (pushed rs s) fun s₂ => s₂.gpr .esp = (pushed rs s).gpr .esp ∧ ∀ m u,
      Frame [below (s.gpr .esp) (4 * rs.length)] s₂.mem m →
        Q { popped r rs.length s₂ with mem := m, unknowns := u }) :
    WP isa (.frame (.push rs) body (.pop r rs.length)) s Q := by
  obtain ⟨t, s₂, he, hp, hq⟩ := hb
  obtain ⟨-, hw⟩ := Exec.rdwr he
  have hpop : isa.pop (.pop r rs.length) (pushed rs s) s₂ = some { popped r rs.length s₂ with
      mem := lose s₂.mem ((s₂.gpr .esp).setWidth 64) (4 * rs.length) s₂.unknowns
      unknowns := fun n => s₂.unknowns (n + 2 * rs.length) } := by
    simp only [isa, pop]
    refine ite_eq_left ⟨by simpa using hne, hr, hp, hw, ?_⟩
    rw [pushed_wr, pushed_esp]; rfl
  exact ⟨_, _, Exec.frame (push_pushed hne hrs hn) he hpop,
    hq _ _ (by rw [hp, pushed_esp]; exact lose_frame _ _ _ _)⟩

/-- The indirect call from `loaded` reaches `(n, c)`. -/
theorem LoadsTo.target {rs : List Reg} {o j : Nat} {ts : List (String × Prog isa)} {n : String} {c : Prog isa}
    {tb a : BitVec 32} {s : State} (h : LoadsTo rs o j ts n c tb a s) :
    isa.icall (.callr .eax) (loaded rs tb a s) = some (a.setWidth 64) ∧
      icallTarget isa (loaded rs tb a s) (a.setWidth 64) ts = some (n, c) := by
  refine ⟨by show some _ = _; simp [State.setReg], ?_⟩
  rw [icallTarget_congr (s₂ := s) fun q _ => ?_]
  · exact h.hf
  · show ((loaded rs tb a s).syms q.1).setWidth 64 = (s.syms q.1).setWidth 64
    rw [show (loaded rs tb a s).syms = s.syms from pushRegs_syms s rs]

/-- A call whose target is loaded after the push runs as the call of the
function it reaches, its contract reading only memory, `esp` and
permissions. -/
theorem CallBody.load {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hsp : NoSp c) (hvo : ViewOnly k) (hne : rs ≠ []) (hrs : Reg.esp ∉ rs) {o j : Nat}
    {ts : List (String × Prog isa)} {tb a : BitVec 32} {s : State} (hl : LoadsTo rs o j ts n c tb a s) :
    CallBody k c rs (loadCall rs o j ts) s := by
  intro rd wr hd hk Q hQ
  have hn : 4 * rs.length ≤ (s.gpr .esp).toNat := by omega_using [hd]
  have e : ((pushed rs s).gpr .esp).toNat = (s.gpr .esp).toNat - 4 * rs.length := by
    rw [pushed_esp, sub_toNat hn]
  have ve : (loaded rs tb a s).gpr .esp = (pushed rs s).gpr .esp := loaded_gpr (by decide)
  obtain ⟨hi, hf⟩ := hl.target
  have vw := loaded_view rs tb a s rd wr
  refine WP.frameEsp hne hrs (by decide) hn (hl.wp hrs (WP.icalls_of_call hi hf ?_))
  refine WP.call hv hsp (by rw [ve, e]; omega_using [hd]) (hvo.pre vw.symm hk.pre)
    (by rw [show (loaded rs tb a s).rd = (pushed rs s).rd from rfl,
      show (loaded rs tb a s).wr = (pushed rs s).wr from rfl, pushed_rd, pushed_wr]; exact hk.cov)
    (by rw [show (loaded rs tb a s).wr = (pushed rs s).wr from rfl, pushed_wr]; exact hk.covw)
    fun s₂ rd₂ wr₂ cs₂ f₂ _ ⟨s₃, m₃, _, post₃⟩ => ⟨by rw [cs₂ .esp (by simp [calleeSaved]), ve], fun m u fl => ?_⟩
  have vm : (loaded rs tb a s).mem = (pushed rs s).mem := rfl
  refine hQ _ (by rw [popped_rd, rd₂, show (loaded rs tb a s).rd = (pushed rs s).rd from rfl, pushed_rd])
    (by rw [popped_wr, wr₂, show (loaded rs tb a s).wr = (pushed rs s).wr from rfl, pushed_wr]; rfl) (fun r hr => ?_) ?_
    ⟨s₃, by rw [m₃]; exact fl, hvo.post vw post₃⟩
  · by_cases h : r = .esp
    · subst h
      rw [popped_esp, cs₂ .esp hr, ve, pushed_esp]; exact BitVec.sub_add_cancel _ _
    · have hne' : r ≠ .eax := by
        rintro rfl; simp [calleeSaved] at hr
      rw [popped_gpr _ _ _ h hne', cs₂ r hr, loaded_gpr hne', pushed_gpr _ _ h]
  · rw [ve, vm] at f₂
    refine (((pushed_frame hrs hn).sub fun r hr => ?_).trans (f₂.sub fun r hr => ?_)).trans
      (fl.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_sub (by omega_using []) hd⟩
    rotate_left
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_sub (by omega_using []) hd⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · simp only [List.mem_singleton] at hr; subst hr
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        rw [pushed_esp]
        exact below_inner (by omega_using []) hd

/-- A run of a load: its trace is the address it reads. -/
theorem exec_load1 {d : Reg} {m : MemOp} {s s' : State} {t : List Leak}
    (he : Exec isa (.block [.mov d (.mem m)]) s t s') :
    t = [.addr (s.ea m)] ∧ s' = s.setReg d (s.mem.readW (s.ea m) 32) := by
  cases he with
  | block h =>
    have hx : exec (.mov d (.mem m)) s =
        if InRegions (s.rd ++ s.wr) (s.ea m) 4 then some (s.setReg d (s.mem.readW (s.ea m) 32)) else none := by
      show ((readSrc s (.mem m)).map fun v => s.setReg d v) = _
      show ((s.load32 (s.ea m)).map fun v => s.setReg d v) = _
      simp only [State.load32]
      split <;> rfl
    cases hc : exec (Instr.mov d (Src.mem m)) s with
    | none => simp [execBlock, hc] at h
    | some s₁ =>
      simp [execBlock, hc] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hx] at hc
      split at hc
      · cases hc; exact ⟨rfl, rfl⟩
      · cases hc

/-- Two runs of a call whose target is loaded after the push leak the same
trace when the callee's contract holds in both, its public data agrees, so
does `esp`, and both load the same table's address and function's address. -/
theorem RelCT.callLoad {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hvo : ViewOnly k) (hrs : Reg.esp ∉ rs) {o j : Nat}
    {p : String × Prog isa} {ts : List (String × Prog isa)} {P : State → State → Prop} (rd wr : List Region)
    (hP : ∀ s₁ s₂, P s₁ s₂ → CallPre k rs rd wr s₁ ∧ CallPre k rs rd wr s₂ ∧ s₁.gpr .esp = s₂.gpr .esp ∧
      k.pub ((pushed rs s₁).callEntry.withRegions rd wr) ((pushed rs s₂).callEntry.withRegions rd wr) ∧
      ∃ tb a, LoadsTo rs o j (p :: ts) n c tb a s₁ ∧ LoadsTo rs o j (p :: ts) n c tb a s₂) :
    RelCT isa P (.frame (.push rs) (loadCall rs o j (p :: ts)) (.pop .eax rs.length)) fun _ _ => True := by
  refine RelCT.frame (R := fun _ _ => True) (fun s₁ s₂ h => (hP _ _ h).2.2.1) ?_
  rintro _ _ t₁ t₂ y₁ y₂ ⟨s₁, s₂, hp, rfl, rfl⟩ e₁ e₂
  obtain ⟨k₁, k₂, hsp, hpub, tb, a, l₁, l₂⟩ := hP _ _ hp
  have hse : (pushed rs s₁).gpr .esp = (pushed rs s₂).gpr .esp := by rw [pushed_esp, pushed_esp, hsp]
  cases e₁ with
  | seq a₁ b₁ =>
  cases e₂ with
  | seq a₂ b₂ =>
  cases b₁ with
  | seq c₁ i₁ =>
  cases b₂ with
  | seq c₂ i₂ =>
  obtain ⟨rfl, rfl⟩ := exec_load1 a₁
  obtain ⟨rfl, rfl⟩ := exec_load1 a₂
  obtain ⟨rfl, rfl⟩ := exec_load1 c₁
  obtain ⟨rfl, rfl⟩ := exec_load1 c₂
  have hr₁ : (pushed rs s₁).mem.readW ((pushed rs s₁).ea ⟨.esp, 4 * rs.length + o⟩) 32 = tb := by
    rw [ea_mk]; exact l₁.read₁ hrs
  have hr₂ : (pushed rs s₂).mem.readW ((pushed rs s₂).ea ⟨.esp, 4 * rs.length + o⟩) 32 = tb := by
    rw [ea_mk]; exact l₂.read₁ hrs
  have hg : ∀ x : State, (x.setReg .eax tb).gpr .eax = tb := fun x => by simp [State.setReg]
  rw [hr₁] at i₁ ⊢
  rw [hr₂] at i₂ ⊢
  simp only [ea_mk (b := .eax), hg] at i₁ i₂ ⊢
  rw [show ((pushed rs s₁).setReg .eax tb).mem = (pushed rs s₁).mem from rfl, l₁.read₂ hrs] at i₁
  rw [show ((pushed rs s₂).setReg .eax tb).mem = (pushed rs s₂).mem from rfl, l₂.read₂ hrs] at i₂
  have v₁ := loaded_view rs tb a s₁ rd wr
  have v₂ := loaded_view rs tb a s₂ rd wr
  have hic : RelCT isa (fun w₁ w₂ => w₁ = loaded rs tb a s₁ ∧ w₂ = loaded rs tb a s₂)
      (Code.icalls (.callr .eax) (p :: ts)) fun _ _ => True := by
    refine RelCT.icalls_of_call (n := n) (RelCT.call (n := n) hv hct rd wr ?_) ?_
    · rintro _ _ ⟨rfl, rfl⟩
      refine ⟨hvo.pre v₁.symm k₁.pre, hvo.pre v₂.symm k₂.pre, hvo.pub v₁.symm v₂.symm hpub, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show (loaded rs tb a s₁).rd = (pushed rs s₁).rd from rfl,
          show (loaded rs tb a s₁).wr = (pushed rs s₁).wr from rfl, pushed_rd, pushed_wr]; exact k₁.cov
      · rw [show (loaded rs tb a s₁).wr = (pushed rs s₁).wr from rfl, pushed_wr]; exact k₁.covw
      · rw [show (loaded rs tb a s₂).rd = (pushed rs s₂).rd from rfl,
          show (loaded rs tb a s₂).wr = (pushed rs s₂).wr from rfl, pushed_rd, pushed_wr]; exact k₂.cov
      · rw [show (loaded rs tb a s₂).wr = (pushed rs s₂).wr from rfl, pushed_wr]; exact k₂.covw
      · rw [loaded_gpr (by decide), loaded_gpr (by decide), hse]
    · rintro _ _ ⟨rfl, rfl⟩
      exact ⟨_, l₁.target.1, l₂.target.1, l₁.target.2, l₂.target.2, rfl⟩
  obtain ⟨rfl, -⟩ := hic _ _ _ _ _ _ ⟨rfl, rfl⟩ i₁ i₂
  refine ⟨?_, trivial⟩
  rw [ea_mk, ea_mk, hse]

/-- Two runs of `body`, in a frame pushing `rs`, leak the same trace when the
callee's contract holds in both, its public data agrees, and so does `esp`:
what `RelCT.callWith` gives of a call. -/
def CallRel (k : Contract isa) (rs : List Reg) (body : Prog isa) (P : State → State → Prop) : Prop :=
  ∀ (rd wr : List Region), (∀ s₁ s₂, P s₁ s₂ → CallPre k rs rd wr s₁ ∧ CallPre k rs rd wr s₂ ∧
      s₁.gpr .esp = s₂.gpr .esp ∧
      k.pub ((pushed rs s₁).callEntry.withRegions rd wr) ((pushed rs s₂).callEntry.withRegions rd wr)) →
    RelCT isa P (.frame (.push rs) body (.pop .eax rs.length)) fun _ _ => True

/-- The call of verified code. -/
theorem CallRel.call {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (P : State → State → Prop) : CallRel k rs (.call n c) P :=
  fun rd wr h => RelCT.callWith hv hct rd wr fun s₁ s₂ hp => h s₁ s₂ hp

/-- A call whose target is loaded after the push, the same in both runs. -/
theorem CallRel.load {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hvo : ViewOnly k) (hrs : Reg.esp ∉ rs) {o j : Nat}
    {p : String × Prog isa} {ts : List (String × Prog isa)} {P : State → State → Prop}
    (hl : ∀ s₁ s₂, P s₁ s₂ → ∃ tb a, LoadsTo rs o j (p :: ts) n c tb a s₁ ∧ LoadsTo rs o j (p :: ts) n c tb a s₂) :
    CallRel k rs (loadCall rs o j (p :: ts)) P :=
  fun rd wr h => RelCT.callLoad hv hct hvo hrs rd wr fun s₁ s₂ hp =>
    let ⟨k₁, k₂, e, pub⟩ := h s₁ s₂ hp
    ⟨k₁, k₂, e, pub, hl s₁ s₂ hp⟩

/-- `CallRel.load`, for any list of functions that is not empty. -/
theorem CallRel.load_ne {rs : List Reg} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) (hvo : ViewOnly k) (hrs : Reg.esp ∉ rs) {o j : Nat}
    {ts : List (String × Prog isa)} (hne : ts ≠ []) {P : State → State → Prop}
    (hl : ∀ s₁ s₂, P s₁ s₂ → ∃ tb a, LoadsTo rs o j ts n c tb a s₁ ∧ LoadsTo rs o j ts n c tb a s₂) :
    CallRel k rs (loadCall rs o j ts) P := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons p ts => exact CallRel.load hv hct hvo hrs hl

end VG.X86
