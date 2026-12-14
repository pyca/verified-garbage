module

public import VerifiedGarbage.Impl.CallRa.RISCV64
public import VerifiedGarbage.Proof.Framework.RISCV64.CallWipe
import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset

/-!
# A call in a frame that keeps the return address (RISC-V)

`Verified.callRa`: a function verified against `sig.contract` with `stack`
bytes of stack, whose arguments are all in registers, is verified against the
same contract with `stack + 16` bytes when called by `callRa`, which keeps
its return address in a frame of 16 bytes (`Impl.CallRa.RISCV64.callRa`).
The callee runs from the state after the push and the call with the
permissions of its own contract, its caller's (`raEntry`). The frame is
memory the callee's contract reads on entry, which the caller's says nothing
of, and the pop loses it: the precondition, leak and postcondition must read
the memory on entry only within the buffers (`hpre`, `hleak`, `hpost`), and
the postcondition the memory on return only within them (`hpostOut`).
-/

@[expose] public section

namespace VG.RISCV64

open VG.Impl.CallRa.RISCV64 (callRa)
open VG.RISCV64.RegUpd

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- The state the callee runs from, with the permissions of its contract. -/
def raEntry (s : State) : State := (pushed .ra s).callEntry.withRegions s.rd s.wr

theorem raEntry_gpr (s : State) {q : Reg} (h : q ∉ linkRegs) : (raEntry s).gpr q = s.gpr q := by
  rw [raEntry, State.withRegions_gpr, State.callEntry_gpr _ h]; rfl

@[simp] theorem raEntry_sp (s : State) : (raEntry s).sp = s.sp - 16 := rfl
@[simp] theorem raEntry_mem (s : State) : (raEntry s).mem = (pushed .ra s).mem := rfl
@[simp] theorem raEntry_rd (s : State) : (raEntry s).rd = s.rd := rfl
@[simp] theorem raEntry_wr (s : State) : (raEntry s).wr = s.wr := rfl

theorem regArgs_raEntry (s : State) : regArgs sig (raEntry s) = regArgs sig s :=
  List.map_congr_left fun q hq => raEntry_gpr s (argRegs_not_link q (List.mem_of_mem_take hq))

/-- The push writes only the frame. -/
theorem ra_pushed_frame (s : State) : Frame [⟨s.sp - 16, 16⟩] s.mem (pushed .ra s).mem := by
  refine (Frame.refl _ _).write (List.mem_singleton_self _) _ ?_
  simp only [Region.Contains]
  rw [show s.sp - 16 + 8 - (s.sp - 16) = 8 from by bv_omega]
  decide

/-- What the caller's contract gives of the stack. -/
theorem ra_sp (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true) {s : State}
    (hs : (sig.contract abi pre post wa (stack + 16) leak).pre s) :
    s.sp.toNat % 16 = 0 ∧ stack + 16 ≤ s.sp.toNat := by
  rw [pre_regs' hk hl] at hs
  exact ⟨hs.1.1, by rcases hs.1.2 with h | h <;> omega_using [h]⟩

/-- The buffers lie apart from the stack below `sp` that the caller's
contract reserves. -/
theorem ra_out (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true) {s : State}
    (hs : (sig.contract abi pre post wa (stack + 16) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), (below s.sp (stack + 16)).Disjoint b.1 := by
  rw [pre_regs' hk hl] at hs
  obtain ⟨-, -, -, -, hres, -, -, -⟩ := hs
  intro b hb
  exact hres _ (by rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _) b hb

/-- The frame lies in the stack below `sp`. -/
theorem ra_frame_sub {s : State} (hs : 16 ≤ s.sp.toNat) (n : Nat) (hn : n + 16 < 2 ^ 64) :
    Region.Sub ⟨s.sp - 16, 16⟩ (below s.sp (n + 16)) := by
  have e : s.sp - 16 = s.sp - BitVec.ofNat 64 (n + 16) + BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have := s.sp.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (16 : BitVec 64).toNat = 16 from rfl]
    omega_using [hs, hn]
  rw [e]
  exact Offset.sub_base _ (by omega_using [])

/-- The callee's entry agrees with the caller's memory in the buffers. -/
theorem ra_agree (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true) {s : State}
    (hs : (sig.contract abi pre post wa (stack + 16) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), ∀ x, b.1.Contains x 1 → (raEntry s).mem x = s.mem x := by
  obtain ⟨-, hsb⟩ := ra_sp hk hl hs
  intro b hb x hx
  refine ra_pushed_frame s x fun R hR hc => ?_
  simp only [List.mem_singleton] at hR; subst hR
  exact ra_out hk hl hs b hb x (ra_frame_sub (by omega_using [hsb]) stack (by have := s.sp.isLt; omega_using [hsb])
    x hc) hx

/-- The caller's precondition gives the callee's at its entry. -/
theorem ra_bodyPre (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract abi pre post wa (stack + 16) leak).pre s) :
    (sig.contract abi pre post wa stack leak).pre (raEntry s) := by
  obtain ⟨hal, hsb⟩ := ra_sp hk hl hs
  have hag := ra_agree hk hl hs
  rw [pre_regs' hk hl] at hs
  obtain ⟨-, hrd, hwr, hpw, hres, hnw, hpr, halb⟩ := hs
  refine (pre_regs' hk hl).mpr ?_
  have e16 : (s.sp - 16).toNat = s.sp.toNat - 16 := by
    rw [BitVec.toNat_sub, show (16 : BitVec 64).toNat = 16 from rfl]; have := s.sp.isLt; omega_using [hsb]
  rw [regArgs_raEntry, raEntry_sp, raEntry_rd, raEntry_wr]
  refine ⟨⟨by rw [e16]; omega_using [hal, hsb], .inr (by rw [e16]; omega_using [hsb])⟩, hrd, hwr, hpw, ?_, hnw,
    ?_, halb⟩
  · intro x hx a ha
    rcases Nat.eq_zero_or_pos stack with h0 | h0
    · subst h0; simp [stackBelow] at hx
    · rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
      exact (hres _ (by rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _) a ha).sub_left
        (below_body s.sp stack)
  · rw [raEntry_mem]
    exact hpre _ _ _ (regArgs_length sig s hk) (fun b hb x hx => (hag b hb x hx).symm) hpr

/-- The callee's public data, from the caller's. -/
theorem ra_bodyPub (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    {s₁ s₂ : State} (h₁ : (sig.contract abi pre post wa (stack + 16) leak).pre s₁)
    (h₂ : (sig.contract abi pre post wa (stack + 16) leak).pre s₂)
    (hp : (sig.contract abi pre post wa (stack + 16) leak).pub s₁ s₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    (sig.contract abi pre post wa stack leak).pub (raEntry s₁) (raEntry s₂) := by
  rw [pub_regsL hk hl] at hp ⊢
  obtain ⟨⟨hsp, hlk⟩, hpa⟩ := hp
  rw [regArgs_raEntry, regArgs_raEntry, raEntry_sp, raEntry_sp, hsp]
  refine ⟨⟨rfl, ?_⟩, hpa⟩
  cases leak with
  | none => trivial
  | some f =>
    show Curry.apply _ f (regArgs sig s₁) (raEntry s₁).mem = Curry.apply _ f (regArgs sig s₂) (raEntry s₂).mem
    rw [hleak _ _ _ (regArgs_length sig s₁ hk) (ra_agree hk hl h₁),
      hleak _ _ _ (regArgs_length sig s₂ hk) (ra_agree hk hl h₂)]
    exact hlk

theorem ra_covers (s : State) :
    Covers (s.rd ++ s.wr) ((pushed .ra s).rd ++ (pushed .ra s).wr) ∧ Covers s.wr (pushed .ra s).wr :=
  ⟨Covers.append (Covers.refl _) (Covers.of_mem fun _ hx => List.mem_cons_of_mem _ hx),
    Covers.of_mem fun _ hx => List.mem_cons_of_mem _ hx⟩

/-- A run of `callRa`: the callee's run, then the pop. -/
theorem ra_wp {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hd : sdepth body ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    {s : State} (hs : (sig.contract abi pre post wa (stack + 16) leak).pre s) :
    WP isa (callRa name body) s fun s' =>
      abiPreserved s s' ∧ (sig.contract abi pre post wa (stack + 16) leak).post s s' := by
  obtain ⟨hal, hsb⟩ := ra_sp hk hl hs
  have hspl := s.sp.isLt
  have hout := ra_out hk hl hs
  have hag := ra_agree hk hl hs
  have hfs := ra_frame_sub (s := s) (by omega_using [hsb]) stack (by omega_using [hsb])
  refine WP.frame (by omega_using [hsb]) ?_
  refine WP.callAny h.1 (rd := s.rd) (wr := s.wr) (ra_bodyPre hk hl hpre hs) (ra_covers s).1 (ra_covers s).2
    (fun s' rd' wr' sp' fr' cs' post' => ?_) (by omega_using [hd, hsb])
  have sp₂ : s'.sp = s.sp - 16 := sp'
  have hwr : s.wr = ((Sig.bufs sig.params (regArgs sig s)).filter (·.2)).map (·.1) :=
    ((pre_regs' hk hl).mp hs).2.2.1
  -- The return address, in the frame's slot, which the callee does not write.
  have hslot : s'.mem.read (s'.sp + 8) 8 = s.gpr .ra := by
    rw [sp₂, show (8 : Addr) = BitVec.ofNat 64 8 from rfl]
    rw [Frame.read fr' (r := ⟨s.sp - 16 + BitVec.ofNat 64 8, 8⟩) (Region.contains_self _ _) (fun r hr => ?_)
      (by decide)]
    · exact read_write_self _ _ _
    · have fs : Region.Sub ⟨s.sp - 16 + BitVec.ofNat 64 8, 8⟩ (below s.sp (stack + 16)) :=
        fun x hx => hfs x (Offset.sub_base (s.sp - 16) (d := 8) (n := 8) (k := 16) (by omega_using []) x hx)
      rcases List.mem_append.mp hr with hr | hr
      · rw [hwr] at hr
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
        exact (hout b (List.mem_filter.mp hb).1).sub_left fs
      · simp only [List.mem_singleton] at hr; subst hr
        show Region.Disjoint _ (below (s.sp - 16) (sdepth body))
        exact Offset.disjoint_below _ (by omega_using [hd, hsb])
  intro m u fm
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · show (s'.write .ra _).gpr r = _
    rw [gpr_write_of_ne _ _ (fun e => by subst e; revert hr; decide), cs' r hr]; rfl
  · show s'.sp + 16 = s.sp
    rw [sp₂]; exact BitVec.sub_add_cancel _ _
  · show (s'.write .ra (s'.mem.read (s'.sp + 8) 8)).gpr .ra = s.gpr .ra
    rw [gpr_write_self, hslot]
  · rw [post_regs' hk] at post' ⊢
    rw [show (pushed .ra s).callEntry.withRegions s.rd s.wr = raEntry s from rfl, regArgs_raEntry, raEntry_mem,
      State.withRegions_mem, State.withRegions_gpr] at post'
    have h₁ := hpost _ _ _ _ _ (regArgs_length sig s hk) (fun b hb x hx => hag b hb x hx) post'
    show Curry.apply _ post (regArgs sig s) s.mem m
      (((s'.write .ra (s'.mem.read (s'.sp + 8) 8)).gpr .a0).setWidth _)
    rw [gpr_write_of_ne _ _ (by decide)]
    refine hpostOut _ _ _ _ _ (regArgs_length sig s hk) (fun b hb x hx => ?_) h₁
    refine (fm x fun R hR hc => ?_).symm
    simp only [List.mem_singleton] at hR; subst hR
    exact hout b hb x (hfs x hc) hx

/-- Two runs of `callRa` leak the same. -/
theorem ra_ct {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    ConstantTime isa (sig.contract abi pre post wa (stack + 16) leak).pre
      (sig.contract abi pre post wa (stack + 16) leak).pub (callRa name body) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  refine (RelCT.frame (P := fun a b => (sig.contract abi pre post wa (stack + 16) leak).pre a ∧
      (sig.contract abi pre post wa (stack + 16) leak).pre b ∧ (sig.contract abi pre post wa (stack + 16) leak).pub a b)
    (R := fun _ _ => True) (fun _ _ h => ((pub_regsL hk hl).mp h.2.2).1.1)
    (RelCT.callEx h.1 h.2.1 fun _ _ ⟨σ₁, σ₂, ⟨p₁, p₂, pp⟩, ha, hb⟩ => ?_)
    s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂).1
  subst ha hb
  exact ⟨σ₁.rd, σ₁.wr, σ₂.rd, σ₂.wr, ra_bodyPre hk hl hpre p₁, ra_bodyPre hk hl hpre p₂,
    ra_bodyPub hk hl p₁ p₂ pp hleak, (ra_covers σ₁).1, (ra_covers σ₁).2, (ra_covers σ₂).1, (ra_covers σ₂).2⟩

/-- Code verified against a contract whose arguments are all in registers is
verified against it with 16 more bytes of stack when called by `callRa`, if
the contract reads the memory on entry only within the buffers (`hpre`,
`hpost`, `hleak`) and the postcondition the memory on return only within
them (`hpostOut`). -/
theorem Verified.callRa {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hd : sdepth body ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' x)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 16) leak).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak) :
    Verified target (callRa name body) (sig.contract abi pre post wa (stack + 16) leak) :=
  ⟨fun _ hs => ra_wp h hk hl hd hpre hpost hpostOut hs, ra_ct h hk hl hpre hleak, hsat⟩

end

end VG.RISCV64
