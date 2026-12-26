module

public import VerifiedGarbage.Proof.Framework.RISCV64.FramedRun
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.Consts
public import VerifiedGarbage.Proof.Framework.RISCV64.StackScratch
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega

/-!
# A function with a frame record (64-bit RISC-V)

`framed_scrubbed`: code verified for a function, with `stack` bytes of stack,
is verified as `framed` runs it, with 16 more, if the function's arguments
are all in registers and its postcondition reads the memory on return only
within its buffers.

The code's run is its run from the state it is verified in, the caller's with
the stack pointer moved down by 16 and `s0` set to the caller's stack pointer
(`inner`): that state's memory does not have the frame record, but the code
cannot tell, since the record is in no region the code may access, and above
every frame of its own (`Above`, `Proof/Framework/RISCV64/FramedRun.lean`). So
neither the precondition, nor what the function leaks, nor its public data
need to be shown not to depend on the record's bytes. The same facts give
that the code leaves the record as it was, so that the pop loads the caller's
`s0` and `ra`.
-/

@[expose] public section

namespace VG.RISCV64

open VG.RISCV64.Scrub

/-! ## Calling conventions with all arguments in registers -/

/-- What `framed` needs of a calling convention, of functions whose arguments
are all in registers: that `inner s` is like `s`, with 16 bytes less of stack,
to the code it runs. -/
structure FrameAbi (A : Abi isa) : Prop where
  args : ∀ ws f, ws.length ≤ 8 → A.args ws = some f → ∀ s, f (inner s) = f s
  len : ∀ ws f, ws.length ≤ 8 → A.args ws = some f → ∀ s, (f s).length = ws.length
  area : ∀ ws s, ws.length ≤ 8 → A.argArea ws s = []
  reserved : ∀ n s, A.reserved n s = stackBelow s.sp n
  room : ∀ ws n s, ws.length ≤ 8 → A.wf ws n s → n = 0 ∨ n ≤ s.sp.toNat
  wf : ∀ ws n s, ws.length ≤ 8 → A.wf ws (n + 16) s → A.wf ws n (inner s)
  mono : ∀ ws n N s, ws.length ≤ 8 → n ≤ N → A.wf ws N s → A.wf ws n s
  /-- The regions `A` leaves out of `A.rd` (tables of constants) are apart
  from the stack. -/
  regions : ∀ ws n s, ws.length ≤ 8 → A.wf ws n s → ∀ r ∈ s.rd ++ s.wr,
    r ∈ A.rd s ++ A.wr s ∨ ∀ q ∈ stackBelow s.sp n, r.Disjoint q
  pub : ∀ s₁ s₂, A.pub s₁ s₂ → A.pub (inner s₁) (inner s₂)
  pubSp : ∀ s₁ s₂, A.pub s₁ s₂ → s₁.sp = s₂.sp
  mem : ∀ s, A.mem s = s.mem
  rd : ∀ s, A.rd (inner s) = A.rd s
  wr : ∀ s, A.wr s = s.wr
  ret : ∀ s, A.ret s = s.gpr .a0
  sym : ∀ f, A.sym = some f → ∀ s, f (inner s) = f s

theorem stackBelow_inner {s : State} {n : Nat} {r : Region} (h : ∀ q ∈ stackBelow s.sp (n + 16), q.Disjoint r) :
    ∀ q ∈ stackBelow (inner s).sp n, q.Disjoint r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro q hq; cases hq
  · rw [stackBelow_pos _ hn]
    intro q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact (h _ (by rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _)).sub_left
      (below_below s.sp 16 n)

theorem FrameAbi.abi : FrameAbi abi where
  args ws f hk h s := by
    simp only [VG.RISCV64.abi, show ws.length ≤ argRegs.length from hk, ite_true, Option.some.injEq] at h
    subst h
    refine List.map_congr_left fun q hq => ?_
    have : q ≠ .s0 := by rintro rfl; exact absurd (List.mem_of_mem_take hq) (by decide)
    simp only [inner, this, ite_false]
  len ws f hk h s := by
    simp only [VG.RISCV64.abi, show ws.length ≤ argRegs.length from hk, ite_true, Option.some.injEq] at h
    subst h
    rw [List.length_map, List.length_take]; exact Nat.min_eq_left hk
  area ws s hk := by
    have : ws.length - argRegs.length = 0 := Nat.sub_eq_zero_of_le hk
    simp only [VG.RISCV64.abi, this, ite_true]
  reserved _ _ := rfl
  room ws n s hk h := by
    obtain ⟨-, h, -⟩ := h
    cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr h
  wf ws n s hk h := by
    obtain ⟨h16, h, -⟩ := h
    have h' : n + 16 ≤ s.sp.toNat := h
    have e := toNat_sub16 (a := s.sp) (by omega_using [h'])
    refine ⟨?_, ?_, .inl hk⟩
    · change (s.sp - 16).toNat % 16 = 0
      rw [e]; omega_using [h', h16]
    · cases n with
      | zero => trivial
      | succ n =>
        change n + 1 ≤ (s.sp - 16).toNat
        rw [e]; omega_using [h']
  mono ws n N s hk hn h := by
    obtain ⟨h16, h, h3⟩ := h
    refine ⟨h16, ?_, h3⟩
    cases n with
    | zero => trivial
    | succ n =>
      cases N with
      | zero => exact absurd hn (Nat.not_succ_le_zero _)
      | succ N => exact Nat.le_trans hn h
  regions _ _ _ _ _ r hr := .inl hr
  pub _ _ h := by show _ - _ = _ - _; rw [h]
  pubSp _ _ h := h
  mem _ := rfl
  rd _ := rfl
  wr _ := rfl
  ret _ := rfl
  sym f h _ := by cases h; rfl

theorem FrameAbi.withFns {A : Abi isa} (h : FrameAbi A) (fns : List String) : FrameAbi (A.withFns fns) := by
  cases fns with
  | nil => exact h
  | cons f fns => exact { h with
      pub := fun _ _ hp => ⟨h.pub _ _ hp.1, hp.2⟩
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1 }

theorem FrameAbi.withConsts {A : Abi isa} (h : FrameAbi A) (cs : List (String × List (BitVec 64))) :
    FrameAbi (A.withConsts cs) := by
  unfold Abi.withConsts
  split
  · exact h
  · exact h
  · rename_i f hf _
    have hs := h.sym f hf
    exact { h with
      room := fun ws n s hk hw => h.room ws n s hk hw.1
      wf := fun ws n s hk hw => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
        refine ⟨h.wf ws n s hk h₁, by rw [h.rd, hs]; exact h₂, by rw [h.mem, hs]; rwa [h.mem] at h₃, ?_,
          by rw [hs]; exact h₅⟩
        rw [hs]
        intro t ht
        obtain ⟨p, q, r⟩ := h₄ t ht
        refine ⟨p, by rw [h.wr] at q ⊢; exact q, fun x hx => ?_⟩
        rw [h.reserved] at r hx
        exact (stackBelow_inner (fun y hy => (r y hy).symm) x hx).symm
      mono := fun ws n N s hk hn hw => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
        refine ⟨h.mono ws n N s hk hn h₁, h₂, h₃, fun t ht => ?_, h₅⟩
        obtain ⟨p, q, r⟩ := h₄ t ht
        refine ⟨p, q, fun x hx => ?_⟩
        rw [h.reserved] at r hx
        rcases Nat.eq_zero_or_pos n with rfl | h0
        · cases hx
        rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
        refine (r _ (by rw [stackBelow_pos _ (by omega_using [h0, hn])]; exact List.mem_singleton_self _)).sub_right
          (below_sub hn ?_)
        rcases h.room _ _ _ hk h₁ with h' | h'
        · omega_using [h']
        · exact Nat.lt_of_le_of_lt h' s.sp.isLt
      regions := fun ws n s hk hw r hr => by
        obtain ⟨h₁, h₂, -, h₄, -⟩ := hw
        rcases h.regions ws n s hk h₁ r hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · rw [← List.take_append_drop ((A.rd s).length - _) (A.rd s)] at hr
            rcases List.mem_append.mp hr with hr | hr
            · exact .inl (List.mem_append_left _ hr)
            · rw [h₂] at hr
              have := (h₄ r hr).2.2
              rw [h.reserved] at this
              exact .inr this
          · exact .inl (List.mem_append_right _ hr)
        · exact .inr hr
      pub := fun _ _ hp => ⟨h.pub _ _ hp.1, by rw [hs, hs]; exact hp.2⟩
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1
      rd := fun s => by show List.take _ _ = List.take _ _; rw [h.rd] }

@[simp] theorem inner_mem (s : State) : (inner s).mem = s.mem := rfl

theorem words_inner (s : State) (T : FnTable) : T.words isa (inner s) = T.words isa s := rfl

theorem FrameAbi.withTables {A : Abi isa} (h : FrameAbi A) (sig : Sig) (hk : (sig.words A.ptrBits).length ≤ 8)
    (ts : List (String × List FnTable)) : FrameAbi (A.withTables sig ts) := by
  cases ts with
  | nil => exact h
  | cons t ts => exact { h with
      room := fun ws n s hk hw => h.room ws n s hk hw.1
      wf := fun ws n s hk hw => by
        obtain ⟨h₁, h₂, h₃⟩ := hw
        refine ⟨h.wf ws n s hk h₁, ?_, h₃⟩
        cases e : A.args ws with
        | none => rw [e] at h₂; exact h₂
        | some f =>
          simp only [e] at h₂ ⊢
          simpa only [h.args ws f hk e s, h.mem, words_inner, inner_mem] using h₂
      mono := fun ws n N s hk hn hw => ⟨h.mono ws n N s hk hn hw.1, hw.2⟩
      regions := fun ws n s hk hw => h.regions ws n s hk hw.1
      pub := fun s₁ s₂ hp => by
        obtain ⟨h₁, h₂, h₃⟩ := hp
        refine ⟨h.pub _ _ h₁, h₂, ?_⟩
        cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
        | none => rw [e] at h₃; exact h₃
        | some f =>
          simp only [e] at h₃ ⊢
          simpa only [h.args _ f (by rw [List.length_map]; exact hk) e, h.mem, words_inner, inner_mem] using h₃
      pubSp := fun _ _ hp => h.pubSp _ _ hp.1 }

/-! ## The contract of a framed function -/

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- The postcondition `post` reads the memory on return only within the
function's buffers, given the precondition. -/
abbrev PostOut (A : Abi isa) (sig : Sig) (pre : Curry (sig.words A.ptrBits) (Mem → Prop))
    (post : sig.Post A.ptrBits) : Prop :=
  ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
    Curry.apply (sig.words A.ptrBits) pre vs m →
    (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sig.words A.ptrBits) post vs m m₁ r → Curry.apply (sig.words A.ptrBits) post vs m m₂ r

/-- What the precondition with 16 more bytes of stack gives of the frame
record: room for it, apart from every region of the caller's, and the
precondition of the code it surrounds. -/
theorem FrameAbi.contractPre (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {s : State}
    (hs : (sig.contract A pre post wa (stack + 16) leak).pre s) :
    16 ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) ∧
      (sig.contract A pre post wa stack leak).pre (inner s) := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e, hA.area _ _ hk', List.map_nil, List.append_nil] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
    rw [hA.reserved] at hres
    have hroom : stack + 16 ≤ s.sp.toNat := by
      rcases hA.room _ _ _ hk' hwf with h | h
      · exact absurd h (Nat.succ_ne_zero _)
      · exact h
    have hsub : Region.Sub (record s) (below s.sp (stack + 16)) :=
      below_sub (by omega_using []) (Nat.lt_of_le_of_lt hroom s.sp.isLt)
    have hmem : below s.sp (stack + 16) ∈ stackBelow s.sp (stack + 16) := by
      rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _
    refine ⟨Nat.le_trans (Nat.le_add_left _ _) hroom, fun r hr => ?_, hA.wf _ _ _ hk' hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hA.regions _ _ _ hk' hwf r hr with hr | hr
      · rw [hrd, hwr] at hr
        rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr <;>
          exact (hres _ hmem a (List.mem_filter.mp ha).1).sub_left hsub
      · exact (hr _ hmem).symm.sub_left hsub
    · rw [hA.rd, hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hrd
    · rw [hA.wr, hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; rw [hA.wr] at hwr; exact hwr
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hpw
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem, hA.reserved]
      exact fun q hq a ha => stackBelow_inner (fun y hy => hres y hy a ha) q hq
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hnw
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hpr

/-- The public data with 16 more bytes of stack are public for the code the
frame record surrounds. -/
theorem FrameAbi.contractPub (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {s₁ s₂ : State}
    (hp : (sig.contract A pre post wa (stack + 16) leak).pub s₁ s₂) :
    s₁.sp = s₂.sp ∧ (sig.contract A pre post wa stack leak).pub (inner s₁) (inner s₂) := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hp ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hp; exact hp.elim
  | some f =>
    simp only [e] at hp ⊢
    simp only [hA.args _ f hk' e, hA.mem, inner_mem] at hp ⊢
    obtain ⟨h₁, h₂⟩ := hp
    cases leak with
    | none => exact ⟨hA.pubSp _ _ h₁, hA.pub _ _ h₁, h₂⟩
    | some g => exact ⟨hA.pubSp _ _ h₁.1, ⟨hA.pub _ _ h₁.1, h₁.2⟩, h₂⟩

/-- A state that satisfies a contract satisfies it with less stack, if the
calling convention needs no more for it. -/
theorem preMono_of {n N : Nat} (hn : n ≤ N) {s : State} (hr : ∀ n, A.reserved n s = stackBelow s.sp n)
    (hw : A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) N s →
      (N = 0 ∨ N ≤ s.sp.toNat) ∧ A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) n s)
    (hs : (sig.contract A pre post wa N leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, h⟩ := hs
    refine ⟨(hw hwf).2, hrd, hwr, hpw, ?_, h⟩
    rw [hr] at hres ⊢
    refine fun r hr a ha => ?_
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · cases hr
    rw [stackBelow_pos _ h0, List.mem_singleton] at hr; subst hr
    exact (hres _ (by rw [stackBelow_pos _ (by omega_using [h0, hn])]; exact List.mem_singleton_self _) a ha).sub_left
      (below_sub hn (by
        rcases (hw hwf).1 with h | h
        · omega_using [h]
        · exact Nat.lt_of_le_of_lt h s.sp.isLt))

/-- `preMono_of` when every argument is in a register. -/
theorem FrameAbi.preMono (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {n N : Nat} (hn : n ≤ N)
    {s : State} (hs : (sig.contract A pre post wa N leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  exact preMono_of hn (fun n => hA.reserved n s) (fun h => ⟨hA.room _ _ _ hk' h, hA.mono _ _ _ s hk' hn h⟩) hs

/-- What the postcondition of a framed function needs: that of the code the
frame record surrounds is still one when the record's bytes change. -/
abbrev PostKept (k k' : Contract isa) : Prop :=
  ∀ (s u : State) (m : Mem), k'.pre s → k.post (inner s) u →
    (∀ x, ¬ (record s).Contains x 1 → m x = u.mem x) → k'.post s (framedEnd s u m)

/-- The postcondition of the code the frame record surrounds gives that of
the framed function, if it reads the memory on return only within the
function's buffers. -/
theorem FrameAbi.kept_of_out (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) (hpost : PostOut A sig pre post) :
    PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 16) leak) := by
  intro s u m hs hq hm
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hs hq ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs hq ⊢
    simp only [hA.args _ f hk' e, hA.mem, hA.ret, inner_mem] at hs hq ⊢
    obtain ⟨hwf, -, -, -, hres, -, hpr⟩ := hs
    rw [hA.reserved] at hres
    refine hpost _ _ _ _ _ ((hA.len _ f hk' e s).trans (List.length_map _)) (by
      cases h : A.alignsBufs with
      | true => rw [h] at hpr; exact hpr.1
      | false => rw [h] at hpr; exact hpr) (fun b hb a ha => ?_) hq
    have hroom : stack + 16 ≤ s.sp.toNat := by
      rcases hA.room _ _ _ hk' hwf with h | h
      · exact absurd h (Nat.succ_ne_zero _)
      · exact h
    exact (hm a fun hc => hres _ (by rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _) b
      (List.mem_append_left _ (List.mem_append_left _ hb)) a (below_sub (by omega_using []) (Nat.lt_of_le_of_lt hroom s.sp.isLt) a hc) ha).symm

/-- The postcondition of the code the frame record surrounds gives that of
the framed function, if what the cleanup's proof needs of it holds
(`Scrub.PostOut`: it reads the memory on return only within the regions, and
only the result's bits of `a0`). -/
theorem FrameAbi.kept_of_scrubPost (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {rb : Nat}
    (hpost : Scrub.PostOut (sig.contract A pre post wa stack leak) rb) :
    PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 16) leak) := by
  intro s u m hs hq hm
  obtain ⟨-, hd, hs'⟩ := hA.contractPre hk hs
  have hq' := hpost (inner s) u (framedEnd s u m) hs' hq
    (fun x ⟨r, hr, hx⟩ => hm x fun hX => hd r hr x hX hx) (by simp only [framedEnd]; rfl)
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hs hq' ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hq' ⊢
    simpa only [hA.args _ f hk' e, hA.mem, inner_mem] using hq'

/-! ## A framed function is verified -/

theorem Outside.inner {s₁ s₂ : State} (h : Outside 0 s₁ s₂) : Outside 0 (inner s₁) (inner s₂) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨h₁, h₂, fun r hr => ?_, ?_, ?_, h₆⟩
  · simp only [VG.RISCV64.inner]
    split
    · exact h₅
    · exact h₃ r hr
  · simp only [VG.RISCV64.inner, show (Reg.a0 = .s0) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
      ite_false]
    exact h₄
  · simp only [VG.RISCV64.inner]; rw [h₅]

/-- What `framed c` does from a state that meets the contract with the frame
record's 16 bytes, for code `c` verified without them. -/
theorem framed_runs {c : Prog isa} (hA : FrameAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hk : (sig.words A.ptrBits).length ≤ 8) {s : State} (hs : (sig.contract A pre post wa (stack + 16) leak).pre s) :
    ∃ t u m, Exec isa c (inner s) t u ∧ abiPreserved (inner s) u ∧
      (sig.contract A pre post wa stack leak).post (inner s) u ∧
      Exec isa (Impl.Frame.RISCV64.framed c) s
        ((addrs (.pushRa .s0) s).map .addr ++ t ++ (addrs (.popRa .s0) u).map .addr)
        (framedEnd s u m) ∧
      ∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - 16) 16 u.unknowns x else u.mem x := by
  obtain ⟨h₁, h₂, h₃⟩ := hA.contractPre hk hs
  obtain ⟨t, u, he, ha, hq⟩ := h.1 _ h₃
  obtain ⟨m, hm⟩ := framed_run h₁ h₂ he
  exact ⟨t, u, m, he, ha, hq, hm⟩

/-- Code verified for a function, whose arguments are all in registers and
whose postcondition does not read the frame record's bytes, meets its contract
in constant time in a frame that holds its frame record, with 16 more bytes of
stack. -/
theorem Verified.framed {c : Prog isa} (hA : FrameAbi A)
    (h : Verified target c (sig.contract A pre post wa stack leak)) (hk : (sig.words A.ptrBits).length ≤ 8)
    (hpost : PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 16) leak))
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    Verified target (Impl.Frame.RISCV64.framed c) (sig.contract A pre post wa (stack + 16) leak) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, m, -, ha, hq, e, hm⟩ := framed_runs hA h hk hs
    refine ⟨_, _, e, ⟨fun r hr => ?_, rfl, rfl⟩, hpost s u m hs hq fun x hx => ?_⟩
    · have hra : r ≠ .ra := by rintro rfl; exact absurd hr (by decide)
      by_cases h0 : r = .s0
      · subst h0; simp only [framedEnd]; rfl
      · have := ha.1 r hr
        simp only [inner, h0, ite_false] at this
        simp only [framedEnd, h0, hra, ite_false]; exact this
    · rw [hm, ite_eq_right_iff.mpr fun h => absurd h hx]
  · obtain ⟨u₁, v₁, m₁, f₁, a₁, -, x₁, -⟩ := framed_runs hA h hk h₁
    obtain ⟨u₂, v₂, m₂, f₂, a₂, -, x₂, -⟩ := framed_runs hA h hk h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    have hv : v₁.sp = v₂.sp := by
      rw [a₁.2.1, a₂.2.1]; show _ - _ = _ - _; rw [hsp]
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      h.2.1 _ _ _ _ _ _ (hA.contractPre hk h₁).2.2 (hA.contractPre hk h₂).2.2 hp' f₁ f₂]
    simp only [addrs, hsp, hv]

theorem framedEnd_a0 (s u : State) (m : Mem) : (framedEnd s u m).gpr .a0 = u.gpr .a0 := rfl

theorem Outside.framedEnd {n : Nat} {s₁ s₂ u₁ u₂ : State} {m₁ m₂ : Mem} (ho : Outside 0 s₁ s₂)
    (hu : Outside n u₁ u₂) (hm : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → m₁ x = m₂ x) :
    Outside n (framedEnd s₁ u₁ m₁) (framedEnd s₂ u₂ m₂) := by
  obtain ⟨-, -, h₃, h₄, -, -⟩ := hu
  refine ⟨ho.1, ho.2.1, fun r hr => ?_, h₄, ho.2.2.2.2.1, hm⟩
  simp only [VG.RISCV64.framedEnd]
  split
  · next h => subst h; exact ho.2.2.1 _ (by decide)
  · split
    · next h => subst h; exact ho.2.2.1 _ (by decide)
    · exact h₃ r hr

/-- `Verified.framed` of code with its cleanup, which also returns without
secret residue, and uses the frame pointer so that a profiler can follow it. -/
theorem framed_keptS {c : Prog isa} {rb : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hc : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 8)
    (hpost : PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 16) leak))
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) :
    VerifiedScrubbed target (Impl.Frame.RISCV64.framed c) (sig.contract A pre post wa (stack + 16) leak) rb := by
  obtain ⟨hv, hres, hret, hfp⟩ := h
  have hrun := fun s => framed_runs (s := s) hA hv hk
  refine ⟨Verified.framed hA hv hk hpost hsat,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨u₁, v₁, m₁, f₁, -, -, x₁, w₁⟩ := hrun s₁ h₁
    obtain ⟨u₂, v₂, m₂, f₂, -, -, x₂, w₂⟩ := hrun s₂ h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    have p₁ := (hA.contractPre hk h₁).2.2
    have p₂ := (hA.contractPre hk h₂).2.2
    obtain rfl := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hun := (Exec.unknowns_agree f₁ [] [] f₂ (hc _ _ (contract_pub hp')) hu
      (by show _ - _ = _ - _; rw [hsp]) rfl).2
    have hr := hres _ _ _ _ _ _ p₁ p₂ hp' ho.inner hu f₁ f₂
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    have hm : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → v₁.mem x = v₂.mem x →
        m₁ x = m₂ x := by
      intro x hx hvx
      rw [w₁, w₂, show record s₂ = record s₁ by simp only [record, hsp]]
      by_cases hx' : (record s₁).Contains x 1
      · have hrec : withRecord s₁ x = withRecord s₂ x := by
          simp only [withRecord, Mem.write]
          rw [ho.2.2.1 .ra (by decide), ho.2.2.1 .s0 (by decide), hsp, ho.2.2.2.2.2 x hx]
        simp only [hx', ite_true, lose]; rw [hrec, hun, hsp]
      · simp only [hx', ite_false]; exact hvx
    have hrd : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ∀ r ∈ v₁.rd ++ v₁.wr, ¬ r.Contains x 1 := by
      intro x hx r hr'
      rw [(Exec.rdwr f₁).1, (Exec.rdwr f₁).2.1] at hr'; exact hx r hr'
    rcases hr with hr | ⟨hr, f, hf, h₁', h₂'⟩
    · exact .inl (ho.framedEnd hr fun x hx => hm x hx (hr.2.2.2.2.2 x (hrd x hx)))
    · refine .inr ⟨ho.framedEnd hr fun x hx => hm x hx (hr.2.2.2.2.2 x (hrd x hx)), f, hf, ?_, ?_⟩
      · rw [framedEnd_a0]; exact h₁'
      · rw [framedEnd_a0]; exact h₂'
  · intro ty f h₁ h₂ s t s' hs e
    obtain ⟨u, v, m, x, -, -, x', -⟩ := hrun s hs
    rw [(Exec.det e x').2]
    have := hret ty f h₁ h₂ _ _ _ (hA.contractPre hk hs).2.2 x
    show (framedEnd s v m).gpr .a0 = f ((framedEnd s v m).gpr .a0)
    rw [framedEnd_a0]; exact this
  · exact ⟨rfl, rfl, fun h => (Bool.noConfusion h), ⟨rfl, fun _ h => by cases h⟩, hfp.sets⟩
  · intro s t s' hs e
    obtain ⟨u, v, m, -, -, -, x, -⟩ := hrun s hs
    rw [(Exec.det e x).2]; rfl

/-! ### Code with the cleanup `scrubAll` -/

theorem inames_frameBody (b : Nat) : inames (Impl.Scrub.RISCV64.frameBody b : Prog isa) = [] := by
  unfold Impl.Scrub.RISCV64.frameBody; split <;> rfl

theorem inames_wipe : ∀ cs : List Nat, inames (Impl.Scrub.RISCV64.wipe cs : Prog isa) = []
  | [] => rfl
  | b :: bs => by
    simp only [Impl.Scrub.RISCV64.wipe, inames, inames_frameBody, inames_wipe bs, List.append_nil]

/-- The cleanup calls nothing indirectly. -/
theorem inames_scrubAll {rb W : Nat} {c : Prog isa} :
    inames (Impl.Scrub.RISCV64.scrubAll rb W c) = inames c := by
  simp only [Impl.Scrub.RISCV64.scrubAll, Impl.Scrub.RISCV64.scrubTail, inames, inames_wipe, List.append_nil]

/-- Code that takes no tables of functions calls nothing indirectly. -/
theorem syms_of_tablesCall_nil {c : Prog isa} (hc : tablesCall c [] = true) (s₁ s₂ : State) (_ : A.pub s₁ s₂) :
    ∀ n ∈ inames c, s₁.syms n = s₂.syms n := by
  intro n hn
  have := List.all_eq_true.mp hc n hn
  simp only [tableFns, List.flatMap_nil, List.not_mem_nil, decide_false, Bool.false_eq_true] at this

/-- A function whose cleanup is `scrubAll`, in its frame: from its proof
without the frame, what its cleanup's proof needs of its postcondition
(`Scrub.PostOut`), that the code before the cleanup takes no tables of
functions, and a state that meets the contract with the frame record's 16
bytes. -/
theorem framed_scrubAll {c : Prog isa} {rb W : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target (Impl.Scrub.RISCV64.scrubAll rb W c) (sig.contract A pre post wa stack leak) rb)
    (hc : tablesCall c [] = true)
    (hpost : Scrub.PostOut (sig.contract A pre post wa stack leak) rb)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hk : (sig.words A.ptrBits).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.RISCV64.framed (Impl.Scrub.RISCV64.scrubAll rb W c))
      (sig.contract A pre post wa (stack + 16) leak) rb :=
  framed_keptS hA h (by rw [inames_scrubAll]; exact syms_of_tablesCall_nil hc) hk (hA.kept_of_scrubPost hk hpost) hsat

/-! ## Satisfiability with more stack -/

/-- A contract some state satisfies is satisfied with less stack. -/
theorem FrameAbi.stackMono (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {n N : Nat} (hn : n ≤ N)
    (h : ∃ s, (sig.contract A pre post wa N leak).pre s) : ∃ s, (sig.contract A pre post wa n leak).pre s :=
  h.elim fun s hs => ⟨s, hA.preMono hk hn hs⟩

end

/-- `satArg` with the values `ints` for the integers. -/
def satArgOf (sig : Sig) (ints : List Nat) (i : Nat) : BitVec 64 :=
  match (sig.words abi.ptrBits)[i]? with
  | some .addr => BitVec.ofNat 64 (2 ^ 40 * (i + 1))
  | _ => BitVec.ofNat 64 (ints.getD i 0)

/-- `satRegs` with the values `ints` for the integers (an entry for each
argument word, that of a pointer unused). -/
def satRegsOf (sig : Sig) (ints : List Nat) : State :=
  let g : Reg → BitVec 64 := fun r => match r with
    | .a0 => satArgOf sig ints 0 | .a1 => satArgOf sig ints 1 | .a2 => satArgOf sig ints 2
    | .a3 => satArgOf sig ints 3 | .a4 => satArgOf sig ints 4 | .a5 => satArgOf sig ints 5
    | .a6 => satArgOf sig ints 6 | .a7 => satArgOf sig ints 7 | _ => 0
  let vs := (argRegs.take (sig.words abi.ptrBits).length).map g
  let bufs := Sig.bufs sig.params vs
  { gpr := g, sp := BitVec.ofNat 64 (2 ^ 63), mem := fun _ => 0,
    rd := (bufs.filter (!·.2)).map (·.1) ++ Sig.lists abi.ptrBits (fun _ => 0) sig.params vs, wr := (bufs.filter (·.2)).map (·.1) }

/-- A contract whose arguments are all in registers is satisfiable with any
stack up to a megabyte if `satRegsOf` satisfies what `Sig.check` evaluates
and its further precondition. -/
theorem sat_regsOf (ints : List Nat) {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satRegsOf sig ints) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (fun _ => 0)) :
    ∃ s, (sig.contract abi pre post wa stack leak).pre s := by
  refine FrameAbi.abi.stackMono hk hs ?_
  have hk' : (sig.words 64).length ≤ argRegs.length := hk
  refine ⟨satRegsOf sig ints, Sig.contract_pre_of_check hc ?_⟩
  simp only [Sig.wfPre, abi, List.length_map, hk', ite_true]
  exact ⟨⟨by show (BitVec.ofNat 64 (2 ^ 63)).toNat % 16 = 0; decide,
      by show (2 ^ 20 : Nat) ≤ (BitVec.ofNat 64 (2 ^ 63)).toNat; decide, .inl trivial⟩, hp⟩

/-! ### With tables of constants -/

/-- The address of table `i` in `tablesMem`. -/
def tableAt (i : Nat) : Addr := BitVec.ofNat 64 (2 ^ 50 + 2 ^ 30 * i)

/-- A memory that holds the tables `cs`, from number `i`, each at its
`tableAt`, and zeros elsewhere. -/
def tablesMem : Nat → List (String × List (BitVec 64)) → Mem
  | _, [] => fun _ => 0
  | i, c :: cs => fun a => if (a - tableAt i).toNat < 8 * c.2.length then constMem (tableAt i) c.2 a
    else tablesMem (i + 1) cs a

/-- The addresses `tablesMem` has the tables at. -/
def tablesSym : Nat → List (String × List (BitVec 64)) → String → BitVec 64
  | _, [] => fun _ => 0
  | i, c :: cs => fun n => if n = c.1 then tableAt i else tablesSym (i + 1) cs n

/-- What `sat_constsOf` needs of the tables, which it evaluates. -/
def tablesOk (cs : List (String × List (BitVec 64))) : Bool :=
  decide (cs.map (·.1)).Nodup && cs.all (fun c => decide (c.2.length < 2 ^ 26)) && decide (cs.length < 2 ^ 10)

theorem tableAt_toNat {i : Nat} (h : i < 2 ^ 10) : (tableAt i).toNat = 2 ^ 50 + 2 ^ 30 * i := by
  rw [tableAt, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [h])

/-- A table's address: one of those from `i` on. -/
theorem tablesSym_eq : ∀ (i : Nat) (cs : List (String × List (BitVec 64))) (c), c ∈ cs →
    ∃ j, i ≤ j ∧ j < i + cs.length ∧ tablesSym i cs c.1 = tableAt j
  | i, d :: cs, c, hc => by
    by_cases h : c.1 = d.1
    · exact ⟨i, Nat.le_refl _, by simp, by simp [tablesSym, h]⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl h
      · obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c hc
        exact ⟨j, by omega_using [h₁], by rw [List.length_cons]; omega_using [h₂], by simp only [tablesSym, h, ite_false, h₃]⟩

theorem tablesMem_held : ∀ (i : Nat) (cs : List (String × List (BitVec 64))), i + cs.length < 2 ^ 10 →
    (∀ c ∈ cs, c.2.length < 2 ^ 26) → (cs.map (·.1)).Nodup →
    Abi.constsHeld (tablesMem i cs) (tablesSym i cs) cs
  | i, [], _, _, _ => fun _ h => by cases h
  | i, d :: cs, hi, hl, hn => by
    rw [List.length_cons] at hi
    have hd := hl d (List.mem_cons_self ..)
    have hai := tableAt_toNat (i := i) (by omega_using [hi])
    rw [List.map_cons, List.nodup_cons] at hn
    intro c hc k hk
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [show tablesSym i (c :: cs) c.1 = tableAt i by simp [tablesSym]]
      rw [← constMem_held (tableAt i) c.2 (by omega_using [hd]) k hk]
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun j hj => ?_)
      simp only [tablesMem]
      refine ite_eq_left ?_
      bv_omega
    · have hne : c.1 ≠ d.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem hc')
      have hs : tablesSym i (d :: cs) c.1 = tablesSym (i + 1) cs c.1 := by simp only [tablesSym, hne, ite_false]
      rw [hs, ← tablesMem_held (i + 1) cs (by omega_using [hi]) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hn.2 c hc' k hk]
      obtain ⟨j, h₁, h₂, h₃⟩ := tablesSym_eq (i + 1) cs c hc'
      have haj := tableAt_toNat (i := j) (by omega_using [h₂, hi])
      have hc₂ := hl c (List.mem_cons_of_mem _ hc')
      refine congrArg (BitVec.setWidth 64) (Mem.read_congr fun x hx => ?_)
      simp only [tablesMem]
      refine ite_eq_right ?_
      rw [h₃]
      have hge : 2 ^ 30 * (i + 1) ≤ 2 ^ 30 * j := Nat.mul_le_mul_left _ h₁
      generalize 2 ^ 30 * j = J at haj hge
      rw [Nat.mul_add] at hge
      generalize 2 ^ 30 * i = I at hai hge
      bv_omega

/-- `satRegsOf` with a memory that holds the tables `cs`, which it may not
read. -/
def satTablesOf (sig : Sig) (ints : List Nat) (cs : List (String × List (BitVec 64))) : State :=
  { satRegsOf sig ints with syms := tablesSym 0 cs, mem := tablesMem 0 cs }

/-- `sat_regsOf` of a contract with tables of constants. -/
theorem sat_constsOf (ints : List Nat) {sig : Sig} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 20)
    (hc : Sig.check abi sig wa (2 ^ 20) (satTablesOf sig ints (c₀ :: cs)) = true)
    (hb : (satRegsOf sig ints).wr.all (fun r => decide (r.base.toNat + r.len ≤ 2 ^ 50)) = true)
    (ht : tablesOk (c₀ :: cs) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegsOf sig ints)) (tablesMem 0 (c₀ :: cs))) :
    ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).pre s := by
  refine (FrameAbi.abi.withConsts (c₀ :: cs)).stackMono hk hs ?_
  have hk' : (sig.words 64).length ≤ argRegs.length := hk
  have hbase : (sig.contract abi pre post wa (2 ^ 20) leak).pre (satTablesOf sig ints (c₀ :: cs)) := by
    refine Sig.contract_pre_of_check hc ?_
    simp only [Sig.wfPre, abi, List.length_map, hk', ite_true]
    exact ⟨⟨by show (BitVec.ofNat 64 (2 ^ 63)).toNat % 16 = 0; decide,
      by show (2 ^ 20 : Nat) ≤ (BitVec.ofNat 64 (2 ^ 63)).toNat; decide, .inl trivial⟩, hp⟩
  simp only [tablesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht hb
  obtain ⟨⟨hn, hlen⟩, hcs⟩ := ht
  have hrL : (Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)).length = (c₀ :: cs).length := by simp [Abi.constRegions]
  refine ⟨(satTablesOf sig ints (c₀ :: cs)).withRegions
    ((satRegsOf sig ints).rd ++ Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)) (satRegsOf sig ints).wr,
    pre_consts.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have e : stripConsts (c₀ :: cs) ((satTablesOf sig ints (c₀ :: cs)).withRegions
        ((satRegsOf sig ints).rd ++ Abi.constRegions (tablesSym 0 (c₀ :: cs)) (c₀ :: cs)) (satRegsOf sig ints).wr) =
        satTablesOf sig ints (c₀ :: cs) := by
      simp only [stripConsts, State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.take_left']
      rfl
    rw [e]; exact hbase
  · simp only [State.withRegions, List.length_append, hrL, Nat.add_sub_cancel, List.drop_left']
    rfl
  · exact tablesMem_held 0 _ (by omega_using [hcs]) hlen hn
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c hc'
    have ha := tableAt_toNat (i := j) (by omega_using [h₂, hcs])
    have hl := hlen c hc'
    have hj : j < 2 ^ 10 := by omega_using [h₂, hcs]
    change (tablesSym 0 (c₀ :: cs) c.1).toNat + _ ≤ _ ∧ _
    simp only [satTablesOf, State.withRegions, h₃]
    refine ⟨by show _ ≤ 2 ^ 64; omega_using [ha, hl, hj], fun r hr x hx hx' => ?_, fun r hr x hx hx' => ?_⟩
    · have := hb r hr
      simp only [Region.Contains] at hx hx'
      bv_omega
    · have e : r = ⟨BitVec.ofNat 64 (2 ^ 63) - BitVec.ofNat 64 (2 ^ 20), 2 ^ 20⟩ := by
        have : r ∈ stackBelow (BitVec.ofNat 64 (2 ^ 63)) (2 ^ 20) := hr
        rwa [stackBelow_pos _ (by decide), List.mem_singleton] at this
      subst e
      simp only [Region.Contains] at hx hx'
      bv_omega
  · intro t ht
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, -, h₂, h₃⟩ := tablesSym_eq 0 _ c hc'
    change (tablesSym 0 (c₀ :: cs) c.1).toNat % 64 = 0
    rw [h₃, tableAt_toNat (by omega_using [h₂, hcs])]
    omega_using []

/-- A contract that also makes functions' addresses public has the same
precondition. -/
theorem sat_fns {A : Abi isa} {sig : Sig} {f : String} {fns : List String}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (h : ∃ s, (sig.contract A pre post wa stack leak).pre s) :
    ∃ s, (sig.contract (A.withFns (f :: fns)) pre post wa stack leak).pre s := h


end VG.RISCV64
