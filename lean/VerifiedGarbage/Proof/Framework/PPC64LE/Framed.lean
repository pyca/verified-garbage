module

public import VerifiedGarbage.Proof.Framework.PPC64LE.FramedRun
public import VerifiedGarbage.Proof.Framework.PPC64LE.Scrub
public import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.Omega

/-!
# A function with a frame record (64-bit little-endian PowerPC)

`Verified.framed`: code verified for a function, with `stack` bytes of stack,
is verified as `framed` runs it, with 56 more, if the function's arguments are
all in registers, its code's frames use at most `stack` bytes, and its
postcondition reads the memory on return only within its buffers. `framed`'s
frame takes 32 of the 56; the rest keep the code's frames clear of the low 24
bytes of the address space, where the doubleword `framed` saves its return
address in, 16 bytes above the caller's stack pointer, may wrap around to.

The code's run is its run from the state it is verified in, the caller's with
the stack pointer moved down by 32 and the return address in `r0` (`inner`):
that state's memory has neither the return address `framed` saves nor its
back chain, but the code cannot tell, since neither is in a region the code
may access, nor in its frames (`Above`, `Proof/Framework/PPC64LE/FramedRun.lean`).
So neither the precondition, nor what the function leaks, nor its public data
need to be shown not to depend on those bytes.
-/

@[expose] public section

namespace VG.PPC64LE

open VG.PPC64LE.Scrub

@[simp] theorem inner_mem (s : State) : (inner s).mem = s.mem := rfl

theorem inner_gpr (s : State) (r : Reg) : (inner s).gpr r = if r = .r0 then s.lr else s.gpr r := rfl

/-- The bytes a framed function, called from `s`, changes in memory outside
what its code changes: the doubleword of its caller's frame where it saves its
return address, and its frame's 32 bytes, which it releases. -/
def Touched (s : State) (x : Addr) : Prop := (lrSlot s).Contains x 1 ∨ (below s.sp 32).Contains x 1

instance (s : State) (x : Addr) : Decidable (Touched s x) := by unfold Touched; infer_instance

theorem saved_touched {s : State} {x : Addr} (h : Saved s x) : Touched s x := by
  rcases h with h | h
  · exact .inl h
  · refine .inr ?_
    simp only [Region.Contains] at h ⊢
    bv_omega

/-- The memory a framed function returns with is that its code returns with
but on the bytes it touches. -/
theorem lose_off {s u : State} {m : Mem} (hm : ∀ x, m x = if Saved s x then withRecord s x else u.mem x)
    (x : Addr) (hx : ¬ Touched s x) : lose m (s.sp - 32) 32 u.unknowns x = u.mem x := by
  have hs : ¬ Saved s x := fun h => hx (saved_touched h)
  have hb : ¬ (x - (s.sp - 32)).toNat < 32 := fun h => hx (.inr (by simp only [Region.Contains]; bv_omega))
  simp only [lose, hb, ite_false, hm, hs]

/-! ## Calling conventions with all arguments in registers -/

/-- The stack a function reserves from `inner s`, with `n` bytes, is in that
it reserves from `s`, with `n + 56`. -/
theorem resv_inner {s : State} {n : Nat} {r : Region} (hn : n + 56 < 2 ^ 64)
    (h : ∀ q ∈ abi.reserved (n + 56) s, q.Disjoint r) : ∀ q ∈ abi.reserved n (inner s), q.Disjoint r := by
  intro q hq
  have hsub : Region.Sub q (below s.sp (n + 32)) := resv_sub_below s.sp (a := 32) (by decide) hq
  have hb : below s.sp (n + 56) ∈ abi.reserved (n + 56) s :=
    resv_of_below (sp := s.sp) (n := n + 56) (by rw [stackBelow_pos s.sp (by omega_using [])]; exact List.mem_singleton_self _)
  exact (h _ hb).sub_left fun a ha => below_sub (sp := s.sp) (a := n + 32) (b := n + 56) (by omega_using []) hn a (hsub a ha)

/-- A function reserves less with less stack. -/
theorem resv_mono {s : State} {n N : Nat} {r : Region} (hn : n ≤ N) (hN : N < 2 ^ 64)
    (h : ∀ q ∈ abi.reserved N s, q.Disjoint r) : ∀ q ∈ abi.reserved n s, q.Disjoint r := by
  intro q hq
  obtain ⟨h0, hq | hq⟩ := mem_resv hq <;> subst hq
  · exact (h _ (resv_of_below (by rw [stackBelow_pos _ (by omega_using [h0, hn])]; exact List.mem_singleton_self _))).sub_left
      (below_sub hn hN)
  · obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega_using [h0, hn]⟩
    exact h _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- What `framed` needs of a calling convention, of functions whose arguments
are all in registers: that `inner s` is like `s`, with 56 bytes less of stack,
to the code it runs. -/
structure FrameAbi (A : Abi isa) : Prop where
  args : ∀ ws f, ws.length ≤ 8 → A.args ws = some f → ∀ s, f (inner s) = f s
  len : ∀ ws f, ws.length ≤ 8 → A.args ws = some f → ∀ s, (f s).length = ws.length
  area : ∀ ws s, ws.length ≤ 8 → A.argArea ws s = []
  reserved : ∀ n s, A.reserved n s = abi.reserved n s
  room : ∀ ws n s, ws.length ≤ 8 → A.wf ws n s → n = 0 ∨ n ≤ s.sp.toNat
  wf : ∀ ws n s, ws.length ≤ 8 → A.wf ws (n + 56) s → A.wf ws n (inner s)
  mono : ∀ ws n N s, ws.length ≤ 8 → n ≤ N → A.wf ws N s → A.wf ws n s
  /-- The regions `A` leaves out of `A.rd` (tables of constants) are apart
  from the stack the function reserves. -/
  regions : ∀ ws n s, ws.length ≤ 8 → A.wf ws n s → ∀ r ∈ s.rd ++ s.wr,
    r ∈ A.rd s ++ A.wr s ∨ ∀ q ∈ abi.reserved n s, r.Disjoint q
  pub : ∀ s₁ s₂, A.pub s₁ s₂ → A.pub (inner s₁) (inner s₂)
  pubSp : ∀ s₁ s₂, A.pub s₁ s₂ → s₁.sp = s₂.sp
  mem : ∀ s, A.mem s = s.mem
  rd : ∀ s, A.rd (inner s) = A.rd s
  wr : ∀ s, A.wr s = s.wr
  ret : ∀ s, A.ret s = s.gpr .r3
  sym : ∀ f, A.sym = some f → ∀ s, f (inner s) = f s

theorem FrameAbi.abi : FrameAbi abi where
  args ws f hk h s := by
    simp only [VG.PPC64LE.abi, show ws.length ≤ argRegs.length from hk, ite_true, Option.some.injEq] at h
    subst h
    refine List.map_congr_left fun q hq => ?_
    have : q ≠ .r0 := by rintro rfl; exact absurd (List.mem_of_mem_take hq) (by decide)
    simp only [inner_gpr, this, ite_false]
  len ws f hk h s := by
    simp only [VG.PPC64LE.abi, show ws.length ≤ argRegs.length from hk, ite_true, Option.some.injEq] at h
    subst h
    rw [List.length_map, List.length_take]; exact Nat.min_eq_left hk
  area ws s hk := by
    have : ws.length - argRegs.length = 0 := Nat.sub_eq_zero_of_le hk
    simp only [VG.PPC64LE.abi, this, ite_true]
  reserved _ _ := rfl
  room _ _ _ _ h := abi_wf_stack h
  wf ws n s hk h := by
    simp only [VG.PPC64LE.abi, show ws.length ≤ argRegs.length from hk, ite_true] at h ⊢
    have h' : n + 56 ≤ s.sp.toNat := h
    cases n with
    | zero => trivial
    | succ n =>
      show n + 1 ≤ (s.sp - BitVec.ofNat 64 32).toNat
      rw [toNat_sub_ofNat' (by omega_using [h'])]; omega_using [h']
  mono ws n N s hk hn h := by
    simp only [VG.PPC64LE.abi, show ws.length ≤ argRegs.length from hk, ite_true] at h ⊢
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

theorem FrameAbi.lt {A : Abi isa} (h : FrameAbi A) {ws : List Nat} {n : Nat} {s : State} (hk : ws.length ≤ 8)
    (hw : A.wf ws n s) : n < 2 ^ 64 := by
  rcases h.room _ _ _ hk hw with h' | h'
  · omega_using [h']
  · exact Nat.lt_of_le_of_lt h' s.sp.isLt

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
        exact (resv_inner (h.lt hk h₁) (fun y hy => (r y hy).symm) x hx).symm
      mono := fun ws n N s hk hn hw => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
        refine ⟨h.mono ws n N s hk hn h₁, h₂, h₃, fun t ht => ?_, h₅⟩
        obtain ⟨p, q, r⟩ := h₄ t ht
        refine ⟨p, q, fun x hx => ?_⟩
        rw [h.reserved] at r hx
        exact (resv_mono hn (h.lt hk h₁) (fun y hy => (r y hy).symm) x hx).symm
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

/-- What the precondition with 56 more bytes of stack gives of the frame
record: room for it and the code's frames, the bytes it touches apart from
every region of the caller's, and the precondition of the code it
surrounds. -/
theorem FrameAbi.contractPre (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {s : State}
    (hs : (sig.contract A pre post wa (stack + 56) leak).pre s) :
    stack + 56 ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, ∀ x, Touched s x → ¬ r.Contains x 1) ∧
      (sig.contract A pre post wa stack leak).pre (inner s) := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e, hA.area _ _ hk', List.map_nil, List.append_nil] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
    rw [hA.reserved] at hres
    have hroom : stack + 56 ≤ s.sp.toNat := by
      rcases hA.room _ _ _ hk' hwf with h | h
      · exact absurd h (Nat.succ_ne_zero _)
      · exact h
    have hlt : stack + 56 < 2 ^ 64 := Nat.lt_of_le_of_lt hroom s.sp.isLt
    have hb : below s.sp (stack + 56) ∈ VG.PPC64LE.abi.reserved (stack + 56) s :=
      resv_of_below (sp := s.sp) (n := stack + 56) (by rw [stackBelow_pos s.sp (by omega_using [])]; exact List.mem_singleton_self _)
    have hl : (⟨s.sp + 16, 8⟩ : Region) ∈ VG.PPC64LE.abi.reserved (stack + 56) s :=
      List.mem_append_right _ (List.mem_singleton_self _)
    /- Each byte touched is in a region reserved. -/
    have ht : ∀ x, Touched s x → ∃ q ∈ VG.PPC64LE.abi.reserved (stack + 56) s, q.Contains x 1 := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨_, hl, hx⟩
      · exact ⟨_, hb, below_sub (sp := s.sp) (a := 32) (by omega_using []) hlt x hx⟩
    refine ⟨hroom, fun r hr x hx => ?_, hA.wf _ _ _ hk' hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨q, hq, hqx⟩ := ht x hx
      rcases hA.regions _ _ _ hk' hwf r hr with hr | hr
      · rw [hrd, hwr] at hr
        rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr <;>
          exact hres _ hq a (List.mem_filter.mp ha).1 x hqx
      · exact fun hc => hr q hq x hc hqx
    · rw [hA.rd, hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hrd
    · rw [hA.wr, hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; rw [hA.wr] at hwr; exact hwr
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hpw
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem, hA.reserved]
      exact fun q hq a ha => resv_inner hlt (fun y hy => hres y hy a ha) q hq
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hnw
    · rw [hA.args _ f hk' e, hA.mem, inner_mem, ← hA.mem]; exact hpr

/-- The public data with 56 more bytes of stack are public for the code the
frame record surrounds. -/
theorem FrameAbi.contractPub (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {s₁ s₂ : State}
    (hp : (sig.contract A pre post wa (stack + 56) leak).pub s₁ s₂) :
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

/-- A state that satisfies a contract satisfies it with less stack. -/
theorem FrameAbi.preMono (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {n N : Nat} (hn : n ≤ N)
    {s : State} (hs : (sig.contract A pre post wa N leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, h⟩ := hs
    refine ⟨hA.mono _ _ _ s hk' hn hwf, hrd, hwr, hpw, ?_, h⟩
    rw [hA.reserved] at hres ⊢
    exact fun r hr a ha => resv_mono hn (hA.lt hk' hwf) (fun q hq => hres q hq a ha) r hr

/-- A contract some state satisfies is satisfied with less stack. -/
theorem FrameAbi.stackMono (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {n N : Nat} (hn : n ≤ N)
    (h : ∃ s, (sig.contract A pre post wa N leak).pre s) : ∃ s, (sig.contract A pre post wa n leak).pre s :=
  h.elim fun s hs => ⟨s, hA.preMono hk hn hs⟩

/-- What the postcondition of a framed function needs: that of the code the
frame record surrounds is still one when the bytes the frame touches change. -/
abbrev PostKept (k k' : Contract isa) : Prop :=
  ∀ (s u : State) (m : Mem), k'.pre s → k.post (inner s) u →
    (∀ x, ¬ Touched s x → m x = u.mem x) → k'.post s (framedEnd s u m)

/-- The postcondition of the code the frame record surrounds gives that of
the framed function, if what the cleanup's proof needs of it holds
(`Scrub.PostOut`: it reads the memory on return only within the regions, and
only the result's bits of `r3`). -/
theorem FrameAbi.kept_of_scrubPost (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {rb : Nat}
    (hpost : Scrub.PostOut (sig.contract A pre post wa stack leak) rb) :
    PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 56) leak) := by
  intro s u m hs hq hm
  obtain ⟨-, hd, hs'⟩ := hA.contractPre hk hs
  have hq' := hpost (inner s) u (framedEnd s u m) hs' hq
    (fun x ⟨r, hr, hx⟩ => hm x fun hX => hd r hr x hX hx) (by simp only [framedEnd])
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 8 := by rwa [List.length_map]
  simp only [Sig.contract] at hs hq' ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hq' ⊢
    simpa only [hA.args _ f hk' e, hA.mem, inner_mem] using hq'

/-! ## A framed function is verified -/

theorem framedEnd_gpr (s u : State) (m : Mem) : (framedEnd s u m).gpr = u.gpr := rfl

/-- What `framed c` does from a state that meets the contract with 56 more
bytes of stack, for code `c` verified without them whose frames use at most
`stack` bytes. -/
theorem framed_runs {c : Prog isa} (hA : FrameAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hk : (sig.words A.ptrBits).length ≤ 8) (hdep : c.ppc64leDepth ≤ stack) {s : State}
    (hs : (sig.contract A pre post wa (stack + 56) leak).pre s) :
    ∃ t u m, Exec isa c (inner s) t u ∧ abiPreserved (inner s) u ∧
      (sig.contract A pre post wa stack leak).post (inner s) u ∧
      Exec isa (Impl.Frame.PPC64LE.framed c) s
        ((addrs .pushLr s).map .addr ++ t ++ (addrs .popLr u).map .addr)
        (framedEnd s u (lose m (s.sp - 32) 32 u.unknowns)) ∧
      ∀ x, m x = if Saved s x then withRecord s x else u.mem x := by
  obtain ⟨h₁, h₂, h₃⟩ := hA.contractPre hk hs
  obtain ⟨t, u, he, ha, hq⟩ := h.1 _ h₃
  obtain ⟨m, e, hm⟩ := framed_run (by omega_using [h₁, hdep]) (fun r hr x hx => h₂ r hr x (saved_touched hx)) he
  exact ⟨t, u, m, he, ha, hq, e, hm⟩

/-- Code verified for a function, whose arguments are all in registers, whose
frames use at most `stack` bytes and whose postcondition does not read the
bytes the frame record touches, meets its contract in constant time in a frame
that holds its frame record, with 56 more bytes of stack. -/
theorem Verified.framed {c : Prog isa} (hA : FrameAbi A)
    (h : Verified target c (sig.contract A pre post wa stack leak)) (hk : (sig.words A.ptrBits).length ≤ 8)
    (hdep : c.ppc64leDepth ≤ stack)
    (hpost : PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 56) leak))
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 56) leak).pre s) :
    Verified target (Impl.Frame.PPC64LE.framed c) (sig.contract A pre post wa (stack + 56) leak) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, m, -, ha, hq, e, hm⟩ := framed_runs hA h hk hdep hs
    refine ⟨_, _, e, ⟨fun r hr => ?_, rfl, ha.2.2⟩, hpost s u _ hs hq (lose_off hm)⟩
    have h0 : r ≠ .r0 := by rintro rfl; exact absurd hr (by decide)
    rw [framedEnd_gpr, ha.1 r hr, inner_gpr]; simp only [h0, ite_false]
  · obtain ⟨u₁, v₁, m₁, f₁, a₁, -, x₁, -⟩ := framed_runs hA h hk hdep h₁
    obtain ⟨u₂, v₂, m₂, f₂, a₂, -, x₂, -⟩ := framed_runs hA h hk hdep h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      h.2.1 _ _ _ _ _ _ (hA.contractPre hk h₁).2.2 (hA.contractPre hk h₂).2.2 hp' f₁ f₂]
    simp only [addrs, hsp]

theorem Outside.inner {s₁ s₂ : State} (h : Outside 0 s₁ s₂) : Outside 0 (inner s₁) (inner s₂) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h
  refine ⟨h₁, h₂, fun r hr => ?_, h₄, h₅, h₆, h₇, by show _ - _ = _ - _; rw [h₈], h₉, h₁₀⟩
  simp only [inner_gpr]
  split
  · exact h₇
  · exact h₃ r hr

theorem Outside.framedEnd {n : Nat} {s₁ s₂ u₁ u₂ : State} {m₁ m₂ : Mem} (ho : Outside 0 s₁ s₂)
    (hu : Outside n u₁ u₂) (hm : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → m₁ x = m₂ x) :
    Outside n (framedEnd s₁ u₁ m₁) (framedEnd s₂ u₂ m₂) := by
  obtain ⟨-, -, h₃, h₄, h₅, h₆, h₇, -, h₉, -⟩ := hu
  exact ⟨ho.1, ho.2.1, h₃, h₄, h₅, h₆, h₇, ho.2.2.2.2.2.2.2.1, h₉, hm⟩

/-- `Verified.framed` of code with its cleanup, which also returns without
secret residue. -/
theorem framed_keptS {c : Prog isa} {rb : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hc : ∀ s₁ s₂, (sig.contract A pre post wa stack leak).pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 8) (hdep : c.ppc64leDepth ≤ stack)
    (hpost : PostKept (sig.contract A pre post wa stack leak) (sig.contract A pre post wa (stack + 56) leak))
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 56) leak).pre s) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framed c) (sig.contract A pre post wa (stack + 56) leak) rb := by
  obtain ⟨hv, hres, hret, -⟩ := h
  have hrun := fun s => framed_runs (s := s) hA hv hk hdep
  refine ⟨Verified.framed hA hv hk hdep hpost hsat,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu hd e₁ e₂ => ?_, ?_, Code.fpSafe_of_forall (fun _ => rfl) _⟩
  · obtain ⟨u₁, v₁, m₁, f₁, -, -, x₁, w₁⟩ := hrun s₁ h₁
    obtain ⟨u₂, v₂, m₂, f₂, -, -, x₂, w₂⟩ := hrun s₂ h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    obtain ⟨hroom, -, p₁⟩ := hA.contractPre hk h₁
    have p₂ := (hA.contractPre hk h₂).2.2
    have ht := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hisp : (inner s₁).sp.toNat = s₁.sp.toNat - 32 := toNat_sub_ofNat' (by omega_using [hroom])
    have hun : v₁.unknowns = v₂.unknowns :=
      (Exec.agreeS (R := (inner s₁).rd ++ (inner s₁).wr) (L := 0) (T := (inner s₁).sp) f₁ [] [] f₂
        (hc _ _ hp') (by show _ - _ = _ - _; rw [hsp]) ho.2.1 hu (fun r hr => .inl (List.mem_append_right _ hr))
        (by rw [hisp]; show 0 + _ ≤ _; omega_using [hroom, hdep]) (Nat.le_refl _)
        (fun x hx _ => ho.2.2.2.2.2.2.2.2.2 x hx) (by rw [ht])).2.1
    have hr := hres _ _ _ _ _ _ p₁ p₂ hp' ho.inner hu hd f₁ f₂
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    have hrd : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ∀ r ∈ v₁.rd ++ v₁.wr, ¬ r.Contains x 1 := by
      intro x hx r hr'
      rw [(Exec.rdwr f₁).1, (Exec.rdwr f₁).2.1] at hr'; exact hx r hr'
    refine ho.framedEnd hr fun x hx => ?_
    have hm : m₁ x = m₂ x := by
      have hS : Saved s₂ x = Saved s₁ x := by unfold Saved lrSlot chain; rw [hsp]
      rw [w₁, w₂]
      by_cases hx' : Saved s₁ x
      · rw [ite_eq_left hx', ite_eq_left (by rw [hS]; exact hx')]
        simp only [withRecord, Mem.write]
        rw [ho.2.2.2.2.2.2.1, hsp, ho.2.2.2.2.2.2.2.2.2 x hx]
      · rw [ite_eq_right hx', ite_eq_right (by rw [hS]; exact hx')]
        exact hr.2.2.2.2.2.2.2.2.2 x (hrd x hx)
    simp only [lose, hm, hun, hsp]
  · intro ty f h₁ h₂ s t s' hs e
    obtain ⟨u, v, m, x, -, -, x', -⟩ := hrun s hs
    rw [(Exec.det e x').2]
    have := hret ty f h₁ h₂ _ _ _ (hA.contractPre hk hs).2.2 x
    exact this

/-! ### Code with the cleanup `scrubAll` -/

theorem depth_wipe : ∀ cs : List Nat, (∀ b ∈ cs.tail, 64 ≤ b) →
    (Impl.Scrub.PPC64LE.wipe cs : Prog isa).ppc64leDepth ≤ cs.sum
  | [], _ => Nat.le_refl _
  | [c], _ => by
    simp only [Impl.Scrub.PPC64LE.wipe, Impl.Scrub.PPC64LE.wipeFrame, Code.ppc64leDepth, frameBytes,
      List.sum_cons, List.sum_nil]
    omega_using []
  | c :: c' :: cs, h => by
    have ih := depth_wipe (c' :: cs) fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hc' := h c' (List.mem_cons_self ..)
    simp only [Impl.Scrub.PPC64LE.wipe, Impl.Scrub.PPC64LE.wipeFrame, Code.ppc64leDepth, frameBytes,
      List.sum_cons] at ih ⊢
    omega_using [ih, hc']

/-- The cleanup's frames use the stack it wipes. -/
theorem depth_scrubAll {rb d : Nat} {cl : Impl.Scrub.PPC64LE.Clear} {c : Prog isa} (h16 : d % 16 = 0) :
    (Impl.Scrub.PPC64LE.scrubAll rb d cl c).ppc64leDepth ≤ max c.ppc64leDepth d := by
  obtain ⟨hs, -, ht⟩ := chunksAux_spec (d / 3968 + 1) d (by omega_using []) h16
  have := depth_wipe (Impl.Scrub.PPC64LE.chunks d) ht
  rw [show (Impl.Scrub.PPC64LE.chunks d).sum = d from hs] at this
  simp only [Impl.Scrub.PPC64LE.scrubAll, Impl.Scrub.PPC64LE.scrubTail, Code.ppc64leDepth]
  omega_using [this]

/-- Code that takes no tables of functions calls nothing indirectly. -/
theorem syms_of_tablesCall_nil {c : Prog isa} (hc : tablesCall c [] = true) (s₁ s₂ : State) :
    ∀ n ∈ inames c, s₁.syms n = s₂.syms n := by
  intro n hn
  have := List.all_eq_true.mp hc n hn
  simp only [tableFns, List.flatMap_nil, List.not_mem_nil, decide_false, Bool.false_eq_true] at this

end

end VG.PPC64LE
