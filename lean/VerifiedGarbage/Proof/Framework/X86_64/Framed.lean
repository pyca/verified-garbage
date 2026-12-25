module

public import VerifiedGarbage.Proof.Framework.X86_64.FramedRun
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# A function with a frame record (x86-64)

`framed_scrubbed`: code verified for a function, with `stack` bytes of
stack, is verified as `framed` runs it, with 16 more, if the function's
arguments are all in registers, its postcondition reads the memory on return
only within its buffers, and its frames and calls stay within its stack
(`Code.x86_64Depth`), which `rsp` is moved only by (`SpSafe`).

The code's run is its run from the state it is verified in, the caller's with
`rsp` 16 bytes lower and `rbp` pointing to the record (`Framed.inner`): that
state's memory does not have the record, but the code cannot tell, since the
record is in no region the code may access, and above its stack
(`Exec.over`). So neither the precondition, nor what the function leaks, nor
its public data need to be shown not to depend on the record's bytes.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Frame.X86_64 VG.X86_64.Scrub VG.X86_64.Framed

/-- A calling convention of which a frame record changes nothing but the
stack: what `framed` needs of it. -/
structure FrameAbi (A : Abi isa) : Prop extends ScrubAbi A where
  wfIn : ∀ ws n s, ws.length ≤ 6 → A.wf ws (n + 16) s → A.wf ws n (inner s)
  pubIn : ∀ s₁ s₂, A.pub s₁ s₂ → A.pub (inner s₁) (inner s₂)
  rdIn : ∀ s, A.rd (inner s) = A.rd s
  mono : ∀ ws n N s, ws.length ≤ 6 → n ≤ N → A.wf ws N s → A.wf ws n s

theorem abi_args_inner {ws : List Nat} (hk : ws.length ≤ 6) {f : State → List (BitVec 64)}
    (h : abi.args ws = some f) (s : State) : f (inner s) = f s := by
  simp only [abi, show ws.length ≤ argRegs.length from hk, ite_true, Option.some.injEq] at h
  subst h
  dsimp only
  refine List.map_congr_left fun q hq => ?_
  have h₁ : q ≠ .rsp := by rintro rfl; exact absurd (List.mem_of_mem_take hq) (by decide)
  have h₂ : q ≠ .rbp := by rintro rfl; exact absurd (List.mem_of_mem_take hq) (by decide)
  simp only [inner_gpr, h₁, h₂, ite_false]

theorem abi_argArea_nil {ws : List Nat} (hk : ws.length ≤ 6) (s : State) : abi.argArea ws s = [] := by
  have : ws.length - argRegs.length = 0 := Nat.sub_eq_zero_of_le hk
  simp only [abi, this, ite_true]

theorem abi_wf_inner {ws : List Nat} {n : Nat} {s : State} (hk : ws.length ≤ 6) (h : abi.wf ws (n + 16) s) :
    abi.wf ws n (inner s) := by
  simp only [abi, show ws.length ≤ argRegs.length from hk, ite_true] at h ⊢
  have h' : n + 16 ≤ (s.gpr .rsp).toNat := h
  cases n with
  | zero => trivial
  | succ n =>
    change n + 1 ≤ ((inner s).gpr .rsp).toNat
    rw [inner_gpr]; simp only [ite_true]; bv_omega

/-- The memory the code in the frame must leave alone is within what the
caller's must. -/
theorem reserved_inner {n : Nat} {s : State} {r : Region}
    (h : ∀ q ∈ abi.reserved (n + 16) s, q.Disjoint r) : ∀ q ∈ abi.reserved n (inner s), q.Disjoint r := by
  have hb : (below (s.gpr .rsp) (n + 16)).Disjoint r :=
    h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hi : (inner s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 16 := by rw [inner_gpr]; simp; bv_omega
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · refine hb.sub_left ?_
    rw [hi]; exact Offset.sub_below _ (by omega) (by omega)
  · cases n with
    | zero => cases hq
    | succ n =>
      rw [List.mem_singleton.mp hq]
      refine hb.sub_left ?_
      show Region.Sub ⟨(inner s).gpr .rsp - BitVec.ofNat 64 (n + 1), n + 1⟩ _
      rw [hi, BitVec.sub_sub, BitVec.ofNat_add_ofNat]
      exact Offset.sub_below _ (by omega) (by omega)

/-- The memory a function with less stack must leave alone is within what
one with more must. -/
theorem reserved_mono {n N : Nat} {s : State} {r : Region} (hn : n ≤ N) (hN : N = 0 ∨ N ≤ (s.gpr .rsp).toNat)
    (h : ∀ q ∈ abi.reserved N s, q.Disjoint r) : ∀ q ∈ abi.reserved n s, q.Disjoint r := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h _ (List.mem_cons_self ..)
  · cases n with
    | zero => cases hq
    | succ n =>
      rw [List.mem_singleton.mp hq]
      cases N with
      | zero => omega
      | succ N =>
        have hlt := (s.gpr .rsp).isLt
        exact (h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).sub_left
          (Offset.sub_below _ (by omega) (by omega))

theorem abi_wf_mono {ws : List Nat} {n N : Nat} {s : State} (hk : ws.length ≤ 6) (hn : n ≤ N)
    (h : abi.wf ws N s) : abi.wf ws n s := by
  simp only [abi, show ws.length ≤ argRegs.length from hk, ite_true] at h ⊢
  cases n with
  | zero => trivial
  | succ n =>
    cases N with
    | zero => omega
    | succ N => exact Nat.le_trans hn h

theorem FrameAbi.plain : FrameAbi abi :=
  { ScrubAbi.plain with
    wfIn := fun _ _ _ hk h => abi_wf_inner hk h
    pubIn := fun _ _ h => ⟨by show _ = _; rw [inner_gpr, inner_gpr]; simp only [ite_true, h.1],
      by rw [inner_mxcsr, inner_mxcsr]; exact h.2⟩
    rdIn := fun _ => rfl
    mono := fun _ _ _ _ hk hn h => abi_wf_mono hk hn h }

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

theorem FrameAbi.argsIn (hA : FrameAbi A) {ws : List Nat} (hk : ws.length ≤ 6) {f : State → List (BitVec 64)}
    (h : A.args ws = some f) (s : State) : f (inner s) = f s :=
  abi_args_inner hk (by rw [← hA.args ws]; exact h) s

theorem FrameAbi.memIn (hA : FrameAbi A) (s : State) : A.mem (inner s) = A.mem s := by
  rw [hA.mem, hA.mem, inner_mem]

theorem FrameAbi.consts (cs : List (String × List (BitVec 64))) : FrameAbi (abi.withConsts cs) := by
  cases cs with
  | nil => exact FrameAbi.plain
  | cons c cs =>
    exact { ScrubAbi.consts (c :: cs) with
      wfIn := fun ws n s hk h => by
        obtain ⟨hw, hdrop, hheld, hdis, hal⟩ := h
        have hroom : n + 16 ≤ (s.gpr .rsp).toNat := by
          have := abi_wf_stack hw
          rcases this with h | h
          · omega
          · exact h
        refine ⟨abi_wf_inner hk hw, ?_, ?_, fun t ht => ?_, ?_⟩
        · show (s.rd).drop _ = Abi.constRegions ((inner s).syms) _
          rw [inner_syms]; exact hdrop
        · show Abi.constsHeld (inner s).mem ((inner s).syms) _
          rw [inner_syms, inner_mem]; exact hheld
        · change t ∈ Abi.constRegions ((inner s).syms) _ at ht
          rw [inner_syms] at ht
          obtain ⟨h₁, h₂, h₃⟩ := hdis t ht
          exact ⟨h₁, h₂, fun q hq => (reserved_inner (fun y hy => (h₃ y hy).symm) q hq).symm⟩
        · show ∀ t ∈ Abi.constRegions ((inner s).syms) _, _
          rw [inner_syms]; exact hal
      pubIn := fun s₁ s₂ h => ⟨FrameAbi.plain.pubIn _ _ h.1, fun c hc => by
        show (inner s₁).syms _ = (inner s₂).syms _
        rw [inner_syms, inner_syms]; exact h.2 c hc⟩
      rdIn := fun _ => rfl
      mono := fun ws n N s hk hn h => by
        obtain ⟨hw, hdrop, hheld, hdis, hal⟩ := h
        refine ⟨abi_wf_mono hk hn hw, hdrop, hheld, fun t ht => ?_, hal⟩
        obtain ⟨h₁, h₂, h₃⟩ := hdis t ht
        exact ⟨h₁, h₂, fun q hq =>
          (reserved_mono hn (abi_wf_stack hw) (fun y hy => (h₃ y hy).symm) q hq).symm⟩ }

theorem FrameAbi.tables {A : Abi isa} (hA : FrameAbi A) (sig : Sig) (hk : (sig.words 64).length ≤ 6)
    (ts : List (String × List FnTable)) : FrameAbi (A.withTables sig ts) := by
  cases ts with
  | nil => exact hA
  | cons t ts =>
    have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by
      rw [List.length_map, hA.ptrBits]; exact hk
    have hw : ∀ (s : State) (T : FnTable), T.words isa (inner s) = T.words isa s := fun s T => by
      simp only [FnTable.words, inner_syms]
    exact { ScrubAbi.tables hA.toScrubAbi sig (t :: ts) with
      wfIn := fun ws n s hkw h => by
        obtain ⟨h₁, h₂, h₃⟩ := h
        refine ⟨hA.wfIn _ _ _ hkw h₁, ?_, ?_⟩
        · cases e : A.args ws with
          | none => rw [e] at h₂; exact h₂
          | some f =>
            simp only [e] at h₂ ⊢
            simpa only [hA.argsIn hkw e, hA.memIn, hw] using h₂
        · show List.Pairwise (fun f g => f ≠ g → (inner s).syms f ≠ (inner s).syms g) _
          rw [inner_syms]; exact h₃
      pubIn := fun s₁ s₂ hp => by
        obtain ⟨h₁, h₂, h₃⟩ := hp
        refine ⟨hA.pubIn _ _ h₁, fun f hf => ?_, ?_⟩
        · show (inner s₁).syms f = (inner s₂).syms f
          rw [inner_syms, inner_syms]; exact h₂ f hf
        · cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
          | none => rw [e] at h₃; exact h₃
          | some f =>
            simp only [e] at h₃ ⊢
            simpa only [hA.argsIn hk' e, hA.memIn, hw] using h₃
      rdIn := hA.rdIn
      mono := fun ws n N s hkw hn h => ⟨hA.mono ws n N s hkw hn h.1, h.2⟩ }

/-- The calling convention of every x86-64 artifact whose arguments are all in
registers. -/
theorem FrameAbi.of (cs : List (String × List (BitVec 64))) (sig : Sig) (hk : (sig.words 64).length ≤ 6)
    (ts : List (String × List FnTable)) : FrameAbi ((abi.withConsts cs).withTables sig ts) :=
  (FrameAbi.consts cs).tables sig hk ts

/-- What the precondition with 16 more bytes of stack gives: room for the
record, apart from every region, and the precondition of the code it
surrounds. -/
theorem FrameAbi.contractPre (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 6) {s : State}
    (hs : (sig.contract A pre post wa (stack + 16) leak).pre s) :
    stack + 16 ≤ (s.gpr .rsp).toNat ∧ Clear (recRegion s) s ∧
      (sig.contract A pre post wa stack leak).pre (inner s) := by
  obtain ⟨hst, hcl⟩ := contract_pre_scrub hA.toScrubAbi hs
  have hroom : stack + 16 ≤ (s.gpr .rsp).toNat := by
    rcases hst with h | h
    · omega
    · exact h
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by rwa [List.length_map]
  refine ⟨hroom, fun r hr => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hcl r hr
    have h₂ := h₂ (by omega)
    intro a ha hR
    simp only [recRegion, Region.Contains] at hR
    by_cases hlo : (a - (s.gpr .rsp - 8 - 8)).toNat < 16
    · exact h₂ a (by simp only [Region.Contains]; bv_omega) ha
    · exact h₁ a (by simp only [Region.Contains]; bv_omega) ha
  · simp only [Sig.contract] at hs ⊢
    cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
    | none => rw [e] at hs; exact hs.elim
    | some f =>
      simp only [e, hA.argArea, abi_argArea_nil hk', List.map_nil, List.append_nil] at hs ⊢
      obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
      simp only [hA.argsIn hk' e, hA.memIn, hA.rdIn, hA.wr, inner_wr]
      rw [hA.wr] at hwr
      rw [hA.reserved] at hres ⊢
      exact ⟨hA.wfIn _ _ _ hk' hwf, hrd, hwr, hpw,
        fun q hq a ha => reserved_inner (fun y hy => hres y hy a ha) q hq, hnw, hpr⟩

/-- The public data with 16 more bytes of stack are public for the code the
record surrounds. -/
theorem FrameAbi.contractPub (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 6) {s₁ s₂ : State}
    (hp : (sig.contract A pre post wa (stack + 16) leak).pub s₁ s₂) :
    s₁.gpr .rsp = s₂.gpr .rsp ∧ (sig.contract A pre post wa stack leak).pub (inner s₁) (inner s₂) := by
  refine ⟨contract_pub_rsp hA.toScrubAbi hp, ?_⟩
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by rwa [List.length_map]
  simp only [Sig.contract] at hp ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hp; exact hp.elim
  | some f =>
    simp only [e] at hp ⊢
    simp only [hA.argsIn hk' e, hA.memIn]
    obtain ⟨h₁, h₂⟩ := hp
    cases leak with
    | none => exact ⟨hA.pubIn _ _ h₁, h₂⟩
    | some g => exact ⟨⟨hA.pubIn _ _ h₁.1, h₁.2⟩, h₂⟩

/-- The postcondition does not depend on the stack, nor on what the record
changes of the entry state. -/
theorem FrameAbi.contractPost (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 6) {s u : State} {n N : Nat} :
    (sig.contract A pre post wa n leak).post (inner s) u ↔ (sig.contract A pre post wa N leak).post s u := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by rwa [List.length_map]
  simp only [Sig.contract]
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => exact Iff.rfl
  | some f => simp only [hA.argsIn hk' e, hA.memIn]

/-- A state that meets the contract with some stack meets it with less. -/
theorem FrameAbi.preMono (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 6) {n N : Nat} (hn : n ≤ N)
    {s : State} (hs : (sig.contract A pre post wa N leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  have hk' : ((sig.words A.ptrBits).map (·.bits A.ptrBits)).length ≤ 6 := by rwa [List.length_map]
  have hst := (contract_pre_scrub hA.toScrubAbi hs).1
  simp only [Sig.contract] at hs ⊢
  cases e : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
    rw [hA.reserved] at hres ⊢
    exact ⟨hA.mono _ _ _ _ hk' hn hwf, hrd, hwr, hpw,
      fun q hq a ha => reserved_mono hn hst (fun y hy => hres y hy a ha) q hq, hnw, hpr⟩

end

/-- What `framed c` preserves of the caller's, from what `c` does of the
state it runs from. -/
theorem framed_abi (s u : State) (ha : abiPreserved (inner s) u) : abiPreserved s (framedEnd s u) := by
  have hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8 := by rw [ha.1 .rsp (by decide), inner_gpr]; simp
  refine ⟨fun r hr => ?_, framedEnd_ret s u hsp, by rw [framedEnd_mxcsr, ha.2.2, inner_mxcsr]⟩
  rw [framedEnd_gpr s u hsp]
  by_cases h₁ : r = .rsp
  · subst h₁; simp
  by_cases h₂ : r = .rbp
  · subst h₂; simp
  by_cases h₃ : r = .rbx
  · subst h₃; simp
  simp only [h₁, h₂, h₃, ite_false]
  rw [ha.1 r hr, inner_gpr]; simp [h₁, h₂]

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- What `framed c` does from a state that meets the contract with the
record's 16 bytes, for code `c` verified without them. -/
theorem framed_runs {c : Prog isa} (hA : FrameAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hk : (sig.words A.ptrBits).length ≤ 6) (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack)
    (h64 : stack + 24 ≤ 2 ^ 64) {s : State} (hs : (sig.contract A pre post wa (stack + 16) leak).pre s) :
    ∃ t u, Exec isa c (inner s) t u ∧ abiPreserved (inner s) u ∧
      (sig.contract A pre post wa stack leak).post (inner s) u ∧ u.gpr .rsp = s.gpr .rsp - 8 - 8 ∧
      Exec isa (framed c) s (framedTrace (s.gpr .rsp) t) (framedEnd s u) := by
  obtain ⟨hroom, hC, h₃⟩ := hA.contractPre hk hs
  obtain ⟨t, u, he, ha, hq⟩ := h.1 _ h₃
  have hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8 := by
    rw [(show abiPreserved (inner s) u from ha).1 .rsp (by decide), inner_gpr]; simp
  have hlt := (s.gpr .rsp).isLt
  refine ⟨t, u, he, ha, hq, hsp, framed_run (by omega) hc (by omega) hC ?_ he hsp⟩
  have hR : recRegion s =
      ⟨(s.gpr .rsp - 8 - 8 - BitVec.ofNat 64 c.x86_64Depth) + BitVec.ofNat 64 c.x86_64Depth, 24⟩ := by
    rw [BitVec.sub_add_cancel]; rfl
  rw [hR]; exact Offset.base_disjoint _ (Nat.le_refl _) (by omega)

/-- Code verified for a function whose arguments are all in registers and
whose postcondition reads the memory on return only within its buffers meets
its contract in constant time in a frame that holds its record, with 16 more
bytes of stack. -/
theorem Verified.framed {c : Prog isa} (hA : FrameAbi A)
    (h : Verified target c (sig.contract A pre post wa stack leak)) (hk : (sig.words A.ptrBits).length ≤ 6)
    (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack) {rb : Nat}
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    Verified target (framed c) (sig.contract A pre post wa (stack + 16) leak) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, -, ha, hq, hsp, e⟩ := framed_runs hA h hk hc hd h64 hs
    obtain ⟨-, hC, hs'⟩ := hA.contractPre hk hs
    refine ⟨_, _, e, framed_abi s u ha, (hA.contractPost hk).mp (hpost _ _ _ hs' hq
      (fun x ⟨r, hr, hx⟩ => framedEnd_mem_out s u hsp (hC r hr x hx)) ?_)⟩
    rw [framedEnd_gpr s u hsp]; simp
  · obtain ⟨u₁, v₁, f₁, -, -, -, x₁⟩ := framed_runs hA h hk hc hd h64 h₁
    obtain ⟨u₂, v₂, f₂, -, -, -, x₂⟩ := framed_runs hA h hk hc hd h64 h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      h.2.1 _ _ _ _ _ _ (hA.contractPre hk h₁).2.2 (hA.contractPre hk h₂).2.2 hp' f₁ f₂, hsp]


/-- `Verified.framed` of code with its cleanup, which also returns without
secret residue, and keeps a frame record that a profiler can follow. -/
theorem framed_scrubbedS {c : Prog isa} {rb : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hcs : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hk : (sig.words A.ptrBits).length ≤ 6) (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack)
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (framed c) (sig.contract A pre post wa (stack + 16) leak) rb := by
  obtain ⟨hv, hres, -, hfp⟩ := h
  have hV := Verified.framed hA hv hk hc hd hpost hsat h64
  refine ⟨hV, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, fun ty _ h => (by cases ty <;> cases h),
    fpSafe_of_verified hV ?_⟩
  · obtain ⟨u₁, v₁, f₁, -, -, hsp₁, x₁⟩ := framed_runs hA hv hk hc hd h64 h₁
    obtain ⟨u₂, v₂, f₂, -, -, hsp₂, x₂⟩ := framed_runs hA hv hk hc hd h64 h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    have p₁ := (hA.contractPre hk h₁).2.2
    have p₂ := (hA.contractPre hk h₂).2.2
    have hu' : (inner s₁).unknowns = (inner s₂).unknowns := by rw [inner_unknowns, inner_unknowns, hu]
    obtain rfl := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hun := (Exec.unknowns_agree f₁ [] [] f₂ hc
      (fun n hn => by rw [inner_syms, inner_syms]; exact hcs s₁ s₂ (contract_pub hp) n hn)
      (by rw [inner_gpr, inner_gpr, hsp]) hu' rfl).2
    obtain ⟨⟨-, -, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅, r₁₆⟩, hfd⟩ :=
      hres _ _ _ _ _ _ p₁ p₂ hp' (Outside.inner ho) hu' f₁ f₂
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    have hg := ho.2.2.1
    refine ⟨⟨by rw [framedEnd_rd, framedEnd_rd]; exact ho.1, by rw [framedEnd_wr, framedEnd_wr]; exact ho.2.1,
      fun r hr => ?_, ?_, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃,
      by rw [framedEnd_mxcsr, framedEnd_mxcsr]; exact r₁₄, r₁₅, fun x hx => ?_⟩, hfd⟩
    · rw [framedEnd_gpr _ _ hsp₁, framedEnd_gpr _ _ hsp₂]
      by_cases h₁ : r = .rsp
      · subst h₁; simp only [ite_true]; exact hg _ (by decide)
      by_cases h₂ : r = .rbp
      · subst h₂; simp only [ite_true, reduceCtorEq, ite_false]; exact hg _ (by decide)
      by_cases h₃ : r = .rbx
      · subst h₃; simp only [ite_true, reduceCtorEq, ite_false]; exact hg _ (by decide)
      simp only [h₁, h₂, h₃, ite_false]; exact r₃ r hr
    · rw [framedEnd_gpr _ _ hsp₁, framedEnd_gpr _ _ hsp₂]; simpa using r₄
    · rw [framedEnd_rd, framedEnd_wr] at hx
      have hR : recRegion s₂ = recRegion s₁ := by simp only [recRegion, hsp]
      by_cases hin : (recRegion s₁).Contains x 1
      · refine framedEnd_mem_eq hsp₁ hsp₂ hsp hun ?_
        simp only [overlay, hR, hin, ite_true]
        rw [recState_mem, recState_mem, hg .rsp (by decide), hg .rbp (by decide), hg .rbx (by decide)]
        simp only [Mem.writeW, Mem.write, ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx]
      · rw [framedEnd_mem_out _ _ hsp₁ hin, framedEnd_mem_out _ _ hsp₂ (by rwa [hR])]
        refine r₁₆ x fun r hr => hx r ?_
        rw [(Exec.rdwr f₁).1, (Exec.rdwr f₁).2] at hr; exact hr
  · simp only [framed, Code.fpSafe]
    exact ⟨trivial, trivial, fun h => absurd h (by decide), ⟨by simp only [ite_true],
      fun _ h => absurd h List.not_mem_nil⟩, trivial, trivial, fun _ => ⟨keepsFp_of rfl, keepsFp_of rfl⟩, hfp.sets⟩

/-- `framed_scrubbedS` for code that calls nothing indirectly. -/
theorem framed_scrubbed {c : Prog isa} {rb : Nat} (hA : FrameAbi A)
    (h : VerifiedScrubbed target c (sig.contract A pre post wa stack leak) rb)
    (hi : UpperLock.inames c = []) (hk : (sig.words A.ptrBits).length ≤ 6) (hc : SpSafe c)
    (hd : c.x86_64Depth ≤ stack) (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (framed c) (sig.contract A pre post wa (stack + 16) leak) rb :=
  framed_scrubbedS hA h (fun _ _ _ n hn => by rw [hi] at hn; cases hn) hk hc hd hpost hsat h64

end

end VG.X86_64
