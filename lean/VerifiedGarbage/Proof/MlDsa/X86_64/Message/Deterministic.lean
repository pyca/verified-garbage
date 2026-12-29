module

-- separate module: the wrapper's proof for any code verified against the hedged contract, which the scrub theorems instantiate

public import VerifiedGarbage.Impl.MlDsa.X86_64.Deterministic
public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardCall
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratchConsts
public import VerifiedGarbage.Proof.MlDsa.Deterministic
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
import VerifiedGarbage.Proof.Framework.WithFns

/-!
# ML-DSA on x86-64, deterministic message signing: the call of the hedged code

`wrap name body` (`Impl/MlDsa/X86_64/Deterministic.lean`) runs `body` with
the arguments of the hedged signature (`hedSig`): its own (`detSig`), with
the address of the table of 32 zero bytes (`Det.zeroRnd`) inserted as `rnd`.
The wrapper's contract is under `abi.withConsts [zeroRnd]`, whose readable
regions end with the table: `det_pre` states its precondition by register.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Det

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Deterministic
open VG.Proof.MlDsa.Det (KeyArr)

/-! ## The signatures -/

/-- The hedged functions' signature, with the private key `k`, the
signature of `L` and the working space of `W` words. -/
def hedSig (k : KeyArr) (L W : Nat) : Sig where
  params := [("sk", .array false k.elem k.n), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("rnd", .array false .u8 32),
    ("sig", .array true .u8 L), ("scratch", .array true .u64 W)]
  ret := some .u32

/-- The deterministic functions' signature: `hedSig` without `rnd`. -/
def detSig (k : KeyArr) (L W : Nat) : Sig where
  params := [("sk", .array false k.elem k.n), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("sig", .array true .u8 L),
    ("scratch", .array true .u64 W)]
  ret := some .u32

/-- The arguments `vs` of `detSig` with `z` inserted as `rnd`. -/
def ins (vs : List (BitVec 64)) (z : BitVec 64) : List (BitVec 64) := vs.take 5 ++ z :: vs.drop 5

theorem hed_words (k : KeyArr) (L W : Nat) : ((hedSig k L W).words abi.ptrBits).length = 8 := rfl
theorem det_words (k : KeyArr) (L W : Nat) : ((detSig k L W).words abi.ptrBits).length = 7 := rfl

theorem det_hk (k : KeyArr) (L W : Nat) : 6 ≤ ((detSig k L W).words abi.ptrBits).length := by
  rw [det_words]; decide

theorem hed_hk (k : KeyArr) (L W : Nat) : 6 ≤ ((hedSig k L W).words abi.ptrBits).length := by
  rw [hed_words]; decide

/-! ## The frame's setup -/

/-- The memory after `setup` from `u`. -/
def setupMem (u : State) : Mem :=
  let F := u.gpr .rsp
  (u.mem.writeW (F + BitVec.ofNat 64 8) (u.mem.readW (F + BitVec.ofNat 64 32) 64)).writeW F (u.gpr .r9)

/-- The addresses `setup` accesses, from `rsp = F`. -/
def setupTrace (F : Addr) : List Leak :=
  [.addr (F + BitVec.ofNat 64 32), .addr (F + BitVec.ofNat 64 8), .addr F]

/-- What `setup` does, where its accesses are permitted. -/
theorem setup_exists (u : State)
    (hr : InRegions (u.rd ++ u.wr) (u.gpr .rsp + BitVec.ofNat 64 32) 8)
    (hw : ∀ d ∈ [8, 0], InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 d) 8) :
    ∃ S, execBlock isa setup u = some (S, setupTrace (u.gpr .rsp)) ∧
      S.gpr .r9 = u.syms "VG_MLDSA_ZERO_RND" ∧ (∀ q, q ≠ .r9 → q ≠ .rax → S.gpr q = u.gpr q) ∧
      S.rd = u.rd ∧ S.wr = u.wr ∧ S.mxcsr = u.mxcsr ∧ S.unknowns = u.unknowns ∧ S.syms = u.syms ∧
      S.mem = setupMem u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BitVec.add_zero] at hw
  obtain ⟨h8, h0⟩ := hw
  simp only [setup, stk, execBlock, isa, reduceExec, readSrc, State.load64, State.store64, State.ea,
    ofInt_natCast, hr, ite_true, Option.map_some, reduceAddrs, srcAddrs]
  simp [State.setReg, h8, h0, setupTrace, setupMem]
  intro q h1 h2
  simp [h1, h2]

/-- The state after `setup` from `u`. -/
def setupState (u : State) : State := ((execBlock isa setup u).map Prod.fst).getD u

theorem setup_run {u : State}
    (hr : InRegions (u.rd ++ u.wr) (u.gpr .rsp + BitVec.ofNat 64 32) 8)
    (hw : ∀ d ∈ [8, 0], InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 d) 8) :
    execBlock isa setup u = some (setupState u, setupTrace (u.gpr .rsp)) ∧
      (setupState u).gpr .r9 = u.syms "VG_MLDSA_ZERO_RND" ∧
      (∀ q, q ≠ .r9 → q ≠ .rax → (setupState u).gpr q = u.gpr q) ∧
      (setupState u).rd = u.rd ∧ (setupState u).wr = u.wr ∧ (setupState u).mxcsr = u.mxcsr ∧
      (setupState u).unknowns = u.unknowns ∧ (setupState u).syms = u.syms ∧
      (setupState u).mem = setupMem u := by
  obtain ⟨S, h, hS⟩ := setup_exists u hr hw
  have e : setupState u = S := by rw [setupState, h]; rfl
  rw [e]
  exact ⟨h, hS⟩

/-- `scratch` and `sig` where `setup` put them. -/
theorem setupMem_args (u : State) :
    (setupMem u).readW (u.gpr .rsp) 64 = u.gpr .r9 ∧
      (setupMem u).readW (u.gpr .rsp + BitVec.ofNat 64 8) 64 = u.mem.readW (u.gpr .rsp + BitVec.ofNat 64 32) 64 := by
  have s0 : Mem.Sep (u.gpr .rsp) 8 (u.gpr .rsp + BitVec.ofNat 64 8) 8 := Offset.sep_base _ (by decide) (by decide)
  simp only [setupMem]
  refine ⟨by rw [Mem.readW_writeW_self64], ?_⟩
  rw [Mem.readW_writeW_sep (fun x h₁ h₂ => s0 x h₂ h₁) (by decide), Mem.readW_writeW_self64]

/-- `setup` writes only the frame's 16 bytes from `rsp`. -/
theorem setupMem_frame (u : State) : Frame [⟨u.gpr .rsp, 16⟩] u.mem (setupMem u) := by
  simp only [setupMem]
  have c8 : (⟨u.gpr .rsp, 16⟩ : Region).Contains (u.gpr .rsp + BitVec.ofNat 64 8) (64 / 8) :=
    Offset.contains_base _ (by decide) (by decide)
  have c0 : (⟨u.gpr .rsp, 16⟩ : Region).Contains (u.gpr .rsp) (64 / 8) := by
    simpa using (Offset.contains_base (u.gpr .rsp) (d := 0) (n := 8) (k := 16) (by decide) (by decide))
  exact Frame.writeW (Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ c8) (List.mem_singleton_self _) _ c0

/-! ## The arguments and regions -/

theorem det_allArgs (k : KeyArr) (L W : Nat) (s : State) :
    allArgs (detSig k L W) s =
      [s.gpr .rdi, s.gpr .rsi, s.gpr .rdx, s.gpr .rcx, s.gpr .r8, s.gpr .r9, stackArg s 0] := rfl

theorem hed_allArgs (k : KeyArr) (L W : Nat) (s : State) :
    allArgs (hedSig k L W) s =
      [s.gpr .rdi, s.gpr .rsi, s.gpr .rdx, s.gpr .rcx, s.gpr .r8, s.gpr .r9, stackArg s 0, stackArg s 1] := rfl

theorem det_allRegions (k : KeyArr) (L W : Nat) (s : State) :
    allRegions (detSig k L W) s =
      [(⟨s.gpr .rdi, k.n * k.elem.size⟩, false), (⟨s.gpr .rsi, (s.gpr .rdx).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .rcx, (s.gpr .r8).toNat * Elem.size .u8⟩, false), (⟨s.gpr .r9, L * Elem.size .u8⟩, true),
        (⟨stackArg s 0, W * Elem.size .u64⟩, true), (⟨stackArgAddr s 0, 8 * 1⟩, false)] := rfl

theorem hed_allRegions (k : KeyArr) (L W : Nat) (s : State) :
    allRegions (hedSig k L W) s =
      [(⟨s.gpr .rdi, k.n * k.elem.size⟩, false), (⟨s.gpr .rsi, (s.gpr .rdx).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .rcx, (s.gpr .r8).toNat * Elem.size .u8⟩, false), (⟨s.gpr .r9, 32 * Elem.size .u8⟩, false),
        (⟨stackArg s 0, L * Elem.size .u8⟩, true), (⟨stackArg s 1, W * Elem.size .u64⟩, true),
        (⟨stackArgAddr s 0, 8 * 2⟩, false)] := rfl

theorem det_bufRegions (k : KeyArr) (L W : Nat) (s : State) :
    bufRegions (detSig k L W) s =
      [(⟨s.gpr .rdi, k.n * k.elem.size⟩, false), (⟨s.gpr .rsi, (s.gpr .rdx).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .rcx, (s.gpr .r8).toNat * Elem.size .u8⟩, false), (⟨s.gpr .r9, L * Elem.size .u8⟩, true),
        (⟨stackArg s 0, W * Elem.size .u64⟩, true)] := rfl

/-! ## The callee's entry -/

/-- The table of 32 zero bytes. -/
abbrev K0 : List (String × List (BitVec 64)) := [Proof.MlDsa.Det.zeroRnd]

/-- The deterministic contract, under the calling convention with the table. -/
abbrev detC (k : KeyArr) (L W : Nat) (pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop))
    (post : (detSig k L W).Post abi.ptrBits) (st : Nat)
    (leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))) : Contract isa :=
  (detSig k L W).contract (abi.withConsts K0) pre post true st leak

/-- The address of the zero bytes, `rnd`. -/
abbrev zA (s : State) : Addr := s.syms "VG_MLDSA_ZERO_RND"

theorem allRegions_strip (sig : Sig) (s : State) : allRegions sig (stripConsts K0 s) = allRegions sig s := rfl
theorem allArgs_strip (sig : Sig) (s : State) : allArgs sig (stripConsts K0 s) = allArgs sig s := rfl
theorem bufRegions_strip (sig : Sig) (s : State) : bufRegions sig (stripConsts K0 s) = bufRegions sig s := rfl

/-- `a - 24 + d` is `a - (24 - d)`, for `d ≤ 24`. -/
theorem fr_sub (a : Addr) {d : Nat} (h : d ≤ 24) :
    a - BitVec.ofNat 64 24 + BitVec.ofNat 64 d = a - BitVec.ofNat 64 (24 - d) := by
  rw [Offset.sub_ofNat_eq a (a := 24 - d) (b := 24) (by omega_using [h]),
    show 24 - (24 - d) = d by omega_using [h]]

theorem fr_32 (a : Addr) : a - BitVec.ofNat 64 24 + BitVec.ofNat 64 32 = a + BitVec.ofNat 64 8 := by
  rw [show BitVec.ofNat 64 32 = BitVec.ofNat 64 24 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

/-- The state the callee is entered in, before its permissions are narrowed. -/
def entryState (s : State) : State := (setupState (allocState 24 s)).callEntry

section
variable {k : KeyArr} {L W stack : Nat} {pre : Curry ((detSig k L W).words abi.ptrBits) (Mem → Prop)}
  {post : (detSig k L W).Post abi.ptrBits} {leak : Option (Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat))}

/-- The wrapper's precondition, spelled out. -/
theorem det_pre {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    stack + 32 ≤ (s.gpr .rsp).toNat ∧ (s.gpr .rsp).toNat + 16 ≤ 2 ^ 64 ∧
      s.rd = [⟨s.gpr .rdi, k.n * k.elem.size⟩, ⟨s.gpr .rsi, (s.gpr .rdx).toNat * Elem.size .u8⟩,
        ⟨s.gpr .rcx, (s.gpr .r8).toNat * Elem.size .u8⟩, ⟨stackArgAddr s 0, 8 * 1⟩, ⟨zA s, 8 * 4⟩] ∧
      s.wr = [⟨s.gpr .r9, L * Elem.size .u8⟩, ⟨stackArg s 0, W * Elem.size .u64⟩] ∧
      (allRegions (detSig k L W) s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + 32) : List Region),
        ∀ a ∈ allRegions (detSig k L W) s, r.Disjoint a.1) ∧
      (∀ a ∈ bufRegions (detSig k L W) s, a.1.base.toNat + a.1.len ≤ 2 ^ 64) ∧
      Curry.apply ((detSig k L W).words abi.ptrBits) pre (allArgs (detSig k L W) s) s.mem ∧
      ConstsOk K0 (stack + 32) s := by
  obtain ⟨hs0, hk⟩ := pre_consts.mp hs
  obtain ⟨⟨hst, hargs⟩, hrd, hwr, hpw, hres, hb, hp⟩ := (pre_args (det_hk k L W)).mp hs0
  rw [allRegions_strip] at hrd hwr hpw hres
  rw [bufRegions_strip] at hb
  rw [allArgs_strip] at hp
  simp only [stripConsts_gpr, stripConsts_mem, stripConsts_wr] at hst hargs hwr hres hp
  refine ⟨by rcases hst with h | h <;> omega_using [h], ?_, ?_, ?_, hpw, hres, hb, hp, hk⟩
  · rcases hargs with h | h
    · exact absurd h (by rw [det_words]; decide)
    · rw [det_words] at h; omega_using [h]
  · rw [← List.take_append_drop (s.rd.length - K0.length) s.rd, hk.1]
    have h1 : s.rd.take (s.rd.length - K0.length) = (stripConsts K0 s).rd := rfl
    rw [h1, hrd, det_allRegions]; rfl
  · rw [hwr, det_allRegions]; rfl

/-- The 32 zero bytes, in the wrapper's memory. -/
theorem zero_held {s : State} (hk : ConstsOk K0 (stack + 32) s) : ∀ i < 32, s.mem (zA s + BitVec.ofNat 64 i) = 0 :=
  Proof.MlDsa.Det.zero_of_words fun i hi => by
    refine (hk.2.1 Proof.MlDsa.Det.zeroRnd (List.mem_cons_self ..) i hi).trans ?_
    rcases i with _ | _ | _ | _ | i
    all_goals first | rfl | omega_using [hi]

/-- The table is apart from the writable regions and the reserved stack, and
does not wrap around. -/
theorem zero_apart {s : State} (hk : ConstsOk K0 (stack + 32) s) :
    (zA s).toNat + 8 * 4 ≤ 2 ^ 64 ∧ (∀ r ∈ s.wr, (⟨zA s, 8 * 4⟩ : Region).Disjoint r) ∧
      ∀ r ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + 32) : List Region),
        (⟨zA s, 8 * 4⟩ : Region).Disjoint r :=
  hk.2.2.1 _ (List.mem_cons_self ..)

/-- What the frame's push and `setup` do, and the call's entry. -/
theorem entry_facts {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    execBlock isa setup (allocState 24 s) =
        some (setupState (allocState 24 s), setupTrace (s.gpr .rsp - BitVec.ofNat 64 24)) ∧
      (entryState s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 24 - 8 ∧
      (entryState s).gpr .r9 = zA s ∧
      (∀ q, q ≠ .rsp → q ≠ .rax → q ≠ .r9 → (entryState s).gpr q = s.gpr q) ∧
      (entryState s).rd = s.rd ∧
      (entryState s).wr = ⟨s.gpr .rsp - BitVec.ofNat 64 24, 24⟩ :: s.wr ∧
      (entryState s).mxcsr = s.mxcsr ∧ (entryState s).syms = s.syms ∧
      (entryState s).unknowns = (fun n => s.unknowns (n + 1)) ∧
      (entryState s).mem = (setupMem (allocState 24 s)).writeW (s.gpr .rsp - BitVec.ofNat 64 24 - 8)
        (s.unknowns 0) ∧
      (setupState (allocState 24 s)).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 24 := by
  obtain ⟨hst, hsz, hrd, hwr, -⟩ := det_pre hs
  have hu : (allocState 24 s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 24 := allocState_rsp' _ _
  have hr : InRegions ((allocState 24 s).rd ++ (allocState 24 s).wr)
      ((allocState 24 s).gpr .rsp + BitVec.ofNat 64 32) 8 := by
    refine ⟨⟨stackArgAddr s 0, 8 * 1⟩, List.mem_append_left _ ?_, ?_⟩
    · show _ ∈ s.rd
      rw [hrd]; simp
    · rw [hu, fr_32]; exact Region.contains_self _ _
  have hw : ∀ d ∈ [8, 0], InRegions (allocState 24 s).wr
      ((allocState 24 s).gpr .rsp + BitVec.ofNat 64 d) 8 := by
    intro d hd
    have hd' : d + 8 ≤ 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
    exact ⟨_, List.mem_cons_self .., by
      rw [hu]; exact Offset.contains_base _ hd' (by omega_using [hd'])⟩
  obtain ⟨hrun, h9, hg, hrd', hwr', hmx, hun, hsy, hmem⟩ := setup_run hr hw
  rw [hu] at hrun
  refine ⟨hrun, ?_, ?_, fun q h1 h2 h3 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [entryState, State.callEntry_rsp, hg _ (by decide) (by decide), hu]
  · rw [entryState, State.callEntry_gpr _ (by decide), h9]; rfl
  · rw [entryState, State.callEntry_gpr _ h1, hg _ h3 h2, allocState_gpr' _ _ h1]
  · rw [entryState, State.callEntry_rd, hrd']; rfl
  · rw [entryState, State.callEntry_wr, hwr']; rfl
  · rw [entryState, State.callEntry_mxcsr, hmx]; rfl
  · show (setupState (allocState 24 s)).syms = s.syms
    rw [hsy]; rfl
  · show (fun n => (setupState (allocState 24 s)).unknowns (n + 1)) = _
    rw [hun]; rfl
  · rw [entryState, State.callEntry_mem, hmem, hg _ (by decide) (by decide), hu, hun]; rfl
  · rw [hg _ (by decide) (by decide), hu]

theorem entry_stackArgAddr (s : State) (hs : (detC k L W pre post (stack + 32) leak).pre s)
    (j : Nat) : stackArgAddr (entryState s) j = s.gpr .rsp - BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j) := by
  rw [stackArgAddr, (entry_facts hs).2.1, sub8_add_succ]

/-- The callee's arguments: the wrapper's, with `zA s` inserted as `rnd`. -/
theorem entry_args {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    allArgs (hedSig k L W) (entryState s) = ins (allArgs (detSig k L W) s) (zA s) := by
  obtain ⟨-, -, h9, hg, -, -, -, -, -, hmem, -⟩ := entry_facts hs
  have hF : s.gpr .rsp - BitVec.ofNat 64 24 = (allocState 24 s).gpr .rsp := (allocState_rsp' _ _).symm
  have sepR : ∀ d, d + 8 ≤ 32 → Mem.Sep (s.gpr .rsp - BitVec.ofNat 64 24 + BitVec.ofNat 64 d) (64 / 8)
      (s.gpr .rsp - BitVec.ofNat 64 24 - 8) (64 / 8) := fun d hd => by
    have := Offset.sep (s.gpr .rsp - BitVec.ofNat 64 24 - 8) (d := 8 + d) (n := 8) (e := 0) (k := 8)
      (.inr (by omega_using [])) (by omega_using [hd]) (by omega_using [])
    rwa [BitVec.add_zero, BitVec.ofNat_add, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl,
      ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  have a0 : stackArg (entryState s) 0 = s.gpr .r9 := by
    rw [stackArg, entry_stackArgAddr s hs, hmem, Mem.readW_writeW_sep (sepR 0 (by decide)) (by decide)]
    simp only [BitVec.add_zero]
    rw [hF, (setupMem_args _).1, allocState_gpr' _ _ (by decide)]
  have a1 : stackArg (entryState s) 1 = stackArg s 0 := by
    rw [stackArg, entry_stackArgAddr s hs, hmem, Mem.readW_writeW_sep (sepR 8 (by decide)) (by decide),
      hF, (setupMem_args _).2, ← hF, fr_32]
    rfl
  rw [hed_allArgs, det_allArgs, a0, a1, h9, hg _ (by decide) (by decide) (by decide),
    hg _ (by decide) (by decide) (by decide), hg _ (by decide) (by decide) (by decide),
    hg _ (by decide) (by decide) (by decide), hg _ (by decide) (by decide) (by decide)]
  rfl

/-- The callee's state, with the permissions of its contract. -/
def narrowD (k : KeyArr) (L W : Nat) (s : State) : State :=
  (entryState s).withRegions (((allRegions (hedSig k L W) (entryState s)).filter (!·.2)).map (·.1))
    (((allRegions (hedSig k L W) (entryState s)).filter (·.2)).map (·.1))

theorem narrowD_gpr (s : State) : (narrowD k L W s).gpr = (entryState s).gpr := rfl
theorem narrowD_mem (s : State) : (narrowD k L W s).mem = (entryState s).mem := rfl
theorem narrowD_mxcsr (s : State) : (narrowD k L W s).mxcsr = (entryState s).mxcsr := rfl
theorem narrowD_syms (s : State) : (narrowD k L W s).syms = (entryState s).syms := rfl

theorem narrowD_allRegions (s : State) :
    allRegions (hedSig k L W) (narrowD k L W s) = allRegions (hedSig k L W) (entryState s) := rfl

theorem narrowD_allArgs (s : State) :
    allArgs (hedSig k L W) (narrowD k L W s) = allArgs (hedSig k L W) (entryState s) := rfl

/-- The callee's regions. -/
theorem entry_allRegions {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    allRegions (hedSig k L W) (entryState s) =
      [(⟨s.gpr .rdi, k.n * k.elem.size⟩, false), (⟨s.gpr .rsi, (s.gpr .rdx).toNat * Elem.size .u8⟩, false),
        (⟨s.gpr .rcx, (s.gpr .r8).toNat * Elem.size .u8⟩, false), (⟨zA s, 32 * Elem.size .u8⟩, false),
        (⟨s.gpr .r9, L * Elem.size .u8⟩, true), (⟨stackArg s 0, W * Elem.size .u64⟩, true),
        (⟨s.gpr .rsp - BitVec.ofNat 64 24, 8 * 2⟩, false)] := by
  have h := entry_args hs
  rw [hed_allArgs, det_allArgs] at h
  simp only [ins, List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := h
  rw [hed_allRegions, e1, e2, e3, e4, e5, e6, e7, e8, entry_stackArgAddr s hs]
  simp only [Nat.mul_zero, BitVec.add_zero]

/-- The wrapper's stack below `rsp`, which its contract reserves, is apart
from its regions. -/
theorem res_disj {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s)
    {R : Region} (hR : Region.Sub R (below (s.gpr .rsp) (stack + 32))) :
    ∀ a ∈ allRegions (detSig k L W) s, R.Disjoint a.1 := by
  obtain ⟨-, -, -, -, -, hres, -⟩ := det_pre hs
  intro a ha
  refine (hres _ (List.mem_cons_of_mem _ ?_) a ha).sub_left hR
  rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _

/-- So is the table. -/
theorem res_disjZ {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s)
    {R : Region} (hR : Region.Sub R (below (s.gpr .rsp) (stack + 32))) :
    R.Disjoint ⟨zA s, 8 * 4⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, hk⟩ := det_pre hs
  refine ((zero_apart hk).2.2 _ (List.mem_cons_of_mem _ ?_)).symm.sub_left hR
  rw [stackBelow_pos _ (by omega_using [])]; exact List.mem_singleton_self _

theorem Region.Sub.trans' {a b c : Region} (h₁ : Region.Sub a b) (h₂ : Region.Sub b c) : Region.Sub a c :=
  fun x hx => h₂ x (h₁ x hx)

theorem fr_sub8 (a : Addr) : a - BitVec.ofNat 64 24 - 8 = a - BitVec.ofNat 64 32 := by
  rw [BitVec.sub_sub]; rfl

theorem fr_add8 (a : Addr) (d : Nat) : a - 8 + BitVec.ofNat 64 (8 + d) = a + BitVec.ofNat 64 d := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

theorem subR (a : Addr) (stack : Nat) : Region.Sub ⟨a - BitVec.ofNat 64 24 - 8, 8⟩ (below a (stack + 32)) := by
  rw [fr_sub8]; exact Offset.sub_below a (by omega_using []) (by omega_using [])

theorem subC (a : Addr) (stack : Nat) :
    Region.Sub (below (a - BitVec.ofNat 64 24 - 8) stack) (below a (stack + 32)) := by
  rw [fr_sub8]; exact below_below a 32 stack

theorem entry_pairwise {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    (allRegions (hedSig k L W) (entryState s)).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) := by
  obtain ⟨hst, hsz, -, hwr, hpw, -, -, -, hk⟩ := det_pre hs
  have hz := (zero_apart hk).2.1
  rw [hwr] at hz
  have hF := res_disj hs (R := ⟨s.gpr .rsp - BitVec.ofNat 64 24, 8 * 2⟩)
    (Offset.sub_below _ (by omega_using []) (by omega_using []))
  rw [det_allRegions] at hpw hF
  rw [entry_allRegions hs]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.or_false, Bool.false_or, Bool.or_true, Bool.false_eq_true,
    false_implies, true_implies, true_and] at hpw hz hF ⊢
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, -⟩, -, -⟩ := hpw
  obtain ⟨z4, z5⟩ := hz
  obtain ⟨-, -, -, f4, f5, -⟩ := hF
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨z4, z5⟩, ⟨d1, f4.symm⟩, f5.symm, fun _ => trivial⟩

/-- The callee's reserved stack is apart from its regions. -/
theorem entry_reserved {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ∀ r ∈ (⟨s.gpr .rsp - BitVec.ofNat 64 24 - 8, 8⟩ ::
        stackBelow (s.gpr .rsp - BitVec.ofNat 64 24 - 8) stack : List Region),
      ∀ a ∈ allRegions (hedSig k L W) (entryState s), r.Disjoint a.1 := by
  obtain ⟨hst, -⟩ := det_pre hs
  have hsub : ∀ r ∈ (⟨s.gpr .rsp - BitVec.ofNat 64 24 - 8, 8⟩ ::
      stackBelow (s.gpr .rsp - BitVec.ofNat 64 24 - 8) stack : List Region),
      Region.Sub r (below (s.gpr .rsp) (stack + 32)) ∧
        (r = ⟨s.gpr .rsp - BitVec.ofNat 64 24 - 8, 8⟩ ∨ r = below (s.gpr .rsp - BitVec.ofNat 64 24 - 8) stack) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨subR _ _, .inl rfl⟩
    · rcases Nat.eq_zero_or_pos stack with h0 | h0
      · subst h0; simp [stackBelow] at hr
      · rw [stackBelow_pos _ h0, List.mem_singleton] at hr; subst hr; exact ⟨subC _ _, .inr rfl⟩
  intro r hr a ha
  obtain ⟨hR, hr'⟩ := hsub r hr
  have hd := res_disj hs hR
  have hz := res_disjZ hs hR
  rw [det_allRegions] at hd
  rw [entry_allRegions hs] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hd
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hd _ (.inl rfl)
  · exact hd _ (.inr (.inl rfl))
  · exact hd _ (.inr (.inr (.inl rfl)))
  · exact hz
  · exact hd _ (.inr (.inr (.inr (.inl rfl))))
  · exact hd _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  · show r.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 24, 8 * 2⟩
    have e : s.gpr .rsp - BitVec.ofNat 64 24 = s.gpr .rsp - BitVec.ofNat 64 24 - 8 + BitVec.ofNat 64 8 := by
      rw [show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl, BitVec.sub_add_cancel]
    rw [e]
    rcases hr' with rfl | rfl
    · exact Offset.base_disjoint (s.gpr .rsp - BitVec.ofNat 64 24 - 8) (e := 8) (n := 8 * 2) (k := 8)
        (by omega_using []) (by omega_using [])
    · exact (Offset.disjoint_below _ (by omega_using [hst])).symm

/-- `entryState` changes memory only in the 32 bytes below the wrapper's `rsp`. -/
theorem entry_frame {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    Frame [⟨s.gpr .rsp - BitVec.ofNat 64 32, 32⟩] s.mem (entryState s).mem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmem, -⟩ := entry_facts hs
  rw [hmem]
  have f := setupMem_frame (allocState 24 s)
  rw [allocState_rsp'] at f
  refine Frame.writeW (Frame.sub f fun r hr => ?_) (List.mem_singleton_self _) _ ?_
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub_below _ (by omega_using []) (by omega_using [])⟩
  · rw [fr_sub8]
    exact Offset.contains_below _ (a := 32) (b := 32) (Nat.le_refl _) (by omega_using []) (by decide)

/-- The wrapper's buffers keep their bytes on the callee's entry. -/
theorem entry_agree {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ∀ b ∈ Sig.bufs (detSig k L W).params (allArgs (detSig k L W) s), ∀ a, b.1.Contains a 1 →
      s.mem a = (entryState s).mem a := by
  intro b hb a ha
  refine (entry_frame hs a fun r hr hc => ?_).symm
  simp only [List.mem_singleton] at hr; subst hr
  exact res_disj hs (Offset.sub_below _ (by omega_using []) (by omega_using []))
    b (List.mem_append_left _ (List.mem_append_left _ hb)) a hc ha

/-- The 32 bytes at `zA s` are zero on the callee's entry. -/
theorem entry_zero {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ∀ i < 32, (entryState s).mem (zA s + BitVec.ofNat 64 i) = 0 := by
  intro i hi
  obtain ⟨-, -, -, -, -, -, -, -, hk⟩ := det_pre hs
  rw [← zero_held hk i hi]
  refine entry_frame hs _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact res_disjZ hs (Offset.sub_below _ (by omega_using []) (by omega_using [])) _ hc
    (Offset.contains_base _ (d := i) (n := 1) (k := 8 * 4) (by omega_using [hi]) (by omega_using [hi]))

theorem entry_rsp_toNat {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ((entryState s).gpr .rsp).toNat = (s.gpr .rsp).toNat - 32 := by
  obtain ⟨hst, -⟩ := det_pre hs
  rw [(entry_facts hs).2.1, fr_sub8, toNat_sub_ofNat (by omega_using [hst])]

/-- The wrapper's precondition gives the callee's, in `narrowD`, if the
callee's precondition holds of the wrapper's arguments with the zero bytes
inserted (`hpre`). -/
theorem narrowD_pre {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Option (Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    ((hedSig k L W).contract abi pre8 post8 true stack leak8).pre (narrowD k L W s) := by
  obtain ⟨hst, hsz, -, -, -, -, hb, hp, hk⟩ := det_pre hs
  have hrsp := entry_rsp_toNat hs
  refine (pre_args (hed_hk k L W)).mpr ⟨⟨.inr ?_, .inr ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · show stack ≤ ((entryState s).gpr .rsp).toNat
    omega_using [hrsp, hst]
  · show ((entryState s).gpr .rsp).toNat + 8 * (((hedSig k L W).words abi.ptrBits).length - 6 + 1) ≤ 2 ^ 64
    rw [hed_words]; omega_using [hrsp, hst, hsz]
  · rw [narrowD_allRegions]; exact entry_pairwise hs
  · show ∀ r ∈ (⟨(entryState s).gpr .rsp, 8⟩ :: stackBelow ((entryState s).gpr .rsp) stack : List Region), _
    rw [narrowD_allRegions, (entry_facts hs).2.1]
    exact entry_reserved hs
  · intro a ha
    have ha' : a ∈ allRegions (hedSig k L W) (entryState s) := List.mem_append_left _ ha
    rw [entry_allRegions hs] at ha'
    rw [det_bufRegions] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb _ (.inl rfl)
    · exact hb _ (.inr (.inl rfl))
    · exact hb _ (.inr (.inr (.inl rfl)))
    · show (zA s).toNat + 32 * 1 ≤ 2 ^ 64
      exact (zero_apart hk).1
    · exact hb _ (.inr (.inr (.inr (.inl rfl))))
    · exact hb _ (.inr (.inr (.inr (.inr rfl))))
    · show (s.gpr .rsp - BitVec.ofNat 64 24).toNat + 8 * 2 ≤ 2 ^ 64
      rw [toNat_sub_ofNat (by omega_using [hst])]; omega_using [hst]
  · show Curry.apply _ pre8 (allArgs (hedSig k L W) (narrowD k L W s)) (entryState s).mem
    rw [narrowD_allArgs, entry_args hs]
    exact hpre _ _ _ _ rfl (entry_agree hs) (entry_zero hs) hp

theorem narrowD_rd {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    (narrowD k L W s).rd = [⟨s.gpr .rdi, k.n * k.elem.size⟩, ⟨s.gpr .rsi, (s.gpr .rdx).toNat * Elem.size .u8⟩,
      ⟨s.gpr .rcx, (s.gpr .r8).toNat * Elem.size .u8⟩, ⟨zA s, 32 * Elem.size .u8⟩,
      ⟨s.gpr .rsp - BitVec.ofNat 64 24, 8 * 2⟩] := by
  rw [narrowD, State.withRegions_rd, entry_allRegions hs]; rfl

theorem narrowD_wr {s : State} (hs : (detC k L W pre post (stack + 32) leak).pre s) :
    (narrowD k L W s).wr = [⟨s.gpr .r9, L * Elem.size .u8⟩, ⟨stackArg s 0, W * Elem.size .u64⟩] := by
  rw [narrowD, State.withRegions_wr, entry_allRegions hs]; rfl

/-- The addresses `wrap` accesses, from `rsp = sp`, around its callee's `t`. -/
def detTrace (sp : Addr) (t : List Leak) : List Leak :=
  setupTrace (sp - BitVec.ofNat 64 24) ++
    ([.addr (sp - BitVec.ofNat 64 24 - 8)] ++ t ++ [.addr (sp - BitVec.ofNat 64 24 - 8)])

/-- A run of the callee from `narrowD s` is a run of `wrap` from `s`, which
keeps what the calling convention requires, whose memory is the callee's
with the frame's bytes lost, and whose `rax` is the callee's. -/
theorem wrap_run {name : String} {body : Prog isa} (hsafe : SpSafe body) (hd : body.x86_64Depth ≤ stack)
    (hst2 : stack + 32 + 16 ≤ 2 ^ 64) {s : State}
    (hs : (detC k L W pre post (stack + 32) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa body (narrowD k L W s) t s₃) (ha : abiPreserved (narrowD k L W s) s₃) :
    Exec isa (wrap name body) s (detTrace (s.gpr .rsp) t) (fwdFinal 24 s s₃) ∧
      abiPreserved s (fwdFinal 24 s s₃) ∧
      (fwdFinal 24 s s₃).mem = lose s₃.mem (s.gpr .rsp - BitVec.ofNat 64 24) 24 s₃.unknowns ∧
      (fwdFinal 24 s s₃).gpr .rax = s₃.gpr .rax := by
  obtain ⟨hrun, hrsp, -, hg, hrd', hwr', hmx, -, -, -, hwrsp⟩ := entry_facts hs
  obtain ⟨hsb, -, hrd, hwr, -, hres, -, -, -⟩ := det_pre hs
  let w := setupState (allocState 24 s)
  have hwrd : w.rd = s.rd := hrd'
  have hwwr : w.wr = ⟨s.gpr .rsp - BitVec.ofNat 64 24, 24⟩ :: s.wr := hwr'
  -- The frame's push.
  have hpush : isa.push (.subRsp 24) s = some (allocState 24 s) := by
    simp only [isa, push, allocState]
    exact ite_eq_left ⟨by decide, by decide, by decide, by omega_using [hsb]⟩
  -- The callee's regions are within the caller's and the frame.
  have hF : ∀ d n, d + n ≤ 24 → InRegions w.wr (s.gpr .rsp - BitVec.ofNat 64 24 + BitVec.ofNat 64 d) n :=
    fun d n h => ⟨_, by rw [hwwr]; exact List.mem_cons_self .., Offset.contains_base _ h (by omega_using [h])⟩
  have hcovW : Covers (narrowD k L W s).wr w.wr := by
    rw [narrowD_wr hs, hwwr, hwr]
    exact Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr
  have hcovR : Covers ((narrowD k L W s).rd ++ (narrowD k L W s).wr) (w.rd ++ w.wr) := by
    refine Covers.append_left ?_ (Covers.right hcovW)
    rw [narrowD_rd hs]
    refine Covers.of_forall fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; rw [hwrd, hrd]; simp)
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; rw [hwrd, hrd]; simp)
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; rw [hwrd, hrd]; simp)
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; rw [hwrd, hrd]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))
    · have := hF 0 (8 * 2) (by decide)
      rw [BitVec.add_zero] at this
      exact Covers.right (Covers.one this)
  have hw := Exec.widen he (rd := w.rd) (wr := w.wr) hcovR hcovW
  rw [show (narrowD k L W s).withRegions w.rd w.wr = w.callEntry from rfl, hwrd, hwwr] at hw
  -- The return.
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 24 - 8 :=
    (ha.1 .rsp (by simp [calleeSaved])).trans hrsp
  have hret : isa.ret w.callEntry (s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 24, 24⟩ :: s.wr)) =
      some ((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 24, 24⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)) := by
    simp only [isa, ret, State.withRegions_gpr, State.withRegions_mem]
    refine ite_eq_left ⟨by rw [hrsp₃, State.callEntry_rsp, hwrsp], ?_⟩
    have := ha.2.1
    rw [hrsp₃]
    rw [narrowD_gpr, narrowD_mem, hrsp] at this
    rw [State.callEntry_rsp, hwrsp]
    exact this
  -- The pop.
  have hpop : isa.pop (.addRsp 24) (allocState 24 s)
      (((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 24, 24⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8))) =
        some (fwdFinal 24 s s₃) := by
    have h4 : ((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 24, 24⟩ :: s.wr)).setReg .rsp
        (s₃.gpr .rsp + 8)).gpr .rsp = (allocState 24 s).gpr .rsp := by
      simp only [State.setReg, ite_true, hrsp₃, allocState_rsp', BitVec.sub_add_cancel]
    have h5 : ((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 24, 24⟩ :: s.wr)).setReg .rsp
        (s₃.gpr .rsp + 8)).wr = (allocState 24 s).wr := rfl
    have h6 : (allocState 24 s).wr.head? = some ⟨(allocState 24 s).gpr .rsp, 24⟩ := by
      simp [allocState, State.setReg, State.setFlags]
    simp only [isa, pop]
    rw [ite_eq_left ⟨by decide, by decide, by decide, h4, h5, h6⟩]
    simp only [fwdFinal, State.setReg, addRspFlags_gpr, State.withRegions, ite_true]
    rfl
  have hex : Exec isa (wrap name body) s _ _ :=
    Exec.frame hpush (Exec.seq (Exec.block hrun) (Exec.call (name := name) (call_callEntry w) hw hret)) hpop
  simp only [isa, reduceAddrs, List.map_nil, List.nil_append, List.append_nil,
    List.map_cons, State.withRegions_gpr, hrsp₃, hwrsp] at hex
  have h8 : s₃.gpr .rsp + 8 = s.gpr .rsp - BitVec.ofNat 64 24 := by
    rw [hrsp₃, BitVec.sub_add_cancel]
  refine ⟨hex, ⟨fun q hq => ?_, ?_, ?_⟩, by show lose _ (s₃.gpr .rsp + 8) _ _ = _; rw [h8], ?_⟩
  · -- The callee-saved registers.
    simp only [fwdFinal, State.setReg, addRspFlags_gpr, State.withRegions_gpr]
    by_cases hqs : q = .rsp
    · subst hqs; simp only [ite_true, hrsp₃]
      rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
    · simp only [hqs, ite_false]
      have hqa : q ≠ .rax := fun h => by subst h; simp [calleeSaved] at hq
      have hq9 : q ≠ .r9 := fun h => by subst h; simp [calleeSaved] at hq
      rw [ha.1 q hq]
      exact hg q hqs hqa hq9
  · -- The return address: the callee writes only its regions and below its `rsp`.
    have hfs := Exec.stackFrame hsafe he (by omega_using [hd, hst2])
    show (lose s₃.mem (s₃.gpr .rsp + 8) 24 s₃.unknowns).readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64
    have hR : ∀ {x k : Nat}, x ≤ stack + 32 → stack + 32 - x + k ≤ stack + 32 →
        (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := fun hx hk' =>
      (Offset.base_disjoint_below _ (n := stack + 32) (k := 8) (by omega_using [hst2])).sub_right
        (Offset.sub_below _ hx hk')
    rw [(lose_frame _ _ _ _).readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [h8]
      exact hR (by omega_using []) (by omega_using [])) (by decide)]
    rw [hfs.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) ?_ (by decide)]
    · rw [narrowD_mem]
      exact (entry_frame hs).readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hR (by omega_using []) (by omega_using [])) (by decide)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rw [narrowD_wr hs] at hr
        have hd' := (hres _ (List.mem_cons_self ..))
        rw [det_allRegions] at hd'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hd' (⟨s.gpr .r9, L * Elem.size .u8⟩, true) (by simp only [List.mem_cons]; simp)
        · exact hd' (⟨stackArg s 0, W * Elem.size .u64⟩, true) (by simp only [List.mem_cons]; simp)
      · simp only [List.mem_singleton] at hr; subst hr
        rw [narrowD_gpr, hrsp, fr_sub8]
        show (⟨s.gpr .rsp, 8⟩ : Region).Disjoint
          ⟨s.gpr .rsp - BitVec.ofNat 64 32 - BitVec.ofNat 64 body.x86_64Depth, body.x86_64Depth⟩
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]
        exact hR (by omega_using [hd]) (by omega_using [hd])
  · -- MXCSR.
    show s₃.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10
    rw [ha.2.2]
    show (narrowD k L W s).mxcsr.extractLsb' 6 10 = _
    rw [narrowD_mxcsr, hmx]
  · simp [fwdFinal, State.setReg]

/-! ## Public data -/

/-- Two runs that agree on the wrapper's public data agree on its arguments. -/
theorem det_args_eq {s₁ s₂ : State}
    (hp : (detC k L W pre post (stack + 32) leak).pub s₁ s₂) :
    allArgs (detSig k L W) s₁ = allArgs (detSig k L W) s₂ := by
  obtain ⟨-, ha, -⟩ := (pubL_args (det_hk k L W)).mp (pub_consts.mp hp).1
  have h : ∀ i < 7, (allArgs (detSig k L W) s₁).getD i 0 = (allArgs (detSig k L W) s₂).getD i 0 := by
    intro i hi
    have := ha i (by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi])
    have hw : ((((detSig k L W).words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64) = 64 := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi]
    rw [hw, BitVec.setWidth_eq, BitVec.setWidth_eq] at this
    exact this
  rw [det_allArgs, det_allArgs] at h ⊢
  have e := fun i (hi : i < 7) => h i hi
  simp only [List.getD_eq_getElem?_getD] at e
  rw [show s₁.gpr .rdi = s₂.gpr .rdi from e 0 (by decide), show s₁.gpr .rsi = s₂.gpr .rsi from e 1 (by decide),
    show s₁.gpr .rdx = s₂.gpr .rdx from e 2 (by decide), show s₁.gpr .rcx = s₂.gpr .rcx from e 3 (by decide),
    show s₁.gpr .r8 = s₂.gpr .r8 from e 4 (by decide), show s₁.gpr .r9 = s₂.gpr .r9 from e 5 (by decide),
    show stackArg s₁ 0 = stackArg s₂ 0 from e 6 (by decide)]

/-- The wrapper's public data is the callee's, in `narrowD`, if the callee's
leak of the wrapper's arguments with the zero bytes inserted is the
wrapper's (`hleak`). -/
theorem narrowD_pub {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}
    {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
    (hleak : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m' =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m)
    {s₁ s₂ : State}
    (h₁ : (detC k L W pre post (stack + 32) (some leak7)).pre s₁)
    (h₂ : (detC k L W pre post (stack + 32) (some leak7)).pre s₂)
    (hp : (detC k L W pre post (stack + 32) (some leak7)).pub s₁ s₂) :
    ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)).pub (narrowD k L W s₁) (narrowD k L W s₂) := by
  have hargs := det_args_eq hp
  obtain ⟨hp0, hsy⟩ := pub_consts.mp hp
  obtain ⟨⟨⟨hsp, hmx⟩, hlk⟩, -, -⟩ := (pubL_args (det_hk k L W)).mp hp0
  have hz : zA s₁ = zA s₂ := hsy _ (List.mem_cons_self ..)
  have ha₁ : allArgs (hedSig k L W) (narrowD k L W s₁) = allArgs (hedSig k L W) (narrowD k L W s₂) := by
    rw [narrowD_allArgs, narrowD_allArgs, entry_args h₁, entry_args h₂, hargs, hz]
  refine (pubL_args (hed_hk k L W)).mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, fun i _ => by rw [ha₁], fun r hr => ?_⟩
  · rw [narrowD_gpr, narrowD_gpr, (entry_facts h₁).2.1, (entry_facts h₂).2.1, hsp]
  · rw [narrowD_mxcsr, narrowD_mxcsr, (entry_facts h₁).2.2.2.2.2.2.1, (entry_facts h₂).2.2.2.2.2.2.1, hmx]
  · show Curry.apply _ leak8 _ _ = Curry.apply _ leak8 _ _
    rw [narrowD_allArgs, narrowD_allArgs, narrowD_mem, narrowD_mem, entry_args h₁, entry_args h₂,
      hleak _ _ _ _ rfl (entry_agree h₁) (entry_zero h₁), hleak _ _ _ _ rfl (entry_agree h₂) (entry_zero h₂)]
    exact hlk
  · rw [hed_allArgs] at hr
    simp [hedSig, Sig.descs] at hr

/-! ## The wrapper is verified -/

theorem pre_withFns {x : String} {xs : List String} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {st : Nat}
    {lk : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s : State} :
    (sig.contract (abi.withFns (x :: xs)) pre post wa st lk).pre s ↔ (sig.contract abi pre post wa st lk).pre s :=
  Iff.rfl

theorem pub_withFns {x : String} {xs : List String} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {st : Nat}
    {lk : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (h : (sig.contract abi pre post wa st lk).pub s₁ s₂) (hf : ∀ f ∈ x :: xs, s₁.syms f = s₂.syms f) :
    (sig.contract (abi.withFns (x :: xs)) pre post wa st lk).pub s₁ s₂ := by
  revert h
  simp only [Sig.contract, Abi.withFns]
  split
  · exact False.elim
  · cases lk with
    | none => exact fun ⟨a, b, c⟩ => ⟨⟨a, hf⟩, b, c⟩
    | some f => exact fun ⟨⟨a, l⟩, b, c⟩ => ⟨⟨⟨a, hf⟩, l⟩, b, c⟩


/-- What is public under the calling convention with the table and the
functions `x :: xs`: what is under the one with the table, and the
functions' addresses. -/
theorem pub_constsFns {x : String} {xs : List String} {sig : Sig}
    {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool} {st : Nat}
    {lk : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (h : (sig.contract ((abi.withConsts K0).withFns (x :: xs)) pre post wa st lk).pub s₁ s₂) :
    (sig.contract (abi.withConsts K0) pre post wa st lk).pub s₁ s₂ ∧ ∀ f ∈ x :: xs, s₁.syms f = s₂.syms f := by
  revert h
  simp only [Sig.contract, Abi.withFns]
  split
  · exact False.elim
  · cases lk with
    | none => exact fun ⟨⟨a, fa⟩, b, c⟩ => ⟨⟨a, b, c⟩, fa⟩
    | some f => exact fun ⟨⟨⟨a, fa⟩, l⟩, b, c⟩ => ⟨⟨⟨a, l⟩, b, c⟩, fa⟩

/-- Code verified against the hedged contract `hedSig`'s, with `stack` bytes
of stack, is verified against the deterministic one `detSig`'s, under the
calling convention with the table of zero bytes, with `stack + 32` when
called by `wrap`, if the callee's precondition, leak and postcondition of
the wrapper's arguments with the table's address inserted as `rnd` give the
wrapper's (`hpre`, `hleak`, `hpost`): the copied arguments and the return
address are memory only the callee's contract reads, and the wrapper's
postcondition must read the memory on return only within its buffers, since
the frame's bytes are lost. -/
theorem verified {x : String} {xs : List String} {name : String} {body : Prog isa}
    {pre8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → Prop)}
    {post8 : (hedSig k L W).Post abi.ptrBits} {leak8 : Curry ((hedSig k L W).words abi.ptrBits) (Mem → List Nat)}
    {leak7 : Curry ((detSig k L W).words abi.ptrBits) (Mem → List Nat)}
    (h : Verified target body ((hedSig k L W).contract (abi.withFns (x :: xs)) pre8 post8 true stack (some leak8)))
    (hsafe : SpSafe body) (hd : body.x86_64Depth ≤ stack)
    (hst : stack + 32 + 16 ≤ 2 ^ 64)
    (hpre : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((detSig k L W).words abi.ptrBits) pre vs m →
      Curry.apply ((hedSig k L W).words abi.ptrBits) pre8 (ins vs z) m')
    (hpost : ∀ vs z m m' m₁ m₂ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) post8 (ins vs z) m' m₁ r →
      Curry.apply ((detSig k L W).words abi.ptrBits) post vs m m₂ r)
    (hleak : ∀ vs z m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (detSig k L W).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      (∀ i < 32, m' (z + BitVec.ofNat 64 i) = 0) →
      Curry.apply ((hedSig k L W).words abi.ptrBits) leak8 (ins vs z) m' =
        Curry.apply ((detSig k L W).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, (detC k L W pre post (stack + 32) (some leak7)).pre s) :
    Verified target (wrap name body)
      ((detSig k L W).contract ((abi.withConsts K0).withFns (x :: xs)) pre post true (stack + 32) (some leak7)) := by
  obtain ⟨hcor, hct, -⟩ := h
  -- Every run is `setup`, then the call of the callee's run from `narrowD`.
  have hrun : ∀ s, (detC k L W pre post (stack + 32) (some leak7)).pre s → ∃ t s₃,
      Exec isa body (narrowD k L W s) t s₃ ∧
      ((hedSig k L W).contract abi pre8 post8 true stack (some leak8)).post (narrowD k L W s) s₃ ∧
      Exec isa (wrap name body) s (detTrace (s.gpr .rsp) t) (fwdFinal 24 s s₃) ∧
      abiPreserved s (fwdFinal 24 s s₃) ∧
      (fwdFinal 24 s s₃).mem = lose s₃.mem (s.gpr .rsp - BitVec.ofNat 64 24) 24 s₃.unknowns ∧
      (fwdFinal 24 s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (Abi.pre_withFns (narrowD_pre (post8 := post8) (leak8 := some leak8) hpre hs))
    obtain ⟨hex, ha', hm', hr⟩ := wrap_run hsafe hd hst hs he ha
    exact ⟨t, s₃, he, Abi.post_of_withFns hq, hex, ha', hm', hr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · replace hs : (detC k L W pre post (stack + 32) (some leak7)).pre s := hs
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs
    refine ⟨_, _, hex, ha, (post_args (pre := pre) (wa := true) (stack := stack + 32) (leak := some leak7) (det_hk k L W)).mpr ?_⟩
    replace hq := (post_args (hed_hk k L W)).mp hq
    rw [narrowD_allArgs, entry_args hs, narrowD_mem] at hq
    rw [hrax]
    -- The memory on return: after the `addRsp`, which loses only the frame.
    have hF : ∀ a ∈ allRegions (detSig k L W) s, Region.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 24, 24⟩ a.1 :=
      res_disj hs (Offset.sub_below _ (by omega_using []) (by omega_using []))
    refine hpost _ _ _ _ _ _ _ rfl (entry_agree hs) (entry_zero hs) (fun b hb a ha' => ?_) hq
    rw [hmem]
    exact ((lose_frame _ _ _ _) a fun r' hr' hc => by
      simp only [List.mem_singleton] at hr'; subst hr'
      exact hF b (List.mem_append_left _ (List.mem_append_left _ hb)) a hc ha').symm
  · replace h₁ : (detC k L W pre post (stack + 32) (some leak7)).pre s₁ := h₁
    replace h₂ : (detC k L W pre post (stack + 32) (some leak7)).pre s₂ := h₂
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    obtain ⟨hp, hfn⟩ := pub_constsFns hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_args (det_hk k L W)).mp (pub_consts.mp hp).1).1.1.1]
    have hpub := narrowD_pub (pre8 := pre8) (post8 := post8) (leak8 := leak8) (leak7 := leak7) hleak h₁ h₂ hp
    have hp8 := pub_withFns (x := x) (xs := xs) (lk := some leak8) hpub fun f hf => by
      rw [narrowD_syms, narrowD_syms, (entry_facts h₁).2.2.2.2.2.2.2.1, (entry_facts h₂).2.2.2.2.2.2.2.1]
      exact hfn f hf
    have q₁ : ((hedSig k L W).contract (abi.withFns (x :: xs)) pre8 post8 true stack (some leak8)).pre
        (narrowD k L W s₁) := pre_withFns.mpr (narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₁)
    have q₂ : ((hedSig k L W).contract (abi.withFns (x :: xs)) pre8 post8 true stack (some leak8)).pre
        (narrowD k L W s₂) := pre_withFns.mpr (narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₂)
    rw [hct _ _ _ _ _ _ q₁ q₂ hp8 f₁ f₂]

end

end VG.Proof.MlDsa.X86_64.Det
