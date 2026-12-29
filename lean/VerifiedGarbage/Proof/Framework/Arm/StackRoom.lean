module

public import VerifiedGarbage.Proof.Framework.Arm.MoveArgs
import VerifiedGarbage.Proof.Framework.Omega

/-! # Satisfiable contracts with more stack on 32-bit ARM

A state that meets a contract meets it with `N` bytes of stack too if nothing
it may access is in the `N` bytes below its stack pointer (`Room`,
`contract_pre_grow`): so the state that shows a function's contract
satisfiable also does with the stack of a frame record. For contracts whose
precondition reads the memory, such as an RSA key's precomputed values;
`arm_frame_sat` finds a state for the others.
-/

@[expose] public section

namespace VG.Arm.Rec

open Scrub (ScrubAbi)
open VG.Arm.FrameStack

/-- The `N` bytes below the stack pointer are apart from every region of `s`. -/
def Room (N : Nat) (s : State) : Prop :=
  N ≤ s.sp.toNat ∧ ∀ r ∈ s.rd ++ s.wr,
    r.base.toNat + r.len ≤ s.sp.toNat - N ∨ s.sp.toNat ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ 2 ^ 64

instance (N : Nat) (s : State) : Decidable (Room N s) := inferInstanceAs (Decidable (_ ∧ _))

theorem Room.apart {N : Nat} {s : State} (h : Room N s) {r : Region} (hr : r ∈ s.rd ++ s.wr) :
    (belowA s.sp N).Disjoint r := by
  intro x hx hx'
  rw [below_contains h.1] at hx
  have hx' : (x - r.base).toNat + 1 ≤ r.len := hx'
  have h1 := h.2 r hr
  have := x.isLt
  have := r.base.isLt
  rw [BitVec.toNat_sub] at hx'
  omega_using [hx, hx', h1, this]

theorem Room.mono {n N : Nat} {s : State} (h : Room N s) (hn : n ≤ N) : Room n s :=
  ⟨Nat.le_trans hn h.1, fun r hr => (h.2 r hr).imp_left fun h => by omega_using [h, hn]⟩

/-- What is apart from the stack below the stack pointer is apart from all a contract reserves. -/
theorem reserved_grow {N : Nat} {s : State} (h : Room N s) {t : Region} (ht : t ∈ s.rd ++ s.wr) : ∀ r ∈ abi.reserved N s, r.Disjoint t := by
  intro r hr
  rw [(reserved_mem hr).2 h.1]; exact h.apart ht

/-- What `contract_pre_grow` needs of a calling convention. -/
structure GrowAbi (A : Abi isa) : Prop where
  scr : ScrubAbi A
  wf : ∀ {ws n N s}, A.wf ws n s → Room N s → A.wf ws N s

theorem abi_wf_grow {ws : List Nat} {n N : Nat} {s : State} (h : abi.wf ws n s) (hr : Room N s) : abi.wf ws N s := by
  rw [abi_wf_iff] at h ⊢; exact ⟨hr.1, h.2⟩

theorem GrowAbi.plain : GrowAbi abi := ⟨.plain, abi_wf_grow⟩

theorem GrowAbi.consts (cs : List (String × List (BitVec 64))) : GrowAbi (abi.withConsts cs) := by
  refine ⟨.consts cs, fun h hr => ?_⟩
  cases cs with
  | nil => exact abi_wf_grow h hr
  | cons c cs =>
    rw [withConsts_wf] at h ⊢
    refine ⟨abi_wf_grow h.1 hr, h.2.1, h.2.2.1, fun t ht => ?_, h.2.2.2.2⟩
    obtain ⟨a, b, e⟩ := h.2.2.2.1 t ht
    refine ⟨a, b, fun r hr' => (reserved_grow hr ?_ r hr').symm⟩
    exact List.mem_append_left _ (List.mem_of_mem_drop (h.2.1 ▸ ht))

theorem GrowAbi.tables {A : Abi isa} (h : GrowAbi A) (sig : Sig) (ts : List (String × List FnTable)) :
    GrowAbi (A.withTables sig ts) := by
  cases ts with
  | nil => exact h
  | cons t ts => exact ⟨h.scr.tables sig _, fun hw hr => ⟨h.wf hw.1 hr, hw.2⟩⟩

/-- A state that meets a contract, with nothing in the `N` bytes below its stack pointer, meets it with `N` bytes
of stack. -/
theorem contract_pre_grow {A : Abi isa} (hA : GrowAbi A) {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {n N : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {s : State} (h : (sig.contract A pre post wa n leak).pre s) (hr : Room N s) :
    (sig.contract A pre post wa N leak).pre s := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · next f e =>
    obtain ⟨hw, hrd, hwr, hpw, hres, h⟩ := h
    refine ⟨hA.wf hw hr, hrd, hwr, hpw, fun r hr' a ha => ?_, h⟩
    rw [hA.scr.reserved] at hres hr'
    refine reserved_grow hr ?_ r hr'
    rcases hb : a.2 with _ | _
    · exact List.mem_append_left _ (hA.scr.rdSub _ _ (hrd ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, by rw [hb]; rfl⟩)))
    · exact List.mem_append_right _ (hA.scr.wr s ▸ hwr ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, hb⟩))

/-- `contract_pre_grow` under the plain convention, of a state whose regions are apart from the `N` bytes below its
stack pointer, wherever they are. -/
theorem contract_pre_apart {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {n N : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract abi pre post wa n leak).pre s) (hN : N ≤ s.sp.toNat)
    (hr : ∀ r ∈ s.rd ++ s.wr, (belowA s.sp N).Disjoint r) : (sig.contract abi pre post wa N leak).pre s := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · next f e =>
    obtain ⟨hw, hrd, hwr, hpw, _, h⟩ := h
    refine ⟨abi_wf_iff.mpr ⟨hN, (abi_wf_iff.mp hw).2⟩, hrd, hwr, hpw, fun r hr' a ha => ?_, h⟩
    rw [(reserved_mem hr').2 hN]
    refine hr _ ?_
    rcases hb : a.2 with _ | _
    · exact List.mem_append_left _ (GrowAbi.plain.scr.rdSub _ _ (hrd ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, by rw [hb]; rfl⟩)))
    · exact List.mem_append_right _ (GrowAbi.plain.scr.wr s ▸ hwr ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, hb⟩))

/-- `contract_pre_grow` of a contract that a definition gives for every stack. -/
theorem sat_grow {A : Abi isa} (hA : GrowAbi A) {sig : Sig} {K : Nat → Contract isa} {n N R : Nat}
    (h : ∃ s, (K n).pre s ∧ Room R s)
    (hK : ∃ pre post wa leak, ∀ n, K n = sig.contract A pre post wa n leak := by exact ⟨_, _, _, _, fun _ => rfl⟩)
    (hN : N ≤ R := by decide) :
    ∃ s, (K N).pre s := by
  obtain ⟨pre, post, wa, leak, hK⟩ := hK
  obtain ⟨s, h, hr⟩ := h
  rw [hK] at h ⊢
  exact ⟨s, contract_pre_grow hA h (hr.mono hN)⟩

end VG.Arm.Rec
