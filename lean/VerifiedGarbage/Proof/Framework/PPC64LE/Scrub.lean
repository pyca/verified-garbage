module

public import VerifiedGarbage.Impl.Scrub.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.Framework.PPC64LE.Writes
public import VerifiedGarbage.TCB.PPC64LE.Residue
public import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
public import VerifiedGarbage.Proof.Framework.PPC64LE.ZeroRegion
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Returning without secret residue (64-bit little-endian PowerPC)

`Verified.scrubOfRun`: code verified against a contract that `Sig.contract`
derives, followed by code that clears stack and registers, is verified
against the same contract and returns without secret residue (`NoResidue`),
as on RISC-V (`Proof/Framework/RISCV64/Scrub.lean`). The clearing is the
shared one (`ScrubShared.lean`), or, for code that leaves nothing on the
stack, of registers alone (`Verified.scrubOf`, of
`Impl.Scrub.PPC64LE.scrubTail`). The proof of the code is used as it is: what
the clearing adds is checked once for all code. A register it does not clear
is one the code never writes, which holds on return what it held on entry, on
which the two runs of `NoResidue` agree (`Clear.Keeps`). The code must use no
more stack than its contract reserves (`Code.ppc64leDepth`), call indirectly only functions of its tables, whose addresses
two runs agree on (`tablesCall`), and its postcondition read the memory on
return only within the buffers (`PostOut`).

A frame's region starts 32 bytes above its stack pointer, past a header no
frame makes writable, so neither the code nor the clearing can write the
bottom 32 bytes of the stack its frames use; what is there is not a secret,
but it is not zero either. So the proof is about two runs rather than one:
two runs of the code with the same trace (`ConstantTime`), from states that
agree outside the buffers, end with memories that agree outside the buffers
but in the stack its frames' regions may cover (`InZ`), `Exec.agree`.
Their writes outside that are the same in both: the back chain each frame's
push stores is the stack pointer, the same in both runs, and a released
frame's bytes are `lose`'s, the same function of the same bytes and the
same unknowns. The clearing then zeroes that stack, and leaves what it does not zero as a function of what agrees.
-/

@[expose] public section

open VG.Impl.Scrub.PPC64LE

namespace VG.PPC64LE

/-! ## Stack depth -/

/-- The most bytes a frame's push moves `r1` down by: those of
`allocDyn`'s largest frame. A frame of `pushLr` counts as more than any stack:
it stores the return address in its caller's frame, above the stack pointer,
which this file's argument does not cover, so the code whose cleanup it
proves has none (a function's own frame record is proven around its
cleanup). -/
def frameBytes : Instr → Nat
  | .push _ => 48
  | .pushLr => 2 ^ 64
  | .alloc n => n
  | .allocDyn _ _ max => max + 32
  | _ => 0

/-- How much stack below `r1` code uses at once, in bytes: its frames, of a
register (`push`) or of buffers (`alloc`). A call leaves its return address
in `LR`, not in memory. -/
def _root_.VG.Code.ppc64leDepth : Prog isa → Nat
  | .block _ => 0
  | .seq a b => max a.ppc64leDepth b.ppc64leDepth
  | .ite _ t e => max t.ppc64leDepth e.ppc64leDepth
  | .loop b _ => b.ppc64leDepth
  | .call _ b => b.ppc64leDepth
  | .frame i b _ => b.ppc64leDepth + frameBytes i
  | .icall _ _ b n => max b.ppc64leDepth n.ppc64leDepth

namespace Scrub

/-- Code without indirect calls (`Code.icall`). -/
def icallFree : Prog isa → Bool
  | .block _ => true
  | .seq a b => icallFree a && icallFree b
  | .ite _ t e => icallFree t && icallFree e
  | .loop b _ => icallFree b
  | .call _ b => icallFree b
  | .frame _ b _ => icallFree b
  | .icall .. => false

/-- The functions `c` may call indirectly. -/
def inames : Prog isa → List String
  | .block _ => []
  | .seq a b => inames a ++ inames b
  | .ite _ t e => inames t ++ inames e
  | .loop b _ => inames b
  | .call _ b => inames b
  | .frame _ b _ => inames b
  | .icall _ n b nx => n :: inames b ++ inames nx

theorem inames_of_icallFree : ∀ {c : Prog isa}, icallFree c = true → inames c = []
  | .block _, _ => rfl
  | .seq a b, h => by
    simp only [icallFree, Bool.and_eq_true] at h
    simp only [inames, inames_of_icallFree h.1, inames_of_icallFree h.2, List.append_nil]
  | .ite _ t e, h => by
    simp only [icallFree, Bool.and_eq_true] at h
    simp only [inames, inames_of_icallFree h.1, inames_of_icallFree h.2, List.append_nil]
  | .loop b _, h => inames_of_icallFree (c := b) h
  | .call _ b, h => inames_of_icallFree (c := b) h
  | .frame _ b _, h => inames_of_icallFree (c := b) h
  | .icall .., h => by simp [icallFree] at h

/-- The functions the tables `ts` name. -/
def tableFns (ts : List (String × List FnTable)) : List String := ts.flatMap fun t => t.2.flatMap (·.fns)

/-- The code calls indirectly only the functions of the tables `ts`, whose
addresses two runs agree on (`tables_pub_syms`), as on RISC-V. -/
def tablesCall (c : Prog isa) (ts : List (String × List FnTable)) : Bool :=
  (inames c).all fun f => decide (f ∈ tableFns ts)

/-! ## Two runs agree but in the stack their frames may write -/

/-- Byte `x` is in the stack that frames between `L` and `T` may write:
from 32 bytes above `L`, past the header of a frame whose stack pointer is
`L`, to `T`. -/
def InZ (L T x : Addr) : Prop := L.toNat + 32 ≤ x.toNat ∧ x.toNat < T.toNat

/-- The memories agree outside the regions `R` and the stack `InZ L T`. -/
def Agr (R : List Region) (L T : Addr) (m₁ m₂ : Mem) : Prop :=
  ∀ x, (∀ r ∈ R, ¬ r.Contains x 1) → ¬ InZ L T x → m₁ x = m₂ x

/-- Each writable region is one of `R` or within the stack `InZ L T`. -/
def WrOk (R : List Region) (L T : Addr) (wr : List Region) : Prop :=
  ∀ r ∈ wr, r ∈ R ∨ ∀ x, r.Contains x 1 → InZ L T x

section
variable {R : List Region} {L T : Addr}

theorem Agr.frame {m₁ m₂ m₁' m₂' : Mem} {wr : List Region} (h : Agr R L T m₁ m₂) (hw : WrOk R L T wr)
    (f₁ : Frame wr m₁ m₁') (f₂ : Frame wr m₂ m₂') : Agr R L T m₁' m₂' := by
  intro x hx hz
  have hn : ∀ r ∈ wr, ¬ r.Contains x 1 := fun r hr hc => by
    rcases hw r hr with hr | hr
    · exact hx r hr hc
    · exact hz (hr x hc)
  rw [f₁ x hn, f₂ x hn]
  exact h x hx hz

theorem Agr.write {m₁ m₂ : Mem} (h : Agr R L T m₁ m₂) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    Agr R L T (m₁.write a n v) (m₂.write a n v) := by
  intro x hx hz
  simp only [Mem.write]
  split
  · rfl
  · exact h x hx hz

/-- The back chains of a frame's push. -/
theorem Agr.chainStores : ∀ (bs : List Nat) {m₁ m₂ : Mem} (v : Addr), Agr R L T m₁ m₂ →
    Agr R L T (chainStores bs m₁ v) (chainStores bs m₂ v)
  | [], _, _, _, h => h
  | _ :: bs, _, _, _, h => Agr.chainStores bs _ (h.write _ _ _)

/-- Writes of different values within the stack `InZ L T`. -/
theorem Agr.writeZ {m₁ m₂ : Mem} (h : Agr R L T m₁ m₂) {a : Addr} {n : Nat}
    (ha : ∀ x, (x - a).toNat < n → InZ L T x) (v₁ v₂ : BitVec (8 * n)) :
    Agr R L T (m₁.write a n v₁) (m₂.write a n v₂) := by
  intro x hx hz
  have hn : ¬ (x - a).toNat < n := fun hc => hz (ha x hc)
  rw [Mem.write_apply hn, Mem.write_apply hn]
  exact h x hx hz

theorem Agr.lose {m₁ m₂ : Mem} (h : Agr R L T m₁ m₂) (a : Addr) (n : Nat) (u : Nat → BitVec 64) :
    Agr R L T (VG.PPC64LE.lose m₁ a n u) (VG.PPC64LE.lose m₂ a n u) := by
  intro x hx hz
  simp only [VG.PPC64LE.lose]
  split
  · split
    · exact h x hx hz
    · rfl
  · exact h x hx hz

end

/-- The region of a frame of `b` bytes pushed at `sp`, whose stack pointer
is at least `L`, is in the stack `InZ L T`. -/
theorem frame_inZ {L T sp : Addr} {b : Nat} (hb : 32 < b) (hL : L.toNat + b ≤ sp.toNat)
    (hT : sp.toNat ≤ T.toNat) (x : Addr)
    (hx : (x - (sp - BitVec.ofNat 64 b + 32)).toNat < b - 32) : InZ L T x := by
  have h1 : (sp - BitVec.ofNat 64 b).toNat = sp.toNat - b := toNat_sub_ofNat sp b (by omega_using [hL])
  have h2 : (sp - BitVec.ofNat 64 b + 32).toNat = sp.toNat - b + 32 := by
    rw [show (32 : Addr) = BitVec.ofNat 64 32 from rfl, toNat_add_ofNat _ _ (by
      have := sp.isLt; omega_using [h1, hb, hL])]
    rw [h1]
  have := sp.isLt
  have hx' := toNat_of_sub_lt (n := b - 32) (by omega_using [h2, hb, hL]) hx
  rw [h2] at hx'
  simp only [InZ]; omega_using [hx', hx, hb, hL, hT]

/-! ### The steps of a run -/

/-- The unknowns an instruction uses. -/
def instrK : Instr → Nat
  | .mtvsrd .. | .adrSym .. => 1
  | _ => 0

theorem exec_unknowns {i : Instr} {s s' : State} (h : exec i s = some s') :
    s'.unknowns = fun n => s.unknowns (n + instrK i) := by
  cases i
  case loadRev sz t a b =>
    cases sz <;> simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h <;>
      (obtain ⟨_, -, _, -, rfl⟩ := h; rfl)
  case storeRev sz t a b =>
    cases sz <;> simp only [exec, Option.bind_eq_some_iff, State.store] at h <;>
      (obtain ⟨_, -, h⟩ := h; split at h <;> first | (cases h; rfl) | cases h)
  case xxlogic op d n m =>
    simp only [exec, Option.some.injEq] at h; subst h
    cases d <;> rfl
  all_goals
    simp only [exec] at h
    first
    | (cases h; rfl)
    | (split at h <;> first | (cases h; rfl) | cases h)
    | (cases e : VOp.eval _ _ with
        | none => rw [e] at h; cases h
        | some p => rw [e] at h; cases h; rfl)
    | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
       obtain ⟨_, -, _, -, rfl⟩ := h; rfl)
    | (simp only [Option.bind_eq_some_iff, State.store] at h
       obtain ⟨_, -, h⟩ := h
       split at h <;> first | (cases h; rfl) | cases h)
    | cases h

theorem addrs_length (i : Instr) (s s' : State) : (addrs i s).length = (addrs i s').length := by
  cases i <;> rfl

/-- Two runs of a block from the same unknowns leave traces of the same
length and the same unknowns. -/
theorem execBlock_unknowns : ∀ {is : List Instr} {s₁ s₂ a b : State} {t₁ t₂ : List Leak},
    execBlock isa is s₁ = some (a, t₁) → execBlock isa is s₂ = some (b, t₂) →
      s₁.unknowns = s₂.unknowns → t₁.length = t₂.length ∧ a.unknowns = b.unknowns
  | [], _, _, _, _, _, _, h₁, h₂, hu => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨rfl, rfl⟩ := h₂; exact ⟨rfl, hu⟩
  | i :: is, s₁, s₂, a, b, t₁, t₂, h₁, h₂, hu => by
    simp only [execBlock] at h₁ h₂
    cases e₁ : exec i s₁ with
    | none => rw [e₁] at h₁; cases h₁
    | some u₁ =>
      cases e₂ : exec i s₂ with
      | none => rw [e₂] at h₂; cases h₂
      | some u₂ =>
        rw [e₁] at h₁; rw [e₂] at h₂
        obtain ⟨p₁, hp₁, hq₁⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨p₂, hp₂, hq₂⟩ := Option.map_eq_some_iff.mp h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq₂
        obtain ⟨hl, hu'⟩ := execBlock_unknowns (s₁ := u₁) (s₂ := u₂) (by rw [hp₁]) (by rw [hp₂])
          (by rw [exec_unknowns e₁, exec_unknowns e₂, hu])
        refine ⟨?_, hu'⟩
        simp only [List.length_append, List.length_map, hl, addrs_length i s₁ s₂]

/-- A frame's push on two states with the same stack pointer, writable
regions and unknowns, whose memories agree, and that leaks the same
addresses in both (which fix the size of `allocDyn`'s frame), gives two
such states, whose new region is in the stack `InZ L T` if the frame is. -/
theorem push_agr {R : List Region} {L T : Addr} {i : Instr} {s s' s₁ s₁' : State}
    (h : isa.push i s = some s₁) (h' : isa.push i s' = some s₁') (hsp : s.sp = s'.sp)
    (hw : s.wr = s'.wr) (hu : s.unknowns = s'.unknowns) (hA : Agr R L T s.mem s'.mem)
    (ha : (isa.addrs i s).map Leak.addr = (isa.addrs i s').map Leak.addr)
    (hL : L.toNat + frameBytes i ≤ s.sp.toNat) (hT : s.sp.toNat ≤ T.toNat) :
    s₁.sp = s₁'.sp ∧ s₁.wr = s₁'.wr ∧ s₁.unknowns = s₁'.unknowns ∧ Agr R L T s₁.mem s₁'.mem ∧
      (∃ n, n ≤ frameBytes i ∧ s₁.sp = s.sp - BitVec.ofNat 64 n) ∧
      ∃ f, s₁.wr = f :: s.wr ∧ ∀ x, f.Contains x 1 → InZ L T x := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h h' <;> rw [← hsp, ← hw] at h'
  · rw [← hu] at h'
    split at h <;> [rename_i hc; cases h]
    cases h; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h'; cases h'
    refine ⟨rfl, rfl, rfl, (hA.write _ _ _).writeZ (fun x hx => ?_) _ _, ⟨_, Nat.le_refl _, rfl⟩, _,
      rfl, fun x hx => ?_⟩
    · exact frame_inZ (b := 48) (by decide) hL hT x (Nat.lt_of_lt_of_le hx (by decide))
    · simp only [Region.Contains] at hx
      exact frame_inZ (b := 48) (by decide) hL hT x hx
  · rw [← hu] at h'
    split at h <;> [rename_i hc; cases h]
    cases h; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h'; cases h'
    refine ⟨rfl, rfl, rfl, hA.chainStores _ _, ⟨_, Nat.le_refl _, rfl⟩, _, rfl, fun x hx => ?_⟩
    simp only [Region.Contains] at hx
    exact frame_inZ hc.1 hL hT x hx
  · rename_i r tmp max
    change [Leak.addr (s.sp - (s.gpr r + 32))] = [Leak.addr (s'.sp - (s'.gpr r + 32))] at ha
    simp only [List.cons.injEq, Leak.addr.injEq, and_true, ← hsp] at ha
    have hg : s.gpr r = s'.gpr r := by bv_omega
    split at h <;> [rename_i hc; cases h]
    cases h; rw [hg] at hc; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h'; cases h'
    rw [hg]
    refine ⟨rfl, rfl, hu, (hA.chainStores _ _).write _ _ _, ⟨_, ?_, rfl⟩, _, rfl, fun x hx => ?_⟩
    · exact Nat.add_le_add_right hc.2.1 32
    · simp only [Region.Contains] at hx
      exact frame_inZ (b := (s'.gpr r).toNat + 32) (by omega_using [hc.1])
        (by simp only [frameBytes] at hL; omega_using [hL, hc.2.1]) hT x (by omega_using [hx])
  · simp only [frameBytes] at hL; have := s.sp.isLt; omega_using [hL, this]

/-- A frame's release, on two states with the same stack pointer and
unknowns, whose memories agree, after pushes that left the same writable
regions (whose head is the frame), uses the same unknowns in both and gives
memories that agree. -/
theorem pop_agr {R : List Region} {L T : Addr} {j : Instr} {s₁ s₂ s' s₁' s₂' s'' : State}
    (h : isa.pop j s₁ s₂ = some s') (h' : isa.pop j s₁' s₂' = some s'') (hsp : s₂.sp = s₂'.sp)
    (hw : s₁.wr = s₁'.wr) (hu : s₂.unknowns = s₂'.unknowns) (hA : Agr R L T s₂.mem s₂'.mem) :
    ∃ k, s'.unknowns = (fun n => s₂.unknowns (n + k)) ∧
      s''.unknowns = (fun n => s₂'.unknowns (n + k)) ∧ Agr R L T s'.mem s''.mem := by
  cases j <;> simp only [isa, pop, reduceCtorEq] at h h'
  · split at h <;> cases h; split at h' <;> cases h'
    refine ⟨_, rfl, rfl, ?_⟩
    show Agr R L T (lose _ _ _ _) (lose _ _ _ _)
    rw [hsp, hu]
    exact hA.lose _ _ _
  · split at h <;> cases h; split at h' <;> cases h'
    refine ⟨_, rfl, rfl, ?_⟩
    show Agr R L T (lose _ _ _ _) (lose _ _ _ _)
    rw [hsp, hu]
    exact hA.lose _ _ _
  · rw [← hw] at h'
    split at h <;> [skip; cases h]
    rename_i b v hd
    simp only [hd] at h'
    split at h <;> cases h; split at h' <;> cases h'
    refine ⟨_, rfl, rfl, ?_⟩
    show Agr R L T (lose _ _ _ _) (lose _ _ _ _)
    rw [hsp, hu]
    exact hA.lose _ _ _
  · split at h <;> cases h; split at h' <;> cases h'
    refine ⟨_, rfl, rfl, ?_⟩
    show Agr R L T (lose _ _ _ _) (lose _ _ _ _)
    rw [hsp, hu]
    exact hA.lose _ _ _

theorem branch_ne {r₁ r₂ : List Leak} : Leak.branch true :: r₁ ≠ Leak.branch false :: r₂ := by
  intro h; cases h

/-- The trace of an indirect call: the addresses its instruction reads, then
the address it calls. -/
theorem icall_trace {i : Instr} {n : String} {b nx : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa (.icall i n b nx) s t s') :
    ∃ a rest, isa.icall i s = some a ∧ t = (isa.addrs i s).map .addr ++ .addr a :: rest := by
  generalize hc : (Code.icall i n b nx : Prog isa) = c at e
  induction e generalizing n b nx with
  | icall h₁ _ _ _ => cases hc; exact ⟨_, _, h₁, rfl⟩
  | icallNext _ _ _ ih => cases hc; exact ih rfl
  | _ => cases hc

/-- Two runs of code whose functions called indirectly have the same
addresses in both (`inames`), from states with the same stack
pointer, writable regions and unknowns, whose memories agree outside the
regions `R` and the stack `InZ L T` (`Agr`), and one of whose traces is a
prefix of the other's continued, have the same trace, and end with the same
unknowns and memories that agree, if the stack the code's frames use is
between `L` and `T` and its writable regions are `R`'s or within that stack
(`WrOk`). The trace says which function each indirect call called, as on
RISC-V (`RISCV64.Scrub.Exec.unknowns_agree`). -/
theorem Exec.agreeS {R : List Region} {L T : Addr} {c : Prog isa} {s₁ s₁' : State} {t₁ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') :
    ∀ {s₂ s₂' : State} {t₂ : List Leak} (r₁ r₂ : List Leak), Exec isa c s₂ t₂ s₂' →
      (∀ n ∈ inames c, s₁.syms n = s₂.syms n) → s₁.sp = s₂.sp → s₁.wr = s₂.wr → s₁.unknowns = s₂.unknowns → WrOk R L T s₁.wr →
      L.toNat + c.ppc64leDepth ≤ s₁.sp.toNat → s₁.sp.toNat ≤ T.toNat →
      Agr R L T s₁.mem s₂.mem → t₁ ++ r₁ = t₂ ++ r₂ →
      t₁ = t₂ ∧ s₁'.unknowns = s₂'.unknowns ∧ Agr R L T s₁'.mem s₂'.mem := by
  induction e₁ with
  | @block is s₁ _ _ h₁ =>
    intro _ _ _ r₁ r₂ e₂ _ _ hw hu hwr _ _ hA ht
    cases e₂ with
    | block h₂ =>
      obtain ⟨hl, hu'⟩ := execBlock_unknowns h₁ h₂ hu
      obtain ⟨-, -, -, f₁⟩ := execBlock_regions h₁
      obtain ⟨-, -, -, f₂⟩ := execBlock_regions h₂
      exact ⟨(List.append_inj ht hl).1, hu', hA.frame hwr f₁ (hw ▸ f₂)⟩
  | @seq c₁ c₂ _ s₂ _ _ _ h₁ _ ih₁ ih₂ =>
    intro _ _ _ r₁ r₂ e₂ hf hsp hw hu hwr hL hT hA ht
    simp only [inames, List.mem_append] at hf
    simp only [Code.ppc64leDepth] at hL
    cases e₂ with
    | seq a₂ b₂ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, hu', hA'⟩ := ih₁ _ _ a₂ (fun n hn => hf n (.inl hn)) hsp hw hu hwr
        (by omega_using [hL]) hT hA ht
      obtain ⟨-, w₁, p₁⟩ := Exec.rdwr h₁
      obtain ⟨-, w₂, p₂⟩ := Exec.rdwr a₂
      obtain ⟨rfl, hu'', hA''⟩ := ih₂ _ _ b₂
        (fun n hn => by rw [Exec.syms h₁, Exec.syms a₂]; exact hf n (.inr hn)) (by rw [p₁, p₂, hsp]) (by rw [w₁, w₂, hw]) hu'
        (by rw [w₁]; exact hwr) (by rw [p₁]; omega_using [hL]) (by rw [p₁]; exact hT) hA'
        (List.append_cancel_left ht)
      exact ⟨rfl, hu'', hA''⟩
  | iteT _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp hw hu hwr hL hT hA ht
    simp only [Code.ppc64leDepth] at hL
    cases e₂ with
    | iteT _ a₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain ⟨rfl, hu', hA'⟩ := ih _ _ a₂ (fun n hn => hf n (List.mem_append_left _ hn)) hsp hw hu hwr (by omega_using [hL]) hT hA ht
      exact ⟨rfl, hu', hA'⟩
    | iteF _ _ => exact absurd ht branch_ne
  | iteF _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp hw hu hwr hL hT hA ht
    simp only [Code.ppc64leDepth] at hL
    cases e₂ with
    | iteT _ _ => exact absurd ht.symm branch_ne
    | iteF _ a₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain ⟨rfl, hu', hA'⟩ := ih _ _ a₂ (fun n hn => hf n (List.mem_append_right _ hn)) hsp hw hu hwr (by omega_using [hL]) hT hA ht
      exact ⟨rfl, hu', hA'⟩
  | loopExit _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp hw hu hwr hL hT hA ht
    cases e₂ with
    | loopExit b₂ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, hu', hA'⟩ := ih _ _ b₂ hf hsp hw hu hwr hL hT hA ht
      exact ⟨rfl, hu', hA'⟩
    | loopNext b₂ _ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, -⟩ := ih _ _ b₂ hf hsp hw hu hwr hL hT hA ht
      exact absurd (List.append_cancel_left ht).symm branch_ne
  | @loopNext _ _ _ s' _ _ _ h₁ _ _ ih₁ ih₂ =>
    intro _ _ _ r₁ r₂ e₂ hf hsp hw hu hwr hL hT hA ht
    cases e₂ with
    | loopExit b₂ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, -⟩ := ih₁ _ _ b₂ hf hsp hw hu hwr hL hT hA ht
      exact absurd (List.append_cancel_left ht) branch_ne
    | loopNext b₂ _ n₂ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, hu', hA'⟩ := ih₁ _ _ b₂ hf hsp hw hu hwr hL hT hA ht
      have ht' := List.append_cancel_left ht
      simp only [List.cons_append, List.cons.injEq, true_and] at ht'
      obtain ⟨-, w₁, p₁⟩ := Exec.rdwr h₁
      obtain ⟨-, w₂, p₂⟩ := Exec.rdwr b₂
      obtain ⟨rfl, hu'', hA''⟩ := ih₂ _ _ n₂ (by rw [Exec.syms h₁, Exec.syms b₂]; exact hf) (by rw [p₁, p₂, hsp]) (by rw [w₁, w₂, hw]) hu'
        (by rw [w₁]; exact hwr) (by rw [p₁]; exact hL) (by rw [p₁]; exact hT) hA' ht'
      exact ⟨rfl, hu'', hA''⟩
  | call hc₁ _ hr ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp hw hu hwr hL hT hA ht
    simp only [Code.ppc64leDepth] at hL
    cases e₂ with
    | call hc₂ b₂ hr₂ =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at ht
      simp only [isa, call, Option.some.injEq] at hc₁ hc₂
      subst hc₁ hc₂
      obtain ⟨rfl, hu', hA'⟩ := ih _ _ b₂ hf hsp hw (by simp only [hu]) hwr hL hT hA ht
      rw [ret_eq hr, ret_eq hr₂]
      exact ⟨rfl, hu', hA'⟩
  | @frame i j _ s₀ sf s₂ _ _ hp b₁ hq ih =>
    intro s₀' _ _ r₁ r₂ e₂ hy hsp hw hu hwr hL hT hA ht
    simp only [Code.ppc64leDepth] at hL
    cases e₂ with
    | @frame _ _ _ _ sf' s₂' _ _ hp₂ b₂ hq₂ =>
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ht
      have hl : (List.map Leak.addr (isa.addrs i s₀)).length = (List.map Leak.addr (isa.addrs i s₀')).length := by
        simp only [List.length_map, addrs_length i s₀ s₀']
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      obtain ⟨sp₁, w₁, u₁, hA₁, ⟨n, hn, hsp₁⟩, f, hwf, hf⟩ :=
        push_agr hp hp₂ hsp hw hu hA h₀ (by omega_using [hL]) hT
      have hwr₁ : WrOk R L T sf.wr := by
        rw [hwf]; intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact .inr hf
        · exact hwr r hr
      have hfb : n ≤ s₀.sp.toNat := by omega_using [hL, hn]
      have hsp' := toNat_sub_ofNat _ _ hfb
      obtain ⟨rfl, hu', hA'⟩ := ih _ _ b₂ (by rw [push_syms hp, push_syms hp₂]; exact hy) sp₁ w₁ u₁ hwr₁
        (by rw [hsp₁, hsp']; omega_using [hL, hfb, hn]) (by rw [hsp₁, hsp']; omega_using [hT, hfb]) hA₁ ht'
      have hl' : (List.map Leak.addr (isa.addrs j s₂)).length = (List.map Leak.addr (isa.addrs j s₂')).length := by
        simp only [List.length_map, addrs_length j s₂ s₂']
      have h₃ := (List.append_inj (List.append_cancel_left ht') hl').1
      obtain ⟨-, -, p₂⟩ := Exec.rdwr b₁
      obtain ⟨-, -, p₂'⟩ := Exec.rdwr b₂
      obtain ⟨_, q₁, q₂, hA''⟩ := pop_agr hq hq₂ (by rw [p₂, p₂', sp₁]) w₁ hu' hA'
      refine ⟨by rw [h₀, h₃], by rw [q₁, q₂, hu'], hA''⟩
  | @icall i _ _ _ s₀ _ _ _ _ hi₁ hc₁ _ hr₁ ih =>
    intro s₀' _ _ r₁ r₂ e₂ hf hsp hw hu hwr hL hT hA ht
    have hn := hf _ (List.mem_cons_self ..)
    simp only [Code.ppc64leDepth] at hL
    cases e₂ with
    | icall hi₂ hc₂ x₂ hr₂ =>
      simp only [List.append_assoc, List.cons_append] at ht
      have hl : (List.map Leak.addr (isa.addrs i s₀)).length = (List.map Leak.addr (isa.addrs i s₀')).length := by
        simp only [List.length_map, addrs_length i s₀ s₀']
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      simp only [List.cons.injEq] at ht'
      obtain ⟨ha, ht'⟩ := ht'
      simp only [List.map_nil, List.nil_append] at ht'
      simp only [isa, call, Option.some.injEq] at hc₁ hc₂
      subst hc₁ hc₂
      obtain ⟨rfl, hu', hA'⟩ := ih _ _ x₂ (fun m hm => hf m (by simp [inames, hm])) hsp hw
        (by simp only [hu]) hwr (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hL) hT hA ht'
      rw [ret_eq hr₁, ret_eq hr₂]
      exact ⟨by rw [h₀, ha], hu', hA'⟩
    | icallNext hi₂ hne₂ x₂ =>
      exfalso
      obtain ⟨a₂, rest, hi₂', ht₂⟩ := icall_trace x₂
      rw [hi₂] at hi₂'; cases hi₂'
      rw [ht₂] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₂
      rw [← ht.1]; exact hn
  | icallNext hi₁ hne₁ x₁ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hsp hw hu hwr hL hT hA ht
    cases e₂ with
    | icallNext hi₂ hne₂ x₂ =>
      exact ih _ _ x₂ (fun m hm => hf m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) hsp hw hu
        hwr (by simp only [Code.ppc64leDepth] at hL ⊢; omega_using [hL]) hT hA ht
    | icall hi₂ hc₂ x₂ hr₂ =>
      exfalso
      obtain ⟨a₁, rest, hi₁', ht₁⟩ := icall_trace x₁
      rw [hi₁] at hi₁'; cases hi₁'
      rw [ht₁] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₁
      rw [ht.1]; exact (hf _ (List.mem_cons_self ..)).symm

/-- `Exec.agreeS`, for code without indirect calls. -/
theorem Exec.agree {R : List Region} {L T : Addr} {c : Prog isa} {s₁ s₁' : State} {t₁ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') :
    icallFree c = true → ∀ {s₂ s₂' : State} {t₂ : List Leak} (r₁ r₂ : List Leak), Exec isa c s₂ t₂ s₂' →
      s₁.sp = s₂.sp → s₁.wr = s₂.wr → s₁.unknowns = s₂.unknowns → WrOk R L T s₁.wr →
      L.toNat + c.ppc64leDepth ≤ s₁.sp.toNat → s₁.sp.toNat ≤ T.toNat →
      Agr R L T s₁.mem s₂.mem → t₁ ++ r₁ = t₂ ++ r₂ →
      t₁ = t₂ ∧ s₁'.unknowns = s₂'.unknowns ∧ Agr R L T s₁'.mem s₂'.mem :=
  fun hic _ _ _ r₁ r₂ e₂ => Exec.agreeS e₁ r₁ r₂ e₂ (by simp [inames_of_icallFree hic])


/-! ## What the clearing leaves -/

theorem lose_out {m : Mem} {a x : Addr} {n : Nat} (u : Nat → BitVec 64) (h : ¬ (x - a).toNat < n) :
    lose m a n u x = m x := by
  simp only [lose, h, ite_false]

/-- `lose` is a function of each byte: of the byte, and the unknowns. -/
theorem lose_congr {m₁ m₂ : Mem} {a x : Addr} {n : Nat} (u : Nat → BitVec 64) (h : m₁ x = m₂ x) :
    lose m₁ a n u x = lose m₂ a n u x := by
  simp only [lose]; split
  · split
    · exact h
    · rfl
  · exact h

theorem write_congr {m₁ m₂ : Mem} {a x : Addr} {n : Nat} (v : BitVec (8 * n)) (h : m₁ x = m₂ x) :
    m₁.write a n v x = m₂.write a n v x := by
  simp only [Mem.write]; split
  · rfl
  · exact h

/-! ### The registers -/

/-- What `retFix rb` leaves in `r3`. -/
def fixA (rb : Nat) (x : BitVec 64) : BitVec 64 :=
  if rb = 0 then 0 else if rb < 64 then (x <<< (64 - rb)) >>> (64 - rb) else x

theorem fixA_low {rb : Nat} (hrb : rb ≤ 64) (x : BitVec 64) : (fixA rb x).setWidth rb = x.setWidth rb := by
  unfold fixA
  split
  · next h => subst h; exact BitVec.eq_nil _ |>.trans (BitVec.eq_nil _).symm
  · split
    · ext i hi
      simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      simp
      omega
    · next h₁ h₂ => rfl

theorem fixA_hi {rb : Nat} (hrb : rb ≤ 64) (x : BitVec 64) : fixA rb x >>> rb = 0 := by
  unfold fixA
  split
  · simp
  · split
    · ext i hi
      simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      simp
      omega
    · next h₁ h₂ =>
      obtain rfl : rb = 64 := by omega
      ext i hi; simp

/-- The general-purpose registers after the clearing `cl`, from `g`. -/
def finG (rb : Nat) (cl : Clear) (g : Reg → BitVec 64) : Reg → BitVec 64 :=
  fun r => if cl.Zeroes r then 0 else if r = .r3 ∧ cl.r3 = true then fixA rb (g .r3) else g r

theorem zeroRs_run : ∀ (rs : List Reg) (u : State),
    execBlock isa (rs.map zeroR) u = some ({ u with gpr := fun r => if r ∈ rs then 0 else u.gpr r }, [])
  | [], u => by simp only [List.map_nil, execBlock, List.not_mem_nil, ite_false]
  | r :: rs, u => by
    simp only [List.map_cons, execBlock, zeroR, isa, exec_li (show 0 < 2 ^ 15 by decide)]
    rw [zeroRs_run rs]
    simp only [Option.map_some, addrs, List.map_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq,
      and_true]
    cases u
    simp only [State.write, State.mk.injEq, and_true]
    funext r'
    by_cases h₁ : r' ∈ rs
    · simp [h₁]
    · by_cases h₂ : r' = r
      · subst h₂; simp
      · simp [h₁, h₂]

theorem zeroVs_run : ∀ (vs : List VReg) (u : State),
    execBlock isa (vs.map zeroV) u = some ({ u with vpr := fun v => if v ∈ vs then 0 else u.vpr v }, [])
  | [], u => by simp only [List.map_nil, execBlock, List.not_mem_nil, ite_false]
  | v :: vs, u => by
    simp only [List.map_cons, execBlock, zeroV, isa, exec, VOp.eval, Option.map_some, BitVec.xor_self]
    rw [zeroVs_run vs]
    simp only [Option.map_some, addrs, List.map_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq,
      and_true]
    cases u
    simp only [State.writeV, State.mk.injEq, and_true, true_and]
    funext v'
    by_cases h₁ : v' ∈ vs
    · simp [h₁]
    · by_cases h₂ : v' = v
      · subst h₂; simp
      · simp [h₁, h₂]

theorem zeroFs_run : ∀ (fs : List FReg) (u : State),
    execBlock isa (fs.map zeroF) u = some ({ u with fsr := fun f => if f ∈ fs then 0 else u.fsr f }, [])
  | [], u => by simp only [List.map_nil, execBlock, List.not_mem_nil, ite_false]
  | f :: fs, u => by
    simp only [List.map_cons, execBlock, zeroF, isa, exec, State.readX, State.writeX]
    rw [zeroFs_run fs]
    simp only [Option.map_some, addrs, List.map_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq,
      and_true]
    cases u
    simp only [State.mk.injEq, and_true, true_and]
    funext f'
    by_cases h₁ : f' ∈ fs
    · simp [h₁]
    · by_cases h₂ : f' = f
      · subst h₂; simp
      · simp [h₁, h₂]

theorem retFix_run {rb : Nat} (u : State) :
    execBlock isa (retFix rb) u =
      some ({ u with gpr := fun r => if r = .r3 then fixA rb (u.gpr .r3) else u.gpr r }, []) := by
  unfold retFix fixA
  split
  · next h =>
    rw [show [zeroR .r3] = [Reg.r3].map zeroR from rfl, zeroRs_run]
    simp only [List.mem_singleton]
  · split
    · next h₁ h₂ =>
      simp only [execBlock, isa, exec_lsl (show 64 - rb < 64 by omega), exec_lsr_d (show 64 - rb < 64 by omega),
        Option.map_some, addrs, List.map_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
      cases u
      simp only [State.write, State.mk.injEq, and_true, ite_true]
      funext r'
      by_cases h : r' = .r3 <;> simp [h]
    · next h₁ h₂ =>
      simp only [execBlock, Option.some.injEq, Prod.mk.injEq, and_true]
      cases u
      simp only [State.mk.injEq, and_true]
      funext r'
      by_cases h : r' = .r3
      · subst h; rfl
      · simp [h]

/-- The last block: CA cleared (by `addc` of `r0`, zero), then the vector
registers `vs`. -/
theorem last_run (u : State) (ca : Bool) (vs : List VReg) (h0 : ca = true → u.gpr .r0 = 0) :
    execBlock isa ((if ca then [.addc .r0 .r0 .r0] else []) ++ vs.map zeroV) u =
      some ({ u with vpr := fun v => if v ∈ vs then 0 else u.vpr v, ca := if ca then false else u.ca },
        []) := by
  cases ca with
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.nil_append]
    rw [zeroVs_run]
  | true =>
    have h0 := h0 rfl
    simp only [ite_true, List.cons_append, List.nil_append, execBlock, isa, exec_addc, h0]
    rw [zeroVs_run]
    simp only [Option.map_some, addrs, List.map_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq,
      and_true]
    cases u
    simp only [State.writeCarry, State.write, State.mk.injEq, true_and]
    refine ⟨?_, by decide⟩
    funext r; split
    · next h => subst h; simpa using h0.symm
    · rfl

/-- The state after the clearing `cl`, from `u`. -/
def finState (rb : Nat) (cl : Clear) (u : State) : State :=
  { u with
    gpr := finG rb cl u.gpr, vpr := fun v => if v ∈ cl.vs then 0 else u.vpr v,
    ca := if cl.ca then false else u.ca, fsr := fun f => if f ∈ cl.fs then 0 else u.fsr f }

theorem zeroR0_run (u : State) (b : Bool) :
    execBlock isa (if b then [zeroR .r0] else []) u =
      some ({ u with gpr := fun r => if r = .r0 ∧ b = true then 0 else u.gpr r }, []) := by
  cases b with
  | false => cases u; simp only [Bool.false_eq_true, ite_false, and_false, execBlock]
  | true =>
    simp only [ite_true, and_true]
    rw [show [zeroR .r0] = [Reg.r0].map zeroR from rfl, zeroRs_run]
    simp only [List.mem_singleton]

theorem retFixIf_run {rb : Nat} (u : State) (b : Bool) :
    execBlock isa (if b then retFix rb else []) u =
      some ({ u with gpr := fun r => if r = .r3 ∧ b = true then fixA rb (u.gpr .r3) else u.gpr r }, []) := by
  cases b with
  | false => cases u; simp only [Bool.false_eq_true, ite_false, and_false, execBlock]
  | true => simp only [ite_true, and_true]; exact retFix_run u

/-- The clearing's run. -/
theorem tail_run {rb : Nat} {cl : Clear} (hwf : cl.WF) (u : State) :
    Exec isa (scrubTail rb cl) u [] (finState rb cl u) := by
  have h₀ := zeroR0_run u cl.r0
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : State, u₁ = { u with gpr := fun r => if r = .r0 ∧ cl.r0 = true then 0 else u.gpr r } :=
    ⟨_, rfl⟩
  rw [← hu₁] at h₀
  obtain ⟨u₃, hu₃⟩ : ∃ u₃ : State, u₃ = { u₁ with
      gpr := fun (r : Reg) => if r = Reg.r3 ∧ cl.r3 = true then fixA rb (u₁.gpr .r3) else u₁.gpr r } :=
    ⟨_, rfl⟩
  have h₃ : execBlock isa (if cl.r3 then retFix rb else []) u₁ = some (u₃, []) := by
    rw [hu₃]; exact retFixIf_run u₁ cl.r3
  obtain ⟨u₄, hu₄⟩ : ∃ u₄ : State, u₄ = { u₃ with
      gpr := fun (r : Reg) => if r ∈ cl.gs then 0 else u₃.gpr r } := ⟨_, rfl⟩
  have h₄ : execBlock isa (cl.gs.map zeroR) u₃ = some (u₄, []) := by rw [hu₄]; exact zeroRs_run _ u₃
  have hr0gs : Reg.r0 ∉ cl.gs := fun h => absurd (hwf.gs _ h) (by decide)
  have h40 : cl.ca = true → u₄.gpr .r0 = 0 := by
    intro hc
    rw [hu₄, hu₃, hu₁]
    simp [hr0gs, hwf.r0 hc]
  have h₅ := last_run u₄ cl.ca cl.vs h40
  have h₆ := zeroFs_run cl.fs { u₄ with
      vpr := fun v => if v ∈ cl.vs then 0 else u₄.vpr v
      ca := if cl.ca then false else u₄.ca }
  have e := Exec.seq (.block h₀) (.seq (.block h₃) (.seq (.block h₄) (.seq (.block h₅) (.block h₆))))
  have es : ({ u₄ with
      vpr := fun v => if v ∈ cl.vs then 0 else u₄.vpr v
      ca := if cl.ca then false else u₄.ca
      fsr := fun f => if f ∈ cl.fs then 0 else u₄.fsr f } : State) = finState rb cl u := by
    subst hu₄ hu₃ hu₁
    simp only [finState]
    congr 1
    funext r
    simp only [finG, Clear.Zeroes]
    by_cases h : r ∈ cl.gs
    · simp [h]
    · by_cases h0 : r = .r0
      · subst h0; by_cases hb : cl.r0 = true <;> simp [hb]
      · simp [h, h0]
  rw [es] at e
  exact e

/-! ## What `Sig.contract` gives -/

/-- What `Verified.scrubAll` needs of the calling convention a contract is for:
`abi`'s, possibly with tables of constants (`Abi.withConsts`), which add
readable regions apart from the stack the function uses, and with tables of
functions (`Abi.withTables`). -/
structure ScrubAbi (A : Abi isa) : Prop where
  ptrBits : A.ptrBits = 64
  reserved : A.reserved = abi.reserved
  wr : ∀ s, A.wr s = s.wr
  wf : ∀ ws n s, A.wf ws n s → (n = 0 ∨ n ≤ s.sp.toNat) ∧
    ∀ r ∈ s.rd, r ∉ A.rd s → ∀ q ∈ abi.reserved n s, q.Disjoint r
  pub : ∀ s₁ s₂, A.pub s₁ s₂ → s₁.sp = s₂.sp
  mem : ∀ s, A.mem s = s.mem
  ret : ∀ s, A.ret s = s.gpr .r3
  retExt : A.retExt = abi.retExt
  rdSub : ∀ s r, r ∈ A.rd s → r ∈ s.rd
  argsLen : ∀ ws f, A.args ws = some f → ∀ s, (f s).length = ws.length

theorem abi_args_len (ws : List Nat) (f : State → List (BitVec 64)) (h : abi.args ws = some f) (s : State) :
    (f s).length = ws.length := by
  have h8 : argRegs.length = 8 := rfl
  simp only [abi] at h
  split at h
  · next hl => cases h; simp only [List.length_map, List.length_take]; omega_using [hl, h8]
  · next hl =>
    split at h
    · cases h; simp only [List.length_append, List.length_map, List.length_range]; omega_using [hl, h8]
    · cases h

theorem abi_wf_stack {ws : List Nat} {n : Nat} {s : State} (h : abi.wf ws n s) :
    n = 0 ∨ n ≤ s.sp.toNat := by
  simp only [abi] at h
  split at h
  · cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr h
  · cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr h.1

theorem ScrubAbi.plain : ScrubAbi abi :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ _ h => ⟨abi_wf_stack h, fun _ hr hn => absurd hr hn⟩,
    fun _ _ h => h, fun _ => rfl, fun _ => rfl, rfl, fun _ _ h => h, abi_args_len⟩

theorem ScrubAbi.consts (cs : List (String × List (BitVec 64))) : ScrubAbi (abi.withConsts cs) := by
  cases cs with
  | nil => exact ScrubAbi.plain
  | cons c cs =>
    refine ⟨rfl, rfl, fun _ => rfl, fun ws n s h => ?_, fun _ _ h => h.1, fun _ => rfl, fun _ => rfl,
      rfl, fun _ _ h => List.mem_of_mem_take h, abi_args_len⟩
    obtain ⟨hw, hdrop, -, hdis, -⟩ := h
    refine ⟨abi_wf_stack hw, fun r hr hn q hq => ?_⟩
    have hr' : r ∈ (abi.rd s).drop ((abi.rd s).length - (c :: cs).length) := by
      change r ∈ abi.rd s at hr
      rw [← List.take_append_drop ((abi.rd s).length - (c :: cs).length) (abi.rd s)] at hr
      rcases List.mem_append.mp hr with h | h
      · exact absurd h hn
      · exact h
    rw [hdrop] at hr'
    exact ((hdis r hr').2.2 q hq).symm

theorem ScrubAbi.tables {A : Abi isa} (hA : ScrubAbi A) (sig : Sig) (ts : List (String × List FnTable)) :
    ScrubAbi (A.withTables sig ts) := by
  cases ts with
  | nil => exact hA
  | cons t ts =>
    exact ⟨hA.ptrBits, hA.reserved, hA.wr, fun ws n s h => hA.wf ws n s h.1,
      fun s₁ s₂ h => hA.pub s₁ s₂ h.1, hA.mem, hA.ret, hA.retExt, hA.rdSub, hA.argsLen⟩

/-- ELFv2's `u32` result (`abi.retExt`): zero-extended. -/
def zext32Of (r : BitVec 64) : BitVec 64 := (r.setWidth 32).setWidth 64

/-- ELFv2's only rule for a result (`abi.retExt`): a `u32`'s, zero-extended. -/
theorem abi_retExt_some {ty : IntTy} {f : BitVec 64 → BitVec 64} (h : abi.retExt ty = some f) :
    f = zext32Of := by
  cases ty with
  | u32 => cases h; rfl
  | u64 => cases h
  | usize => cases h

/-- A contract `Sig.contract` derives that requires a rule of its result is for a
32-bit result. -/
theorem retBits_of_retExt {A : Abi isa} (hA : ScrubAbi A) {sig : Sig} {pre post wa stack leak}
    {f : BitVec 64 → BitVec 64} (h : (sig.contract A pre post wa stack leak).retExt = some f) :
    sig.retBits A.ptrBits = 32 := by
  simp only [Sig.contract, hA.retExt] at h
  unfold Sig.retBits
  rcases e : sig.ret with _ | ⟨_ | _ | _⟩ <;> rw [e] at h <;> first | rfl | cases h

/-- What `retFix 32` leaves in `r3` is as ELFv2 requires. -/
theorem fixA_zext (x : BitVec 64) : fixA 32 x = zext32Of (fixA 32 x) := by
  simp only [fixA, zext32Of, show (32 : Nat) ≠ 0 by decide, show (32 : Nat) < 64 by decide,
    ite_false, ite_true]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32 <;> simp [h] <;> omega

/-- Code with a result of `rb` bits, 32 wherever `k` requires a rule of its result, whose
every run from `k.pre` ends, for a 32-bit result, with `r3` as `retFix 32` leaves it,
returns its result as ELFv2 requires. -/
theorem retAbi_of_fixA {c : Prog isa} {k : Contract isa} {rb : Nat}
    (hk : ∀ f, k.retExt = some f → rb = 32)
    (ha : rb = 32 → ∀ s t s', k.pre s → Exec isa c s t s' → ∃ x, s'.gpr .r3 = fixA rb x) :
    RetAbi target c k := by
  intro ty f hty hf s t s' hs he
  obtain rfl := abi_retExt_some hty
  obtain h32 := hk _ hf
  obtain ⟨x, hx⟩ := ha h32 s t s' hs he
  subst h32
  show s'.gpr .r3 = zext32Of (s'.gpr .r3)
  rw [hx]
  exact fixA_zext x

/-- The clearing's last block leaves `r3` as it was. -/
theorem last_r3 {u u' : State} {t : List Leak} {ca : Bool} {vs : List VReg}
    (h : execBlock isa ((if ca then [.addc .r0 .r0 .r0] else []) ++ vs.map zeroV) u = some (u', t)) :
    u'.gpr .r3 = u.gpr .r3 := by
  cases ca with
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.nil_append] at h
    rw [zeroVs_run] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | true =>
    simp only [ite_true, List.cons_append, List.nil_append, execBlock, isa, exec_addc] at h
    rw [zeroVs_run] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp [State.writeCarry, State.write]

/-- What `scrubTail rb cl` leaves in `r3`, with `cl.r3` set and `r3` none of the
registers it zeroes: `retFix rb` of what was there. -/
theorem scrubTail_r3 {rb : Nat} {cl : Clear} (hcl : cl.r3 = true)
    (hgs : Reg.r3 ∉ cl.gs) {u u' : State} {t : List Leak}
    (he : Exec isa (scrubTail rb cl) u t u') : ∃ x, u'.gpr .r3 = fixA rb x := by
  cases he with | seq _ h₃ =>
  cases h₃ with | seq h₄ h₅ =>
  cases h₅ with | seq h₆ h₇ =>
  cases h₄ with | block b₄ =>
  cases h₆ with | block b₆ =>
  cases h₇ with | seq h₇ h₈ =>
  cases h₇ with | block b₇ =>
  cases h₈ with | block b₈ =>
  rw [retFixIf_run] at b₄
  rw [zeroRs_run] at b₆
  rw [zeroFs_run] at b₈
  simp only [Option.some.injEq, Prod.mk.injEq] at b₄ b₆ b₈
  obtain ⟨rfl, -⟩ := b₈
  dsimp only
  rw [last_r3 b₇, ← b₆.1, ← b₄.1]
  simp only [hgs, ite_false, hcl, and_self, ite_true]
  exact ⟨_, rfl⟩

/-- Every path of the code ends with `li r3, k`: a code shape whose result needs no
`retFix`. -/
def endsLiR3 : Prog isa → Bool
  | .block l => match l.getLast? with
    | some (.li .r3 _) => true
    | _ => false
  | .seq _ c => endsLiR3 c
  | .ite _ a b => endsLiR3 a && endsLiR3 b
  | _ => false

/-- A block that ends with `li r3, k` leaves `r3 = k`, `k < 2 ^ 15`. -/
theorem block_endsLi {l : List Instr} {k : Nat} (hl : l.getLast? = some (.li .r3 k)) {s s' : State}
    {t : List Leak} (h : execBlock isa l s = some (s', t)) : k < 2 ^ 15 ∧ s'.gpr .r3 = BitVec.ofNat 64 k := by
  have hne : l ≠ [] := fun e => by simp [e] at hl
  have e := List.dropLast_concat_getLast hne
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
  rw [hl] at e
  rw [← e, execBlock_append] at h
  cases h₁ : execBlock isa l.dropLast s with
  | none => rw [h₁] at h; cases h
  | some p =>
    rw [h₁, Option.bind_some] at h
    by_cases hk : k < 2 ^ 15
    · simp only [execBlock, isa, exec_li hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨hk, by simp [State.write]⟩
    · simp [execBlock, isa, exec, hk] at h

/-- Every run of code of `endsLiR3` shape leaves `r3 = k` for some `k < 2 ^ 15`. -/
theorem r3_of_endsLi {c : Prog isa} {s s' : State} {t : List Leak} (he : Exec isa c s t s') :
    endsLiR3 c = true → ∃ k, k < 2 ^ 15 ∧ s'.gpr .r3 = BitVec.ofNat 64 k := by
  induction he with
  | block hb =>
    rename_i l _ _ _
    intro h
    simp only [endsLiR3] at h
    split at h
    · next k hl => exact ⟨_, block_endsLi hl hb⟩
    · cases h
  | seq _ _ _ ih₂ => intro h; exact ih₂ h
  | iteT _ _ ih => intro h; simp only [endsLiR3, Bool.and_eq_true] at h; exact ih h.1
  | iteF _ _ ih => intro h; simp only [endsLiR3, Bool.and_eq_true] at h; exact ih h.2
  | _ => intro h; simp [endsLiR3] at h

/-- Code of `endsLiR3` shape returns its result as ELFv2 requires: `r3` is a constant
below `2 ^ 15`, its own zero-extension. -/
theorem retAbi_of_endsLi {c : Prog isa} {k : Contract isa} (h : endsLiR3 c = true) :
    RetAbi target c k := by
  intro ty f hty _ s t s' _ he
  obtain rfl := abi_retExt_some hty
  obtain ⟨n, hn, hr⟩ := r3_of_endsLi he h
  show s'.gpr .r3 = zext32Of (s'.gpr .r3)
  rw [hr]
  apply BitVec.eq_of_toNat_eq
  simp only [zext32Of, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The calling convention of every PPC64LE artifact (`Api.artifact`). -/
theorem ScrubAbi.of (cs : List (String × List (BitVec 64))) (sig : Sig) (ts : List (String × List FnTable)) :
    ScrubAbi ((abi.withConsts cs).withTables sig ts) :=
  (ScrubAbi.consts cs).tables sig ts

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- The stack the function may use does not wrap around, and is apart from
every region it may access. -/
theorem contract_pre_scrub (hA : ScrubAbi A) {s : State}
    (h : (sig.contract A pre post wa stack leak).pre s) :
    (stack = 0 ∨ stack ≤ s.sp.toNat) ∧
      ∀ r ∈ s.rd ++ s.wr, stack ≠ 0 → (below s.sp stack).Disjoint r := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  rename_i vals _
  obtain ⟨hwf, hrd, hwr, -, hres, -⟩ := h
  obtain ⟨hst, hcon⟩ := hA.wf _ _ _ hwf
  have hres' : ∀ r ∈ abi.reserved stack s, ∀ a ∈ (Sig.bufs sig.params (vals s) ++
      (Sig.lists A.ptrBits (A.mem s) sig.params (vals s)).map fun r => (r, false)) ++
      (A.argArea ((sig.words A.ptrBits).map (·.bits A.ptrBits)) s).map
        (fun (r, w) => (r, w && wa)), r.Disjoint a.1 := by
    rw [← hA.reserved]; exact hres
  have key : ∀ r ∈ s.rd ++ s.wr, ∀ q ∈ abi.reserved stack s, q.Disjoint r := by
    intro r hr q hq
    rcases List.mem_append.mp hr with hr | hr
    · by_cases hn : r ∈ A.rd s
      · rw [hrd] at hn
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
        exact hres' q hq a (List.mem_filter.mp ha).1
      · exact hcon r hr hn q hq
    · rw [← hA.wr, hwr] at hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      exact hres' q hq a (List.mem_filter.mp ha).1
  refine ⟨hst, fun r hr hn => key r hr _ ?_⟩
  cases stack with
  | zero => exact absurd rfl hn
  | succ n => simp [abi, stackBelow]

theorem contract_pub_sp (hA : ScrubAbi A) {s₁ s₂ : State}
    (h : (sig.contract A pre post wa stack leak).pub s₁ s₂) : s₁.sp = s₂.sp := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · cases leak with
    | none => exact hA.pub _ _ h.1
    | some f => exact hA.pub _ _ h.1.1

end

/-! ## The result -/

/-- A postcondition that reads the memory on return only within the
buffers, and of the result only its `rb` bits. -/
def PostOut (k : Contract isa) (rb : Nat) : Prop :=
  ∀ s u u', k.pre s → k.post s u →
    (∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → u'.mem x = u.mem x) →
    (u'.gpr .r3).setWidth rb = (u.gpr .r3).setWidth rb → k.post s u'

/-- `PostOut` of a contract `Sig.contract` derives, from its postcondition's
reading the memory on return only within the buffers. -/
theorem postOut_of_local {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hl : ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ r) :
    PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hp hm hr
  simp only [Sig.contract] at hs hp ⊢
  revert hs hp
  cases hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => intro hs; exact hs.elim
  | some vals =>
    intro hs hp
    simp only at hs hp ⊢
    obtain ⟨-, hrd, hwr, -⟩ := hs
    rw [hA.ret, hA.mem, hA.mem] at hp ⊢
    rw [hr]
    refine hl (vals s) _ _ _ _ (by rw [hA.argsLen _ _ hargs s, List.length_map]) (fun b hb a ha => ?_) hp
    have hin : b.1 ∈ s.rd ++ s.wr := by
      cases hw : b.2
      · apply List.mem_append_left; apply hA.rdSub; rw [hrd]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          by simp [hw]⟩, rfl⟩
      · apply List.mem_append_right; rw [← hA.wr, hwr]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          hw⟩, rfl⟩
    exact (hm a ⟨b.1, hin, ha⟩).symm

theorem not_scratch_preserved : ∀ r ∈ preserved, ¬ (r = .r0 ∨ r ∈ scratchRegs) ∧ r ≠ .r3 := by decide

/-- A clearing zeroes no register the contract preserves, nor `r3`. -/
theorem Clear.not_zeroes {cl : Clear} (hwf : cl.WF) {r : Reg}
    (h : r ∈ preserved ∨ r = .r3) : ¬ cl.Zeroes r := by
  rintro (⟨rfl, -⟩ | hg)
  · rcases h with h | h
    · exact (not_scratch_preserved _ h).1 (.inl rfl)
    · exact absurd h (by decide)
  · have hs := hwf.gs r hg
    rcases h with h | rfl
    · exact (not_scratch_preserved _ h).1 (.inr hs)
    · exact absurd hs (by decide)

/-- The registers the clearing leaves as they were are the ones the
contract preserves. -/
theorem kept_preserved (r : Reg) (h₁ : ¬ (r = .r0 ∨ r ∈ scratchRegs)) (h₂ : r ≠ .r3) : r ∈ preserved := by
  revert h₁ h₂; cases r <;> decide

/-- A byte of a buffer, which is apart from the stack the function may use,
is not in the `d ≤ stack` bytes below `sp`. -/
theorem out_below {sp x : Addr} {stack d : Nat} (hd : d ≤ stack) (hs : stack ≤ sp.toNat) {r : Region}
    (hdis : (below sp stack).Disjoint r) (hx : r.Contains x 1) :
    ¬ (sp.toNat - d ≤ x.toNat ∧ x.toNat < sp.toNat) := by
  intro h
  have hp := sp.isLt
  have hq := toNat_sub_ofNat sp stack hs
  refine hdis x ?_ hx
  simp only [Region.Contains]
  have := (sub_lt_iff (a := sp - BitVec.ofNat 64 stack) (x := x) (n := stack) (by omega_using [hq, hs, hp])).mpr
    (by rw [hq]; omega_using [h, hd, hs])
  omega_using [this]

/-- Code `c` verified against a contract that `Sig.contract` derives,
followed by code `T` that clears the registers `cl` and the `D` bytes of stack
below `r1`, and leaves in memory `M p U m`, from `r1 = p`, the unknowns `U`
and the memory `m` (`hT`), within the contract's stack: verified
against the same contract, and without secret residue, if the postcondition
reads the memory on return only within the buffers (`hpost`) and two runs
of `c` that may differ only in what the contract keeps secret leave the same
unknowns and memories that agree outside the buffers and the stack `T`
zeroes (`hag`). `M` changes nothing outside the `D` bytes (`hMo`), and leaves
in them, but for the bottom 32, what does not depend on the memory before
(`hMc`). -/
theorem Verified.scrubOfRun {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa} {D : Nat}
    {cl : Clear} {T : Prog isa} {tr : Addr → List Leak} {k : Nat}
    {M : Addr → (Nat → BitVec 64) → Mem → Mem}
    (hT : ∀ u : State, D ≤ u.sp.toNat → Exec isa T u (tr u.sp)
      { finState (sig.retBits A.ptrBits) cl u with
        mem := M u.sp u.unknowns u.mem, unknowns := fun n => u.unknowns (n + k) })
    (hMc : ∀ (p : Addr) U m₁ m₂ (x : Addr), D ≤ p.toNat →
      (p.toNat - D + 32 ≤ x.toNat ∧ x.toNat < p.toNat) ∨ m₁ x = m₂ x → M p U m₁ x = M p U m₂ x)
    (hMo : ∀ (p : Addr) U m (x : Addr), D ≤ p.toNat →
      ¬ (p.toNat - D ≤ x.toNat ∧ x.toNat < p.toNat) → M p U m x = m x)
    (hA : ScrubAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hcs : D ≤ stack) (hwf : cl.WF) (hk : cl.Keeps c)
    (hrb : sig.retBits A.ptrBits ≤ 64)
    (hpost : PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits))
    (hag : ∀ s₁ s₂ t₁ t₂ u₁ u₂, (sig.contract A pre post wa stack leak).pre s₁ →
      (sig.contract A pre post wa stack leak).pre s₂ → (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      Outside 0 s₁ s₂ → s₁.unknowns = s₂.unknowns → Exec isa c s₁ t₁ u₁ → Exec isa c s₂ t₂ u₂ →
      u₁.unknowns = u₂.unknowns ∧
        ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ¬ (s₁.sp.toNat - D + 32 ≤ x.toNat ∧ x.toNat < s₁.sp.toNat) → u₁.mem x = u₂.mem x) :
    Verified target (.seq c T) (sig.contract A pre post wa stack leak) ∧
      NoResidue (.seq c T)
        (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  obtain ⟨hcor, hct, hsat⟩ := h
  -- The stack the clearing wipes does not wrap around.
  have hD : ∀ s, (sig.contract A pre post wa stack leak).pre s → D ≤ s.sp.toNat := by
    intro s hs
    rcases (contract_pre_scrub hA hs).1 with h0 | h0
    · omega_using [h0, hcs]
    · omega_using [h0, hcs]
  -- What a run of `c` gives.
  have run : ∀ s t u, (sig.contract A pre post wa stack leak).pre s → Exec isa c s t u →
      abiPreserved s u ∧ (sig.contract A pre post wa stack leak).post s u ∧ u.sp = s.sp := by
    intro s t u hs he
    obtain ⟨t', u', he', ha, hp⟩ := hcor s hs
    obtain ⟨-, rfl⟩ := Exec.det he he'
    exact ⟨ha, hp, ha.2.1⟩
  -- The clearing's run after it.
  have tail : ∀ s t u, (sig.contract A pre post wa stack leak).pre s → Exec isa c s t u →
      Exec isa T u (tr s.sp)
        { finState (sig.retBits A.ptrBits) cl u with
          mem := M s.sp u.unknowns u.mem, unknowns := fun n => u.unknowns (n + k) } := by
    intro s t u hs he
    obtain ⟨-, -, hsp⟩ := run s t u hs he
    rw [← hsp]
    exact hT u (by rw [hsp]; exact hD s hs)
  -- The buffers are apart from the stack the clearing wipes.
  have outB : ∀ s, (sig.contract A pre post wa stack leak).pre s → ∀ x,
      (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) →
        ¬ (s.sp.toNat - D ≤ x.toNat ∧ x.toNat < s.sp.toNat) := by
    intro s hs x ⟨r, hr, hx⟩
    obtain ⟨hst, hdis⟩ := contract_pre_scrub hA hs
    by_cases h0 : stack = 0
    · intro h'; omega_using [h', hcs, h0]
    · exact out_below hcs (by omega_using [hst, h0]) (hdis r hr h0) hx
  refine ⟨⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hun hund e₁ e₂ => ?_⟩
  · -- Correctness.
    obtain ⟨t, u, he, -⟩ := hcor s hs
    obtain ⟨ha, hq, hsp⟩ := run s t u hs he
    refine ⟨_, _, .seq he (tail s t u hs he), ⟨fun r hr => ?_, hsp, ha.2.2⟩, ?_⟩
    · simp only [finState, finG, Clear.not_zeroes hwf (.inl hr), ite_false,
        (not_scratch_preserved r hr).2, false_and]
      exact ha.1 r hr
    · refine hpost s u _ hs hq (fun x hx => ?_) ?_
      · show M s.sp u.unknowns u.mem x = u.mem x
        exact hMo _ _ _ _ (hD s hs) (outB s hs x hx)
      · show (finG (sig.retBits A.ptrBits) cl u.gpr .r3).setWidth _ = _
        simp only [finG, Clear.not_zeroes hwf (.inr rfl), ite_false, true_and]
        split
        · exact fixA_low hrb _
        · rfl
  · -- Constant time.
    cases e₁ with | seq a₁ b₁ =>
    cases e₂ with | seq a₂ b₂ =>
    obtain ⟨rfl, -⟩ := Exec.det b₁ (tail s₁ _ _ h₁ a₁)
    obtain ⟨rfl, -⟩ := Exec.det b₂ (tail s₂ _ _ h₂ a₂)
    rw [hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂, contract_pub_sp hA hp]
  · -- No residue.
    cases e₁ with | seq a₁ b₁ =>
    cases e₂ with | seq a₂ b₂ =>
    rename_i u₁ _ _ u₂ _ _
    obtain ⟨-, rfl⟩ := Exec.det b₁ (tail s₁ _ _ h₁ a₁)
    obtain ⟨-, rfl⟩ := Exec.det b₂ (tail s₂ _ _ h₂ a₂)
    obtain ⟨ha₁, -, hsp₁⟩ := run s₁ _ _ h₁ a₁
    obtain ⟨ha₂, -, hsp₂⟩ := run s₂ _ _ h₂ a₂
    obtain ⟨hU, hA'⟩ := hag s₁ s₂ _ _ _ _ h₁ h₂ hp ho hun a₁ a₂
    obtain ⟨hg₁, -, hv₁, hc₁, hf₁⟩ := hk s₁ _ _ a₁
    obtain ⟨hg₂, -, hv₂, hc₂, hf₂⟩ := hk s₂ _ _ a₂
    have hk3 := fun h => And.intro ((hk s₁ _ _ a₁).2.1 h) ((hk s₂ _ _ a₂).2.1 h)
    obtain ⟨hrd, hwr, hg, hr3, hvp, hfs, hlr, hsp, hca, -⟩ := ho
    obtain ⟨rd₁, wr₁, -⟩ := Exec.rdwr a₁
    obtain ⟨rd₂, wr₂, -⟩ := Exec.rdwr a₂
    refine ⟨show u₁.rd = u₂.rd by simp only [rd₁, rd₂, hrd], show u₁.wr = u₂.wr by simp only [wr₁, wr₂, hwr],
      fun r hr => ?_, ?_, ?_, ?_, show u₁.lr = u₂.lr by rw [ha₁.2.2, ha₂.2.2, hlr],
      show u₁.sp = u₂.sp by rw [hsp₁, hsp₂, hsp], ?_, fun x hx => ?_⟩
    · show finG _ cl u₁.gpr r = finG _ cl u₂.gpr r
      simp only [finG, hr, false_and, ite_false]
      split
      · rfl
      · next hz =>
        by_cases hv : r = .r0 ∨ r ∈ scratchRegs
        · rw [hg₁ r hr hv hz, hg₂ r hr hv hz]; exact hg r hr
        · have hk := kept_preserved r hv hr
          rw [ha₁.1 r hk, ha₂.1 r hk]; exact hg r hr
    · show finG _ cl u₁.gpr .r3 >>> _ = finG _ cl u₂.gpr .r3 >>> _
      simp only [finG, Clear.not_zeroes hwf (.inr rfl), ite_false, true_and]
      split
      · rw [fixA_hi hrb, fixA_hi hrb]
      · next h3 =>
        obtain ⟨e₁, e₂⟩ := hk3 (by simpa using h3)
        rw [e₁, e₂]
        simp only [BitVec.ushiftRight_zero] at hr3
        rw [hr3]
    · show (fun v => if v ∈ cl.vs then 0 else u₁.vpr v) = fun v => if v ∈ cl.vs then 0 else u₂.vpr v
      funext v
      split
      · rfl
      · next hv => rw [hv₁ v hv, hv₂ v hv, hvp]
    · show (fun f => if f ∈ cl.fs then 0 else u₁.fsr f) = fun f => if f ∈ cl.fs then 0 else u₂.fsr f
      funext f
      split
      · rfl
      · next hf => rw [hf₁ f hf, hf₂ f hf, hfs]
    · show (if cl.ca then false else u₁.ca) = if cl.ca then false else u₂.ca
      split
      · rfl
      · next hc => rw [hc₁ (by simpa using hc), hc₂ (by simpa using hc), hca]
    · show M s₁.sp u₁.unknowns u₁.mem x = M s₂.sp u₂.unknowns u₂.mem x
      rw [← hsp, hU]
      have hx' : ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1 := by
        have := hx; simp only [finState, rd₁, wr₁] at this; exact this
      refine hMc _ _ _ _ x (hD s₁ h₁) ?_
      by_cases hz : s₁.sp.toNat - D + 32 ≤ x.toNat ∧ x.toNat < s₁.sp.toNat
      · exact .inl hz
      · exact .inr (hA' x hx' hz)

/-- `Verified.scrubOfRun` of `scrubTail`, which clears registers alone: of
code whose two runs leave memories that agree outside the buffers. -/
theorem Verified.scrubOf {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa} {cl : Clear}
    (hA : ScrubAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hwf : cl.WF) (hk : cl.Keeps c) (hrb : sig.retBits A.ptrBits ≤ 64)
    (hpost : PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits))
    (hag : ∀ s₁ s₂ t₁ t₂ u₁ u₂, (sig.contract A pre post wa stack leak).pre s₁ →
      (sig.contract A pre post wa stack leak).pre s₂ → (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      Outside 0 s₁ s₂ → s₁.unknowns = s₂.unknowns → Exec isa c s₁ t₁ u₁ → Exec isa c s₂ t₂ u₂ →
      u₁.unknowns = u₂.unknowns ∧ ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → u₁.mem x = u₂.mem x) :
    Verified target (.seq c (scrubTail (sig.retBits A.ptrBits) cl)) (sig.contract A pre post wa stack leak) ∧
      NoResidue (.seq c (scrubTail (sig.retBits A.ptrBits) cl))
        (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) :=
  Verified.scrubOfRun (D := 0) (tr := fun _ => []) (k := 0) (M := fun _ _ m => m)
    (fun u _ => tail_run hwf u)
    (fun p U m₁ m₂ x _ h => h.elim (fun h => by omega_using [h.1, h.2]) id) (fun _ _ _ _ _ _ => rfl)
    hA h (Nat.zero_le _) hwf hk hrb hpost fun s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp ho hun a₁ a₂ =>
      (hag s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp ho hun a₁ a₂).imp id fun h x hx _ => h x hx

/-- Two runs of verified code without frames, from states that agree outside
the buffers, leave memories that agree outside them, as `Verified.scrubOf`
asks. -/
theorem Verified.agreeFrameless {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa}
    (h : Verified target c (sig.contract A pre post wa stack leak)) (hd : c.ppc64leDepth = 0)
    (hsy : ∀ s₁ s₂, (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      ∀ n ∈ inames c, s₁.syms n = s₂.syms n) :
    ∀ s₁ s₂ t₁ t₂ u₁ u₂, (sig.contract A pre post wa stack leak).pre s₁ →
      (sig.contract A pre post wa stack leak).pre s₂ → (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      Outside 0 s₁ s₂ → s₁.unknowns = s₂.unknowns → Exec isa c s₁ t₁ u₁ → Exec isa c s₂ t₂ u₂ →
      u₁.unknowns = u₂.unknowns ∧ ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → u₁.mem x = u₂.mem x := by
  intro s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp ho hun a₁ a₂
  obtain ⟨-, hwr, -, -, -, -, -, hsp, -, hm⟩ := ho
  obtain ⟨-, hU, hA'⟩ := Exec.agreeS (R := s₁.rd ++ s₁.wr) (L := s₁.sp)
    (T := s₁.sp) a₁ [] [] a₂ (hsy _ _ hp) hsp hwr hun (fun r hr => .inl (List.mem_append_right _ hr))
    (by rw [hd]; exact Nat.le_refl _) (Nat.le_refl _) (fun x hx _ => hm x hx)
    (by rw [List.append_nil, List.append_nil]; exact (h.2.1) _ _ _ _ _ _ h₁ h₂ hp a₁ a₂)
  refine ⟨hU, fun x hx => hA' x hx fun hz => ?_⟩
  simp only [InZ] at hz; omega_using [hz.1, hz.2]

/-! ## What the cleanup's theorems need of a registration -/

theorem contract_pub {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (h : (sig.contract A pre post wa stack leak).pub s₁ s₂) : A.pub s₁ s₂ := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · cases leak with
    | none => exact h.1
    | some f => exact h.1.1

/-- The functions of the tables have the same addresses in two runs that
agree on what is public. -/
theorem tables_pub_syms {A : Abi isa} {sig : Sig} {ts : List (String × List FnTable)}
    {s₁ s₂ : State} (h : (A.withTables sig ts).pub s₁ s₂) :
    ∀ f ∈ tableFns ts, s₁.syms f = s₂.syms f := by
  intro f hf
  cases ts with
  | nil => simp [tableFns] at hf
  | cons t ts => exact h.2.1 f hf

/-- The result's width, of `r`'s function. -/
abbrev retBitsOf {api : Api} (r : Unscrubbed api target) : Nat :=
  api.sig.retBits ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits

end Scrub

end VG.PPC64LE
